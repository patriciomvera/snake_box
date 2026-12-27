import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1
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
private def s39694 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3293453) (lf 8117369107938839773192) (lf 57349)) (node (lf 270363) (lf 981891932828155950) (lf 9002839863767970807850) (lf 270363)) (node (lf 94905178124557991190806554) (lf 9297933718055750565916) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1990887) (lf 74774039224328) (lf 1990887) (lf 1990887))) (node (node (lf 1677795333) (lf 3293509) (lf 6936777489418304241676) (lf 1677795333)) (node (lf 8486322024707295297670) (lf 119859854442586) (lf 8117504244514963456060) (lf 8486322024707295297670)) (node (lf 141300197728417) (lf 837764095133827116) (lf 141300197728417) (lf 141300197728417)) (node (lf 68726792478765) (lf 1004418176631062564) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 11745222791) (lf 3424633) (lf 7748479269057321205780) (lf 11745222791)) (node (lf 95119165653132) (lf 79170608988176) (lf 95119165653132) (lf 95119165653132)) (node (lf 61028331806791) (lf 9298140893534214635566) (lf 61028331806791) (lf 61028331806791)) (node (lf 16309182643) (lf 1004417078730031164) (lf 16309182643) (lf 16309182643))) (node (node (lf 5838921751) (lf 119859854393368) (lf 7748479277853414228004) (lf 5838921751)) (node (lf 64325524332597) (lf 95661001654296) (lf 64325524332597) (lf 64325524332597)) (node (lf 67626206978131) (lf 9298239982621621616704) (lf 67626206978131) (lf 67626206978131)) (node (lf 114852675792886373586534460) (lf 120953527591004) (lf 114852675792886373586534460) (lf 114852675792886373586534460)))) (node (node (node (lf 1335431) (lf 3440925) (lf 8117414143935113560072) (lf 1335431)) (node (lf 1826971) (lf 119859854393396) (lf 7674674294856513683506) (lf 1826971)) (node (lf 35738222026797) (lf 7084387479601361141788) (lf 35738222026797) (lf 35738222026797)) (node (lf 7315693605) (lf 909804096918732812) (lf 7315693605) (lf 7315693605))) (node (node (lf 9597722763) (lf 3244369) (lf 1044912086612508684) (lf 9597722763)) (node (lf 7046733833) (lf 819734300642705424) (lf 1098992666072973380) (lf 7046733833)) (node (lf 1459221259480481796) (lf 981879282807259180) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 16175194347) (lf 1004406082137194534) (lf 16175194347) (lf 16175194347))) (node (node (lf 114908697059469) (lf 3441023) (lf 9002956945263654748180) (lf 114908697059469)) (node (lf 1071961176664227982) (lf 7600923328666862616592) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 53331750412305) (lf 927847081589604404) (lf 53331750412305) (lf 53331750412305)) (node (lf 2023543) (lf 120952655151172) (lf 2023543) (lf 2023543))) (node (node (lf 6107389979) (lf 837759151358033948) (lf 9002920925262728740900) (lf 6107389979)) (node (lf 93696104730989123407855654) (lf 131948911951896) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 9224371956933029675162) (lf 8053850198) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1007727) (lf 8117197971152999383048) (lf 1007727) (lf 1007727)))) (node (node (node (lf 2483200005) (lf 3309867) (lf 936823496532164616) (lf 2483200005)) (node (lf 6510092321) (lf 107214866661434) (lf 8560226096787239862322) (lf 6510092321)) (node (lf 68723570810925) (lf 8855419025868775440412) (lf 68723570810925) (lf 68723570810925)) (node (lf 16577798375) (lf 1004400583371014164) (lf 16577798375) (lf 16577798375))) (node (node (lf 9887652997286160605188) (lf 3178845) (lf 7453232284685629177876) (lf 9887652997286160605188)) (node (lf 102816082649227) (lf 702640712478588944) (lf 102816082649227) (lf 102816082649227)) (node (lf 1908935) (lf 927837185984856110) (lf 1908935) (lf 1908935)) (node (lf 62129722695761) (lf 1004403883382341674) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 5570453523) (lf 107212047810576) (lf 9002758795676143108132) (lf 5570453523)) (node (lf 7583670289) (lf 981863890047156240) (lf 7583670289) (lf 7583670289)) (node (lf 16174948497) (lf 8053850164) (lf 16174948497) (lf 16174948497)) (node (lf 13872528070710259515448) (lf 1044943972181205062) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 51129505521685) (lf 94568939159596) (lf 8560090982201348735014) (lf 51129505521685)) (node (lf 1515577) (lf 105561169854488) (lf 1515577) (lf 1515577)) (node (lf 14832853149) (lf 122606687084582) (lf 14832853149) (lf 14832853149)) (node (lf 1827007) (lf 6567779555349635563528) (lf 1827007) (lf 1827007)))) (node (node (node (lf 4764917767) (lf 3359035) (lf 6125057699778824273932) (lf 4764917767)) (node (lf 125905692565637) (lf 105564055994432) (lf 936849884811231288) (lf 125905692565637)) (node (lf 9298023808194401632412) (lf 819749693805723692) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 131957033582820) (lf 1099000914557960212) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 6346382602072256233604) (lf 3309929) (lf 8560090972305744085012) (lf 6346382602072256233604)) (node (lf 4094009381) (lf 9297933711458680799248) (lf 4094009381) (lf 4094009381)) (node (lf 15772278987) (lf 7600923345159537033262) (lf 15772278987) (lf 15772278987)) (node (lf 1990771) (lf 122607492759602) (lf 1990771) (lf 1990771))) (node (node (lf 29138736029701) (lf 89619862323216) (lf 8560090981101837107236) (lf 29138736029701)) (node (lf 1089973376620322978) (lf 85768349646872) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 14832787605) (lf 9298239979323086733370) (lf 14832787605) (lf 14832787605)) (node (lf 16846250203) (lf 1004418179583852624) (lf 16846250203) (lf 16846250203))) (node (node (lf 121506572230797) (lf 1080971124496269356) (lf 1098969576328691750) (lf 121506572230797)) (node (lf 66524279119897) (lf 8053850136) (lf 66524279119897) (lf 66524279119897)) (node (lf 12987084341976450596896) (lf 1004403881100640264) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 141304157569216) (lf 8117315064743311228936) (lf 141304157569216) (lf 141304157569216))))) (node (node (node (node (lf 90119) (lf 3277077) (lf 6936804508817045258248) (lf 90119)) (node (lf 778273) (lf 1080971124630487086) (lf 8560136020396645777450) (lf 778273)) (node (lf 103916399583387) (lf 783712102841171996) (lf 103916399583387) (lf 103916399583387)) (node (lf 1925315) (lf 1099000913752653832) (lf 1925315) (lf 1925315))) (node (node (lf 9731907717) (lf 3227975) (lf 8560117989505461846028) (lf 9731907717)) (node (lf 7046750245) (lf 131952334995552) (lf 8560235109484052758588) (lf 7046750245)) (node (lf 1153027620231151776) (lf 7600923344060025405484) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 13429788193594314408036) (lf 1044940127917113380) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 1187857) (lf 3187075) (lf 936830091722784788) (lf 1187857)) (node (lf 3154468903) (lf 79172890689552) (lf 3154468903) (lf 3154468903)) (node (lf 61028197556239) (lf 1080959576134516782) (lf 61028197556239) (lf 61028197556239)) (node (lf 68727329415221) (lf 1044957721713770556) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 18143619751945) (lf 10939727896) (lf 9002857874867945439268) (lf 18143619751945)) (node (lf 33538661720085) (lf 95663283355672) (lf 33538661720085) (lf 33538661720085)) (node (lf 67626072694811) (lf 1135020364117229646) (lf 67626072694811) (lf 67626072694811)) (node (lf 141304224719069) (lf 127558314983528) (lf 141304224719069) (lf 141304224719069)))) (node (node (node (lf 1597579) (lf 3408159) (lf 936823494653018120) (lf 1597579)) (node (lf 1826959) (lf 131948912074804) (lf 846774591044419634) (lf 1826959)) (node (lf 33539064504349) (lf 837755300651417628) (lf 33539064504349) (lf 33539064504349)) (node (lf 16443580645) (lf 990868890211549196) (lf 16443580645) (lf 16443580645))) (node (node (lf 11476787339) (lf 3277139) (lf 6272631656766815633428) (lf 11476787339)) (node (lf 7046897673) (lf 79170608758800) (lf 1099005860212703300) (lf 7046897673)) (node (lf 56630687948871) (lf 1135001672419557420) (lf 56630687948871) (lf 56630687948871)) (node (lf 16040943823) (lf 1004413778718703654) (lf 16040943823) (lf 16040943823))) (node (node (lf 720655664502898824) (lf 13086654499) (lf 1044916484659019796) (lf 720655664502898824)) (node (lf 3154485265) (lf 8855301925681393827856) (lf 3154485265) (lf 3154485265)) (node (lf 1513262256791076880) (lf 1135012667535654964) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 8121147447) (lf 127558314950724) (lf 8121147447) (lf 8121147447))) (node (node (lf 12550643867) (lf 927848736091652124) (lf 9002947946860493013028) (lf 12550643867)) (node (lf 101717107957927) (lf 1080963973643681816) (lf 101717107957927) (lf 101717107957927)) (node (lf 68725987057755) (lf 1080983764853325914) (lf 68725987057755) (lf 68725987057755)) (node (lf 2105591) (lf 6051198663690790535176) (lf 2105591) (lf 2105591)))) (node (node (node (lf 10000343173) (lf 3326257) (lf 8560280116893024223240) (lf 10000343173)) (node (lf 105563922071696) (lf 1080971125435793466) (lf 9003056040948131495986) (lf 105563922071696)) (node (lf 106115557187741) (lf 1134992876326617116) (lf 106115557187741) (lf 106115557187741)) (node (lf 16577781959) (lf 122605479165972) (lf 16577781959) (lf 16577781959))) (node (node (lf 95118293049483) (lf 3375457) (lf 747678909252026388) (lf 95118293049483)) (node (lf 8633859947400709554314) (lf 702640714760290320) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1712265) (lf 1080959575597154350) (lf 1712265) (lf 1712265)) (node (lf 7584194641) (lf 1004423674591936554) (lf 7584194641) (lf 7584194641))) (node (node (lf 14161191059) (lf 878307490117713936) (lf 765702101170208804) (lf 14161191059)) (node (lf 7583834129) (lf 79172891050000) (lf 7583834129) (lf 7583834129)) (node (lf 12470512453668972421186) (lf 8855301946572114755638) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 2056315) (lf 1098987168514957382) (lf 2056315) (lf 2056315))) (node (node (lf 51131384569877) (lf 878304193461829676) (lf 7674674288259443916838) (lf 51131384569877)) (node (lf 66524279136309) (lf 113256140750872) (lf 66524279136309) (lf 66524279136309)) (node (lf 16980353181) (lf 630578720997998600) (lf 16980353181) (lf 16980353181)) (node (lf 8658067569) (lf 7674584199774221926408) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 10134560903) (lf 3522875) (lf 738667309266403340) (lf 10134560903)) (node (lf 1026915284114751620) (lf 113260637192270) (lf 9003002001051137835064) (lf 1026915284114751620)) (node (lf 516155) (lf 94563771777068) (lf 516155) (lf 516155)) (node (lf 7315742795) (lf 1004400584444756004) (lf 7315742795) (lf 7315742795))) (node (node (lf 5301739535) (lf 3309933) (lf 828743699860488212) (lf 5301739535)) (node (lf 7315365933) (lf 7084333429808762830864) (lf 7315365933) (lf 7315365933)) (node (lf 14832771275) (lf 8855301942174068244526) (lf 14832771275) (lf 14832771275)) (node (lf 7986896947) (lf 1004411580903374904) (lf 7986896947) (lf 7986896947))) (node (node (lf 10182836929063844724740) (lf 85764256006168) (lf 828752495953510436) (lf 10182836929063844724740)) (node (lf 33538930286643) (lf 783720896249823256) (lf 33538930286643) (lf 33538930286643)) (node (lf 2007189) (lf 927847084408291392) (lf 2007189) (lf 2007189)) (node (lf 68727732084845) (lf 1044957723055947856) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 103914654638221) (lf 1135014320024813612) (lf 8560226090190170095654) (lf 103914654638221)) (node (lf 8120639513) (lf 138546787581976) (lf 8120639513) (lf 8120639513)) (node (lf 876647) (lf 122604673859592) (lf 876647) (lf 876647)) (node (lf 3227907) (lf 6789167505832317108232) (lf 3227907) (lf 3227907))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3408153) (lf 8117396129536604045320) (lf 77978150488493595035746308)) (node (lf 86441664369572614215221262) (lf 1135014320159031342) (lf 1044928579018194986) (lf 86441664369572614215221262)) (node (lf 138001260109995) (lf 9297942725255005323292) (lf 138001260109995) (lf 138001260109995)) (node (lf 8929278100447367282850) (lf 860278797688422412) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 1812045835) (lf 3260747) (lf 8560136003903971360780) (lf 1812045835)) (node (lf 3825524745) (lf 131954482544752) (lf 990895279363031100) (lf 3825524745)) (node (lf 581699) (lf 8855301941074556616748) (lf 581699) (lf 581699)) (node (lf 13429788193594314358828) (lf 1098968476817285156) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 44531361898505) (lf 3416479) (lf 891794097328144404) (lf 44531361898505)) (node (lf 61026049777679) (lf 8855256889685120040976) (lf 61026049777679) (lf 61026049777679)) (node (lf 131405666967755) (lf 864791188308672564) (lf 131405666967755) (lf 131405666967755)) (node (lf 13724936103172250681444) (lf 108858027065412) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 10330428900450345598996) (lf 138546787147800) (lf 90167201792036) (lf 10330428900450345598996)) (node (lf 93089501971846011145191444) (lf 1135002771930857496) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 121510733439179) (lf 1080977167783559246) (lf 121510733439179) (lf 121510733439179)) (node (lf 1153060609606975708) (lf 134148204101727) (lf 1153060609606975708) (lf 1153060609606975708)))) (node (node (node (lf 1089541) (lf 3178789) (lf 74774039003144) (lf 1089541)) (node (lf 2214830097) (lf 8053612596) (lf 846774593728774194) (lf 2214830097)) (node (lf 68723570860061) (lf 8855301932278463594524) (lf 68723570860061) (lf 68723570860061)) (node (lf 1892455) (lf 76973062479884) (lf 1892455) (lf 1892455))) (node (node (lf 13624500363) (lf 3424599) (lf 738671707312914452) (lf 13624500363)) (node (lf 58827831894059) (lf 79172890460176) (lf 1098989367538319434) (lf 58827831894059)) (node (lf 12027664488512300269574) (lf 94566053838892) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 16040714415) (lf 1004423674323501094) (lf 16040714415) (lf 16040714415))) (node (node (lf 936836693155233928) (lf 878287698908119056) (lf 6789149506826970382372) (lf 936836693155233928)) (node (lf 925743) (lf 927820694518611984) (lf 925743) (lf 925743)) (node (lf 16174948559) (lf 113257751363636) (lf 16174948559) (lf 16174948559)) (node (lf 7986667575) (lf 134148203995204) (lf 7986667575) (lf 7986667575))) (node (node (lf 12550627467) (lf 1080953531236483100) (lf 1044925280752042020) (lf 12550627467)) (node (lf 135802102669479) (lf 1080966172666970136) (lf 135802102669479) (lf 135802102669479)) (node (lf 1567320846489067610) (lf 9298239996915272777818) (lf 1567320846489067610) (lf 1567320846489067610)) (node (lf 2056439) (lf 6936642379230459625480) (lf 2056439) (lf 2056439)))) (node (node (node (lf 11074183301) (lf 3309875) (lf 9003056017858387312648) (lf 11074183301)) (node (lf 417827) (lf 927847087293972544) (lf 7674692312553558081592) (lf 417827)) (node (lf 139100906021021) (lf 783720896652492844) (lf 139100906021021) (lf 139100906021021)) (node (lf 1908841) (lf 936830092729516052) (lf 1908841) (lf 1908841))) (node (node (lf 95117487743109) (lf 3490145) (lf 6936741465019331723284) (lf 95117487743109)) (node (lf 3020251173) (lf 6862963493724590800912) (lf 3020251173) (lf 3020251173)) (node (lf 1663051) (lf 8855256906177794457646) (lf 1663051) (lf 1663051)) (node (lf 132507192074449) (lf 1099000916034355242) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 14161240211) (lf 89619862044688) (lf 8117333094534983532580) (lf 14161240211)) (node (lf 92487031301390908245950482) (lf 1134986279257047056) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 16309248211) (lf 1080963974181027894) (lf 16309248211) (lf 16309248211)) (node (lf 8389615675) (lf 1004418179181199434) (lf 8389615675) (lf 8389615675))) (node (node (lf 85837127663781805736280084) (lf 94568939438124) (lf 846767993974652966) (lf 85837127663781805736280084)) (node (lf 3825655833) (lf 6443155480) (lf 3825655833) (lf 3825655833)) (node (lf 778327) (lf 860277697908342792) (lf 778327) (lf 778327)) (node (lf 8658034785) (lf 9002749773083725561864) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 13355835527) (lf 3440961) (lf 9002749775282748817420) (lf 13355835527)) (node (lf 56628540137479) (lf 1080977173353726030) (lf 936852081955340348) (lf 56628540137479)) (node (lf 1564859) (lf 94566053478444) (lf 1564859) (lf 1564859)) (node (lf 7181262891) (lf 90166329376804) (lf 7181262891) (lf 7181262891))) (node (node (lf 5301723143) (lf 3482023) (lf 7748461254658811691028) (lf 5301723143)) (node (lf 59927477723149) (lf 783705506442493968) (lf 59927477723149) (lf 59927477723149)) (node (lf 14765654218) (lf 927837188803641390) (lf 14765654218) (lf 14765654218)) (node (lf 16577896691) (lf 1004423675531460664) (lf 16577896691) (lf 16577896691))) (node (node (lf 10537312389) (lf 95668450738200) (lf 8117396144929766834212) (lf 10537312389)) (node (lf 33538661834789) (lf 864785690750451736) (lf 33538661834789) (lf 33538661834789)) (node (lf 47834326425623) (lf 981890278326222912) (lf 47834326425623) (lf 47834326425623)) (node (lf 70926889492573) (lf 1099000918584492112) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 121508719730837) (lf 819750800632234030) (lf 990883184735125542) (lf 121508719730837)) (node (lf 1515702) (lf 6862963500321660567580) (lf 1515702) (lf 1515702)) (node (lf 942115) (lf 1004413776705437704) (lf 942115) (lf 942115)) (node (lf 3318163) (lf 8117333079141820743688) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1335429) (lf 3522841) (lf 846751501300236296) (lf 1335429)) (node (lf 1564833) (lf 113254932578339) (lf 1044928579286925354) (lf 1564833)) (node (lf 9224227824150619963546) (lf 85768349843484) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 7047258181) (lf 76972189843468) (lf 7047258181) (lf 7047258181))) (node (node (lf 5033287691) (lf 3457359) (lf 76973062258700) (lf 5033287691)) (node (lf 303113) (lf 702640708586242064) (lf 1098981670956924988) (lf 303113)) (node (lf 1663171) (lf 927836087681400876) (lf 1663171) (lf 1663171)) (node (lf 7449960527) (lf 860285396503117862) (lf 7449960527) (lf 7449960527))) (node (node (lf 5435957261) (lf 3539325) (lf 8560226080294565445652) (lf 5435957261)) (node (lf 131403384938639) (lf 837748701971038224) (lf 131403384938639) (lf 131403384938639)) (node (lf 8781650092566125265038) (lf 102261024309300) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 13724936103172250566708) (lf 114355585286212) (lf 13724936103172250566708) (lf 13724936103172250566708))) (node (node (lf 1269787) (lf 783715955829489692) (lf 891802893421166628) (lf 1269787)) (node (lf 93091568025198314593222676) (lf 113254932578328) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 120410684874907) (lf 9298239990318203011150) (lf 120410684874907) (lf 120410684874907)) (node (lf 1139548161054572732) (lf 6124949611188743929864) (lf 1139548161054572732) (lf 1139548161054572732)))) (node (node (node (lf 4630585349) (lf 3162407) (lf 9002920909869565952008) (lf 4630585349)) (node (lf 4362346521) (lf 1080963977066709046) (lf 1044932977064706098) (lf 4362346521)) (node (lf 35738221912093) (lf 8855364982673246896156) (lf 35738221912093) (lf 35738221912093)) (node (lf 7449927751) (lf 1004392886789505044) (lf 7449927751) (lf 7449927751))) (node (node (lf 9887580933094851559428) (lf 3391835) (lf 8560027921910960783380) (lf 9887580933094851559428)) (node (lf 96218878664843) (lf 702640710196887568) (lf 1098992666073202768) (lf 96218878664843)) (node (lf 1035941177349128326) (lf 1135001672419835948) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 62129856946257) (lf 122606687453222) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 1812111379) (lf 878297594512916496) (lf 7674593222366639472676) (lf 1812111379)) (node (lf 532525) (lf 79171280355344) (lf 532525) (lf 532525)) (node (lf 132505178595473) (lf 119853210615860) (lf 132505178595473) (lf 132505178595473)) (node (lf 70926621122665) (lf 1004417079401119814) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 1286173) (lf 1134996726765027356) (lf 6936741474914936373286) (lf 1286173)) (node (lf 9076653869361651925158) (lf 105558888153112) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1810651) (lf 138546787582048) (lf 1810651) (lf 1810651)) (node (lf 2023663) (lf 666607518889443336) (lf 2023663) (lf 2023663)))) (node (node (node (lf 2617319431) (lf 3359031) (lf 6936642381429482881036) (lf 2617319431)) (node (lf 1466531) (lf 105564055797824) (lf 9002857885863061717048) (lf 1466531)) (node (lf 139100905906333) (lf 783720899605282860) (lf 139100905906333) (lf 139100905906333)) (node (lf 8121098345) (lf 1004423673115541524) (lf 8121098345) (lf 8121098345))) (node (node (lf 11611021453) (lf 3260771) (lf 6789203541226405904404) (lf 11611021453)) (node (lf 24741897609229) (lf 8043555114444149587984) (lf 24741897609229) (lf 24741897609229)) (node (lf 12175328513094792527882) (lf 837765194645454894) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 132507124957392) (lf 1004413779524010034) (lf 132507124957392) (lf 132507124957392))) (node (node (lf 15944596496403) (lf 89619862126608) (lf 6789203550022498926628) (lf 15944596496403)) (node (lf 133603213631667) (lf 864776894657298456) (lf 133603213631667) (lf 133603213631667)) (node (lf 1810643) (lf 9298023806540972556346) (lf 1810643) (lf 1810643)) (node (lf 16980599003) (lf 111057922941002) (lf 16980599003) (lf 16980599003))) (node (node (lf 86322065875085) (lf 107213927219244) (lf 9002857875967457067046) (lf 86322065875085)) (node (lf 35737953542169) (lf 1080983764853276696) (lf 35737953542169) (lf 35737953542169)) (node (lf 70925010313297) (lf 1004396184519131144) (lf 70925010313297) (lf 70925010313297)) (node (lf 8657838145) (lf 6936723444023752441864) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 7305658333200028598407) (lf 3178821) (lf 9002758782482003574796) (lf 7305658333200028598407)) (node (lf 819750800901554310) (lf 13087014998) (lf 9002902924058358759484) (lf 819750800901554310)) (node (lf 4362575929) (lf 819749696624312364) (lf 4362575929) (lf 4362575929)) (node (lf 16846250155) (lf 1004413778584485924) (lf 16846250155) (lf 16846250155))) (node (node (lf 11745239183) (lf 3342709) (lf 9002839851673342902292) (lf 11745239183)) (node (lf 103915460059277) (lf 819734300642934800) (lf 103915460059277) (lf 103915460059277)) (node (lf 14765654156) (lf 95665565384750) (lf 14765654156) (lf 14765654156)) (node (lf 16577880275) (lf 122608163520572) (lf 16577880275) (lf 16577880275))) (node (node (lf 1677910023) (lf 107215269134360) (lf 846766894463025188) (lf 1677910023)) (node (lf 64324987412517) (lf 94564442800152) (lf 64324987412517) (lf 64324987412517)) (node (lf 12618104422856248672278) (lf 1080969471202164800) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 68726792364093) (lf 122609640243282) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 8117414157133615939732) (lf 95668451065902) (lf 8560090984400371990570) (lf 8117414157133615939732)) (node (lf 33539064487979) (lf 8043555121041219354652) (lf 33539064487979) (lf 33539064487979)) (node (lf 1990885) (lf 1004423672310235144) (lf 1990885) (lf 1990885)) (node (lf 3326217) (lf 6789203534629336137736) (lf 3326217) (lf 3326217)))))) (node (node (node (node (node (lf 90117) (lf 3326221) (lf 8560090965708674318344) (lf 90117)) (node (lf 270359) (lf 95663954444323) (lf 7453331375972059414570) (lf 270359)) (node (lf 103916399648939) (lf 783712100559470620) (lf 103916399648939) (lf 103916399648939)) (node (lf 1892547) (lf 122604674187272) (lf 1892547) (lf 1892547))) (node (node (lf 1677860873) (lf 3342661) (lf 9002812825677532119052) (lf 1677860873)) (node (lf 319525) (lf 119859854639194) (lf 8560226102284798001212) (lf 319525)) (node (lf 869299194305118368) (lf 8855274919476792344620) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 68727060930661) (lf 990882084351082532) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 13892706439) (lf 3449251) (lf 8560136008302017871892) (lf 13892706439)) (node (lf 103365704237196) (lf 981863889644191760) (lf 103365704237196) (lf 103365704237196)) (node (lf 44535523106831) (lf 1080959575597514798) (lf 44535523106831) (lf 44535523106831)) (node (lf 9224480056519836713138) (lf 1004418178241675324) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 12282159251) (lf 13087014936) (lf 8117414159328276348964) (lf 12282159251)) (node (lf 31339638464533) (lf 819750793317302296) (lf 31339638464533) (lf 31339638464533)) (node (lf 51133398278171) (lf 1135012667536113728) (lf 51133398278171) (lf 51133398278171)) (node (lf 139105067245789) (lf 122610311331932) (lf 139105067245789) (lf 139105067245789)))) (node (node (node (lf 1597575) (lf 3490077) (lf 8560136001704948105224) (lf 1597575)) (node (lf 1237135) (lf 13087014964) (lf 8117396152626348228658) (lf 1237135)) (node (lf 35738222026781) (lf 837755298369716252) (lf 35738222026781) (lf 35738222026781)) (node (lf 7852564549) (lf 936825694683004940) (lf 7852564549) (lf 7852564549))) (node (node (lf 10403029131) (lf 3162451) (lf 9003056020057410568204) (lf 10403029131)) (node (lf 466953) (lf 837748699420622864) (lf 120953527566404) (lf 466953)) (node (lf 1459221259480481796) (lf 94564443144236) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 16175194343) (lf 105014501081126) (lf 16175194343) (lf 16175194343))) (node (node (lf 88520417976457) (lf 3506559) (lf 8560280123490093989908) (lf 88520417976457)) (node (lf 8781505959233624260750) (lf 864770299064221712) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 62127843434513) (lf 105559559241780) (lf 62127843434513) (lf 62127843434513)) (node (lf 8121147507) (lf 122610311200836) (lf 8121147507) (lf 8121147507))) (node (node (lf 85232590957988797898440714) (lf 878304192388087836) (lf 8117504231320823922724) (lf 85232590957988797898440714)) (node (lf 93696104730989123407855638) (lf 8053489688) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 9224371956933029609626) (lf 138546787385430) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 974959) (lf 8559919828922833928200) (lf 974959) (lf 974959)))) (node (node (node (lf 4630683653) (lf 3326251) (lf 9002947931467330224136) (lf 4630683653)) (node (lf 10805813393) (lf 981891933633462330) (lf 936846586276347954) (lf 10805813393)) (node (lf 68723570810909) (lf 981870488727535644) (lf 68723570810909) (lf 68723570810909)) (node (lf 15638257831) (lf 1004403881905946644) (lf 15638257831) (lf 15638257831))) (node (node (lf 86321394720907) (lf 3244381) (lf 7674593213570546450452) (lf 86321394720907)) (node (lf 129205167055019) (lf 8043483056850111528976) (lf 129205167055019) (lf 129205167055019)) (node (lf 1630345) (lf 95663283404846) (lf 1630345) (lf 1630345)) (node (lf 7584194665) (lf 122606955561002) (lf 7584194665) (lf 7584194665))) (node (node (lf 10134659219) (lf 837759150552727568) (lf 6567806592340562624548) (lf 10134659219)) (node (lf 532497) (lf 981863891657768976) (lf 532497) (lf 532497)) (node (lf 1728595) (lf 131949449314356) (lf 1728595) (lf 1728595)) (node (lf 13872496543863466164280) (lf 1044957722384859206) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 51129505521677) (lf 107213926858796) (lf 801732000385220646) (lf 51129505521677)) (node (lf 35737953558581) (lf 1135012667535654936) (lf 35737953558581) (lf 35737953558581)) (node (lf 2072797) (lf 122607895044152) (lf 2072797) (lf 2072797)) (node (lf 9445859000902036996286) (lf 6789140484234552836104) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 4765048839) (lf 3391803) (lf 6272631652368769122316) (lf 4765048839)) (node (lf 94569074278532) (lf 107215269593152) (lf 9002947957855609290808) (lf 94569074278532)) (node (lf 1135011022429847708) (lf 837764092583641132) (lf 1135011022429847708) (lf 1135011022429847708)) (node (lf 1925227) (lf 860278799299035172) (lf 1925227) (lf 1925227))) (node (node (lf 1171471) (lf 3178861) (lf 801722104780570644) (lf 1171471)) (node (lf 3020201997) (lf 783705503489703952) (lf 3020201997) (lf 3020201997)) (node (lf 13893197963) (lf 864786791738638382) (lf 13893197963) (lf 13893197963)) (node (lf 7852679251) (lf 1099000916571226162) (lf 7852679251) (lf 7852679251))) (node (node (lf 29139004465157) (lf 107212048367632) (lf 801730900873592868) (lf 29139004465157)) (node (lf 1089971177395601554) (lf 1080949679992307736) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 16443400341) (lf 1135009369001230394) (lf 16443400341) (lf 16443400341)) (node (lf 16846119099) (lf 990906273606893648) (lf 16846119099) (lf 16846119099))) (node (node (lf 121508719730843) (lf 94568939716652) (lf 7674755353052736733222) (lf 121508719730843)) (node (lf 4362543129) (lf 138546787385368) (lf 4362543129) (lf 4362543129)) (node (lf 843877) (lf 846751500964691976) (lf 843877) (lf 843877)) (node (lf 3162371) (lf 8560036922513145774088) (lf 3162371) (lf 3162371))))) (node (node (node (node (lf 155655) (lf 3293461) (lf 828737102790721544) (lf 155655)) (node (lf 221207) (lf 95668451344430) (lf 846770195682263082) (lf 221207)) (node (lf 138001394393259) (lf 783712103512260636) (lf 138001394393259) (lf 138001394393259)) (node (lf 1925283) (lf 666609717040283660) (lf 1925283) (lf 1925283))) (node (node (lf 79174032212100) (lf 3293511) (lf 828739304498331660) (lf 79174032212100)) (node (lf 466983) (lf 131954482479200) (lf 945859283089244220) (lf 466983)) (node (lf 1153027620231119008) (lf 864785692227010604) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 13429734148749317144620) (lf 1044925280483532836) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 9346855575561) (lf 3219847) (lf 990873288056537108) (lf 9346855575561)) (node (lf 7449468971) (lf 1134986279256490000) (lf 7449468971) (lf 7449468971)) (node (lf 100949364644900102929465358) (lf 9298239972726016966702) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 68727597867109) (lf 103361341546556) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 31338296188949) (lf 8053612568) (lf 936838887815807012) (lf 31338296188949)) (node (lf 64325524299813) (lf 95663954444312) (lf 64325524299813) (lf 64325524299813)) (node (lf 104576584825608357357961290) (lf 981897974907617358) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 141304224719037) (lf 1099005860212703295) (lf 141304224719037) (lf 141304224719037)))) (node (node (node (lf 1335443) (lf 3440927) (lf 945830694041976840) (lf 1335443)) (node (lf 8191210140627507527822) (lf 131954482479156) (lf 7674692309255023198258) (lf 8191210140627507527822)) (node (lf 68723570860085) (lf 9297996768450533867548) (lf 68723570860085) (lf 68723570860085)) (node (lf 15638241445) (lf 1004423672578670604) (lf 15638241445) (lf 15638241445))) (node (node (lf 13624270987) (lf 3293523) (lf 6567779561946705330196) (lf 13624270987)) (node (lf 10920940896786177097736) (lf 981863889643962384) (lf 134148204101700) (lf 10920940896786177097736)) (node (lf 47834057990151) (lf 8855419034664868462636) (lf 47834057990151) (lf 47834057990151)) (node (lf 16040943791) (lf 1004417077253636134) (lf 16040943791) (lf 16040943791))) (node (node (lf 7674566190327676371080) (lf 89619861536784) (lf 9003056024455457079316) (lf 7674566190327676371080)) (node (lf 7583686701) (lf 864770301345923088) (lf 7583686701) (lf 7583686701)) (node (lf 1513271052884099088) (lf 113255469662260) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 7986896983) (lf 7248314431) (lf 7986896983) (lf 7986896983))) (node (node (lf 14698127515) (lf 107212853395484) (lf 8560280132286187012132) (lf 14698127515)) (node (lf 101717107957911) (lf 100063611633688) (lf 101717107957911) (lf 101717107957911)) (node (lf 53332555816989) (lf 119854821277786) (lf 53332555816989) (lf 53332555816989)) (node (lf 2105583) (lf 6124985639985762959368) (lf 2105583) (lf 2105583)))) (node (node (node (lf 11074084997) (lf 3162419) (lf 990866692060708872) (lf 11074084997)) (node (lf 303139) (lf 107214866939962) (lf 1098976173398786098) (lf 303139)) (node (lf 139101174472891) (lf 1080949680529866780) (lf 139101174472891) (lf 139101174472891)) (node (lf 16577781927) (lf 891794096455729172) (lf 16577781927) (lf 16577781927))) (node (node (lf 10537246859) (lf 3408225) (lf 9002758786880050085908) (lf 10537246859)) (node (lf 8633913990596238000266) (lf 9297861653864642740240) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 15638077577) (lf 95665565106222) (lf 15638077577) (lf 15638077577)) (node (lf 8657969257) (lf 1044957720505810986) (lf 8657969257) (lf 8657969257))) (node (node (lf 12013723795) (lf 927820693310300176) (lf 7453250307880231714852) (lf 12013723795)) (node (lf 11216124835161132335120) (lf 1134986279256850448) (lf 11216124835161132335120) (lf 11216124835161132335120)) (node (lf 12470404365078690807826) (lf 864791192066850870) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 8389615731) (lf 1099000917913403462) (lf 8389615731) (lf 8389615731))) (node (node (lf 51131384569869) (lf 864785697394393132) (lf 8560118003799113007142) (lf 51131384569869)) (node (lf 4362543159) (lf 1080977167783411736) (lf 4362543159) (lf 4362543159)) (node (lf 1826911) (lf 1004379691844468744) (lf 1826911) (lf 1826911)) (node (lf 8658067553) (lf 8117306057544056471560) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 11208302727) (lf 3350935) (lf 7674584201973245181964) (lf 11208302727)) (node (lf 1368103) (lf 113262784675918) (lf 1044936275868319800) (lf 1368103)) (node (lf 516151) (lf 981879282806980652) (lf 516151) (lf 516151)) (node (lf 7315742763) (lf 828752495617966116) (lf 7315742763) (lf 7315742763))) (node (node (lf 3154239499) (lf 3211631) (lf 7305739396888977145876) (lf 3154239499)) (node (lf 7315234829) (lf 7600842263873569800208) (lf 7315234829) (lf 7315234829)) (node (lf 14027415693) (lf 864786794020339758) (lf 14027415693) (lf 14027415693)) (node (lf 8255332435) (lf 1004413779926663224) (lf 8255332435) (lf 8255332435))) (node (node (lf 10182836931262867980292) (lf 107212852920344) (lf 7453313358275015016484) (lf 10182836931262867980292)) (node (lf 31339638579237) (lf 94561490010136) (lf 31339638579237) (lf 31339638579237)) (node (lf 16443482261) (lf 9298086860234290741312) (lf 16443482261) (lf 16443482261)) (node (lf 68727732019293) (lf 114356457824336) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 121506840682637) (lf 95661001654307) (lf 936839989206581286) (lf 121506840682637)) (node (lf 12886417590) (lf 6420241642551826022428) (lf 12886417590) (lf 12886417590)) (node (lf 942183) (lf 891787499385962504) (lf 942183) (lf 942183)) (node (lf 3260675) (lf 6936741458422261956616) (lf 3260675) (lf 3260675))))) (node (node (node (node (lf 1106053) (lf 3424537) (lf 8560117987306438590472) (lf 1106053)) (node (lf 1319067) (lf 107214866432052) (lf 93465736675370) (lf 1319067)) (node (lf 7010609527555859234970) (lf 837755296490618908) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1876069) (lf 1004393985764278284) (lf 1876069) (lf 1876069))) (node (node (lf 2885787659) (lf 3293515) (lf 846753703007846412) (lf 2885787659)) (node (lf 7046897703) (lf 1135039058432458864) (lf 9003002003250161090620) (lf 7046897703)) (node (lf 614467) (lf 864785694508711980) (lf 614467) (lf 614467)) (node (lf 1957999) (lf 1099000915631702052) (lf 1957999) (lf 1957999))) (node (node (lf 1140957193) (lf 3441021) (lf 8117477200926966628372) (lf 1140957193)) (node (lf 96218744414351) (lf 819734305072136208) (lf 96218744414351) (lf 96218744414351)) (node (lf 8781650092566125297862) (lf 1080963973643681844) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 13724936103172250681396) (lf 122608834625604) (lf 13724936103172250681396) (lf 13724936103172250681396))) (node (node (lf 10330428896601853558792) (lf 138551552344088) (lf 1098968476817063972) (lf 10330428896601853558792)) (node (lf 93091568025198314593337380) (lf 100059182432280) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 138003542139083) (lf 113257751511118) (lf 138003542139083) (lf 138003542139083)) (node (lf 1153060609606975676) (lf 134155384815724) (lf 1153060609606975676) (lf 1153060609606975676)))) (node (node (node (lf 872488965) (lf 3227941) (lf 1098953083654275080) (lf 872488965)) (node (lf 4362346525) (lf 13087211572) (lf 9002857882564526833714) (lf 4362346525)) (node (lf 35738221977645) (lf 864776898415689756) (lf 35738221977645) (lf 35738221977645)) (node (lf 7449944167) (lf 122604942622732) (lf 7449944167) (lf 7449944167))) (node (node (lf 1155085) (lf 3490135) (lf 7453223277486374420500) (lf 1155085)) (node (lf 90068884478223274941366282) (lf 1134986279256260624) (lf 990906274479308880) (lf 90068884478223274941366282)) (node (lf 12027736546106338197510) (lf 1135001672419639340) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 8855513644349823500462) (lf 1044940128051331110) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 936836693155217544) (lf 774708755769425936) (lf 6936723459416915230756) (lf 936836693155217544)) (node (lf 4362461201) (lf 8855364976076177129488) (lf 4362461201) (lf 4362461201)) (node (lf 14027448465) (lf 6443155508) (lf 14027448465) (lf 14027448465)) (node (lf 16577880247) (lf 134155384815684) (lf 16577880247) (lf 16577880247))) (node (node (lf 14698111115) (lf 1080971123422527516) (lf 9003056033251550101540) (lf 14698111115)) (node (lf 100617327796375) (lf 102262634922008) (lf 100617327796375) (lf 100617327796375)) (node (lf 1567305453124927516) (lf 1135026961187274842) (lf 1567305453124927516) (lf 1567305453124927516)) (node (lf 2056431) (lf 7674512142180183867400) (lf 2056431) (lf 2056431)))) (node (node (node (lf 738671712145571973) (lf 3326259) (lf 1098953083654602760) (lf 738671712145571973)) (node (lf 1351843) (lf 927848738507571264) (lf 8117414170323392626744) (lf 1351843)) (node (lf 106115557073053) (lf 7084333445201925619756) (lf 106115557073053) (lf 106115557073053)) (node (lf 66528037642343) (lf 1004417076045676564) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 9731940485) (lf 3514795) (lf 8117333085738890510356) (lf 9731940485)) (node (lf 4094009387) (lf 7084324422609508073488) (lf 4094009387) (lf 4094009387)) (node (lf 50033081278475) (lf 819750797746552878) (lf 50033081278475) (lf 50033081278475)) (node (lf 141303419314385) (lf 1004403883919212594) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 14161436819) (lf 107212048089104) (lf 8560054952304818077732) (lf 14161436819)) (node (lf 92487031319405306755432466) (lf 774704900767711256) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 14698569875) (lf 7600923351756606799930) (lf 14698569875) (lf 14698569875)) (node (lf 8255135803) (lf 990902975072010314) (lf 8255135803) (lf 8255135803))) (node (node (lf 85837127663781805736280076) (lf 107213927137324) (lf 7674692302657953431590) (lf 85837127663781805736280076)) (node (lf 8120639543) (lf 131948912230424) (lf 8120639543) (lf 8120639543)) (node (lf 778319) (lf 738665112055087112) (lf 778319) (lf 778319)) (node (lf 8658034753) (lf 6272640657369000624136) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 11208417415) (lf 3506497) (lf 6936723446222775697420) (lf 11208417415)) (node (lf 88859811120685952352403462) (lf 113262784872526) (lf 1044938474622844988) (lf 88859811120685952352403462)) (node (lf 1564855) (lf 1135001672419278892) (lf 1564855) (lf 1564855)) (node (lf 16040943819) (lf 122606552907812) (lf 16040943819) (lf 16040943819))) (node (node (lf 5301985295) (lf 3178869) (lf 8117396136133673811988) (lf 5301985295)) (node (lf 90673421238057828838834188) (lf 8855220860888101011472) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 120960239353996) (lf 9298086850338686091310) (lf 120960239353996) (lf 120960239353996)) (node (lf 16846332147) (lf 1044957721445335096) (lf 16846332147) (lf 16846332147))) (node (node (lf 85771907383428) (lf 107214061027352) (lf 8560118002699601379364) (lf 85771907383428)) (node (lf 33538661834773) (lf 927836086473162776) (lf 33538661834773) (lf 33538661834773)) (node (lf 65426781003799) (lf 8855419045659984740416) (lf 65426781003799) (lf 65426781003799)) (node (lf 68727329366109) (lf 1004423677276291154) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 121508719730829) (lf 837765199141748782) (lf 1044926380263669798) (lf 121508719730829)) (node (lf 12886417590) (lf 7084324429206577840156) (lf 12886417590) (lf 12886417590)) (node (lf 106994141370981130044981282) (lf 936823495659749384) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3326211) (lf 8560054936911655288840) (lf 3326211) (lf 3326211))))) (node (node (node (node (lf 1597573) (lf 3244315) (lf 7453331357280361742344) (lf 1597573)) (node (lf 1826977) (lf 113262784528436) (lf 1098971775352274986) (lf 1826977)) (node (lf 9224227823600260169882) (lf 1080949679992504348) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 7047258149) (lf 122604942295052) (lf 7047258149) (lf 7047258149))) (node (node (lf 2885902347) (lf 3490127) (lf 936825695555420172) (lf 2885902347)) (node (lf 860197) (lf 774698303697911824) (lf 936857579513495620) (lf 860197)) (node (lf 1728707) (lf 8855364991469339918380) (lf 1728707) (lf 1728707)) (node (lf 7449927727) (lf 1004400584578973734) (lf 7449927727) (lf 7449927727))) (node (node (lf 5435957257) (lf 3359103) (lf 936830093601931284) (lf 5435957257)) (node (lf 855780147877691534) (lf 8855274904083629555728) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 8781650092016033906830) (lf 1080966172666970164) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16980549875) (lf 122609505796164) (lf 16980549875) (lf 16980549875))) (node (node (lf 1946378251) (lf 878297595318222876) (lf 7748542328248197529636) (lf 1946378251)) (node (lf 1499191) (lf 5771788312) (lf 1499191) (lf 1499191)) (node (lf 138003407790235) (lf 119853210615894) (lf 138003407790235) (lf 138003407790235)) (node (lf 1153060609204125884) (lf 6567671468958578475016) (lf 1153060609204125884) (lf 1153060609204125884)))) (node (node (node (lf 1409392645) (lf 3457321) (lf 7748569334452799012872) (lf 1409392645)) (node (lf 6509830169) (lf 1080971125167358006) (lf 97863783186482) (lf 6509830169)) (node (lf 68723839311917) (lf 9298086840443081441308) (lf 68723839311917) (lf 68723839311917)) (node (lf 7986798663) (lf 860278798225293332) (lf 7986798663) (lf 7986798663))) (node (node (lf 9887652990688889487364) (lf 3440987) (lf 738671709997269012) (lf 9887652990688889487364)) (node (lf 129204361732267) (lf 6862891436130552741904) (lf 9003056058540317540434) (lf 129204361732267)) (node (lf 1712327) (lf 819750793317351470) (lf 1712327) (lf 1712327)) (node (lf 7584211053) (lf 1098983323579875366) (lf 7584211053) (lf 7584211053))) (node (node (lf 3422724115) (lf 79168327147536) (lf 8117315080136474017828) (lf 3422724115)) (node (lf 368657) (lf 1080943082923016208) (lf 368657) (lf 368657)) (node (lf 1974481) (lf 1080983764853276724) (lf 1974481) (lf 1974481)) (node (lf 66528306077753) (lf 945864779774967878) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 15944730714125) (lf 1135014318951071772) (lf 7674611237864660615206) (lf 15944730714125)) (node (lf 9076653869361651925142) (lf 981890277923356696) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 16980353243) (lf 1135039055815180400) (lf 16980353243) (lf 16980353243)) (node (lf 2023647) (lf 9002677715489687502856) (lf 2023647) (lf 2023647)))) (node (node (node (lf 4764803079) (lf 3424567) (lf 8559955859918876213260) (lf 4764803079)) (node (lf 1351717) (lf 107215269396544) (lf 936849882932084792) (lf 1351717)) (node (lf 864795044787617948) (lf 8855220876281263800364) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 13282196226605860044900) (lf 1044957719029415956) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 10537246853) (lf 3309923) (lf 6936777493816350752788) (lf 10537246853)) (node (lf 59926403964965) (lf 774698307187736592) (lf 59926403964965) (lf 59926403964965)) (node (lf 12175328519691862294538) (lf 8855274920576303972398) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 140753663541456) (lf 1004417078058942514) (lf 140753663541456) (lf 140753663541456))) (node (node (lf 29139004465171) (lf 107212048171024) (lf 6936777502612443775012) (lf 29139004465171)) (node (lf 133602945163411) (lf 927827290380009496) (lf 133602945163411) (lf 133602945163411)) (node (lf 2007251) (lf 1080966172667281466) (lf 2007251) (lf 2007251)) (node (lf 16980598971) (lf 122609103372362) (lf 16980598971) (lf 16980598971))) (node (node (lf 103914386186389) (lf 1080958476085461027) (lf 936839987327434790) (lf 103914386186389)) (node (lf 66524816023605) (lf 119854821228568) (lf 66524816023605) (lf 66524816023605)) (node (lf 12987084341976450695248) (lf 1004400582565707784) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 17249050865) (lf 747672309497905160) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 1122313) (lf 3195205) (lf 6789167508031340363788) (lf 1122313)) (node (lf 1035927981531652258) (lf 131954482479190) (lf 8560199080687033729084) (lf 1035927981531652258)) (node (lf 96718788228421268288241696) (lf 8855256905078282829868) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 15772246187) (lf 936838887815766052) (lf 15772246187) (lf 15772246187))) (node (node (lf 13892722831) (lf 3252619) (lf 846758098370002964) (lf 13892722831)) (node (lf 103915460010125) (lf 837748699420852240) (lf 103915460010125) (lf 103915460010125)) (node (lf 1695823) (lf 1135002771931185198) (lf 1695823) (lf 1695823)) (node (lf 16577880243) (lf 891816086688284732) (lf 16577880243) (lf 16577880243))) (node (node (lf 3691192343) (lf 113262784528408) (lf 7305757420083579682852) (lf 3691192343)) (node (lf 64324987412501) (lf 1080958476085461016) (lf 64324987412501) (lf 64324987412501)) (node (lf 12618104422856248573974) (lf 105561170116672) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 114852675792889672658419772) (lf 1099000918718709842) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 8117414157133615939724) (lf 95663283527726) (lf 9002812842170206535722) (lf 8117414157133615939724)) (node (lf 94902964506261946789871642) (lf 774704904257503260) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 1876163) (lf 1044940126038065160) (lf 1876163) (lf 1876163)) (node (lf 3178765) (lf 6936777487219280986120) (lf 3178765) (lf 3178765)))))) (node (node (node (node (node (lf 155653) (lf 3457297) (lf 801715507710803976) (lf 155653)) (node (lf 270351) (lf 95668451147822) (lf 7674692304856976687146) (lf 270351)) (node (lf 103916399648923) (lf 7084333436405832597532) (lf 103916399648923) (lf 103916399648923)) (node (lf 1892515) (lf 1098953083654234120) (lf 1892515) (lf 1892515))) (node (node (lf 9739988966106397196292) (lf 3162439) (lf 828739301813977100) (lf 9739988966106397196292)) (node (lf 3825524773) (lf 1135026965952036954) (lf 936852083834486844) (lf 3825524773)) (node (lf 1153027620231151800) (lf 837764096744439852) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 68727060930605) (lf 1004423674189283364) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 13892968591) (lf 3506553) (lf 846758101054357524) (lf 13892968591)) (node (lf 103365704188044) (lf 79171280076816) (lf 103365704188044) (lf 103365704188044)) (node (lf 61028197556295) (lf 95665565466670) (lf 61028197556295) (lf 61028197556295)) (node (lf 2007157) (lf 1004423675799896124) (lf 2007157) (lf 2007157))) (node (node (lf 12282159239) (lf 131954482479128) (lf 8560136017098110894116) (lf 12282159239)) (node (lf 64325255864357) (lf 864786790262095896) (lf 64325255864357) (lf 64325255864357)) (node (lf 67626072694859) (lf 981897974504931406) (lf 67626072694859) (lf 67626072694859)) (node (lf 139105067245757) (lf 1099000919389798492) (lf 139105067245757) (lf 139105067245757)))) (node (node (node (lf 1204363) (lf 3522845) (lf 846751503984590856) (lf 1204363)) (node (lf 1826967) (lf 131948911951907) (lf 828760195219259442) (lf 1826967)) (node (lf 68723839311931) (lf 837755299040804892) (lf 68723839311931) (lf 68723839311931)) (node (lf 7852564517) (lf 945832893937762316) (lf 7852564517) (lf 7852564517))) (node (node (lf 11476770955) (lf 3195219) (lf 1098955282677858316) (lf 11476770955)) (node (lf 860217) (lf 864770297587499024) (lf 1098999263142838340) (lf 860217)) (node (lf 1459221259480481796) (lf 1080958476085805100) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 16175194319) (lf 122606687125542) (lf 16175194319) (lf 16175194319))) (node (node (lf 114908697043081) (lf 3539327) (lf 990873289130475540) (lf 114908697043081)) (node (lf 385069) (lf 8043645186436697161744) (lf 385069) (lf 385069)) (node (lf 62128917192721) (lf 1080969471201902644) (lf 62128917192721) (lf 62128917192721)) (node (lf 8121147495) (lf 127556167467076) (lf 8121147495) (lf 8121147495))) (node (node (lf 10537361555) (lf 864780749122306076) (lf 8560226089090658467876) (lf 10537361555)) (node (lf 93696104730989123407757334) (lf 138546787024920) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 9224371956382669815962) (lf 131949449314390) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 115457138689183988937637950) (lf 630578721870413832) (lf 115457138689183988937637950) (lf 115457138689183988937637950)))) (node (node (node (lf 4630814725) (lf 3457325) (lf 8117513223126915891208) (lf 4630814725)) (node (lf 12953329821) (lf 107214866743354) (lf 9002947954557074407474) (lf 12953329821)) (node (lf 68723570745373) (lf 1080949679992864796) (lf 68723570745373) (lf 68723570745373)) (node (lf 16040911047) (lf 1004406080929234964) (lf 16040911047) (lf 16040911047))) (node (node (lf 95117487743115) (lf 3277149) (lf 8117315071340380995604) (lf 95117487743115)) (node (lf 6862972516324592599178) (lf 702640713149677584) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 15637995657) (lf 981880382318608430) (lf 15637995657) (lf 15637995657)) (node (lf 70926084186193) (lf 1004411579963850794) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 10403094675) (lf 878304191582781456) (lf 6789167521225479897124) (lf 10403094675)) (node (lf 925761) (lf 9298140877041540218896) (lf 925761) (lf 925761)) (node (lf 63228026216531) (lf 1135039055815114804) (lf 63228026216531) (lf 63228026216531)) (node (lf 13872528070710259417144) (lf 108858899685446) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 33537050976269) (lf 819749701120606252) (lf 6936804525309719674918) (lf 33537050976269)) (node (lf 3825655861) (lf 113255469662232) (lf 3825655861) (lf 3825655861)) (node (lf 1810589) (lf 122609505796159) (lf 1810589) (lf 1810589)) (node (lf 2105473) (lf 6936714436824497684488) (lf 2105473) (lf 2105473)))) (node (node (node (lf 79187223900077411688054791) (lf 3440955) (lf 6789140486433576091660) (lf 79187223900077411688054791)) (node (lf 125355869642914) (lf 1135012670153392192) (lf 8560280143281303289912) (lf 125355869642914)) (node (lf 1135012671898615964) (lf 864785690750517292) (lf 1135012671898615964) (lf 1135012671898615964)) (node (lf 7449976939) (lf 1004393987374891044) (lf 7449976939) (lf 7449976939))) (node (node (lf 1140973575) (lf 3244397) (lf 9002812830075578630164) (lf 1140973575)) (node (lf 7315234853) (lf 6715398548333900709904) (lf 7315234853) (lf 7315234853)) (node (lf 14698504331) (lf 8043645202929371578414) (lf 14698504331) (lf 14698504331)) (node (lf 7852679219) (lf 1004406083345154104) (lf 7852679219) (lf 7852679219))) (node (node (lf 10182728842672787832836) (lf 1134996725959720976) (lf 9002812838871671652388) (lf 10182728842672787832836)) (node (lf 1089973376418857106) (lf 85769960259608) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 2007261) (lf 927847082797678656) (lf 2007261) (lf 2007261)) (node (lf 9298289549712696230074) (lf 1004423677142073424) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 88521223348365) (lf 107213927415852) (lf 8560199068592405823526) (lf 88521223348365)) (node (lf 8120705081) (lf 131949449314328) (lf 8120705081) (lf 8120705081)) (node (lf 876645) (lf 105012487815176) (lf 876645) (lf 876645)) (node (lf 3187075) (lf 747672312182259720) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 286727) (lf 3326229) (lf 7453313342881852227592) (lf 286727)) (node (lf 221199) (lf 107214061633582) (lf 9002857878166480322602) (lf 221199)) (node (lf 138001394393243) (lf 8855220867485170778140) (lf 138001394393243) (lf 138001394393243)) (node (lf 1990851) (lf 1004384090159480844) (lf 1990851) (lf 1990851))) (node (node (lf 1138699) (lf 3162443) (lf 9002839847275296391180) (lf 1138699)) (node (lf 319497) (lf 13087211616) (lf 9002956967253887303740) (lf 319497)) (node (lf 1597507) (lf 8043645201829859950636) (lf 1597507) (lf 1597507)) (node (lf 13429788193594314407980) (lf 1044957720103157796) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 1140973581) (lf 3375485) (lf 81371108769812) (lf 1140973581)) (node (lf 25841409253391) (lf 7084369458605781860368) (lf 25841409253391) (lf 25841409253391)) (node (lf 100949364644900102929432590) (lf 1135002771931463726) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 68727597867061) (lf 122608163848252) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 31337759285257) (lf 13087211544) (lf 990882084149559332) (lf 31337759285257)) (node (lf 64325524299797) (lf 1080959575597105176) (lf 64325524299797) (lf 64325524299797)) (node (lf 104576584825608357357961242) (lf 8855419053356566134862) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 141304224522429) (lf 1099005860212703327) (lf 141304224522429) (lf 141304224522429)))) (node (node (node (lf 1597587) (lf 3490079) (lf 990866690986770440) (lf 1597587)) (node (lf 1318945) (lf 8053489699) (lf 8117414167024857743410) (lf 1318945)) (node (lf 33539064438813) (lf 7600923335263932383260) (lf 33539064438813) (lf 33539064438813)) (node (lf 16443547813) (lf 1044912086343999500) (lf 16443547813) (lf 16443547813))) (node (node (lf 11476885643) (lf 3359063) (lf 6789140490831622602772) (lf 11476885643)) (node (lf 1400875) (lf 79171279847440) (lf 9003002008747719229510) (lf 1400875)) (node (lf 56630687883271) (lf 9298140892434703007788) (lf 56630687883271) (lf 56630687883271)) (node (lf 16040911055) (lf 945860936248999974) (lf 16040911055) (lf 16040911055))) (node (node (lf 936828446616682632) (lf 107212047581200) (lf 1098959680724369428) (lf 936828446616682632)) (node (lf 532527) (lf 9298023783451228373008) (lf 532527) (lf 532527)) (node (lf 1513271053890756624) (lf 113256140750900) (lf 1513271053890756624) (lf 1513271053890756624)) (node (lf 7986798679) (lf 7248535620) (lf 7986798679) (lf 7986798679))) (node (node (lf 12550627475) (lf 981891931620196380) (lf 990882085223497764) (lf 12550627475)) (node (lf 135802102669491) (lf 864793387331960856) (lf 135802102669491) (lf 135802102669491)) (node (lf 68725718605853) (lf 1135026961187078234) (lf 68725718605853) (lf 68725718605853)) (node (lf 2105567) (lf 6567707497755597504520) (lf 2105567) (lf 2105567)))) (node (node (node (lf 10000375941) (lf 3227955) (lf 9003001974662858768392) (lf 10000375941)) (node (lf 319523) (lf 1135009371618508858) (lf 846777889579302968) (lf 319523)) (node (lf 103916399599773) (lf 9298239962830412316700) (lf 103916399599773) (lf 103916399599773)) (node (lf 15503777959) (lf 1004411578487455764) (lf 15503777959) (lf 15503777959))) (node (node (lf 11610988683) (lf 3440993) (lf 6567806583544469602324) (lf 11610988683)) (node (lf 8633913991695749628042) (lf 6420241635954756255760) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1908873) (lf 1135002771930906670) (lf 1908873) (lf 1908873)) (node (lf 7584161873) (lf 93465736896554) (lf 7584161873) (lf 7584161873))) (node (node (lf 14161207443) (lf 927831143100301328) (lf 7674611236765148987428) (lf 14161207443)) (node (lf 1466419) (lf 1080943083460100112) (lf 1466419) (lf 1466419)) (node (lf 12470512451469747699730) (lf 1080963973643943990) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 8389615723) (lf 936859779543466058) (lf 8389615723) (lf 8389615723))) (node (node (lf 85835946946058649289785356) (lf 878307491996762156) (lf 828753598149492774) (lf 85835946946058649289785356)) (node (lf 35737953558553) (lf 113257751363608) (lf 35737953558553) (lf 35737953558553)) (node (lf 794719) (lf 666607518017028104) (lf 794719) (lf 794719)) (node (lf 8658067521) (lf 8560027915313891016712) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 13355786375) (lf 3375425) (lf 8560027917512914272268) (lf 13355786375)) (node (lf 3691372583) (lf 1080977167783411747) (lf 9003056044246666379320) (lf 3691372583)) (node (lf 516143) (lf 94564442865708) (lf 516143) (lf 516143)) (node (lf 7449960523) (lf 1004403882979688484) (lf 7449960523) (lf 7449960523))) (node (node (lf 5301723147) (lf 3285391) (lf 7453313349478921994260) (lf 5301723147)) (node (lf 59927477723173) (lf 783705505771405328) (lf 59927477723173) (lf 59927477723173)) (node (lf 14832722061) (lf 9298023799943902789678) (lf 14832722061) (lf 14832722061)) (node (lf 8255332403) (lf 1004417078461595704) (lf 8255332403) (lf 8255332403))) (node (node (lf 10182836931263069331460) (lf 94568939094040) (lf 7674674287159932289060) (lf 10182836931263069331460)) (node (lf 31339638579221) (lf 819749693805658136) (lf 31339638579221) (lf 31339638579221)) (node (lf 134155184259220) (lf 105559559422016) (lf 134155184259220) (lf 134155184259220)) (node (lf 68727731888189) (lf 122609506025552) (lf 68727731888189) (lf 68727731888189))) (node (node (lf 103914386137229) (lf 95668450787374) (lf 9002947947960004640806) (lf 103914386137229)) (node (lf 12886417590) (lf 774704901304713244) (lf 12886417590) (lf 12886417590)) (node (lf 942187) (lf 1004411577682149384) (lf 942187) (lf 942187)) (node (lf 3285391) (lf 765686708007419912) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 1138821) (lf 3473689) (lf 828737105475076104) (lf 1138821)) (node (lf 1319063) (lf 105564055535668) (lf 936842188229836842) (lf 1319063)) (node (lf 9224227824150620029098) (lf 864776894657495068) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 7315726437) (lf 1004396184787566604) (lf 7315726437) (lf 7315726437))) (node (node (lf 5033271307) (lf 3359055) (lf 9002857861673805905932) (lf 5033271307)) (node (lf 7046750217) (lf 1135039060579942512) (lf 1044938474891575356) (lf 7046750217)) (node (lf 680003) (lf 9298023798844391161900) (lf 680003) (lf 680003)) (node (lf 7584211023) (lf 860280998456541222) (lf 7584211023) (lf 7584211023))) (node (node (lf 44531361882121) (lf 3473789) (lf 909808495837659156) (lf 44531361882121)) (node (lf 131403384971431) (lf 9297978747454954586128) (lf 131403384971431) (lf 131403384971431)) (node (lf 8191291231262545068174) (lf 100063611633716) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 13724918087124272316468) (lf 111057050353732) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 10330428900450345598984) (lf 774708756574732316) (lf 7674737337554715590692) (lf 10330428900450345598984)) (node (lf 93091568025198314593337364) (lf 102258474123288) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 138003542139035) (lf 1135020364117311566) (lf 138003542139035) (lf 138003542139035)) (node (lf 9445872513900345000124) (lf 5460866824533992112136) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 1409359877) (lf 3260709) (lf 9002902895471056437256) (lf 1409359877)) (node (lf 6509830173) (lf 138551552344116) (lf 936846584397201458) (lf 6509830173)) (node (lf 35738221977629) (lf 9298023790048298139676) (lf 35738221977629) (lf 35738221977629)) (node (lf 7047274567) (lf 1098955282677751820) (lf 7047274567) (lf 7047274567))) (node (node (lf 24740957921293) (lf 3539287) (lf 7674584206371291693076) (lf 24740957921293)) (node (lf 90068884532266470469812234) (lf 6346382602065745772560) (lf 9003002014245277368400) (lf 90068884532266470469812234)) (node (lf 12027736550504384708614) (lf 1080958476622889004) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1974385) (lf 1044957720237375526) (lf 1974385) (lf 1974385))) (node (node (lf 1204243) (lf 878296495001272336) (lf 747687702660694052) (lf 1204243)) (node (lf 7583834159) (lf 927820696129224720) (lf 7583834159) (lf 7583834159)) (node (lf 16174948559) (lf 131948912230452) (lf 16174948559) (lf 16174948559)) (node (lf 16577781943) (lf 909835982755938374) (lf 16577781943) (lf 16577781943))) (node (node (lf 14698373275) (lf 107212853674012) (lf 1098968476817391652) (lf 14698373275)) (node (lf 135801968418983) (lf 1135009369000722456) (lf 135801968418983) (lf 135801968418983)) (node (lf 1567320846287716380) (lf 131949449314400) (lf 1567320846287716380) (lf 1567320846287716380)) (node (lf 2056415) (lf 8117233999950018412552) (lf 2056415) (lf 2056415)))) (node (node (node (lf 1105927) (lf 3391797) (lf 6051198665889813790732) (lf 1105927)) (node (lf 1368227) (lf 107215269314624) (lf 8560136028093227171896) (lf 1368227)) (node (lf 139101174472877) (lf 7600842279266732589100) (lf 139101174472877) (lf 139101174472877)) (node (lf 8121032807) (lf 1004418175557320724) (lf 8121032807) (lf 8121032807))) (node (node (lf 95118293082253) (lf 3539297) (lf 765693307761541140) (lf 95118293082253)) (node (lf 3020251149) (lf 7600833256674315042832) (lf 3020251149) (lf 3020251149)) (node (lf 12175328519692063694914) (lf 7084387489496965791790) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 1153054011731804368) (lf 122607492431922) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 7748434236364146507923) (lf 981874338628845584) (lf 765702103854563364) (lf 7748434236364146507923)) (node (lf 92487031319406406267060242) (lf 783712100156669976) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 133605361344659) (lf 8855301948771138011194) (lf 133605361344659) (lf 133605361344659)) (node (lf 16980599027) (lf 1004423676739420234) (lf 16980599027) (lf 16980599027))) (node (node (lf 85837127663780156267462668) (lf 981891932693938220) (lf 8560136018197622521894) (lf 85837127663780156267462668)) (node (lf 66524279136281) (lf 138546787303448) (lf 66524279136281) (lf 66524279136281)) (node (lf 1827035) (lf 1004392885984198664) (lf 1827035) (lf 1827035)) (node (lf 8657969249) (lf 6567788562548890320904) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 13355901063) (lf 3522881) (lf 8560036924712169029644) (lf 13355901063)) (node (lf 100617059360903) (lf 1135020368882270286) (lf 103361341325372) (lf 100617059360903)) (node (lf 1564847) (lf 7084369473998944649260) (lf 1564847) (lf 1564847)) (node (lf 16040943787) (lf 891802892548751396) (lf 16040943787) (lf 16040943787))) (node (node (lf 9731956875) (lf 3277173) (lf 8560117993903508357140) (lf 9731956875)) (node (lf 103915460059301) (lf 783705508053106704) (lf 103915460059301) (lf 103915460059301)) (node (lf 13960298636) (lf 95663954772014) (lf 13960298636) (lf 13960298636)) (node (lf 16443662547) (lf 122607895412792) (lf 16443662547) (lf 16443662547))) (node (node (lf 1237015) (lf 13086654488) (lf 828752498637864996) (lf 1237015)) (node (lf 64325524299827) (lf 94563771711512) (lf 64325524299827) (lf 64325524299827)) (node (lf 65426780905495) (lf 981890279936835648) (lf 65426780905495) (lf 65426780905495)) (node (lf 68727329366077) (lf 1044957723190165586) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 6936696433977169445004) (lf 864786796906020910) (lf 9003056034351061729318) (lf 6936696433977169445004)) (node (lf 1573049) (lf 7600833263271384809500) (lf 1573049) (lf 1573049)) (node (lf 1892581) (lf 1004417075240370184) (lf 1892581) (lf 1892581)) (node (lf 3408135) (lf 765686710691774472) (lf 3408135) (lf 3408135))))) (node (node (node (node (lf 1138823) (lf 3375389) (lf 7674692286165279014920) (lf 1138823)) (node (lf 1269911) (lf 5771788323) (lf 6936804531906789441586) (lf 1269911)) (node (lf 1548349) (lf 85769960456220) (lf 1548349) (lf 1548349)) (node (lf 7852630117) (lf 891789698409218060) (lf 7852630117) (lf 7852630117))) (node (node (lf 5033385995) (lf 3178833) (lf 8560280119092047478796) (lf 5033385995)) (node (lf 3825508361) (lf 783705503086870544) (lf 1044949469739221060) (lf 3825508361)) (node (lf 178127595151426) (lf 927836089292013612) (lf 178127595151426) (lf 178127595151426)) (node (lf 7449731119) (lf 860288695038050342) (lf 7449731119) (lf 7449731119))) (node (node (lf 82209907356971112272592904) (lf 3383707) (lf 9002947938064399990804) (lf 82209907356971112272592904)) (node (lf 1071961176664260774) (lf 837748703581650960) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1712209) (lf 102262634922036) (lf 1712209) (lf 1712209)) (node (lf 16980549861) (lf 115455096930372) (lf 16980549861) (lf 16980549861))) (node (node (lf 3959660571) (lf 89620667072540) (lf 8560199067492894195748) (lf 3959660571)) (node (lf 31339772796967) (lf 119852807651352) (lf 31339772796967) (lf 31339772796967)) (node (lf 9224371956933029675210) (lf 1080983764853276758) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 1056887) (lf 6789032397843495747592) (lf 1056887) (lf 1056887)))) (node (node (node (lf 2483134469) (lf 3162411) (lf 8117504215927661133832) (lf 2483134469)) (node (lf 4362346513) (lf 864793393975787578) (lf 1098976173398458418) (lf 4362346513)) (node (lf 68723839311901) (lf 1080949679992782876) (lf 68723839311901) (lf 68723839311901)) (node (lf 6912794663) (lf 1004393986301149204) (lf 6912794663) (lf 6912794663))) (node (node (lf 9887652997286160605194) (lf 3490139) (lf 9002749779680795328532) (lf 9887652997286160605194)) (node (lf 102815948431499) (lf 7084252365015470014480) (lf 9003056064037875679324) (lf 102815948431499)) (node (lf 15638077639) (lf 837765192095268910) (lf 15638077639) (lf 15638077639)) (node (lf 62129856913489) (lf 1099000915765919782) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 5570207763) (lf 89619861766160) (lf 8560036937906308562980) (lf 5570207763)) (node (lf 925741) (lf 79172890968080) (lf 925741) (lf 925741)) (node (lf 1712273) (lf 119854821228596) (lf 1712273) (lf 1712273)) (node (lf 13872528070710259515496) (lf 990900776048754758) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 51129237069845) (lf 783720904101576748) (lf 8560054953404329705510) (lf 51129237069845)) (node (lf 9076653869361651826838) (lf 105559559241752) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 14832853149) (lf 122604673818632) (lf 14832853149) (lf 14832853149)) (node (lf 1958111) (lf 6125057697579801018376) (lf 1958111) (lf 1958111)))) (node (node (node (lf 2617368583) (lf 3506487) (lf 666609717912698892) (lf 2617368583)) (node (lf 3557138469) (lf 1080969474624847936) (lf 945857082321043512) (lf 3557138469)) (node (lf 1135012671898730668) (lf 783720901215895596) (lf 1135012671898730668) (lf 1135012671898730668)) (node (lf 16175145191) (lf 81371108990996) (lf 16175145191) (lf 16175145191))) (node (node (lf 11610988677) (lf 3342691) (lf 801722102096216084) (lf 11610988677)) (node (lf 59927477723179) (lf 8855211853688846254096) (lf 59927477723179) (lf 59927477723179)) (node (lf 99740291233317385788735498) (lf 837765196256067630) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1153054011731804368) (lf 1004423675128807474) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 15944596496389) (lf 1080953530431176720) (lf 801730898189238308) (lf 15944596496389)) (node (lf 133603213598867) (lf 85767678558232) (lf 133603213598867) (lf 133603213598867)) (node (lf 1728661) (lf 1135009369001033786) (lf 1728661) (lf 1728661)) (node (lf 16846315739) (lf 1099000918181838922) (lf 16846315739) (lf 16846315739))) (node (node (lf 121506572230805) (lf 1080958479508570156) (lf 1044926379994939430) (lf 121506572230805)) (node (lf 3825639449) (lf 1135026961187029016) (lf 3825639449) (lf 3825639449)) (node (lf 12987084341976450695200) (lf 828737102455177224) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 17249050817) (lf 7453232278088559411208) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 13745036271623) (lf 3227973) (lf 6936741460621285212172) (lf 13745036271623)) (node (lf 1035923583015338118) (lf 13087211606) (lf 909830486070214716) (lf 1035923583015338118)) (node (lf 106115557171361) (lf 9297978762848117375020) (lf 106115557171361) (lf 106115557171361)) (node (lf 1126030764498567338) (lf 936838888822538276) (lf 1126030764498567338) (lf 1126030764498567338))) (node (node (lf 11745222795) (lf 3375481) (lf 7453331363877431509012) (lf 11745222795)) (node (lf 846771849111306380) (lf 864770297587728400) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 44535523139655) (lf 981880382721572910) (lf 44535523139655) (lf 44535523139655)) (node (lf 16846315731) (lf 1004411581171810364) (lf 16846315731) (lf 16846315731))) (node (node (lf 5838675991) (lf 10939449368) (lf 7453331372673524531236) (lf 5838675991)) (node (lf 33538930286629) (lf 94566053412888) (lf 33538930286629) (lf 33538930286629)) (node (lf 1794139) (lf 1135012667535917120) (lf 1794139) (lf 1794139)) (node (lf 114852675792889672658288700) (lf 1044957723861254236) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 8117414155484147122316) (lf 107214061355054) (lf 6936804527508742930474) (lf 8117414155484147122316)) (node (lf 94905178124558541550665754) (lf 8855211860285916020764) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1876131) (lf 1044909887320743944) (lf 1876131) (lf 1876131)) (node (lf 3244301) (lf 801715505026449416) (lf 3244301) (lf 3244301)))))) (node (node (node (node (node (lf 286725) (lf 3178773) (lf 9002812823478508863496) (lf 286725)) (node (lf 516129) (lf 107214061436974) (lf 8117414162626811232298) (lf 516129)) (node (lf 138001394393267) (lf 7600842270470639566876) (lf 138001394393267) (lf 138001394393267)) (node (lf 1990891) (lf 1098953083654496264) (lf 1990891) (lf 1990891))) (node (node (lf 9731907719) (lf 3211591) (lf 7674674273965792755724) (lf 9731907719)) (node (lf 2617548809) (lf 131948912312355) (lf 9002947960054632546364) (lf 2617548809)) (node (lf 9445602264933595545760) (lf 9297996777246626889772) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 68726792429613) (lf 1044925280483270692) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 7600842263877932630150) (lf 3539321) (lf 9002857866071852417044) (lf 7600842263877932630150)) (node (lf 1433647) (lf 1080943082922737680) (lf 1433647) (lf 1433647)) (node (lf 43435743043599) (lf 1135002771931267118) (lf 43435743043599) (lf 43435743043599)) (node (lf 68727597867123) (lf 1044938474622804028) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 13745439023113) (lf 8053350424) (lf 846766897147379748) (lf 13745439023113)) (node (lf 64325255864341) (lf 927837185984806936) (lf 64325255864341) (lf 64325255864341)) (node (lf 50033349713947) (lf 113256140816462) (lf 50033349713947) (lf 50033349713947)) (node (lf 139105067049149) (lf 127550597431391) (lf 139105067049149) (lf 139105067049149)))) (node (node (node (lf 1335435) (lf 3359007) (lf 9002857859474782650376) (lf 1335435)) (node (lf 1564815) (lf 131952334995508) (lf 9002839868166017318962) (lf 1564815)) (node (lf 33539064504365) (lf 8855274910680699322396) (lf 33539064504365) (lf 33539064504365)) (node (lf 6778560549) (lf 1004418175020449804) (lf 6778560549) (lf 6778560549))) (node (node (lf 13624254603) (lf 3227987) (lf 6125057704176870785044) (lf 13624254603)) (node (lf 860169) (lf 927820693310210064) (lf 127550597431364) (lf 860169)) (node (lf 1630279) (lf 94566053756972) (lf 1630279) (lf 1630279)) (node (lf 16175194287) (lf 1004411579695415334) (lf 16175194287) (lf 16175194287))) (node (node (lf 114909770817677) (lf 89619861889040) (lf 9003001981259928535060) (lf 114909770817677)) (node (lf 4362461229) (lf 864770299735310352) (lf 4362461229) (lf 4362461229)) (node (lf 1513271053890756686) (lf 105561169854516) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 8121147479) (lf 127550328922180) (lf 8121147479) (lf 8121147479))) (node (node (lf 10537361547) (lf 878307490923020316) (lf 936838889694953508) (lf 10537361547)) (node (lf 93696104730988573316399126) (lf 864791188308672536) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1810525) (lf 1135039055815114838) (lf 1810525) (lf 1810525)) (node (lf 2105595) (lf 9002641686692668473352) (lf 2105595) (lf 2105595)))) (node (node (node (lf 9463472261) (lf 3309873) (lf 945830695786921992) (lf 9463472261)) (node (lf 12953329809) (lf 1080966176089964602) (lf 1044932977333436466) (lf 12953329809)) (node (lf 106115557187757) (lf 85769960816668) (lf 106115557187757) (lf 106115557187757)) (node (lf 16040911015) (lf 81370236354580) (lf 16040911015) (lf 16040911015))) (node (node (lf 9731940491) (lf 3318163) (lf 8560036929110215540756) (lf 9731940491)) (node (lf 8633913991695816810658) (lf 8855139796094808195088) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 1908945) (lf 95663954493486) (lf 1908945) (lf 1908945)) (node (lf 8657969261) (lf 1004418177033715754) (lf 8657969261) (lf 8657969261))) (node (node (lf 12013707411) (lf 864780748316999696) (lf 6936741473815424745508) (lf 12013707411)) (node (lf 925713) (lf 1080943082923098128) (lf 925713) (lf 925713)) (node (lf 50033618214931) (lf 138546787582004) (lf 50033618214931) (lf 50033618214931)) (node (lf 13872528070710125199416) (lf 122608834936902) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 51129237020685) (lf 878301994438541356) (lf 828753595465138214) (lf 51129237020685)) (node (lf 31339772813337) (lf 981897974504865816) (lf 31339772813337) (lf 31339772813337)) (node (lf 16980353181) (lf 127558314950719) (lf 16980353181) (lf 16980353181)) (node (lf 8658067577) (lf 738665110243147784) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 9597689991) (lf 3506491) (lf 6936714439023520940044) (lf 9597689991)) (node (lf 125355399856260) (lf 1135014321366990912) (lf 990893080339775544) (lf 125355399856260)) (node (lf 532543) (lf 927836086473228332) (lf 532543) (lf 532543)) (node (lf 8255283307) (lf 1004396186398179364) (lf 8255283307) (lf 8255283307))) (node (node (lf 3154255887) (lf 3260781) (lf 6936804515414115024916) (lf 3154255887)) (node (lf 4094009357) (lf 6862972500923845558288) (lf 4094009357) (lf 4094009357)) (node (lf 8634058124478159274122) (lf 864786792409727022) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7986896979) (lf 122607895085112) (lf 7986896979) (lf 7986896979))) (node (node (lf 10182836931263069331474) (lf 1135014318145765392) (lf 6936804524210208047140) (lf 10182836931263069331474)) (node (lf 8929061901273685835922) (lf 1134992876326060056) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1810581) (lf 8855365002464456196160) (lf 1810581) (lf 1810581)) (node (lf 2072701) (lf 1044949469739343952) (lf 2072701) (lf 2072701))) (node (node (lf 103914654638229) (lf 1135001675037114412) (lf 8117504232420335550502) (lf 103914654638229)) (node (lf 66524816023577) (lf 1135039055815114776) (lf 66524816023577) (lf 66524816023577)) (node (lf 942181) (lf 74773166587912) (lf 942181) (lf 942181)) (node (lf 3219847) (lf 9002758780282980319240) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 155659) (lf 3375385) (lf 7674674271766769500168) (lf 155659)) (node (lf 188431) (lf 1135002774548742190) (lf 936842186350690346) (lf 188431)) (node (lf 102816351084699) (lf 783712105122873372) (lf 102816351084699) (lf 102816351084699)) (node (lf 1990819) (lf 1004392886252634124) (lf 1990819) (lf 1990819))) (node (node (lf 1006739467) (lf 3244363) (lf 7674692288364302270476) (lf 1006739467)) (node (lf 860199) (lf 138551552344160) (lf 8560280145480326545468) (lf 860199)) (node (lf 565315) (lf 864785692898099244) (lf 565315) (lf 565315)) (node (lf 13429788191944845590572) (lf 122606553235492) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 1140973577) (lf 3391869) (lf 1098959680724041748) (lf 1140973577)) (node (lf 61026049810447) (lf 819734303461523472) (lf 61026049810447) (lf 61026049810447)) (node (lf 100949364644899552838074382) (lf 837769590141796404) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 68727329300533) (lf 1099000917242314812) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 84626873552489231146975240) (lf 138546786885656) (lf 1044925280483311652) (lf 84626873552489231146975240)) (node (lf 64324987297813) (lf 95665565057048) (lf 64324987297813) (lf 64324987297813)) (node (lf 104576584825608357357895706) (lf 981897976518230094) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 139104664395965) (lf 1099005867393450088) (lf 139104664395965) (lf 139104664395965)))) (node (node (node (lf 7158066364012550996100) (lf 3522847) (lf 1044909887320522760) (lf 7158066364012550996100)) (node (lf 2214830105) (lf 10939727924) (lf 8560136024794692288562) (lf 2214830105)) (node (lf 68723570860077) (lf 864776896805077020) (lf 68723570860077) (lf 68723570860077)) (node (lf 134155989721252) (lf 1044957718492545036) (lf 134155989721252) (lf 134155989721252))) (node (node (lf 13624369291) (lf 3408215) (lf 6936714443421567451156) (lf 13624369291)) (node (lf 32438747504683) (lf 1080943082922508304) (lf 9003056051943247773766) (lf 32438747504683)) (node (lf 12027736550504854511682) (lf 1080958476085887020) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 16040911023) (lf 1004418176765280294) (lf 16040911023) (lf 16040911023))) (node (node (lf 936836693155233932) (lf 734172510832263184) (lf 6567788577942053109796) (lf 936836693155233932)) (node (lf 385041) (lf 927820693847523344) (lf 385041) (lf 385041)) (node (lf 1712335) (lf 1080977167783411764) (lf 1712335) (lf 1712335)) (node (lf 7986798647) (lf 14966161476) (lf 7986798647) (lf 7986798647))) (node (node (lf 14698111123) (lf 107212853477404) (lf 9003001990056021557284) (lf 14698111123)) (node (lf 101717107859607) (lf 102260353220632) (lf 101717107859607) (lf 101717107859607)) (node (lf 68725987057693) (lf 1080983765390327898) (lf 68725987057693) (lf 68725987057693)) (node (lf 2105535) (lf 6789068426640514777096) (lf 2105535) (lf 2105535)))) (node (node (node (lf 11074117765) (lf 3277107) (lf 1044909887589253128) (lf 11074117765)) (node (lf 352291) (lf 1135014320964337722) (lf 7453331383668640809016) (lf 352291)) (node (lf 139100906021037) (lf 1134992876326813724) (lf 139100906021037) (lf 139100906021037)) (node (lf 9076870068535266164902) (lf 1004413777510744084) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 86321394720901) (lf 3473761) (lf 6789167512429386874900) (lf 86321394720901)) (node (lf 1417261) (lf 774698304234946576) (lf 1417261) (lf 1417261)) (node (lf 127557309087880) (lf 7084369475098456277038) (lf 127557309087880) (lf 127557309087880)) (node (lf 111225898279995991999184976) (lf 122606955888682) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 12013756563) (lf 927848735286345744) (lf 7748398213060121411620) (lf 12013756563)) (node (lf 32439284441139) (lf 9298239956233342550032) (lf 32439284441139) (lf 32439284441139)) (node (lf 12470512453668770955282) (lf 1080963973644025910) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 8389615707) (lf 945866978798223434) (lf 8389615707) (lf 8389615707))) (node (node (lf 85837127537679366701088780) (lf 927848737165393964) (lf 9002839861568947552294) (lf 85837127537679366701088780)) (node (lf 66524816023607) (lf 1135020364117164056) (lf 66524816023607) (lf 66524816023607)) (node (lf 778331) (lf 1004384089891045384) (lf 778331) (lf 778331)) (node (lf 8658034801) (lf 738665112927502344) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 11208351879) (lf 3408193) (lf 738667311950757900) (lf 11208351879)) (node (lf 56628003266567) (lf 1080977171206242382) (lf 1098979471933669432) (lf 56628003266567)) (node (lf 1581247) (lf 1080958476085526572) (lf 1581247) (lf 1581247)) (node (lf 7449960491) (lf 105014366863396) (lf 7449960491) (lf 7449960491))) (node (node (lf 3154239495) (lf 3457393) (lf 7674674278363839266836) (lf 3154239495)) (node (lf 59926403915789) (lf 8043564121643404345360) (lf 59926403915789) (lf 59926403915789)) (node (lf 14832771213) (lf 8855364992568851546158) (lf 14832771213) (lf 14832771213)) (node (lf 7718199347) (lf 1004418177973239864) (lf 7718199347) (lf 7718199347))) (node (node (lf 10537312403) (lf 107213926793240) (lf 7748461263454904713252) (lf 10537312403)) (node (lf 64325255864371) (lf 837764092583575576) (lf 64325255864371) (lf 64325255864371)) (node (lf 65426781003847) (lf 1080969471202082880) (lf 65426781003847) (lf 65426781003847)) (node (lf 70926889558125) (lf 1098992666073096272) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 121506572181645) (lf 107214061076526) (lf 8560280133385698639910) (lf 121506572181645)) (node (lf 12886417590) (lf 6715389547731715719196) (lf 12886417590) (lf 12886417590)) (node (lf 876579) (lf 909801897895477256) (lf 876579) (lf 876579)) (node (lf 3293443) (lf 7674611221371986198536) (lf 3293443) (lf 3293443))))) (node (node (node (node (lf 1204357) (lf 3490073) (lf 9002839845076273135624) (lf 1204357)) (node (lf 1319055) (lf 107215269134388) (lf 8560280135584721895466) (lf 1319055)) (node (lf 9224227824150620029082) (lf 981870486713958428) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 7852597349) (lf 1004403881369075724) (lf 7852597349) (lf 7852597349))) (node (node (lf 2885804043) (lf 3440975) (lf 936825693676273676) (lf 2885804043)) (node (lf 466981) (lf 138551552344184) (lf 9003056046445689634876) (lf 466981)) (node (lf 1630403) (lf 927836087010312236) (lf 1630403) (lf 1630403)) (node (lf 7584210991) (lf 1004396186532397094) (lf 7584210991) (lf 7584210991))) (node (node (lf 2214731789) (lf 3506557) (lf 9002920916466635718676) (lf 2214731789)) (node (lf 131403384971407) (lf 7084387473004291375120) (lf 131403384971407) (lf 131403384971407)) (node (lf 8781650092566125297806) (lf 864793387331960884) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 13724936101522781798452) (lf 122609103093828) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 10330428900450345582600) (lf 878296495806578716) (lf 8560181053094384680996) (lf 10330428900450345582600)) (node (lf 93091568007182266614972436) (lf 105557411659800) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 138003407855819) (lf 1080977168320561230) (lf 138003407855819) (lf 138003407855819)) (node (lf 1153060609606779068) (lf 6051162634893771505672) (lf 1153060609606779068) (lf 1153060609606779068)))) (node (node (node (lf 2483101701) (lf 3326245) (lf 8117477194329896861704) (lf 2483101701)) (node (lf 2214797329) (lf 864791194952532022) (lf 990889780730953778) (lf 2214797329)) (node (lf 68723839311925) (lf 927827291588378652) (lf 68723839311925) (lf 68723839311925)) (node (lf 7047274535) (lf 1099000914021089292) (lf 7047274535) (lf 7047274535))) (node (node (lf 80999653353768227677749252) (lf 3359067) (lf 8117306064141126238228) (lf 80999653353768227677749252)) (node (lf 102816082665643) (lf 6420169578360718196752) (lf 9003056057440805912656) (lf 102816082665643)) (node (lf 13893165191) (lf 9298239971626505338924) (lf 13893165191) (lf 13893165191)) (node (lf 62129856946281) (lf 105014501408806) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1543675923) (lf 783715955024183312) (lf 7453232293481722200100) (lf 1543675923)) (node (lf 7583686673) (lf 9298086833846011674640) (lf 7583686673) (lf 7583686673)) (node (lf 14027448465) (lf 8053768244) (lf 14027448465) (lf 14027448465)) (node (lf 135805928259766) (lf 936857580520210502) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 8043618171440365453450) (lf 1134992876326117404) (lf 6789167522324991524902) (lf 8043618171440365453450)) (node (lf 7010591510958326464662) (lf 927847081589604376) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1567320846489067548) (lf 1135039055815114848) (lf 1567320846489067548) (lf 1567320846489067548)) (node (lf 2056383) (lf 8559955857719852957704) (lf 2056383) (lf 2056383)))) (node (node (node (lf 1006706695) (lf 3424565) (lf 6789068428839538032652) (lf 1006706695)) (node (lf 1400995) (lf 981891934036115520) (lf 846777892263657528) (lf 1400995)) (node (lf 139101174472861) (lf 783720898934194220) (lf 139101174472861) (lf 139101174472861)) (node (lf 8121032805) (lf 990873288258060308) (lf 8121032805) (lf 8121032805))) (node (node (lf 10537279629) (lf 3162467) (lf 9002776801278559600660) (lf 10537279629)) (node (lf 7315234859) (lf 774698306516647952) (lf 7315234859) (lf 7315234859)) (node (lf 12175256455500754599946) (lf 837765193974366254) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 140753663541480) (lf 1004411580500721714) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 1220629) (lf 981891930814890000) (lf 9002776810074652622884) (lf 1220629)) (node (lf 102816619585683) (lf 85765396856856) (lf 102816619585683) (lf 102816619585683)) (node (lf 1089990970752647314) (lf 864793391090106426) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 16980599019) (lf 1044957722653294666) (lf 16980599019) (lf 16980599019))) (node (node (lf 85837127663781805736230924) (lf 94568939520044) (lf 846767996659007526) (lf 85837127663781805736230924)) (node (lf 4362543157) (lf 119853210615832) (lf 4362543157) (lf 4362543157)) (node (lf 1827023) (lf 1004393985495842824) (lf 1827023) (lf 1827023)) (node (lf 8657969217) (lf 6789149491433807593480) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 13356032135) (lf 3547567) (lf 747674511205515276) (lf 13356032135)) (node (lf 127005875364007) (lf 119859854393430) (lf 1098981670956597308) (lf 127005875364007)) (node (lf 1581121) (lf 819749695953223724) (lf 1581121) (lf 1581121)) (node (lf 16846250187) (lf 1004411579561197604) (lf 16846250187) (lf 16846250187))) (node (node (lf 9731956871) (lf 3309941) (lf 828743702544842772) (lf 9731956871)) (node (lf 95119232770189) (lf 9297942718657935556624) (lf 95119232770189) (lf 95119232770189)) (node (lf 14765605004) (lf 1080959575597432878) (lf 14765605004) (lf 14765605004)) (node (lf 16443662515) (lf 1099000916973879352) (lf 16443662515) (lf 16443662515))) (node (node (lf 1677910035) (lf 107214866432024) (lf 9002839860469435924516) (lf 1677910035)) (node (lf 29140480991253) (lf 981879282806915096) (lf 29140480991253) (lf 29140480991253)) (node (lf 12618104422856248672326) (lf 9298140903429819285568) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 68727329235005) (lf 115455969452114) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 8117288054694580748428) (lf 878307492130979886) (lf 1098969576329019430) (lf 8117288054694580748428)) (node (lf 1531963) (lf 774704903586414620) (lf 1531963) (lf 1531963)) (node (lf 1925349) (lf 1004418174752014344) (lf 1925349) (lf 1925349)) (node (lf 3211529) (lf 9002776794681489833992) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 1204359) (lf 3391773) (lf 7748479262460251439112) (lf 1204359)) (node (lf 1269903) (lf 13086933044) (lf 828760192534904882) (lf 1269903)) (node (lf 35738222026805) (lf 1134992876326256668) (lf 35738222026805) (lf 35738222026805)) (node (lf 7315693637) (lf 1004411577950584844) (lf 7315693637) (lf 7315693637))) (node (node (lf 5033517067) (lf 3211601) (lf 990868891083964428) (lf 5033517067)) (node (lf 7046897701) (lf 79168327057424) (lf 114356457701444) (lf 7046897701)) (node (lf 178125514752004) (lf 9298086849239174463532) (lf 178125514752004) (lf 178125514752004)) (node (lf 110620845065368920025317422) (lf 1004403883113906214) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 79724190736521) (lf 3408255) (lf 945837292856688660) (lf 79724190736521)) (node (lf 1071961176664260750) (lf 9297996761853464100880) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 62128917192783) (lf 1135009369000722484) (lf 62128917192783) (lf 62128917192783)) (node (lf 138554908754148) (lf 122609640030276) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 6107144219) (lf 107212853116956) (lf 909817291930681380) (lf 6107144219)) (node (lf 93694038668630720082395158) (lf 6442876952) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 8191345281055680184474) (lf 131948912312406) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 1007735) (lf 6936606350433440595976) (lf 1007735) (lf 1007735)))) (node (node (node (lf 4630618117) (lf 3244331) (lf 8560226073697495678984) (lf 4630618117)) (node (lf 6509830161) (lf 878307492936286266) (lf 909824988512075826) (lf 6509830161)) (node (lf 33538661785629) (lf 85769960734748) (lf 33538661785629) (lf 33538661785629)) (node (lf 16040927463) (lf 1004396185324437524) (lf 16040927463) (lf 16040927463))) (node (node (lf 9887652997285959254020) (lf 3539291) (lf 6272640663966070390804) (lf 9887652997285959254020)) (node (lf 129205167038635) (lf 7600761199080276983824) (lf 1099005860212736104) (lf 129205167038635)) (node (lf 14027382921) (lf 864786790262145070) (lf 14027382921) (lf 14027382921)) (node (lf 70926084186217) (lf 1004400584847409194) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 5570224147) (lf 79169333919760) (lf 747687705345048612) (lf 5570224147)) (node (lf 4362444817) (lf 1134986279256768528) (lf 4362444817) (lf 4362444817)) (node (lf 16174948497) (lf 131948912312372) (lf 16174948497) (lf 16174948497)) (node (lf 113643749955258445950943288) (lf 1004423676470984774) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 18143888187405) (lf 878297596391964716) (lf 765703203366191142) (lf 18143888187405)) (node (lf 9076653868811560468630) (lf 1080969471201902616) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 16980353243) (lf 122606552866852) (lf 16980353243) (lf 16980353243)) (node (lf 1958079) (lf 6272631650169745866760) (lf 1958079) (lf 1958079)))) (node (node (node (lf 4764852231) (lf 3522871) (lf 9002677717688710758412) (lf 4764852231)) (node (lf 88255274414894044026257412) (lf 1080971125838446656) (lf 8560226100085774745656) (lf 88255274414894044026257412)) (node (lf 1135012671898730652) (lf 9297942734051098345516) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 16175145189) (lf 122605479493652) (lf 16175145189) (lf 16175145189))) (node (node (lf 11611119757) (lf 3211625) (lf 7674647256766074994708) (lf 11611119757)) (node (lf 59926403964941) (lf 774698308798349328) (lf 59926403964941) (lf 59926403964941)) (node (lf 14698537163) (lf 9297996778346138517550) (lf 14698537163) (lf 14698537163)) (node (lf 140753663492304) (lf 1044957721042681906) (lf 140753663492304) (lf 140753663492304))) (node (node (lf 29139004497941) (lf 1080971122617221136) (lf 7674647265562168016932) (lf 29139004497941)) (node (lf 837769598262853778) (lf 981870486713761816) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 16443482323) (lf 1080966173204283450) (lf 16443482323) (lf 16443482323)) (node (lf 16846315707) (lf 945870277333106768) (lf 16846315707) (lf 16846315707))) (node (node (lf 103914386186381) (lf 1080958476085649452) (lf 91266713419814) (lf 103914386186381)) (node (lf 8120639541) (lf 131948912312344) (lf 8120639541) (lf 8120639541)) (node (lf 106390194929471084095471648) (lf 860288693024784392) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 17248952513) (lf 7674593206973476683784) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 1677795335) (lf 3260741) (lf 765688909715030028) (lf 1677795335)) (node (lf 1035927981061849222) (lf 138551552344150) (lf 9002920938456868274236) (lf 1035927981061849222)) (node (lf 141300197728441) (lf 7084387488397454164012) (lf 141300197728441) (lf 141300197728441)) (node (lf 68727060930667) (lf 1004417077119418404) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 13892706443) (lf 3408249) (lf 7674692292762348781588) (lf 13892706443)) (node (lf 103365704237220) (lf 927820693310439440) (lf 103365704237220) (lf 103365704237220)) (node (lf 61028331806795) (lf 8855419035764380090414) (lf 61028331806795) (lf 61028331806795)) (node (lf 16846315699) (lf 1004413780195098684) (lf 16846315699) (lf 16846315699))) (node (node (lf 5838659591) (lf 13086933016) (lf 7674692301558441803812) (lf 5838659591)) (node (lf 33538930286613) (lf 1135001672419213336) (lf 33538930286613) (lf 33538930286613)) (node (lf 51133398278219) (lf 1080969471739166784) (lf 51133398278219) (lf 51133398278219)) (node (lf 114852675792889672121417788) (lf 120953527566399) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 8117414157133615890572) (lf 981880387217866798) (lf 828755797172748330) (lf 8117414157133615890572)) (node (lf 94905178124558541550600218) (lf 774704905868115996) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1925351) (lf 1044957718224109576) (lf 1925351) (lf 1925351)) (node (lf 3260685) (lf 7674647250169005228040) (lf 3260685) (lf 3260685)))))))
set_option maxRecDepth 524288 in
private def p39694 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x17d49735419833a0742a0bc23511aa0744412c877104950563ad8414a82717342f054118d461a84308540f919a24064818900a81703540fe4fb5a0463e8c0e28fb69f43502c7d081c903963e527d0cfb5038a3e82a06c6430cc1502e7d88f9f038e4082a04c06b0092022aa03c6110cc24dcc9ab44a3891e010c0ac84a306a250160998878a8071ea43d88790a803123c02181692756128a9ffc25300d64fcc017824301ea069c11540c98096094c03593f3005e090c0d380c903e94ff63ed8792a7f726340418962a7f31f6c9ab93e50c214fde24c867b0c214fd65f080831691105e2388416a7e7012c9f8c06b01154fbe33580930be60acc46e884390d6210a9f6c01b0046022a9f5d3e527cd4fa600f808aa7cf01ac13f53e58c96191c3e153e3856e10521a8c25106a14f8619b8ceaa7bf1d6c20b53578fb64d5a9eec7dd090d4f6e8f0803f20f14f6612a864304f510662388418a7af11c43ad8418a7ab06a40fd53d38cf602c416553d18f8e1c343be53cf84860354097432188ea0c829e6c46f048a120a134c2530c5a09a29e5d07f20fa0b5c849507f85d20b4c83f53c9863a4f1e35786ab0c214f16127809305691f9616f87e48a23139c28884f8a787046408d8f9c9a2b0f0c9e193c51a220f9c68a53c5879a0f5469353c387862e8c5c983cf172d4f060288172a0eb0a9c1469074a77f3f94147904ea77b1f243be53bb854e0a348ee5069892619c483493b8894300fc25053b9849e027c15a53af84a60bec9d747e58c3e19ac247824f012600fc3f253b7918e22029dac62d0e3d20d609e8041071e4c7441a8168a767231c40553b1809e098a9d7c04f04d14eb624781c726464d449d5c883101b21ac40653a98bee17e43b252dd8c9a4b729d3c7dd0f2d4e9607c812ea747115c9d0c7dd25bd4e7e3e6847aa73b17343ea85250bbd4e6e12392dea733123c250c61f09414bae30e92eaa72f4bbc41853958266201a9c9c4970bae12e29c8c09f056504ce484884a825b04cc10b812ca71f094c0288266a71b0cc41a28ae8a71703ec0955389a712189431092aaa713464430e9192a70f0a641469134a70b054c2ab43a388d60e8a9c1c039094202143fbc7f710f54e0631592e6a6ff00e42504071892e01c408284b8a6fb00bc970835b07754dee31582f726f3013c973537791964dd6488881ea6e71d5c3aa8610a6e3091c07c8130a6df19cc359536d84aa09f296ec25525b94dae237848aa6d318a43305367892e091c098807101f612e29b2c24702654d8e0cf858e8a2f175c0828516a6c31d742a885a0a6bf21cc468c8d311a14d7622a8792a6b70134980802ea6b31d4c0d083fca6af1a843e153558e02054c1b1535381f207fe123812883fb07f410981fea67f17cc99f868ea6a30dec09d816a8fef242c3fb534f8d4e1b6a9a6c38b05da097a9a5c7db0f2120ce34688e510654d26456891d101d4d1e3b9868ea68b00cc08a80baa687221443c449d891e12729a0c5f3267f238c48488d6a67b1b0c345533b8ee61c5a99cc6c1266f19a434544a5891e129299ac66b05be1a2a999c7750d194cc607081d903ca08aa997c06900ce004c993932d881208aa995c4a10d1e4ca643e88e591f62392993c1e90246038241ec7750e2d1fb63f688f50e2d1f9615a883d0fca21e425253258bfa17e42018364911b22344848878a647188c02184a4a6431bfc3b18364a63f04f40b5531d8c4a0e3c12f531b846a08442ee8827123a232298cc4950dc604f42a74835906a20264768808a62f071c060531582fa1c9c0ca87452627205c4698904a62314c4987c6a50db54c3610b821506421ee41de530b8d4e0c82984c46b02f61ca41d2874510b2247447e53078eb21682982c62b04c93e5e7cb82e505c63e927cbcf9705d63f3a981c0a501c11a4632183af00e609fa346c6910bca1a3236fd30102e51b6636c87ab0dbd4be6334868e800f001c00292f8a60305140a1822aa5db0b5c97652ff84a6098a97ec84b121223ca28bc6b10a2d4bee23a831e8f37175c358851a8f331e643d3879aa5ab096496a52f98dca0d4297bc5d70a2d4bd616e92eca5e718ac31692a89117231c4454893912620f2978c909111922163f28884a29719ac334914aa5df242441e52ed800e000c33582b2a5d71dd434748a98fda22a246fc63509651f9e3f388de909f1fb442748878fce221a834c4d90fe2210201bc039006e00cc83452e9911a224e48488e2909b18a48c9431b88ea0c6a3f8c7f1112520e64848838907f213447d883ea5cf094c13452e58f961f5434452e3919e20164788804a5c306140c1802ea5bf11bc24452dd80ee09fa6a5c449048a12225d3c14706c50f0e1e18d4b07c20f245d34d4b8786352c1e38bc087870f6c1e183d917554b6e17282e305a241fa96cd1b505d641c296bc6cd0d9249aa96ac1470dee0d8a969c217043e07ea968c3a907dd4b3696792d125994206840906706f24252968d2d123120dac91952cfa59e0e041b4837d22c91ebe3d787a70352105a968c36f070a456a963d2c714be252419b89f6a58f4b1c504833312bd4b3696692cfa59e0dd41c59158a59f45dc1b89226a59b459c90e837924b14b2e36486cd25294b261ec83db13194b1e19a834912714b163d787ad00de01cc11552c3866a0d2457a449f891e127a960c24108f5) (q (ReplayFast.packedGroup 6 0x4c1e2ea9306a7bb11bc9ee53e784aa4f9a9fbc25727ed4f7e23893dea763094c9d8539d847e4e729dcc67127714e9612393a4a70b1c049c25323891e4c8a990c25926414d662349358a60b094c98253618baa4d82985c47526152136315884ca853014497f431d88ea0c72191c4750645099e129826684cb094c132451b8bae146a162c25705890b2612b82c8858f095c163459d8baa1672273c49909cd2e9e12c8ba68a2b175c28a45138bae144a28cc5d70a310ee623983b8877b11cc1de43bf88e60efa20dc471083510562388414882711c4209427f84aa09fa13dc25504f50a0612a82808597095c165435f84b20d7a1b1c25906c5155e24d855684f3095413c43b788e60eda1ddc4730775352e2388d4a86cf09641b3436184b20d821b2c25906c90b3612b82cc8973125c25c448588de1212243c46f090d120e23784828b4b17542d245a18baa16822cfc5d50b3d168e2ea85a2a813125ca1453d384ae4f4a9d1c62d271d4d5612293a2907709649aa469184aa1a42245c48b08a6205663885e1a8be1324266881489172e8c60e841d1a8e1d2c1178d411a6e17343e585af0e5605f42ee88cd1196240c48888b1121e15e4371877c84c718a438f40079a8e001ca27945b08de2e8c13185e1215a20ec60e8245091520ee0ae8d410b5e45c42b29177288245a22f0cd47000e516c5d185e1183a114c1558c70902b0c9419e94088557350469b87cb047605f4a2f807b099213340ca8819102a21dc47888d51076504c15586cd064a50266a18ccb0d4e1b72519c13b06a24e540b54a2f8262204e037936c8bc308bc23e841d1a8234dc2e687cb0b5e05f42ee88cd1206204c0ca807b01062c242f08d1d088e51822f0c5cd0bba232c488881f08d2067498d81d301c602cc09444e5808e022a131c46f04c644c4272824709151396a048ba284c72e8c23783f108fa51a422481ed03e2076c0ab8a33145e15740b781711a8234dc2e687cb047605f40c8881910ee23542f085dd0a3a16a469e84f30baa4d842d084e506ca1ec4970802f04c60efaa34c157174630741178d411a6e17343e585af02fa1774a33c19128cb2334a31c90310255186638945f864a0cec19e8ccb1612350c2a09370863f09e413f8647063d4d969b293530a82514e66583311a85513e0038a2f28a6516ca27846f05ea122c10b82471612517619783471996350c353831ea8b7515c69354598a7a04b2a2bc34506860cb46a18b09199651562a0934ea8a72e8c5178d4707ea11f4a27808185f6111c2298d1d183a11a40ce822f1a8234dc2e687cb0b5e05f42ee931b119a038c4818813032a01ec0418080a89f31c4982944f28a30c94665544fa89a0cf46a1544584521f0aa1bc31b020203e404551cf8a764d3a47bc53d274922061a38b08905320a4108408182522c22003c081239e11bc2428007010215a48e78d4707e22204a22846f11ee0ea4a1b4881873644cc85783a922b604ec1a88851118e22048bc944780861292a19c16b25fb4eac25251cfa5fa351a425c13d2801202e463880b02d11226314866104fb180438f4081800e28bc6a393b50c5a180437886f70de6099c132938f0026013c0258ba3010211bc9cd8b09090a122404183f1042609141cd8417183a3474218944681032e8c69383f501023f5c8e28083087a2c2460e856528150206517827f04fa0e6c23993e30776347410e8215084a07d492690e7243a128c60e40079a8e473c040800725fa11bc24292fd07e20e6c1d49451231242bc8ad813b06a2212c48488f30e294bf669383f522ce10ec21e842518e2307468e943325f9001e5d1944f08de001c24382472813502458480831f85001ea2783f10752001ca28c8f7288b50d460e48f788de11142188c711a3a4e6c5848489042651141978cca800f0fc41d4839b2312456c38a88f311ee2424463884b1102001c2529178a89f349c1fa917722ce1ddc21d843d084a45c46388c1d1a3a07bc97ed45305f922ce46988b290b7240c42d426380de08aa040d1cf145e351c040805104c6513c69383f525fa50cca2884251a3a0c0ca29c2b7065a332aa28d25924ae1dcc2e29252a5fb28bc02882670bea30749e0843d026a007c0a3925904fe487438a839b25fa0d42a27ca2f00a2099c31585f508de4e6c5848489048a05cc00f827d068e350ca26c6a70dad511615b84128103511469383f50102512e19c8c7081032e8ca258c1d286602040fa80c9848650c2040cba32896307451981a9034a347406484252012493492c80812881512e21e924d24b2439c0ae9440a88b11bca2594450909512e5178c7104c64ec41328013009617d413e935328930cec584544587e20ea41cd8ba308de4e6c58493f30912020c1098245183a51147dd9007094640caa22d445288f40647d884a31ff5511621887751a3a104c17b8fb9288707147d2543984f209ec00985f504cd473e6a39439239e47143ba91cca8831c54252943fa76e23daa1ec13b280150ee0e29076a8730fc41fa8473286f4e6c5848489042e0d1c1978d432616332aa1ac24525bd50ce06a943186862c22a17d3b311ed50b6037942726d950ae3e18319045550a603b864d0971509e08080fd005d509600d85fb25cd508e301802326d950862e687d90bb9507e19d833d1651507623a80f92615506e129804b27ce) (ReplayFast.packedGroup 6 0x34f427a84f909a223c4a4a4d3d8a7a2202240d4750fba351c2408d410f8a350c28e85250a3e2c2469880fb292231c423186851a79527e1a28d26a93b067c2d6949b8e9e163aa4cc41d119623ac3bf87511a3a0cf42238c70a91f21ac48b54759a8651d4a47549789be168aa47cd43000e096ca478d46a8f351e4285549389be145a69ecc1d083a524ca4b8d3d09be06d43b185a2a92f307420e9493292b16e469e5493846a16bc3a7944ea7234e4448b549181b204ba40cc819117d523e3e48347067a0d141988b0918e2349c665824701f20364229812f183a14746a085af046a2e8c2ef548d8a7a04baa45c0f925f5522629d86daa90f012c133547989a213daa2bc71d0f21001e003945728f152169bb81d2a90703e4a2f5481a6be177aa3fc0e90a1551f60ce81d2a8d71f64a35547b81b213e2a2bc007019351d4a2b8d431a4e15049a784550192332aa3ccb0928e70d0c19d9472a8ef012c9f55475868a0cf4a39cd2708aa31c2a38d375102151be1a18d26a8db205c439546b87c621daa34c34506860cb46a18b091996518607c82b728bf1a9c97d545d8d624beaa2dc64327cd2e8e46593751192218420e84471a3a06743a883ff03a60ab4059830094630bec9d8448b915221fa064c32518e1001e5d180071a4e0324a2d8d47091628c2a27c5dd285b1dfca15c8eb1195507e29d86d89a6f14f49d2448b87ea001e2458006819303246a0841d1a8e1f3411c83e308f621cc468887128c650842d385a91a7a06ac69b817d032a064404181571612035c0fb4007800e516a9fcd3b7104d210e421882aa7df01449f5c62b04cd4e7e3f988c8800f001c9cf824526d54f8e033806904554f263f78826a75b084446c539f9a8e001c518ca3118394dfe3528518a6fb007404553658c465102518c46f083a4dac1168217048e350458487cb0b5e0cbc1a3945d0676332c6a182ad18e2111c68e934f033a1d4428e937c800f001c1fa45e18d4a1b52040c74f11e1001e00385e1010128b602592fe8bc309ac229937f18e10206003826b0102184c2f0826700964d922f0cc1d1a8e1784266828f231e188c8d985651a8216bc8d545e1851a3f1c30f8fce89471f2c075c5af0bb902060038d47183a11f41e08ba307e251a41cd80eb01022052075c4a3098613345188a2d051e178474390b9231e465c638815d02b21294031863d088e21e468e88390fc606746a08d3704e603ac3e585af02fa4c6a251c22f083a0a342f08fa918e2111c7e38d1d094606743a883fd1a82219c3e585af272323442ee538d8a821b629b2d45f18e20bec17a936516120d1c1978d4319964e0e353831ca6ff0c9419e833b1996350ca0e8b08a6fb177c1ff936390d22352155c1530e020d92003c3c1000e351c9b18ba308a631c41e082aaa6c7307420e8ba3045e35043e585af0bba232c47593510ea234742238814a6af02cc09653518efa18743bf534784aa4fe299dc47528554cc60269330a65f093c9f7451189321442995c47326f94c6e2e6931aa64f0074997531d891e4caa18fc255063d4c5e23a93c8a61b09549f55309891e4e0a960c255285941fe173907ea0d300ec98b49258c3a4cea491c61d268d24861ea9308923f0ce4a0f491d8eae4d5a48dc09f20d1244623a93e2921f0d1c9c6490b88ce4e7a41ac24b10692426247937e9207010c9d648fb8ce24e4247ac7df0db523c62e7936291df086498648df8922237a469c0412639231e0239326917b010c9a842b5849e0ad2159c24f0565137624984dc8bbf17342ef44af892212ba25ac49109690e9623583a484e7093413944d9892613621d3c46b074d0e8623583a0873f11ac1cf425f8496097a1aac25106a90d4e128835290ef119c960447b88ce11ea2a6c4950a9912c624884b0896712442594549892a15222a5c4950a95163e2e7858e8a17174c285458b8b9e162a40dc877103521d643b887490d321dc434485f90ee217a40cc8771031084646982109047234c411489b91a6226a435c8d31179205e4698816802321ac008484990d6212241bc86b106d200e43588028ff321ac3fc485390d6214a3f7c8c70fdd200646388009157231c45548ed91e223ba44cc8f111312116478884490af240c42b48b1920622c2475c911121d22e648888b890c72444431485592222152417c91d105d1fce48e87f2916f247445b48ad923a22b244ac91d1129218648e886090b3247442c48dd91da23d2462c8ed1189068e47d81a2918723ec46148a191f62282447c8fb111d1ff647d87fc8d3f242c34f489f9216227a416c90910591f8e48487e29147242445147a5924a1e9246dc91f0f49236649187a491af24843d2482f92361e9234fc8eb0d3d17ce46c85f2905b235c2f9482b91ba17ca413c8db0be508464168210903720bc10847f5905608423f9c8270421068e40d81a280cb1fd403240118fe600423f7c7ef00211fae3f580108fd31fa400847e38fc6004240fc2350b9a177c4658911103e06740e8890f0ea21df4464891d10c20dec1fe534d849618749a6440188d210021fdc46907f50ff623483fc87ff11a41ff458d8b9e16322bbc5d10aed15e62e885788af717442bd450f8ba6143a286c5d30a19135e24984d689b7124c26d44d5892613522a7c4950a9d17762e685dc8bb717342ed542184825082a0ac4712829))) (q (ReplayFast.packedGroup 6 0x75a58ecb1d25a654b46bf553586360b04970553386ae509aa98c50b11332264467552f81be11349ea552d868e2caaa95c73306c954a60d2816f03ed549e2a195258e0a15b284ad0950226409aa48c1812921548e42a8810aa3f051c1af54c38bba50aea15877ca92317442348731069e0e8ca2ec85f0f494b4ea2e8b4d25a6530aa16c7cb28594b4ea8f896312c2171422980df25be4b4c0fd81fd0f5606940d38171005e5244a90c32104ea0fc2a8fc48308a6530aa2ec34728b95476a138320aa37126c24c859ea92f0414190545d97ca36d4003945d047e1f2c2e287a7292e36bc2d4874f0bba233446488cb28c6215c475877f0efa546c6af844903524f543d7848303f2037c1a683c102ae32d41728390aa3721849ac836f06f6020c0cb55198e620e8aa4bc1ab047e1714a4b85a30b42365c26885430a4203a46d2817d2826233446488b1112a15e43d1850aa8bb4b7c229945ca897145c9e98d30963b2c745a483472895545600f8172a8e32d0c0ca4919a8e2073244bc17d1232225aa4fc1af0455523e24081d2a8df208c433544b963a36d25a1d4630fe92c7658e8b431866312c56495151a820d045ff4b43963a51bca258b4d16562d0ca478af4a9271864252548f8656527c56f4b43969a16bc11a87cb1a822b7c342948f166a147ca6488cb11d61dfc3a78b430b724acaa47d4930a2e2d0c268874f11e2523c3bf544b868e512aa8bc4d1016613d2a25cb1d289635faa81c04d01c1207e2d7881e963b2c74a815515866e303a6a3c2b925f52c763e580070b5e351c58e819d046a2ac40af81d12a274dd446585dcaa1f0ffca87858e9a8f16bc11a87cb000e0d1c6af8751103e14846a38d96aa2311a443087f307fa05d41a683baaa1f21ac4334d47833a04640e9881d10c20ffc1568d311a8d51bea37950395920d1c625546f8a3a1f2c00385af103e51bc5a68b2b163a527ca61c33d15bd527e22394c329230cc457a546f8a3a1f2c00385af103e0d1c6bf8d5f2897512ca2ec33b1969512e22394c31a8f0cbc68447f18a1a142c31a87f109b5350e1b0835f029e4d826a0c447298534c6082945c9a4f00fc68ec4a518e302ec60ec80311052c2644184a491031fbc42040079a3a2c240038c1d1a8653c46938c711a3a2c240038c1d1a8653c469388810a3a04b4a81944a98e30364a254c1da93e347458488810a3a001c12394e925be35046a387ab0a3e34c407d8519026204bca4884c501ae31c460e84452595347668e8d432a1e34c4352946f1102147447a550f910214846a0538b81ae4e2aa86c04927c600baa84c049298f4f8c0455453843e04c29e7d37503a5347644085251a812206a639509279e220400394f128a634746a155099102001ca8494e91a4e512c44080d91102531c09680072a1253a46939503068a350aa85c62d04c954266a38c1d298e001ca298c71088a5414942868505ca350c8bf86d92a0f18ac9bc5505a11e0bac94254539102531c00380d9025a540c6a19453293d540e18294770db1514e44094c7000e4e94a789452aa034b841f854ff9172232aa7ec1d3298b208c4395431a9561292440c8812862349a665c7db269d220658488811a861f7ca63832f269e332aa61d4c5056e4b7c1098217298553ee3d98d3ca9f3085c96f54f7915a2324a0954f584ea0d5c01754f380d600baa78c7df27354f5e15b93d6a97b0674a5e54ef834a069c01754ed835a08aaa63c53d298d52f621894bca9d705ec0ca54e9848e4e82a73c1ab03f553960d493d6a9c706940b781f8a9c3504ca328196a9bf1d6c3cb54dd8d3a142a37dc6fb0f85536e12294d98fbe4b7aa69c0df29a5535e0288268a9ab014497354d38b9207f418293a30f3153463d58320a99f21cca66c8d128251fc63f88826a997067421181d28d3710c434d54c78a76531aa64c5af0f96177aa63cb09068e350aa62c2b70f4e1eac20c821f1a79530e69e94c18f661062a5fc19d297b1d441ff54bb8fbe1b72a5cc8eb10dd52de44d88d8a92f06aca4b54b58a5e524aa59d413296351940ca54af81b605c40fb54ad86360c8435582caa95720dc44154a9857619f2a53c47b28da0652a52d2e107794d463b185a48e5f0344062802e8d371d440ce84690b5e1f2c11a85cd1192232c430937511d60ffc1fe81d103a61dfc3be9351012619ac372813b0d16238c9778133105a0acc1a8872f0d3620baa4cc72f06a151fe34a947ea8d31d7ca34547381ee04c2a34c1ad06ba106aa28c0f91a7b0adc97d4ba390422466a318190904b139c27a4481904a2462064c1a10ea60ffa003c481000e1f6ca3980c91611001e5d180071a4e12041a18d3d0a7e2c22a24c1a10b1d4f3e6938d3d86720cb41a18c7119962c2407c93ce9747001c232845f28d2349a003d499000e114c638944901ae31c49d29450902b1f7c9a740079a82351c69e8c1d046a1f2c2d785df09021f7c003825b17462052a51c06b26d934f6a4c84810fbe350469e8b090a424c446984d3d89021f7c003825b048e34f440a54a1898a04c2a4cc53b090150b6a1685dea92b190c9b6547582fa065269ec4472922036447a934f01ea0c0435082cc8903350ca4f84811a86114c68ec33d18e112066a1949f183a3504a3a87dd1a8e16bc11a87c51a8612042ef88c9293222dc3428c71088e2e8c68e8a310ea2) (q (ReplayFast.packedGroup 6 0x1ef43d68b5d0dae2f4a5aecbd10bae2f143de87ad0a3e1f541a38331068a2aa45c48bb9273651442298b9b083a11545d78b5d103e2f52b17d4b90ef958b60a48556ac57051c9e0562989364e12b13c7cb0f0158963b181b50831588e33496218c3e57aa376c6ed0ea20d4aab3d40f0bb94f1629a851884df2d7cab38b6082ff0fdc16540ef8c86582a032c093049e4bbc9e282b3092a228c3f1854f0a9a05fc077826f095a4d644318064ac3f587c1bc837b1f51587e7d6838f1f8158762f6854e8fff20243ff48ab91562142b0dc38d038a4c7ab0cc7590b39585e300827eac2b04540605613812a02eab07c0952c1d584631a805b0965583e33484d8ac1b19ac16f93c4ac170ea413f56098eb61e4ab03c3a906c5581605780b10831580e022825eac03122c25255ff88621c5aafec8530e8157ee172825eabf30504377854eabef003c1a955f58c4e57ce02284a4abe319ac347485390ea241a415c853105537461468dd080bb093404b805d00214e5609d804302d24e541a855ef85160abaaf3d5e711d21a3aaf6c66b0d1557ae25295e9a6521a2aaf3d3b726455796012835eabc70a0c157483d8dc620f2aedc73b0e29206640c81949d1319ac4914dfb812a15fc26d42af9d120a6c15795ab2bb63a2414c8dfaabc34edc24e55df8d860bac34555d791d22004ae1543984aa50e2744c2af2b563a24aeb82aeabbb0cdc1a48b849d13576c74482a71ba1576e157847308ea4f6297cc77325f1222e4458826908719c442193b8abb30fe463f48e19c762382aebc25508e611d4a1c55d582821f8aae9c17d2ac257469898190ab9f1cec00355cd8c0e1c7aae5cc1d1d29572605282ccab87024c05d55c18cf602c416655bd8cd620b2addc67109b15336a66885cab6f04f4371854cab6b193403b8280ab67189c0228ebaab5b18d425754318d821a2a9d9c09f0ce2136a75dd43104bd3ade42e881703213ace29f812e9d5b34941998cc89d47185499e4e9d8dee0d8268fc4231a3d3a6637287169d2b024c05f4e6388e611bc1f74e3ba76e1292609cc151826109460f4e118c6a344602d84b49a1f1bbc0a0854c906b2e7c5ce85a917490abe238847308de3a747518e631a1e3a641b0883b2a3e56b437b8ead1c7634441578ebb059e20d41f195b29a1f3a8c731847308de56ec75942af88e611d474e8cbb08e2343c7518e6318c20abc74a82c5014a3adc1778e109d6711cc74e846f1a2211d4ae04ea39d3a11cc23a846f2b6a571c74c8ea32b863a74239846f1d763acc71d95bd008656dc68886e506a2214409993b311e605a438a83e72b65571e238847306c20d7c2fc95c5802e099aadbd5ad06f63a62759cebb08e211cc237951f1d6656dc74c55c3ab863aec3118ea2ab87570c73186271d45570e74e847308ea11bcadad5b51a2257061968cbaab7f1b9438a55bd88e211cc09a813b06be3a62adcc8dd0e293a76adc847308de001c1f683d31d393ace75d847308de0144133862b1d66001c1f6873b1d3956e6ad68e9908e611bcadc8e632b770dacad955b9ab5a3a64239846f2b6a3aecadbc36f2b6556d6ad68e9908e611bc9d18e3b06da56ce1f58e9cab63012cad7c62d04cd56b6238847306c20d7ca8f85f90dee005c71d82671d760e3c73155ab88e611d4ad4c06b04f14dfe29c937eab4f10dc48555a588d21d4441755a390b221b237fc25704aa0c7237dc6ff0df50e86394834f07920e82ad0c7510efd351e01794271a8d567e38d871d278d5676a078746ab371ea43dc86d6ab33234443585df0402163aa15c5a90e9e1f2c11a94c9088650aaacbc0ab014213d2a98c23f01d254c4a0947f78fee127aacac72702fa1f4411d8191101e518c40b88ad119a24142bd94130e8a129c28e8651099d564e0da87630b41530e3e594c2ab2303d407b802eab1f06743a883fcab1b113c3cb558b8e6a0efaac4c45325bd4b163d592c50641561e0c083a4ab0b0c84a5687ab1a95560e2228431190556062d781d2aaff05f43938578aafb461c14c9024aaf70fa4abb5579854a0a5c8d85577aaee0a9c14c9172aaef404c14d8fc28f472334467890111da1d143d186ceaaeb035c69b535b814a095c9ad5485846a067c2d594850bb951be11a946eaabf0f54aaf557387aa05ec39483a4aae30bac172906caadf0bac1729064aadb422c1719174aad746c417190a097f316a42d78bf8aad31a143c055678b522d9aab2c74f2859558e11d8194aac31c9c3a0555f82f655620a6c151029a08aaaaec17d2ab1556e5fd833d188955663e894b3847652caaabc7df28a9555629e9370aaa708e421b87cd07b211eaaa8c471035208aaaa7c1a9083155362e280db09f1552e5f485a917b555262e294af2a5200ba6cbc0d70259364e6c98db5169a14846cb4d93aa9214942918d92aa932d2428f8b34aa8f1ac40828518aa8b188c252943f0e2154660c09518aa87032c27184f2aa83547c966553f859202a4052812ea9cb1144a7254498ea65122a37c19d0ea616ac1ff946f03a554f626f84f0aa7717dc00a84e709ed4f5e0d493d6903b040413a8320831f011c070410f8b9a05f49cf9412821b06742348231021e073408681130fea518c0c7410f90422074a3187f3021e063aa4bc6b1292d54e618d8223077d54de33c82caaa5b057c11781d0a5a71d3c3bf4ba39746) (ReplayFast.packedGroup 6 0x1634218817b117622fc42d8869103655cc02e94be9b5b3e3c31184a510fe2374441880d10f204cc24780f11b8e17546d68f7509364e1476f82510dca15647be855d1cb60dec45e813b0e2a08bc0de83510fea16bc38b47f58b9617542eb8d9b1b160604abf80ed11621fd26d6cf8f0c46129443c88a30dc6153c09e8e5b1b5a591e2b38f7cac8b05f411d87cb28ce17726d6c0f11f1e188c252887f11ba1b8c43c88a30a92153c09e8dad1f11590e1f493149b5b169c31187b50f5a17543b987911b5a1c5c388823b07c21f44b20d31500f65652b1ec88d273158ee17d8bc8ac7317dc165563780da4e4ab18c28727463a323f6c7ed10fd583e3119400ac0320240b4554b8aba396a744c2df1d1150be30385569c770cd46804d9d8c3e4c725eec8e9276e12825ebc5d50bae2f56058867b09cd2d9e0a38b5d8dee0d92404c809106b21fc24f4369807604f424a8baf094103c61b485a701e21d9c2b385590aca20d472d8f291eea3e3c09e86e3264621e4451854f0e9e2d747ab88f109da22dc7c48e2f11921dbc0df85dd1b392d761b488350ab23dd42b28f8f0dc6159c72d813d1e524c8c43c88a30a9e067c078874f25e22d746e385cb16ce3da42778e2f1f1206fc3b7960f178e2eee2b8856f0a0e14149d64b6786d2159c72d85651f1e15647ba813d1e52010c9918883101a05a41c78e8d01e220d42218f090a3a545c4c8ca311c5d25a600e80e0906b159c2ac85651cb63ca47ba8f8f00864c8c09e8bae81e30da42b2883481db03b407887e2906b0da42e18be30b8a2d9c11a89691cb63e3c5f183690b4e2d745f487270fa2177441a88cd070e263e480874492d3159c1b448358ab23ca47ba80430c4604f43718e3a86d30da42b4898e86d325a41b48f7d0baa263c137821b044207dc06f8bd516fd0da67be85d512d209bc10d822117ae26441b480df03ed0da67c48f7d0baa25a41378bd713222f742298bbb0f9a0da44c78835083a1c141e0815703da38bca1785a910ee21c42b188571eea3ca41ca95f90c3e00fcb00542f9efa2f742ea896904de07b47178f8917ae26442298bbb03723ca427c861f007e129444188030a7603041a48bde977717545de85a917752f767be8f090ef23e225ebc98f17ab3e2416782e505d63a347178bc98c5a4de25cec2e31d19263e7be8f8f131e2d7e3b98f88932317545bb85a916f1263e5af8e5b1efa17544b4826f173a07b471788351f1e06e45ae85d717ba263c4c88bcf02de2f247468379007a3b7cb1f8f750a8e15fc7ab8bd506ca180430384e7011a007405893931d963d0c16c8e9509561ff25eacf7d12d220d47c78bc91d1a0de476f8b5f1cb617541378b9d03da38bc226840316fe0b647654bc9973a2d7c72d8f891efa17544b4826f03da38bc3de82290f5a1b5c1758be716fe0bd422992fb17860cd45c84b9d9efa25a47c785d504de086c1108f0903f61ddc7c480df05d22dfa5afcf7d12d2055c7c7883506f63b7c5add63f0ad920d62ea883492d31ed43d68791173a3a34b1d8e5b285e3df45ae821b044217542eb862d1f124ebc71781f7038e00ec5af8b5b12d2156c7ba8f2909ee13e409e85450c3e58f45e3c4bb1e852e76b1d8e5b285e01045ce81b908a258dc5ea8f8906ee188476f86f706ca04d40b2880910fe58c25ced63b1cb63df42ea8bc71f1e0e3c5cf8b9d0b562d5a5e3d63b1cb60104125836907823df45ae8dc70b9617542eb870517aa3e241bb86211dbe58fc7ba8495027a552c7a185711e52129443c8883101a05940e081bd17922f5c5e38bdb09561f443a387e3120a03b41084bc9ac76396c5ea83771dbe58fc7ba8f7d179258e2b1fc5d52c512f267be8bc92c76396c5ea83771dbe3e24310804104962d742ea8499270a3dd409e85452c7a3d0caa5c5d728123ad4261954aac7b12542ea85d7095612a479484a510f220b43f18663011a139a5e4c5d716b616ac5e4563b8ad258dab1cc57f1ead58de3da87ad0f2158d622a83f4ac674e8c3c85631894a3ca2aa5c2871bfd50be3da87ad0f2d38ee0b4942f0e2d0da61b487b50f5a1e441b48f8f1efa17546ce954b1c7616a43868b9c9c773bcc3d6821b174a0f6c9b58bc29b3b2f8c5cf870d17c10da61b48bd484df09bc6ce8bd70b5e2f726cec5ab0b5a2f8a5eacf7d0f6a1eb410d82210baa2e7c5ce85a90b562e945ab94570ad2156c72d81f703f23ca47ba93af027a50047c486211d190da67798f7d0baa367471d83691d1a0df41c1836b1e12396c76f81ed0dee051c7178365089a100c76582d916f22ddc2d48b7e86d33df46ce8e3b1de608943dd862d17aa0da41dd94d58dee1c7a1b4c62d29aa38ec77992d51dbe0da478484531a2938ee77985d51c7609bc78496311d1a18b49d78e2f038e58cab18d6351de536767798f7d1b3a58c47469635870658ce2b48e5aac633bcc71d8f090f5a086c31693af1c5e15a472d81c716ca0f6c9b58b589c770dfc1b4837d1cb63b7cb158e8c9b3b1ed43d6879708ae114477982250f761c7438d8d1517aa0eec0b7836497ab086c1108e5b03ee07e49d78bd49b0b188c1c3940097ab0e0c7464bd1ac5215b25e2c3bd06c12ee601f8e3a975f4eac0b24b9ba7323074b0947fd8ffa1fa25c4c5d50bae366c6ce851f1b092d765ae8b7517120cf45e94b898f7a1eb429d86dc96bb)))) (q (q (ReplayFast.packedGroup 6 0xfc24f856f802215bc7be8e5b1e5238bc01f88831006026c05f8ecb012a14222b7c56900c913fe2568f29002238bc01f8065037213fc72d856327823dd40a38edf093e149e24595f889ff00447178065038e13fa256c065095a13fa280c6272c0512b679480111c5e00fc256849f1106200c406809500ca17542bf8f7509364e142b186f51dbe396c2ab813b038e005c0b580bf06ee0b3c1348e8c895b3d5c03284ad09ff15947be44ad802238bc5eb8ecb01263ca401f849f1106200c7c4861f05be19ac05f85ad263912a60dc8172813700447178f29007e071c74a82df1f11018616f805d9d2a30749cc401180ca15947be855b1eea01747b484eb1eae15fc02e8f6909d63d5c5e380650ab63dd479485691cb6010c2b28f7d093e21e4451813d0a9e17c4247888300c2026c25580110dd6179c2f680f11b8e172c04e8f89061f21f4472887f118a0c3c2d985b1045e1dc45dd430f84764b945dd409b80ca156c7ba8f290ad2396c021849f10f2228c09e854f0bda01747b492f109aa13ac7ab405d9e5201942b48e5b008615947be849f10f2228c978855b1eea04f402e809b1eae15fc27e854f0bda135204dcf2900ca15a472d80430aca3df424f805d10f6227c43c88a3110603c4030817d0ab63dd409e848f1b8e172c5eb8ecb049e026c18785eb095a12a42a780110b06025c40d823b046e14a2187c09b1e5217547c4861f17ae3b2c335824f0f7a14743d686d500ca156c7ba80610ad2396c02185651efa127c02e856f10fe231443c80f102fa04f424787051b8e172c2eb8715105a1bac18784ff0b66362c11781bd01da206a27fc5cb0baa175c2ec882f11fa1cf46d7851f1b1d0c3e2ea85d70a02149a04dcf290baa3e2430f8bd71d9619ac12787bd0a3a1eb436a80650ab63dd403085691cb6010c2b28f7d093e01742b7887b113e21fc4628879114604f42478dc70b96175c04d8715105a1bac27f85d9061e1e94293c6b91b1913fe2e585d50b6236a43b886b90f49026e2b785eb0c7212a42a785810f4a1764362852680bb220c43c80f100c205f403285651efa156c7ba85d71e86502475a824d013615fc38a8f570e5a017445a857a8137175c7a194091d6a093443f88c510f2228c978888301e201840be8f2900ca15a472d80430aca3df42ad8f75027a123c6e385cb0a9e17b437586e70af622d4459805d1eae135426d80ed09fe027446c881b0bb208bc2d9405d8bae502475a824d01e201840be8f2900ca15a472d80430ab63dd409e848f1b8e172c5eb8ecb098601746ff818900b2206c04d80108e2b018403285651efa156c7ba8f29091e15fc2a28f5717ae3b2c7c4866b0c3e20b2030cf2900ca15a472d80430aca3df42ad8f75027a123c38280f11b8e1ef43d685cb0baa175c38a8f5717ae029c2758ecb1f12139c7b486d5273217fc2fb8607171221e444185830b022214451854d0bd61b9c3778edf00c23d0ca0493931d6a007c036805d1bfe06340c481871036241c38f83650e865394003815f187d01862e584b5095e018402f85010fd636846cf86c513231cf4434c90111ad1fae11d881b061d1c5679480650ad2396c02185651efa156c7ba813d0afe152c2c3c8a9106914265eb8f56861f14042ec87a4827f018c31e84b282173ad402496311bfd01960328f28817322a43f5406580ca042c05c8ef282173e3c03280431cb615747ba86e30c4603c42b38f7d093a21fc46e8f890ee61c5c1f0871081730114746803f1c5e1eb410d8a3101334b7c1fa40659f1e188c07884a510fe23746d688690a861b8c09f8157027a01943888715071e0e1c0af838d1d1a15b404c876f1f11026625288791146153444185a71e121d3c2e280b9132203c40be88031b8e172c04c8c468173161c0d08f5717ae13b47658f890fca38ba04cc23b0bba23344649463116e1fcc0ca858f0132042c05c406581e23e3c43486e30c46129443c88a3027e04f42a6817d02ae150c6d688831006123c6e3856d00ca1c340af830f1eae161c28448bb847619b63e885dd0b6f503c3a245098b4e172c2eb85c30b8a312461d89b704761f442ee80ed273d0c3e5eb84ed1d963e24717830d85be3a52032c5a701e21b8c31184a510f2228c09e854d0e4e05f443f88dd11062034978813310f6123c6e385cb263e1c5c117819f0e9e1f1c1868745031a0f546ff83510992130c7b48f430a123d5c2c78bd709da22fc4358ecb1f1238bc40d88d9061e19bc3ba86b905be0194281869e8a13175c27e8509263634b2284c09900be13642f78010861b067c48288fd10d6084441788f10132142433684d8827f3e3c43486e30c46129443f88dd1cb604fc45d8716827f2d7c72d8f8f10d21b8c6d68623094a21fc4628879114620e4442848f01e2371c3da87ad0b960f8438685671efa15fc2c18f5717ae3b2c09f85b7045e0c343c88da2861b093c0be87270a8e064440788ad0fe615ec04b805f0fc504fe078823b0fa2590407887d10476371c2e585d70a9a002c09f8191101e205c3f989050e8a1c9439484b51e86502475a830d04e52d7e72d8f8f10d21b8c31184a510fe237438888bb96be591a434cdad1f1e188c252887f11ba21e4099888301e2371c2e585d51eea126c9c28edf2a961bb6372880d0c46123c1bd88bd02761c5c38a822f033e1bb41a983510b5a) (q (ReplayFast.packedGroup 6 0xea41b18361003e100c97d82809e87175c7a14f898caa001a7bec39b07523b5c09d83509eeb010c2528879026604ec1a8957328013db67538f6980d6582a7abc87d11ca1a227a1ced728123a6a794c29f1e11375e2eb8ded2812375a784c5d71dd2502474f4edf853639da5c4c5d717113a2605282c89cb715a43f54e5987520d8271dc6c10d1138be2ea85d717bb029c27347eb8d72368471c47a588ae038235ccbdd009e56bc6bb8e611aee38bc00886170fd62f7435c87bd0f5a13b42778e4f1c92397c36a8e53092619a43608e3b0bae09345368e3d09fa1e9271dd5e1104d38be2ea86e30dca3954b148e409b6308a410d81309aef159c35c4bdd8d7212a42b38e0c973b19a44164b09849e1854ade46b98f6a1eb435c96330d7212a43d6821b161235dc51892df173a4e8c5ee4d779c5638cc3b993a31c6d2f767c98f850ef23c3a5cecbdd0ee61ddc7198b9d1e192f767158f830eea3c145cec2fb03da1192584c6b9095200443de87b50f5a086c11086d728522e745848e2b1f060bec17b86c325be3c1420c8d811ac2107c6a24b9d8f7a08a43d6821b0baa36c43618e3305f60bdc96f92fb1c7635da584c2cf0baa2f7436186cd1c662e747b682fb05ee13ac7868ecf1eb62c24127849309364e142c08ee11e5e1b841fc861910852f763d6821b044236dc6d38bdd2b12360406f82410fb207ec5f38d45083a37fe0be8dc787b2327e0c88c3ba8da11ea5eecdff18992c267ad857f1ef11ae672c8e5f161239843b987b50f5a1e442548e0d0d722f7461d85ab193e035c72f80110f7a1eb436b86c3196e36b619d8b4e993f397c00887bd0f5a1b5c3618c4c9877397c00887bd0f5a175436b86c31b612f7672f80110f7a1eb436b86c31b6d2d9e7178c4c961312a47068bc90d73396472f84a91c1a00443de87b504521eb410d82fb05ee0364722879725f61b5c96f87790d8636046858333169d15be2908c9e8ac700fc252888310060b5408c95c289532c245eb8011095218542b187eb1c7e093c335856f0ab2159472a8e611c92125476f456f802212a42b18b0917ae38fc72c866b05be18542b78e610ab6395461d8e488adf2f747244563895236845848bd7002215bc73386b91d0a39cc5ee8e93007e19ac16f80930c2a4c7425287e510f2220c1fb88a310062d9c05f8e690b5a57e42b18e808d732f5c733866b05be1854739803f094a21f447284e9286239fa2b7cb090952159c0088bd71d1215bc761803f1d921854252887f11ba1ae46d693a31da136b63b987108d731b842c08ec727461b8c6d6456f85be093c008861517ae15742b78f090d723c7c24a8e5b11c6371a35cc0110aba15bc78486150d721b842b48f7b0dde1f9477183f700c93c2600886370c6a3bce2b485868d73123c335824f1d9515be335824f0c2a1ae42478bdd0ade3dcc76fc6e31d974fe425046b98cd60b7c12786151e3e1ae47658f229d13004430a8bd70aba15a47448ec31e3e1ae47918f33049e0b7c3358ecb892a1dcc371933e9d1318545eb84d1007e1294441887d100623947448ec91da20bac2ea85d71246198c273808d004a02fc0dc93c09d1300fc16f8e891dbe19ac16f8093007e18542e585d50bae4c7476584a50ee21dac3918879110621f4977880311ca58341598e952b8650c434584690b5a16bc07386b71b1652dca6e4edf9dbe3e12744c2df007e15745ee8f730dc63b2a5eec48f17ba3a2276fc66b0c2a4c7476587670dc24ed2765c66b049e185424784a510f221f441688e50ca61a2a6d6c6151e663b4401f84a505be19ac43e88e5267912a600884a90c323cba254c4a9007e3cba254c011161236846d68e5f1d1e12a475dd3a31f2512a643c8ebb1ef212545eb8ecf049e2e742ea85d70dc620b433184e7004a220c401805125fe0b3c2548e949d7701442c085f904cd2e762eb86370c6a2e72746c8831006570a72dc66b25de20b4b0686ef0dc60fdc76a8b671e6538be6d88dff8b5636da6e3cf2f1d8636be335933c9b5b12947974da1853600426c7c14702e5363627e813e9a3b10a4aff4c3f82263472584c6e70ace2c22078c0f110f530ee24a86c32bd212825e3c6c32c452e767a394091d712e2631b863516bf3994a048e769613393c724803f00221864252887d11ca397c33495de936f150c2b647eb8bae18dc31a8e3d0f4b5024726472d911a129238ac80f032912ae2a384ab0fc51b9e05984f68d8b0fc41d48e648d73175c31b86350c733a94a048f128be30a6c73940b98926042c0a080b88b0f175c75e94091e9516062ea962c8adf175c31b86351d62502479f45098bae502475884bf00b237e227fc03f017e12b64018b08821715fcafc40f18fce196a04dc29b1d0101960a38364802301940088e2f01e20b3c04d8e5b29ae2e7204dc4ad1e520044717803f00ca16047be855b1eea04f408584a510f2220c97888a31006153c04d85ed1d9637ec284410b80ca12b4008855b1eea04f47948e2f007e179c2c3854e81e312b479480111c5e00fc03280f109fe3a34313856f037217c472d85631eea129443c8883114620dcafc96031dbe0f7496a81471de60ea408581728be315bc79484ff1d1a189c0088e2f007e03c40af8eba8adf3ca427f8e8d0c4e0044717803f0b0215bc25245818aca019227fc0650aca13fc79480111c5e) (ReplayFast.packedGroup 6 0x490c18a82c6abbf4b7ca1a9583068e091caeccab515a210c45705243a4861b0c65b8c83084a3242921d243242a0fe4aec8c82aa430a9c8bf901d0096548218cd5db063247acaef82e9276245fa8f5d5db23d5577e9d891a6a3d70a3c8f5913923a61b0c3168cb70eea47b2aedc7b30f56515a18cc6510bea0c649b694a300ee133a18cc5f50f661ef43d583150632576c20a84192a9e0ea4b05821301464c34009813101c1576e15395db009e011c7e455db862a481415395db2a42560c36192ff234d560e5fe9583196d576636183452bb2490aaedc367062a481406b95db2a410d9e2fc85f50752582c00f8366abb74fc47f790411ffe1b0cae7c3f91905548697f917ea40b481417482d32429481694282d7240902e612880b89087124c4214d478dfe351aa70c23b29c1043e11d810e82030404a9054f584b253d2997c2df265d14463398510a657183499555bd8c2e576a41ec38d107955c60199614aacb16a4ab255318a4254c2ab5d5712ad555a63e49568ab0308d4ac0481f8856207a986d5ab2619537619794dc92fb08d44be4ef38b563bcaac7c619288d562601f84a4a673185499c52c582024b12a57c5c5295d515e2e19456aa971f44490546d85be51b2a7bc7df26d53ca62998f28a78b1a949e254c98862563a9ebc44f27ad4dfe11a94c88943123c25048fb849e23ea469c24b11a521de3ec88769aef055c6bb4eb581f64dfa526c00d1d6926e6109821f025d2686a7b89a1149a108c4dc49a1884a10f44d054f7947a299421889a4a9cb0cb419289caa9bb0c9449954cb84b2095c22e84650352106aa5fc01900365042a5bc6191211527eabb8297054a3f32a36c0930cd60acaa20c62309494c9e05282f900ce01ac99394ad058950c631f86410f854fe6122958887471ca41d14899814a028497d450d8bbe2264286539f835616829cbc383070e3f429c9c7b90f661c0ca08538b8ce6139a9c2c2a32aed03de12180f704554cf699e8377071e491299ed11d06f2437a98ed31d24920e3c870531d86f20ddc89552e58df60d9296ac5d701f608aa4bfc239032125f62d585dc914f25f44bf8610821715fc08585b51186229a7c4c24104722f827bec45529d11aa635486109edb02941654f698f561ecc3c84f438baa527a794c2432715121e12284869de7067c7544eab846a0742754c23503a53a8611994ca9d2f1f44ab04e139eba2f5c7684dfb8dca0d423fac7d1047653dcabf45f1871e0dec734416583da029417c95028137026c0b295b1037b0a9c6f441658be2026e152816507ea00340b28e130fea159432885690fd6010c30c84a510f2026c09e81bd1d2e0a6c45192f1001a161c24886310452086c2ea85d71c1e39a474282a704a21bbc6fd8dd5105a39e403584c90cc604bc273801501153a5e3de82290c5a56bc132801305ea115497d93b50c024db272dc2f525f51fd637b83a906c60d8400f87f49c27059404cc21b0f5a02626e0c8692ac12e2645688fc8dd70a9c6fb41bd837a026e2ad82a71bee56c404d41bd837a1afe31684db809e099a0dec651037a15a43f580430b0e186425288791146003424886310aca0fc41d4829b1d0a39a408582510dde39e4187c82d0cc638ba186cd3b1a7e07063e89484837b0a940b2c2a705363784ad88e6c801b194400687eb0952384c35c8e650aba3abc30d824b0b0e124431881651d7a1b8c7528ef3094a21e44168b891d7105963288e5b001b3ae40de8eaf0b0e3a943288ef30c32129443c81651d62159475e86e303823aa4441880d110a12443188669161220b474b800d0496094446f8e651d3613f475584ef0b861714709961b1d42100c17a84628383161c248863117ae3a5c5848eb882cb06f40ab85a70ada161c75286511de61864252887d11ca220c406887911464bc40de8eaf1e5237042e5830d1d5215fc2a5854f0bda1bac26d84d5013a3ae4187816503822eec35f87710d110c363288ea51de61864252888310060c3443e88e509d638bc7558eb90cc617dc30386c10d121d9c38f430d8b4e384c0e3830c9bf715fcb0e8dfa861b384c75c84f717ae0c3474b41bd9d4a161c24886510c323bcc252887f11ba220c40688790266175424d93851d3609442a18f291b82172c2ac855b1d623af41bd86e503793ca62ea813d02763abcb148e9a9de7010c02286b91cc9000600084a49baf092c469939711f51fd61d487c104523bca376c06b0752582c3008f288b0f161c1538dd6837b22f4a2094010e2e0d440de81c10dda16bc3fa4b5f8bae2d7a5c4c6630cd238bc75446398bae18e22c3c58717113ca61b08ef388060c7a2c3c5d728120a6c2c38e649dbf07b4a814b899dbe161e2c385f5290d161e328963717123d0c7b48f091de639dc35c95b10b0e3bf61c395ce9de72e247948f42971358dc753806b044a1eec1a68b89077609fa5c4d6371d4e4f9c5c4829b1cee56c42c3837b2b62161c30b8ea70dca3df442893b7288e3c4a5c4c6510d723b7a318c6510c6218dc31a8f89054e375cb1b8efd0d721fac5c48f6d1e860de47794f6d8ca218c431b8635054e375cb1b8efd0d722e24794cf291ed358dc7b64efd8c6e18d41538dd71f1218c47538f691712521cad885f90b0e0e1c1c6837b1e123bf47a14f6986ee0e0c7a18f691e113e3e00f83629dfb1ef41148ea71dfa))) (q (ReplayFast.packedGroup 6 0x13d409784d1045a090c23d8bfd10e621ac47885b9195559768c18613016613b406b917d17fa19a4119868b08f623a443993b710464c8c0eb565ba2f21b248bf83470ee6460c27784e920ce45f45cdc03f173559661a3834515a52ee63d987ab0f262ee2b2bd40f2825595612180d702515946637870d19692ee63158bb905d60ba4aefd3b121212ee6a14862b0bee2ee490295df068a4f2c65b55dfa52e49cc8818043068a32dcb11877306860cb493d928f18b61ac427690910942220c2dc880309ce023405d4bb98c561eac96f82472ca2577c5dc92ff009647d43ba9649196d47d68fa828d20a159463159651252d594e0af8c6eaca318ac9399651241254848ea92ff00960a348115651a852440c99188831006010c97f93b10096424481181132b8559261a38ae0a40b18ac6488c950d920d1c90287790eea4af495b912b09de428c0e285c517e5481694b927322064a0c3b9804326464a3c44184ef09d2200c848961324f523b618c92052c9223b4b2891752ca60b4c8aa9521051644fab29d175236a0e0423c87ab090a3192b28c62b24d61eac242965105a64864a90828b23e5594693584791926593e1f48b70ac9318a431691b0ac3b21a43a2560581f20c6aae7cc51086e317a476c7b30f561e4c18c920511da0cf4b0e48ed8f661eac3c98319240a573c4769504a79710dc637507f888631ba476c345232246c4902907f279644fa367c8cf11da1b3a9e5c28d099a3f3a83fc7b30f56548483f92df04261064aef507faa4245542fb86130f660cc4b248c5300721ac4252887925de41fc8cf93cb2c4a581427353cb86ce4f2c63f55cf8f661eac3c9862b28524afc894838d18de18ac1a295cf23e60a34516904eab9f18ac3d59521177248641b395df18fe0fe49235205a52a18ac8c34319a40a0c64ae782a505ae0ba48fe9521051e4712ae7c6c30f56121464895cf0c5a0a948b38c6f086e576c65b55cf8d861eac2428c910f661e4c65b8cb52c9e11e43ba95cf22ed593e361964b98de560e38683db24b1481690283192c960b4c152964f2a4247fa902c319240a0a948ba54f3862a1aca643d58329e610dc20f8c86a9e731fc2158c94a40b1eac31687b30f261214b25920529e6593e14782a5239953ce3d985fb2a4210640d881ad054a0a9c80a804b29e5481690286592c9b0d14649564b854a495ab1bc0f9048604c28f5cc6f23d6320ab19c213043e04a2ac1cc7318c610942188c65286a2fb28f5c429083e47ac5fe53cb87f2458a976c24303e941ce0be94b286330c64b19907325da0ba43669582a5db4bb416b91472a42586a976c5f5051e0a9c8998fc52a42528c8a383070cd63a8c47188e925de4edc976939922f141ce36687b30f5618b43c9907305d2481465b828f054e2ee4b265073ac6e0bac9e5828f276241cab23c13306a54f2ea9093b1279558de36682a7276228b428e812d1f3e046456e5633ac66461cb1b82d322aa5484b185637a30e0a3c1539647227d58ce36687b30f5618b43c996372c3a1ecc3d5862d0f26481414782a71772592aaf4c6e502760d4a5dcc5f90bee1ecca9095e908320ea40a7836286332ee418c561dac3a110421d8445183650d4692561d9a8a10fc2198c4d286a3602ac1c7b30f56515cac155cf8f661eac31687932a0941fe183831511f645525dccbb92b9e41fcb01d60305d20b9c8375603a0ce0bac8c3507fac060ba4173907f2a420a3c83b5603851e0a9cb1982eb279641cca90c5f70bea5482ae7c5f72762573c17482d322aa029416483152c61573e8c382d7228e029416483152c352ee63d987ab2c06573cb0e964f051e418489f8bb90ece1e5c2749135226e00fc89dc6691b392ee63618613196e1de489d84e9226a44dc3348ea3177223a2b27c7b30f5618b43c9828f054e592c3618cb72c9b1dd45168fe6ac9728b47f2561dab9e586c14782a7145a3f62ae7c7b30f56573ca2b961cac8f17dc2fa8fcf00d6528cb0583152bd2458c8aa83f919061964642561dac06591c2fc85f70bea1eac15396490d86587490256498bee17d43d58fcf00d6528cb0583152bd2458c8aa92052bbe0fe41a28c7eac8f17dc2fa87b30f5618b4a148a2d0f260a9cb2386c3240a57a4b05801325fd591e7d2905320623ee401f9323038a0e34441880d100605ac00780beac83090c09455cfac0617d43d987ab2c8218b43c995ceac83461c83382a71f8a528c1838315228e19aca3688931d45573e31696370d8632dc1538a2d20323e7cae7803f09d2588c80d5637854e58ce5169024ac5b04ec6fd56038f661eac27787972c0658b49d896310d8632dc1478779227558c6147913eac5b4ec4b0dc28f2265580e3d987ab09de1e5c2fc85f70bea580cb0d961dabd23e3e1d48f8f2c15586e90295df2c2b0d1c1a2853d15a5580e15393b11f8a011c0358125011557fe1a18c90ab9f409c3b99020ab071eaca82ccb7240a31bc21b84431922352c5fe5205996e320cac1842523d750d46484319863247aca8282e905ce426a8f5d20523d5490e3ba8cb6a40b17dc2fa9243240a548618a936d003a0b22921c5f70bea1ecc3d582a72a4257fcaf492430f2618b427a91a722be4f4c36195cf229957fe3d987bd0f560ea4b05930d00264bfc7e455e98f66105420b83152bc302b416452438bee1eac1b395212bbe) (q (ReplayFast.packedGroup 6 0x59f426391a70f661eac08d9681ad022b3a743ce8709925a428cbc1df01c13a2e198834715993a1e23e84771d0e3a2c3618fcd051a44f2745c84d23613a1eb4886932a425a7c3618fcd22a614f4335824f0d863a1c74586c72d220f0420e86130976465c317918f2d2a12443828565163a59248d587470ed623f4484882f276e1c8c3928826ad3f3f3cb4ec2a72361490e0269242ad370cc45b4569986623142b31c5f70bea598a996d329273101d603a94ad265a0c6ab4bc3af04fd5a46b4b86c92d215a5e8d886cd234d5a563b391b1231e5a4e01c8d9ca99f0904a6756918d864692ad1d5732b4611eab47d1750d8645caa4fc2a3293d5a36b2683e922ea1b24361916d098e45cab36c345191d596e07688f2a48f102405694ac88f30c643d5862d0c56491c23c966d18de596c9b58cb5048a2dec5fe83e102be49b487a870d0ace59e67b48cb6acb718b43158c6f08fa32d497f93b10096596c56e967901062deab36c479248e18ac31687b30f56324463783f5196a0f6cb36926cad174bcc6575679acde4142979c239299d11e6923862b0f564bcc23c936b2c96091497f93b12cfa01440259679068e2a6c55a83df02be43d2b2ec347153511e697984790d92491c3158319083a5964b2692ff276259ec028804b2cf203e4094822d04865a241f090f502be2fcca67965cad130d145b85687868a31d2b42c47d2a094bce18c924725e55a0e052831aacff085c0f49303063559761218bfaa8cf519ca0952f3a8524bfc9d8804b2cba11f4b3f93b125fe012cb2d834715364ec497f804b2cf20d1cb2d87b30f564bccb40c70d28ae5922979c62b0c5a184c97990a32256057c05e8c1d093959fe23e965b2cfb0d1c56f565da5fe012c00b801327621ee4b2c83eb2c66596c10a824308b659741df93252c0a59ee1a2833118a559e61a28331068e31946289353159d59de0c8820b039959d61dd8175032959ce1978c5b0d62326c657852116f65564ae5c17d1949491e23c86c318de18b43d987ab28524bfc9d8828f054e00c40258cb516f659b43098fa71fce40cc7dd952102be1294ae58ff688f30c6423c9246ace30fa45bd52478c56491c93592ff00960a8c827566f8f661eacb36c70d28ae32dab35c7bf0f7a07b436f5669959e0d2463252478c5618b495f85f528524bfc9d891290026012c850904f0226491cb19965b048e090c22d965d2ccf0a348f9565d8bea1ecca90960b0835491e567828d06f647ccb05924688f311e451682a5054e405223cd65d0c5a17d423c565bacb659961118128acc74dc4098966181f61aca9afd42126be21daa67c7d9299e21da23ccc6f28524bfc14782a70026012c8298fe508f23ee2b2ec319145a23b45189458ac97091c9b556158226422aaefc70d24dd2c7658e8cb8aa0b17dc2fa95550d664f2e07d85330261490e0f6913b82e641fe01280e09773170c3c84ba3845e2e8a5cdc0d708c923b61a3865915bd213615393be88f30decb059004863317dc18c88ed177211e417482d7109a580c8b39147014a0b2418a828b2265213617482eb0c56577a23cc7ab063223b45dc84850f662e6c4268c9120fe11e48b986290f26490c8bb507fa2ce1eac2428c9107ae31ba426c7ab177212143d9907f227618a43c9884d2cb941c62db9412909b18a436487790eea46bc8bb91a9109a13bc2749071234200fc36491a90bee17d41a396592c2614cc14583310ff61acc8a092ef062a51b48ab513ba0fe1eac5dc84850f6645cc23c913b192a481638e8792a27745cc36491a50ef246ac27784e9231e41b48ce803f068e584c14583310ff644f4977952128da454a83fcbb90d9245fc3d584852c292e6e3d584850f6618b431587931736324465b8cb520fe11e43ba926ca0ff18b4b254b9b8f5659743d5862d0c562e6c242877524da11e4316942924092e6e315848524aa2e6c64a8cb907b631ca5cdc62d0c564a5c3648b9b0692324c3868c6497374a0c94b8773251e13bc84884e924f62e6c9394bb98f562ee4314862d230a0ba489d93cb192250d45fe907f0e3a32da9e5c62d0c5246143d987ab279632dc3cb8c6f086a17245fe513b97725414314862d230a0ba48c787b30f56597489d8796abb30d1c55a513b8d924694aec906d007e13a489d919cacb717dc2fa87bf2c6604a496a80f90d65576636484ef234954163168629230a1de48d587670d92469417487ab2a0a4b7ca1a8213048e13bc83695d909923f32aecd1850f66044caec828d0832548489e55058c5218b4364961523492ee63d987ab0f262ee4a82965a81831ca43a240bd8182000c05e550585d21eaca8282e90f661eac364965d0ef21dd48d791b32352598496f94350426091c27784cb20e23f4408995d9051a1064a909140acc31b243d582e92cba1dd4b0a91a8acb72ee43d987ab0f2646148c4965b2c060b5c8a385f7014a0b2418a91330f56598496f9435048e063c1468fc4acc30cf4b3083391b01598619e82d7228e17dc05282c9062a44cc3588773230613b48be83391ace0a342778fc522fe13f4262917aacb71eacb2d8cb72cbb59241a2939b1929596e1e087ab0ede1dcc3b4965b2cba324496f8caf048e2dec56e8083065e3f1462d84cb0d6245fcb2fc521193559761a1832d15ba316c07c965d0a3a32bc43b8241290159768c191792cba) (ReplayFast.packedGroup 6 0xf245504d5187aa0f8457c4b139626001c1e38ab08347068c315926a834735440d1926b9f2e0a8cb5b41a38f56592cb3a936b0bea5b1cb3f952111de068c28e926b06762d1c5a68aaf16225ae4aaf526ba4d60bac361908883471eacb2596c72d9a068c26756c7867a0cec9ca8b4cacff59fc84582d523fd5adeab791749aa3354429e891eacff0bac16b907a9aa304b448f439d80ea0e4c18c839d2d8d344e6a880071a260f545d04d519aa20f841e48ba89aa335441e38be4873b5b3c26396cf0c521eac9b5964b2cea28c435882170bee5adc18d967f1eda0134201839d1b260cf419d96cb272b2abc1f08b06873b45b47e491a9231644e485a915f070e06341ce86e527295adea9096b705465b2ab67ca31293f527cabb56cda5ae4984361925ead8f01d41c996c70c565aacb65833d2d895b2e8ba8fc305ae4514a9096c9851a44c2b63c393123e14f418c839300ea28c448f929f01f217ec3dc8131042a090cb6383bb11de031c06994f508b55b1e68a9576ad8b0ce4b61c3e9177d5b06039827ead7f5ae4809828f1fad5ae6153828d239549ae426926aad6b0a8c1458fbcad570ce419e8d7ea0df5ad4837568d88fa1efc3de93f1011602749f1407580ea1334b4656618bee17d49d29661025d529e11c94a6ad2b0dec85451978146465a0d3c1a70362118ab46c07509925a32b18d6312ad5418689f82eb20c159d619e9674ad1b0c6403a85fb0bee17d4b4683f508fa5a5435994a301f604bc023808707e2031cb55569588fa28b42fd87bf0f7a03e49d2804707e25a5411583af2d725402b4ac6b12d295ae60529604ad1b0c641c98075145a5a44b3a94372d1a18baa1bc04727e250dab18d63105d60a3c830506ba34e0bac835407587265ae403a56bd8b7e1e42b5cc53d0bee17d4b5c86b301f604c4123929f867a4a7ab5cd37107e95ac63b38716a2a7454c8d856a980ee4db2b4bcfbd051e3f323f4c0732d2d01d618c83930fd201d2b50c7b30f7a1eac3dc8691267501d603a833d2d5141be8aa82d520dd454e16b915280eb0cf403a86292d620cec5a68b072d725a82b58c33d00ea18a42fb95212d625adc08d8b4d160e5ae48da96bb85ae455ab5cc7b30f561c34a2b8b4ead0703f4b414075ad72247c19e967508fa17d403a84cead730cf4b3a86b12d155ade7e78fbf85ae3efab5ac2eb05ae418ab59d61f1fa15ac68d396ad05d60c54744906aab471f4c11c95a2ad5f359c2908d78ad5b469c16b914cad0b11ec42987448fd31fa418c968507e944a60be817b1a991fa63f4912907265aa628e83c106762c1c5a38b4d155e1f443d987ab0476504c466890128ae2cec5a792478e1a55823f4d129072618ac26785f503474bfcb3a80130d6212e20b0d12d05d6417a04ec21f248e0c6a03ec70d0f8e03a42e982370e82241447e881711360844ad2882f032206542858139013a1d3c0af816100fa068c3f45679836a06ac231567586760c945795673960e0ca46645671877e0fc2a9ac40506c954cea9982232a6954ce3df87bd0f7208aca9983bea23708ec394817b0fa2446a94fc339064a33a2894c33d0725446ea0988cd28c6216c480911a80eb1ac43df87bd097201c400e8074a2370e8c0c8837b0e81211e361929e88f3211c23c4e87869e0e8a423c6cd0d9244a223cd11b0d8644621c9c31908f23a1c423967900f61eac1c9964b15ba32d4b389672872759e426687ab2cf2324465a9671083a1f4c5bd823908f621c442b946300f61ecc3de87b922e60a3c898930d2cea18bc1a6841d0e0a0e4c63756798f5659e4648964b15ba2dec0418fc32ce232d2b3cc41d06860cb456e8c5b01f232d4b3895770c5259e45bd5491a9223292b47c7c70e1a1d02423c847099a0c6423c8e87108e5a3c1fa847d0bf617dc2fa8089010e5aa435994a301f614dc09783f12d56029c2618514ad571efc3dc9501005e0efc0a792d4ad530c6423c8e87108e5a3c1fa847d07e25aa4b0280f90d6202242fd87bf0f7a1324b4a93a50456029497056a98d6211f43d987bd0f561ee41d7933b2d2b021c04485fb0bee13249d2862f01461594278802f035e139ab47cadd065e316cb4a968f286f1efc3de804701164c9ca1b569580d6022c023968f8c5e1324b46c56509f14eb6394817b27594f2e348822a93bf01ac03483be908f3a1c23c831907ea211c23e8c6f196a2dec314950515ba020cb378fd093b71f4411d9412908f11f41e0884716f525a60098968908f17dc2fa88470d66316c19793cb15b9211e65a8c6f08ee1074309830713b6042407c8131069614744238caf276e1f4411d9413119a215c480862f0e0a0e643a38161054e12947e349db8d62326c1838cb513b6277c3498add01063f341478fbd2a423efc7e3968b0a3a32bc3e895592a6253840bb817911f6027c0218880ad17502426756798fa608e423d887311a259e428e968aacf304c465782430bba2ff42d385af2cf15a068d4836f22bd3a1e23c8e872d1a1eacb25968f0c5259f4b4a968122e95a3623c8e872d1a5a22b53c34518c95a56b2e83e92cf95a3eb48968f0992527a743c47906320fd474384cd2d295a961a38adaad2b11f4a829694ad433f441469140ad2b3a1cb509694ad474504853912f86f644bab50d67d0c525a0626386c90f661eac8d483472d015a567e78629236a))))) (q (q (q (ReplayFast.packedGroup 6 0x51e6153829928f15ae60ce8918ad6f4cf4366931da63a51e6a3c966323654cf699e91a9216a0dec8af56b3867a5a62b50ccb1194e1f54839567fa3c65aca743cb11163605ec743567b8ef61e7c3a0514586762d3283dd14520ca0b4483d514585c60b548a2566f833a5412b35c06d0a29598e1bd838f22c15986636870d196521a63a78868acb33f341bc9002ac930ce45df5349a6920652b0fc5af087a4d7aaffc1570ad940fe81f82a705363f22aedc21d077d56760bd83a2a8fb08d4216947ca07f469414c903eaa6b10cca6754818fb2520443b52e38fa24b8aa90c17b2a0b057c48c457b8e4e15ea971c23b25c553b63ea9412a99b05ec0c854918faa176aa3cd31d21712466117891903213186630843517dd4b8ea669572a4834a7cb3d8c91065a316a03ac5fd00e94816026966aa3cf034c97051bf8e520f543a250c591fa55825a1cb43032130ee11c815f086a30ec0c950c1829e08aa6ebc007262a31a2655d313032932363bc877524d131fe2d384f092371f440ca93130e81075e1bb9240832f4b8c08e4075832e075c03a82470a7a59821c9c8d11136176ca0985a7040a51e2040c14f2a6901d60eb80750506567403a829703ae065c3d987ab010232441968c5b01f232bc12087d90a7a04bc27a84f9048613442d38bfd28ae16e465b8cab087a1d3c23d88f1117221ba040c7b30f560d14b3d86b101f2322464787d50a3e14f409784f509f208b412184d10b4e2fcc2ef88c9116e515c2dc8c95010232320ebc19700ea075c17282d11bae0a0c14c891b072617dc2fa8e89294646fa1c9c0d70f56091c96f87b3072508063d5824725be030c0ef8200872731fc1c950bf833e523c9694dd783ae01d419e833904ba349248dcff52a423f923c0c28323ad075eaed8dd700ea0a0c0eb87ab032e32bc12392df052e32dc3e591e717fa16bc3c0846307ee17dc2fa86b301f613ec74487ab048e4b7c06985332cc6528c6378b7b2cd6057c86290bf09da246c86051e78f56091c96f85fb0bee17d43df86931a96030c06781df190631bc10087510d664b54970949118f5478e12d961f1f760ddc8034dd78f56375c3d994569d4359247db4dd78bea01d40cb81d70662035c3d5824725be1074141829b0bee1e043598e8917d6317c62c80fb0a6616bcb3194a31bae1b248f891f3098a13b428a4dd7846a16bc059964723ce47a48dd84ed0c52478c6eb91ec8f03065c0eb80d70f56091c96f84630f0231fe07c80d3018e1eac123964b0bf61efc3de8087005e5404a764781848e54122d1d6790b45080612387ab2c9603e43f4958483af01d40cb87b30f56075c657945719220a64141829717361e020ebc345191e075caed8b9a83af0d14b3d86b11912147c14181d7192a035c1008bf28f030cb462d87d9048232dc05985fb0f66035c5fe843d0b5e11ec438887310b6208c75095811906082c0cc84170832034c1a69521073e3f6463d81232a65080610084432d4d08069bf88cb26ea232444a80b30f661a4cac08ef3041a06640ce8c8d0a1631fcb1284d12a42168c27791d283af1ecc3d5920483ab075410081d68e7f1c343e488211046240448b93d10f021e7c39f4b1d8f7e1ef49709551045652b40d28275005d065e03a8b1d0506065cacec2e525b60b8ca909076832f065c56e8e8b0d62326c14c82972b3a2ff4aaf8caf0a422dec0af8cb50fa25382acece8b05360a5c9359355196e557c5bd8add046e1ac464d8caf0a421f2cace8cb4832f0a6414b8e8b0d62065caff564986ee400a0cbc33d068e0a6c14b96492cb9064e0cb82030325592693593552c921f245678e8b0d622b5456d823b0a3e59f4acec70d2b3a504aaecc20b03a12c76935807504b61eac58e84851626490c14b82992aee40547d7862905ca405c8059437871e56ca58ec0751d1649acaec924305360a0c14c8b1d0c5259bcaaf825d2cb22ff4a1b967f16f559be314829905060a6c921833d068e2b3cb379327286e5974b3fc15f1f6d59be314965988fa17d40ef87e9286e3f8a3f4c7b30f7a1eac3dc87e926752c7614c828305363a2caec926b248659fcaaf825d163a2ff465a966f286e2dec0af8fba963b11f420e847708ae077c58e966f2cb159fe14c828305365764745833d068e59fc1e086b12bfd59fe5678e8b24d611f422b81df2c9259f43869659a86e4144b508fe6ac8f16bc9bf937703ad1cfe361873eabb30f0474586b124d61eaca1a82992bfe557c12e8add16f632d464d8caf17fa057c3e895d8abff4c9c19e83472cba59f45678adb15aa057c3e7851f29c1576629094e0aabf31bc19d8b06a64f0cf4aec4e8bacea3a2c56e832f18b549ae48f96592bfe2b7240fc7cb103d454ea048071063541866978b070a4234fa1cecaa10682344a1c9d45708c50c662e284f683470b5c8a24075834601d41c98319073a18ac83795212d6e0a2c830439d945a55ac15296b68633068c03a839306321eac589891f073a047c09186290c56454c19e96c52d55454e02385fb0bee1efc3de917522ee45a416b91451eda029499383f7080600bc9ad9159026a42b4372932306f6591c43c4b13808e4dacb25937d118d0e7618c839300ea28c41ce8b131aa30a94145913c962754841529152873b45d48b982d7228a54841479130834701d41c9839d03452a865898d51153e) (q (ReplayFast.packedGroup 6 0x168c5fc4ad1840601d474596e10d421a94351815f2d4a5ca4b2e85a70b56529a0e7c1cf2dca080cb7387ab286a10746a5935507825954386823b040601d474586a10d465b74568965d0ea21714a6185a915b206ac9b056dd84063a2c35296eb0e1a08ecb7888cd12023a5c1978c56839f5b740e796e584065b92b99c21325bd5c760149410adbb080cb7341cf84065b8411d83c10fa2598cb2a815f0782080c03a87b30f563a2c1f886a10d4a1a8c0e7841d2e52169cb52965d2da71c6c3c856a5add65b4a0e7c6a30d42057c11d80750f66536410996a52e52177421488cd1196518c9ba81930322082c0e7811315a223b4b2e56a58f66169c9d3565584065b72a76c7c72ca94dbe9b784f087430d3c46688c910b621841d043fb840653b4b4d43a187420c241fd5655846a598aa32d4650bb9556e10e841aa9db1ad4101924129da080cb2a86010d6a181c35982472ab603ec06b8533025d556e101955b2d495956b8e87ab29da592cb2a83f0ae6301340b9572f8e0a57fab2ad6552e395cb612a825907715cae33a8e88a81f503c3a1571d84061ad492056b38f661eac2e18794acc7110cb8e5655a9da080c3d582472ab65a946a5820329da035c2e2965504465232b2ac7bf0f661ef43d587b901ae54a41b283bf27ca4db4a51806f2ca9556e10187ab29da592cb59955b0782598c0af822f0f9e080cb95817d2b2a519c03d86cd26295cae1988c56ae5308bc2ee88cd1196518c9ba95d9abb20642b8ec5af2da31c34b56d71d0bb95a961988beaad4318fc330566386623162aadc33118b953b635a82031d15529e9b08ad88d531ab4354549187b2327aa3cc44317e551ae2a8939ea3d74c4c4bf4c9f8472327a6ebc9c31382184264fc15f086a327a380c25909361c043084c9b8b4a2dda5bac96d12de18424c7c9e313ca184244dc9d713b218423b6d4792cfd142e1e780c084071a9c101926b192e1ac403a850b13c22dec64d8caf19224f1c2e9889b18f632d43ec83e308ce08ec3d987ab0d261ca4b6a8871119a235ca359421083a169c3b68cb70e361e5244dc6a711363292476c359082d226e3538b7b02fa080c03a926b192e27849e386af0f56198465a8727113522ce0ca82a70e89226e65a8c910fb22dec1f1823b07ea0994637957700f6529c48d841d23d61c141ac92cc8f3b1c9c0be823b282652cc46682a7131d1d1e11d96f10b0b5b54466450b84065a243588345191e322411d87d50a3e322ca7688cd1202324c1f486592e4d08163a981a10b19080e47686a7040632bc03a86a70d5e198465a82050d4e2dec11d8c6f0f56091c96f964b078203e4652872702fa556448d95630a3a1c14386880f274a32dc45692050b8626dcabf42058d4e31bc5bd807504ca1abc03d879d26a6057c1008bfc840723b43d5824725be592c1e086b10f661a4c3a38b7316fa2de45ba85d30a3e19643e787270e8a241448088d11166226ca099491040a080c10382350b4e142c2bc88d716a613442c293550b462dda64bc25704aa58123a3c6af00ea1a9c33087ab2c960f0435886930e8e31b464c8cb11946174c32c87cf0e4e1d144808c97262a081c11788d72ab6352c9aa8c810ea232ca64bc07504ca1a9c357807b0f3a4d4c0af82012ab51d1e3d5964b07e21abc03a86a70cc2091c96f83c104ca03e435887bf0f7a1f5411d8747192e5a84a0994e12966196446681751bae24041158743013a0ea4b314c9784761f54366851f193a4c5464b479d8f56091c96f80f900f60a641539353240a42e23a3c07b2aa91d0e3a3879d0e8523b635388ed2d49597649a89330c2123b6353965d0d6208ecb56967d2de2233448087d107d25b441a388ed15ae5c9e3938744ada32b74652955d81065572b56cad52da15976b2e8b7aad4b5a94657567dacfa32d290ad2152d595c961eb95a6ae47041c115571f8e1a1f44b8f572186760c9457a571f8bb65c7646688cb120223ac3a0879f27a15c6e05482c8ae335c64192833919d95c6662f832d192948561729214ae2f12040e8571582fa529a90ad21505a2469ab89c3250672339ab88c43b07ce242ab87c5c509f15c3625384cea7234e44ad0570b920223acb3d52f387ce4bcab3dc70d2cf55c2619c832517095c1e19c832519d55c16649832d18b95c0e62c832d191d5c0614d82831fc55bfe3e594b2ac9f593c1f383db16d55be621e8bfaadef5bdcb7c56fd865a2da2b7dc5410cbe1b62b7cd1a5050647a2517d4a3145d5bde14d828f22715bd6153828d053244f296dc2d11fe941be96d906e8ffb1ff405f56f3aba21d02b23c15f2c8d5bc63e8941298a71f1cad24acd98a62b3419c832515d12b36569832d1599314e19d8343065e314a03ac0750cbe507ab77c2992171591e2219646addb0cec1928ae2add70cbc2908c54add32b6c1978c58adcf2a6c1978b68adcb2b3c1978c50adc72b7c1978c5cadc32ad41978beaadbf4adc14d91a8adbb2b841978c5eadb70c945c656d986762abab4dc33d2d35597619e965c830306042bc56d7ad0652b2b6ac17b28c624040ca82a701815176394846b0f561a4c6a593551ab636dc1a787510f8e51741d156d38476504c465937502be519ca70820b02260732a0bd4170bbd2b562928ad4ada3597c56e56cf97fa0cec56356cb968e0cec6574ad58a3e2b52b63c33d2cf9) (ReplayFast.packedGroup 6 0x1f4411d849b01f21abc3d5824725be10745f88a2b14f61c9c0be879d0a3a4dc49d2807b01660804902891b13661c140af8ba318c7169c2b64bf1867a073a4ecc0750d4e5a840e78a390fa22fc44ec8c63278e125c9f68b73099e0f5428e874698c71a9c93587ab04ae095418d821718c30fc49b54bf18fa21a9c3dc8bf1278e125c9f68b73099e147463083e90f3931864a9834114f52fc612b825504b254e25b9c33d13092dbe19e955e94774c9cb674a39ad8e45124ecc6a713b24f1c19e8a3a93b30cf451c49cd867a36b24e2cfdf053244e24b6c233086a11ea2c2c23f0a42504a240c6010c0e1aca1fdc15f086a08bc23d887110e6518c41195d88743074424093d0840705ec39496f2839f080c4b681cf2dfa2dc20e7c96d04065c141fd80750742073c65789d713b227020e7c1cf12da0e842c289c5138f14fc06b85c909f1271610192408f2b4de4973804b025916163e8823b074225b41fd80750f661eacb2789cd138e2dbc4e2841d18c22dcc38d87950b4e16142ee4b738d461a846eb8c8716e527163e8807510ee21c44808bb90e0a1c6c3a0872913892dce35186a11bae2714a08817b193e26525b7cbfd18de544463d49cd92da593c3e883a107f6080c03a89c7139a2fc45b78b7317da108c6314b6f883a1a8c35087b316de375c62d8c87886a265a5f8c7b30f564d7c2d38bf108b61e5a5f8c87710e222c49af85a725e614745f88c5b093213c262dc7bf0f661ef43dc9411268e095c12c8c5a97e31ecc3dc871b06b21c0c2a185512afe32842d58bf696e710d420f8bf0939b2ff463795cb193d271e64889cb139a27066429410874325b4101970312da593c0e789c704860e844b683fb07de37045b98c9d00ea1ecc3d594cb08ba321c9af85a70b52326c653825304b2183c4e0871f2599532e1fd8dc1193a1a8412182030f66573c979935f0a3a169c2d4953f2a9e532c64d8ca6ab9f0cb4ae74c9d8486272c4e68c6518ea327488d551182f6327a653c243194d0e860e789c7048625b41fd8dc107422dce4f389e919450e861fd81cf12da271c6e08243040601d43d987ab0f722dcc1d0845d190e4bcc9af851d0b4e16a464d8bf904860954a8843a18d42090c3d981a907421074a6592f326be14742d385a92a7e326c20d955b86b250425b9c243139627346328c9d16e54d661dd83b9030a4db26e0c24313ba27846488cb718de10dc653d2f3193b14745fc49c792da1f444e38c73192a300464f817d1951271e3e8823b138e587c5f685a30e4e2fda5b7c359082a578420b49c78fa23194b318bf292db0fec03a89c716f625b44b7941116de321638d8bb98f661eac5dc4b6f938e2dfc1fd8b7b12de25b45bc8b7d0f56073c123964b07822daca768ca316a5271e10189c718ba0fec65a86a5193a03cc658823b0b9a11b43d581cf048e4b7cb2583c1000e37049aa844b17fe32140af819d16de329a6e0c9c70f56073cb25800707f632d44f289e31962091c96f841d078232e46408bff194714fc5fc4c818f96057c2d7972896ef088c0984b6f82fa2d0a4e8d0bd0506432a4e3c7ab00ea271c4ec83fb195e275ca0887b326b21eac0e7964b138e0fec65786a51932174c1018c5908da0f043498cb32cc21f1c4e88d4b19021d446e08ca293a332cc3e3966118da2fec117815f2ba6328a4e3c1cf13a22dba4e2c9c7138a50425b7c7ab15a30fc4b2549d18f56073c12392df2c960f041fd820300ea1ee4568851d16de1a84351953f145e2744a888b7713862fe25bbc7ab1a964d5428e87d10b9a091cb2583c116ee18345fc4b778d461a843498b7728221c344df89c913a611b43a88dc18e4e3702a88c51d04b20efc06b94a7844604ba4e8c6a30d421ecc3d5951113a2529c6eb55118f661eac4cb89952822529e656846326b31c6c5dc4cad8f661ee41ac8c5baab60efa4e8c6a30d421f4411d841d0f661eacb31815f2e52169c2d58c5b13a2326cb6994109937126c24c859d13a927463e8823b13a2574c3828f6898b72ddc656967926c12dbe12389dd13c22dbc5fe8bf981ae1714aa6812f2a5256425b7c7ab2c960f0412392df083a316c2368c6f0fa208ec2e6966302be32dc2258c83033a32940be819112322da640780b30fe6038c0974ad18f56073cb2587d107822b443ce8c6895a31eac0e7964b07822b4411d96f111964dd446694630fa22da45b7935516e61e746544b7384765bc4466890116e52dde4f389e90c212dce38687430a7e194436c4b6f8f56073cb2583c10fa21e745fb4b698f56592c11d824725be10741e0815f0322064c105807b039a02cc56cc53f02592b463e883fb0f3a32920e7c203039e2b322d1c3e72aa61c34afe43a18d421ecc0d4954f082e095c16483592e39073e10196e304065ba40e796e50f56121420e936b042a084c11687d107f601d43d986930f722b445bd8a9b12da25bc35086a50d4650445b985212a62504c1d084d111920f244308b6d07760d3438083590b4a2dbc9ac8b7687430fec5bd86a516e614841018b6901ce1a8c35087ab26d609145a98485083a0854109822d0fa2173403a87b30d261ee4a9894130b4613444648b7f08962dbc0ce83a116da0eeca8887010ea6326a568c7ab090a10749b5824504261f441f08ad08b4710743e887b30d261d9ca768bf50a4254c4b8f84d10b4e))) (q (ReplayFast.packedGroup 6 0x1e7205ac2c717e201c405a820107c2080e1ea8cba8403080c35186a100e22fc416380b5039e01d445994e9083a112c10089ed13de1e76642861084031f443d9815f2e52169c2d58939190a50444f989f1033a0d3c100420380e22fc416380b50fa208ec6648d1319a2057c0bd820303221c1440796b310b2112c1d1834f19b502d69aa81cf00ea1eac05a82472c9653a41e0841d0896099404e879d123227b44f789c092331f443d9815f2e52169c2d58c85297e24e4a08802b02e6246249cc49b09321674500491984ba23be85482d721751e763e8823b0b9a332466d815f08d2067467b817d0f3a24640c8851d16d102d63e881cf00ea1ecc3d586930f723a2c35086a50d4622cc1e083e126d612145718cc10426085420e80b52a620eec0e084d10e02169466248b3839e1f449aa807504ca5bb421f815f2e52169c459844b013a2ee4837871b297e0384013971c91671ecc9d342c7858e1eacb2583f100e22fc416388b311de01d43d5824725be1ee449c89d91946095412c83bf01ae14fca5349d98932171406b853f09e524e635186a11336266423186110a7e54fc5178cac91df1eac12392df083a073c03a8d03181a342c11d8d4b013a336c66487510e1a530c2d480d719fe41bc0d594af25cd22ce3d582c7048e4b7c20e964b17e201c449c822f0f56091c96f964b07822c740dc8463083a01d43e888b31422283c666941102be5ca42d385ab11de3402459c22f0fa253b42d785dd119a518c4808cc30e4e05f445949398782340c6858c8119910b1e5f88071058e0f041f083d50f5612149b58245042a073c03a967319761ee4b9683bb13de556c23142c780e20b1a3f4c5af2a265602163c1cf13b23a2c163833b15e10b1e11d81cf00ea1eac1638d4b286a1074b7687e90f661c3419d8939126e2b9ca08875116e6530c2d48aee858f0b1c0e749d9845e276458ecd07198e1f1c386815f2ba633d24ecc22f039e1f44b7696630fd30cec57b42c786762ada04ec675058d01c65f8809d00e21a9c0e783391af10e46393817d2ba21d1204ec09d00e21a9c5f88bde813b02745f886a700e236d2100c15f02f608bc0c8952110220b8c42a8390813b01c45f887e90f5650d4122936b26aa1a9c35786b1039e01d45458a891b2234fc9e385d313b2353cb5096cb040209949a9825d010e022404e49d98f5634fc122936b078205eca2e47e98f56276412392df17e201c43538c451a7e2c742258d5b033a367c3d5824725be1074b2583c10fd12c7603889d90d4e2fc469f8c4502be08bc3d5964b078236dc3e3870d2ba6367a589c2e505c641724eccbf100e21a9cb6548ef8aa2564a3f4c17d2a0a02cc69b433f8b724d820d3c04f260501c635381cf17e2069cb2486a717e2069c5f287d100e203e44ec860f0c1a073c03a87bf0f56091cb258ba125be1074aaa80870112521cb5083f104ba02749aa8b630a7a4e940599485018e2f64a808f43005d069e35381cf034e0cfcb55435d85ae451a19fc1a717e201c44ec86a7039e01d43d987bd0f560cfc03d80870112521cb6283f50fd223bc986960501f2183c30686ab0f7e1ecc3de87b916262c7409180c71eda00bc1ae814d0e361c0a58ec821039d2c4e07c860f0c1a073c3d98b13104252b401780d706ba06b4232841691df147430787b92656031c07c812f20f60c544774b13839e031c410d56f2ad91fa63e894b3162605f49798d6e867f069c35380752d420fd4132949e834f08ec5f8807101f22764307860d0d4e1abc0e780750f7e1ecc3de87ab0f72091cb2592df078210740d38007163a021c04494872d420fc412e809d26aa112c6258d5f02be067429e93a50166031c0e694ad005e2084b05814d10ae1c0c3828398813b03e4307860d0d561abc0e7809d0fd25814a998f6d2c61069e3d58071048e4b7c20e964b07822fc407c89d90c1e183435386af0d621efc3d987bd0f72069c9aa844b163a01ec0438089067e14749d280c72a0252b4017960b1e8605349c587030f1e13c219fd55902fa0cfc61e4b1daaaa01c20d3c7ab2c960f0412392df01f2183c30686ab0d5e1efc3de955500f6021c04483f1013a1fa411596052a6605d47b695590a3a4e9204ec60f0c1a02740d38315163a00bca348462867f08ecb7888cb26ea1f4419f8d3497470b9416890d496e716f4a354b13839e161617482e122e90cfe11d815f28ce5384105807b039a02cc9a940718d4e073c5f8914517e201c435386b1039e1ecc3d586930fa22c4c5b98aaf17522f2c19f8729177e4dac2428213048a10745b180b50b0a54c40e088cd09a22f6445885a50a8606045e94b738d4e073c48f823b16261f445f880710d4e073c3d5936b048a0cec5638b0716220f540af8b7304052c4e5f880710d4e073cb6c86a7039e247c35381cf00ea1eac9b5848511de5a8418a826516de0f8483d8b132af52dce588817b0e0a1c345a793552d66112c5638e8702be3ada038c6a7039e2fc4b6c81cf0d621a9c1e0926b17e22dbc51c80752d421abc11d833b00e22cec03d872702fa246cab187050e1a203c4e688ad0b865accabf968d0a8601242b640718fa249ac19d8b3b0f3a1474aca84cf02be01c4a0484b9158e0074ac249d98d4e073c03a87ab13b2325c9e38ba32c960f045b9833d15212e8e19e833914bd2dce0e786a716e6) (q (ReplayFast.packedGroup 6 0x573e32696a89777174c5dd53ff80964ffa255c491095555b63228610a0fb1f442ee5067a6521272831c1250db10b6616c906705e20b741769062a0cf55b483382db20f955b6177956caab701acaad55bb894a56862d888c3918621f2ac1c0af0b3206daabdc3e517c1191e323827aa68f4d1c19683451a051b3e3ea86cf0bbd53ce32394f2aadf18acb50556d85be0bc48a35559813e56eaa55d4ab0a0110862108c90a793018c9e451a184ae094c17f513dadea5c04b4b4fcda34223ec8ab4fbd827a583a14ec331068a27d2142c29d050a3f347de82931f850a1689e829f050a3f8a89ed55920250a76ab682a905220a7489e556daada44c414a9172aadb0a8414391caaad7187c30c91b0aabf186c3108627254d556e323936caab30a247eb55338dc61c5a446c88d09b14d1e6bc833119cd28265048a5f066227da504c345065a28223dfc7bf0f661ef43dc9423268d246618a8918a1830964860509b80864d92835c61f2711321e7f482db1f852d8683582e521360b8c83541cfa0de073a5accb6116b2321a613d09105de461216cd09324160b648c34421aa662ff42108c2698ef1c9c63b553f833e16ac755553989be1452a99c4390846320a8f3c0c723cd15de393857696c32d6411c823316c154a606c84f4aa4302cc17e5519ae2e1dfaa89c1490e054d8e9bf93632979544620f8d62a11b405c089908caa0b1c34a80c7d12cae3a5aa7ed46b16593a1e3df87bd0cea0b3474380a904550ff61d1820b07f9214e386955310a61d0aa65c8532d1d421e8438113201d531612b825305f952fe596844315f901f61f0872702fa01f2655c17d19565582075c7c701d551aea358abd08622c5aa56c3e11901333e2d7931a866b333c19a54a7885210ac61a4d57886e10ac6ab547d88860e826aec4431ab951ae212843d157551a636686c9257d51761c4911ca8a7439c90e837722cd4f861209412a65711549d34ccf999e0d2499550c1a18200ba9dac4550b864e9a0cbc1970bbd41c63e8872720e14e460f482489a9335249c88b2b07c22a929c8c3d907b62ac26a4c00715fa0f9c54f4ccf999e35221e7c729079e33da19acb0d066a2c42667c337199d14363e5850ca6bb4d7421b843d15714d76565843516154cae1998cd0866b0cd45725327a64e2b8a756cead06920cdc65f5327960e0cd457e52db845e057cb3b52c38f661eac9ae5227a44e4b0c6bf83331a114b0e96193e0a44f489c5a65251a4a257745528335153949465df8aaf06662e32913d2c31655481e17f92df014a084c6725205a6d608541de516383f6159c0fa51458a7e13d289cc5af272143063df87bd02964302743c0ad1981375e3e9847a9b8349141b891a89b5b45fc9158379250d35d6b0f8be69adf4a1436192829abf42ec1bd91629aab14f45dc4d4f8dee0d8a5b4cb6924a1353607d851495cf2b9c6928d55085230c2686c7d10fa635e2680c5ab1ae933f61bc90e299ef1f4cb424ce58f660be420b8cc099ab0f84a764cc58e4e1ca46a64b59848208d411d8b58998319d41664cbb848603540944cad804a0d92653c7d52e51328e10a966499430dcc9134c9fa4b2439c1bd921c92f325e4964800707ce25d24bcca1714c60f844bc4c9d942e298c3868a669857107c21a843718552dde10a8b7699370114b114c87977a08bc6174bf182fa327a5ecc25704a60c025dcc0d902592dce181841705992da63649256963b10dcac141cd846610d44b694c503992bbe119843529fa25b2573cae71836108c68d4ae7886a107c6134a018836117a051c6f72769028605180a1045527667cb82a72ad5271e96d8fce923319d416448b3869e546204ec0ad045501d6172920a80e3073c038809d00ea5a6cb6d40759232073c04e80712e12091c350853f2a7e1a8c51787ab2c9653c435280750f6609941f888b3138e2ee42e186d920de031c27884cd0ab64e2c098821f0b4122ce29f82470f561ee46a580d711661714097952904460d941df49c7839e01d42318cad064a25c44b986109383084ca29409d839e0c9404e48b3848618343078ca2867f15942ac9392816b087c20d409d813a2fc40388d09016a490204ec071067e276419f8919013a01c46868a0b141a091c4598ca3181d22ce3d5964b1a0a16bc1e0800702be591467c433f9166027603881cf2e0e027448c8071039e0cfc19c89c718090cfe04e89190a7e1b643288071039e5c4c11781cf0f661eac3e8833f07ce10e423d935f10e2169c48087910e0a1d0a19fc07513ea27dc4e0409d80e2073c04e970684030854a53409d813a246403881cf067227d44fb8c050486328a04ec071013a08bc0e78ce71a0e0f9c21c971110e221b442b886100ea28145039411045e073c663815f0e1a0e841cc8cfd05a20cfca5e8cd8813b01c4b8c87d1045e06e40e78075088a16bc2ee88cb11aa4dd4475887504025c4467289f513ee504419f85b908c2027466a920728fa0b7cad04919923201c450081cf06762a72500c071039e2b34459972093b301d45058a0d13810e863a785ad033e0e8249cc70d0fa25ab248cc325039d22ce0e7832501690cfe0da833e8f3b16ac0cf931a858f16e4ac942018b5e1f440e082eb25a502d603880b517e2340c1638075140e1a8c3508a050f3902d6163935500e202d45f88c0d00ea266c35186a11332) (ReplayFast.packedGroup 6 0x5d446588eb119a216c135836d06f60e94ab48bab17ca0ebc7c15721888623ac9ba877f0efa0bac1bd81d4a73b2fa45f087cb047e5cd46a08bb30ea24e7446488cb10c24dd4475972116ca16bc218819d299207443be837b000d4e76b9a8be12e124e745b29721ad865c829cecbe90b5e4dfc9ce851d11ea2f92b9ac33b16f95c861a38be4ae132f84b90970917d15c86b908b6500e21a9c5f286b1179a147cb7e8bb3103e001ab90c0710d4e2f943d593f92e0d5c263538be52e125c761a38ab0ae1301c43538be51efa5c1e1a28bc0adfb35045e0834506862f94a308ab0ad870914b7e4553835e154c2cf56ab8c4e5622b31c46b02f6206a6e8cdd1055d56f61fa83bca74f177ca7f858ea7031f7c24251eb8eb64e9a7c2c4552d513e0e3ef964a87fb10ac1fe409d858a02a404e4f7382825aaa7b2c7b92ab60ef27aac25b216248f41bb910e983b307405e4f3f8c3e186431192be895b12b405e4f2587ca5b0a791c5ff0bee1982782c6030bf61982302c6050bfa1982742c2572cc539be3e9817d23d65c9a715d4110dad379608980ba8dcf0abc1468283051e379473794771e4902fe01d81c5017d1426012801502e508f611c823d1559106624e943f2b7900f671585090a3a106401e8e8526f217dc71784f08833142437380110d9a1ef43d6851d0dba00f47428d770f6a086c1108e2b05ee0bec782841925be07e45734e2b8a1237e628e84f88dcf14243738e2b02323c8c01f803d1d0a37e444188032e3a3bc616793049bf33c8c3738e2b007e127a373cf830a1200f47428f230c56187c37386c910fa23946fc93789dbb307424f4ec980a24e026fcc03d1d0a0b3c17b95ed1d911b9e791861f007a3a1448494771bf114267b28f231dba004430c803d1d0a1ae402184a510fa2394441880310f25c246fc8ef11eaa1b9c7158f3f1d92027c2844f3f807a3a1417b8a2c8dcf3c8c76e80110c3200f474286b90086129443c8883100621f44728ef10dcd1426791803d1d0a3b7435c80431ee600443188619091e093c33887e3105a1424b838f3f1f0a018c04d4ef1a5de3c8c01e8e851dba1ae402180110c322f5c2758ef11d9238ac7c1946d2b860cdcaf6571f849e024c3f15709ae123d92b89c29501355c2676e93c9854e0042778cbd709d63b2471582df1f053b7676e803d1d0a18ac133804f09ed3b76791803d1d0a51dc6fc803917ae13ac7648e2b1f06024c30f82df187d1ffe3ff81689d6309349e4403d9e465c4c6d084cb098a3cfc31380452e123d9401e81092e3e3d5427e84a5110621ec14b8283106e227c7788eb10a0214ac03586430d6a582c9b48edcae3f189c02297092e3d00f67b28627008a5c2401e8f552e3f2f5c7648f83094a21f447286c92bd900f67b284c51e7e00f40238627008a13f42528879110a04fc9f88eb0807b38ac01e97091b420a646fc84cb1eca3c8c31384a51106200c08c971c9dbb3e141bc8edcae3b02ecae180951d922f5c7aa571798e22422b89c2991bf1223644695f4ae175624a1f9532ae130b947c14f73827a04ec7b957078dca1b8c7b9cedd2c7e3dca485c7cd07b6242c438970b10dd5c16371854eae0706bc0aa43fd87920d3c394875107fa23f4b4757018fbe1b5a1fec85910c20ff2a61c5af046a530ab75c21526d522be45c88ae8d5f11d435787c283f7090c06a81fa9b37366c44441b383665baab6cc0472db15bf622994d8a91f523c3be56f5848e120aa5cc77d2972375a6cdd6f50b9a17442e78d9b0a3a54f2b7ac5d10b9a173c2dc8d9a8de71bcc37a939eade306d43b18416addb238caf656eb835e00bab74c7590b495b9e06b84f2a6a306d49a856e58b7658623b0c75d0ec21842b71c6250eee0e2ca9956e181f61462b6ec0390c465b72b63c2a71bcd361e02780e089af174c2e784d68e5b00fc39696c689bb174c2e7809f0ce21372460c3872b79223e26a88c12da522262e985d10b9a361a26bc889110a223c43c84d700061292b63c5d30b9e5b1a712c5611c495b76252848b2db7173c2e886e30a915b4e2e785cd2da55b66053802ead9f173c2e886e32d9e4e62b69c7730b615b3e245854889ab174c2e7866909a956b62e985d12b595b1e04a84d6ad8b173c2e8813d0a95230697888c09c23221470856ad80b612c2b55c6ef06a159262e49648ad531f7424256a5a90e17d4a5156438a4a148c696548184825202a9bc2370106590a858d0b1071e0de486e515d881654da858d0b106f64572b46c6a726165a3418e56978df60d829e5d3cb26155a56041967e8df31bf437c87c2ad1b03f4165568585ea4c12b3bc64304fd14b629688a1914221f2b39c6f30de21f0ab34c16f02e2509a2bdc17d0af54c9eb4a91428b6b4c8c46185b498770f6461d46498c921f0a756cead264d599637f802f284e01ac19051cb85060a5c8e5566384aa0c8ab30c49909ed5976b348c6eacaf1a5c4175655959e0d1c637564988b21e62b18c453273558be21b87cd2c5e554aaffc5c70f3157f63d987a70dad4dce32e865f26e555b62e187989ad7169caff416d8f661e9c36d409b813600420b3c16d000a059a6a9c4972ad930b66168d53086235aaaf0c7d50f963602aeecda91b6e16b462255d985160a948f455d18c32562241ec61d107953ce33a94f2aad7189cab54d0d8f9e3432acec3d52b39)))) (q (q (ReplayFast.packedGroup 6 0x2926118975b074e0d1c524575ba6ea232c9bf834715155d6624c851d09e129c6290852514e1546e24c84f10a760d1c4d9459d8932126ca8d859d043e1ecc97d57578932126ca8d859d04265d563d392deaea71f3c32c9536aea30cec1a389e0ac33126424d96188d374dfc40f869aae9f1f74225973327bd5d36ba685ad0b5e2a02ba6c9af0b5226b2ba0c5c5134d29563938a54ae7f5cfc24c97412e9714ec278574983da15b2ba3c0b32e8d5d062e285a70a36294c4a4973f14b6148411f89a72e924d3c66587c514ce177c46593752e815d2629d973eae8f14ec27a57418b5e126424d974109e95d162e184f0ae87170c27b574181660e9c51f935114ae285c2218ef2ae7f297cb9ec34712915b9624c849b2dc9146e358851aae7728fc3a7935114ad146e24b8499020a146ab9cc21d042a07e2b9bc0df09ed5cd63528512ae4b06aca8d57238a62144a3cdc1050f355c863d79434ae3b037c744570996ba0aac0a79306ae0f4b74a4b56fdadfa2c745bf8c3b18015bf66588cb92c3e2ffa68fc43d04e130ae1388c2b1a3d122e245854e83c7005c00a81e3036d59f68829187071e4a62b2fd65f07161b3ab2fd65f217a0dd4855565f86e60e348b2561b8b8615b2450c8a10a5550b6b0d9184a16308d42d594169d6716bc11a942c815f02bc2734eab8cf2102c1664d519d56354475945978b2e15b23aad0b10ea957deafb9240ac6305ec1ea9562ac4f0284b914f899f124b7ab04c7ab063957de93595cd80e2261aab5cc6506862b3a279c5c509e55236ab5948caaeb0d1c1a28aa4a91b5234692556b868a0d1c57e4a39947259f2ab4cb4f06863602aafc3431af1030ea778243045604bc06192e0aaaf2b74b2f8caea9d717dcae654aba2ba11fc3e1548d86862c1aa37c2170f564beaa2ad5ed112623eaa28c2b9019a0c02a26c5bf260d50ce3c784f8a80f5a446098846a7ff2abc1a18bbea73b557cab591910c2a463a5e1c4532799211e5e186cd108d2f0e94e86c9254d2eb65e1842b1759334e27084b8878f0f1c6695349a6920d1c1a28b2aa6932d341a18d7ea66711d407e80af045535662218d58a5971eaca454d6fa59635ba97ec7dd2c114b4e17a8268a3db0bd451651dd819605ca8e5c1ed2e6131c6250803f18e146c68d8828f053644fa8d8d1b1050647ca8e4c2e9266545ce08c81c5017944de684832d1afd42e685c837322c144d689b9135051e463a89bc29b050647727aacf5505360a0c8f24f55a33a0a3c89b4ce9851e47b23a6c6070e99243e4878f5519d142fe52e8347128d3e2610b83209eab0cbc1968b2899d32bcc1a18ce89d673aac898828f22e53aae14d91ca9bf70a3c8e44c21860a029417f44ad8c32046425642b587f257dc15a4c13abea0cf4a554be1913259925edc03f012602ec3fd880325de220c15985e509492eceae78d312811262e0219432931305f49a4857a930f03e4190453981f61a9429c92f6922b035ca464845846a16ac2ef47f1a68657d23d0d2fd02cd1d567aa91928e9b0aec98b474b84fe4f6403792fa8e1f0de41c5838f21b51b3e3678377071248ca367d10706e24392347c2dd0d1e224c9dc43a7833a10c40e9439f8b5a42fa179c3cd29d50b1e1a28347165909c66098c2b294e3082106c30928d90756099824d0dca04ec41687e304e237ea0cdc1d517ca5c740ea8be503360834a749706841b07545f2819b068a0cf45e0845516f907560cd87db28aa07545be833b156107560cd820d08aa075410d94d8841b066c6658bc1068614fc55841d5800e0754b7e8bb303361f6ca26970908ea26344c4935508aa3e145f08b6529b20fc4214821706424bec32183b1055a1f0ca0387590c562f6c18280b328dd07560cd87db19965c2423a87550a822ac41a18bc108aa53649fe821b2ce5066e0cd8bc103aa0d0c55841d583362f040ea834517c907560ea8b6501f2090c06b8eb283ab2fa40cd8bc12e1203e497d82ad1f120ce45be9451176652f4430886d2e4a001a0d2d4bd033a4d8c433851d104604bc059958083372fa45f0970908ea26344c4939d156203e4123832125f6066c0d287510e9e2ecc5ed82c10baa06d4115807303aa2d949bf851d025e04c4023802f029a0b1a0eac2470892120c1d783f0834b001c1238be917c206945be83a7041a1104b8480f925f60ab4190826b0f9611d44c689890b5e4dfc3bf851d1226245c48a812f0262216c411884501662264023806b2b023bcc0ea82f3005e082c5ed837707060e7c7a192e117550696b8480f925f60ab40038321048e11d4a288bb3085606945b285af26fe52f40ce851d10ce04bc41180b31d510696123898d08a658c406a8cbb09061eb41f883af045606949ff830483374e74558819b041b55d45b2419b919623ac4648861119a216cb84939d156203e497d82ad000e2fa45f087cb0b5e52f42218bb31a822df41d392d30efe2f6c0da819b04190e9e342955717c90836b8480f9064209ac12384750f3e1d3c5ed85d5045605d41d38bab075e592c19e87df17c9066e5f49709273a2ac407c92fb055a232443094bd176635045be800708862f842d78235119623ac9ba88950642091c3e58475130e262cb90879f0f421d3c3a5874d17b6175411595691d560754106819b01660bac9d296270a3a14cc387853f179a2f943f886ceaad3) (q (ReplayFast.packedGroup 6 0x1f243e38a908a3703a4073851a925b126424d892c94fb10c4a0c4a77a63605f453e4a758e4e274a34cc0350c6604f498f8807110a228c416854d0d3258442bd4a718b8a15b252bc46d0fe6039c0798a5694d705f453f4a679d2e29fa531d5b31f9526ae39389aa94bf574c53b4a5ba6aa11e252bc96700fa29d24bdc51312f50506377814094871d443a78a4294ab119c2368023140d294e30685fb005218243018a5311360b248374a5380521824522c3050602111c1664a41868a008a28dca6b0a36281a50bc349066e285a51fc5c50b8626ea50bc02313f927de03e851b12c60ccc50649cf94964d4454141d18466067c0e8483f88ce11b401189ee828305041fc8353107e4ee24d3c1a90825261630c86c328a925de07489571436146c4f7495f9a3e30aa4abc0e701e6250403e8a1a8fd31f2c3f449499c2221e248ac61f1211211e9a184a48b4b1a2c994890889e713cc540459d8f621e4a23cc5a508f21674533407d892e126403e45a580464b1c23c8a670a0b12642e1974a89e7126424d96e888f3296c28289a70b4a008c4fb846d08f213cc48a972514ae16a44238a5514c5211e3e585cd11b223442ed44f3908e297c52d8505134e126428e894f14a614844a480d709e5253e24b84992e69211e42389158a0a5d02423d73d0a0a269c29e84992dcd14162828a5a8b4b126424d87512e75141623c8a630f8e295401189f708da126424d85cd046a16bc2ee88c911a22364ad2973a88f3008c4fb849709321a4c34b869d14be5c8c529407d8a663532011c07d0a0a16940118479142d177e06c82fc88f3169403e85050046299c4d3851b14a618342fd84970932110c23c8a5b0bbe147c52f9461193a1c7c232927f09fa49e22efc07d0a0a169401189a70936126423c935114ae299c52d8c9d285511e603e85050b4a008c51f8a67134e146c52980290c12126452d881f0a3a147c52f94832a520b2a0d2c4310349008e01180d91a6d008e016801b02e6177c038948b01f20c84aaa84c9102a3c142fd860d0e3e008c301827f00364b9c23c8749952a28ac4f08a8b152226144d98445295911e642384792d22304cb5b83890706100c1d48b688bbf091c014860908c60b2c96592de8b4b01f42cec4990b8614f4278450580fa090c07c891483bb1124b9041978e1e1b3a03ec1972e7e16742d285fb0052182400d807d03ba25ac2ef874903e6112422982cb25ce141249ac3b104fd1d2630685fb00361d24973896f132625d44c6871f08821c3412e91888e93146c4ba96c3130608fc53883c10c1a17ec3048603114e264ca82898c8bbf2f0c2fd801b25ce00a430493cd03e611241658505a0de25ba0eec07d26aa25aa03ec07d03ba4d544da41dd80fa169411b85a726aa267c4d583e102fa020c0ca9463119a41f44d7407d8b4a146c30685fb03ba177c3a4871f126a4fb4041870d0bf6006c97384970932381481c90351fa2092c12e848d139e274c28284fd00f924d619d89e88e9307742d2833b13c9177e0ee85a50676270a0eec5a50a36077451a8a1b143e001c0be808307d2288c29096fe83bb35042d2823703ba293c5208a4b0e1a05f4393808307ba246c52241dd8c1a17ec0168d4106ca1c7c00d826727da07744da8a9727f6114c21590271ff60de47e241dd8c1a17ec0168d4106ca169438f801b04ce4fb42ef89bb126a091422981ef03ba458a2efc3e10b4e10ac3a887c70e1a4f4448989010bbe55844d545df88a6462484a81ef0d9d065eb9f859d0b4a177c0cb8d410e92183428d85fb27da1c7c04185fb0036099c0dc802d02e618341b282312cfe286c5098a1f000e174c0748469033a05f41f49470926b18342fd801b146a4fb4133871f2d291d260cb8d410b4a169c9f68977033a264c2188751046206e4306802d0bf6006c1b2817312ea099c4c6871f0f8e1c34b3f8113291d065e2d2874913d2169c0cb85a5284a18342fd86090c06044c1a3811913c2226c3e593ed16ea24d414b907313a524d629d8fc8832f146c4e780e913d208c430685fb0c12180c44d85210f96065c041896e925b26049a889768e930cec2d2439f946a28843e48685088a0e7a2efc5c30b3916de0be8a788b4b256c2d2975b12bd16964b187d50b4e16dc49882350a36253c28f85df11a21a542e9892d128a11a419e89350b4a236439389528b4b126424d87490ea21d4c4b389570fba1154b9985a4925b350419e89348b6f169c4b1894112a61c9c3e8851b129e0f7c496895f0a3e19642db85da925b0f7c9aa94db12ce10744968765847624e22ced73f0c1a17ec00d859d0eca1f7c4ad8963288a5c949aa93f912ae259c38f894104ce24d42d4870d04ba46baa22c963125a0fa44a993ed12b624c44a0815f2b291d964b1895f0cb2258c4af851b129e256c28f892d12a608ec1f490708b3b5cfc2ce93550ec94f769ee8a8d0faa2a429eec7cf0fa22a2a524c0df06091d96524972508ea183401180290c12180c9ee86a70fbe5b0c6a582cb0eca5a3497d827f076251129eed75109325cda524c245090618342fd849909361c7c2b681ed09ed115e122845727b91676b9f9661016600a400d80e12a361674524975904625d6cba68f8508aa1e641e08705068e2a2c548950114f55d361a38a9494935d646a0974d2eb629222ced75705f21672badc7df239d) (ReplayFast.packedGroup 6 0xfee51a899308ee008c016801b093615b40ab817308a60914a6c85bd150a0f8453583fb101e064411d8a8e87f7284454a86970f9e173c1ca846d105e1d4ca978a4e872b1c9c53f41fb80ba062c4f48a35152e264c1f08a6b0c1a17ec38f849b08f21f4c1fd823913760e542b681571b8e107420f8a4f035207ec1a18966872b08e41f08a6b0b4e2a3c9af907d119a518c4808191071a299a0c5c05d146a2a5c4c983e114d618342fd871f0936062c23c87d3047210cc23d8dc710e6055c468856d0b4e50845474319a15243341bc90d6841311244d3418b88ee008c02e8325142101761ca818b00ba1d24104898d130617ccb47890511a223f43e3846d092e12642e694ed12d616f44c0874f0b5220bc2ed86930d3a14744bd420980ba062c3a4860d0bf61c7c24b849b0f3e0c643e3870d041208ec2d185bd0b8a15b40ab8a5f2ba616a42ee92ad254a2334a31890103261d0c4a494b68b471f1c016801b093605cc4d5856d2d1e169cab342098f3e26bc0c5805d072a1e7c2d1847906321f1c3a4846d0b7a1a6434b85b7041229e454088692d1d1a66122845329b22a2a2dbc05d03161e7c18c870d0f8e1d2430685fb0e3e171424d856d02ae29e42db96f2863326d424c80df0631168e3cf805d03161d2430685fb0e3e10dc34c85a313691e7e30685fb0e3e062c02e8749088632041ca830728462a3400d802d037205cc0af85fb04ce1c344e847498932126c1e089790e9226345e18a8d136a1f2c11d84430b5e057c2ee88cb26ea54fc53e89ce8e930f0438683e113062f0c4b5844329861d443a7892c872b062c1ca92c9004625cc1f08a0c872b062c30685fb0e3e0e544c68a0d00461f343e445a38b7a2a0c54685a926bd0e560c5805d0c1a17ec38f87c70e1a0e5421b879f0e4e55842d187488f3f18342fd86090c06229c34cc4370e1a1f1c24c85a307f608e43cf89ab2972169cb9b43958e1a1f1c24d802312e6281c4fe823b19aa574c4cd815714e1062e00387c7107e01744ba8395004611e44f78a2303160f0450f817d12ae213c510879d1786267a0c5c9750d32001c3e38929107e288c11d8a1f02fa255c4278a210b521e742ee88cd11a2518c45889010315213e41f849909364d442de8a13133e067466746998932126c3a8874f14264d445104395800e24a441f83e71446587c427899f119a23442de946311622404510874f0b52287c0c5c5cd0f8e1234393817d1d2e5914abf972711b2558c38587070d31017602e847912f2062c1ca800712ea08e4b88887311a2288c427d4210b52587c51085bd133d0e5602e847903161f344bc8c9d0bf6006c973860d0e3e0e544c687c9aaa621cc46883fb136a16f45468a830b5250821fdc02d0036126c0dc83fb02e6318a1cac3950be65a3c3a4c90710ea21dc4c145f38c1a17ec30486030e4e229a1cac70d0f9a123424d95530472168c438886d12161e7c39187250e52518c42b88610d0241acb1785a70ada055c4bf8399072a082c0bb824b05b617cc1ff884f06a9062e3e6860d0bf6182430189c312de263c53a85a280bb18342fd86090c0601740c589c312de263c4cb8cd51135062e02e8c9d03160f043e48749151a001c64089b48e9318342fd871f0936006c016805d02e615b49738c9d0b7200a4304847700460b243a4899f1442288c0e080b320dd1d2638685fb00364b9c02e818b0c1a1c7c24d802d02e615b4014860908ee008c164906f09de26fc23f89d30e9228ae03886da93a7486c16891b4937f0174014801b0bf64b9c64e860908ee008c164906f01c200b40b9860d0e3e59f4a7887488f9301744c6897512d653b44c1418b8c1a17ec38f849b003600b402e81730ada169c23b8023193a4b9c24c818b08c64d444df87490f9226344ba870d24de44b41c191b48f9318342fd871f13a61f223a4c6850e91274e4e989ef065628aa4e9c3e12bbd1f263e48007136a2a0c548822f02be1d3c0cf86852a3126fe02e80290c1211dc01182c90bf6006c97387df2c960384837439f85b226341ef897485b30f741f4800683174e0430685fb0e3e126c00d802d00ba05cc2b680290c1211dc01182c9193a4b9c3a4868505b2495cb3e9105016625d44cf818b0b720e7a02ec24500ba120c02e85fb193a09142de860d0e3e347c014860908ee008c16485fb00364b9c306860326d61f148378a53138625bc4c789d5047616a41f096d080bb17ec00d92e7193a00a4304847700460b242de860d0e3e180c1e0805d0892290c68f906f1386263c4df89d513921f1c38685cf0342274c393956111fa2184ad2830b07fd347e24d81f32e91017623b802300ba347c6a689ef01ae0ca44a04d4d9a3e01742fd801b25ce3274306871f1a9a1c3406b896308ee008c1948a0c9a9b00a4304847700460b2490682d12311347e2de8c9d0c1a17ec38f86090c06126424d89c3131e2754386928d24fe15fc2e2929280bb17ec00d92e7193a00a4304847700460b2412281b90c1a1c7c016860322c606a41b282d91386263c840870d24ee483494c803f00b932760148609083a32740118479059235344e1842f088a284c68f899e9a9b327423c80290c12008c164841d0886110421589971392347eaa787a71a95327621b843b138526a64a789a8985716e42b64b6987ca587a2dec5bd2e4929e63938a788f93))) (q (ReplayFast.packedGroup 6 0x24f22c1c02b04aa095c9c18343068a257228dc8c3093914164ed88cd12023a5c0be837b005102d612c825504ae1bfc9c1831b0f6602d452344f384aa095c9c1447b8056095412b9383005611ec64b85050a3613cc4ae852114dd146e12a82530c0a5bda282c02b192e2a241a3895889e700ac23d850509e62562282c02b08f614942918a6889e7147c4a6442f939629942178a3c88f704143588e84805700ac4fa847b067226f21aec35d230d12660af8083032511ee01589f517b203641a1893688cf096412b844f28290b5606f94c480570b544de802b141e082622a91a0805727b401589f1041227cc1fe8a0a85ab00ac4f8820913e627b41f88498805711ec233820913e6183c12985fd04ae27e427983c1141627b4393802b141e1c7c3a887c72d1e23fc475877b05aa26f412e96ba85ab11ec279820913e627b41e089f912e205f48d0845317b22664059966e805725c44fc84f314161c9c1e0817d08ce00ac4de845508f224dc11b808312362812015c97113f213cc4f683c102fa11ec10489f30056094c12b801904ba4d544cc817302be42a416a96b889e7096412a849b87720edc3d496ea89330d3c24c446788ce11ee10489f313da10a4215847b141d11e612982570bbd119e4f6846708f2283a24cc25904a60f1412e915888cf119c23dd3551331119e4f6897108f6283c0dc870504b200ac12982570032057c0b9831908ce42bc22a89bd05ae357a233c25704b21c1412983190e1e115416889bc8443104c10997550829082612c82570412266430785fd13da119ca0a8413141e084c10f8221088611ec24c871f04b2094c3679188893311bc00c86de891b47648c48287204d11ee4f684798e1a282a233c9ed04b2095c1048999021627fc20e844b141e25c4117815f0742282a085c1b50215115e11a80ea87f70d5c20d40c18fa203021cfc417082619e47444395ae4e2e242bd43338d4e3d92195c043175e12920fdc63d1d61062e335969282bb10c4694410b84b2095c3b1841a80fb55d49ff405d85f24572016cc872029008e3e585dc8037006c546805d004614149ee4023803600b40118a0d0216258c03e832913c901f602e85c3005a11e400d96e5150612649da875b09ee292c05980df136a001c2149484805b006c0858963131a0174b728a830c1a17ec304860308ce0574016818b131e2a343ec832b14e603a40fd8a0d27ae01f44da432b803627da0fdc01b02160ccc4b1415d80362a34085801b03f629cc4b1815d0a3a14944a78a9083f7006c0858963151a14840aec47712f2533a085c01b151a0cac0858a0d004607ec0ae94ce83f7006c0fd8a9102162834011860d0bf61824301802d031651844c741fb8036042c5208a0c8317006c525841f000d05761cf805c8217006c02e860d0bf618243018325131e3df4196847880fb067c2d58a76805b006c2198006805308eca33401b8036017401481fb14f614f450b89528053141402e401b805225d40be818b00520174b72883f133e006c510894114461f444bb879c803700a40c5801b005a05cc4cf872702fa08bc1958a230fea1f44494883f00ba1d9c246807d14360e7c1ca810b2a0241c40ae81590b761b8c30b8a210e2e596c3ce439f878225e41cbc7dd2c950cae1cb805c831700a402e897503160e5c02e85c71446042e0be849b0fa208eca80972f28cd00a602e80290216260c0c583970656296a1cbc51d03f50cae120860d0bf6182430195352a022dd4382964883170f0422b8978821700a402e810b005a006c24d817312d615b438289832c3226043e8897d119a24041cf8e968217170c02e402982fa0f84393805d005211e43e9823917e20cac20e841f072e23340c583f502160fec1a289b2821711e4219841d021611ec50493d7068a2782085c5fb0036099c20f8433083a1834016836513924b3c1a185690215125e26386da88f71f6ca6f43fb8fb6537c4d1439787c2518c4808191071a1d02195c2390fa60f8424d847b1b8e21c44398157120223443a087050ada062e2d385c7284226ba085d40b128900a602e935502fa0f84393805d005a006c0b9818b06560e54014822f135d00a639383e102fa006c0168173072a11dc01180290c120b242fd92e70ece1834301849b0322203c4088817115a2154482957f0af6170c2b696190e0a1d0c1fd889b04ba12641cb8399216610fc08543fb8c6a17ec00d92e7091a12648859113216e434c30c824b008a19c42528879105a151412e89d4872b126c3e8823b2de6064438294630ada23342d3907c8657006c0c5802d02e601740af89af0476057c195839512610cae23b80231336265c19589b30a8207ee24c97448317006c016817300ba3df40c581fb02be24c44d7839582be0e543fa851d0a4a14844d489b2872b11dc011815f1336039c236817d07c2174424d83950ada586438289ad1d2e241446882110b0641f21cac15f0ece28fa0fdcf7d0316006c016817302fa0f842e8849b0322518c40b88cd120a07ec83e8e970b4e54920fdcf7d031626bc52a895b0a362d0c0cc819f09e5062e11782371261017602e8a8f0c1a17ec38f805d152e062c4f481fb07f6169c51a899314fe17441ca84770046284423683e114d61f4411d85dd119a2324a3188b114ae0644abf815f137616f42298245150a53642c496571529) (q (ReplayFast.packedGroup 6 0x2d72499c7bb044a24cc6bb893d077e24bc1f6493d8b4e2d6a497c92f126718ac2d38267009e131c27c492f8b4e1ed411287bb0baa35dc1f883bf124e58a49da80a30ad924ae31695c4924f169c2ea85d704ca4bfc9d8953a92270a546ea490d8522026a120c2391bfd030e12087270185225673c857f1d0100a60be802890a73b841bd8f928fb33dec1c78e808be317c47308e3906f239022f8c5f11dc60ddc74947a58d863d6a3aec05900b6161a398c29b054e375230dc6170c363a4a384c6e30dca3c7cb1f8ed48a6f03ec29b94a10a31165e2c985968df30f844294687928225fa0c0c7310301176e3e585cd277a244c48b890d12022344417873d0d7a176a340cd5f071e33f22c4c01526f9143602394c689e711bc3ef86f883d30be40f49302856b1b9430e87750cd61c5c47992ef02660ad2233c14723950c9e09e854c85ab188c3b987ed2731082631494d4804f30642d68d388033009c00c85350d4a1b6c01387df133d056e3ed86da82170e3c86c40278eba00ac198895c80331d7449e899d00322594015894d0d3a042c6cd8075004e250c22384f2804f056c4a8896111fa1c9c62940198216147401585c309f200641968326803301d4013801904121e920b1d5f125d24eca0adc9511256258439383e12d1d042e3ae8589133601d420e802b08da24bc4a6892712b2250c11a85d301e61a740858955033e16ac233893305aa112c4b2893d26fe1f2cab2874f0a1a50ac464898d21621a1c340882f0e122254269816302b618ec7584467821625542d5819f00ea10742238467128e259449e87d9290250ac1c390b08b1300ac19784f3133600ac4978959133208242c4499b9336267e3ae899d933200aa4cdc07508a613ca4ccc32d128d1d76197802a80f3089411480788aab1d742aa939e932f14f44af42c9816219ec164499584d64f94321809a932746241bd915a931f040c0174813883608ac1898812931b067c11a93a693071f6c3cb488b911612ca4c0c13d0a9d22beac984ed26a1008e3a785a9105e232401146498c5a57145ae46458c8a19222c5c44127a115de2bb88af0b15030e1ed94cb2b4d006e00d80c292ff006ca8e474d80361d324bdc01b2db11d8600d876092f3006c71541b3803606ca4bbc01b2cc925d600d966892e7006ca774971803652924b7c01b26e525ae00d90c092cf006c8f346a980361aa24b1c01b18b50cfe00d833e92bf006c5fc495b80364e4a4abc01b2b3d254e00d8d46929f006cac84949803655224a2c01b26b5250600d93c6926f006ca7a493180365432397c01b0e5d24b600d92c09253006ca08491b80364c5a485c01b25c100be00d802e8c23006c308489b91364b6247fc6c92c45236617286c9193522b600d808917c204ba453c7730d19073e18a8301039d226e17182e52149225612c825304aa0e3c897486d8c3e4c22217c42f09e91b763d986dc8c1308d430447e9846a1fa2302c7d10c0921a623b895e90af1074b2f48558eb25af2427c07b270917f63e985fc8bf702942fd43fb835a0fea421c7d927c120feaf18dd09023188cac4423d848208f23e4c7d92bc10176052805c8f7f366c728479f9b363c623cecd9b1be51df66cd8f668ef7366c7b147639b3639f23a4cd9b1c451d1e6cd8f6a8e1f366c7a646ff9b363d7a367cd9b1edd1a666cd8f368cf3006c183802b284d19c623593ac8c1f1f1cb3d43d187a25b52306c235282d18263e591388c0b0f543a346038d4e1efa2fec3e717e117ee672972a8be7110c64045df859e2dba2e3c22f2c8d16f6127884281d708bc07545bb883e529a1e6c3cd2b45142e3e9850a8b4734c48a9447987c2446a217c4f90b82139a194c5ab11e101d603a802b065253a48d094dc882b1944a9b432980564684a72432794b2251c2908a5085ab00ac1938329128d01d612b841505aa094c12a85bb082a0b541298257085e01d48a3442f861200aa20ac41505aa0b3c23c825904ae10ec222842f134e269217ec0d701b2265216ac4790056539417e84790b460b544d242fd85fa11e42de819d0b4628f22dec47905fa06e44d084150b7a245c2d18a3d14b21d443e585af0efa28543868a608b7b208c23c82fd0372268420a857504a6095c2d18a592a4256022bad4e500550a762d18a5d00560c1c14e450f8ba62254ad287f30aea143a2d1c32d00550bf617e8415805611e41968a6485fb096412b8413035211e420a82fd134a10dc4ce42fd88f2095c20a8253087a272c17e89cb00560cbc06c8946882b11e4015841504da168a20ac41500560cb451b45a384aa105423c85a3078a0fac8e245a384aa094c89995b323a111e601583310b4653c423c802b064a277220ac25904aa095c20a84130f62576a2ddd1b922660b6c8eb45a3a34213ca2c1c24529cd13cea6e802a816b05f43e583e90e4e246cab1877728c900ae05a802b192e25642798347151102d6015825504ae581405a447b8f5653e205ac583016a42fc12a8257270600aa05ac02b0b7a168c2dd80b5005613cc19d89dc816b00ac279847b0a3a095412b831b016a4fe410b89b125be1154549881f144d16f61a385a28b77095412b96088b6f0c6c3d5821726d5168e2c1802b128e168c49984f3067a25722d1c47b0a3a00ac12a82571a821bfc18d89430f56085c96f93f908aa24bc2c4c965103e) (ReplayFast.packedGroup 6 0x3a4a148d3ef0d7101063d6821b07824dac11287bb00820eec1e1404185220104154862b0f821ef43da82290f5a20244ca826504ce004c00b936d1a7a2d72404c2910dee01041548225078218ac3dd83bd2b8a0d8a3f2c62b09b50a4602082a90c564e3c1484419801a00f40f8962a8523106402082a928ee1f941488e088fcb0104154862b04ce013c00b880907821eec112841904d60ef41c3836f070239247208e0d1c8a0d7c17a83f71c7e1f9472f480980824c14154441980820aa49828041055210641c3838127de1e8631587bd045238f4722864305ea099c97d862580264db220cc041055218ac3de82291d7a4fbc3218e6104ce0dfc0098f0f1cb64db2154c0410f7a08a400886b9070e0dfc20c809b149a3c3c15482f525f60a9cb528e08855328b41548e0888331eec1e087ad044a09ac1de821b26d60f0a020c041065700342b2803c8083010414fc00d0ace00f2020c0411d260e1c71c404187060e14730400d8c4a0034404809b1aee004402087a11219003631288091aee004430d855d001a0cac14f8e731d023a4c3718418853f0cac404829f00210cae31288091aee0044020829b1cd90036404862502ae12a46bb8041001a39b470b8ef706f20e2c1958ed2801b0f740064625801a0b64312490d851239b2312c80900221894403c28f0135189640487eb00220104773958f10fe2374441880d0c3217546318ef72c7e3b4c45e837b0dca06e40138716801b2024008829b00190cae2338ee4801b0104404832b0136003400882931dcd0cae404832b0d72003400880411dce3bf4799432b9ce60036006804310121ae4403400d9012004419588071aee1ae40068625052618b41958041290e3782312c8090022186402085a70ada58fc1498ef71da6155e1bd943c801b202435c8d770082169c04d856d001a155c6f0400d844a01043dd88091aee169c04d856d2c7e0eec008800d28364fcc26480d90c49201e0208e6d0f43202415280108657202400882a910120cac35c801100820a84736432b82ae1e84403963f10120044020890d1dce3b4c30c813b065650040e381c906f60ddc70b8ee51dee58ec736490d90120aa4008480780822024631890d1ddd1e86404801102ae150cb898c62804f009c2d785a9182d1b860998f728aaf58fc2ab838706da3b8a2abd63f0baa201c09a813b0aae376c77186e1031a188c99187a110fe06e446e96b104dd201e4978927100e21e40b49323031a3822497cddb1dc60634b074927826624bc37289272c5924be704818d2c01249e31193232c1e21fc1ea95b8924b249402180391b9d249672480351bd1240e16d95f091f3010cb004895809205ca398c01304fd149e9f78d768083149c020826b013618a431ed40d098e1ef43d686da8a4f149c2d3856d0c7a010440488950e62169c3d6821b124e0fd496f82fb09ed1cc63988010912b1ef41148bd725f622549b685d50bae17fc300893d09cd22562ea85d7003a007ca1784e69013169c26384f90b4e13c43de87ad0baa175c05384e70db63c8a293c5a70f7a1eb42ea85d70a4e131c36d84f109f23c8c5ee4527808218f42b4855d02ae175ca0487ad099e35dc254939d101201342758da11d02149c1d4951f25a2352c6c748098022372c15089028fb30ea41f845279ce622547348527093918f602084c900d6169c3de82290baa175c31280470116031c2788bd709ce4bec2ff94a28c4b169c27c44938d863cba020c9470082131c63f40418082131c2d387bd0f5a13e471785ff09251606021880902d5124e36d9368861f0454b8b40798baa17c4b1487d91ca901064a3830f008213047a54041861e251c02084c11e250106187894700821dcc2608f468083124c31295f310fe23741878041128e169c30585810ada130403c45818b4e58fc76b8e41097a24942c0898d09f1182e31283791d310c3e2498041128e169c2538491061e23e431280791c9238f42b695f30c7a150cb1f892f0dca390203cc5a7044a1eec26684c700f213e4278804d014e38bc305802f028e59c2497c625049621e443f882d11ba1c5c1bc89590cd219ac4ae8bd71d7d23e64a388f909250c3e4a38493061e23e675e84cd050e3822187c493128e010447c8627008a129443c84910496169c3b98eb91cbe18f42ae8f79098e1b8c27c830f09e123e679987731e5d124e0208947125e3a4c7328e8f1c7218744a8824d11f2259473c89610926209c9db849d1ce524962d3892492cb3a4c747877312a218745eb8e6712ca130473b498d8c0e38ba4b2c8f9049a124431e82d7267d01064a3892f00823a4c7328e8f0c3a093447c894d098239dc248863d104e4edc9918e72929b1b8c372894d1d0125862d3863d1cee249625e84f091f319a43358e7917ae399a020c0410c4218947c9404182ae24bc0208f931ad658fc2f882e52b663cca020c1570b4e26dc1c7804112c23abc75c963f1d361b9449288f9106e57ea4b0c38f0082055c4a385a70ada58fc26682871c0637a46ed86e505a925762ea8ed92c523d424acc5d51dc258a47bc49558e2e17b497549518dc21b8c2c08e809207169c7498e731c1e12a40ab89030ada2536b1f8e68928f29344a1c28f002124f6012855692672b2c56185a9158924be2d387b5044a1eb43dd892f126618b41338927002e0fb41df80a32b1a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4fc2538f09052a0e5209fc00d007a0104195807901323bdc3718ee70c4637842b38925288221fc46e87171c8604f4441880d02d621e445189810e9e4d943e3819f064e1c9ca008187031221ec44f88851b863ba409f8011099e58442748bbb1dd504fe6e1800d0b96194426387451dda241446882110bba0444281852881330a8c1958e090082003401e85590ace24946f48df71b9e188c09e86e328020fa409f407980f205a404c8de91c36004402087bd04521eb410d81290dae124c0898b0682d3026403c8011001a00f43de87b50f5a175c0278a312b5e3cbc77c8de90f263ccc3ba84ef09da1b5478d8f170d8207c46cc409980f2004435c81691462013cad7800d007a15640fd8099027a1baa04cc0110c321ae402187ad009e56bc51884a510fe2374441880d0166123c3188041001a00f43de816b09de13b436a80991e1a3d6c7bc86e32a66347422285bd00b23b3a04cc87d11ca02647a88f031ec219a43ba8e3a81330104441880d02d621fc46e8879114618c4371883d2e0a026477f8f01038219a43608a87105907ee30c80430082003401e8e091f263dec78794b7027a220c43e880d11ca05ac27784ed1ee23d7436093390cd21114344416980f200440b482a71b9505a603c801103f6220c406816917ae01e4008848f001a00f42b2855903f621e415386311c1237dc7018dd90dc62c220fdd4b70942380a0b4c0790d720044006803d0aca089409e86190086123c31880410bae05ac0b4822f03760a9c7048dbd1c0637c437184a10cd25c2c43c882d0ede1da41268a1d03f62862112c00d007a156403c86eb002107ee5dd858683e30a5427e8638837b188c2ab409980823be49b28f0e80f318ac1338017260a01e404c87bd0f5a131c0de86db0c0219820dec21b044a1eb43dd83f5088e0d941df8c60827f01046f493651c1101e6315863c80c7123c2488f12808301040318079260a00442c382290f7a09ac1908063260a1eb436b806303e228b4114821b146204a47454079808207c403187bd04520bd497d807928ee130cb528011051e3a9a03cc04100f20044147858680f307c403182f505f60b3c29384c11bda3d1c70f8ec51e2624944a340418082004426380630c56099c00a81f1260a0bec3de87ad0baa175c36d8f23104901060208651094e018c03c8a2d099d01e60208229043607c403182fb025e01e4328970c80f307c403182fb0baa175c0259487011617dc00e8824808301e430b804080f319440f8806306561ef4114807905ea4bec1538e092d4a0a3c526407980c60cac51682a71c11010602082a909920a9c2ea8ddb2c5237da020c04100c6149c26481f1083a1e8451881bd2b1e21f44728079054e380a03cc6c3054e1a341758dca8083010403185270992249437181f1083a1e8409e86310ca20aa4006803d0e1a13a403c958f10f221ec45187e7130215341f881fb027e29341d482a71bb504fe442824d027e134c25541fb8c621e9432d4079892201040f8841d00c6149c3d082a9001a00f427784e91daa386c7978f170076025433481fb1d4a0ea4a1c8307265e3b0c17a840306ce0992031c00d007a159c1958079052238e409e8e93129a0d3424a85f10baa175c20c84cd0992092c0088e731cfe3994318861b0086563c126806310f21f8c4168885011a198c6c684e71cf110661488dd5065617c4020828d0d890a466d084cd05320a421a6c5d708320d34a0484c1098629341438290883339dc5af84c10986244c008434d865639341c78f4a85230cac704838f1b9d092e0f880410f8208a437641f18f5a086c96f83f50081016617b93b0808301041a68ef700b23b941c5838d1cda0a447214059921a010477a80591cda092c76082d10f5a086c9b5800d007a0d3477b838f1c8607c423283011dce13bc27680451dda23fc775424b80820d3477b80591cda0e3c72182a91da6100c03286010f760894a8f83bd001a00f40f881470f7a1eb410d936b08b60a646f0804900d6254ca51405984965a14020824b28ee37841548ed30832390c01a85d52c523bbc09e862b275e385c24a87bd04523b0477a92fb00b23a7c321862504cd0166049824f00b22202125c04105523b4c0088853121a092c73693af1c2e201c7608ef500820d3477b86310baa0aa476996291dde1b8c24a8b0910f2128477348078f5a086c17a840326d61172125c041069a3bdc00886170c6217541548ed32c523bbc3718495001a00f4125838f0952385c77384ed1dea57cc4038eea921b00342e1803c90a70d340208ef705523b4c3178ef50bee004431885d52c523bbc37184950d723b9c991887916123b0417a8403264a00941654807973a21e21a6c041069a004404d890d00820aa476986f70f7608941a6809b04d60ef44958362869b01041548ed3001a00f431485c329a90aa61a6837506e60dc41958e611d260aa46bb434d925e0dec1a6832b1e1d0d364978157069a003401e8927125e214c008837b0f7a08a440395b123da4becb52828f1d79201e49788530022201c1bd8e092792214e1bd834d127a51dc31593052d0a4ebc167832b1c6e055c49288531da23ccc70489478c3e024c61f493d82ae0d340068927007924be1a6800d007a0a7c3d089278aca17c23d0c7eb28ee4c146e7828d0f412206440820c9013004ca8a42a9a7de) (q (ReplayFast.packedGroup 6 0x139a347c38f21fd1a2614883628c8b19dc273463d8ef21a3231cc66b0d1d18c6197834319c5186e01d87ff2c2517c66398bed18ca2da463645ef835a00ba2f5c0331bc905560c181548baf065c85745d5832e264c85745cba7ee13d20d8c2c10362530497d43238cf20c8a2dec07300de017a2c3c51f155915e617b8bc8861f00e41874571a30e15e41bb9231075215c22bcc043094a21e4099857107360ea47b992308ae3516c94a829b230d155e1bd962c8a9b22f49d594408a8b01242494529820a4f12293c7d1237e4c4cb18450d88de0ec41d7834d0a0f02b402f45038cb20fa43a145018ea210c4a6144f3824e092a26cc53f28f50036006881289a7003427944b3801a1432255c00d0c8912a600696968927003436f4419801a4cca1b3c00d2c4d0d3600694aa8037003400d409d801a0272195c00d0d5d0b6e00692e4855300349e540a1801a028214fc00d2ce503de00680f685270034a184291801a1bea144c00d2aa1092e0068944829b00340a6422b801a24c2114c00d2a1107ee00693e283e3003499d4195801a4cc2095c00d1239026e00693e4813300349864079801a4c02031c00d0f85017e006822a8083090c4af403d865a0cbc5914011801e001405d400d8022003409584a8801b026c00681fb053e018c313801100be01e402087eb1c9e13140f88e4c801b0044031800d0c3e188c72f8ebb1d1d0036008800d007a02642b387ea813301e426281fb008e004402f806300821ef40ca945b03120e6c1148e771cf238e404c849d09fa21e409992f11ee655647348e67028e02944bb422980f206243de822926f64bea0cac079098a0a2412581951ced0a260ca8e64849707ec0ca805f00c639e424e93431b19026e00880791c1a026c70794771aed026e719806300be147402095b305b6026c70a42258bda17ac112401182560042112c4d9001212ca04dcbd709e9004603180430022524c43e88e5044a13445eb81fb01360a4c144824b00c6186402f807905220cac1548f932b623a3a195c0791c1e56c471b429180f2384cad88e66813708940fd84d100be018c0218011292621f4472861901360a447c98e371c260aa636093348523092c03180430022524c43f88dd0e76230437182a8849708940fd8bd700c6010c008949310fa239412582910553017c03180430022524c43d87e70c3218c4020865b21361b0437289588523018c30c800d007a19642ac8e271d8e4cd47bc424b844a134403180430022524c43f88dd1106203443c88a30c3201e403d80410495089602f806300860044a49887b0fce21fc46e8883101a21e445186190c6201e403d8041001a00f41128f5b0d82196c4a1809b1eba1cec2ac8f51049704f4371931f2e0a54cc4258327045e52740be8818844b004403c82250496161c14484c31ced092e112824b00be147403180430022524c43d889f10f2221403c8d8d09fa2934295806b09ea0424272424b80be018c0218011292621e4442863100821b0432c8e8f0512161c04d84fd1f2612cc84d80090bda2232112c05f00c6010c008949310f6227c03c86cd051e161c52684fd0a5604249f94195a8ee01e202fc06300f2133400886190986132479c8dc500f60104006803d0b96159c7298043044a15942ac84a51ee23d8443c888310fe1b8c09e88851146203446e854d2e0a05ac46095330ae2067c1178195101e22dc3f9949d00be141c46f421b8a8a1cac2bc418980d652520c3c43d2901018e03c84cd00f200440c3806309923c6a031c32b1e66185c318807909863c4c031870909fa3c5c5eb81fb1d863cbc70d82df0d822c24b76418780220cac799807900f6010400685d71a5a34ac0c3873b173208ec0be94b120f9061e02080068257133403cc079052e04aa03cc079001a00f40c385671c71061e03c8dd502560104006803d031a0cac74985591ce63ef4740412b80f2092c7398079049637540c38e0f052200442608e7700b60a7c71c848f006636fc020800d007a08a410d85d70aca15647498e810c462534a20813d1096426c43c888310fe5c7c0c488a3101a237473383270a9e4c7ca998bd7098e067c3a787c71cf239fc0958095177604544a587e285230a7c71c848f006636fc020800d007a1d7430c8291031215942ac84a51d263a0443c888310fe253409e92f11146203446e909b064e153c38b816b2e3e1ce40cf874f1cce2f5c73c80950fc617bc12684d917762d7a125c2991bd2061c6e580412d56220c41b82e30a01061e006803d030e092c2778df48497061c03c824a85230104006803d1ce618644258e810abe58fc74981bd1cd1092e006803d053213bc73f42258082003401e884b1ec2157cb1f8f71037a3b6a0c3c18703f637c403c82991cf107ee00684ed0079061e28e80790bae061c26794092279061e03c81871bd20a647394187898201e402081871baa37b431381f1808a13f4252888310f620dc44f850118260cec295418780f2061c08d84c10ca200342eb82991cee016c27e8b2f16622cd439387d10e8a3a3c482886d11a208ec2ee41878a3a36c20b4c23b0e4e19b209fc5f90cc10266006803d1d02158471c407980f200342ac803c80f301e404c8eef065601e404c8ef70dc63784020800d007a159c7738e43124a188c9b29441027a21e443f94011146237419387170f8e) (ReplayFast.packedGroup 6 0x40941758f9e85d313d427c82e38b722f52170c2a721210aa6154908e85a70ba41738fa5054e4282154c11902264072140c6a72e010896325893483d71f6c03886d683c309fc4b9890b00bd065600f897681c30b4c0ca853b032a0a041ae842d0c86197c17186a711321ad411282e1059e05b40708fc5230e45e48bf811b00721f9a070c0e105020d74189842d0c860b8417482251f9e065414086a702da10b432f835d05c6226423a82cf0ae21f0415184f122ea07ac0f082a881c3065414086a70db61f6c40a816d06ba10b4321865f05c6226435a822505c20b3c27e80e100621f0c7e2918722f245fc08d87e7a73221ec44f852b09f620943e0c67b09ce201c2cc87c08f870ce419d881289fb06540b6835d085a190c32f82e30d6a089417082cf0212270427e8fc5230e45e48bf8039273221ec44f852b09f620943e0c67b27a6201c380841689fb0a041ae82251382065435386db0fb620540b6842d05c20b3c1748fcf234e0ce415191750ae20fcc1d4841727a630b48cf84fd098246621aec2e10fce0d723c0d0a922ae15348a14195832a0b4e11282e105a60ba440c42d3907a3f3a0cac281032a14f4112937105c210b43c082d30f823f1415183f522cd1f0614082e105c614f417482250ae2469c9b880d70982466419c833d109630c427e81c90f811e062168281032a14f4112937105c6042417082cf0f023f148bf918722f200e49cc82d70d9221ec8a3889f0a5613ec26087c30aba201a3c0c2e91f9e0ba415183f522e910b611282e10f5a089417087ea85a70b8485d82e9215d06560ca822505c20b4c1748fcf098e5a72169c195044a0b847e282a7098e46120cac22505c21e041748fcf059e0a0423a82e305a64554189842d234e5a7c2b8833d03291f068cf84ed235915c62609546832b4c0c0ca811b166613048cc84fd233e4f4c27681a92e7215c402f4781885a0b8c17082cf230e0b5c8a3930305c208947e282cf050211d4171918705ae451c1898195215e00d4052917f0d92046c8bc9399054621ec8b3889f0a5613ecb458691123e09141448f23059510b611282e305c2004c02680db0f020ba48d38fcf02361f0419e842c90272af42228b2c885b2b1c21c8445085a2ca45a78b1b2d5203bcba747c185d25a723c0cfc522fe45e485791870236187c48486c9054621e443d91670266227c29584fb2d16190c077827f26d2456c1cd8557231115c6122926a89cb2b1c55f851f158908961718281008e0894353889912ee007c272941d011513963e081250c69089611282e905a60b8c1708281059e15c4092915500e202940238977003e13922b8c2e3008e0a0403a82cf0f025a0c2b88781044a0b3c17182812d06063c48f9355139a11042ef4781844a0ba4171804705c20a0423a8075059e01ac3c080f90246130caa38813014a00bc8d39199029a201c8cf84fd067a212e19c8d6729d234bc2208d9890270a043c082cf073d0896170822509960b8c0928781285908961128635899a1b62112c2e305c2461c16b9147014a011c1408075059e089431a857181f2048c04396d7064200bc0d687b30ae118d6170822505c6461c16b9147014a0b3c171818f050211d448f9585048a087c259422585c208942669184844b0b8c023807505c2461c16b9147014a01ac0178281062645fc3648475059e18543c081090246053426191812a8e45ec24a8635100e45f43e1866914da14ac44e888525e208944164807814a19ec9e988af09cd1e063e082e3ac060b8617082e505c61e022b8c96b082d0b8e140880705ca0b84168920b05c6424c93a957d0c4e0c5407c80a508ea011c035812312ee092c0a6910525160a5c2b89256900f0b9417082e321261e04abe87c1808e4fc20cac0a5032a0794039824a8f6b49641c790e68f434b74267468f8d1e4a1a35cc4cf0a2e50222c2c29b0a730a64811439f80e2522a140c7a10b0a0b3c3e08807102653c42a0812d13820a0416982e91f9e45548d382c9014a0b148cf8539073e1ae427e91990f6a20f6146913e8503201c40994f10502150416787a1230e45fc16b9147059214e435c882589821f0a40ccfc5051a44ca409c2810f420b3cb01881905a60ba4409915490331e84b018281059e461c16b914710273c8c7444807859e2b34b3a87ff8fbe01c4a4447c1899a0a0614087a10f821fae174969e8f830a043d087ad8f5a4612140c7a12c060b3c14082d305d21f048aa42818f42580c167918705ae451c140942c8fcf0b4c17491548f8745f427e917a8f77573c26747ad854e3f123d0c7bb05ca0b843d0957d05ca0b3c3d687c1850246c23d6c2d105c21eb23dec247025d1eee26682e505c255f23dac3a92b691eb614d92088f430b8c170829b21210a06023806b05011d761c3918885033a2405285ff05020b122c2c7a105d21614170875c850301d40178281035a0d5c1cf475d85160a8cabc913f03123f3a2c2c5850eb91e960a3802e8f2b14fc3ca862b27191e863ae829705160a8c15291331f8a06248c2475da2ce0b9492b473980ce59aa395c60706c1080e00382031701089e0d985a084330864113812e8e131ea43dc86da8df706dc02f46ed8ef21ddc95c46eb865e0d0c65f46df95e20cb4593454f8bda198c2a7857d09cd1b5636488a68d8b031c01746b986720c9467046afa6c2))) (q (ReplayFast.packedGroup 6 0xce4856815f1861226e44682cf2bed223636b82cf01c2150440cc819269d1b5e1678071253e14fc36b484b8db620663ed84648f0f1f443e38db68c4f188c313906b23691bf6314829f0e3d1b5e07086db0fb62e6a325c0f51291172616181a3031a20622cacb670b5e16a4620441b8c564eba206c8ab1a1d102e3af841a85a71ec416941e3881a16540f1432587922e0a169c67d10790b465ef815f18890b163ed86d68347068c8ff82d122e9068e17281a281330b1429d8098813b011c8cb84b281330b141678071013a0264a5d8acc858b172404ec787271a0b4c04c929f0112021c2648787059e0384516844b048e11bc04c82c520de080404e42c581c2091c205844b26aa11bc3c3811f01660b3c51687bb0132038420e80c712ce00bc1628f430dfa0c9432542d390961e1c04c853d059e28b4169906e90971e1c04c929f0f76022404380e1059e212c51685ef04f23542425c2cf0f0e1eec07085ef07e11eee192802a8bdf091c237811f12ce031c06b85ef00bd1e1e3dd80990f0e0b3c4258acc90a7057ca3e484b80e25c023f3c4e325ed1e1e3dd878715b11b763d386dc8f7702643dd96748f83170c27c47bba8b202643c396748f430aac2b645ef8bde118a3c3c0e1146244f429e80990f751bf690a96910d921b3416892188c97340c6068cff038234222e4c0992ce9154e32580068a1b004c8cb85bc8787090c0fb439d8f62101c1df42ebad220e3ca3442c3938e0b947df42818f0e212a0b0c1270242017a04cc2cf00e20b3c04c8161145a4bec10b821f059e0e7c23a84b320dd0586161828102c1077e3fa8b0482c30b3c03881df058605849aa80e10fba026469882cf29160c7497d85df1476087c10b822301fa4dac1d881fb03e2057c3c387590c8a097451884f684bb0384167906f1dbe20620b0c2c303be026407082cf00e2522c97d89cd03f628e411185df07c21c340b087a908fe0eec44680a3293d058604c82cf00e2522c97d8217043e077c18e8a3903f60b0c23a80e126d60ec4031825d1462099497f805102c211240fb85c127510976167807108ea026418e81df05864bec10b936b0762018c1d4948b139a28e42ef870d01fa087c40e8307005603848378edf1032057c51d844903e622bc27580db005e05542a986fd27521c7c12e87c085870b0c175430d907a018a175c099059e0e7c93541e980de09fa0efc2cf013201c418e92fb00de09fc2fa81df04ca41ba0efc2cf013201c418e92fb00de09fc2fa937907e2527a0cac33d2d9502660f48099059e077c0388195001a0b3c038970101c228e40458015008e012402582eb061a11249aa85df05962734a75870d11350c360fd82cf078628ea0fdc33b067a2aba006c2cf00e20654183802b08ea038407c824701120c84228964b0f4e1f7400684630992006a006c277060e00ac23a840305821024485800c83bf0b3c07081e9061a0264122844903be28b40fd839c832b00740ca41fb859e038404c81e9061a091422488f703bf0c1c0158475014a077c7b684b303f617fc33a80f9019e0c82186c2cf03d228b4286830d073a0262286c30d1a6e0262186c2cf03d2130c052818f024a551c23a80e1118e03e4183802b008e021c017814d100e0264516854520c602cc038840b07e20c8423193e708064d442fa86010e3e038420e833d1a260c3412e845ba2ee45641bd90ac861b0c3400341e981320b3c0389701013207a49a980e1059e28e422d85c90a1a05864e682cf14760cec19e8aaf2852177c132870d02be18b40b0478d86760cf49ca450d889214322e4c44b0a1b4bfc13280152c71116e0f489d8873b0b3c0389701073a0fc441041e981c228c40f48313227907a6167807101c228c40f480990642527c228c47d0a19033e06781e083d303840f48a312279102e3ee8c6083d3038402e809908ea0b3c189840b146207a400988ef08fe527a1e1c15f0bbd07a698181e90785102eaaa8098878711240ef8f6d00be17fcb60409981320b0e46f86d8825f45d43f390f6813304bc167926b01c2026422880d70b92214a04cc2cf01c2116c07084030586102c04c878d11be0b3c935812f04020f0a3c6c09901c204bc20582c308060b3c93583070056259c1e1c30700560fd41dd87a928ae20f204cc91d059e49ac1f580990786237c09643c3859e28b41e188208133237c167926b01a6038409780f900e20c8496e840b058211d43d09547118e25dc04c814d0f1a201c409412f859e49ac07c891f01ae090c46f812e923f03841678464923b0ce419e8d24922716bcb22490d86260efa477c09b04fd115e22b83d11199237e29e853b123d1e061d8806285af0b9416b87812291065600981949183181c16548bd964e2c3459592e3154922be267944b2811227611d8aa48b47168c267488da4020b5c9374881a9161eacb254853a7a613da186c30d183516462c88bd490971e3403144618812077c230483d8e6a1ccc30848258ace13e240ccba311dd19de33b80629027132427847eb8e3a18423f3c37724490bae589905505d642ea3e1c0d3005d1f067e882a72365192e5d08d350fea34fa148c06308360a4439b44fd96a22d242f98ac885a70b2427a40e181c20b3c9d88a2d260a0b4a216c483090a085ca68435d8b8a07e2170d63325d90b4e169835d05c20bac153929486bb) (q (ReplayFast.packedGroup 6 0x17c6807829922d9177e180840306090f8e1f283e317990bbe17783e307d235ea2e4d021054e4a3a2ddcb59177a35f46178d7110a635ea2bad72d12e10cce17a8a00829f053c02f40418666036402044d9855e0a346ef44c5a0120a348e24333866601049c684c51d6a13648a2947705c70b8c1804541854e499229fd255054e4022296cdfb24bd143638e892882bb057468b43f38b76356202ac92900a90f3605682cc866714fc19943cb853246aa199cbb900810ca6a7f832882ab0b040aa42fd98e61a2c632416982d22de2160c5c928f23252143c4310c1105a65b88b7f2c3e2d4a0aac50d18d904be04496c91f85031e8e9917f050e4072044c28305320a5c7eb4041a71a197c063854102b60104642860280834e3432f8041018e1504044812d16ee056c35186a10f7211cc0aa83bf048e096409780a10c220d6c3e1408980e20224092815b018d022606380410a82022410082c1274a1ef40b487b90d421a8caad83bf04b2253c1ad96fb0c210b060b483f5066505a62a0815a82ab1ee4ade40d38cbe1842063c071018e14fc47a40c78a7e05b4020938d07961e5409680c701a6003417e83f308c2197432f80d713821944296948304ea00bc40c83cd058213c42d3815502d20ea44348555a0120a648b341558ab2159c0aa452d8a7e0f2c3ca812d001a118406b86b507ea119429697190aaa1724a3c45558aaa55f221dc6af0c210fce29f8b770e1256f217ec9cb13ce278c4eb8b6905f90f3e3ba9042879b4f4c47693f6879713349c6439d838e4122136c40705b501060068041271a19441ce8b7118ea324c647954b051a149a020c54100821f6c515404184da010423b8b59001a0f2c1e6941d04d60fcc32883cf0bbe1b5c312954b0e4e39bc5f781c911750f3e9af843b079e16bc65c43f3801a0f2c020847707e609b41e6941d0f2a213cabb93e70bea18042f8847708ca143438f96fc879b09b40208477001a0cb4b8c8c5d16d22faa136c041001a192c136404188ee01021e5c3e307962db2136c00d16f232c463c83cd04d609b4a0e8c58808315d402046d797fe10f465c468b887a2fb233ec75900c5196e3d987968c975be4659462597ee10f465445f18fa61f3465c45df96fe10f45a945c9886e10d46004555a012493401c861f273221f447295ed266e15522cfd5d7266915568fe82c9249d0f3e1198cf7079e31da296c5f1000d14366328c732c3e2fb2269c61f092f419c3454461ac9e324c1f18b7c887f090c4cb443b97fe0f3c5f7409b855e026a0b4cc8f1916324c0b48b708583105c1608936836706cc2cf44338586305421d8c1e881311cc485802f00be053c1df40418a7e01021fdc7cb289d03de07b864a878f1864470865a873b1f7c56840f18c3203c424e434d85b20d341eb83df17810d3600383e907ca2e5a19ec52d2b110cee13292ff0bea189219cc8a127310c96a028f7285df55ec5de42d79f3a3f0c1779014858710cc21f8441186907ee11b8ac4832b20f41dd40e182f63adcab940db88de134c14f856c813b011c9be809c8133088c3488320801b0b5c1e080db064a003404c833b098e0b0c1678a3903f641bc038833908ea1944070819509ea13e405885a7069a1c8445d433b86720b0c19e8098832b0034167819486730fd416bc0db064a02642668f9705462082161c099001a0b3c7458acd04bb1f7c0f9c071092d036e16780992a0e00340708071099a036c23781f311323b7c19d847d06720c74161825d0c86143401a960b073a07ec9b485df02be0b5c340829923690e7606d809903e60cf6263881486770b3c070800d00e207cc44c8edf01b60264266950706724bec2e4821729ee07ea19cc09901b607cc16780e1001a5d6c0fd8a391e463db4224844b147627342ef833d2d961e342f941f3801a026416780711d16036c3ef849681b70fd416780e1001a01c456688991dbe11d419c926b01321334a8380190b92131c36d87db2722118496281f3062659dc02f890b01b611920f9c00d059e49ac0388099098e2b3426085290cbe197407084cd2a0e226476f83390b92006442581f31132036c278897f0cf6139c2aa93f6813b231c04e43398676003419c8aa4864b3bc404c42e588060d843038f6c840720f41df4109848a53da02ec20300ba0f841e3405d864a2e3a02ac67d0c21003604c84cd28b20b3c070800d00ba0154038889901f211d403883f10642522c1d8834c80bb0b3c04c805d1e463a2494f824700e214dc00683f101c211fc23787bb01a6035c063853d12ce04bc084846301323c8c2e182e509ce13c2172c8550eb2068e1499368825f021ca394109a92a00bc1ce83fa80bb14fc167805500e223d202ac3f5001b026402a8f831e460b3cb2587ab048e11bc070805d01f2220419088990596190c204805f2d820034263937080bb026426682cf013201547c195071e463a2402e405581ae237c04c84cd059e0264a83805500bb068c15182c280ab0b3c063889b1232026432180e101a62ddc36b888d0aea198479185f90596100c02a805d0e6e207401781490982551c2b3880709e101761dd880904fd015607080c7059e02644468f230596100c44d86430cc218a402e8b772a0e2474232967f267a01541dd87a928ad015604c86430cc218a448e87550c26042413f8d1500aa04bc98482e50d92) (ReplayFast.packedGroup 6 0x16241de88a1125d23b6038839f08a2261a44dd31d05360a3cb514895a64e455a1e9c3e907a51ef622981fc8df700fc5e34587801a595207ac4c901e90f16180895f06090e8622a830484030c7cb0241d7878a2eaa0aac46f08fa111c37d40f5899a075c10087bd01ea22544c0820103ae4e943de80f5112a0554b7b94a30bfe1cda0ebc8af09ea08042c481d728ee130c1d08f230e6d075e26185890402055445781d70b0e26323e4c2f50859075e26185890402055445781d70b0f012c516948727e656c404585f700ce1cdcaa3851912ba4b0c493891b0e1a14b667492b689c3446414790c283af130c2c4820102aa13d445783a1129a075cb7b43a189c2551c5228e8a83af13e42b3939d0b1201ac0458031094a21f447281d7234a469c44082e38cc61cda114c3df12b9075e1f8800d2b665bdc14d83a903ae4462100c34d040108664b08345066232fa100c20100964fac261815507ea5b34296954705c50806266820102aa25ca100c4cd02aa0fd44b84155899a055410082190f7a225407a89810f7a03d49d2800d09ea22bc4cd829705b25a445bd42198402130c45785890432521c2fb82290e6d086626188af043208a6aa3895d07be246a10cc97f07ba0a9414b8587023241b2100c4c30452055427a88af00f6080444a95471d16137c7c28bc30432012c045806900ce14643d58f65123624949b5421982aa080444a89028403055449e8589130222bc114815512fe4b5c4c24155845222bc03d8999043226e410084c302aa4b54aa396e1045a3d9427c834d25ae0d342d393470b861f2448e913682ab05541a6822925ae0b8e51684f5115e01ec27c85a72e1e1b5c2e18b5917aa0c0c20e82e3074223b44a28c30874336dc6228da91b6a0b441d042e3800e34d45d08d251a1a226a0aac34d001a08a427a88af00f64b5c27c970f05c6170c0aa88e0933326744578998933b16244c088af24d6162427a83010cf61cda4cdc3010cf6291233ec7dd0cf926662619547121d265e16484472b8119de3398676932b249c221894e84530fd4114893d899a11bc10089b9048e4b543de80f513021ef407a846f040226e412392d5274a003439b86630bfe528c2f9d1b1226a1b242694229899a08a22c1c4530b0508a645784c30be6551c48d895d1d160fd411484fb118e0fc403d89030096521c9f995b1011617e403385190f721eac96189df27f20d9422392df045a249c3869469132a0a3c89590a3127a4a5a4cad07923c247dc9ed81190671240e27a88af0986551c2708e8b0b1229122f9c589130222bc4bf83c109ea1b5c0068bd509f25c3c18085c3120628ec54d8adb0be62b8244ac0fb0f7908a6463846f00922254045824500ce08a428c87ab28692606a4385f70e6d25163e489811289264e038948b248114b64c696a52bb214b24c6c97312e12616006955717863e1448f89850b0e2d1c2f98b4e930b0464844829b20c926060af896492ff4184b218aff0a3e2c124b9c2a5052e46924a5d33d129525c692f829b22d925ae1ba838b22bd25960c9823b28c92586692832d1991257e15b845e8873111421c8d2892bb2574197834719912576583833115c525662c38347179614845ef4587955e161c55349518a2a144caa3821704463a1a1e9c3d31725253ea16829b05064752186c473061924be3dc892e91ef5c1caa348ef91ee0d14477494b801a5b7c4a5894da3160a6c94e494bab66457c8d290b52b1e50142ab44218842238246fc2bb11bd172e2ff85f70b95252603889771d15251e39a8cd3107925165b18d75177d24ae1a3892a928706a41e64935926a570247bc8f7186124f60e280b4926b5bc45ea48e1992232d45bd88e11949164627a859109f124c64638589011625dc3dc89de827f180409f492f8b12231c4bb890e92570d14593492792560cc41a38af6924b08b44928331068e19645728a9d0a4e2bc2492c4a3124e1654492492b969e0cbc6854927923a2496681832f168d247666285dd119a518c42d8901123a1d145d48bd3051e561a05acb63189a30f405a8c44923f30e456385211889247689495629237246c198834715e9246e684832f16992466198834715d6147c5784903801a0d1caab48ff903a254a47bc32d181923be1988c0491db16549af48e18fa6226a18fd5ab00d656a407c831e91bf09dc30848c7802e4fa2457c53b0c6922ae33484d28f771eec1c4837121c11eee9178377220508a63dd81db04512286acd85748baf215c2eb44f3824213ca44dc3e72e290ad61ba82b4911b003447f45058fa21412161c00d13090b0616182c085cb0be4172454d80861532310c621120512b601f84ac8e9b17dc3a64061807e0182440c00d1d451e1e425891a869700341a544d9abde13620d3c2f7034d128e3e78786836308d425140fd81fa06c2429c52328fd212e64b80189033100c2fc82f50bee32b4165409b84d6026a3e1c0392e2d14161f085048f471f3c3d144ad801a12b2173c2e722e51eee44a814504511eb61c4838b21f11e5e33584d2892f187c8a584968f2b42bc8be918722fe010c47f40558082006402a478d85f213d22e5c6070b951cde27a84e70daf16e427c46af833a54b2345c5850f59192eafc88ab1ee51896671907119d5182681e829923450ede1dd972d121506560ca8255076d180e18085df0599)))) (q (q (ReplayFast.packedGroup 6 0x14d42f047eb965a16bc55e47b58cd619a4901473d8fa21cf23d0c7a1070e0dbc86d47a1a20e0db49194795808600e47d842a98552046408d8f9e85170a8c1458fd88a0f4cb434640a98152141a3c9c01720fd17563b985d48e731e4c36d46c592521b6a262c8932669041e00f81070295126e646926f0eee499a240cbfb156a14845fa425d900202f2097c56709e101a6a0f825d025e1f7c03484c70e12481223acfe506123fd212ec34d025f507c12e8475059e1ad439c812f0902126c17a861f098a57b447493b712121b1425244c59fd20a348db425d898e1ce4204847506060974262804109f213d405887950b8a1d2a3cac7db02b616fc3c9d30f27151d2e9ae94bf15791ce635a84750e72402c80a8fd7059e134c3358fe905ee0a0c7e1473988ea126c35a8481059e0a6401c9621051a19ac89882f7236d11d626387390ca20104204847515be2a6c56d84f90b4e22ec3938ad68e73541c097425da83e4e0412e84470fbe131c36d86a126d6085c987930b0e7213d4ae0830127d6005439b473985f604ba390c77920991c6601f96208e2719acb1046c5807e3e72359c375071a4362347c0df2e1d17ce1188aac83af08fc11a8a9880d3075c03445ef8b5a36aa2ebc039008a3f0a2eac61f1eae4e622ccc71b0fd5164e80b838f1f5d16261f18bb68a8b1a9c47f4417882e0e141b78fc0882f401c1b58fd08817102c17c84168a5b0a5c1518fc889c3037402944b382de254a24dd015051a4732240d00b051a471a23ad30510410b96172922088e714ec384442dacee0222210c06305261aca081c51902065252044c12f01125ad2204d3c3210d1016321874a87a720f41dc43cd801623e21cfd35927b10c7e01c8084863300e40218fae85d71c642f3871285cb498c1bc916c85a759b465742d1ad4e31ba165d68916f50a762de949484fb16b45a0422d85b22df41ef8b6a84531ed48b3420182960d920ebc2d907be075a0d6c4290886358a0cbc319112a0ddc1c791fa831f13e427a85930c8905560e4905a829f0e2ca2e414d8d1e45fa091c3cd023f047c5a585231b29047e28f8525166d03d68c692a506f248da05ac3ab080a017a04ec8570ba9022e3dd9184810f1484644406d8eb24ed200dc4cd0035019e02095cd2481011e3dc82d2803703d402380d901ea011c092801b010e019c08f83f12c961eac00687c52dea28c41cb846f0246010403d8d512b520c7c9f38201115a226417285ff00d6053416581dd0ada169c362898d263a0a94366814f16f501ae2fa827c80d30f4c0034067808e03d406c8047008200341a680f5023e048c092801b07e24ec4afb924100e256ac18f93e7115a22642fa85ff0c02052c16581ad00ce4f7c38f96cd259a31ba033c00d00f61074b6688e0808f132407a8047011601a400d83f1013a2f0c40488af1f0a019c035806d032e121421687ab12ba246c28c82291aa256c4116409d88de162407a809d279a063a034c01b07e2132407a8047011601ac0338635121e0a7418d401b81ea006c06c80f5008e1624045806b00d2055416884c901690b462ba87a9090902d607a801b118e011c045806902aa037c40488af00ce01ac1e080b5290e56c402c85f90636257448d82d106ca589497e839f0e7208b6493870d045a14b2168c95d1012019c03584c313be1ea43d887b90f261464493870d045a49142708373250d08b63868919123e110ca7682d1220d02d607a801b118e011c045806902aa037c40488af00d601ec17f82eb045a10242108d4108224ed448d895d129e46c4b7b89950d9202d2210c2cf16ba1e84276913523625bdc7aa86c91155102603482eb042603d4023808b0b12037c404806b1262277c4ae87b1276a105c16694eb1135055626480f5008e1624463808b00d601a400d8447081222bc0aa4409893654ac2ba415581ea011c045806908a601ac03382f906360bec22384550b12006448588c709860b3c239847f02aa11f4259953908120b6e1b2848105b5102648d84a30452257407a804701162024033806b0986277c39087b90a3222242dc84f10b3215b4382874111fa128c89a91b12dee249c48c84d3123e1994a7695a51ab501a61fa8068879b2d3c6db85211b310e7e2768bd085d703d4023808b118e162423984b325be1ea43d589df12ee103c1b2860707990a7602c8d50832f0bec6a8401b81ea011c00d82eb010e065c07a82eb023e048c0438125008201c40068473008e01ec1a692412bee0a74456889904ee07840c1805f035a5b3421042eb88e6240c0344197ac960e5cb7a87a92e5a17ba00dc47307ea00344818041003600ac19889dc803703d423983f51206049408f8123010e01049d8839b008e006c2a285f329d24b7c3d48475004a060c0a5840900be3d0c0d686c505d600349e982cb29d61d540cb88570f290bae02086c5098601c4b70800d073e528c2fa85ff0c021c7c057894b0bae1d540cb88572cfa0bac24b46c5801a501c63745f388e603d41fa8903023e048c0438125008e130c038800d276223b4362818300be3d0c2f785c31142198c2ff94a30be65bda481c0f5008e1624463809d031e536c4a44475810e1b1407a4201823e048c23a824b04011b1602386c4829f5b340068cb517fa32bc117891c8297052c0a748a189e21464057406981ea011c045806b00d2) (q (ReplayFast.packedGroup 6 0xe545fa84a72dc1120655a8bfb0a4a2ff45a98bf7008212045fd8ab506862fcc3ef8bff0fa254dc32885e0939b2ff40208ab49397006c0964131803604c23e6c04d00925162210c67708411dfe3e6877e8cb71eac32d49c980c60eb4254499986f657a244dc3b113311e06a4b86b10f012136426889a936326c4153828f1fb1271e644851f192103de6519633048603dcb2049c588a60c12056c3ab015a017a4dfc201077d26f62bf816288cb170c42a974286670ccc232485590aa19143c84985930a27124c9c61f0f8512e6ac584b8918319ac1b846818082264a313c681249646d41bb912c881f189c9c440ad815a103c4608200934b0dec94b4999a9e6018a4b7cf3f12de4aa430e92a692df185430b92aa85fb0bf47e2495f856a400a4add053071a3ee23fbc7f72219226eb33904e8fef0e3495543718c3a579a17ec89b06e20e2c80342c185820bf218fc0390fee0c7a219d0431f920de47ff42fd88660bf23ddc3451829022e3dd90b901151fb631187ec8797257c1e548eda00a3f3c1bc9052913b4ac48cf8379247d1caeb2c90508bbf177c39586028dd7533c375472f85e241b2375cd0118651b7639781288d4708f444e45f3847a26fc11b8b2686b708bc2f9415582aa23b215fc2bf05fd02be057855d0ace14ec1ad4551884e110458f435b80320fd41f8835b0fbe1b6436d865f12b6154492184f88aa30fd43ef8147286a5cc427c435b902a5b0c47a86d90a121a84351865f27de2914308895b06b65cc224bc6eb13490cfe4b786dc815f154429d83f50fbe4c3c0b687091cc6018c05784f909e2029c9c540af8a760fd43ef8a2b0a761b641f883f50fbe05b43848e6300c6006432f833f07560ea44948359099a205498785510d421ad416780af0fca13b4ae489bd1332125c1418fe7286e3eaa24bc4971f9d26661468299092e44fa057c99909ea1cdc23e80af2b2e017a2a8c0190a761b6432f83f50fbe05b43848e6300c624a42a88c2a938749dc914837b21f526fe11e889d177919b60eb866c937b4e1c7e382831fb526ee9098093213124be4979272937300fc7ca499985d20c0a23dc47b054e0a3c7f0456f8ade40cc15392a88adf266415392390ade49ca4ccd0311ffa406415a8fec925f4aa491c856fa4220ad49534439996615bc5704433887210ca492c92f2d5e1494492489d847e2272344c9990d1126de0ed81728be3517c0f4831c810f021c6474445888a0fea195c735065514b629685f0936b0cbc67543cb8796412208ec237023926ce8b3829b24a926c681189af851a47523b0c03d15d910060ce84008c9f018c3278760934b2bf41968ae28bfb17f459f47bd85360a9c7d4476587c21d923afd5410451102e06f87bc85bb1d7c205426d8f4e09b215ac2dd056919f6237867c8e9b212c3a6488b803635523d6c6750f591e9612c87a48a1f006402089dc819f090c067447188d2143a148c4710521078612a81e083ab0dec0ea40238b9e008a3f3c4911115158e311856281b71f7c06d426d8f6609b22f7c52f01fe1f9a23ccc7308f22dfa175c8dd05d512de2f78c47189e16a462140ff896e03fa4b8c48528de120a291d55715aa2b6c2918c98923f075c83e41559f420a9c4b881552121215e0eb941289cb247c42b852509c911e665c8c7d08f232ca0b8c17102de00ba2f7c5ef0b5e16ac6d941d78476075a4d1c00d2cb91eb618b971a8e67180439993588aeb207413a87b90ae91d764d18006845308a44d287ad0eba42ba3d6c38106fe42f2114c2290f5a45dc1c690ac8f0f503409f8786935b006ca4f49aba93e503404449a982e600941db49a7a2ce56cc92649a587060df41c291068f431e8464f49a38b120f9c5c0414b82960d7a4d0d4fd28d62c7c2118aca8bfb2b2c5968ab30bfa2d42163c2c72ad1267e00b899dac0e1804b05499b923225fa203c3ad080e018a07fc0ff0a312666238835e8fcf00bc07f87e6925f24bc5944995928a05724c7c70d124d2636215844312962aea23dd049051a47ba18dc31b08f60c723dec5c50f790a1e5828b0b15720a1c57d4985851a0a0c7e44951ab822542497c92f164d260600993ea92ef44f41d4876c92e7306455c8525183525c60e381cb2205077e58081df153d25ae33c831a89fb13f45584931926243fc943837b245506b60d68c4f085630a244ac895085235722f7c5ef1b71252e1a3894a92c30a3c1538fe691db17247d082a711d9257e153829b1f95253e8b0918506ea46ca4a6ca632059252e1978c0c92930d1c1978d02896705c42594945809a5cc46c78145082524f60418b8a926324c486f838d248924c61b98375223921a610f821703e90fce18e878706361ee43d98679028e544a138cbad083e10dc5da415d82ba09c443483f2925f147c2928b2082bb21a40ae8270924b148c6b2491d97d216bc5b2491982461c346c9490389461f2c3ea8dba81ff03fc4c74893912636b247cc90b077d23b689188e1838a4272463c3710716401c15092488283411480090211fe2050481b48afa6424e7a456cb95174a10945cb48ab8cb21e8a0a8c1512b05226e7e883751f812256624842b1849224e4b58dc090af247c5628523186d053e60c84311a3105360a7814c907b306c6a284311a35053e0a791a9071a42d22c4ccbf19d60f845c243e387c635a41f485888bc3) (ReplayFast.packedGroup 6 0xbdc88390d7045657b2137c4cd225644b4361826f223a186400684a52bd621f4335866911ca435c88b868d05ea441c3bc84e9224d09be89684cd22561b3428e8619001a09bc82f89d302325624af583391a4e21e4335866909f6003c04688a321ae445c2c8854f224109be266912b0d9a186400682fb05ee441c86b866b2bda122c115c8e325de4bd414783072d4a432a0f7c4e90f3507a61b58980819709c445640c783fa1202057c223077607a202ec05d009a44ea02ec49b03ca076400c80cb02e216f42b381ed29c608ac2b4805d015e01a202ec49b03ca076400c80cb02e216f4026856703da538c11581ef0ad2157409184f104de201c13e832300ba1914273954f0c0e01940068523112603ea02ec0192b2622bc2d087b10f4e23e402e943507dd01763af805d12fe031a13ec7b3273e4e2a137c019009a01c42f74227a92a01a20f7c04d03de00948ee42218b2a57720f7c53b09361324a81801902e207640f285bd0ad2159c76f8799024607bc1ae87e083df126c2649503003205c40ec81e50b7a048c0f795031dbe50d41fa41ef898e0a120a7c5af04f9050612895d48247009c9d8405d8f32048c1df8aa11a260cdc02e4123824605042a88ae08283050465b84790a4a32ca0a0c42706823582091cc7316160d046a240b98d56162204fd40d1e460f4a03fd2310ee648b2013d3a309b20bec013807f03de1e6404f83eb1a2a0efc163409f87e24f3203fc4db004e17d49f7801b2746136417b82fb101209fc4d8956d128a265418d8927131a2572013d3ef00364e8c26c82f705f61674013831b2ada257448d89f5124d009e06f82fb0b3a0bdc26d85f513521f6411083c10bee184c9f7801b274613641678019009a4f04284880902924db4ab68d3100fe4b7c10b92fb0f66009c2b3822709ce13c428e81410a0606b42518122804f0bdc17d859d09b617d44d487d910124db403f92df042e4bec3d98d31060e4e8cab693c1029214242fb93ef0036136400c804d004d01fe17b82fb0b3a136c2fa89a90fb220249b68d31060e4e8cab693c1029214242fb93ef0036136400c804d0f4e053c013c2c3044e172401384e716ce12dc1378659245e4824811928924f624bc04f803900fe02e2161c4ed09de1ae2013c22709ce172425b802712ea1c3494b9299241a0b0c93b414f85ee0bec2ce84db0bea26a43ec880926da1e9c3e28d31274655b49e081490a1208841e085f70c264fbc00d84d9059e00640268567044e15bc27384f10a3a05063d18007107a009c0a089f7029e075c42b49f7868e2c0242bc2a720e11e8e0d688950856110c38681d72a02308a2b7d56d0a06006411381228a0720f41a38b0a8247048c00d81ad112a215c46694630ade127443e88e50a061e8c6268b4f09322f9a3d1c6590f4657c490b4503919a24042ca826f0a0619643d183752be247e24d4cbc3090a25c4b1587a926b116769f793a305ee0bec02683f5069a167406f962b1351167600d859d01be265429f49f58e1a258226cd41f009a4faa24dce63003613621dfc49b24b2494c3b9925683430684a8740d191f20efc0688ca293e734fc0208b048f5b5bc40ae85c103f9145607c8130885f037c21745138a261eb428a49b7828a26da4f8d01706f23fe24f7c6230e2d27b6020940c93d319ac9a095ec81f7001c63680fb18d1279e39a83f08d131ea41d6868893cb24ac5a34911a9f624424f1c53f13c30a941519022888b16bc22242eba6460e1c175887e9303006c4c0900693270be497d498193260a648b245a5930252521e6c61f0b490c7e1e6831e9327264c9f789e49327006c803924b13c248cc4f3908313c649249829685059e47ec91e80930226264a4f3c01b200e106c153924893c3278402793eb13cb49244f1c01b054e401a4f0d0e50036401c925908305e2071491e861f1212220c40181130179277e95b86c3257125864b091f493bb1f743ed926a93b31f7c1fa49d781ae272a4eac75108623aca4dcc4a5121226e24e9c043007e417a3aec4f70a5e2f52359c6b3194243e22c4c75729510f663ae858907b60f645c749d18a5e13e24e7d40f13b516763d4859c88b31164a6948c382da4ff23a2d03108c70a348ef441591861292116d19b11f6453a07dcb6b04761054637822d01f6196483840fb8a3a149428f8acf18ce196407d872704761f4498a83950e8a01ec25389051e5254e4468848112fa31aa20ac22d082a0104567955d16d510560208acf0a42319c29886a518da2dac3e8841529760104ab5441580821054567445d88c6042422e49cd8bf217d47c7448b8d8257aa001c6e3001e000c24584a4937f20ecac98d4292eb49f43b9927e907f0104057435d811244f403a943529b61ea43d3813f1e460d7441f822310d227141f883bf00ca553c4ba971a907f09141ae943529b644f409f87a9011220fc1f889bf043a458a4dfc289137d242e263898486bb242c122821f06ba242ca1a94db0f4e1ea4111913d1e4604fc03a808902de25d41f883bf06ca5c74aa7490b80ea02244e689cf009a0fc4065890a939f09144e6821d06b92736a1a94db227a04fc3d48245011220fc14482012ce112062408b528bc305f404183e92dfd12065ff8bf707d22fec3e8823b090241c4839865901062732240c3e917f61f44038851d090201045fe86590a3e))) (q (ReplayFast.packedGroup 6 0x155c1cd83f0831f1f94076930501de1b9c2b2963509120dac27c40ef8fca03b484c86e728ee40c40dd80ff27d6005c98293ef0c5649d407781fd037a063c08981a324760dcc55c89ed0e8906f6951927525561e643fb8777183d063e3f28303260903be2b280ed0fca4264a3b9031037603fc98282cf27d6004c9558113051a477cb3b80ef073648ec2ab825d10a103b6a3b87e501da3e9407f9305059e4fac0188013031e5a147fa80931d2a13fc3fd85e525de0acc183949508e9063ea3b80ed0fca3e9407f930527de40940c7905312b606f40e481ef03fe2ae408c832f06860d1c8208c03182a306c36886d31f1107fe02080f918360cc460141ef83de2ae402081ff0f76306a0f7c32f068e300c9858c1a83930b8443481c9291a2574a6893f883935b0c9858496837b06ec07f93eb0062004ca3b967701de0e6c2ca9004831f1f94982830301da51dc0dd80ff27d6005c9f7818e8347068c5ae820903fa06f20c7d0250aca156c0fe9047031e40145ae8209037b0adc208835d130623ba0c7c13d06e61602076d3eb002e18ac0c795c701da068c5ae820906ba0fd2076d3eb01da063c00b826d0c561f94b4284c7139611ba076d3eb0026005c0c7899d01da0a348eb40ed8fca4c149f58013002e063c4ce81bb01fe0b3c0de8623071a262c00784ff01d9063e0c793eb002a1f9426381c90f8212220e4c9d9261e1b6c3508736831f06ec07f9305059e4fac00987e50c5651dc0c79685039207bc41f940c831f1f9426093eb00264c143158303055e59dc1129495281a14a412b84c7031d0abe0dd80ff037a07be2a6828d238506ee07f9305059e4fac01887e527de51dc7dc910d20ba044c76e80bc81ff1f949f7947703763ee482e811327de06eca3b8fb901fe0a3486440ffa7de06ec07f84c1222103fe9f781bb06124354982862b27d6004cb3b949504ae03bc15790e328ee3ee43f2905d220a072c892910d059e00c4253805b03de0c4488a80950bd61f0c3fd862301fe08ac37a911e86234fac009949501de1f949f7862b17aa13a42df87ad102a50320f7c1ef2a8d0c263f282af260a0ab418142af8fca4fbc0dd905d221a51dc7dc9305059e4fac009968521aa044c5ed83070612525486441bb83724c1416793eb002e004c3f2862b28ee12540dd96850392159418882af292a5034353945f098e23d40ad821f02da0cca157c7e528ee0abc0768fa4855f071c1d241c9a0a611ac85241bba8ee1f9423c81c9092a13049f5801700264c143158303051a0abc2cf81bb2cee525412b940d098e1c242948565031d125631584950ade503224ac495260a1f942b182f5051a167ea1d91d68adf1c1441f45638fca4c1418187050c56131c4e5856308df20fc3308787121e11bc23f82928ac71ecc0b6831d07ea257448d8455131d12563f2947720623e9423c96851fea131c2b1904088f3510c812446ba556486c08981bd292a0c1c5ed43a5a3e20a34825436b8da61b4437e431196ba113c10441bd851a47da0ddc1c903464a640e290a483470dac37b82091a9e2d743c4878300c6258c0d140ed851a41da02bc61d0dca00d424a932321361dbc3b4887900ae21ea04bc043091e1b9409d84790942583c4c5876f0ed221e443f822f037604cc46e8557133256fc0bd94bd0e522194433886310b6084446d83a5011e19940ea40578a9a06f41178133133206742ab86e502760944021848f01da0ffc335882d00ae15bc319867080af015c04b87e281db1ca4235817b02760944021848f10ca219c431885b1202084446d8f75237e03b431986b70cca0c4434f41c98b3e07240e2909e8b3f424c0e392908b3b16740e481c721211676470928e8b2b1b94519418f89ea02c42c8818f0e05162633584268b0713e427b853117a90f761ee858306622bc43028ae48b072c443028b4687bb2524197834707b915beb318907237d15463ae84f88a0733b41978b2c89e7425c0e2927089b314bcaa344b78eea18744aa449988f217b41b844958fda510223cc61d0e2e50fc2504085822a00cc3fc8803010a00249a243f987f218e2213c6c92c410fbe7db9003133241421eec60519a1068628a8a2e82831d4c0d040ff892a0502001c6230005008601080fe87a7126c279424b8936092a1b5c7b90d110d7622591ea86b71a8c2f94353846a0d6a136c7b704d90d2e10f88a0819f095406740238f96008a07fc01301fd0d061ee849881c30f54070425784ae237a191c5c101be160a161d5fd008200643ed87910e3625e213ecf951f360dec7d3426f8a121e92115c26f225609f47dd822b053642f213ec27d04df09bc2668fbb053242f414690cb04e318aca06426f84de3eec138827d854e44aa138c26f1f7609c435a912d001a09f482f826f1f7600cc089910f0586435c14682a3219643e43219685220e09f482f912d0c3e09bc7dd81130066003435a89b92bd61f0c43c888310fa17b400781331006212447280bd0d1a110c218843d06a60d2c4c08307075209ea161c61f0b3d09f6896827d222e19a4006826f1f761ad41e6910e84fb09f427586d884fb0b0c85e804f225a09bc7dd86b50c56443c13e92e6858709bc14c8fba84fb187c16780392bd619ac86b82f704e30a6485e426f845642f4266829b225508ae516910f001a13348958619225a1b0c13789d305f6) (q (ReplayFast.packedGroup 6 0x126423a8513097a10542a6c4eb1ea5105631184148a533974294855d1eed14a6b6e8474824b049425584990a520a9c2638f268a5711e49a193228a53126401a84750c46129443c888508f212fe25f84bb1e8912fe23a8623094a21fc46284992da612ec79e41258956126425f80430a26049470084bd09d637ba289c4750c4612547188e29082b1054b6944bf8932125470c81251bcd12f6b1e84d48957126424a847509de13a47188e191c42135444892f1115221e49918e0b2db6389224cc79f093212543a4874708ea006c3ce80390c3a129443c92f109aa13b4387449988ea1d1c30e877b0f3e5b4c462887f094a00e400d879c892b11d424a874709561dec3b984990f3d12ae24a84750e8e12ac2ac86fe89571e7c01f96ce892b125426384c909535b1c7934495895212ec23a803f095612547a244ab8c461cb401f939910f221fc44288c52b5a3cd427496d31e7912a625d803f098e13247a08f871bfa4e649a18478893721e400084b08933173c2e695a110211256a208493a68656b223dc343065e339a23acf9108ea1b3c23d84bf1c0d11ee3678475054e11ea23acf490926381c24a888510f23cc423a84a11c69125624c86ce88eb124c70384751d221b3c09281230456125443c8885093356b42658f8c892b010c9cc44938ba6174402d84b1110a21e448a8f3088eb11d479884931e921fc423c449388ea1b3c150847b897a3e3223cc5d30ba25ab223ace0705363e3426586ce85a3003416841f9835211240fc446f928607d2235c4c10206133403444638ca2002222dc01b0a7a365a210c70d24d9104e21486ae810f021c569441184ee562a085c45b021608ac1bb898082170de40854407822641a21f7c75b27690fae0af820886d7126c1b540a9893602a21f3c49b08410e9e24d89c8815b126c05640b5893602d21d2c49b0f010e7e24d889a81ef126c07b414b8936052a1b8c49b080d0d9e24d864e853b126c14e420189360802199c49b0ced0a0624d82808623126c37e40cf8936033a0b0c49b02c10c2624d85bc83c3126c0f042f3893612aa170c49b09510b6e24d84928593126c1b340a18936028214fc49b053d0b0624d8f428527126c1494079893601e2031c49b00c5017e24d805e8257126c0208019269604ac2cc4227a7d6004c11342b38b5e08d49bf9377074d0a3e1c2822a820f126c16d8025020d09ce11c82f284a70dcc1ba822a841b08bca66420b87ce375a0e5c42925b5061e22894e882ff16bc0c3416b9fee0a648ab40d182be10d4a488c3b299e082c03d851d26ae0732062d6ef1f6d02ee0ae81ef0581015627580548013006c89e800d01a2031401f81cb00120a3c05d884d0d861284b1188790e263f740998fd305ea50a4a85826527a63eac4b0881907ee26647ea40bb80120a3c06886190396031401f800d227a26c442686c30942588c441887f10fa3f7440188dd11ca0acc34689610ef24e8c23d8fab05ce13a47ef400983960314068913d02fe4efc4d88fe3007e02cc00684a110f2220c41c880d100602ec4b093a32b5e3edc7da8017017e02f4004800f065e0d1c0b5871906e617a480182730736353a05dc4a110fa239443f88dd1106200c43c8839007e003425b82b523924bac1ba8fb7068e0cc42f49003271e02ec2fc8009174e0e6c139417fa27a072c7f180c501a22134250887925de04cc1068ff305ea50a4a85826525fe17dc40c801502fe0fba0e5c0d1018a00fc006913d054e044c146825312c2542c0e582f523e646f474684a083970a9c14681130396431c00689b1038a47cc60e84a084a70a9c146913d01a2031408981cb218e003412989b123e60ad61c687750931094e01f91f3094221e444181331006570cb0991bd23ca0bd49e983f7080626648e041cb807e00349d1942923e62584250888310fa200c47295c3017a584c8de91e505ea26c48e481cb0d9211ec27491e8818b0314068d3bb205e0a3c7ed40c5a27a0ad417089b1059203147d18fb7274621344b0942900b203bc4af8ff2818b0b844d8913d04a60a9414796bf1f323eaca14802701de01644268041018a035406886c3128a2b9a170d13d05c20a3c5188f9885c344f45188fa285930ad4006913d05923e8c027884d2b5e258402c877511823fca164c2b5001a44f430c828f2b1e3e6443e88e500b221346d78fd2856b003489e9075054e0a340278a3123aa47cc97f95af00b225848de8775056a19ac8e080ef06e2431a159c77525d61a342f686590e210abe17892ea84bb0e3425b4233939a099a112d5470592144a081c6a52a8e040a104d0fb03a7074c00d8fb083a7074c153910283a7074c26390fe83a744140068299215e00e4213866b21a2074c9bd905883a7441401c800d084e19a487e866b21a2046c30f890910f6227c364852b09f602c428e8883100621e445180b3002216442a7910083a316b43a7819f046621cc437882310d623ac0e881d3293616343bf93d1027a1a1430d41ff87c2491a0f7c2b70826087c48840d1a7360fc43d480d0839309141f541bd812a1ff20ddc00d286d068e321839e831f06346c240ff89b60c0a077c02701aa58aa076c0d9024502dea3b93eb0026005c0769031016e48ec4ce8462816f03b40c792ab0fca426498282cf28ee40c4077811327d600c407f9685137602dc3fd81330376) (ReplayFast.packedGroup 6 0xa4402082cb068a118409282c9047619648388c8a85970a44020800d05950b461488041024a019c135800d05860b24971968685930034b2642c3801a31ec3028cb4852714f4148d26b0a7649ac006829114561b644ee86510526021c1a18ae115be2a6c37c956a852749ac56685710db10a461fa801b0a5a4c1436c926a851f0a6415190ac850b10ec27b40b5850a02d42c942859f864e5c7d4409b81363ea41418faa818b1ef406241e1801a5a6463740778c9a01dc0f04269a5661dd495a4109878204241a64263a79e11e212cc47b0dbd092600686d482c30034203414f84c618a43ed86c4820f1dcc3bc9276817324cc0a78b450b562d2a05ac383051d02ae1a189b481370a6414690a681033ab415b89a280ab19d40314047a6521882012c02501561bdc0408259008e01544b3816080ab02ac01280472c76010402a82d3075a1cd400d9369293d01563c5878f004a1e14055871d00361bdc12c86a91282015404d84cf07ea0bcc9b3409b8f7201041f384f080ab006c5bb87b900820ef404d936e808f00943c7853d09f1009637b8025089e01541b24025aa16011c012856900a613240239432815702d40559432816b3a74227844b08061a0402340ab8a7a1bdc1b18055802e00963c7804709ee1bdc040878b0f0a274402a8e9d06c626fc20180250a22139c2ff829080ab011c3c784f90a76132426389d109ee1bdc040878b0f0a07ac2ad82c9260e02ac1b280250a22139c1d3805508aa09243a6810681571e3c02386f70102156c98384f7059213e426484c70f1607ac227844b049201541b880b50156144202ac2690509011e05c8403008e1e3c3c587850dee096438e82c312520a4c02a86da808f011c38e86f703d602e4227879306c625a43c7878b0f0a0964278897b05a216641868d530c7e133a168c25906663c8c4a384ce85931e2c3c2825901360ed416840478e3a1bdc0f580b9089e1e4c1b1896908061e2c3c2825909d6011c16989572d42116c00440b983d61bdc1b2845909d61e4c17c83610306007c3c5878504b20b2405c845b077a1c7402340b988b207ac37b83650f2613ac1b0878b0f0a096405c832b0b310b2622c81eb0dee0d943c9852f08aa0d840c1801f01021e2c3c28259074e255c12482c888b7026c9b644598dee0d94012878f2e120d84b1d878b0f0a13c439c845905a60e9c1da873526d2354222cc6f706ca1e3c2789709004a0964339938b0d5a16620f9c041003224a2015c307005625020f5d35508b2116c93589dd03e607aa254c3ad00c50006000961c80af000402b40978002025a24dc001168512660008990892b0004ad2410d80020432249c00111ad11e6000882884230004108447580021fca20ac00110350f0e00088da876f000441742d38f161e1403142d186661662150c7a5076d0a7e184827e83ef49a48b883792445049e35387330c8e01a2092c00d05a5048602082d081ab02bc97d81a2801700342f540058c520a7c308400181aa1304092800103ee1a647888f45024239d4b1d80051df6392c1e1800a8243000409282a100023c4409295f510f2228cb6285691c9503560908001024e035473a42a18ab63cea093c12709761df409082a10ec5049e000812700021324261869887871de424941279bd612ec3ce412183ee1afc09240d585363d02005c4ef1e7900160fb804d024a048ca6b81270242035416d40018002002c00281f7078613ac7a743c38002002c78e8f770ba6174430f84d509ae4bc424d400b8ab60492002c01b0f3e1e7401c8479110a21e4252861f0e8d000600288a5110e00043cf95ad09323c9a002c0012d8a0f0c72340018ba6173c2e880010a961524002800a8003174c2e888a51152221c43f84af0962178c000400b8016179c42384b083ef222429781f6878715a409241f7824a07dc3df856b09f107de09283c30dfe157c20a81f7007e173c2e6877b038e16cc4628834878710540fb96c5115221fc250874683ef1e7c297841508ea1e7c24a85d30b9e17346c581ab07862cc42e0853b03ee364412283491ac90f0e20a84750f3e12542e785cd0ba6362c0d581250aca0f0a24ace470ba617342978c37038e174c2e68f210b9e16e46c544758f3e125423a449988f2126224ac4950933132c6f34495824a0a649d18e7088eb006c2544415824a10542b48e0a882b1d2420a84748927173c2e680430c3e56ea20ac4931c3a105470c449389761d2223ac4c71c591056249958e824b12ac24a851b0072144c09284bf093213ac20a8f81097a3d4a20ac4750c46129443f88c510f24bc42e785cd082a16c47ac877709ba3c2c0b28ecc897f12ac24a851b0072126423a85290a5612fa294c4751cae105472e44958956126424a852908e9146e2558499092a11d428d85299c323cb4790888f09d63c5228dc51b024a12ac24c85291f02153472b81231d060114299454d89563e0424c80430a6712f42a6452988ea14a402184151c02132424c4529824a146c24c85290a66048c2648dcc8a6712642648dd28a53126423a8045082a1324700451b88ea188c25584951c6238a428d96d2824b049429484990ba61734006853301b23262294c49500363722092c1250956126424a84750ba201ec2948e191e5a3c84723812702421dcc0268079001a0b6c8e58cbb2bfe32a2294c5290072))))) (q (q (q (ReplayFast.packedGroup 6 0xaec263817582061cda0b1c2b900b1027e0b1869100e6190c13f83b30066027c0268051104215743098031073605d48b4916f22b20c94252417584be56cc418921f0dc2497204fc69100e6190c13f83b304aa027a0b1c69100e6050c321827f0766525412a802f013e18aca288058828327c47e140ada6d6120c3d589928067190c039827f076652543488223006602b4315930502821acc3d082f525f6517cb5041418c86088c05687e50c56099c00a930500e6525410e8255281a517c26082bb0aca131caa38284815b1a4401980770c86006c0b1807304fe0ecc0c194950446456408583730c5201640c391668067190c00d816300e609fc1d9818307365254348822302ea4fbc02c85691f860b3c96691cb20ca073c97d82ad22ea044c019917722b21b949678e6b22d2128443c888310fa04cc451880311ca02f4b0980110bd60d5404780ad03ee05042b095f922dd02b60e189230cce02b20b1c25b0c8601cc13f83b30d2206840b1810a8343190c00d825b00e609fc1d98183292a1a4411186290ad201dc1bb838900b248740c3d40d28be151417c805282c7190c00d807304fe0ecc3488569053227c2015c02b25f504c60ed81e700bd04a61c78fe682430e241c5822a822b0e140f440fb8216086207cd54712a103c694287732501038e2068f72815b0674108886707fd01de87490f7015a01dc87780e309de415a071c0e321ea02b403b90ef001a13a437d90ec81c701dc26390ee815b43a487b861f015a415c01f807721de129443e88e5098e43cc00680e321ea0a9c3618faf114e56c411540ada1e643a487b80590c3e01dc87782cf09d614f406f90ed01c6069c17d90cf21ce1de41fc8163137a43642be962921e1029636188810bd203c203bd0e921ee1b2405680a5219e01dc82b82a7053243d49bd90ac81c7006c1478fae819f011438940a5814a02b600d8fae814b003401c858921ed01de03b90f5014a130487540a5a1ee006c7d7805b001a045401f80b30a3a187c9cc842710da13e419e887910fa17a42d3888511ca3444b22868c80ef006c1538fae80e31c040ca4067848a07e202cc059001a03441a38acf1536034435a805914720f7c006834715b619643e7823b00ce2b840f5848102be0e4456b406780b20034068834715b61ad451c83df0cb23a2c0338cd50e1a12044e782450a3a148caa685c5292e041426c954300ed01660688067001a01641cb80712d360cc462c8c5d18be19641f48c5119aa1c3424089cf0a3a275a038c01b00b2019c123851526a6131c9d889ac80b3006c033824701a21ad4038800d0782038ca7480fb291603e428a898726a60fc40808059014a02b428e83d301660ebc13b80cf00be12040cc8121196231b432c809d0912022a090c00d02422df45bf8b6b0b5e110c39f8ea88243048400385c71971048632c89db139e232c455870526ea027463987752b0103ee07d80d12d36019c07194e9078200341988c5918ba317c32c833b18a204a4386851d139d038e1e080d100ce01c400680e32d3604841988c5918ba08ec32c833b025214748388c568253034419895cf0036019c1238071001a2704b70829d18aa147c81f412180e2019c07180fb81a2006c033824700e20034198800918b24c1429b8c550a3e242a071c987291603e422883f081a3019c00680d101c632d407d8c6f07be1124240844b196e53b465740fb80ce00340718cb501f631ec09096a9279a32dc240800d195e08d43e8845716f504861f880fb80ce003406880e300e203ec09084c7025232dcba7875b0fba12a2094c00d01a2038c6578067196a31bc1ef94ed090209140ee81a913ae52bc1d5835700be19e4745412180ce03ec982800d01c632d463783df2d524f3400d8cb70902110c2aa40fb80ce003406880e3196a31bc1ef800901f65aa49e6801b196e1204221853e81f700346378caf07525d3c0ee8cb729da120207bc00d01f50346071800d01a212040f58cb5196e1f1c09083c101ee2b740948b7b010608dc6558ca4825307ac0069651196d03de06b801b001a143c07b4121801a0344240850f087e003464180d1090207ac65b8cb518de0ff463d870d07be01c47458add103a048400d908d2a161224a4f412180ce091424181ed2762006ca4f84c702410496263949e82433a2c006944b0a4614b481f8985281a190cb058629267a161a068c0d101c71ffc03340d1801a2dec00680d115ba28e474583e90106038ca258caf0a461f44a70815f0b0d043e23a871481c7147451c800d195e1f44b2994e081a300340208caf001a01046418b7b00ce32d41f482470fa2034408780b30242147409880e303c208bc0ce846902be572c24d4121801a01045bd822f28262334465946326ea072c637410f801a01045bd8067196a1f44641819d08d2006c1238129025a038c28e810f19490346006804116f6006c6418067048e01c44c39353291603e49b88f6d055a069428e93b11e4632dc16181871359019e1658291008249040068461024a019c28e80d10faa0b243668121138e551c2538395191504861a280d185220104006812508c2006c92080670a3a58dc2408c91196a1f4c16580d118dd019e1488041024a003423082cb2482019c168827705e6324465a87d302420a4c0d04121801a010464882430902034409042f3801a) (q (ReplayFast.packedGroup 6 0x197426380d50c524fdc2b284f081e70cbc55e40db89ce19f448740d5898e156c2b48565099a097c00c86290e0a19440a786010c0e1bdc38d813f0d6a13c427c805f0342134405380b30876139c0cc821f036a15f4379945f01aa0f041f880d307ea0e6c20e967901b60b3c349824301e62c2c4f987e9157103ce27e8743120a23f44688823102e0afc0e581d70fa203cc96d85af156503ce55b8abb15962b0455f80f308e1072e58c8ac503962ab215fc91f16322b142098aac84870cbc121811b057e0b2429082c319e633c43b28b868593341466c8c0b19ea280c5c580e51a0d0b0e2ec953119e633c4a768c06857f33346018cc70b5e2532121c60904863f247ff8fb320760ddc3254243810624f4121891d16aa53b45c840d58c0201a409380d4829f18a40a7871e81ab1c2406a414f8aca13e43f280590c52053c9b496a10c820b4c17f414f84be00640a741a580d24e0c17c81a4853b01847f44295898e403c02c82cf202a402c14a861f1f3a00fc20486c91a4e0ce4b10808d09f60b8a14ac05901be0374013829527d63f0a14ac62904b626aa140c57d0aa1042e2e5830081f70364b1a956c81b3131c14a85f92ada0364032829d0066159c7b4940309f20eec17c840481b3036432182bf04fe03ec32f956d08aa0a543158301062a0a04085948d098e272a140c2ab076a0a042b640d98cbe55b422a82950c560364a46810b0556586a15fc62b01f609d4ab68295003e0d7c085865f08aa222ca4640fb853a197c2fc956d08aa0a543159495003e0d9407d429daada11541a64295889e55b2149c1090065043e01983ba81d3169c1ae40e5833a11a41f480830f8e08c4393817d28ea54dc4c48cab021e203c32a86570e0e03940748861092a1f9c33794bc8523003434d428f88860faa144c4a3120636d41a38b4883f70d4c0eb81fa850b23dc0c1c27900de060a13bc80d02cd019e122806700ba4f52139c7d307b62bba137c51d0d1d09b6411886b1de6545ca4e42138d2a1f54a9841a188d62764987416d860a068447a40d38a7605b402c82ff18420c14133804100320fd41f887df25be23d41098cc101a617ea0b6c26727d618ac3f280150a7601640b6830307ea0fc43ef92df11ea084c3508cc103e60d645b94267907e06960d286a713b20c420d2c0410032069205fd4471106200c0e280bf001e262a12fc88b00b1095637283750eea27ba119c2330026267a127c50b04e60a54ab9420d87aa08320e1cfb70226416a0dbc30100b1045617281152d01042e08581b7070a070a0fcc1f90f41092e2dc953c81a70d6415f80d2848f24042494243973e2d5c2d78ba481e3001c6ab80072a22360a06bc0f1250d017606f80d700b908e6129837b0411088e144814a8423082c115820906ea4382105c20b245e0e344c0420b86e626920f6c2ff03da0c020c3d3ef0011058e0b18c2680eb01d40c340c78166031a100c0130ae907e603986b2804b0094a6a41f78472082a010c01f004107a612789e883cf25dca4f41e38c32122a0f0c6a70be1076e11a844483a718c43b041cf90961a1a0e1c36f070e42aa0dbc22b13020db408541a9842a088c10041a58a7606920c3c1872d6506963ed88c30db6061e38d850c82034fe43d58bc3020212cc205415b9012012413740638246082202fc7e50db101561c1837d03a5012602483f500a2013402c8049060a01541d0847f00be1a9c9a78187107d017e2b3805f0f720154024815b07620c8410f8051009a0164182847f0f620e9418082bb002a13dc273855d0b41017e0248051009a0164182847d138a015418082b702b6005c00a80630f6609b4092805f03c606dc2cd84f6824b088c486405f86420ebc02f406380b201240268051060a056c23f805506020aec00a83a5073e1cdc263800880ab012402c8051009a0054031830506023aac09287cd121e291423f8054824b016402680510092018c0ad80150f9a0ec44878a451e460022031c04900b201440268015060a0c04755812508e60c040318675148a0fd2092c9d9009301344128051009204920cacd6d0692367a0adc0510092004c1f8842d293d034e32e80d2822b04541724027a0160164167815b1f3a405401382f905ee40247e181952b660e242b48076832b402c02286b5202e1dd4419934c804f3fa402c815b1f3a19ac805861f059e1ad4af688e9276e0b3c02086b52c4257d418c80271f85056e35a815b1fd20b3c805803f0e2640520adc53b02b60bd48049381008202cc20481a5157a0cb455b82b7199626820adc0b3060a01a4059974702b61f7c8e7899682b700cc3218041016219ec0ad93d90c06125c0ca86290281056e33d80b10082006435382b708be056c3ed853109d2001442a41a585ea40240e293ef00ed015e1bd805683431eac903418786d65c020c1d5cf0c8e1462063c1570b4e071c06341758412514c1c1836d22b5058e176872e815b2734a06409f81b2272a039c38106fe08aa019c05900e6088ca4a80330c56099c3f2940d002a517c26384c1057605d2019c07300b2006c321827f0306525404f818704aa0854111807300b2006c321827f03061b74a4a80330d2252349b580ad0f56058a0c3c4e10a89058e00d8059013e01cc321805312a64db20aec45f02ba269a04fc073292a027c2608223042a517c125816300b2) (ReplayFast.packedGroup 6 0x236480d4063891e3b2a02ad025055a19ac18180ff024618b43ca90270baa13bc81040418b8614ec0208019067e507c32e87090255004600d8565001f002c15386c3001a169c01f861501665884b1185070bd2406c27481af0db20aa409684ad067a0f1c58382351271002e00d9023252a015493984a11106200c005805500224a3c00780950279004694a805524e602cc12f85a700c608240d38085252e1e643b9881110f2220c43e88a310062394a14801b059e408c49188a70226002c27b86b5002202f40468927037202e4a5a854f27820524944408580c608249d181a680c74a5402a80b300c6058c18280c680c7018c94b929500aa49cc2508883100656c40b0902280c74a5402a92730166169c2ce806124121dcc02bc2810b690156007909109d649cc02a800f00ae06dc1044057a4124a54021939910f24bbc93d800d2c460cc447d405580aa003e00d800f0a724612007c25f252a015c8488123041249cc021800f252e15e4904800d1ade1c4a02bc0b3104a4a5402b92972b62408c939861f2b12220c43e88e510064a549418d6f014e00343468085051e55c202bd273001f0824783848f0086188c9918879110620dc00782cf11a6461402b811524aa4a5403190910116025c91780cf84660022045d4870bea4a54045928925de024cb06946d0cd60fdc18382ab294648bc0ea91d4814f4a0c12f811880c74a5416780ce80af4c8c4418837059e234c8c292832046018c02b9255031a046c18f400f84124c8c441880d0c464a0c12f8f070036408c0b6800d00c6015c92a818f031a003c09c813702ce0c7c18781b90462044484880a718fe098a031c38700c5015e0b68057204505b60dd9184827b13a493d4115841249cc9918883070e05b409e928f034a04540e3929504ee1dcc1f482ea834b49cc991887d11ca4a549418249251d04f609e816d852e461209ec2090116156494441199ade046436c8b06819f0bdc6b787132411022e045801b2045022e939813d031e018e92a8057a52a49cc02b922f046626ba02ad2950c3e14f402a9297019e4ca40314055801a14f40db816d230a56cc02a808b0012161492a86f700b2069415b8e58836f14f409181a7a30a066600d858482db069c06f8bc8822b14f484881230412188c991887d11ca033e00684ef09d64a3c93d92f92529018eafa932300c64612023c047273102de1c6926c806f20649734031803600dc05b80310db20164020852d130a099c321827b0752224c0b68496816f001436c405f8ef2141a01bc05f00b2090c18280318db2016416786b5006202dc067801b000a04548d391a31f9246a401b88a711d24edca20804a822b0724067c0cf022a0a6400d9040822b012c067805905f218d408a82991fdd0456022826900b1033e025805905f200c416786b5234e1e5c8a640b780b2045417c80b700360b3c35a819920823fbc067804a83330a6405b4115839202de01886d900b2010414e80b7000a06dc27a81992b82100c24b883f02290a76018804b234e006c02c82f909da0a748a640318db2016417d8030853b19ac02c82cf0d6a13d417d83cd1f9109a616786b50e250726134804a81af072406b4269803609a436c80050532410a134c6d9053a09a400d8243016e56cc1bc898527b20ea414c8ffe853b006c121852c84d3090c5b040b7816e090e01886d882171314a3640b799961b642608059021606dc15c88152a8e10bc1e24031848651dc13485a5016e4c1416793eb0062012c35a96210cd6034cb4291bb051a3fba134c243044f51dc113424380b24fac00a803100960b3c40a86b507ea0d34930846b05c65882112cb0b160a16a45814223800a002210fc5df06020af4af2410d82be10a408642198c02190c5e241cf894224247ce41cba02a402c14e8f9c83931bb413441b5828e0ea46c7892d0392088a0d7d041079e40720d2c3a92b51012e02584c1253a012c26182a72051068e68d8c1b1a8a0acc69f4199932e1e3204fc005107d012e025801b2051012e02582a72539012e94d805b034a012c248809f00b200349f587e527de00140098031212e44249508113033224ec14691db046659dc91a81a3027621443f788010126483c17a84f30179066600292a127de44241bd923504660662025d25b00960a8c814404b834a012c92d82a527d64a720d2d18b00360a6481441a387360ea42ab9234813f027c02c4199851a476a04bc37b012d043e08783b882eb346ca248d3a82bb08640208496829f270c129814e81ff03fc17f414f93020e3486e40db80ba5cc206ac0d501b608ac1c58fa881b70e241c68fd081ab0824246838f1f8902ee2db831c816300e421340af9b2625fc272895902be0f8403b40a7814e361a002c55b0982131c06a84cd04be18a4002856526d25a8409f940d1e46190427884f901624dec05780bb01ba053c06d84e7039e06bca26414f81f20d74081c3f5135502ee0028488815f089440340058cba131c06a84cd04be00640a786070dee1bc40818069024e11ac05781a3000a20543ed8565069a15a427884f90162201c9bd82f9059e34f4217815d017605d2081c5650982131c0cc8103029e1bdc06a84f109f2201c17c8267126906660a786070dee130426380d5099a159427884f90332137c07c82250d4a0d2c16e4199900e0be40d28934829f))) (q (ReplayFast.packedGroup 6 0x4563a8846d10c20edc18594bc81e709b448b40a582f60164126811508da0cb407980410fbe111c08b808f02321d4498880a50d3a029c0c2c7c70e4e091c0ff417b80b20c3c2298455088e0c9c0bd8185049a0cc40954185864a1c340c0833104ee14040d7418182da3354104417b864a0d1c197894b171a33544a4406f8a6a01ba00fc35f06c2007cb0b414b82960c5c170413981a20cbc5c24137804e06e42e285830395039e00182a70015028623680e7082901be0d086d8809b01bc1fa84cd00d2013441287090141013641284cd00d2197402681370f521eac404936d04fe22641504137899a01a49a78809292901be32e84cd0fbe205404f806904f652540378185101204c424340a1809a190c0f281d905260a7c0508309054103060fb82a5120e22d446a8139066a04dc0e4808d0fa21ca406087410c2e023411d907d0b4e1c140bd81810746217440b819102ae093a0c0c08d047641f42d387050fa20db404780b912fa093c0ab820d101e216404286e50302150cafc95931146099c47988b30e2d093e2b68543030202120fbc2a5027204dc20e8061039207dc438885b28c6241c12742a582720cd420e8875054a018443b808c854b217c09c8137054a0d3cace81c8854b0034152434f888e0d3a1b6c449069f0b241a78266866b04dc1e482c884bf0db419a955e844b097c112437584be10e2057c25f015d03ce12f80f28513097c14441fb84be07ea1b8c25f1335021e12f80868173097c05c416584be0592040c25f0101096612f82588407097c28140198032080a1b7c25f07b90b1e12f82c68247097c091436d84be27921adc25f06b50dae12f866c82e300640b8436984be24920d9c01903650d9e00c836683a7097c0e9436384be17f21abc25f12e5077e12f81de86ab097c27e428784be0a1a1a9c25f12b10d2e12f891883af097c0eb434984be1faa19fc0190b310cf612f874a823f097c08f433b84be25fa19cc25f12b90cd612f892a8657097c272432784be249a192c25f12350c7e00c843a863b097c45e403d84be00f218ac25f269101f612f807c8623097ca46423d84be08f2187c25f121d0c3612f833485e7097c6a442eb84be4942172c25f244d0b8e12f93f485bb097c49f42d384be24ea168c25f155d0b2e12f8afa8593097c58542c384be2bf215fc25f15f10af612f8b008573097c58242a984be2a7a017c019005d0a9612f8ae0853b097c567428f84be2b6a145c25f15350a0612f8ad284ef097c58d426984be2c5a133c25f163d098e12f8aa2849b097c55b424384be2b8a119c25f15ed08c612f8ae88413097c57841e384be2cca0eac25f1641072612f8ab2838f097c5a441bf84be2ce20ddc25f167906de12f8b3a835f097c5a341a784be2ca20d2c25f160d066612f8b0e831f097c576416d84be2a720b3c25f15e9058e12f8ab882c3097c556414984be2aa209ec25f156104e612f8b14826f097c5a8412d84be2af2095c25f158d046612f8aba822f097c54c411584be2b22088c25f158903fe12f8b4c81df097c5a740ed84be2bca068c25f1549033e12f8b22818f097c59340bd84be2caa053c25f1581029612f8abe811f097c565408d84be2d2a042c25f167d018612f8b2c80af097c581405584be2aaa01bc25f1649006612f8018802318ac330400f85ea00da001d01900aa3e7c81284a110fa2394001800f014a002a001c0551f3e40942508879276e00fc247800f0016015c2b385650ab20824813901f0dc6000c7f582df0e26194c5844003811a40941e080111f8a003c0058619091e01547cf80031bc60ab404b8ffb04663f641268637104e19a4042405780aa3e7c8129021011e15742ad82091f42409c030877300ae3faa047d02100aa3e7c81284a110fa2394007800b203e023c8138091801a1b0c453408fa04201547cf808d204a12841e0800f00161c142b482091f420da443e88e51106200c43c88a3001a1b0c44090690d1a17b408b87c719560c9a046c00f13c50216274901a808f01143b9804680ab003c00580030a7a409404286c300b20bdc7f58055203102167e280118332003e2638003a04a01640428fc5001e18ac0018ffb1bc600441e080050fca4fbc81380ff1f3e082430e9019055a025a008d00900224e041a64011810a3f14007900904e20a2a007c9e300b200441e09025203202147e280ed001d00461e082cf204a407480c800b010a3f143ca81e30cd63fac17b800f9f3e004427c4003800640743649024800702147e2800300a240749f593a32852409480c800b204e0b3c0778f9f2ba200fc43e81e311ca17a445383c720421cec0074003800602147e280cf13c5000e00290190f2a023405384ed20321e548138209204a407499180a709a2220c401808d0b4e378c7cf82a9001a1b2463880bd2c42024404781bf0cce031c20a88bf11e2000c2ac901e818f40948138209203a4064991887d11ca02343ca8879014e0034364868d0ede588433386651f3e0aa4638809109a2228c2d38de30ab2407cadb93190ae6163c45c83c2814f409480e9019111a406a046d019204a407481080851f8a1e549cc887d11ca13e400686c904921c4c81385791fd5021680e8199203201148128005204e0214810944110fa022e4728248810b021480e825b204a0c1436480d0810b406480e902509da) (q (ReplayFast.packedGroup 6 0x40540078027202d003e006800e804f017c0138051005a01949698096801f00b47ce803f001e40449cc887d11ca017c0138065114e025404b4027804e00b602f81231f8600b400182ed2b660e2c0989016805b017c0918fc3001e40440b28fe9008e405c0028123293d003e02f800f024604647e185d7202e57d44418837269a000c0b2802d2b66119c069400f801e4034334805f1f3a15ac250901710fa23941578092801f13b4013805f09da019402880b51ff2003c04b40b580be15ac80b8f9d094202d443f4097812e000a05ac8dd04aa024e0498002812f009c7ce82f10c3e073c43e88e500be02d408a91c90c7a025a05ac18700bd025e808856b202d025617a8ec90d86404a049c06500be024c013c0271f85024e02882f525fd017e05a805f00ca02540498002812b025c05a80772016187c7ce84a1038a0bc4441887d09fe200c472809505ce0454806900f0c7a043a04bc0970446405a04bc0b500ee402c6ee80c10006017c7ce8065055a0bd404b8ff910320992060c077201603047ce805f816a402c03b805f0012001480b9323001a21fc43e88dd11ca106c12e800280bf02d403b900b00be405c991887f10fa237447281391462000a09cc38d001a12da02fc0b520160c6408c963b2022000c006811500bd02d600680b4804f009c04440b59f86402cad980b502630014a4f4119a01613b408c84ef201d046600290130d824034334800d09a5024e17a805880cb3fa48058f9d012619ac16f84a10e3231c443c92ef066e51b2013c25b05ae00f402c830506020c4c15b949f1f86402c0028033202e50dc03b8131004e04fcad9806501a5045635a86c304e2404a087c4e920210436361871282130c4469180ab058614842928d2500de348206cc62901b102c600680b081f718a407d40ed8e0a08e2075c01b20a503a621e81d0812f187404b40e5832a06fa069c4170281030617882b4815714ec01840a58602052c10f407584521d7c02482010f49002e361800a80cf350418d8e5912e100ae49b835904c200aa01ec075283e019c19880a5061e0cbc0d780750036039c0048325007a0f0419c83f1075202ac09594ed08520c9cba78276815700f403a800907e20ea419c80a50036039c033832f06620c3c0f581dd064e10ac13b4075807a02ac19c832500ea19441e0806706620cbc0d7812b05a2075c3e8815f072206da055c03d014a034a03ac03d014a034c0528059061e3c8c12280750fca4fbc237830280eb01640528a48807b019c1978067065a02ac18780e901560c3c03a80a5007a042400285c5077d00f6055825901560bcc033832d01a21d9c05e80750ca20d2445d8727007902ae033833100ea1944052805927022f0c07281af064a04ac16885af07d222ec39381b680eb02940558075064a4e0405e407581d6019c0528059066201d49c08bc3035e04ac06082d081d702ac05280e5061e03a6020806081cb4e04b548326815711dc03ad41f061d019e05280670156059c076938104620f94121807504864e041188227008208cc21b855522ce062414191c480eb03941198075058903961f28437163a039cad889b2815702ac0048067014a034c113801b011102ae0728067014a03a40c480eb015603b4086800302ba089c1ef8fc3052a0e2c80b410d8ca208fc1a182a302361892076c0a500ce034c07440eb81a64e02074d41f00cd039603380a500b2096402096c3003624f46838c0b0006110c663406780ce25241044067864a03941a38b8d0106019c1b78cd10a3a14842938cef0306118a033c0a5003603941a38b8d0106000c19283e90fa20c3c033832703d6252c19c815f085225940748cda80cf0ce4052801b01ca0d1c5c6808300060c941f4823f061e016466a870d0856252c66d8bc327f2019c3d785a7075241f4231940e81cb0c9402c80ed02da19641f480e503d60c9c19c870d04de273a072c32501da05b411d83e90cb21f44126833902be0e440c740c199aa0ce2052c0a5083a0164060845308aa111c19c80070d6a039419782cb0592058c16982dd05520b644f9822f0f8e16bc07588cd11921404b9483d110c20454383870b02b252f4a64872506a20ac441540e5814a01640608007088e11542298c03197a27ac1218ccd1702039466140c182ba0296060832d02f6016405296c3065e02f40f58203089a09a43a8846d007a04e40c2869d00de0752060c059014a07ac0bd96c3018205ec02c80a52d8609640f582310466059c06181d281830f641a180ab040604e438687c7010608dc65581d2814b05ec02080a5065e03046088c0f0e1a1f1c1ef8b55010608dc6558c0881830294197834300b203046758447171e337416c810d02fa33e2060c0a5065e01641ef80c1088e043c5c88cdf021a05f467d410f80b2111c0bd841d0f8e1c341ef832f0d6a0034a76810f10ce241448b968f2ac21d0c30787250e46195c66b89fb03d252f2087c32f102e0d045c540c1814a0d0c10183df29da0962052c0a50182059c08781810465043e020817a818305ec08c810f00820302087c17b0232043c02081c8821f02940af82d902f614ec36c8709013e01dc0ad810e8233029408c813d05b2057c0dd8913038d046605283df0e1a1f1c08c8cd502be08bc0c8d5d3037d046638683df065a016409c87c7088e098c0a48727218a) (ReplayFast.packedGroup 6 0x8c34986970042090c26c8517094e134427185770a8e05c40b48329036105c60dc85c502e2160489240238a3a054c12582250592015c15c81a50b8a3dfc011823b03150696164874f057205a4143823503b6008c1fd829d08da0cf46a08242831b1b2428e81530496041411282c9057a1c9c02b82b925463cac00d85c50ace062c0eb9031221a008c0c686bd06d5068e28e868f00b104162928d332ea6062a020c041060501e602486b1020a525c03c830912a501ee03d802c8343196421040bb8f9202ea0cac56907e600f205fc38d017d063e3bc877701d5000626684c7000102c605883470571062e5cf82a90a4a032a00ec9cd0011004600e801082eb00740ba40af803a02ba0c4c01d0511039600e80e4810300740404187803a09c20c2c01d058d060e00e82208303007412f417b803a0da20b5c01d0f0d05a600e835682cf00741a9415d803a0d2a0adc01d1205056600e883c82a7007419d414b803a0caa09fc01d027d050600e84a2827300747924137803a0c5203ec01d00f904be00e8310825700747914127803a55ba08fc01d2819046e00e82d08233007460d4115803a09da087c01d1a35043600e8bb0820f00746644103803a078a07fc01d17c903f600e8c4481e300745ef40ef803a06da076c01d035d037e00e81a681b300740d240d7803a04aa069c01d1861032e00e8ba08183007469a40b5803a35fa058c01d1a7d02b600e8d78815700745b1409f803a35ca04bc01d01fd025600e8d44812700746d2408b803a36d2043c01d144901fe00e8a2880eb00745df4071803a30f2037c01d189901a600e8c4a80cf00745f34065803a360202dc01d1b4d014600e8db6809f00746dd404b803a34ea023c03d292e12e41f84045803a02b200fc3a9003d010e00e803508aa00ac00d83f5135626b406c8088808300ac17f403580360074015956d0e3a040c2e1865b2ada1c6c38e802b05fe3e149d093b506ba0fc410b87572b92095c190402b80560bec02785c32b5e1e62019c1ad000d00c633580b0805700f435f82f7009e0bec091803109b61f942fa802b0ada00f427780328057054c155883b12d624b407e802a8067006c2d14031803a00c417b803d1a621afc17d8123059e02cc0f787e50066001c188801b06360cec01a86b909de037c2b681a30a860d1c0ef4035803a0cec09184ed0ada13ac2a189df0aa500ce4c0822b029e082c1b980432532043490640318d7e0bdc17d82cf006200cc00e812301da053c3f2803d1a620d2c49884ef09d6204c01a838d008648c43da807f1b3900d67d682a721c100ce00e81230fca00f4698800706220c6c1b880330ada150c0ef83470aa500ce27684ef00361ae2018c031003a00f417b82fb09b60c442fc80668063007401e82f705f6136c2fc8067062a1c34163400f803a0bac17280e106190006000812310490006412812f003a003c0b28005098213b43cc8001006200cc8da8fcf235a461c08d877701de0c9caa3811e8067003403282992b6603ac1c58002806300142768799001a00c40198035053256cc001838b0e4100d608380408067007436484ed001a001434680ef11d2239c08d93b711ba000cafa8041008e5b8c2ae902a806300743648799001a103c01888e9276e12747e38051023603ba018c68d0062229c31e91888063460c3ba91ae80030034002840f0982194402580d70066469c7e49195235239ec8d1849d22fe00e4b49805b10f217a42f686670cca55142838885096a0b5439386c707020002007c00d000a003c0258567006600c48d340338096012400680052b6614b414c89850d2210cc32181b480633f248d4914d0062468a007c567000a00cc01a8065003a011414b82990506051c09f800f2c0e3f92032c2992061011600695b3053223b201ac01d000a13048da8fcf051a44fc01e8059281a551c07d8370806702cc0ab805905fe07b401986c9001a001401a8299008a57d4389887d02d6022c7f84035800a010401a8047853240ca020c299205900d6124877311ce237414c860b08ce3ff2019c01d0d920164002840f00663f1c8c6919302361dcc077812b035e115422785d9034a069c13b819d05e60732019c6c9001a127443e88e52bda455c124915080631dcc0c5401d8a761b6429d803109ea01bc36b8bd5008202ac01987c1003a001441f8065099a04dc01a930520f50106002883f0cbe14ec3ef86db03e6006c40a8041003a1214034812708ba0d64023401d800a20fc038801b0a7623d435088150062089c522801d292a0222038c3f500ca2d64328853b00de00c427a84f90b4e0d343e086d717aa006c1818409083a01c41aa8363127216ec37c816080e304249af82b880cb14ec018970e80bf007413a82cc808f00c413d8279050a17fc0234051a2f2464c3ba9190809b0b2415c816326c60b2a023c01d0e6d00fe21282ca8063006c018809f283d00d62408375010e587c147808302d100ce17982ef0a420f8a018c069283e190c328826b0082003401e80590d4e001444c803303c20be415b82f7270200fc68a8027098e269c018934f019603c408d87c512420afa019d41f006600f42638815069900ce034941f000a190c0138033098e197c018804d0fca0a6403b803522d245d444680b122d6198c27680710ad900fe03a92cc805b006c013d00b001f)))) (q (q (ReplayFast.packedGroup 6 0x9c2a0852f009a3e14a018799260e11945ac82a1083a139c3e2800f0cc6013c028811300160c7407092f30331014684296932115013e0cd86eb01ca09046bd404d809a05040ad8db8809b015402b404b800e0f7c0258f850699012e16c8be880734fbc0038123003600e401e804b05b2066a01cc767004e01942a0870d0ee658541aa4033a85200a42b38123178613e401c8bc303d60612014c059009200a40b7803d07ea0fc49fc87ab11fd00a601e962b0ace048c27c851d00924fac2ae80070ad200340ab8307009a00cc4c089d100c200a4028804f00b61414033402989f214744b783c10036018c9549051257e428c95e84d30226199408180ed0ee200a43a183931209018e00d8085054e41347d3818f0216000c17a8ff680c313e425d84f709a214741e0801b00c2015403186c3010b0a9c075406380c209444b792a920a24afc85192af25763e2c95e86bb0cfe044c377876b06aa018c31d849880c31b1c36592be8067159c02493eb024613e4026962b09ee134428e83c1000e055c01982f51a62062403a80810e1a0156030805481030d1c1aa407580521c3402b403383de01d427b84d109f214741e08007112a00cc0ad870d00ae01844e8805480eb006c073406d80020022032c2a724d900a60458093005203fa030c061011a368c5f18237112e214a030c213001600a4042405780ce0144014805a80ab2f3c6ca80291b1101362b496350f3100ee0b5862b060100e61a6801b07ea009c03e851d006e08f400395a710e6234401c89db030100e642182e2806f01f401c8137007619641ad803707d20d1c83880ce807f03ec08f403b868e031a01cc0b501be04e401d8074806f14740bd8037016a068c069800700b202b4125809f0b5600e401f8064806f060429280bd000e0034140817b0a3a092c3478037025a16ac01c803f00c1012e1ef8006807f010c3e0403b81060fd40164035812e03b407787f52a4e5402011c1f9000d00860c183470171002e08d800b01a21f5c01a8023022e008402a819f027a001c179843504e625b405980e90392170c0b08df92901002e00580358042015401181170b560582005c00d0516002c1f781c902c2008c08d800d0516002c6a0816d0d2e11b40108055022e00d428e813d000e00e63a7844301e64f4201ac02100aa1d3c011811b0faa045c42288c9076e04f439381488017058413180070046045c00581c90862008402a875300721474136891727a204f2005c00d0516008c08b811b08aa170c003956d08524a44002800a8043008401a803c8073207c0034035a96a059c01a81c902c21d6401181170b7e4cac068800705e610d4a67403582c200d4a5a8166806b00e401a80d08073008c08b937f11964dd446488610b5e075c1838d4104c60acc4ea936314fa5324a368841103e00ec09d880a806b11dc03e4023804600d402a8323004100d609e81490e4e001c0f581c90e1a058408d87d50e9e16a401a891711a200e483e828b040e11042ed40398b8a5cdc34784d10a3a566201ac16103d607242d4874f000e04f42e28023048a1c3408d93bd0b1610ac145952f04c5008e003813d03d607240b080d101860522010c00d0515001e0978007078203dc7c28038800f00d404080f70162012c3ea8021004600fc0b1803908aa01b4003804100ae0aa415685ab108a2334464946310c222dc02682cb0ea603242008205038a083401480e2809b0fbc07b4039807e03dc08280810592012c01080b102c64dfc46488610b5e00d416e82d30faa0034165804d033a10c44ea866b0c1a1a0c35d84950076532437495c302761fec09994991059008e040804b004202c40848023059205fc01f81628047042404080f70096008405881eb0046058c1658423299d00d601c80810096032c0848081010e0b2407b845500820aec9d082151f0a350401a83f10742028404a40878162020401f816301ee012c01082b305963504065403f81b2001c04080f70096008405882a9010e0424979841d03d6010416482b7007d021e04380d98102012c065c3310485030618f84f681430cfc3248410812b03dc22a956c810f040407b4081868e012a03fc2b70081012e05880070fa201fc0a9851d01b208fc02c824b0d1e012c08c80c1033e25f446688d51162032c06c817d0af602842539547020d01fe01c810900b202c40408095023a021c03f80d9007a350408782910232114c065801b0106000a08ec0070196036404180b113b6233c40288c9116e2334a31800d00b21074040809500720424043807f01b204140ac81b9178609141e096ff0326083c0bc817702ae0474059803b03fa07d42d381ab037a05d2082cd410079020601c81090162036402c8f8503d60f0400380cb02321f444ed88cd119e518c4028081020a52cc0c9820f038a0472082c08301b102060f5811900b200e4084800701b202c40408113038201b402540818072042402c84550036000a01cc477025d008e22780810081008600381050a3a054c12580570572008401185ab0071008e28e80210b861d9c08282bd02a6092c02b82b90f9e1b24011403983d605a2011c72702a613ec951801b0316412c0be823b0072177424f88cd10f221fc4588901110a23742bd821b2c2227bc39e4021820a0af4393851d02a6092c02b82b9059208943a7818d0d92) (q (ReplayFast.packedGroup 5 0x74015801b0782062427c851d004e039c0aa81ad112a00a4a808071068e029a013c41d001607ec01c8035068e00840af83412a46009a01cc1fb00720d5402389cf02be064201cc3470106070c010839d1f4500d61aa8659006900be4b7801d0056006c00382cf07e200241d4802f029e084407382a704a609f44c080bf1f5900be003801d00120fc40c483b1075e00dc082802b00360f0420e82f508fa11fc5d9804f099e147400581fb005e169c01c834701021964023815f194e0e440df4047814e41c408840398042057c03a822a805f15b427b815106660154026859709cd002e005834701e200e4033402180de01c406b80690bc203f200ec047000e00dc00d804300120fc41d481e7075e15942ad83cb01ba033400e840b2e06008200ec01d005d011e0038037060a0c041d0844708fa011c031801b0aca53ac02983f100120ebc1d8805f0152016c01782c10aa1011e182847f08fa111c02380a480c7006c3b64037869a0fd4003807b005a018c01e803700fa039c1a28083083e0452031c3f500c601ec20e82f5009e0024a0484cf0a3a00dca67818080c7213c016403d80fe00f201dc03b00790186050803c80bb02ec01e405b824a00f202bc0990079015620c803c80a3551c01e404f9a6200f2026c1f10079000e001914080970aec01e4049800645b2013c003073100960019176803b09d401e40038002001c001800505320a6c00e40038006006c14c91e2803f0f5c01b401d8006006c75040038036096c00e8007000615a4002868b07120312001c007003a096c0018059028e036c18240038036048414c8002803b000400f8027000a0074012404787520022013c01f0036096c098401f80b2009c00380470752007c22383ec808f0a6400d825b050604a404d402780360a6414b80268073111c229810d000e207c0554033868e002a014c23f0476002a007c34d00f5003632081a90431000602c80010066003c00689c5060a159c18084f70cf601240b98143088e57046c788090a1215a44db862f005211f423f82db00f20c4c18b831f09ce011c4f38366801b00cc02e803d00720594698856908aa159c183804902e604d46c788090aba001c00d8001001e103c02e8049001a18bc0ca9409099e13ac0d9804b009a127443c887d25de228c4728fcd045a5c141e5857f233a15fc048889c809b464407a918f0d86060a025c29b05321caa01cc05d0092363c003800f0ad2000400d8039118e1a2a01cc94f054e0bf2019c3f5005300044d6800f80da4fbc1358567024613dc26884f90a3a00cca1480290aba001c2b4801b009200340ab93c10a1220240a280390096) (ReplayFast.packedGroup 3 0x26c4c2814b02be059a009d67f0c4e1d5499e8031032d002e18080f905d100260008037003a2f0c00d8009003a00dc7c2800b0026120c242806b042a1ea44d680a307761cc4ad74013803a00dc7c28447135a00ac17a862d2b5e01ac38f94eb0026005413f86f1135a18b4324804f0776159410e80c08017001c00e800b13c6009c0168077054e02da005c01d135a0bd402780af004200dc00e8f8505b2002a010c037003a3e14003802d00ee00a4041815f06aa00840d0808e805300dc7c2800a804f01cc4f0401d806e102c01b802708aa4e8410a8041003a041402583f100c255b2013c007005e15943828037020a))) (q (ReplayFast.packedGroup 2 0x2e00480050006001c004801f026e00943868185007e0222001c009099a0fd400480030c564fac0938187025604fc00b8057020a0d9400c83f080070004003800900160c1426384c1000a053404e8043008a0354028828d02ba000a005c00907ea111c22984c70982002c17c8009000e00140278013008a) (q (ReplayFast.packedGroup 1 0x2e26384c10092014405740058006003c004800527de002a002c009000a000c005801300460024001813f002200f40064013801600ac17a803b0011) (ReplayFast.packedGroup 0 0x164000800700060f7c16c803301fd000e0018009000a2f0c005818700b9)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39694 : (runProg 6 (evenMask 217) (s39694,get4 s39694 0) p39694).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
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
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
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
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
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
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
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
  have Z729 := (m.upC 14 0 [15, 30] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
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
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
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
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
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
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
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
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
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
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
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
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2468 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2983 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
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
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3187 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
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
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3342 := (m.bitC 2 1 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3918 := (m.poolC true [25] [16, 32] 0 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3993 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4017 := (m.poolC true [7, 38] [16] 0 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4049 := (m.poolC true [11, 13] [16] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4113 := (m.poolC true [11, 59] [16] 0 0 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4117 := (m.poolC true [11, 61] [16] 0 0 (by decide))
  have Z4119 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4185 := (m.poolC true [13, 61] [16] 0 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4301 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4303 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4313 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4347 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4353 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4389 := (m.poolC true [25, 38] [16] 0 0 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4397 := (m.poolC true [25, 42] [16] 0 0 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4409 := (m.poolC true [25, 55] [16] 0 0 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4413 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4637 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4709 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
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
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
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
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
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
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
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
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [30, 46] 0 1 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5906 := (m.poolC false [27] [30, 46] 0 1 (by decide))
  have Z5926 := (m.poolC false [39] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5981 := (m.poolC false [3, 27] [30] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5985 := (m.poolC false [3, 29] [30] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6025 := (m.poolC false [3, 57] [30] 0 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6185 := (m.poolC false [17, 27] [30] 0 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6205 := (m.poolC false [17, 39] [30] 0 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6221 := (m.poolC false [17, 51] [30] 0 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6521 := (m.poolC false [29, 51] [30] 0 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6561 := (m.poolC false [33, 53] [30] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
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
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6693 := (m.poolC false [45, 53] [30] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6705 := (m.poolC false [51, 57] [30] 0 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h20 h24 h88 h90 h100 h102 h106 h108 h118
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u84 := (R u20 Z970 20)
  have u98 := (R u106 (R u102 (R u100 Z1749 100) 102) 106)
  have u36 := (R u100 Z1818 100)
  have u38 := (R u102 Z1924 102)
  have u42 := (R u106 Z2136 106)
  have u44 := (R u108 Z2242 108)
  have u107 := (R u108 (R u106 (R u100 Z2270 100) 106) 108)
  have u112 := (R u108 (R u106 (R u100 Z2279 100) 106) 108)
  have u124 := (R u108 (R u106 (R u100 Z2282 100) 106) 108)
  have u76 := (R u108 (R u106 (R u100 Z2283 100) 106) 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s39694 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3378,Z6814,(R u1 Z3 1)⟩,⟨(R u15 Z726 15),Z4352,Z7433,(R u15 Z726 15)⟩,⟨Z1473,Z5087,Z1473,Z1473⟩,⟨(R u113 Z2531 113),(R Z6023 u118 118),(R u113 Z2531 113),(R u113 Z2531 113)⟩⟩,⟨⟨(R u20 Z155 20),Z3639,Z6960,(R u20 Z155 20)⟩,⟨Z969,(R Z4696 u112 112),Z7714,Z969⟩,⟨Z1648,(R Z5359 u112 112),Z1648,Z1648⟩,⟨Z2762,Z6212,Z2762,Z2762⟩⟩,⟨⟨(R u79 Z343 79),Z3860,Z7122,(R u79 Z343 79)⟩,⟨(R (R Z1125 u88 88) u118 118),(R (R Z4820 u90 90) u107 107),(R (R Z1125 u88 88) u118 118),(R (R Z1125 u88 88) u118 118)⟩,⟨Z1983,Z5502,Z1983,Z1983⟩,⟨(R u113 Z2958 113),Z6508,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4104 u76 76),Z7242,(R u15 Z531 15)⟩,⟨Z1301,(R (R Z4952 u76 76) u90 90),Z1301,Z1301⟩,⟨Z2301,Z5751,Z2301,Z2301⟩,⟨Z3203,(R Z6695 u118 118),Z3203,Z3203⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3454,Z6835,(R u65 Z26 65)⟩,⟨(R u79 Z750 79),(R Z4404 u90 90),Z7571,(R u79 Z750 79)⟩,⟨Z1502,Z5127,Z1502,Z1502⟩,⟨(R u49 Z2548 49),Z6071,(R u49 Z2548 49),(R u49 Z2548 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3691,(R Z7034 u118 118),(R u65 Z221 65)⟩,⟨(R u20 Z986 20),(R Z4738 u76 76),(R Z7753 u98 98),(R u20 Z986 20)⟩,⟨(R (R Z1735 u36 36) u38 38),(R Z5403 u107 107),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u127 Z2834 127),Z6252,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨Z383,Z3883,Z7162,Z383⟩,⟨(R Z1180 u88 88),Z4851,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2039,(R Z5534 u90 90),Z2039,Z2039⟩,⟨Z3018,(R Z6555 u98 98),Z3018,Z3018⟩⟩,⟨⟨(R u15 Z634 15),Z4142,Z7271,(R u15 Z634 15)⟩,⟨Z1363,(R (R Z4976 u76 76) u90 90),Z1363,Z1363⟩,⟨Z2344,(R (R (R Z5858 u107 107) u112 112) u124 124),Z2344,Z2344⟩,⟨(R u63 Z3238 63),Z6727,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3524,(R Z6867 u118 118),(R u1 Z43 1)⟩,⟨(R u15 Z768 15),(R Z4492 u107 107),Z7615,(R u15 Z768 15)⟩,⟨Z1518,Z5184,Z1518,Z1518⟩,⟨(R u113 Z2622 113),Z6120,(R u113 Z2622 113),(R u113 Z2622 113)⟩⟩,⟨⟨(R Z273 u38 38),Z3742,Z7060,(R Z273 u38 38)⟩,⟨Z1063,(R Z4762 u107 107),Z1063,Z1063⟩,⟨(R u108 (R u100 Z1852 100) 108),(R Z5423 u90 90),(R u108 (R u100 Z1852 100) 108),(R u108 (R u100 Z1852 100) 108)⟩,⟨Z2871,Z6304,Z2871,Z2871⟩⟩,⟨⟨(R u1 Z426 1),(R Z3996 u90 90),Z7187,(R u1 Z426 1)⟩,⟨(R u24 Z1198 24),(R Z4894 u112 112),(R u24 Z1198 24),(R u24 Z1198 24)⟩,⟨(R u100 Z2075 100),(R (R (R Z5582 u90 90) u112 112) u124 124),(R u100 Z2075 100),(R u100 Z2075 100)⟩,⟨(R Z3094 u44 44),Z6591,(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨Z684,(R Z4258 u90 90),Z7329,Z684⟩,⟨Z1394,(R (R Z5010 u76 76) u124 124),Z1394,Z1394⟩,⟨(R u102 Z2383 102),Z5890,(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨(R u127 Z3262 127),Z6751,(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3589,Z6901,(R u1 Z103 1)⟩,⟨Z909,(R Z4546 u124 124),(R Z7671 u118 118),Z909⟩,⟨Z1550,(R Z5327 u90 90),Z1550,Z1550⟩,⟨(R (R Z2695 u84 84) u124 124),Z6168,(R (R Z2695 u84 84) u124 124),(R (R Z2695 u84 84) u124 124)⟩⟩,⟨⟨Z294,Z3799,Z7104,Z294⟩,⟨(R u24 Z1087 24),Z4798,(R u24 Z1087 24),(R u24 Z1087 24)⟩,⟨(R u102 Z1900 102),Z5456,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨Z2912,(R Z6444 u118 118),Z2912,Z2912⟩⟩,⟨⟨Z473,(R Z4042 u124 124),Z7224,Z473⟩,⟨(R Z1283 u90 90),(R (R Z4917 u76 76) u112 112),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨(R u106 Z2169 106),Z5706,(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨(R u127 Z3164 127),Z6632,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z706,Z4304,(R Z7361 u98 98),Z706⟩,⟨Z1410,(R (R (R Z5052 u76 76) u112 112) u124 124),Z1410,Z1410⟩,⟨(R Z2479 u44 44),Z5984,(R Z2479 u44 44),(R Z2479 u44 44)⟩,⟨(R (R Z3316 u112 112) u124 124),Z6775,(R (R Z3316 u112 112) u124 124),(R (R Z3316 u112 112) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3417,Z6818,(R u1 Z8 1)⟩,⟨(R u15 Z730 15),Z4360,Z7441,(R u15 Z730 15)⟩,⟨Z1481,(R Z5096 u107 107),Z1481,Z1481⟩,⟨(R u113 Z2535 113),Z6028,(R u113 Z2535 113),(R u113 Z2535 113)⟩⟩,⟨⟨(R u100 Z180 100),Z3645,Z6979,(R u100 Z180 100)⟩,⟨(R u20 Z974 20),(R Z4710 u112 112),Z7720,(R u20 Z974 20)⟩,⟨(R Z1656 u88 88),Z5365,(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R Z2774 u38 38),Z6222,(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨Z353,Z3866,(R Z7130 u98 98),Z353⟩,⟨(R u24 Z1130 24),(R (R Z4824 u90 90) u124 124),(R u24 Z1130 24),(R u24 Z1130 24)⟩,⟨Z1993,(R Z5506 u124 124),Z1993,Z1993⟩,⟨Z2972,Z6524,Z2972,Z2972⟩⟩,⟨⟨Z576,(R (R Z4114 u76 76) u124 124),Z7247,Z576⟩,⟨Z1305,(R (R Z4960 u76 76) u107 107),Z1305,Z1305⟩,⟨Z2314,(R Z5827 u107 107),Z2314,Z2314⟩,⟨Z3215,(R Z6704 u118 118),Z3215,Z3215⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3462,(R Z6841 u98 98),(R u65 Z30 65)⟩,⟨(R u79 Z755 79),(R Z4411 u90 90),(R Z7578 u98 98),(R u79 Z755 79)⟩,⟨Z1506,(R Z5136 u124 124),Z1506,Z1506⟩,⟨(R u113 Z2569 113),Z6087,(R u113 Z2569 113),(R u113 Z2569 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3703,Z7038,(R u65 Z232 65)⟩,⟨(R u20 Z990 20),(R (R Z4745 u76 76) u107 107),(R Z7767 u98 98),(R u20 Z990 20)⟩,⟨Z1782,(R Z5407 u107 107),Z1782,Z1782⟩,⟨(R u127 Z2846 127),Z6264,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R Z400 u88 88),(R Z3918 u90 90),(R Z7170 u118 118),(R Z400 u88 88)⟩,⟨(R u24 Z1185 24),Z4856,(R u24 Z1185 24),(R u24 Z1185 24)⟩,⟨(R (R Z2052 u36 36) u38 38),(R Z5541 u90 90),(R (R Z2052 u36 36) u38 38),(R (R Z2052 u36 36) u38 38)⟩,⟨(R u63 Z3025 63),(R Z6560 u98 98),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u79 Z647 79),Z4160,Z7277,(R u79 Z647 79)⟩,⟨Z1369,(R Z4988 u76 76),Z1369,Z1369⟩,⟨Z2351,(R Z5863 u112 112),Z2351,Z2351⟩,⟨(R u127 Z3249 127),Z6731,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3551,Z6878,(R u65 Z63 65)⟩,⟨(R (R Z810 u76 76) u112 112),Z4504,Z7631,(R (R Z810 u76 76) u112 112)⟩,⟨Z1529,(R Z5189 u112 112),Z1529,Z1529⟩,⟨(R u113 Z2634 113),(R Z6132 u98 98),(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨Z281,Z3758,(R Z7066 u118 118),Z281⟩,⟨Z1072,(R Z4766 u124 124),Z1072,Z1072⟩,⟨(R u108 (R u100 Z1862 100) 108),(R Z5428 u90 90),(R u108 (R u100 Z1862 100) 108),(R u108 (R u100 Z1862 100) 108)⟩,⟨(R u24 Z2875 24),Z6336,(R u24 Z2875 24),(R u24 Z2875 24)⟩⟩,⟨⟨(R u65 Z441 65),Z4008,(R Z7192 u98 98),(R u65 Z441 65)⟩,⟨(R u24 Z1202 24),(R (R Z4899 u112 112) u124 124),(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨(R Z2104 u42 42),Z5605,(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨Z3124,Z6599,Z3124,Z3124⟩⟩,⟨⟨Z690,Z4268,Z7336,Z690⟩,⟨Z1398,(R (R Z5032 u76 76) u112 112),Z1398,Z1398⟩,⟨(R u102 Z2394 102),Z5955,(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨(R u63 Z3266 63),Z6757,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3596,(R Z6907 u98 98),(R u65 Z116 65)⟩,⟨(R Z915 u90 90),(R Z4634 u112 112),Z7684,(R Z915 u90 90)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5334 u90 90) u107 107),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2706 49),Z6184,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u15 Z309 15),Z3816,(R Z7108 u98 98),(R u15 Z309 15)⟩,⟨(R u24 Z1091 24),Z4802,(R u24 Z1091 24),(R u24 Z1091 24)⟩,⟨(R u102 Z1952 102),Z5461,(R u102 Z1952 102),(R u102 Z1952 102)⟩,⟨(R u49 Z2927 49),Z6460,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R Z483 u42 42),(R Z4049 u76 76),(R Z7228 u98 98),(R Z483 u42 42)⟩,⟨Z1289,(R Z4937 u76 76),Z1289,Z1289⟩,⟨(R u108 (R u106 Z2178 106) 108),(R Z5730 u124 124),(R u108 (R u106 Z2178 106) 108),(R u108 (R u106 Z2178 106) 108)⟩,⟨Z3182,Z6644,Z3182,Z3182⟩⟩,⟨⟨Z711,Z4312,Z7380,Z711⟩,⟨(R u20 Z1414 20),(R (R Z5056 u76 76) u124 124),(R u20 Z1414 20),(R u20 Z1414 20)⟩,⟨(R u49 Z2514 49),(R Z5992 u98 98),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3321,Z6781,Z3321,Z3321⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3433,Z6825,(R u1 Z18 1)⟩,⟨(R u15 Z741 15),Z4368,(R Z7450 u98 98),(R u15 Z741 15)⟩,⟨Z1491,Z5101,Z1491,Z1491⟩,⟨(R u113 Z2540 113),Z6038,(R u113 Z2540 113),(R u113 Z2540 113)⟩⟩,⟨⟨(R u1 Z199 1),Z3666,Z6989,(R u1 Z199 1)⟩,⟨(R u20 Z978 20),(R Z4724 u124 124),(R Z7728 u118 118),(R u20 Z978 20)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5370,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R Z2779 u38 38),Z6231,(R Z2779 u38 38),(R Z2779 u38 38)⟩⟩,⟨⟨Z360,Z3875,(R Z7143 u118 118),Z360⟩,⟨Z1148,Z4835,Z1148,Z1148⟩,⟨Z2006,(R Z5510 u90 90),Z2006,Z2006⟩,⟨(R Z2986 u42 42),(R Z6535 u98 98),(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨(R Z588 u44 44),(R Z4119 u76 76),(R (R Z7255 u98 98) u118 118),(R Z588 u44 44)⟩,⟨Z1309,(R Z4965 u76 76),Z1309,Z1309⟩,⟨Z2326,(R Z5832 u112 112),Z2326,Z2326⟩,⟨(R Z3224 u118 118),(R Z6711 u118 118),(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩⟩,⟨⟨⟨Z35,Z3488,(R (R Z6846 u98 98) u118 118),Z35⟩,⟨(R u15 Z760 15),(R (R Z4415 u90 90) u124 124),(R Z7586 u118 118),(R u15 Z760 15)⟩,⟨Z1510,Z5145,Z1510,Z1510⟩,⟨Z2594,(R Z6095 u118 118),Z2594,Z2594⟩⟩,⟨⟨(R u65 Z239 65),Z3719,(R Z7043 u98 98),(R u65 Z239 65)⟩,⟨Z1038,(R (R Z4749 u76 76) u124 124),(R Z7817 u118 118),Z1038⟩,⟨(R Z1787 u36 36),(R (R Z5413 u112 112) u124 124),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u127 Z2852 127),Z6280,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R Z404 u88 88),Z3980,Z7176,(R Z404 u88 88)⟩,⟨(R u24 (R u20 Z1189 20) 24),(R Z4879 u112 112),(R u24 (R u20 Z1189 20) 24),(R u24 (R u20 Z1189 20) 24)⟩,⟨(R u102 Z2059 102),(R (R Z5564 u90 90) u124 124),(R u102 Z2059 102),(R u102 Z2059 102)⟩,⟨(R u63 Z3037 63),(R Z6567 u98 98),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u79 Z658 79),Z4178,(R Z7290 u118 118),(R u79 Z658 79)⟩,⟨Z1376,(R Z4999 u76 76),Z1376,Z1376⟩,⟨(R (R Z2369 u38 38) u42 42),Z5867,(R (R Z2369 u38 38) u42 42),(R (R Z2369 u38 38) u42 42)⟩,⟨(R u127 Z3253 127),Z6737,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3560,Z6882,(R u65 Z69 65)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4522,Z7636,(R u49 (R u1 Z831 1) 49)⟩,⟨Z1536,(R Z5313 u90 90),Z1536,Z1536⟩,⟨Z2647,Z6143,Z2647,Z2647⟩⟩,⟨⟨Z285,Z3762,Z7071,Z285⟩,⟨(R u24 Z1077 24),Z4787,(R u24 Z1077 24),(R u24 Z1077 24)⟩,⟨Z1871,Z5440,Z1871,Z1871⟩,⟨Z2891,Z6348,Z2891,Z2891⟩⟩,⟨⟨(R u65 Z450 65),(R Z4026 u107 107),Z7198,(R u65 Z450 65)⟩,⟨Z1259,(R Z4903 u124 124),Z1259,Z1259⟩,⟨(R u106 Z2115 106),(R Z5650 u124 124),(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨(R u63 Z3128 63),Z6608,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z694,(R Z4290 u107 107),(R Z7343 u98 98),Z694⟩,⟨(R u20 Z1402 20),(R (R (R Z5043 u76 76) u107 107) u112 112),(R u20 Z1402 20),(R u20 Z1402 20)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z5962,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3270 63),Z6763,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3616,Z6916,(R u65 Z127 65)⟩,⟨Z937,Z4640,(R Z7690 u98 98),Z937⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z5338 u90 90) u124 124),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2719 49),(R Z6195 u98 98),(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u15 Z318 15),Z3830,Z7112,(R u15 Z318 15)⟩,⟨Z1096,(R Z4809 u112 112),Z1096,Z1096⟩,⟨(R (R u102 (R Z1971 u98 98) 102) u118 118),(R Z5486 u124 124),(R (R u102 (R Z1971 u98 98) 102) u118 118),(R (R u102 (R Z1971 u98 98) 102) u118 118)⟩,⟨(R u113 Z2940 113),Z6480,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u106 Z503 106),(R Z4062 u76 76),Z7234,(R u106 Z503 106)⟩,⟨Z1293,(R Z4941 u76 76),Z1293,Z1293⟩,⟨Z2204,(R Z5743 u112 112),Z2204,Z2204⟩,⟨Z3191,Z6652,Z3191,Z3191⟩⟩,⟨⟨Z716,Z4318,(R Z7393 u118 118),Z716⟩,⟨(R (R (R (R Z1444 u76 76) u84 84) u90 90) u124 124),Z5076,(R (R (R (R Z1444 u76 76) u84 84) u90 90) u124 124),(R (R (R (R Z1444 u76 76) u84 84) u90 90) u124 124)⟩,⟨(R u49 Z2522 49),Z6000,(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨Z3326,Z6789,Z3326,Z3326⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3439,(R Z6829 u98 98),(R u65 Z22 65)⟩,⟨(R u79 Z745 79),(R Z4389 u90 90),(R Z7486 u118 118),(R u79 Z745 79)⟩,⟨Z1497,(R (R Z5111 u90 90) u112 112),Z1497,Z1497⟩,⟨(R u49 Z2544 49),(R Z6063 u98 98),(R u49 Z2544 49),(R u49 Z2544 49)⟩⟩,⟨⟨(R u1 Z207 1),Z3684,(R (R Z6999 u98 98) u118 118),(R u1 Z207 1)⟩,⟨(R u24 (R u20 Z982 20) 24),(R Z4733 u76 76),(R Z7732 u118 118),(R u24 (R u20 Z982 20) 24)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5393 u112 112),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u63 Z2820 63),Z6242,(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨(R u24 Z369 24),Z3879,Z7155,(R u24 Z369 24)⟩,⟨Z1174,(R Z4845 u112 112),Z1174,Z1174⟩,⟨Z2028,(R (R Z5528 u90 90) u112 112),Z2028,Z2028⟩,⟨(R Z2991 u42 42),(R Z6543 u98 98),(R Z2991 u42 42),(R Z2991 u42 42)⟩⟩,⟨⟨Z618,Z4130,(R Z7263 u118 118),Z618⟩,⟨Z1314,(R (R Z4971 u76 76) u90 90),Z1314,Z1314⟩,⟨Z2339,Z5836,Z2339,Z2339⟩,⟨(R Z3228 u118 118),Z6715,(R Z3228 u118 118),(R Z3228 u118 118)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3498,Z6862,(R u1 Z39 1)⟩,⟨(R u15 Z764 15),Z4458,(R Z7594 u98 98),(R u15 Z764 15)⟩,⟨Z1514,Z5169,Z1514,Z1514⟩,⟨(R u49 Z2606 49),Z6104,(R u49 Z2606 49),(R u49 Z2606 49)⟩⟩,⟨⟨(R Z269 u38 38),Z3735,Z7050,(R Z269 u38 38)⟩,⟨Z1052,(R Z4754 u90 90),(R Z7832 u118 118),Z1052⟩,⟨(R Z1817 u107 107),(R Z5417 u124 124),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2862,(R Z6288 u118 118),Z2862,Z2862⟩⟩,⟨⟨(R u1 Z411 1),Z3992,Z7181,(R u1 Z411 1)⟩,⟨(R u24 (R u20 Z1193 20) 24),(R (R Z4890 u107 107) u112 112),(R u24 (R u20 Z1193 20) 24),(R u24 (R u20 Z1193 20) 24)⟩,⟨Z2066,(R (R Z5577 u90 90) u112 112),Z2066,Z2066⟩,⟨Z3082,Z6576,Z3082,Z3082⟩⟩,⟨⟨Z671,Z4186,Z7296,Z671⟩,⟨Z1389,(R (R Z5006 u76 76) u107 107),Z1389,Z1389⟩,⟨(R u106 (R u102 Z2379 102) 106),(R (R Z5871 u112 112) u124 124),(R u106 (R u102 Z2379 102) 106),(R u106 (R u102 Z2379 102) 106)⟩,⟨(R u127 Z3257 127),(R Z6746 u118 118),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3572,Z6890,(R u1 Z91 1)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z4538 u112 112),Z7642,(R u113 (R u65 Z857 65) 113)⟩,⟨Z1546,(R Z5323 u112 112),Z1546,Z1546⟩,⟨(R u20 Z2665 20),Z6156,(R u20 Z2665 20),(R u20 Z2665 20)⟩⟩,⟨⟨(R u102 Z289 102),Z3771,Z7095,(R u102 Z289 102)⟩,⟨Z1082,Z4794,Z1082,Z1082⟩,⟨(R Z1894 u38 38),(R Z5450 u112 112),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R (R Z2908 u88 88) u118 118),Z6420,(R (R Z2908 u88 88) u118 118),(R (R Z2908 u88 88) u118 118)⟩⟩,⟨⟨Z460,(R Z4034 u112 112),Z7215,Z460⟩,⟨Z1274,(R Z4910 u76 76),Z1274,Z1274⟩,⟨(R u108 (R u106 Z2163 106) 108),Z5662,(R u108 (R u106 Z2163 106) 108),(R u108 (R u106 Z2163 106) 108)⟩,⟨(R u127 Z3153 127),(R Z6623 u118 118),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z702,(R Z4300 u112 112),Z7352,Z702⟩,⟨Z1406,(R Z5048 u76 76),Z1406,Z1406⟩,⟨Z2468,Z5972,Z2468,Z2468⟩,⟨(R u63 Z3274 63),Z6768,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩,⟨⟨⟨Z139,Z3632,Z6931,Z139⟩,⟨(R Z964 u84 84),(R (R Z4680 u107 107) u112 112),Z7704,(R Z964 u84 84)⟩,⟨(R u24 Z1617 24),(R Z5348 u112 112),(R u24 Z1617 24),(R u24 Z1617 24)⟩,⟨(R u113 Z2744 113),Z6204,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u79 Z334 79),Z3849,Z7117,(R u79 Z334 79)⟩,⟨Z1110,(R Z4813 u90 90),Z1110,Z1110⟩,⟨(R (R u102 (R Z1976 u98 98) 102) u118 118),(R (R Z5497 u107 107) u124 124),(R (R u102 (R Z1976 u98 98) 102) u118 118),(R (R u102 (R Z1976 u98 98) 102) u118 118)⟩,⟨(R u113 Z2952 113),(R Z6496 u98 98),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u15 Z517 15),(R Z4080 u76 76),(R Z7238 u98 98),(R u15 Z517 15)⟩,⟨Z1297,(R (R Z4948 u76 76) u112 112),Z1297,Z1297⟩,⟨(R Z2212 u44 44),(R Z5747 u112 112),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3197,(R Z6668 u118 118),Z3197,Z3197⟩⟩,⟨⟨Z720,(R Z4346 u107 107),Z7420,Z720⟩,⟨Z1452,Z5083,Z1452,Z1452⟩,⟨(R u113 Z2527 113),Z6016,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3359,Z6806,Z3359,Z3359⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3380,Z6815,(R u1 Z4 1)⟩,⟨(R u15 Z727 15),(R Z4353 u112 112),Z7436,(R u15 Z727 15)⟩,⟨Z1478,(R Z5088 u90 90),Z1478,Z1478⟩,⟨(R u113 Z2532 113),(R Z6024 u118 118),(R u113 Z2532 113),(R u113 Z2532 113)⟩⟩,⟨⟨(R u20 Z158 20),Z3641,Z6970,(R u20 Z158 20)⟩,⟨(R u24 (R u20 Z971 20) 24),(R Z4704 u124 124),Z7715,(R u24 (R u20 Z971 20) 24)⟩,⟨(R Z1653 u88 88),Z5360,(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨Z2764,Z6219,Z2764,Z2764⟩⟩,⟨⟨(R u79 Z344 79),Z3861,Z7125,(R u79 Z344 79)⟩,⟨(R (R Z1126 u88 88) u118 118),(R Z4821 u90 90),(R (R Z1126 u88 88) u118 118),(R (R Z1126 u88 88) u118 118)⟩,⟨Z1984,(R Z5503 u112 112),Z1984,Z1984⟩,⟨Z2961,Z6512,Z2961,Z2961⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z4108 u76 76) u112 112),Z7244,(R u79 Z550 79)⟩,⟨Z1302,(R Z4953 u76 76),Z1302,Z1302⟩,⟨Z2302,(R Z5752 u124 124),Z2302,Z2302⟩,⟨Z3209,(R Z6696 u118 118),Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3456,Z6836,(R u65 Z27 65)⟩,⟨(R u79 Z751 79),(R (R Z4408 u90 90) u112 112),Z7574,(R u79 Z751 79)⟩,⟨Z1503,(R Z5132 u107 107),Z1503,Z1503⟩,⟨(R u49 Z2549 49),Z6075,(R u49 Z2549 49),(R u49 Z2549 49)⟩⟩,⟨⟨(R u65 Z225 65),Z3697,Z7035,(R u65 Z225 65)⟩,⟨(R u24 (R u20 Z987 20) 24),(R Z4739 u76 76),(R (R Z7764 u98 98) u118 118),(R u24 (R u20 Z987 20) 24)⟩,⟨(R (R Z1736 u36 36) u42 42),(R (R Z5404 u107 107) u112 112),(R (R Z1736 u36 36) u42 42),(R (R Z1736 u36 36) u42 42)⟩,⟨(R u127 Z2837 127),(R Z6254 u98 98),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨Z390,Z3885,Z7167,Z390⟩,⟨Z1181,(R Z4853 u107 107),Z1181,Z1181⟩,⟨Z2040,(R (R Z5538 u90 90) u112 112),Z2040,Z2040⟩,⟨(R u63 Z3019 63),(R Z6556 u98 98),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨Z643,Z4144,Z7274,Z643⟩,⟨Z1364,(R (R (R Z4977 u76 76) u90 90) u124 124),Z1364,Z1364⟩,⟨Z2345,(R (R Z5859 u107 107) u112 112),Z2345,Z2345⟩,⟨(R u63 Z3241 63),Z6728,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3525,Z6868,(R u1 Z44 1)⟩,⟨(R u79 Z786 79),Z4496,(R Z7616 u118 118),(R u79 Z786 79)⟩,⟨Z1519,(R Z5185 u124 124),Z1519,Z1519⟩,⟨(R u113 Z2624 113),Z6124,(R u113 Z2624 113),(R u113 Z2624 113)⟩⟩,⟨⟨Z275,Z3745,Z7061,Z275⟩,⟨Z1064,Z4763,Z1064,Z1064⟩,⟨(R u108 (R u100 Z1853 100) 108),(R (R Z5425 u90 90) u107 107),(R u108 (R u100 Z1853 100) 108),(R u108 (R u100 Z1853 100) 108)⟩,⟨(R u24 Z2872 24),(R Z6312 u98 98),(R u24 Z2872 24),(R u24 Z2872 24)⟩⟩,⟨⟨(R u65 Z434 65),Z4002,Z7189,(R u65 Z434 65)⟩,⟨(R u24 (R u20 Z1199 20) 24),(R Z4896 u124 124),(R u24 (R u20 Z1199 20) 24),(R u24 (R u20 Z1199 20) 24)⟩,⟨Z2083,(R (R Z5584 u90 90) u124 124),Z2083,Z2083⟩,⟨(R Z3095 u44 44),Z6592,(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨Z686,(R Z4260 u90 90),(R Z7330 u118 118),Z686⟩,⟨Z1395,(R Z5011 u76 76),Z1395,Z1395⟩,⟨(R u106 (R u102 Z2391 102) 106),Z5906,(R u106 (R u102 Z2391 102) 106),(R u106 (R u102 Z2391 102) 106)⟩,⟨(R u127 Z3263 127),Z6752,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3591,Z6902,(R u1 Z104 1)⟩,⟨(R (R Z911 u84 84) u90 90),(R Z4548 u124 124),Z7672,(R (R Z911 u84 84) u90 90)⟩,⟨(R Z1551 u90 90),(R Z5328 u90 90),(R Z1551 u90 90),(R Z1551 u90 90)⟩,⟨Z2700,Z6170,Z2700,Z2700⟩⟩,⟨⟨Z300,Z3810,(R Z7105 u118 118),Z300⟩,⟨(R u24 Z1088 24),(R Z4799 u90 90),(R u24 Z1088 24),(R u24 Z1088 24)⟩,⟨(R u102 Z1901 102),(R Z5458 u107 107),(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R u49 Z2920 49),Z6448,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z476,(R Z4044 u124 124),(R Z7225 u118 118),Z476⟩,⟨(R Z1285 u90 90),(R Z4918 u76 76),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨(R u106 Z2172 106),(R Z5707 u124 124),(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨(R u127 Z3166 127),Z6639,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z707,(R Z4306 u124 124),Z7370,Z707⟩,⟨(R u20 Z1411 20),(R (R Z5053 u76 76) u112 112),(R u20 Z1411 20),(R u20 Z1411 20)⟩,⟨(R u49 Z2509 49),Z5985,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3317,Z6776,Z3317,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3418,(R Z6819 u98 98),(R u1 Z9 1)⟩,⟨(R u15 Z731 15),(R Z4362 u124 124),(R Z7442 u118 118),(R u15 Z731 15)⟩,⟨Z1482,(R Z5098 u112 112),Z1482,Z1482⟩,⟨(R u113 Z2536 113),Z6031,(R u113 Z2536 113),(R u113 Z2536 113)⟩⟩,⟨⟨(R (R Z188 u76 76) u84 84),Z3649,(R Z6980 u118 118),(R (R Z188 u76 76) u84 84)⟩,⟨(R u24 (R u20 Z975 20) 24),(R Z4712 u112 112),(R Z7721 u118 118),(R u24 (R u20 Z975 20) 24)⟩,⟨(R Z1657 u88 88),(R Z5367 u107 107),(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R Z2776 u38 38),Z6223,(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨Z354,Z3868,(R Z7133 u98 98),Z354⟩,⟨(R u24 Z1133 24),(R Z4825 u90 90),(R u24 Z1133 24),(R u24 Z1133 24)⟩,⟨Z2001,Z5507,Z2001,Z2001⟩,⟨Z2976,(R Z6527 u118 118),Z2976,Z2976⟩⟩,⟨⟨Z577,(R (R Z4115 u76 76) u124 124),(R Z7250 u98 98),Z577⟩,⟨Z1306,(R (R Z4962 u76 76) u112 112),Z1306,Z1306⟩,⟨Z2316,(R Z5828 u112 112),Z2316,Z2316⟩,⟨Z3216,Z6705,Z3216,Z3216⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3463,(R Z6842 u98 98),(R u65 Z31 65)⟩,⟨(R u79 Z757 79),(R Z4412 u90 90),Z7581,(R u79 Z757 79)⟩,⟨Z1507,Z5137,Z1507,Z1507⟩,⟨(R u113 Z2571 113),Z6088,(R u113 Z2571 113),(R u113 Z2571 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3704,Z7040,(R u65 Z233 65)⟩,⟨(R u20 Z994 20),(R Z4746 u76 76),(R (R Z7768 u98 98) u118 118),(R u20 Z994 20)⟩,⟨Z1783,Z5409,Z1783,Z1783⟩,⟨(R u127 Z2847 127),Z6268,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨Z401,(R Z3974 u76 76),Z7171,Z401⟩,⟨(R u24 Z1186 24),(R Z4857 u124 124),(R u24 Z1186 24),(R u24 Z1186 24)⟩,⟨(R (R Z2053 u36 36) u38 38),(R (R Z5560 u90 90) u107 107),(R (R Z2053 u36 36) u38 38),(R (R Z2053 u36 36) u38 38)⟩,⟨(R u63 Z3030 63),(R (R Z6561 u98 98) u118 118),(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨(R u79 Z648 79),(R Z4168 u107 107),Z7287,(R u79 Z648 79)⟩,⟨Z1370,(R (R Z4989 u76 76) u124 124),Z1370,Z1370⟩,⟨Z2352,(R (R Z5864 u112 112) u124 124),Z2352,Z2352⟩,⟨(R u127 Z3250 127),Z6732,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3553,(R Z6879 u118 118),(R u65 Z64 65)⟩,⟨(R u49 (R u1 Z821 1) 49),(R Z4508 u124 124),(R Z7632 u118 118),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1530,(R Z5190 u124 124),Z1530,Z1530⟩,⟨(R u113 Z2635 113),Z6135,(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨(R u102 Z282 102),Z3759,Z7067,(R u102 Z282 102)⟩,⟨Z1074,Z4767,Z1074,Z1074⟩,⟨(R u100 Z1863 100),(R (R Z5429 u90 90) u124 124),(R u100 Z1863 100),(R u100 Z1863 100)⟩,⟨(R u24 Z2877 24),Z6340,(R u24 Z2877 24),(R u24 Z2877 24)⟩⟩,⟨⟨(R u65 Z446 65),Z4017,Z7194,(R u65 Z446 65)⟩,⟨(R u24 Z1206 24),(R Z4900 u112 112),(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨(R Z2105 u42 42),(R Z5606 u124 124),(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u63 Z3125 63),Z6600,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨Z691,Z4270,Z7340,Z691⟩,⟨(R u20 Z1399 20),(R Z5033 u76 76),(R u20 Z1399 20),(R u20 Z1399 20)⟩,⟨Z2401,Z5956,Z2401,Z2401⟩,⟨(R u63 Z3267 63),Z6760,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3613,Z6910,(R u65 Z117 65)⟩,⟨Z917,(R Z4636 u112 112),(R Z7685 u118 118),Z917⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5335 u90 90),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2707 49),Z6185,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u15 Z314 15),Z3820,Z7109,(R u15 Z314 15)⟩,⟨(R u24 Z1092 24),Z4805,(R u24 Z1092 24),(R u24 Z1092 24)⟩,⟨(R u102 Z1954 102),(R Z5462 u124 124),(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨(R u49 Z2929 49),Z6464,(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R Z484 u42 42),(R Z4052 u76 76),Z7230,(R Z484 u42 42)⟩,⟨Z1290,(R (R Z4938 u76 76) u90 90),Z1290,Z1290⟩,⟨(R u106 Z2181 106),Z5731,(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨Z3185,(R Z6647 u118 118),Z3185,Z3185⟩⟩,⟨⟨Z712,(R Z4313 u90 90),(R Z7381 u118 118),Z712⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),Z5073,(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨(R u49 Z2515 49),Z5995,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3323,Z6782,Z3323,Z3323⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3434,Z6826,(R u65 Z19 65)⟩,⟨(R u79 Z742 79),(R Z4376 u90 90),(R (R Z7451 u98 98) u118 118),(R u79 Z742 79)⟩,⟨Z1494,(R Z5103 u90 90),Z1494,Z1494⟩,⟨Z2541,Z6040,Z2541,Z2541⟩⟩,⟨⟨(R u1 Z200 1),Z3668,(R Z6990 u118 118),(R u1 Z200 1)⟩,⟨(R u20 Z979 20),Z4726,Z7729,(R u20 Z979 20)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5371 u124 124),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2806,Z6232,Z2806,Z2806⟩⟩,⟨⟨(R u24 Z365 24),Z3876,Z7148,(R u24 Z365 24)⟩,⟨Z1167,(R Z4836 u124 124),Z1167,Z1167⟩,⟨Z2024,(R Z5518 u90 90),Z2024,Z2024⟩,⟨(R Z2988 u42 42),(R Z6536 u98 98),(R Z2988 u42 42),(R Z2988 u42 42)⟩⟩,⟨⟨(R Z589 u44 44),(R Z4120 u76 76),(R Z7256 u98 98),(R Z589 u44 44)⟩,⟨Z1310,(R (R Z4966 u76 76) u90 90),Z1310,Z1310⟩,⟨Z2329,(R (R Z5833 u112 112) u124 124),Z2329,Z2329⟩,⟨(R Z3225 u118 118),(R Z6712 u118 118),(R Z3225 u118 118),(R Z3225 u118 118)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3491,(R Z6847 u98 98),(R u1 Z36 1)⟩,⟨(R u15 Z761 15),(R (R Z4416 u90 90) u124 124),Z7587,(R u15 Z761 15)⟩,⟨Z1511,(R Z5146 u124 124),Z1511,Z1511⟩,⟨(R u49 Z2595 49),(R Z6096 u118 118),(R u49 Z2595 49),(R u49 Z2595 49)⟩⟩,⟨⟨Z247,Z3722,Z7045,Z247⟩,⟨Z1046,(R Z4750 u76 76),(R Z7828 u118 118),Z1046⟩,⟨(R Z1788 u36 36),(R Z5414 u112 112),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2855,Z6282,Z2855,Z2855⟩⟩,⟨⟨(R Z405 u88 88),Z3986,Z7177,(R Z405 u88 88)⟩,⟨(R u24 Z1190 24),Z4880,(R u24 Z1190 24),(R u24 Z1190 24)⟩,⟨(R u102 Z2060 102),(R (R (R Z5573 u90 90) u107 107) u112 112),(R u102 Z2060 102),(R u102 Z2060 102)⟩,⟨(R u127 Z3057 127),(R Z6568 u98 98),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u79 Z659 79),Z4180,Z7291,(R u79 Z659 79)⟩,⟨Z1381,(R (R Z5000 u76 76) u124 124),Z1381,Z1381⟩,⟨(R (R Z2370 u38 38) u42 42),(R Z5868 u124 124),(R (R Z2370 u38 38) u42 42),(R (R Z2370 u38 38) u42 42)⟩,⟨(R u127 Z3254 127),Z6741,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R Z87 u98 98),Z3561,(R Z6883 u118 118),(R Z87 u98 98)⟩,⟨(R u113 (R u65 Z847 65) 113),Z4524,Z7639,(R u113 (R u65 Z847 65) 113)⟩,⟨Z1540,Z5316,Z1540,Z1540⟩,⟨Z2652,Z6144,Z2652,Z2652⟩⟩,⟨⟨(R u102 Z286 102),Z3763,Z7078,(R u102 Z286 102)⟩,⟨(R u24 Z1078 24),Z4788,(R u24 Z1078 24),(R u24 Z1078 24)⟩,⟨Z1886,(R Z5441 u124 124),Z1886,Z1886⟩,⟨Z2902,Z6404,Z2902,Z2902⟩⟩,⟨⟨(R u65 Z452 65),(R Z4028 u107 107),Z7199,(R u65 Z452 65)⟩,⟨Z1260,(R Z4905 u76 76),Z1260,Z1260⟩,⟨(R u106 Z2116 106),Z5655,(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨(R u63 Z3140 63),Z6615,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z695,(R Z4292 u107 107),Z7346,Z695⟩,⟨(R u20 Z1403 20),(R (R Z5044 u76 76) u107 107),(R u20 Z1403 20),(R u20 Z1403 20)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z5963,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3271 63),Z6764,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3618,Z6921,(R u65 Z128 65)⟩,⟨Z943,(R Z4644 u124 124),(R Z7694 u98 98),Z943⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5339 u90 90),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2738 113),(R Z6196 u98 98),(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u15 Z320 15),Z3842,Z7114,(R u15 Z320 15)⟩,⟨Z1101,Z4810,Z1101,Z1101⟩,⟨(R u102 (R Z1972 u98 98) 102),Z5487,(R u102 (R Z1972 u98 98) 102),(R u102 (R Z1972 u98 98) 102)⟩,⟨(R u113 Z2943 113),Z6484,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),(R Z4064 u76 76),Z7235,(R (R Z506 u76 76) u90 90)⟩,⟨Z1294,(R Z4944 u76 76),Z1294,Z1294⟩,⟨Z2205,Z5744,Z2205,Z2205⟩,⟨Z3194,Z6660,Z3194,Z3194⟩⟩,⟨⟨Z717,Z4322,(R Z7395 u118 118),Z717⟩,⟨(R (R (R Z1445 u76 76) u84 84) u124 124),Z5077,(R (R (R Z1445 u76 76) u84 84) u124 124),(R (R (R Z1445 u76 76) u84 84) u124 124)⟩,⟨(R u49 Z2524 49),Z6003,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3327,Z6790,Z3327,Z3327⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3445,Z6831,(R u65 Z23 65)⟩,⟨(R u79 Z746 79),(R Z4392 u90 90),(R Z7488 u118 118),(R u79 Z746 79)⟩,⟨Z1499,(R Z5112 u90 90),Z1499,Z1499⟩,⟨(R u49 Z2545 49),(R Z6064 u98 98),(R u49 Z2545 49),(R u49 Z2545 49)⟩⟩,⟨⟨(R u1 Z211 1),Z3686,(R Z7020 u118 118),(R u1 Z211 1)⟩,⟨(R u24 (R u20 Z983 20) 24),(R Z4735 u76 76),(R Z7734 u98 98),(R u24 (R u20 Z983 20) 24)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5394,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u63 Z2824 63),Z6244,(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R u24 Z372 24),Z3880,(R Z7156 u118 118),(R u24 Z372 24)⟩,⟨(R Z1176 u88 88),Z4846,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2029,(R Z5529 u90 90),Z2029,Z2029⟩,⟨(R u106 Z2997 106),(R Z6544 u98 98),(R u106 Z2997 106),(R u106 Z2997 106)⟩⟩,⟨⟨(R u15 Z620 15),Z4132,Z7266,(R u15 Z620 15)⟩,⟨Z1341,(R (R (R Z4973 u76 76) u90 90) u107 107),Z1341,Z1341⟩,⟨Z2341,(R (R Z5853 u107 107) u112 112),Z2341,Z2341⟩,⟨(R Z3229 u118 118),Z6718,(R Z3229 u118 118),(R Z3229 u118 118)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3512,Z6863,(R u1 Z40 1)⟩,⟨(R u15 Z765 15),Z4460,(R (R Z7595 u98 98) u118 118),(R u15 Z765 15)⟩,⟨Z1515,Z5171,Z1515,Z1515⟩,⟨(R u49 Z2608 49),Z6106,(R u49 Z2608 49),(R u49 Z2608 49)⟩⟩,⟨⟨(R Z270 u38 38),Z3737,(R Z7051 u118 118),(R Z270 u38 38)⟩,⟨Z1053,Z4756,Z7841,Z1053⟩,⟨(R u108 (R u100 Z1849 100) 108),(R Z5418 u90 90),(R u108 (R u100 Z1849 100) 108),(R u108 (R u100 Z1849 100) 108)⟩,⟨(R u24 Z2863 24),Z6290,(R u24 Z2863 24),(R u24 Z2863 24)⟩⟩,⟨⟨(R u1 Z414 1),(R Z3993 u90 90),Z7184,(R u1 Z414 1)⟩,⟨(R u24 (R u20 Z1194 20) 24),(R Z4891 u107 107),(R u24 (R u20 Z1194 20) 24),(R u24 (R u20 Z1194 20) 24)⟩,⟨(R u102 (R u100 Z2068 100) 102),(R Z5578 u90 90),(R u102 (R u100 Z2068 100) 102),(R u102 (R u100 Z2068 100) 102)⟩,⟨Z3086,Z6579,Z3086,Z3086⟩⟩,⟨⟨Z676,Z4188,Z7300,Z676⟩,⟨Z1390,(R Z5007 u76 76),Z1390,Z1390⟩,⟨(R u106 Z2380 106),(R Z5872 u124 124),(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨(R u127 Z3258 127),Z6747,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3575,Z6898,(R u1 Z92 1)⟩,⟨Z864,(R Z4540 u112 112),(R Z7645 u98 98),Z864⟩,⟨(R Z1547 u90 90),Z5324,(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨(R Z2668 u36 36),Z6160,(R Z2668 u36 36),(R Z2668 u36 36)⟩⟩,⟨⟨(R u102 Z291 102),Z3773,Z7096,(R u102 Z291 102)⟩,⟨Z1083,(R Z4795 u112 112),Z1083,Z1083⟩,⟨(R Z1896 u38 38),Z5451,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R (R Z2909 u88 88) u118 118),Z6424,(R (R Z2909 u88 88) u118 118),(R (R Z2909 u88 88) u118 118)⟩⟩,⟨⟨Z465,(R Z4036 u112 112),Z7216,Z465⟩,⟨Z1277,(R Z4913 u76 76),Z1277,Z1277⟩,⟨(R u108 (R u106 Z2165 106) 108),(R Z5702 u112 112),(R u108 (R u106 Z2165 106) 108),(R u108 (R u106 Z2165 106) 108)⟩,⟨(R u127 Z3154 127),(R Z6624 u118 118),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z703,Z4301,(R Z7355 u98 98),Z703⟩,⟨Z1407,(R (R Z5049 u76 76) u124 124),Z1407,Z1407⟩,⟨(R Z2475 u44 44),Z5980,(R Z2475 u44 44),(R Z2475 u44 44)⟩,⟨(R u127 Z3292 127),(R Z6769 u98 98),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨Z141,Z3633,Z6934,Z141⟩,⟨(R Z965 u84 84),(R Z4684 u107 107),Z7709,(R Z965 u84 84)⟩,⟨Z1629,Z5349,Z1629,Z1629⟩,⟨(R u113 Z2745 113),Z6205,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u79 Z335 79),Z3854,(R Z7118 u98 98),(R u79 Z335 79)⟩,⟨Z1119,(R Z4814 u90 90),Z1119,Z1119⟩,⟨Z1977,(R Z5498 u107 107),Z1977,Z1977⟩,⟨(R u113 Z2953 113),Z6499,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u15 Z518 15),(R Z4092 u76 76),Z7239,(R u15 Z518 15)⟩,⟨Z1298,(R Z4949 u76 76),Z1298,Z1298⟩,⟨(R Z2214 u44 44),(R (R Z5748 u112 112) u124 124),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3199,Z6672,Z3199,Z3199⟩⟩,⟨⟨Z721,(R Z4347 u107 107),Z7422,Z721⟩,⟨Z1468,(R Z5084 u112 112),Z1468,Z1468⟩,⟨(R u113 Z2528 113),Z6018,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3372,Z6807,Z3372,Z3372⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3395,(R Z6816 u118 118),(R u1 Z5 1)⟩,⟨(R u15 Z728 15),(R Z4354 u112 112),Z7437,(R u15 Z728 15)⟩,⟨Z1479,Z5091,Z1479,Z1479⟩,⟨(R u113 Z2533 113),Z6025,(R u113 Z2533 113),(R u113 Z2533 113)⟩⟩,⟨⟨(R Z163 u36 36),Z3642,(R Z6972 u98 98),(R Z163 u36 36)⟩,⟨(R u20 Z972 20),Z4708,(R Z7716 u118 118),(R u20 Z972 20)⟩,⟨(R Z1654 u88 88),(R Z5361 u124 124),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨Z2768,Z6220,Z2768,Z2768⟩⟩,⟨⟨(R u79 Z346 79),Z3863,(R Z7126 u118 118),(R u79 Z346 79)⟩,⟨(R (R Z1128 u88 88) u118 118),(R (R Z4822 u90 90) u112 112),(R (R Z1128 u88 88) u118 118),(R (R Z1128 u88 88) u118 118)⟩,⟨Z1989,(R (R Z5504 u112 112) u124 124),Z1989,Z1989⟩,⟨Z2965,Z6520,Z2965,Z2965⟩⟩,⟨⟨(R u79 Z555 79),(R Z4112 u76 76),Z7245,(R u79 Z555 79)⟩,⟨Z1303,(R Z4955 u76 76),Z1303,Z1303⟩,⟨Z2312,(R Z5823 u107 107),Z2312,Z2312⟩,⟨Z3210,Z6700,Z3210,Z3210⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3458,(R Z6837 u118 118),(R u65 Z28 65)⟩,⟨(R u79 Z753 79),(R Z4409 u90 90),(R Z7576 u118 118),(R u79 Z753 79)⟩,⟨Z1504,(R Z5134 u112 112),Z1504,Z1504⟩,⟨(R u49 Z2550 49),Z6079,(R u49 Z2550 49),(R u49 Z2550 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3699,(R Z7036 u118 118),(R u65 Z226 65)⟩,⟨(R u24 (R u20 Z988 20) 24),(R Z4740 u76 76),(R Z7765 u98 98),(R u24 (R u20 Z988 20) 24)⟩,⟨(R (R Z1737 u38 38) u42 42),(R Z5405 u107 107),(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨(R u127 Z2840 127),(R Z6256 u98 98),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨Z392,Z3886,(R Z7168 u118 118),Z392⟩,⟨(R u24 (R u20 Z1183 20) 24),Z4854,(R u24 (R u20 Z1183 20) 24),(R u24 (R u20 Z1183 20) 24)⟩,⟨Z2050,(R Z5539 u90 90),Z2050,Z2050⟩,⟨(R u63 Z3023 63),(R Z6558 u98 98),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u79 Z645 79),Z4146,Z7275,(R u79 Z645 79)⟩,⟨Z1366,(R (R Z4978 u76 76) u90 90),Z1366,Z1366⟩,⟨Z2347,(R (R Z5860 u107 107) u124 124),Z2347,Z2347⟩,⟨(R u63 Z3247 63),(R Z6729 u118 118),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3531,Z6870,(R u1 Z45 1)⟩,⟨(R u79 Z787 79),(R Z4500 u112 112),Z7617,(R u79 Z787 79)⟩,⟨Z1520,(R Z5187 u112 112),Z1520,Z1520⟩,⟨(R u113 Z2632 113),Z6128,(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨Z276,Z3746,Z7064,Z276⟩,⟨Z1070,(R Z4764 u112 112),Z1070,Z1070⟩,⟨(R u100 Z1854 100),(R Z5426 u90 90),(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨Z2873,Z6316,Z2873,Z2873⟩⟩,⟨⟨(R u65 Z437 65),Z4004,Z7190,(R u65 Z437 65)⟩,⟨(R u24 (R u20 Z1200 20) 24),Z4897,(R u24 (R u20 Z1200 20) 24),(R u24 (R u20 Z1200 20) 24)⟩,⟨Z2095,(R Z5585 u90 90),Z2095,Z2095⟩,⟨(R Z3096 u44 44),(R Z6595 u118 118),(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨Z688,Z4262,Z7332,Z688⟩,⟨(R u20 Z1396 20),(R (R Z5030 u76 76) u107 107),(R u20 Z1396 20),(R u20 Z1396 20)⟩,⟨(R u106 (R u102 Z2392 102) 106),Z5926,(R u106 (R u102 Z2392 102) 106),(R u106 (R u102 Z2392 102) 106)⟩,⟨Z3264,Z6753,Z3264,Z3264⟩⟩⟩,⟨⟨⟨Z113,Z3593,Z6905,Z113⟩,⟨(R (R Z912 u84 84) u90 90),Z4550,Z7682,(R (R Z912 u84 84) u90 90)⟩,⟨(R Z1552 u90 90),(R Z5329 u90 90),(R Z1552 u90 90),(R Z1552 u90 90)⟩,⟨(R u49 Z2701 49),Z6172,(R u49 Z2701 49),(R u49 Z2701 49)⟩⟩,⟨⟨(R u15 Z305 15),Z3813,Z7106,(R u15 Z305 15)⟩,⟨(R u24 Z1089 24),Z4800,(R u24 Z1089 24),(R u24 Z1089 24)⟩,⟨(R u102 Z1906 102),Z5459,(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u49 Z2921 49),Z6452,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R Z481 u42 42),Z4046,Z7226,(R Z481 u42 42)⟩,⟨(R Z1286 u90 90),(R (R Z4919 u76 76) u124 124),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R u108 (R u106 Z2174 106) 108),(R Z5728 u112 112),(R u108 (R u106 Z2174 106) 108),(R u108 (R u106 Z2174 106) 108)⟩,⟨Z3175,Z6640,Z3175,Z3175⟩⟩,⟨⟨Z708,(R Z4308 u124 124),Z7374,Z708⟩,⟨(R u20 Z1412 20),(R (R Z5054 u76 76) u124 124),(R u20 Z1412 20),(R u20 Z1412 20)⟩,⟨(R u49 Z2510 49),(R Z5990 u98 98),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3318,(R Z6777 u118 118),Z3318,Z3318⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3420,Z6821,(R u1 Z10 1)⟩,⟨(R u15 Z732 15),(R Z4364 u124 124),Z7443,(R u15 Z732 15)⟩,⟨Z1483,Z5099,Z1483,Z1483⟩,⟨(R u113 Z2537 113),Z6032,(R u113 Z2537 113),(R u113 Z2537 113)⟩⟩,⟨⟨Z194,Z3661,Z6981,Z194⟩,⟨(R u24 (R u20 Z976 20) 24),(R (R Z4716 u112 112) u124 124),Z7722,(R u24 (R u20 Z976 20) 24)⟩,⟨Z1659,Z5368,Z1659,Z1659⟩,⟨(R Z2777 u38 38),Z6224,(R Z2777 u38 38),(R Z2777 u38 38)⟩⟩,⟨⟨(R u24 Z356 24),Z3873,(R (R Z7135 u98 98) u118 118),(R u24 Z356 24)⟩,⟨Z1141,Z4827,Z1141,Z1141⟩,⟨Z2002,(R Z5508 u124 124),Z2002,Z2002⟩,⟨Z2978,(R Z6528 u118 118),Z2978,Z2978⟩⟩,⟨⟨Z579,(R (R Z4116 u76 76) u124 124),(R Z7253 u98 98),Z579⟩,⟨Z1307,(R Z4963 u76 76),Z1307,Z1307⟩,⟨Z2318,Z5829,Z2318,Z2318⟩,⟨Z3219,Z6707,Z3219,Z3219⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3465,(R Z6844 u98 98),(R u65 Z32 65)⟩,⟨Z758,(R (R Z4413 u90 90) u124 124),Z7584,Z758⟩,⟨Z1508,Z5140,Z1508,Z1508⟩,⟨(R u113 Z2576 113),Z6091,(R u113 Z2576 113),(R u113 Z2576 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3716,Z7041,(R u65 Z237 65)⟩,⟨Z1023,(R (R Z4747 u76 76) u112 112),Z7793,Z1023⟩,⟨Z1785,Z5411,Z1785,Z1785⟩,⟨(R u127 Z2849 127),Z6270,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R Z402 u88 88),(R Z3976 u76 76),(R Z7172 u118 118),(R Z402 u88 88)⟩,⟨(R u24 (R u20 Z1187 20) 24),Z4858,(R u24 (R u20 Z1187 20) 24),(R u24 (R u20 Z1187 20) 24)⟩,⟨(R (R Z2056 u36 36) u38 38),(R (R Z5562 u90 90) u112 112),(R (R Z2056 u36 36) u38 38),(R (R Z2056 u36 36) u38 38)⟩,⟨(R u63 Z3035 63),(R (R Z6563 u98 98) u118 118),(R u63 Z3035 63),(R u63 Z3035 63)⟩⟩,⟨⟨(R u79 Z656 79),Z4172,(R Z7288 u118 118),(R u79 Z656 79)⟩,⟨Z1371,(R Z4991 u76 76),Z1371,Z1371⟩,⟨Z2358,(R Z5865 u112 112),Z2358,Z2358⟩,⟨(R u127 Z3251 127),Z6735,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3557,Z6880,(R u65 Z66 65)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4510,(R Z7633 u98 98),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1534,Z5191,Z1534,Z1534⟩,⟨(R u113 Z2636 113),Z6136,(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R u102 Z283 102),Z3760,Z7069,(R u102 Z283 102)⟩,⟨Z1075,Z4784,Z1075,Z1075⟩,⟨(R u108 (R u100 Z1864 100) 108),(R Z5430 u90 90),(R u108 (R u100 Z1864 100) 108),(R u108 (R u100 Z1864 100) 108)⟩,⟨(R u24 Z2878 24),(R Z6343 u118 118),(R u24 Z2878 24),(R u24 Z2878 24)⟩⟩,⟨⟨(R u65 Z447 65),Z4018,Z7195,(R u65 Z447 65)⟩,⟨Z1235,(R Z4901 u124 124),Z1235,Z1235⟩,⟨(R Z2107 u42 42),(R Z5640 u107 107),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u63 Z3126 63),Z6603,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨Z692,Z4272,(R Z7341 u118 118),Z692⟩,⟨Z1400,(R (R Z5034 u76 76) u124 124),Z1400,Z1400⟩,⟨(R u63 (R u15 Z2411 15) 63),Z5959,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3268 63),Z6761,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3614,Z6914,(R u65 Z118 65)⟩,⟨(R u20 Z922 20),Z4637,Z7686,(R u20 Z922 20)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5336 u90 90) u112 112),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2712 49),Z6188,(R u49 Z2712 49),(R u49 Z2712 49)⟩⟩,⟨⟨(R u15 Z315 15),Z3823,Z7110,(R u15 Z315 15)⟩,⟨Z1094,(R Z4807 u107 107),Z1094,Z1094⟩,⟨(R u102 Z1959 102),Z5463,(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R u49 Z2930 49),Z6468,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R Z485 u42 42),(R Z4058 u76 76),Z7231,(R Z485 u42 42)⟩,⟨Z1291,(R Z4939 u76 76),Z1291,Z1291⟩,⟨(R u106 (R Z2187 u98 98) 106),(R (R Z5739 u107 107) u112 112),(R u106 (R Z2187 u98 98) 106),(R u106 (R Z2187 u98 98) 106)⟩,⟨Z3187,(R Z6648 u118 118),Z3187,Z3187⟩⟩,⟨⟨Z714,(R Z4314 u90 90),Z7382,Z714⟩,⟨(R (R (R Z1442 u84 84) u90 90) u124 124),(R Z5074 u90 90),(R (R (R Z1442 u84 84) u90 90) u124 124),(R (R (R Z1442 u84 84) u90 90) u124 124)⟩,⟨(R u49 Z2518 49),Z5996,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3324,(R Z6783 u98 98),Z3324,Z3324⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3436,(R Z6827 u118 118),(R u65 Z20 65)⟩,⟨(R u79 Z743 79),(R Z4378 u90 90),(R Z7472 u118 118),(R u79 Z743 79)⟩,⟨Z1495,(R Z5104 u90 90),Z1495,Z1495⟩,⟨(R u49 Z2542 49),Z6044,(R u49 Z2542 49),(R u49 Z2542 49)⟩⟩,⟨⟨(R u1 Z201 1),Z3680,Z6991,(R u1 Z201 1)⟩,⟨(R u20 Z980 20),Z4728,(R Z7730 u118 118),(R u20 Z980 20)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5372,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u63 Z2814 63),Z6234,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨Z366,Z3877,(R Z7150 u118 118),Z366⟩,⟨Z1168,Z4837,Z1168,Z1168⟩,⟨Z2025,(R (R Z5519 u90 90) u124 124),Z2025,Z2025⟩,⟨(R Z2989 u42 42),(R Z6539 u98 98),(R Z2989 u42 42),(R Z2989 u42 42)⟩⟩,⟨⟨(R Z590 u44 44),Z4126,Z7258,(R Z590 u44 44)⟩,⟨Z1311,(R (R Z4967 u76 76) u90 90),Z1311,Z1311⟩,⟨Z2331,(R Z5834 u112 112),Z2331,Z2331⟩,⟨Z3226,Z6713,Z3226,Z3226⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3493,Z6855,(R u1 Z37 1)⟩,⟨(R u15 Z762 15),(R Z4420 u90 90),(R Z7590 u98 98),(R u15 Z762 15)⟩,⟨Z1512,Z5147,Z1512,Z1512⟩,⟨(R u49 Z2597 49),Z6099,(R u49 Z2597 49),(R u49 Z2597 49)⟩⟩,⟨⟨Z261,Z3724,Z7046,Z261⟩,⟨Z1048,Z4752,Z7829,Z1048⟩,⟨(R Z1789 u36 36),(R Z5415 u124 124),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2859,Z6284,Z2859,Z2859⟩⟩,⟨⟨Z406,Z3988,(R Z7178 u98 98),Z406⟩,⟨(R u24 Z1191 24),(R Z4881 u124 124),(R u24 Z1191 24),(R u24 Z1191 24)⟩,⟨(R u100 Z2062 100),(R (R Z5574 u90 90) u107 107),(R u100 Z2062 100),(R u100 Z2062 100)⟩,⟨(R u127 Z3062 127),Z6571,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 Z660 79),(R Z4184 u124 124),(R Z7292 u118 118),(R u79 Z660 79)⟩,⟨Z1382,(R Z5001 u76 76),Z1382,Z1382⟩,⟨(R (R Z2373 u38 38) u42 42),(R (R Z5869 u112 112) u124 124),(R (R Z2373 u38 38) u42 42),(R (R Z2373 u38 38) u42 42)⟩,⟨(R u127 Z3255 127),Z6744,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨Z88,Z3564,Z6884,Z88⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z4532 u107 107),Z7640,(R u113 (R u65 Z853 65) 113)⟩,⟨Z1541,Z5319,Z1541,Z1541⟩,⟨(R u20 Z2656 20),Z6148,(R u20 Z2656 20),(R u20 Z2656 20)⟩⟩,⟨⟨Z287,Z3764,(R Z7080 u118 118),Z287⟩,⟨(R u24 Z1079 24),Z4791,(R u24 Z1079 24),(R u24 Z1079 24)⟩,⟨(R Z1892 u38 38),Z5443,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R Z2906 u118 118),(R Z6412 u98 98),(R Z2906 u118 118),(R Z2906 u118 118)⟩⟩,⟨⟨Z455,Z4030,(R Z7200 u118 118),Z455⟩,⟨Z1261,(R Z4906 u76 76),Z1261,Z1261⟩,⟨Z2128,Z5660,Z2128,Z2128⟩,⟨(R u127 Z3151 127),Z6616,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z696,Z4296,Z7350,Z696⟩,⟨Z1404,(R (R Z5046 u76 76) u107 107),Z1404,Z1404⟩,⟨(R u127 (R u79 Z2443 79) 127),Z5964,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3272 63),Z6766,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3619,Z6929,(R u65 Z129 65)⟩,⟨Z960,Z4648,(R (R Z7695 u98 98) u118 118),Z960⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5341,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2739 113),Z6199,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u79 Z328 79),Z3847,Z7115,(R u79 Z328 79)⟩,⟨Z1107,(R Z4811 u124 124),Z1107,Z1107⟩,⟨(R (R u102 (R Z1973 u98 98) 102) u118 118),(R (R Z5495 u107 107) u112 112),(R (R u102 (R Z1973 u98 98) 102) u118 118),(R (R u102 (R Z1973 u98 98) 102) u118 118)⟩,⟨(R u113 Z2946 113),(R Z6488 u118 118),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z512,(R (R Z4068 u76 76) u90 90),(R Z7236 u118 118),Z512⟩,⟨Z1295,(R (R Z4946 u76 76) u107 107),Z1295,Z1295⟩,⟨Z2209,(R Z5745 u124 124),Z2209,Z2209⟩,⟨Z3195,Z6664,Z3195,Z3195⟩⟩,⟨⟨Z718,Z4326,Z7396,Z718⟩,⟨(R (R (R (R Z1446 u76 76) u84 84) u90 90) u124 124),Z5080,(R (R (R (R Z1446 u76 76) u84 84) u90 90) u124 124),(R (R (R (R Z1446 u76 76) u84 84) u90 90) u124 124)⟩,⟨(R u113 Z2525 113),Z6004,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3342,(R Z6791 u118 118),Z3342,Z3342⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3451,Z6832,(R u65 Z24 65)⟩,⟨(R u79 Z747 79),(R (R Z4397 u90 90) u107 107),Z7567,(R u79 Z747 79)⟩,⟨Z1500,(R (R Z5113 u90 90) u124 124),Z1500,Z1500⟩,⟨(R u49 Z2546 49),Z6067,(R u49 Z2546 49),(R u49 Z2546 49)⟩⟩,⟨⟨(R u1 Z212 1),Z3689,Z7031,(R u1 Z212 1)⟩,⟨(R u20 Z984 20),(R Z4736 u76 76),(R Z7751 u98 98),(R u20 Z984 20)⟩,⟨(R (R (R Z1733 u36 36) u38 38) u42 42),(R Z5395 u124 124),(R (R (R Z1733 u36 36) u38 38) u42 42),(R (R (R Z1733 u36 36) u38 38) u42 42)⟩,⟨(R u63 Z2826 63),Z6246,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨Z375,Z3881,Z7157,Z375⟩,⟨(R Z1177 u88 88),(R Z4847 u124 124),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2030,(R (R Z5530 u90 90) u124 124),Z2030,Z2030⟩,⟨(R u106 Z3008 106),(R Z6547 u98 98),(R u106 Z3008 106),(R u106 Z3008 106)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4134 u90 90),Z7269,(R u15 Z621 15)⟩,⟨Z1343,(R (R Z4974 u76 76) u90 90),Z1343,Z1343⟩,⟨Z2342,(R Z5854 u107 107),Z2342,Z2342⟩,⟨(R u63 Z3233 63),Z6719,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3517,Z6865,(R u1 Z41 1)⟩,⟨(R u15 Z766 15),Z4470,(R Z7596 u98 98),(R u15 Z766 15)⟩,⟨Z1516,(R Z5180 u107 107),Z1516,Z1516⟩,⟨(R u49 Z2610 49),Z6108,(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨(R Z271 u38 38),Z3739,Z7052,(R Z271 u38 38)⟩,⟨Z1057,Z4757,Z7850,Z1057⟩,⟨(R u100 Z1850 100),(R Z5419 u90 90),(R u100 Z1850 100),(R u100 Z1850 100)⟩,⟨Z2865,Z6292,Z2865,Z2865⟩⟩,⟨⟨(R u1 Z415 1),(R Z3994 u90 90),Z7185,(R u1 Z415 1)⟩,⟨(R u24 (R u20 Z1195 20) 24),(R (R Z4892 u107 107) u124 124),(R u24 (R u20 Z1195 20) 24),(R u24 (R u20 Z1195 20) 24)⟩,⟨(R u102 (R u100 Z2069 100) 102),(R (R Z5579 u90 90) u124 124),(R u102 (R u100 Z2069 100) 102),(R u102 (R u100 Z2069 100) 102)⟩,⟨(R Z3092 u44 44),Z6587,(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨Z678,Z4254,Z7304,Z678⟩,⟨Z1392,(R (R Z5008 u76 76) u112 112),Z1392,Z1392⟩,⟨(R u106 Z2381 106),Z5874,(R u106 Z2381 106),(R u106 Z2381 106)⟩,⟨(R u127 Z3260 127),Z6748,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3578,(R Z6899 u118 118),(R u1 Z100 1)⟩,⟨(R u20 Z875 20),Z4542,(R Z7646 u98 98),(R u20 Z875 20)⟩,⟨(R Z1548 u90 90),(R Z5325 u124 124),(R Z1548 u90 90),(R Z1548 u90 90)⟩,⟨(R u100 Z2679 100),(R Z6163 u118 118),(R u100 Z2679 100),(R u100 Z2679 100)⟩⟩,⟨⟨(R u102 Z292 102),Z3774,(R Z7097 u98 98),(R u102 Z292 102)⟩,⟨Z1085,Z4796,Z1085,Z1085⟩,⟨Z1897,(R Z5452 u124 124),Z1897,Z1897⟩,⟨(R Z2910 u88 88),Z6436,(R Z2910 u88 88),(R Z2910 u88 88)⟩⟩,⟨⟨Z470,Z4038,(R Z7217 u98 98),Z470⟩,⟨Z1280,(R (R Z4915 u76 76) u107 107),Z1280,Z1280⟩,⟨(R u108 (R u106 Z2166 106) 108),(R Z5704 u112 112),(R u108 (R u106 Z2166 106) 108),(R u108 (R u106 Z2166 106) 108)⟩,⟨(R u127 Z3162 127),Z6628,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z704,Z4302,(R Z7359 u98 98),Z704⟩,⟨(R u20 Z1408 20),(R Z5050 u76 76),(R u20 Z1408 20),(R u20 Z1408 20)⟩,⟨(R Z2477 u44 44),Z5981,(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨(R u127 Z3294 127),Z6771,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩,⟨⟨⟨Z146,Z3635,Z6935,Z146⟩,⟨(R Z966 u84 84),(R (R Z4688 u107 107) u124 124),(R Z7710 u118 118),(R Z966 u84 84)⟩,⟨Z1644,Z5351,Z1644,Z1644⟩,⟨(R Z2750 u118 118),Z6207,(R Z2750 u118 118),(R Z2750 u118 118)⟩⟩,⟨⟨(R u79 Z340 79),Z3858,Z7120,(R u79 Z340 79)⟩,⟨(R Z1123 u88 88),(R Z4815 u90 90),(R Z1123 u88 88),(R Z1123 u88 88)⟩,⟨Z1978,(R Z5499 u112 112),Z1978,Z1978⟩,⟨(R u113 Z2955 113),Z6500,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u15 Z519 15),(R (R Z4098 u76 76) u107 107),Z7240,(R u15 Z519 15)⟩,⟨Z1299,(R (R Z4950 u76 76) u124 124),Z1299,Z1299⟩,⟨Z2295,(R Z5749 u112 112),Z2295,Z2295⟩,⟨Z3200,Z6692,Z3200,Z3200⟩⟩,⟨⟨Z722,(R Z4348 u107 107),Z7423,Z722⟩,⟨Z1470,Z5085,Z1470,Z1470⟩,⟨(R u113 Z2529 113),Z6019,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3375,(R Z6808 u98 98),Z3375,Z3375⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3412,Z6817,(R u1 Z6 1)⟩,⟨(R u15 Z729 15),(R Z4356 u112 112),Z7440,(R u15 Z729 15)⟩,⟨Z1480,Z5094,Z1480,Z1480⟩,⟨(R u113 Z2534 113),Z6027,(R u113 Z2534 113),(R u113 Z2534 113)⟩⟩,⟨⟨(R u100 Z174 100),Z3644,Z6975,(R u100 Z174 100)⟩,⟨(R u20 Z973 20),(R Z4709 u112 112),Z7717,(R u20 Z973 20)⟩,⟨Z1655,Z5362,Z1655,Z1655⟩,⟨Z2771,Z6221,Z2771,Z2771⟩⟩,⟨⟨Z349,Z3864,Z7127,Z349⟩,⟨Z1129,(R Z4823 u90 90),Z1129,Z1129⟩,⟨Z1990,(R Z5505 u112 112),Z1990,Z1990⟩,⟨Z2966,Z6521,Z2966,Z2966⟩⟩,⟨⟨Z567,(R (R Z4113 u76 76) u124 124),(R Z7246 u118 118),Z567⟩,⟨Z1304,(R Z4958 u76 76),Z1304,Z1304⟩,⟨Z2313,(R (R Z5824 u107 107) u112 112),Z2313,Z2313⟩,⟨Z3213,(R Z6703 u118 118),Z3213,Z3213⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3460,Z6838,(R u65 Z29 65)⟩,⟨(R u79 Z754 79),(R Z4410 u90 90),Z7577,(R u79 Z754 79)⟩,⟨Z1505,Z5135,Z1505,Z1505⟩,⟨(R u49 Z2551 49),Z6080,(R u49 Z2551 49),(R u49 Z2551 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3701,Z7037,(R u65 Z227 65)⟩,⟨(R u24 (R u20 Z989 20) 24),(R Z4743 u76 76),(R (R Z7766 u98 98) u118 118),(R u24 (R u20 Z989 20) 24)⟩,⟨Z1765,(R (R Z5406 u107 107) u124 124),Z1765,Z1765⟩,⟨(R u127 Z2841 127),Z6260,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨Z394,Z3895,Z7169,Z394⟩,⟨(R u24 Z1184 24),(R Z4855 u112 112),(R u24 Z1184 24),(R u24 Z1184 24)⟩,⟨(R (R Z2051 u36 36) u38 38),(R (R Z5540 u90 90) u124 124),(R (R Z2051 u36 36) u38 38),(R (R Z2051 u36 36) u38 38)⟩,⟨(R u63 Z3024 63),(R Z6559 u98 98),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u79 Z646 79),Z4148,(R Z7276 u118 118),(R u79 Z646 79)⟩,⟨Z1367,(R Z4980 u76 76),Z1367,Z1367⟩,⟨Z2348,(R Z5861 u107 107),Z2348,Z2348⟩,⟨(R u127 Z3248 127),Z6730,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3550,(R Z6872 u118 118),(R u65 Z62 65)⟩,⟨(R u79 Z792 79),Z4502,(R Z7630 u118 118),(R u79 Z792 79)⟩,⟨Z1528,(R (R Z5188 u112 112) u124 124),Z1528,Z1528⟩,⟨(R u113 Z2633 113),(R Z6131 u98 98),(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨(R u102 Z277 102),Z3756,Z7065,(R u102 Z277 102)⟩,⟨Z1071,Z4765,Z1071,Z1071⟩,⟨(R u108 (R u100 Z1861 100) 108),(R (R Z5427 u90 90) u112 112),(R u108 (R u100 Z1861 100) 108),(R u108 (R u100 Z1861 100) 108)⟩,⟨(R u24 Z2874 24),Z6328,(R u24 Z2874 24),(R u24 Z2874 24)⟩⟩,⟨⟨(R u65 Z440 65),Z4006,Z7191,(R u65 Z440 65)⟩,⟨(R u24 (R u20 Z1201 20) 24),(R Z4898 u112 112),(R u24 (R u20 Z1201 20) 24),(R u24 (R u20 Z1201 20) 24)⟩,⟨Z2096,(R (R Z5586 u90 90) u124 124),Z2096,Z2096⟩,⟨(R Z3097 u44 44),(R Z6596 u118 118),(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨Z689,Z4264,(R Z7333 u98 98),Z689⟩,⟨Z1397,(R Z5031 u76 76),Z1397,Z1397⟩,⟨(R u106 Z2393 106),Z5942,(R u106 Z2393 106),(R u106 Z2393 106)⟩,⟨(R u63 Z3265 63),(R Z6754 u98 98),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3595,Z6906,(R u65 Z115 65)⟩,⟨(R (R Z914 u84 84) u90 90),Z4552,(R Z7683 u118 118),(R (R Z914 u84 84) u90 90)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5332 u90 90),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2705 49),Z6176,(R u49 Z2705 49),(R u49 Z2705 49)⟩⟩,⟨⟨(R u15 Z308 15),Z3814,Z7107,(R u15 Z308 15)⟩,⟨(R u24 Z1090 24),Z4801,(R u24 Z1090 24),(R u24 Z1090 24)⟩,⟨Z1923,(R Z5460 u112 112),Z1923,Z1923⟩,⟨(R u49 Z2926 49),(R Z6456 u98 98),(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R Z482 u42 42),Z4048,Z7227,(R Z482 u42 42)⟩,⟨Z1287,(R Z4920 u76 76),Z1287,Z1287⟩,⟨(R u108 (R u106 Z2175 106) 108),Z5729,(R u108 (R u106 Z2175 106) 108),(R u108 (R u106 Z2175 106) 108)⟩,⟨Z3177,Z6643,Z3177,Z3177⟩⟩,⟨⟨Z709,Z4310,Z7379,Z709⟩,⟨Z1413,(R Z5055 u76 76),Z1413,Z1413⟩,⟨(R u49 Z2511 49),(R Z5991 u98 98),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3320,Z6778,Z3320,Z3320⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3432,Z6822,(R u1 Z12 1)⟩,⟨(R u15 Z735 15),Z4366,(R Z7446 u98 98),(R u15 Z735 15)⟩,⟨Z1490,(R Z5100 u124 124),Z1490,Z1490⟩,⟨(R u113 Z2538 113),Z6036,(R u113 Z2538 113),(R u113 Z2538 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3665,Z6985,(R u1 Z195 1)⟩,⟨(R u24 (R u20 Z977 20) 24),(R Z4720 u112 112),Z7727,(R u24 (R u20 Z977 20) 24)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5369 u112 112),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R Z2778 u38 38),(R Z6228 u118 118),(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨(R u24 Z359 24),Z3874,(R Z7136 u98 98),(R u24 Z359 24)⟩,⟨Z1145,(R Z4834 u112 112),Z1145,Z1145⟩,⟨Z2003,(R Z5509 u90 90),Z2003,Z2003⟩,⟨Z2983,Z6532,Z2983,Z2983⟩⟩,⟨⟨Z586,(R Z4117 u76 76),(R Z7254 u98 98),Z586⟩,⟨Z1308,(R (R Z4964 u76 76) u124 124),Z1308,Z1308⟩,⟨Z2319,(R Z5830 u124 124),Z2319,Z2319⟩,⟨Z3222,Z6708,Z3222,Z3222⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3467,(R Z6845 u98 98),(R u65 Z34 65)⟩,⟨(R u15 Z759 15),(R (R Z4414 u90 90) u124 124),Z7585,(R u15 Z759 15)⟩,⟨Z1509,(R Z5144 u112 112),Z1509,Z1509⟩,⟨(R (R Z2593 u98 98) u118 118),Z6092,(R (R Z2593 u98 98) u118 118),(R (R Z2593 u98 98) u118 118)⟩⟩,⟨⟨(R u65 Z238 65),Z3718,Z7042,(R u65 Z238 65)⟩,⟨Z1025,(R Z4748 u76 76),Z7795,Z1025⟩,⟨(R Z1786 u36 36),(R Z5412 u112 112),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u127 Z2850 127),Z6272,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R Z403 u88 88),Z3978,Z7175,(R Z403 u88 88)⟩,⟨(R u24 (R u20 Z1188 20) 24),(R Z4877 u107 107),(R u24 (R u20 Z1188 20) 24),(R u24 (R u20 Z1188 20) 24)⟩,⟨(R u102 (R u100 Z2057 100) 102),(R Z5563 u90 90),(R u102 (R u100 Z2057 100) 102),(R u102 (R u100 Z2057 100) 102)⟩,⟨(R u63 Z3036 63),(R (R Z6564 u98 98) u118 118),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u79 Z657 79),(R Z4176 u112 112),Z7289,(R u79 Z657 79)⟩,⟨Z1375,(R (R Z4996 u76 76) u107 107),Z1375,Z1375⟩,⟨Z2364,(R Z5866 u124 124),Z2364,Z2364⟩,⟨(R u127 Z3252 127),Z6736,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3559,(R Z6881 u118 118),(R u65 Z67 65)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4512,Z7635,(R u49 (R u1 Z830 1) 49)⟩,⟨Z1535,(R Z5192 u124 124),Z1535,Z1535⟩,⟨Z2645,Z6140,Z2645,Z2645⟩⟩,⟨⟨Z284,Z3761,Z7070,Z284⟩,⟨Z1076,(R Z4785 u90 90),Z1076,Z1076⟩,⟨(R u100 (R Z1867 u98 98) 100),Z5432,(R u100 (R Z1867 u98 98) 100),(R u100 (R Z1867 u98 98) 100)⟩,⟨Z2880,(R Z6344 u118 118),Z2880,Z2880⟩⟩,⟨⟨(R u65 Z449 65),Z4020,Z7196,(R u65 Z449 65)⟩,⟨Z1236,Z4902,Z1236,Z1236⟩,⟨(R Z2108 u42 42),(R Z5647 u112 112),(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u63 Z3127 63),Z6607,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z693,Z4284,Z7342,Z693⟩,⟨Z1401,(R Z5035 u76 76),Z1401,Z1401⟩,⟨(R u63 (R u15 Z2417 15) 63),Z5960,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3269 63),(R Z6762 u118 118),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3615,(R Z6915 u118 118),(R u65 Z126 65)⟩,⟨Z936,Z4638,(R Z7687 u118 118),Z936⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5337 u90 90),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2713 49),(R Z6194 u98 98),(R u49 Z2713 49),(R u49 Z2713 49)⟩⟩,⟨⟨(R u15 Z317 15),Z3829,Z7111,(R u15 Z317 15)⟩,⟨Z1095,Z4808,Z1095,Z1095⟩,⟨(R u102 Z1965 102),Z5485,(R u102 Z1965 102),(R u102 Z1965 102)⟩,⟨(R u49 Z2932 49),Z6472,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u106 Z492 106),(R Z4060 u76 76),Z7232,(R u106 Z492 106)⟩,⟨Z1292,(R Z4940 u76 76),Z1292,Z1292⟩,⟨Z2203,(R Z5740 u107 107),Z2203,Z2203⟩,⟨Z3188,Z6651,Z3188,Z3188⟩⟩,⟨⟨Z715,(R Z4316 u90 90),Z7392,Z715⟩,⟨(R (R (R Z1443 u76 76) u90 90) u124 124),Z5075,(R (R (R Z1443 u76 76) u90 90) u124 124),(R (R (R Z1443 u76 76) u90 90) u124 124)⟩,⟨(R u49 Z2520 49),Z5999,(R u49 Z2520 49),(R u49 Z2520 49)⟩,⟨Z3325,Z6786,Z3325,Z3325⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3437,Z6828,(R u65 Z21 65)⟩,⟨(R u79 Z744 79),(R Z4380 u90 90),Z7483,(R u79 Z744 79)⟩,⟨Z1496,(R Z5110 u90 90),Z1496,Z1496⟩,⟨(R u49 Z2543 49),Z6056,(R u49 Z2543 49),(R u49 Z2543 49)⟩⟩,⟨⟨(R u1 Z206 1),Z3683,(R Z6994 u98 98),(R u1 Z206 1)⟩,⟨(R u24 (R u20 Z981 20) 24),(R Z4732 u124 124),Z7731,(R u24 (R u20 Z981 20) 24)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5391 u107 107),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u63 Z2815 63),Z6236,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u24 Z367 24),Z3878,Z7151,(R u24 Z367 24)⟩,⟨Z1171,Z4838,Z1171,Z1171⟩,⟨Z2027,(R Z5521 u90 90),Z2027,Z2027⟩,⟨(R Z2990 u42 42),(R Z6540 u98 98),(R Z2990 u42 42),(R Z2990 u42 42)⟩⟩,⟨⟨(R Z591 u44 44),Z4128,Z7262,(R Z591 u44 44)⟩,⟨Z1312,(R (R Z4968 u76 76) u90 90),Z1312,Z1312⟩,⟨Z2338,(R Z5835 u124 124),Z2338,Z2338⟩,⟨(R Z3227 u118 118),Z6714,(R Z3227 u118 118),(R Z3227 u118 118)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3496,Z6859,(R u1 Z38 1)⟩,⟨(R u15 Z763 15),Z4426,(R Z7593 u98 98),(R u15 Z763 15)⟩,⟨Z1513,(R Z5168 u112 112),Z1513,Z1513⟩,⟨(R u49 Z2598 49),Z6100,(R u49 Z2598 49),(R u49 Z2598 49)⟩⟩,⟨⟨Z268,Z3733,Z7049,Z268⟩,⟨Z1051,Z4753,Z7831,Z1051⟩,⟨(R u100 Z1798 100),Z5416,(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨Z2860,(R Z6286 u118 118),Z2860,Z2860⟩⟩,⟨⟨(R u1 Z408 1),Z3990,Z7180,(R u1 Z408 1)⟩,⟨(R u24 Z1192 24),Z4882,(R u24 Z1192 24),(R u24 Z1192 24)⟩,⟨(R u100 Z2063 100),(R (R (R Z5575 u90 90) u107 107) u124 124),(R u100 Z2063 100),(R u100 Z2063 100)⟩,⟨(R (R Z3068 u107 107) u124 124),Z6575,(R (R Z3068 u107 107) u124 124),(R (R Z3068 u107 107) u124 124)⟩⟩,⟨⟨Z669,Z4185,Z7295,Z669⟩,⟨Z1388,(R Z5004 u76 76),Z1388,Z1388⟩,⟨(R (R Z2374 u38 38) u42 42),(R Z5870 u112 112),(R (R Z2374 u38 38) u42 42),(R (R Z2374 u38 38) u42 42)⟩,⟨(R u127 Z3256 127),Z6745,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3566,Z6889,(R u1 Z89 1)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4536,(R Z7641 u118 118),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1542,(R Z5321 u107 107),Z1542,Z1542⟩,⟨(R u20 Z2662 20),Z6155,(R u20 Z2662 20),(R u20 Z2662 20)⟩⟩,⟨⟨(R u102 Z288 102),Z3765,Z7081,(R u102 Z288 102)⟩,⟨(R u24 Z1080 24),(R Z4793 u107 107),(R u24 Z1080 24),(R u24 Z1080 24)⟩,⟨(R Z1893 u38 38),(R Z5448 u107 107),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R (R Z2907 u88 88) u118 118),Z6416,(R (R Z2907 u88 88) u118 118),(R (R Z2907 u88 88) u118 118)⟩⟩,⟨⟨Z459,Z4032,Z7201,Z459⟩,⟨Z1273,(R (R Z4907 u76 76) u90 90),Z1273,Z1273⟩,⟨(R Z2135 u107 107),(R Z5661 u124 124),(R Z2135 u107 107),(R Z2135 u107 107)⟩,⟨(R u127 Z3152 127),Z6620,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z697,(R Z4298 u112 112),(R Z7351 u118 118),Z697⟩,⟨(R u20 Z1405 20),(R (R Z5047 u76 76) u112 112),(R u20 Z1405 20),(R u20 Z1405 20)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z5968,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3273 63),Z6767,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3620,(R Z6930 u118 118),(R u65 Z130 65)⟩,⟨Z961,(R Z4676 u107 107),(R Z7696 u98 98),Z961⟩,⟨Z1606,(R Z5346 u107 107),Z1606,Z1606⟩,⟨(R u113 Z2743 113),Z6200,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u79 Z331 79),Z3848,(R Z7116 u118 118),(R u79 Z331 79)⟩,⟨Z1108,Z4812,Z1108,Z1108⟩,⟨(R (R u102 (R Z1975 u98 98) 102) u118 118),(R Z5496 u107 107),(R (R u102 (R Z1975 u98 98) 102) u118 118),(R (R u102 (R Z1975 u98 98) 102) u118 118)⟩,⟨(R u113 Z2947 113),Z6492,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u15 Z513 15),(R Z4076 u76 76),Z7237,(R u15 Z513 15)⟩,⟨Z1296,(R Z4947 u76 76),Z1296,Z1296⟩,⟨(R Z2210 u44 44),Z5746,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3196,(R Z6667 u118 118),Z3196,Z3196⟩⟩,⟨⟨Z719,Z4328,(R Z7397 u118 118),Z719⟩,⟨Z1447,(R Z5082 u107 107),Z1447,Z1447⟩,⟨(R u113 Z2526 113),Z6008,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3352,Z6792,Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3452,Z6833,(R u65 Z25 65)⟩,⟨(R u79 Z748 79),(R (R Z4400 u90 90) u107 107),(R Z7568 u98 98),(R u79 Z748 79)⟩,⟨Z1501,(R Z5114 u90 90),Z1501,Z1501⟩,⟨(R u49 Z2547 49),Z6068,(R u49 Z2547 49),(R u49 Z2547 49)⟩⟩,⟨⟨(R u1 Z213 1),Z3690,(R Z7032 u118 118),(R u1 Z213 1)⟩,⟨(R u20 Z985 20),(R (R Z4737 u76 76) u90 90),(R (R Z7752 u98 98) u118 118),(R u20 Z985 20)⟩,⟨(R (R (R Z1734 u36 36) u38 38) u42 42),Z5396,(R (R (R Z1734 u36 36) u38 38) u42 42),(R (R (R Z1734 u36 36) u38 38) u42 42)⟩,⟨Z2829,Z6248,Z2829,Z2829⟩⟩,⟨⟨Z380,Z3882,(R Z7161 u118 118),Z380⟩,⟨(R Z1179 u88 88),Z4848,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2038,(R Z5531 u90 90),Z2038,Z2038⟩,⟨(R (R Z3013 u90 90) u124 124),(R Z6548 u98 98),(R (R Z3013 u90 90) u124 124),(R (R Z3013 u90 90) u124 124)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4136 u90 90),(R Z7270 u118 118),(R u15 Z622 15)⟩,⟨Z1362,(R (R (R Z4975 u76 76) u90 90) u112 112),Z1362,Z1362⟩,⟨Z2343,(R (R Z5857 u107 107) u112 112),Z2343,Z2343⟩,⟨(R u63 Z3237 63),Z6720,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3521,Z6866,(R u1 Z42 1)⟩,⟨(R u15 Z767 15),Z4472,(R Z7610 u118 118),(R u15 Z767 15)⟩,⟨Z1517,(R (R Z5181 u107 107) u124 124),Z1517,Z1517⟩,⟨(R u113 Z2621 113),Z6112,(R u113 Z2621 113),(R u113 Z2621 113)⟩⟩,⟨⟨(R Z272 u38 38),Z3741,Z7053,(R Z272 u38 38)⟩,⟨Z1058,Z4760,(R Z7852 u118 118),Z1058⟩,⟨(R u100 Z1851 100),(R Z5420 u90 90),(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨Z2870,Z6300,Z2870,Z2870⟩⟩,⟨⟨(R u1 Z421 1),(R Z3995 u90 90),(R Z7186 u118 118),(R u1 Z421 1)⟩,⟨(R u24 Z1196 24),(R Z4893 u107 107),(R u24 Z1196 24),(R u24 Z1196 24)⟩,⟨(R u102 Z2072 102),(R (R Z5581 u90 90) u112 112),(R u102 Z2072 102),(R u102 Z2072 102)⟩,⟨Z3093,Z6588,Z3093,Z3093⟩⟩,⟨⟨Z682,Z4256,(R Z7305 u118 118),Z682⟩,⟨Z1393,(R Z5009 u76 76),Z1393,Z1393⟩,⟨(R u102 Z2382 102),Z5886,(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨(R u127 Z3261 127),Z6749,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3579,Z6900,(R u1 Z101 1)⟩,⟨Z889,Z4544,Z7670,Z889⟩,⟨(R Z1549 u90 90),Z5326,(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨(R u100 Z2685 100),(R Z6164 u118 118),(R u100 Z2685 100),(R u100 Z2685 100)⟩⟩,⟨⟨(R u102 Z293 102),Z3794,Z7100,(R u102 Z293 102)⟩,⟨Z1086,(R Z4797 u124 124),Z1086,Z1086⟩,⟨(R u102 Z1899 102),Z5453,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R (R Z2911 u88 88) u118 118),Z6440,(R (R Z2911 u88 88) u118 118),(R (R Z2911 u88 88) u118 118)⟩⟩,⟨⟨Z471,Z4040,Z7220,Z471⟩,⟨(R Z1282 u90 90),(R Z4916 u76 76),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u106 Z2168 106),(R Z5705 u124 124),(R u106 Z2168 106),(R u106 Z2168 106)⟩,⟨(R u127 Z3163 127),Z6631,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z705,Z4303,(R (R Z7360 u98 98) u118 118),Z705⟩,⟨(R u20 Z1409 20),(R (R Z5051 u76 76) u112 112),(R u20 Z1409 20),(R u20 Z1409 20)⟩,⟨Z2478,Z5982,Z2478,Z2478⟩,⟨(R u127 Z3299 127),Z6772,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩⟩,⟨⟨⟨(R u20 Z149 20),Z3637,(R Z6944 u118 118),(R u20 Z149 20)⟩,⟨(R Z967 u84 84),(R Z4692 u107 107),Z7711,(R Z967 u84 84)⟩,⟨Z1645,Z5352,Z1645,Z1645⟩,⟨Z2755,Z6208,Z2755,Z2755⟩⟩,⟨⟨(R u79 Z341 79),Z3859,Z7121,(R u79 Z341 79)⟩,⟨(R (R Z1124 u88 88) u118 118),(R Z4818 u90 90),(R (R Z1124 u88 88) u118 118),(R (R Z1124 u88 88) u118 118)⟩,⟨Z1980,Z5500,Z1980,Z1980⟩,⟨(R u113 Z2956 113),Z6504,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u15 Z530 15),(R (R Z4100 u76 76) u107 107),Z7241,(R u15 Z530 15)⟩,⟨Z1300,(R Z4951 u76 76),Z1300,Z1300⟩,⟨Z2300,(R Z5750 u124 124),Z2300,Z2300⟩,⟨Z3201,(R Z6693 u118 118),Z3201,Z3201⟩⟩,⟨⟨Z723,Z4350,(R Z7432 u118 118),Z723⟩,⟨Z1471,(R Z5086 u124 124),Z1471,Z1471⟩,⟨(R u113 Z2530 113),Z6020,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3376,Z6811,Z3376,Z3376⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39694 ok39694)
