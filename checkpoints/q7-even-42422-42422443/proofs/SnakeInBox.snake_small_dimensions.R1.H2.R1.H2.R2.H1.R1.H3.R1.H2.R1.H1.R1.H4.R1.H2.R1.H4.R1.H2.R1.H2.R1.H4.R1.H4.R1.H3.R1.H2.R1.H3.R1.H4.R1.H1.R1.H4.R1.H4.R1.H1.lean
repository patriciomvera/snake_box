import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1_H1_R1_H4_R1_H4_R1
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
private def s38911 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3490135) (lf 1098959680724336660) (lf 57349)) (node (lf 2214830105) (lf 9150287701274697891856) (lf 2214830105) (lf 2214830105)) (node (lf 1974417) (lf 837765193840148526) (lf 1974417) (lf 1974417)) (node (lf 16980549875) (lf 122609640898642) (lf 16980549875) (lf 16980549875))) (node (node (lf 15944059559941) (lf 13086588963) (lf 8117513241818613563434) (lf 15944059559941)) (node (lf 1974417) (lf 9298275985030361579536) (lf 1974417) (lf 1974417)) (node (lf 136354006106264) (lf 1135009369000935482) (lf 136354006106264) (lf 136354006106264)) (node (lf 68727732084845) (lf 103364025286664) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 46731190509587) (lf 95660598984739) (lf 115455700910136) (lf 46731190509587)) (node (lf 138001260044443) (lf 8855419023669752184856) (lf 138001260044443) (lf 138001260044443)) (node (lf 7852597349) (lf 9298276037806919712880) (lf 7852597349) (lf 7852597349)) (node (lf 17249050817) (lf 990907372917112840) (lf 17249050817) (lf 17249050817))) (node (node (lf 14698127515) (lf 900825483422752832) (lf 9003074065242245660740) (lf 14698127515)) (node (lf 8486430125394151096454) (lf 9298275991627431346204) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7584211023) (lf 1062972117538930708) (lf 7584211023) (lf 7584211023)) (node (lf 3457325) (lf 9002956940865608237068) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1409359877) (lf 3228003) (lf 107764756545574) (lf 1409359877)) (node (lf 864779649611399312) (lf 7379481334988652527632) (lf 864779649611399312) (lf 864779649611399312)) (node (lf 981902380672499858) (lf 927837186387722286) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 16577880279) (lf 1062972120760156228) (lf 16577880279) (lf 16577880279))) (node (node (lf 3154239499) (lf 864770297789153296) (lf 1098981675117740082) (lf 3154239499)) (node (lf 16308986035) (lf 83568521216024) (lf 16308986035) (lf 16308986035)) (node (lf 120410684874907) (lf 9298086860234290741312) (lf 120410684874907) (lf 120410684874907)) (node (lf 141304224719069) (lf 134148203528200) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 1677910035) (lf 13086916652) (lf 990899682778251332) (lf 1677910035)) (node (lf 1135012671898730652) (lf 1134992876326191132) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 66528037642343) (lf 12616982536) (lf 66528037642343) (lf 66528037642343)) (node (lf 3178761) (lf 7231790286609372577804) (lf 3178761) (lf 3178761))) (node (node (lf 10478164982626875817996) (lf 1080973874818842696) (lf 990910679370924114) (lf 10478164982626875817996)) (node (lf 118760746303684) (lf 963870381587218476) (lf 118760746303684) (lf 118760746303684)) (node (lf 16040714415) (lf 14967046182) (lf 16040714415) (lf 16040714415)) (node (lf 3178809) (lf 765693304271880212) (lf 3178809) (lf 3178809)))) (node (node (node (lf 13745036271623) (lf 3285391) (lf 990900775847247910) (lf 13745036271623)) (node (lf 90068884532266470469812234) (lf 7379535378184181071888) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 12544308438262509879316) (lf 864791189650931766) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 13872528070710259417144) (lf 1062972121699680338) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 10035172900632860393480) (lf 783709901133471768) (lf 9003001997752602951730) (lf 10035172900632860393480)) (node (lf 31339772698647) (lf 7379517368183718068248) (lf 31339772698647) (lf 31339772698647)) (node (lf 8389369885) (lf 9150512912042392404040) (lf 8389369885) (lf 8389369885)) (node (lf 1056879) (lf 1098976173398310920) (lf 1056879) (lf 1056879))) (node (node (lf 14429905047) (lf 95663149137955) (lf 129756869132396) (lf 14429905047)) (node (lf 1597507) (lf 7379535384781250838556) (lf 1597507) (lf 1597507)) (node (lf 7315742763) (lf 122604942049292) (lf 7315742763) (lf 7315742763)) (node (lf 3522833) (lf 765688906225369100) (lf 3522833) (lf 3522833))) (node (node (lf 121508719730829) (lf 138551552344148) (lf 121508719730829) (lf 121508719730829)) (node (lf 1810635) (lf 1080969471201902636) (lf 1810635) (lf 1810635)) (node (lf 7986913395) (lf 122607492333618) (lf 7986913395) (lf 7986913395)) (node (lf 3547567) (lf 1062930883168108564) (lf 3547567) (lf 3547567)))) (node (node (node (lf 2885902347) (lf 3506553) (lf 118758664765482) (lf 2885902347)) (node (lf 11142112669538808283150) (lf 9298059812248247402512) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 135804116164759) (lf 9150666024534118629430) (lf 135804116164759) (lf 135804116164759)) (node (lf 8255332411) (lf 1099008066416705644) (lf 8255332411) (lf 8255332411))) (node (node (lf 5570224147) (lf 85766403620892) (lf 118760409694264) (lf 5570224147)) (node (lf 1405189058732695606) (lf 9150449835259330035736) (lf 1405189058732695606) (lf 1405189058732695606)) (node (lf 843877) (lf 9298239990318203011150) (lf 843877) (lf 843877)) (node (lf 1958111) (lf 120958896275464) (lf 1958111) (lf 1958111))) (node (node (lf 972865490711134356) (lf 107214598209590) (lf 909834883848290372) (lf 972865490711134356)) (node (lf 1630279) (lf 927827290783072284) (lf 1630279) (lf 1630279)) (node (lf 62129722712109) (lf 1004396185324437524) (lf 62129722712109) (lf 62129722712109)) (node (lf 3440927) (lf 891816089708183564) (lf 3440927) (lf 3440927))) (node (node (lf 1319067) (lf 7084234350616960499728) (lf 1319067) (lf 1319067)) (node (lf 1695823) (lf 136347495596076) (lf 1695823) (lf 1695823)) (node (lf 2007157) (lf 122609103093816) (lf 2007157) (lf 2007157)) (node (lf 3293515) (lf 891794097059708948) (lf 3293515) (lf 3293515))))) (node (node (node (node (lf 548869) (lf 3539291) (lf 1098971775351734310) (lf 548869)) (node (lf 2214797329) (lf 837748699420786704) (lf 2214797329) (lf 2214797329)) (node (lf 47834460741651) (lf 9297996778346138517550) (lf 47834460741651) (lf 47834460741651)) (node (lf 8121147507) (lf 12819333224) (lf 8121147507) (lf 8121147507))) (node (node (lf 9887580933094851559428) (lf 13086916643) (lf 909824986230226994) (lf 9887580933094851559428)) (node (lf 32439284424723) (lf 7084252369413516525592) (lf 32439284424723) (lf 32439284424723)) (node (lf 67626206978123) (lf 7600959383852160712768) (lf 67626206978123) (lf 67626206978123)) (node (lf 68727329366109) (lf 945837291111350280) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 10182728842672787832836) (lf 102258474057763) (lf 129756868476984) (lf 10182728842672787832836)) (node (lf 9224227824150619963546) (lf 9298275989428408090648) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 7852564549) (lf 122610311200831) (lf 7852564549) (lf 7852564549)) (node (lf 1157563659344281792) (lf 14496366600) (lf 1157563659344281792) (lf 1157563659344281792))) (node (node (lf 14698111115) (lf 927848738507571264) (lf 990910678565617734) (lf 14698111115)) (node (lf 57729259987013) (lf 900815587817930796) (lf 57729259987013) (lf 57729259987013)) (node (lf 7449927759) (lf 105015306240038) (lf 7449927759) (lf 7449927759)) (node (lf 3457327) (lf 1062926485121990668) (lf 3457327) (lf 3457327)))) (node (node (node (lf 4630683653) (lf 3178857) (lf 120958896275494) (lf 4630683653)) (node (lf 56628540137479) (lf 9150368766067990708240) (lf 56628540137479) (lf 56628540137479)) (node (lf 51132995625029) (lf 981880382318870574) (lf 51132995625029) (lf 51132995625029)) (node (lf 16577650871) (lf 1004418178912763974) (lf 16577650871) (lf 16577650871))) (node (node (lf 5301985295) (lf 107212048072720) (lf 972885283597484082) (lf 5301985295)) (node (lf 12685041813) (lf 1116976278525018136) (lf 12685041813) (lf 12685041813)) (node (lf 9224371956933029675162) (lf 1116998268757901376) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 139104664527069) (lf 891806189405683720) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 3691175955) (lf 131948911886371) (lf 909835988997062726) (lf 3691175955)) (node (lf 516143) (lf 7379481341585722294300) (lf 516143) (lf 516143)) (node (lf 62129454227529) (lf 122608834625544) (lf 62129454227529) (lf 62129454227529)) (node (lf 3326217) (lf 8117234002149041668108) (lf 3326217) (lf 3326217))) (node (node (lf 121506572230805) (lf 1135017070347386952) (lf 990907373722501202) (lf 121506572230805)) (node (lf 12175256455500754599946) (lf 864793387331960876) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 70926084186217) (lf 129757338239014) (lf 70926084186217) (lf 70926084186217)) (node (lf 3359035) (lf 7231925398996240449556) (lf 3359035) (lf 3359035)))) (node (node (node (lf 40133852274697) (lf 3482023) (lf 120953259130918) (lf 40133852274697)) (node (lf 129205167022219) (lf 9297996761853464100880) (lf 129205167022219) (lf 129205167022219)) (node (lf 47834326425623) (lf 900819986669961270) (lf 47834326425623) (lf 47834326425623)) (node (lf 1153058410315284696) (lf 122610312216668) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 1224996691971784712) (lf 878304192119652376) (lf 107764756545592) (lf 1224996691971784712)) (node (lf 93696104730989123407855638) (lf 8855256894083166552088) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 14832853149) (lf 1135017065582329928) (lf 14832853149) (lf 14832853149)) (node (lf 14093889000144529899582) (lf 111055640920072) (lf 14093889000144529899582) (lf 14093889000144529899582))) (node (node (lf 31337759301653) (lf 981891932828155950) (lf 1098999267974873180) (lf 31337759301653)) (node (lf 680003) (lf 7600923335263932383260) (lf 680003) (lf 680003)) (node (lf 16040960235) (lf 882810539720867852) (lf 16040960235) (lf 16040960235)) (node (lf 3293461) (lf 9002812825677532119052) (lf 3293461) (lf 3293461))) (node (node (lf 8117414157133615939724) (lf 1135024766928781398) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 15906611403) (lf 109956800512044) (lf 15906611403) (lf 15906611403)) (node (lf 8255332403) (lf 1004413779524010034) (lf 8255332403) (lf 8255332403)) (node (lf 3260741) (lf 103364025974804) (lf 3260741) (lf 3260741)))) (node (node (node (lf 10403029131) (lf 3244411) (lf 1098971775351849002) (lf 10403029131)) (node (lf 91277957943849737030778894) (lf 9298086833846011674640) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 9076798002144061571222) (lf 864793388674187322) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 114248065300118170422165562) (lf 103363488350216) (lf 114248065300118170422165562) (lf 114248065300118170422165562))) (node (node (lf 10134659219) (lf 878304192388087836) (lf 1098986069003108408) (lf 10134659219)) (node (lf 32439015923739) (lf 9150485864056349065240) (lf 32439015923739) (lf 32439015923739)) (node (lf 942183) (lf 1135024762163740756) (lf 942183) (lf 942183)) (node (lf 8658067577) (lf 945863679390810120) (lf 8658067577) (lf 8658067577))) (node (node (lf 118757994471572) (lf 1116999922186387510) (lf 945863680867319876) (lf 118757994471572)) (node (lf 98531217821732469624815622) (lf 963856087936303132) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 68726792429613) (lf 122605479067668) (lf 68726792429613) (lf 68726792429613)) (node (lf 3162407) (lf 103363489103884) (lf 3162407) (lf 3162407))) (node (node (lf 1826977) (lf 7895891089861657165840) (lf 1826977) (lf 1826977)) (node (lf 1504245711217672206) (lf 1080983764853276716) (lf 1504245711217672206) (lf 1504245711217672206)) (node (lf 68727597867109) (lf 14967046200) (lf 68727597867109) (lf 68727597867109)) (node (lf 3457359) (lf 9002920916466635718676) (lf 3457359) (lf 3457359))))) (node (node (node (node (lf 1138823) (lf 3408225) (lf 12616925222) (lf 1138823)) (node (lf 270353) (lf 963849490866208784) (lf 270353) (lf 270353)) (node (lf 50033618214931) (lf 8855301942174068244526) (lf 50033618214931) (lf 50033618214931)) (node (lf 7986896983) (lf 134155385405556) (lf 7986896983) (lf 7986896983))) (node (node (lf 10537246859) (lf 878285499884830736) (lf 97863514652722) (lf 10537246859)) (node (lf 11289920815357227327522) (lf 9150287705672744402968) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 67626072629275) (lf 8855337980866691924032) (lf 67626072629275) (lf 67626072629275)) (node (lf 14020102025499227553884) (lf 1062930883167813640) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 10182981046450943836164) (lf 105557613084716) (lf 1098999263142838328) (lf 10182981046450943836164)) (node (lf 139101174472891) (lf 864776894657429532) (lf 139101174472891) (lf 139101174472891)) (node (lf 7047274567) (lf 105013292728328) (lf 7047274567) (lf 7047274567)) (node (lf 3219847) (lf 1062970465587003400) (lf 3219847) (lf 3219847))) (node (node (lf 15944730714125) (lf 1080971125838446656) (lf 990900776652734534) (lf 15944730714125)) (node (lf 1477237857281687620) (lf 981880382318559276) (lf 1477237857281687620) (lf 1477237857281687620)) (node (lf 16175194347) (lf 12819333158) (lf 16175194347) (lf 16175194347)) (node (lf 3195187) (lf 81367618863124) (lf 3195187) (lf 3195187)))) (node (node (node (lf 2617319431) (lf 3309929) (lf 891820483057057830) (lf 2617319431)) (node (lf 10847144912192639614982) (lf 7379517363785671557136) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 46734814781461) (lf 9298122879135705120814) (lf 46734814781461) (lf 46734814781461)) (node (lf 66528440295481) (lf 1004418179181199434) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 11745222795) (lf 1116999919636250640) (lf 7748524321546269409330) (lf 11745222795)) (node (lf 16443138197) (lf 7379481339386699038744) (lf 16443138197) (lf 16443138197)) (node (lf 6241869909) (lf 9298122889031309770816) (lf 6241869909) (lf 6241869909)) (node (lf 9445872513900345131228) (lf 103366038798344) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 10268893331) (lf 138546786959395) (lf 1062958376327938118) (lf 10268893331)) (node (lf 1564847) (lf 9150368772665060474908) (lf 1564847) (lf 1564847)) (node (lf 13282160193960349040712) (lf 14967046152) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3260685) (lf 801717702841647116) (lf 3260685) (lf 3260685))) (node (node (lf 88521223348365) (lf 1080977173353726030) (lf 120960775422044) (lf 88521223348365)) (node (lf 15772278987) (lf 1080966172666970156) (lf 15772278987) (lf 15772278987)) (node (lf 1657395039200723048) (lf 1004410480452206634) (lf 1657395039200723048) (lf 1657395039200723048)) (node (lf 3522875) (lf 9002812830075578630164) (lf 3522875) (lf 3522875)))) (node (node (node (lf 9740205143286557491204) (lf 3195253) (lf 134148204068902) (lf 9740205143286557491204)) (node (lf 128655344099466) (lf 7896071233846752313360) (lf 128655344099466) (lf 128655344099466)) (node (lf 1540295949585793046) (lf 9150512902146787754038) (lf 1540295949585793046) (lf 1540295949585793046)) (node (lf 140754200477912) (lf 134154915668084) (lf 140754200477912) (lf 140754200477912))) (node (node (lf 10805715085) (lf 83568521142296) (lf 14497054776) (lf 10805715085)) (node (lf 135252682399922) (lf 8855274908481676066840) (lf 135252682399922) (lf 135252682399922)) (node (lf 1827035) (lf 9298239987019668127816) (lf 1827035) (lf 1827035)) (node (lf 2105567) (lf 6979780616) (lf 2105567) (lf 2105567))) (node (node (lf 10330320810210796666888) (lf 1116988373152940067) (lf 7453376426261984362564) (lf 10330320810210796666888)) (node (lf 1728707) (lf 8855301932278463594524) (lf 1728707) (lf 1728707)) (node (lf 16040943819) (lf 1004418175020449804) (lf 16040943819) (lf 16040943819)) (node (lf 3490073) (lf 909804095509299212) (lf 3490073) (lf 3490073))) (node (node (lf 270359) (lf 1117024662070427760) (lf 270359) (lf 270359)) (node (lf 1941701) (lf 113255335444524) (lf 1941701) (lf 1941701)) (node (lf 16443662547) (lf 122607492726834) (lf 16443662547) (lf 16443662547)) (node (lf 3211591) (lf 7453367392674450538516) (lf 3211591) (lf 3211591)))) (node (node (node (lf 11476885643) (lf 3506557) (lf 990895283523780650) (lf 11476885643)) (node (lf 1071961176664260750) (lf 1134986279256752144) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 119311441666201) (lf 9298023806540972556346) (lf 119311441666201) (lf 119311441666201)) (node (lf 16980598971) (lf 118756651139080) (lf 16980598971) (lf 16980598971))) (node (node (lf 14161207443) (lf 900827138327379996) (lf 1062958370958917688) (lf 14161207443)) (node (lf 11585104751532957909018) (lf 9150512885654113337368) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1925351) (lf 1117024657037197396) (lf 1925351) (lf 1925351)) (node (lf 8658034801) (lf 1062957271447273480) (lf 8658034801) (lf 8658034801))) (node (node (lf 3959660571) (lf 927848738104918074) (lf 118760409989188) (lf 3959660571)) (node (lf 127008023060679) (lf 1134992876326518812) (lf 127008023060679) (lf 127008023060679)) (node (lf 13429788191944845590572) (lf 1004410478975811604) (lf 13429788191944845590572) (lf 13429788191944845590572)) (node (lf 3309863) (lf 7748515293456293724172) (lf 3309863) (lf 3309863))) (node (node (lf 1826971) (lf 9297843639466133225488) (lf 1826971) (lf 1826971)) (node (lf 16040714439) (lf 1135043453861691436) (lf 16040714439) (lf 16040714439)) (node (lf 112434676557187077582389332) (lf 14966128696) (lf 112434676557187077582389332) (lf 112434676557187077582389332)) (node (lf 3227987) (lf 9002956945263654748180) (lf 3227987) (lf 3227987))))) (node (node (node (node (lf 1597579) (lf 3514795) (lf 120952453529638) (lf 1597579)) (node (lf 12953329821) (lf 1134986279256424464) (lf 12953329821) (lf 12953329821)) (node (lf 133605361377491) (lf 900815588623450158) (lf 133605361377491) (lf 133605361377491)) (node (lf 16712130803) (lf 990899676335603775) (lf 16712130803) (lf 16712130803))) (node (node (lf 1140973579) (lf 878297594512916496) (lf 891816092258320434) (lf 1140973579)) (node (lf 12550856883) (lf 837753097467297816) (lf 12550856883) (lf 12550856883)) (node (lf 12765696388745191309338) (lf 7896134310629814681664) (lf 12765696388745191309338) (lf 12765696388745191309338)) (node (lf 139105067180253) (lf 115454224154632) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 10537312403) (lf 109964249595948) (lf 891820490975920196) (lf 10537312403)) (node (lf 12953559197) (lf 963856087935975452) (lf 12953559197) (lf 12953559197)) (node (lf 6912794663) (lf 105015306240008) (lf 6912794663) (lf 6912794663)) (node (lf 3293443) (lf 1099008059235991560) (lf 3293443) (lf 3293443))) (node (node (lf 51129237020685) (lf 109964249694280) (lf 8117513259410799607882) (lf 51129237020685)) (node (lf 13490512069) (lf 864791188308672556) (lf 13490512069) (lf 13490512069)) (node (lf 16040943823) (lf 122608834625574) (lf 16040943823) (lf 16040943823)) (node (lf 3359031) (lf 990873288056291348) (lf 3359031) (lf 3359031)))) (node (node (node (lf 4765048839) (lf 3260781) (lf 107759119400998) (lf 4765048839)) (node (lf 58827026571307) (lf 8855256889685120040976) (lf 58827026571307) (lf 58827026571307)) (node (lf 64327672045589) (lf 9298276001523035996206) (lf 64327672045589) (lf 64327672045589)) (node (lf 70926621024313) (lf 1099000918181838922) (lf 70926621024313) (lf 70926621024313))) (node (node (lf 13892968591) (lf 878287699444989976) (lf 8117513246216660074546) (lf 13892968591)) (node (lf 2007189) (lf 8855220865286147522584) (lf 2007189) (lf 2007189)) (node (lf 51133398294557) (lf 9150666030031676768320) (lf 51133398294557) (lf 51133398294557)) (node (lf 9335178535360133824700) (lf 118759201587208) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 12282159251) (lf 878304193596047406) (lf 115461338234962) (lf 12282159251)) (node (lf 11806492703664705568800) (lf 819740899725983772) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 1925227) (lf 129757338238984) (lf 1925227) (lf 1925227)) (node (lf 3408145) (lf 118756651352076) (lf 3408145) (lf 3408145))) (node (node (lf 121508719763613) (lf 117660831105108) (lf 1099008065946943596) (lf 121508719763613)) (node (lf 15772246155) (lf 927847081589604396) (lf 15772246155) (lf 15772246155)) (node (lf 17248952557) (lf 1004423674591936554) (lf 17248952557) (lf 17248952557)) (node (lf 3440961) (lf 945837291111645204) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1006739467) (lf 3252619) (lf 9002812842170206535722) (lf 1006739467)) (node (lf 164933992292394) (lf 9298023783451228373008) (lf 164933992292394) (lf 164933992292394)) (node (lf 135804250415303) (lf 1116992771199762486) (lf 135804250415303) (lf 135804250415303)) (node (lf 8389615723) (lf 1099000919389798492) (lf 8389615723) (lf 8389615723))) (node (node (lf 1543675923) (lf 1080971123154092056) (lf 134153036005432) (lf 1543675923)) (node (lf 66524816023607) (lf 864774696976515096) (lf 66524816023607) (lf 66524816023607)) (node (lf 23623073824) (lf 1080977167783460942) (lf 23623073824) (lf 23623073824)) (node (lf 2056415) (lf 108864268189704) (lf 2056415) (lf 2056415))) (node (node (lf 10330428900450345582600) (lf 878304194132918326) (lf 8707755023276515573828) (lf 10330428900450345582600)) (node (lf 11953940559313576148996) (lf 8043681221830785957916) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 15772246187) (lf 1062972117002059788) (lf 15772246187) (lf 15772246187)) (node (lf 3490077) (lf 76972793724940) (lf 3490077) (lf 3490077))) (node (node (lf 188431) (lf 684626311150501904) (lf 188431) (lf 188431)) (node (lf 1941645) (lf 1135020364117164076) (lf 1941645) (lf 1941645)) (node (lf 16846315731) (lf 12819333176) (lf 16846315731) (lf 16846315731)) (node (lf 3162443) (lf 882786897804951572) (lf 3162443) (lf 3162443)))) (node (node (node (lf 1155085) (lf 3408255) (lf 972885283060613162) (lf 1155085)) (node (lf 16174817455) (lf 9150566924451595370512) (lf 16174817455) (lf 16174817455)) (node (lf 119311374549144) (lf 9298086856935755857978) (lf 119311374549144) (lf 119311374549144)) (node (lf 16846250171) (lf 1098955282677071880) (lf 16846250171) (lf 16846250171))) (node (node (lf 7748434236364146507923) (lf 981891931620196380) (lf 1062960569982206008) (lf 7748434236364146507923)) (node (lf 103916399583387) (lf 1116976278525345816) (lf 103916399583387) (lf 103916399583387)) (node (lf 1925315) (lf 9298239994716249522262) (lf 1925315) (lf 1925315)) (node (lf 8657969217) (lf 1062958370958917640) (lf 8657969217) (lf 8657969217))) (node (node (lf 6107389979) (lf 1080971125435793466) (lf 8707854102468317904964) (lf 6107389979)) (node (lf 118211393151111) (lf 9150566931048665137180) (lf 118211393151111) (lf 118211393151111)) (node (lf 138554573168874) (lf 122610043224084) (lf 138554573168874) (lf 138554573168874)) (node (lf 3260715) (lf 9002893890470824935436) (lf 3260715) (lf 3260715))) (node (node (lf 1564815) (lf 7084252365015470014480) (lf 1564815) (lf 1564815)) (node (lf 1974479) (lf 8855256906177794457646) (lf 1974479) (lf 1974479)) (node (lf 13724936101522781798484) (lf 107764958855236) (lf 13724936101522781798484) (lf 13724936101522781798484)) (node (lf 3424597) (lf 1098997066267262996) (lf 3424597) (lf 3424597)))))) (node (node (node (node (node (lf 90117) (lf 3359067) (lf 93462246801446) (lf 90117)) (node (lf 2214830097) (lf 9297861653864642740240) (lf 2214830097) (lf 2214830097)) (node (lf 131955221397648) (lf 8043618181331607306286) (lf 131955221397648) (lf 131955221397648)) (node (lf 16980582645) (lf 14497079484) (lf 16980582645) (lf 16980582645))) (node (node (lf 24740152582149) (lf 107214597963811) (lf 1098971775352242218) (lf 24740152582149)) (node (lf 16174817425) (lf 702645107706527768) (lf 16174817425) (lf 16174817425)) (node (lf 1794139) (lf 9150666026733141884986) (lf 1794139) (lf 1794139)) (node (lf 68727732084829) (lf 882786895388639240) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 15944596496389) (lf 95662008287276) (lf 1098993765584617528) (lf 15944596496389)) (node (lf 7010609527555859234970) (lf 9298140881439586730008) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 7047258181) (lf 122605479125012) (lf 7047258181) (lf 7047258181)) (node (lf 17249018097) (lf 1062964968028782600) (lf 17249018097) (lf 17249018097))) (node (node (lf 12550627475) (lf 900827140743299136) (lf 972888583474593862) (lf 12550627475)) (node (lf 8486466154191170060422) (lf 819750793317302316) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7584210991) (lf 1098983322371915796) (lf 7584210991) (lf 7584210991)) (node (lf 3506477) (lf 118756651892748) (lf 3506477) (lf 3506477)))) (node (node (node (lf 4630585349) (lf 3260771) (lf 108864268189734) (lf 4630585349)) (node (lf 319523) (lf 7600842263873569800208) (lf 319523) (lf 319523)) (node (lf 1089988771729391762) (lf 9150512897748741242926) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 16577880247) (lf 1098986074036666436) (lf 16577880247) (lf 16577880247))) (node (node (lf 5301723147) (lf 878307490117713936) (lf 7305793456577180106802) (lf 5301723147)) (node (lf 16308920467) (lf 963853888912719896) (lf 16308920467) (lf 16308920467)) (node (lf 138003407790235) (lf 963875879145603136) (lf 138003407790235) (lf 138003407790235)) (node (lf 141304224653533) (lf 93462246801416) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 1677910023) (lf 117660831105068) (lf 107764756840516) (lf 1677910023)) (node (lf 532543) (lf 6715398554930970476572) (lf 532543) (lf 532543)) (node (lf 62129454243913) (lf 12819333128) (lf 62129454243913) (lf 62129454243913)) (node (lf 3211529) (lf 7453151215494289850380) (lf 3211529) (lf 3211529))) (node (node (lf 10478164980977407000588) (lf 1117002666804314147) (lf 118761349513298) (lf 10478164980977407000588)) (node (lf 1663051) (lf 1080963973643681836) (lf 1663051) (lf 1663051)) (node (lf 8855513644349823500462) (lf 122610311200806) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3211577) (lf 846770198366470164) (lf 3211577) (lf 3211577)))) (node (node (node (lf 40133315338247) (lf 3375473) (lf 1098993765584617510) (lf 40133315338247)) (node (lf 102816082649227) (lf 837748701165731856) (lf 102816082649227) (lf 102816082649227)) (node (lf 12544308438262509764628) (lf 8043645207327418089526) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 13872528070710125199416) (lf 1098993765584617535) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 10035172900632860393480) (lf 783709902542848024) (lf 1062947375842918450) (lf 10035172900632860393480)) (node (lf 65424767508519) (lf 7600878297068635340824) (lf 65424767508519) (lf 65424767508519)) (node (lf 68725718556701) (lf 981894675970031688) (lf 68725718556701) (lf 68725718556701)) (node (lf 1007735) (lf 12616925192) (lf 1007735) (lf 1007735))) (node (node (lf 7896026202252887867526) (lf 95663149309998) (lf 134154915643508) (lf 7896026202252887867526)) (node (lf 565315) (lf 837755298235498524) (lf 565315) (lf 565315)) (node (lf 7449960523) (lf 1004400582834143244) (lf 7449960523) (lf 7449960523)) (node (lf 3178773) (lf 801717703244398604) (lf 3178773) (lf 3178773))) (node (node (lf 6936696433977169445004) (lf 981902379597906006) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 1941707) (lf 1116998268757737516) (lf 1941707) (lf 1941707)) (node (lf 7852679251) (lf 105015978377266) (lf 7852679251) (lf 7852679251)) (node (lf 3178821) (lf 1098959680723943444) (lf 3178821) (lf 3178821)))) (node (node (node (lf 5033385995) (lf 3539321) (lf 990885382684344362) (lf 5033385995)) (node (lf 11142328850567594852390) (lf 927820693713305616) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 135804116066455) (lf 9298239977124063477814) (lf 135804116066455) (lf 135804116066455)) (node (lf 8255266907) (lf 666609712007053320) (lf 8255266907) (lf 8255266907))) (node (node (lf 3422773267) (lf 107212853051420) (lf 990899676335603768) (lf 3422773267)) (node (lf 1405189058262908952) (lf 9298023787849274884120) (lf 1405189058262908952) (lf 1405189058262908952)) (node (lf 876645) (lf 9298276019115222040654) (lf 876645) (lf 876645)) (node (lf 1958079) (lf 12617318408) (lf 1958079) (lf 1958079))) (node (node (lf 972865490711134356) (lf 963877534855512118) (lf 9002920942854914785348) (lf 972865490711134356)) (node (lf 47834058006599) (lf 7896134290838605381660) (lf 47834058006599) (lf 47834058006599)) (node (lf 68726792478765) (lf 1004400583371014164) (lf 68726792478765) (lf 68726792478765)) (node (lf 3473695) (lf 945859285236727820) (lf 3473695) (lf 3473695))) (node (node (lf 1319063) (lf 7379382255796850196496) (lf 1319063) (lf 1319063)) (node (lf 61028197556295) (lf 138546787287084) (lf 61028197556295) (lf 61028197556295)) (node (lf 68727597867123) (lf 122609640030264) (lf 68727597867123) (lf 68727597867123)) (node (lf 3342667) (lf 9002902902068126203924) (lf 3342667) (lf 3342667))))) (node (node (node (node (lf 155655) (lf 3244381) (lf 97860293378086) (lf 155655)) (node (lf 4362346521) (lf 864770297587662864) (lf 4362346521) (lf 4362346521)) (node (lf 63228026200147) (lf 7379562416274619760686) (lf 63228026200147) (lf 63228026200147)) (node (lf 8121147495) (lf 14966816872) (lf 8121147495) (lf 8121147495))) (node (node (lf 9887652990688889487364) (lf 117660831105059) (lf 945853783786061874) (lf 9887652990688889487364)) (node (lf 63225878470707) (lf 702645110390882328) (lf 63225878470707) (lf 63225878470707)) (node (lf 51133398212635) (lf 900825484228100160) (lf 51133398212635) (lf 51133398212635)) (node (lf 114852675792889672658419804) (lf 118757188075528) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 83418980732527781374738436) (lf 102259078152236) (lf 134154915053624) (lf 83418980732527781374738436)) (node (lf 9224227823600260169882) (lf 783712100156801052) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1892455) (lf 14966128703) (lf 1892455) (lf 1892455)) (node (lf 3162371) (lf 129756868476936) (lf 3162371) (lf 3162371))) (node (node (lf 14698373275) (lf 107215269298240) (lf 118760544206918) (lf 14698373275)) (node (lf 40136939708425) (lf 927837185984806956) (lf 40136939708425) (lf 40136939708425)) (node (lf 7449927727) (lf 122607492284454) (lf 7449927727) (lf 7449927727)) (node (lf 3506479) (lf 1098955282677825548) (lf 3506479) (lf 3506479)))) (node (node (node (lf 1105927) (lf 3211625) (lf 12617318438) (lf 1105927)) (node (lf 10846928735012479320070) (lf 9297942718657935556624) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 64327672045651) (lf 1080959575597416494) (lf 64327672045651) (lf 64327672045651)) (node (lf 9150697582724241866934) (lf 122610043633734) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 9731956875) (lf 963877532305375248) (lf 882803390479368242) (lf 9731956875)) (node (lf 16443220147) (lf 1134990677302935576) (lf 16443220147) (lf 16443220147)) (node (lf 9224371956933029609626) (lf 1135012667535818816) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 139104664527037) (lf 118758664650760) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 5838659603) (lf 131948912074796) (lf 945864786016092230) (lf 5838659603)) (node (lf 1581247) (lf 7600842270470639566876) (lf 1581247) (lf 1581247)) (node (lf 66528037642313) (lf 122609103093768) (lf 66528037642313) (lf 66528037642313)) (node (lf 3178765) (lf 666609717644263436) (lf 3178765) (lf 3178765))) (node (node (lf 103914386186381) (lf 113262784577614) (lf 9003002015344788996178) (lf 103914386186381)) (node (lf 12175328513094792527882) (lf 900822184887795756) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 13577380161132323242088) (lf 134153237332006) (lf 13577380161132323242088) (lf 13577380161132323242088)) (node (lf 3391803) (lf 7748434233061047418900) (lf 3391803) (lf 3391803)))) (node (node (node (lf 9739988966106397196292) (lf 3506545) (lf 1062970465587003430) (lf 9739988966106397196292)) (node (lf 102266259726474) (lf 7379562399781945344016) (lf 102266259726474) (lf 102266259726474)) (node (lf 1540295949585891398) (lf 8855337975369133785142) (lf 1540295949585891398) (lf 1540295949585891398)) (node (lf 140754200477940) (lf 14497079400) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 1224996691971768328) (lf 878307490654584856) (lf 108864268189752) (lf 1224996691971768328)) (node (lf 93696104730989123407757334) (lf 9297978751853001097240) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 139103053766813) (lf 8855401035659521736776) (lf 139103053766813) (lf 139103053766813)) (node (lf 2105595) (lf 115454224302088) (lf 2105595) (lf 2105595))) (node (node (lf 31337759301641) (lf 1080959575597105187) (lf 129754989428840) (lf 31337759301641)) (node (lf 1614019) (lf 864776895999770652) (lf 1614019) (lf 1614019)) (node (lf 16846266603) (lf 1004410478438940684) (lf 16846266603) (lf 16846266603)) (node (lf 3326229) (lf 103363488710668) (lf 3326229) (lf 3326229))) (node (node (lf 8117414155484147122316) (lf 1080983770423492698) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 14832722061) (lf 1080973869248479276) (lf 14832722061) (lf 14832722061)) (node (lf 7718199347) (lf 118760075051058) (lf 7718199347) (lf 7718199347)) (node (lf 3293509) (lf 1062952876085444628) (lf 3293509) (lf 3293509)))) (node (node (node (lf 11476770955) (lf 3375485) (lf 882808892466692138) (lf 11476770955)) (node (lf 11745452175) (lf 981863889644453904) (lf 11745452175) (lf 11745452175)) (node (lf 9076798002144061472918) (lf 8043645209526441345082) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16980599027) (lf 882782497342062600) (lf 16980599027) (lf 16980599027))) (node (node (lf 10403094675) (lf 864776894657355804) (lf 118760543928376) (lf 10403094675)) (node (lf 67623924883483) (lf 9298059816646293913624) (lf 67623924883483) (lf 67623924883483)) (node (lf 942187) (lf 1080983764853276756) (lf 942187) (lf 942187)) (node (lf 8658067569) (lf 118760409694216) (lf 8658067569) (lf 8658067569))) (node (node (lf 1269787) (lf 1135014320695902262) (lf 8707809066472044118084) (lf 1269787)) (node (lf 118211393167559) (lf 981870486714220572) (lf 118211393167559) (lf 118211393167559)) (node (lf 13429788193594314408036) (lf 105015978131476) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3211559) (lf 1062952875548573708) (lf 3211559) (lf 3211559))) (node (node (lf 1269911) (lf 8043465042451602014224) (lf 1269911) (lf 1269911)) (node (lf 1504262753983479822) (lf 1135026961187029036) (lf 1504262753983479822) (lf 1504262753983479822)) (node (lf 68727597867093) (lf 122610311200824) (lf 68727597867093) (lf 68727597867093)) (node (lf 3490127) (lf 972892978165727252) (lf 3490127) (lf 3490127))))) (node (node (node (node (lf 1204359) (lf 3440993) (lf 107756703383590) (lf 1204359)) (node (lf 532513) (lf 981863889644126224) (lf 532513) (lf 532513)) (node (lf 63228026183699) (lf 9150449847353957941294) (lf 63228026183699) (lf 63228026183699)) (node (lf 7986896951) (lf 1004413780731969604) (lf 7986896951) (lf 7986896951))) (node (node (lf 10537279629) (lf 878287698908119056) (lf 1062947375842525234) (lf 10537279629)) (node (lf 11289920813158002606098) (lf 9297861658262689251352) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 12765696388745191374922) (lf 9150485886046581620800) (lf 12765696388745191374922) (lf 12765696388745191374922)) (node (lf 14020102025498824900700) (lf 1098959680723648520) (lf 14020102025498824900700) (lf 14020102025498824900700))) (node (node (lf 10182981046451145187332) (lf 107215269134380) (lf 129749620686904) (lf 10182981046451145187332)) (node (lf 12685107357) (lf 900805692213264412) (lf 12685107357) (lf 12685107357)) (node (lf 7047274535) (lf 122605478772744) (lf 7047274535) (lf 7047274535)) (node (lf 3227907) (lf 1098999263142838280) (lf 3227907) (lf 3227907))) (node (node (lf 51129237069837) (lf 1116999922857476160) (lf 9003002008747719229510) (lf 51129237069837)) (node (lf 1477220814650114056) (lf 1080959575597105196) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 16175194343) (lf 107764957872166) (lf 16175194343) (lf 16175194343)) (node (lf 3277107) (lf 103364025434132) (lf 3277107) (lf 3277107)))) (node (node (node (lf 4764803079) (lf 3342697) (lf 909834881834975270) (lf 4764803079)) (node (lf 1400875) (lf 7600878292670588829712) (lf 1400875) (lf 1400875)) (node (lf 64327135158293) (lf 9298140893534214635566) (lf 64327135158293) (lf 64327135158293)) (node (lf 70926621122665) (lf 122610043666506) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 13892706443) (lf 1134986279256350736) (lf 891810589734125618) (lf 13892706443)) (node (lf 1548437) (lf 7600842268271616311320) (lf 1548437) (lf 1548437)) (node (lf 8389369947) (lf 8855419045659984740416) (lf 8389369947) (lf 8389369947)) (node (lf 9445872513900345131196) (lf 882803388063301640) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 10268893319) (lf 138546787147820) (lf 1098987173346967622) (lf 10268893319)) (node (lf 1581121) (lf 9297942725255005323292) (lf 1581121) (lf 1581121)) (node (lf 13282196222757368004680) (lf 122610311200776) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3293453) (lf 76969572352012) (lf 3293453) (lf 3293453))) (node (node (lf 121506840682645) (lf 1117005970372755534) (lf 1098999269853921372) (lf 121506840682645)) (node (lf 13893197963) (lf 1116994970222805036) (lf 13893197963) (lf 13893197963)) (node (lf 1657395039200706664) (lf 1004411579963850794) (lf 1657395039200706664) (lf 1657395039200706664)) (node (lf 3350935) (lf 103364025581588) (lf 3350935) (lf 3350935)))) (node (node (node (lf 9740205143287027277830) (lf 3277173) (lf 1099008059235991590) (lf 9740205143287027277830)) (node (lf 1053944579064422538) (lf 8043645186436697161744) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 119311441748167) (lf 9298086854736732602422) (lf 119311441748167) (lf 119311441748167)) (node (lf 140754200461528) (lf 134155385634932) (lf 140754200461528) (lf 140754200461528))) (node (node (lf 1187981) (lf 107212584943640) (lf 120958896275512) (lf 1187981)) (node (lf 1107989974220161174) (lf 9150422813661565763608) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1827031) (lf 9298276015816687157320) (lf 1827031) (lf 1827031)) (node (lf 2105535) (lf 129749620293640) (lf 2105535) (lf 2105535))) (node (node (lf 10330428900450345598996) (lf 1116988373153112110) (lf 7748524331441874059332) (lf 10330428900450345598996)) (node (lf 1613893) (lf 9150449837458353291292) (lf 1613893) (lf 1613893)) (node (lf 16040943787) (lf 122610043158540) (lf 16040943787) (lf 16040943787)) (node (lf 3522841) (lf 945832893065134092) (lf 3522841) (lf 3522841))) (node (node (lf 270351) (lf 1135039060579942512) (lf 270351) (lf 270351)) (node (lf 1613965) (lf 981897974504865836) (lf 1613965) (lf 1613965)) (node (lf 16443662515) (lf 1062972119552196658) (lf 16443662515) (lf 16443662515)) (node (lf 3293511) (lf 7748515297854340235284) (lf 3293511) (lf 3293511)))) (node (node (node (lf 13624369291) (lf 3539325) (lf 103365502369834) (lf 13624369291)) (node (lf 1581231) (lf 8855401004873196158992) (lf 1581231) (lf 1581231)) (node (lf 136903762043033) (lf 900822185693216826) (lf 136903762043033) (lf 136903762043033)) (node (lf 16846315739) (lf 990868890009567240) (lf 16846315739) (lf 16846315739))) (node (node (lf 12013756563) (lf 927848736091652124) (lf 1098987168514752568) (lf 12013756563)) (node (lf 11585104751532957843482) (lf 9298086838244058185752) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 1990887) (lf 1135039055815114836) (lf 1990887) (lf 1990887)) (node (lf 1056889) (lf 1098986069003108360) (lf 1056889) (lf 1056889))) (node (node (lf 6107144219) (lf 107214866645050) (lf 1062968272469459012) (lf 6107144219)) (node (lf 118210990497927) (lf 8043744272225569259548) (lf 118210990497927) (lf 118210990497927)) (node (lf 13429788193594314358828) (lf 1004413777510744084) (lf 13429788193594314358828) (lf 13429788193594314358828)) (node (lf 3326247) (lf 972885281047347212) (lf 3326247) (lf 3326247))) (node (node (lf 1237135) (lf 702640709660016656) (lf 1237135) (lf 1237135)) (node (lf 13893165199) (lf 7084369475098456277038) (lf 13893165199) (lf 13893165199)) (node (lf 13724936103172250681444) (lf 129757338239032) (lf 13724936103172250681444) (lf 13724936103172250681444)) (node (lf 3277139) (lf 990910675210174484) (lf 3277139) (lf 3277139))))) (node (node (node (node (lf 1597587) (lf 3539297) (lf 6979780646) (lf 1597587)) (node (lf 10805780625) (lf 6715398548333900709904) (lf 10805780625) (lf 10805780625)) (node (lf 120410953375891) (lf 8855337970971087274030) (lf 120410953375891) (lf 120410953375891)) (node (lf 16712130791) (lf 1004423676336767044) (lf 16712130791) (lf 16712130791))) (node (node (lf 1140973575) (lf 878301992559493136) (lf 118759873724466) (lf 1140973575)) (node (lf 12282388627) (lf 864774695634173976) (lf 12282388627) (lf 12282388627)) (node (lf 121510733439179) (lf 8043708263219759530048) (lf 121510733439179) (lf 121510733439179)) (node (lf 139105067180221) (lf 14495825928) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 10537345173) (lf 113254932701228) (lf 909834889485434948) (lf 10537345173)) (node (lf 16980123837) (lf 981870486713892892) (lf 16980123837) (lf 16980123837)) (node (lf 16040911047) (lf 122607492284424) (lf 16040911047) (lf 16040911047)) (node (lf 3318163) (lf 666609713215078412) (lf 3318163) (lf 3318163))) (node (node (lf 10477894764999764770828) (lf 981894683016511560) (lf 118760812642378) (lf 10477894764999764770828)) (node (lf 119310502125765) (lf 900819985864507436) (lf 119310502125765) (lf 119310502125765)) (node (lf 16040943791) (lf 122609103093798) (lf 16040943791) (lf 16040943791)) (node (lf 3424567) (lf 81370840088596) (lf 3424567) (lf 3424567)))) (node (node (node (lf 13355835527) (lf 3309933) (lf 1062957271447273510) (lf 13355835527)) (node (lf 32438747488267) (lf 9150404794865009737744) (lf 32438747488267) (lf 32438747488267)) (node (lf 64327135043605) (lf 7084387493895012302902) (lf 64327135043605) (lf 64327135043605)) (node (lf 13872528070710259515496) (lf 122610043732050) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 1187857) (lf 83565836787736) (lf 945853785262669874) (lf 1187857)) (node (lf 134153036513428) (lf 9150368770466037219352) (lf 134153036513428) (lf 134153036513428)) (node (lf 68725718605853) (lf 9298239982621621616704) (lf 68725718605853) (lf 68725718605853)) (node (lf 9445872510601273245884) (lf 990889780730806280) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 14429642899) (lf 878307492130979886) (lf 1098993770416734290) (lf 14429642899)) (node (lf 12953559201) (lf 8855256896282189807644) (lf 12953559201) (lf 12953559201)) (node (lf 7449976939) (lf 134153237331976) (lf 7449976939) (lf 7449976939)) (node (lf 3440913) (lf 76972793577484) (lf 3440913) (lf 3440913))) (node (node (lf 103914386137229) (lf 119859854393428) (lf 1062970465587101788) (lf 103914386137229)) (node (lf 129207314800843) (lf 105558753935404) (lf 129207314800843) (lf 129207314800843)) (node (lf 1974509) (lf 122606955855914) (lf 1974509) (lf 1974509)) (node (lf 3473729) (lf 118757188370452) (lf 3473729) (lf 3473729)))) (node (node (node (lf 2885787659) (lf 3375481) (lf 103365501976618) (lf 2885787659)) (node (lf 164933992292364) (lf 900799095949033488) (lf 164933992292364) (lf 164933992292364)) (node (lf 119311441649815) (lf 1135007169977679926) (lf 119311441649815) (lf 119311441649815)) (node (lf 8389615707) (lf 129757338239080) (lf 8389615707) (lf 8389615707))) (node (node (lf 1812111379) (lf 1116999920173121560) (lf 891820483057057848) (lf 1812111379)) (node (lf 66524279136281) (lf 7896071238244798824472) (lf 66524279136281) (lf 66524279136281)) (node (lf 193522637176864) (lf 1117005965339295822) (lf 193522637176864) (lf 193522637176864)) (node (lf 2023663) (lf 111063291478024) (lf 2023663) (lf 2023663))) (node (node (lf 119307280507029) (lf 878307492667850806) (lf 9002902928456405270596) (lf 119307280507029)) (node (lf 97926681115941660810297348) (lf 8855337961075482624028) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 9224444023324234301610) (lf 1099000914021089292) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3522845) (lf 1062926485121597452) (lf 3522845) (lf 3522845))) (node (node (lf 516119) (lf 6420151563962208682000) (lf 516119) (lf 516119)) (node (lf 15906611397) (lf 117653516222508) (lf 15906611397) (lf 15906611397)) (node (lf 16846315699) (lf 14966816824) (lf 16846315699) (lf 16846315699)) (node (lf 3195211) (lf 8707745989688981749780) (lf 3195211) (lf 3195211)))) (node (node (node (lf 15944059559947) (lf 3473791) (lf 882798992432857130) (lf 15944059559947)) (node (lf 16174669969) (lf 9298140877041540218896) (lf 16174669969) (lf 16174669969)) (node (lf 136354006220952) (lf 981886979388637242) (lf 136354006220952) (lf 136354006220952)) (node (lf 16846119099) (lf 81366410756104) (lf 16846119099) (lf 16846119099))) (node (node (lf 1220629) (lf 1080971123422527516) (lf 1098989367538040888) (lf 1220629)) (node (lf 138001394393259) (lf 1134990677303263256) (lf 138001394393259) (lf 138001394393259)) (node (lf 1990851) (lf 9150666044325327929434) (lf 1990851) (lf 1990851)) (node (lf 1056833) (lf 1098987168514752520) (lf 1056833) (lf 1056833))) (node (node (lf 10537361555) (lf 1116999922454822970) (lf 9003002007648207601732) (lf 10537361555)) (node (lf 127008023044231) (lf 9298140883638609985564) (lf 127008023044231) (lf 127008023044231)) (node (lf 1957999) (lf 1004423673115541524) (lf 1957999) (lf 1957999)) (node (lf 3309867) (lf 891789699013197836) (lf 3309867) (lf 3309867))) (node (node (lf 1826959) (lf 7600761199080276983824) (lf 1826959) (lf 1826959)) (node (lf 1695889) (lf 9150404811357684154414) (lf 1695889) (lf 1695889)) (node (lf 13724936103172250566740) (lf 122608701374532) (lf 13724936103172250566740) (lf 13724936103172250566740)) (node (lf 3359063) (lf 990873288862040084) (lf 3359063) (lf 3359063)))))) (node (node (node (node (node (lf 155653) (lf 3391835) (lf 103365501861926) (lf 155653)) (node (lf 4362346525) (lf 783705503087034384) (lf 4362346525) (lf 4362346525)) (node (lf 1728595) (lf 8855274920576303972398) (lf 1728595) (lf 1728595)) (node (lf 138555110105330) (lf 122610311987292) (lf 138555110105330) (lf 138555110105330))) (node (node (lf 24740957921293) (lf 107214866432035) (lf 103366038847538) (lf 24740957921293)) (node (lf 131954281660560) (lf 6420169582758764707864) (lf 131954281660560) (lf 131954281660560)) (node (lf 51133398278219) (lf 9298239979323086733370) (lf 51133398278219) (lf 51133398278219)) (node (lf 68727732019293) (lf 891794094777597960) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 46731190542357) (lf 107214061027372) (lf 120960775323704) (lf 46731190542357)) (node (lf 9224227824150620029098) (lf 9150666008041444212760) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 7852630117) (lf 122609103093823) (lf 7852630117) (lf 7852630117)) (node (lf 17249018049) (lf 1098993765584617480) (lf 17249018049) (lf 17249018049))) (node (node (lf 14698111123) (lf 927847081589604387) (lf 972892981521170502) (lf 14698111123)) (node (lf 8486466157489704943750) (lf 837765192095219756) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7449960527) (lf 1099000914557960212) (lf 7449960527) (lf 7449960527)) (node (lf 3359023) (lf 1098997065730392076) (lf 3359023) (lf 3359023)))) (node (node (node (lf 1409392645) (lf 3309923) (lf 115461338054694) (lf 1409392645)) (node (lf 352291) (lf 783705505637187600) (lf 352291) (lf 352291)) (node (lf 1089990970752647314) (lf 9298086850338686091310) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 16577781975) (lf 1099000917779185732) (lf 16577781975) (lf 16577781975))) (node (node (lf 3154239495) (lf 900827137522073616) (lf 7453367409167124955186) (lf 3154239495)) (node (lf 1089973376620322962) (lf 981868287690637336) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 9224371956933029675210) (lf 981890277923520576) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 141304224653501) (lf 103365501861896) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 3691192343) (lf 119852807774252) (lf 1062957276816310340) (lf 3691192343)) (node (lf 516155) (lf 6862972507520915324956) (lf 516155) (lf 516155)) (node (lf 66527500755017) (lf 107764957872136) (lf 66527500755017) (lf 66527500755017)) (node (lf 3260681) (lf 7748299120674179547148) (lf 3260681) (lf 3260681))) (node (node (lf 10478164982626875768844) (lf 1117002666804314179) (lf 1062968273408983122) (lf 10478164982626875768844)) (node (lf 58829979639883) (lf 1116992771199516716) (lf 58829979639883) (lf 58829979639883)) (node (lf 1974385) (lf 12818645030) (lf 1974385) (lf 1974385)) (node (lf 3277113) (lf 7231889370199221420052) (lf 3277113) (lf 3277113)))) (node (node (node (lf 13745036271621) (lf 3408241) (lf 120960775323686) (lf 13745036271621)) (node (lf 129205167055019) (lf 8855274904083629555728) (lf 129205167055019) (lf 129205167055019)) (node (lf 1761367) (lf 8855301946572114755638) (lf 1761367) (lf 1761367)) (node (lf 136905775554777) (lf 1098993770618060882) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 1224988445433233416) (lf 878297595049787416) (lf 1098976173398753330) (lf 1224988445433233416)) (node (lf 30239992635415) (lf 819738700702728216) (lf 30239992635415) (lf 30239992635415)) (node (lf 12839492372788973043740) (lf 1080973869248577608) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 1007727) (lf 107756703383560) (lf 1007727) (lf 1007727))) (node (node (lf 1253401) (lf 107214061338670) (lf 120958896373852) (lf 1253401)) (node (lf 581699) (lf 8855274910680699322396) (lf 581699) (lf 581699)) (node (lf 8255266891) (lf 76970042261516) (lf 8255266891) (lf 8255266891)) (node (lf 3195157) (lf 7231925394598193938444) (lf 3195157) (lf 3195157))) (node (node (lf 8117288054694580748428) (lf 1080981571400237142) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1663117) (lf 1135012667535654956) (lf 1663117) (lf 1663117)) (node (lf 7852679219) (lf 122608164421682) (lf 7852679219) (lf 7852679219)) (node (lf 3195205) (lf 882808890990297108) (lf 3195205) (lf 3195205)))) (node (node (node (lf 5033517067) (lf 3187075) (lf 93465468141610) (lf 5033517067)) (node (lf 11142328850567594852366) (lf 8855364976076177129488) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 9076798002144061571270) (lf 9298276005921082507318) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 8255266875) (lf 801717702841434120) (lf 8255266875) (lf 8255266875))) (node (node (lf 5570256915) (lf 878297595318222876) (lf 107759119401016) (lf 5570256915)) (node (lf 1405189058732695576) (lf 900803493995544600) (lf 1405189058732695576) (lf 1405189058732695576)) (node (lf 942181) (lf 981902372551442516) (lf 942181) (lf 942181)) (node (lf 9445859000902036996286) (lf 129754989428744) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 118757524684948) (lf 981891933365026870) (lf 972892981386952772) (lf 118757524684948)) (node (lf 56630687948871) (lf 8855364982673246896156) (lf 56630687948871) (lf 56630687948871)) (node (lf 68727060930661) (lf 81368088772628) (lf 68727060930661) (lf 68727060930661)) (node (lf 3490079) (lf 118759873413132) (lf 3490079) (lf 3490079))) (node (node (lf 1319055) (lf 7600743184681767469072) (lf 1319055) (lf 1319055)) (node (lf 43435743043599) (lf 1080981565829988396) (lf 43435743043599) (lf 43435743043599)) (node (lf 66528306159701) (lf 14496030776) (lf 66528306159701) (lf 66528306159701)) (node (lf 3359055) (lf 972888580119150612) (lf 3359055) (lf 3359055))))) (node (node (node (node (lf 155659) (lf 3318163) (lf 882803388063301670) (lf 155659)) (node (lf 270361) (lf 900799095143497744) (lf 270361) (lf 270361)) (node (lf 63227623530515) (lf 7600923345159537033262) (lf 63227623530515) (lf 63227623530515)) (node (lf 8121147479) (lf 129757338894444) (lf 8121147479) (lf 8121147479))) (node (node (lf 9887652997285959254020) (lf 119859854393379) (lf 118759201636402) (lf 9887652997285959254020)) (node (lf 63225878437907) (lf 8043483061248158040088) (lf 63225878437907) (lf 63225878437907)) (node (lf 67626072694859) (lf 7896107289032050409536) (lf 67626072694859) (lf 67626072694859)) (node (lf 14020102025499227619436) (lf 990873288056143880) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 10182981046451145187346) (lf 107214866432044) (lf 120953259130936) (lf 10182981046451145187346)) (node (lf 12953559227) (lf 819740897712635932) (lf 12953559227) (lf 12953559227)) (node (lf 7449944167) (lf 105012755791880) (lf 7449944167) (lf 7449944167)) (node (lf 3187075) (lf 134154915053576) (lf 3187075) (lf 3187075))) (node (node (lf 8043618171440365453450) (lf 963877535526600768) (lf 1062968272603676742) (lf 8043618171440365453450)) (node (lf 57729259986953) (lf 95663149137964) (lf 57729259986953) (lf 57729259986953)) (node (lf 7449731119) (lf 12818251814) (lf 7449731119) (lf 7449731119)) (node (lf 3522863) (lf 9003074034455920082956) (lf 3522863) (lf 3522863)))) (node (node (node (lf 1006706695) (lf 3228009) (lf 129754989428774) (lf 1006706695)) (node (lf 10847144912193109418018) (lf 6863008529720864587792) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 51132995624981) (lf 1116988373153251374) (lf 51132995624981) (lf 51132995624981)) (node (lf 2039929) (lf 122608834904134) (lf 2039929) (lf 2039929))) (node (node (lf 9731956871) (lf 981891930814890000) (lf 8707746006181656166450) (lf 9731956871)) (node (lf 1466517) (lf 6715398552731947221016) (lf 1466517) (lf 1466517)) (node (lf 9224371956382669815962) (lf 8043744292016778559552) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 139104664395965) (lf 93465468026888) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 5838659591) (lf 131954482479148) (lf 118760544895046) (lf 5838659591)) (node (lf 1564859) (lf 783712102706954268) (lf 1564859) (lf 1564859)) (node (lf 108807751488355205487820872) (lf 122609640030216) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3195149) (lf 8707529812508821061644) (lf 3195149) (lf 3195149))) (node (node (lf 121506572230797) (lf 963883583041880142) (lf 1062964968028962898) (lf 121506572230797)) (node (lf 12175328519691862294538) (lf 102260219002924) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 1657386792662171752) (lf 134155384815654) (lf 1657386792662171752) (lf 1657386792662171752)) (node (lf 3440955) (lf 8117369114535909539860) (lf 3440955) (lf 3440955)))) (node (node (node (lf 79791760533807327459983364) (lf 3539313) (lf 1098999263142838310) (lf 79791760533807327459983364)) (node (lf 128655344124075) (lf 7600923328666862616592) (lf 128655344124075) (lf 128655344124075)) (node (lf 1540278906820018198) (lf 9150485880549023481910) (lf 1540278906820018198) (lf 1540278906820018198)) (node (lf 1153058410315284696) (lf 14967046248) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 9731956877) (lf 900827138058944536) (lf 111063291478072) (lf 9731956877)) (node (lf 93696104730988573316399126) (lf 7084387477402337886232) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 16980353181) (lf 9150566955237920948296) (lf 16980353181) (lf 16980353181)) (node (lf 2105591) (lf 14495973384) (lf 2105591) (lf 2105591))) (node (node (lf 18143619751945) (lf 1080959575597277230) (lf 134153036005480) (lf 18143619751945)) (node (lf 1630403) (lf 7896071240443822080028) (lf 1630403) (lf 1630403)) (node (lf 15906726091) (lf 1004411577950584844) (lf 15906726091) (lf 15906726091)) (node (lf 3424537) (lf 882782497342423052) (lf 3424537) (lf 3424537))) (node (node (lf 8117414157133615890572) (lf 1117012567442522202) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 15906463885) (lf 1117002666804314156) (lf 15906463885) (lf 15906463885)) (node (lf 16577896691) (lf 1004423675128807474) (lf 16577896691) (lf 16577896691)) (node (lf 3342661) (lf 1098981673104474132) (lf 3342661) (lf 3342661)))) (node (node (node (lf 13624254603) (lf 3391869) (lf 909830490230964266) (lf 13624254603)) (node (lf 16040452267) (lf 1080943082922999824) (lf 16040452267) (lf 16040452267)) (node (lf 9076798001593970114710) (lf 8855301948771138011194) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16980599019) (lf 891789696731021320) (lf 16980599019) (lf 16980599019))) (node (node (lf 14161191059) (lf 864776894858919964) (lf 990900775847247928) (lf 14161191059)) (node (lf 11584834533905444192282) (lf 927825091759816728) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 876579) (lf 1117012562409111636) (lf 876579) (lf 876579)) (node (lf 1056893) (lf 990899676335603720) (lf 1056893) (lf 1056893))) (node (node (lf 1946378259) (lf 878307492936286266) (lf 9002956971651933814852) (lf 1946378259)) (node (lf 127007486189767) (lf 1080949679992766492) (lf 127007486189767) (lf 127007486189767)) (node (lf 13429734148749317144620) (lf 122608164175892) (lf 13429734148749317144620) (lf 13429734148749317144620)) (node (lf 3227943) (lf 1098981672567603212) (lf 3227943) (lf 3227943))) (node (node (lf 1269903) (lf 8855121781696298680336) (lf 1269903) (lf 1269903)) (node (lf 1504262753983447054) (lf 1117024657037197356) (lf 1504262753983447054) (lf 1504262753983447054)) (node (lf 66528306045013) (lf 6979838008) (lf 66528306045013) (lf 66528306045013)) (node (lf 3539279) (lf 8117513229723985657876) (lf 3539279) (lf 3539279))))) (node (node (node (node (lf 1597575) (lf 3473761) (lf 108856349229094) (lf 1597575)) (node (lf 10805813401) (lf 1080943082922672144) (lf 10805813401) (lf 10805813401)) (node (lf 102158438002440724053245970) (lf 9298023799943902789678) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 7986798647) (lf 1004418178778546244) (lf 7986798647) (lf 7986798647))) (node (node (lf 85771571798154) (lf 79169333854224) (lf 1098976173398360114) (lf 85771571798154)) (node (lf 11289920815357025861650) (lf 783709901133545496) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 12765561280206010400794) (lf 9298059838636526469184) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 139105067245805) (lf 3758407688) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 86321931657363) (lf 109955994976291) (lf 134148204068920) (lf 86321931657363)) (node (lf 16980091067) (lf 927827290380140572) (lf 16980091067) (lf 16980091067)) (node (lf 7449927751) (lf 12818104328) (lf 7449927751) (lf 7449927751)) (node (lf 3260675) (lf 129749620686856) (lf 3260675) (lf 3260675))) (node (node (lf 18143888187405) (lf 1135014321366990912) (lf 1062958370959196230) (lf 18143888187405)) (node (lf 1477237857281687560) (lf 1116988373152940076) (lf 1477237857281687560) (lf 1477237857281687560)) (node (lf 16175194319) (lf 122608700391462) (lf 16175194319) (lf 16175194319)) (node (lf 3309875) (lf 882786895388786708) (lf 3309875) (lf 3309875)))) (node (node (node (lf 2617368583) (lf 3178861) (lf 945863679390810150) (lf 2617368583)) (node (lf 32438747504683) (lf 819734302656217104) (lf 32438747504683) (lf 32438747504683)) (node (lf 64327672045637) (lf 9150666020136072118318) (lf 64327672045637) (lf 64327672045637)) (node (lf 70926621122617) (lf 1004423676739420234) (lf 70926621122617) (lf 70926621122617))) (node (node (lf 11745222791) (lf 1134986279256612880) (lf 909824988243640370) (lf 11745222791)) (node (lf 2007229) (lf 783709903683698712) (lf 2007229) (lf 2007229)) (node (lf 6241869853) (lf 9150566950839874437184) (lf 6241869853) (lf 6241869853)) (node (lf 9445872513900345000124) (lf 891810587452260360) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 12282175639) (lf 138551552344108) (lf 111063291723850) (lf 12282175639)) (node (lf 11806492703664705568800) (lf 7084369465202851627036) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 13282196226605860044872) (lf 12818645000) (lf 13282196226605860044872) (lf 13282196226605860044872)) (node (lf 3326221) (lf 103363488563212) (lf 3326221) (lf 3326221))) (node (node (lf 103914654638221) (lf 1135020368882270286) (lf 129756868477032) (lf 103914654638221)) (node (lf 15772377291) (lf 1135009369000722476) (lf 15772377291) (lf 15772377291)) (node (lf 16175194349) (lf 1004413778987139114) (lf 16175194349) (lf 16175194349)) (node (lf 3375425) (lf 882786895388934164) (lf 3375425) (lf 3375425)))) (node (node (node (lf 9740205143287027277828) (lf 3309941) (lf 801734195918815274) (lf 9740205143287027277828)) (node (lf 59926403964941) (lf 8855301925681393827856) (lf 59926403964941) (lf 59926403964941)) (node (lf 135804250415315) (lf 981884780365381686) (lf 135804250415315) (lf 135804250415315)) (node (lf 2056315) (lf 122610311299164) (lf 2056315) (lf 2056315))) (node (node (lf 1319057) (lf 963877532842246168) (lf 12617318456) (lf 1319057)) (node (lf 135252682399894) (lf 7379562404179991855128) (lf 135252682399894) (lf 135252682399894)) (node (lf 1827023) (lf 963883575726997582) (lf 1827023) (lf 1827023)) (node (lf 2056439) (lf 134148203675656) (lf 2056439) (lf 2056439))) (node (node (lf 10330428896601853558792) (lf 1116999921649516590) (lf 972886384317087812) (lf 10330428896601853558792)) (node (lf 11953940565910847266882) (lf 9298023790048298139676) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 16846250187) (lf 1004423672578670604) (lf 16846250187) (lf 16846250187)) (node (lf 3375389) (lf 118756651499532) (lf 3375389) (lf 3375389))) (node (node (lf 221207) (lf 1135043458626453624) (lf 221207) (lf 221207)) (node (lf 1941725) (lf 1080977167783411756) (lf 1941725) (lf 1941725)) (node (lf 16577880275) (lf 1098983324385181746) (lf 16577880275) (lf 16577880275)) (node (lf 3424585) (lf 972885281584218132) (lf 3424585) (lf 3424585)))) (node (node (node (lf 13624500363) (lf 3359103) (lf 1098981674580869162) (lf 13624500363)) (node (lf 1433745) (lf 9298122862643030704144) (lf 1433745) (lf 1433745)) (node (lf 136903761928345) (lf 8855337977568157040698) (lf 136903761928345) (lf 136903761928345)) (node (lf 16846315707) (lf 76972793364488) (lf 16846315707) (lf 16846315707))) (node (node (lf 14161240211) (lf 107212853379100) (lf 118760812396600) (lf 14161240211)) (node (lf 103916399648939) (lf 981868287690965016) (lf 103916399648939) (lf 103916399648939)) (node (lf 1892547) (lf 1135043453861691476) (lf 1892547) (lf 1892547)) (node (lf 8658034753) (lf 118760543928328) (lf 8658034753) (lf 8658034753))) (node (node (lf 3959644179) (lf 963877535123947578) (lf 1098997069488488516) (lf 3959644179)) (node (lf 127007083520135) (lf 8855401011470265925660) (lf 127007083520135) (lf 127007083520135)) (node (lf 16980484331) (lf 1004418175557320724) (lf 16980484331) (lf 16980484331)) (node (lf 3162411) (lf 8117450174931155845132) (lf 3162411) (lf 3162411))) (node (node (lf 1564823) (lf 6420169578360718196752) (lf 1564823) (lf 1564823)) (node (lf 8781650092016033906830) (lf 7379517380278345973806) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 13724936103172250681428) (lf 134153237332024) (lf 13724936103172250681428) (lf 13724936103172250681428)) (node (lf 3293523) (lf 118757188763668) (lf 3293523) (lf 3293523))))) (node (node (node (node (lf 106662426919046) (lf 3162467) (lf 129749620293670) (lf 106662426919046)) (node (lf 12953329817) (lf 6862972500923845558288) (lf 12953329817) (lf 12953329817)) (node (lf 133605092909203) (lf 9150485876150976970798) (lf 133605092909203) (lf 133605092909203)) (node (lf 16712130775) (lf 107764958167108) (lf 16712130775) (lf 16712130775))) (node (node (lf 3154255887) (lf 878304191582781456) (lf 990895284060651570) (lf 3154255887)) (node (lf 16308953267) (lf 900803493190008856) (lf 16308953267) (lf 16308953267)) (node (lf 138003542139091) (lf 8855365002464456196160) (lf 138003542139091) (lf 138003542139091)) (node (lf 139105067049149) (lf 120952453382152) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 85772108734610) (lf 5637505059) (lf 945863686504464452) (lf 85772108734610)) (node (lf 139101174472861) (lf 1080949679992438812) (lf 139101174472861) (lf 139101174472861)) (node (lf 16577781959) (lf 4228317192) (lf 16577781959) (lf 16577781959)) (node (lf 3326211) (lf 666609714423037964) (lf 3326211) (lf 3326211))) (node (node (lf 85837127537679366701088780) (lf 1080973869248479267) (lf 990902975675990090) (lf 85837127537679366701088780)) (node (lf 14564270279) (lf 927841584031383596) (lf 14564270279) (lf 14564270279)) (node (lf 16040911055) (lf 122609640030246) (lf 16040911055) (lf 16040911055)) (node (lf 3506487) (lf 1062930883167961108) (lf 3506487) (lf 3506487)))) (node (node (node (lf 13355901063) (lf 3342701) (lf 1098986069003108390) (lf 13355901063)) (node (lf 58827831894059) (lf 9297978747454954586128) (lf 58827831894059) (lf 58827831894059)) (node (lf 12544308438262509879364) (lf 7379562420672666271798) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 13872528070710259515448) (lf 1004423677276291154) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 9346855575561) (lf 83567380365336) (lf 9002956961756329164850) (lf 9346855575561)) (node (lf 1499191) (lf 9297942723055982067736) (lf 1499191) (lf 1499191)) (node (lf 8389369941) (lf 9298276011418640646208) (lf 8389369941) (lf 8389369941)) (node (lf 1056891) (lf 97863514603528) (lf 1056891) (lf 1056891))) (node (node (lf 12282159239) (lf 900827139535339566) (lf 120960776110172) (lf 12282159239)) (node (lf 17248559293) (lf 9150404801462079504412) (lf 17248559293) (lf 17248559293)) (node (lf 8255283307) (lf 1004384090159480844) (lf 8255283307) (lf 8255283307)) (node (lf 3457297) (lf 1062926485121449996) (lf 3457297) (lf 3457297))) (node (node (lf 121506572181645) (lf 131954482479188) (lf 1098999263142936668) (lf 121506572181645)) (node (lf 8634058124478159274122) (lf 963875879145439276) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 2105585) (lf 1099000916034355242) (lf 2105585) (lf 2105585)) (node (lf 3506497) (lf 990873288056438804) (lf 3506497) (lf 3506497)))) (node (node (node (lf 5033271307) (lf 3424633) (lf 882798990016839722) (lf 5033271307)) (node (lf 1433647) (lf 8855337954478412857360) (lf 1433647) (lf 1433647)) (node (lf 135804116164807) (lf 8855401025763917086774) (lf 135804116164807) (lf 135804116164807)) (node (lf 8389615675) (lf 134153237332072) (lf 8389615675) (lf 8389615675))) (node (node (lf 3422724115) (lf 1135014318682636312) (lf 909834881834975288) (lf 3422724115)) (node (lf 66524816023577) (lf 8043645190834743672856) (lf 66524816023577) (lf 66524816023577)) (node (lf 193522637176864) (lf 1135020364117213262) (lf 193522637176864) (lf 193522637176864)) (node (lf 2023647) (lf 115461338054664) (lf 2023647) (lf 2023647))) (node (node (lf 119307817394325) (lf 900827140072210486) (lf 7748542345840383574084) (lf 119307817394325)) (node (lf 11953940565910645915652) (lf 9150485866255372320796) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1941613) (lf 105013292875796) (lf 1941613) (lf 1941613)) (node (lf 3359007) (lf 1098955282677432332) (lf 3359007) (lf 3359007))) (node (node (lf 516111) (lf 6715299469142098378768) (lf 516111) (lf 516111)) (node (lf 15906611341) (lf 119852807913516) (lf 15906611341) (lf 15906611341)) (node (lf 16309182643) (lf 107764957872184) (lf 16309182643) (lf 16309182643)) (node (lf 3244363) (lf 9002893894868871446548) (lf 3244363) (lf 3244363)))) (node (node (node (lf 24740152582155) (lf 3506559) (lf 891806191687614506) (lf 24740152582155)) (node (lf 1581201) (lf 9150666003643397701648) (lf 1581201) (lf 1581201)) (node (lf 1117012018962432152) (lf 1080966172667183162) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 9298289549712696230074) (lf 801722100888010760) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 15944596496403) (lf 1116999920441557020) (lf 118761349333048) (lf 15944596496403)) (node (lf 102816351084699) (lf 8043744270026546003992) (lf 102816351084699) (lf 102816351084699)) (node (lf 133056612319426) (lf 9298239996915272777818) (lf 133056612319426) (lf 133056612319426)) (node (lf 17249050873) (lf 1098989367538040840) (lf 17249050873) (lf 17249050873))) (node (node (lf 10537361547) (lf 1135014320964337722) (lf 1062957271447568452) (lf 10537361547)) (node (lf 8486466157489772093634) (lf 9150666010240467468316) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 7584211051) (lf 105013293416468) (lf 7584211051) (lf 7584211051)) (node (lf 3326251) (lf 9002920912068589207564) (lf 3326251) (lf 3326251))) (node (node (lf 8191210140627507527822) (lf 702640712344371216) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1974473) (lf 9297978763947629002798) (lf 1974473) (lf 1974473)) (node (lf 139104933028083) (lf 122609104027722) (lf 139104933028083) (lf 139104933028083)) (node (lf 3408215) (lf 9003001981259928535060) (lf 3408215) (lf 3408215)))))) (node (node (node (node (node (lf 286725) (lf 3440987) (lf 882798990016725030) (lf 286725)) (node (lf 270365) (lf 819734300642869264) (lf 270365) (lf 270365)) (node (lf 50033618231379) (lf 9150422825756193669166) (lf 50033618231379) (lf 50033618231379)) (node (lf 2023543) (lf 12617318463) (lf 2023543) (lf 2023543))) (node (node (lf 24740957888517) (lf 107215269134371) (lf 882803388063350834) (lf 24740957888517)) (node (lf 1466419) (lf 6715317487938654404632) (lf 1466419) (lf 1466419)) (node (lf 51133398278171) (lf 9298276008120105762874) (lf 51133398278171) (lf 51133398278171)) (node (lf 70926889558125) (lf 909808493555515400) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 46731190509573) (lf 107214597963820) (lf 14496366648) (lf 46731190509573)) (node (lf 9224227824150620029082) (lf 9298239960631389061144) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 7315693637) (lf 122609640030271) (lf 7315693637) (lf 7315693637)) (node (lf 17248952513) (lf 120960775323656) (lf 17248952513) (lf 17248952513))) (node (node (lf 12550627467) (lf 927847081589628992) (lf 8117513257211776352326) (lf 12550627467)) (node (lf 1646665) (lf 864786790262095916) (lf 1646665) (lf 1646665)) (node (lf 7449960495) (lf 105014769303590) (lf 7449960495) (lf 7449960495)) (node (lf 3440943) (lf 9003001976861882023948) (lf 3440943) (lf 3440943)))) (node (node (node (lf 4630618117) (lf 3342691) (lf 14497054758) (lf 4630618117)) (node (lf 417827) (lf 8855220860888101011472) (lf 417827) (lf 417827)) (node (lf 8929206034056095482002) (lf 963865983540953134) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16577781943) (lf 1004413780866187334) (lf 16577781943) (lf 16577781943))) (node (node (lf 5301723143) (lf 927848735286345744) (lf 7748515314347014651954) (lf 5301723143)) (node (lf 1548467) (lf 1080947480969183256) (lf 1548467) (lf 1548467)) (node (lf 8191345281055680184474) (lf 1080969471202066496) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 141304224522429) (lf 882798990016725000) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 5838675991) (lf 119859854393388) (lf 1098986073835339844) (lf 5838675991)) (node (lf 516151) (lf 7084333436405832597532) (lf 516151) (lf 516151)) (node (lf 66528037642341) (lf 122608700391432) (lf 66528037642341) (lf 66528037642341)) (node (lf 3293449) (lf 972858892767887372) (lf 3293449) (lf 3293449))) (node (node (lf 86322065875085) (lf 1117002671837872200) (lf 1098997070428012626) (lf 86322065875085)) (node (lf 50033081278475) (lf 1135007169977434156) (lf 50033081278475) (lf 50033081278475)) (node (lf 62129856946281) (lf 14966128678) (lf 62129856946281) (lf 62129856946281)) (node (lf 3326265) (lf 765693307493105684) (lf 3326265) (lf 3326265)))) (node (node (node (lf 40133315338245) (lf 3457393) (lf 129756868476966) (lf 40133315338245)) (node (lf 129204361715851) (lf 9150422809263519252496) (lf 129204361715851) (lf 129204361715851)) (node (lf 65426781003847) (lf 9298023804341949300790) (lf 65426781003847) (lf 65426781003847)) (node (lf 141303956283609) (lf 1099000918718709842) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 1224996691971784716) (lf 878301993096364056) (lf 9003074055346641010738) (lf 1224996691971784716)) (node (lf 65424633258023) (lf 8043600154838469885976) (lf 65424633258023) (lf 65424633258023)) (node (lf 16980353243) (lf 1117002666804412488) (lf 16980353243) (lf 16980353243)) (node (lf 974959) (lf 108856349229064) (lf 974959) (lf 974959))) (node (node (lf 13745439023113) (lf 963877534318641198) (lf 1062970470955843676) (lf 13745439023113)) (node (lf 614467) (lf 7379562406379015110684) (lf 614467) (lf 614467)) (node (lf 7181262891) (lf 122604942196748) (lf 7181262891) (lf 7181262891)) (node (lf 3277077) (lf 801717706465624076) (lf 3277077) (lf 3277077))) (node (node (lf 8117414157133615939732) (lf 1117010368419266646) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 14832722117) (lf 927851479636181036) (lf 14832722117) (lf 14832722117)) (node (lf 7986896947) (lf 882810542271004722) (lf 7986896947) (lf 7986896947)) (node (lf 3227973) (lf 118759873478676) (lf 3227973) (lf 3227973)))) (node (node (node (lf 9597722763) (lf 3219847) (lf 1062942977796014122) (lf 9597722763)) (node (lf 11142328850567594819598) (lf 9150512881256066826256) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 8191327264458147414166) (lf 7379562422871689527354) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 8255135803) (lf 76969572139016) (lf 8255135803) (lf 8255135803))) (node (node (lf 5570453523) (lf 878301993364799516) (lf 1062957271447273528) (lf 5570453523)) (node (lf 1531963) (lf 8855337958876459368472) (lf 1531963) (lf 1531963)) (node (lf 876647) (lf 1080981565829988436) (lf 876647) (lf 876647)) (node (lf 2105473) (lf 134153036005384) (lf 2105473) (lf 2105473))) (node (node (lf 118757994471574) (lf 1080971125167358006) (lf 8117513256112264724548) (lf 118757994471574)) (node (lf 98531217785703672605851654) (lf 9298086840443081441308) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 68727060930605) (lf 105013293023252) (lf 68727060930605) (lf 68727060930605)) (node (lf 3522847) (lf 990895281510514700) (lf 3522847) (lf 3522847))) (node (node (lf 1564833) (lf 684626313834856464) (lf 1564833) (lf 1564833)) (node (lf 61028197556239) (lf 1135024762163740716) (lf 61028197556239) (lf 61028197556239)) (node (lf 68727329415253) (lf 14497079352) (lf 68727329415253) (lf 68727329415253)) (node (lf 3440975) (lf 909808495569223700) (lf 3440975) (lf 3440975))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3375457) (lf 1098976173398310950) (lf 77978150488493595035746308)) (node (lf 4362346513) (lf 79170474704912) (lf 4362346513) (lf 4362346513)) (node (lf 63228026216531) (lf 864786791604420654) (lf 63228026216531) (lf 63228026216531)) (node (lf 8121147447) (lf 134153237921908) (lf 8121147447) (lf 8121147447))) (node (node (lf 9731940491) (lf 136352529055779) (lf 990889780730855474) (lf 9731940491)) (node (lf 11289668611578869858322) (lf 8855139800492854706200) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 50033349713947) (lf 8043681241621995257920) (lf 50033349713947) (lf 50033349713947)) (node (lf 14020102025499227619420) (lf 81370839941128) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 10182981044251920580612) (lf 105557411594275) (lf 1062970465587003448) (lf 10182981044251920580612)) (node (lf 106115557187741) (lf 837755296490553372) (lf 106115557187741) (lf 106115557187741)) (node (lf 7986815079) (lf 122604941836296) (lf 7986815079) (lf 7986815079)) (node (lf 3195139) (lf 120953259130888) (lf 3195139) (lf 3195139))) (node (node (lf 1286173) (lf 981891934036115520) (lf 1098997069622706246) (lf 1286173)) (node (lf 57729259970569) (lf 963865983540641836) (lf 57729259970569) (lf 57729259970569)) (node (lf 110620845065368920025317422) (lf 14965735462) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (node (lf 3162419) (lf 765693303332323348) (lf 3162419) (lf 3162419)))) (node (node (node (lf 1543577607) (lf 3260777) (lf 134153036005414) (lf 1543577607)) (node (lf 10847144907794593103878) (lf 7084369458605781860368) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 64327135158341) (lf 1135002771931168814) (lf 64327135158341) (lf 64327135158341)) (node (lf 66528440393833) (lf 1062972120894373958) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 11745239183) (lf 1080971122617221136) (lf 9002893911361545863218) (lf 11745239183)) (node (lf 2007219) (lf 7084333434206809341976) (lf 2007219) (lf 2007219)) (node (lf 1810525) (lf 8855401031261475225664) (lf 1810525) (lf 1810525)) (node (lf 139104127525053) (lf 97860293378056) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 5838921751) (lf 136347495456812) (lf 108864268468294) (lf 5838921751)) (node (lf 1564855) (lf 8855220867485170778140) (lf 1564855) (lf 1564855)) (node (lf 13282196226605860044900) (lf 14497079304) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3244301) (lf 9002677717688710758412) (lf 3244301) (lf 3244301))) (node (node (lf 121508719730843) (lf 981897981551394894) (lf 1098993765584797778) (lf 121508719730843)) (node (lf 14698537163) (lf 963872580610506796) (lf 14698537163) (lf 14698537163)) (node (lf 1657395039200723052) (lf 122606955462698) (lf 1657395039200723052) (lf 1657395039200723052)) (node (lf 3506491) (lf 801722104512135188) (lf 3506491) (lf 3506491)))) (node (node (node (lf 9740205138888510980100) (lf 3178869) (lf 129749620686886) (lf 9740205138888510980100)) (node (lf 128654538793098) (lf 864770298930003984) (lf 128654538793098) (lf 128654538793098)) (node (lf 1540295949585891350) (lf 9298059833138968330294) (lf 1540295949585891350) (lf 1540295949585891350)) (node (lf 136905708437720) (lf 129757339123820) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 1187983) (lf 927848735823216664) (lf 115461338054712) (lf 1187983)) (node (lf 104465887019158) (lf 837753099212242968) (lf 104465887019158) (lf 104465887019158)) (node (lf 138553297944732) (lf 9150666034429723279432) (lf 138553297944732) (lf 138553297944732)) (node (lf 2105583) (lf 120952453529608) (lf 2105583) (lf 2105583))) (node (node (lf 31337759285257) (lf 1080971124630487086) (lf 1099008064067895404) (lf 31337759285257)) (node (lf 1663171) (lf 8043645193033766928412) (lf 1663171) (lf 1663171)) (node (lf 15906726059) (lf 1004413776973873164) (lf 15906726059) (lf 15906726059)) (node (lf 3473689) (lf 891789696731381772) (lf 3473689) (lf 3473689))) (node (node (lf 270363) (lf 1135026965952036954) (lf 270363) (lf 270363)) (node (lf 1810629) (lf 1135017065582231596) (lf 1810629) (lf 1810629)) (node (lf 16846332147) (lf 105015306682418) (lf 16846332147) (lf 16846332147)) (node (lf 3162439) (lf 7305793440084505690132) (lf 3162439) (lf 3162439)))) (node (node (node (lf 11476787339) (lf 3416479) (lf 118759873658922) (lf 11476787339)) (node (lf 16040452239) (lf 1116971880478834704) (lf 16040452239) (lf 16040452239)) (node (lf 136903762043081) (lf 9150449853951027707962) (lf 136903762043081) (lf 136903762043081)) (node (lf 16980599003) (lf 945832893064773640) (lf 16980599003) (lf 16980599003))) (node (node (lf 12013723795) (lf 878307490923020316) (lf 108858631045176) (lf 12013723795)) (node (lf 11585104751532957909034) (lf 7896134288639582126104) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 106994141370981130044981282) (lf 1135026961187029076) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 8658067521) (lf 107759119400968) (lf 8658067521) (lf 8658067521))) (node (node (lf 1946378251) (lf 900827140340645946) (lf 990910678431400004) (lf 1946378251)) (node (lf 113812943986823) (lf 1116978477548601372) (lf 113812943986823) (lf 113812943986823)) (node (lf 13429788193594314407980) (lf 882810540257738772) (lf 13429788193594314407980) (lf 13429788193594314407980)) (node (lf 3260711) (lf 7305793435686459179020) (lf 3260711) (lf 3260711))) (node (node (lf 1564827) (lf 9150269686876188377104) (lf 1564827) (lf 1564827)) (node (lf 13893198023) (lf 1135039055815114796) (lf 13893198023) (lf 13893198023)) (node (lf 68727329300565) (lf 12818645048) (lf 68727329300565) (lf 68727329300565)) (node (lf 3162451) (lf 945837292588253204) (lf 3162451) (lf 3162451))))) (node (node (node (node (lf 1204363) (lf 3490145) (lf 14495973414) (lf 1204363)) (node (lf 10805813393) (lf 1116971880478507024) (lf 10805813393) (lf 10805813393)) (node (lf 102158438020455122562727954) (lf 7600959373956556062766) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 7986667575) (lf 122610043617348) (lf 7986667575) (lf 7986667575))) (node (node (lf 1171471) (lf 107212047745040) (lf 882808893003563058) (lf 1171471)) (node (lf 92487031319406406267060242) (lf 819738698689380376) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 12765696388745191374874) (lf 927847081992372288) (lf 12765696388745191374874) (lf 12765696388745191374874)) (node (lf 139105067245789) (lf 12616777736) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 10268876947) (lf 109955995164716) (lf 1099008059235991608) (lf 10268876947)) (node (lf 139100906021021) (lf 85767544471580) (lf 139100906021021) (lf 139100906021021)) (node (lf 7986798631) (lf 14965587976) (lf 7986798631) (lf 7986798631)) (node (lf 3285391) (lf 134148204068872) (lf 3285391) (lf 3285391))) (node (node (lf 51129505521677) (lf 927851487487967304) (lf 1098987168515031110) (lf 51129505521677)) (node (lf 1477237857281671176) (lf 1135002771930857516) (lf 1477237857281671176) (lf 1477237857281671176)) (node (lf 16175194287) (lf 108864469516326) (lf 16175194287) (lf 16175194287)) (node (lf 3326259) (lf 945837291111497748) (lf 3326259) (lf 3326259)))) (node (node (node (lf 4764917767) (lf 3244397) (lf 118760409694246) (lf 4764917767)) (node (lf 25841543503883) (lf 7896026197850478526480) (lf 25841543503883) (lf 25841543503883)) (node (lf 51132995510293) (lf 9298239972726016966702) (lf 51132995510293) (lf 51132995510293)) (node (lf 66528306077753) (lf 122609103339594) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 13892706439) (lf 1135014318145765392) (lf 9002920932959310135346) (lf 13892706439)) (node (lf 16443220117) (lf 8043564126041450856472) (lf 16443220117) (lf 16443220117)) (node (lf 68725718605909) (lf 9298140903429819285568) (lf 68725718605909) (lf 68725718605909)) (node (lf 9445872513899808129212) (lf 945853783786012680) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 14429659287) (lf 878301994572759086) (lf 990907379359645778) (lf 14429659287)) (node (lf 1441222253865320480) (lf 7379517370382741323804) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 13282196226605860028488) (lf 14966128648) (lf 13282196226605860028488) (lf 13282196226605860028488)) (node (lf 3375377) (lf 882782497342275596) (lf 3375377) (lf 3375377))) (node (node (lf 121506840682637) (lf 117653516222531) (lf 134154915053672) (lf 121506840682637)) (node (lf 14698504331) (lf 900825483422728236) (lf 14698504331) (lf 14698504331)) (node (lf 1974511) (lf 1004418177033715754) (lf 1974511) (lf 1974511)) (node (lf 3408193) (lf 909808493555810324) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1138699) (lf 3342709) (lf 846774597889441834) (lf 1138699)) (node (lf 164929764409356) (lf 9150449830861283524624) (lf 164929764409356) (lf 164929764409356)) (node (lf 119311441748119) (lf 1080963973643927606) (lf 119311441748119) (lf 119311441748119)) (node (lf 8389615731) (lf 1062972122370768988) (lf 8389615731) (lf 8389615731))) (node (node (lf 1204243) (lf 981891931351760920) (lf 129754989428792) (lf 1204243)) (node (lf 35737953558553) (lf 7600923333064909127704) (lf 35737953558553) (lf 35737953558553)) (node (lf 23623368796) (lf 981897974504915022) (lf 23623368796) (lf 23623368796)) (node (lf 2056431) (lf 107764756545544) (lf 2056431) (lf 2056431))) (node (node (lf 10330428900450345598984) (lf 1135014320159031342) (lf 8117459212916736180292) (lf 10330428900450345598984)) (node (lf 11953868501719538221060) (lf 900805693018800156) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 16846250155) (lf 122604942589964) (lf 16846250155) (lf 16846250155)) (node (lf 3391773) (lf 990868890009927692) (lf 3391773) (lf 3391773))) (node (node (lf 221199) (lf 5756068777307456864272) (lf 221199) (lf 221199)) (node (lf 1810573) (lf 1117005965339246636) (lf 1810573) (lf 1810573)) (node (lf 16577880243) (lf 1099000916571226162) (lf 16577880243) (lf 16577880243)) (node (lf 3457353) (lf 8117450179329202356244) (lf 3457353) (lf 3457353)))) (node (node (node (lf 7453250302387237781643) (lf 3383707) (lf 7305793452179133595690) (lf 7453250302387237781643)) (node (lf 1974447) (lf 8855419019271705673744) (lf 1974447) (lf 1974447)) (node (lf 136354006221000) (lf 927843783457488954) (lf 136354006221000) (lf 136354006221000)) (node (lf 16846250203) (lf 1062926485121237000) (lf 16846250203) (lf 16846250203))) (node (node (lf 14161436819) (lf 963877533110681628) (lf 990902974870536248) (lf 14161436819)) (node (lf 138001394393267) (lf 1080947480969510936) (lf 138001394393267) (lf 138001394393267)) (node (lf 1990891) (lf 9298140915524447191126) (lf 1990891) (lf 1990891)) (node (lf 1056881) (lf 990900775847247880) (lf 1056881) (lf 1056881))) (node (node (lf 3959644171) (lf 981891933633462330) (lf 990899677141106756) (lf 3959644171)) (node (lf 127008023109831) (lf 8855419025868775440412) (lf 127008023109831) (lf 127008023109831)) (node (lf 16980517101) (lf 118760074805268) (lf 16980517101) (lf 16980517101)) (node (lf 3244331) (lf 882782499758440460) (lf 3244331) (lf 3244331))) (node (node (lf 1826967) (lf 6862891436130552741904) (lf 1826967) (lf 1826967)) (node (lf 1695945) (lf 819750795330633774) (lf 1695945) (lf 1695945)) (node (lf 13724918087124272316500) (lf 134155384815672) (lf 13724918087124272316500) (lf 13724918087124272316500)) (node (lf 3391829) (lf 1062968269248233492) (lf 3391829) (lf 3391829))))) (node (node (node (node (lf 872488965) (lf 3195235) (lf 134148203675686) (lf 872488965)) (node (lf 12953329809) (lf 7084333429808762830864) (lf 12953329809) (lf 12953329809)) (node (lf 1089990970954113218) (lf 9298059828740921819182) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 16712130743) (lf 122608700686404) (lf 16712130743) (lf 16712130743))) (node (node (lf 5301739535) (lf 864770297587589136) (lf 103366039240754) (lf 5301739535)) (node (lf 12550824083) (lf 927825091356885016) (lf 12550824083) (lf 12550824083)) (node (lf 121510733439131) (lf 9150512907644345892928) (lf 121510733439131) (lf 121510733439131)) (node (lf 141304224719085) (lf 129749620146184) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 1237015) (lf 5637693484) (lf 118760410677316) (lf 1237015)) (node (lf 16980091037) (lf 1116978477548273692) (lf 16980091037) (lf 16980091037)) (node (lf 135255904018630) (lf 12818251784) (lf 135255904018630) (lf 135255904018630)) (node (lf 3350935) (lf 846758103201513484) (lf 3350935) (lf 3350935))) (node (node (lf 10478164982626875818004) (lf 1080973869248479299) (lf 1098989367538286666) (lf 10478164982626875818004)) (node (lf 14564270277) (lf 100061195714604) (lf 14564270277) (lf 14564270277)) (node (lf 16040911023) (lf 14497079334) (lf 16040911023) (lf 16040911023)) (node (lf 3522871) (lf 1098959680723795988) (lf 3522871) (lf 3522871)))) (node (node (node (lf 108861718642823) (lf 3211631) (lf 118760543928358) (lf 108861718642823)) (node (lf 90068884478223274941366282) (lf 7084387473004291375120) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 12544200348022960848916) (lf 7600923349557583544374) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 13872496543863466164280) (lf 122609640210514) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 18143082815497) (lf 107212584615960) (lf 118759202029618) (lf 18143082815497)) (node (lf 31339772796967) (lf 7084369463003828371480) (lf 31339772796967) (lf 31339772796967)) (node (lf 6241820701) (lf 8043708267617806041160) (lf 6241820701) (lf 6241820701)) (node (lf 1056887) (lf 1062947375842476040) (lf 1056887) (lf 1056887))) (node (node (lf 14429642887) (lf 927848737299611694) (lf 14497054824) (lf 14429642887)) (node (lf 1153027620231151776) (lf 7084387479601361141788) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 7315742795) (lf 105012756004876) (lf 7315742795) (lf 7315742795)) (node (lf 3490065) (lf 1098955282677284876) (lf 3490065) (lf 3490065))) (node (node (lf 121508719730837) (lf 136352529055828) (lf 1099008059235991656) (lf 121508719730837)) (node (lf 1663173) (lf 981890277923356716) (lf 1663173) (lf 1663173)) (node (lf 1990771) (lf 97860763189298) (lf 1990771) (lf 1990771)) (node (lf 3522881) (lf 81370840236052) (lf 3522881) (lf 3522881)))) (node (node (node (lf 2885804043) (lf 3449251) (lf 909820588183715882) (lf 2885804043)) (node (lf 61026049777679) (lf 9150485859658302554128) (lf 61026049777679) (lf 61026049777679)) (node (lf 118211661586583) (lf 9298140897932261146678) (lf 118211661586583) (lf 118211661586583)) (node (lf 8255332443) (lf 134155384815720) (lf 8255332443) (lf 8255332443))) (node (node (lf 5570207763) (lf 85764860043292) (lf 945863679390810168) (lf 5570207763)) (node (lf 1405158271937331224) (lf 8855301930079440338968) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 23623368736) (lf 8855419053356566134862) (lf 23623368736) (lf 23623368736)) (node (lf 2023615) (lf 14497054728) (lf 2023615) (lf 2023615))) (node (node (lf 87971199107220) (lf 927848737836482614) (lf 8117477227315245695044) (lf 87971199107220)) (node (lf 13423386818) (lf 9298059818845317169180) (lf 13423386818) (lf 13423386818)) (node (lf 68727060930667) (lf 122605478920212) (lf 68727060930667) (lf 68727060930667)) (node (lf 3408159) (lf 882808890453426188) (lf 3408159) (lf 3408159))) (node (node (lf 10551816850932691550222) (lf 6862873421732043227152) (lf 10551816850932691550222) (lf 10551816850932691550222)) (node (lf 1062970471896088716) (lf 131948912214060) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 9224480056519836713138) (lf 122608700391480) (lf 9224480056519836713138) (lf 9224480056519836713138)) (node (lf 3260747) (lf 8117459186528457113620) (lf 3260747) (lf 3260747)))) (node (node (node (lf 24740957888523) (lf 3539327) (lf 8117477213021594533930) (lf 24740957888523)) (node (lf 1974465) (lf 9298239956233342550032) (lf 1974465) (lf 1974465)) (node (lf 1117012018962432152) (lf 1116994970223018042) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 2072701) (lf 81367618715656) (lf 2072701) (lf 2072701))) (node (node (lf 46730922074131) (lf 1135014318951071772) (lf 990907372917112888) (lf 46730922074131)) (node (lf 138001260109995) (lf 8855401009271242670104) (lf 138001260109995) (lf 138001260109995)) (node (lf 7315726437) (lf 9298276025712291807322) (lf 7315726437) (lf 7315726437)) (node (lf 17249050865) (lf 118761349333000) (lf 17249050865) (lf 17249050865))) (node (node (lf 12550643867) (lf 900825483422728227) (lf 1098986069003403332) (lf 12550643867)) (node (lf 7896134315035445444742) (lf 9298239962830412316700) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 7584211047) (lf 122605479460884) (lf 7584211047) (lf 7584211047)) (node (lf 3391789) (lf 8117513225325939146764) (lf 3391789) (lf 3391789))) (node (node (lf 1318945) (lf 8855139796094808195088) (lf 1318945) (lf 1318945)) (node (lf 1646737) (lf 7084387489496965791790) (lf 1646737) (lf 1646737)) (node (lf 16712114419) (lf 115461540249682) (lf 16712114419) (lf 16712114419)) (node (lf 3424599) (lf 1062930883168501780) (lf 3424599) (lf 3424599)))))))
set_option maxRecDepth 524288 in
private def p38911 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x164427e52b1865e04d416752af840e12fc956c6f309b618ec955c81310bb217c42e52a9840e12fc26d52a79d0239a40cc8ee0a54b3ff48bd843123554a8e36686d50d614a861a18029021e49641ad44238bba108a94fc4d30c4a0dc423550439f3e410c218903c9f9b3f3489d8431224d108e07b8422a53b3d8c78f84311ebd4a6e37d84db2452472a94cc34f0ab213f2183c32d060d4a5e0f081eb02bd04ee212841f027611c4235477d8a82016c277823f104e1ecc3be529583d207dc0af5293a51608540f581c6a523134c23d528f854a0074121818706114a3626884d3083d0a4e1138292a51708540af528986a203b421152878ce20c1a942cf07085a3bfa941c701067d4a061a88422a4ff1444019853300a23c8e4188727901a1c9a3c2c32b043a0c6c19f45c79e461e1228bc09d04cd0b1e28b85c7058e13bc118871f104d49f610b8317099a49e2184c32d061149ee1968671061149e60bf81c8a4ef156403a8250a4eb140c29952738b3e166c27e435786860d5a938c22500b60902937d26f22e20e348aa526f871e0e2c8c5526d952227bc0428aa8a4d73d540a78f26a4d30e3c281835aa4cf481c39552658daa1b2c32852638dd61a3a930c02724b905860f081eb02c1497e19685cf0ba60c1292ec50706b91f2e40687caa4b707840f581668e9320343a452598f9a1d2e3d9874aa4af3c04789842f1dd91dde27884f30cf91cf638086b68c27084437b858306520274173880f102a21dc424875d0f0a21d439e884724aa099c06380c90b5e16c411985130062016c00f854109fe09043bd8777101a216438c88210eda003c27782310252184c0ef86c902d6195418452558b060ca404e8264a4a71bb419bc32304260cda928c5830ace16ba19ac6ef0669137637b84dca49f05a43a1524d8cda1bf4372478f869a1354269838482d321943c7416582ca078c0b4524b81ee109a164c327059149260118359009a491e39187c4a44f0c8c913524580460d62921c34d007602e41c2524189a6475c00e817b03f948fe43b8784a47b13740ce923b90221d5e4378756a473087491bc13702cd48d637b858107da16c4919cf230fc919b6336866b09f948c60eb80c6a45f19bc26586b6a45b05cc24c522b8b0616c2914c7bd102f206440b522784260ce2912c0090039488e09a821d02cd4886333817905e1487e19686790b221b920e6c4d1065a19ec37241cb839607840e6520d89de48342b8521d88760374088521b8a3200e41b4472390ce1c8a329c6710dc9193e32986cd0c9d486637f86b0a42f0efc8705215878a3d52909c5c5211948463448570a41f1f3c3e1520d906a219440e520b8a7e15b28fec18f022147ce2a082550ad947c610a8162a3d70d642b891e58f8e20de42c88368e2f1c5c42985f89f1b18a40a082d28fb31f6443287c29e7b1424014843b06b93cee10381df09b61d7443b880e8e8f21043a34f2d8c821f6e3a8881910c11dce33784a88ae701ac04a456f8ae6138c2b7476b8a7e15c238dcfb3056a3f0a1afc2b5054e3ec2004c0eb01d207f2003c09f008a011c04e800906be0f4c0118021000e1c6c1ec8fda8e37008c15c82ad07b21c6a3b4c78f10ca213a38dd18121ce42b481d863723c91c46299870da3e21da2003c02300423f6400391f286bf47ac79d83d1003e008479682b91e7a1c6c7c64009813a011c04f800906bd1aee26a85a107e91ae635c86cb0d7500263b983d30046008400480030e1a0f147e8853f07561f6c388876b241a3e528fac13502bd1c3601182b305720024001870d207a0f14906920b22c51c3681084ff0012000c289920d0ed21dac386871110521f6c2998637078a47f486e47738ee60f4c01180211fb2008c8f9c2b922fd1dce1e991f28e3f1c7c3b947d3901a1f4a8f9c02300423f64003c2ad21ca001c0028001215647d481c435f813a011c04f835f241d1dd68f987749efb1b242d888751e4721dc421435f803e008400480031e760d7c7be82b9077e3c8c9088f1a9efb002400183bf1e7e3df4908d20d241714fc1d592018ed6219c3ed435f8696007c900920b06bd4806159871b1e6947ee43287d88e37144c90687690ee21c3438d88290fa648048fd520f808a47ae011801f23d63cea3e7c70d0f9d483600380010a2608ba905c01f00420e7c79352098f9e47c64328828a3d747c479b4f3ba3d63cea903c8650ee9481609b81fc8f4f1c7c3d352038f420b8a3f9c7170fe54806004800123ff14441b3482b8e2220aa79dc01f1e751e4e38b87928fa31c443e851fd8a7e0eaa8fdc34b0a0214cc31b8f4f07320d7a8f8c023003e00847908f4d23e20ae48f286371ef147e63ee88590fe147de1a5835ea3d7007c0108007000a00048f58f2b05723d647c591f5857e171411582930ed6219c3c851f390ca20d28f8cf21055a3d128f7c6eb0b6147b6433876aa3d73d1c1568f2a8fc31c6c3f051e98de218f28f3c34b073a0d7a8f2c00700020afc17191e10455478e4328768a3c31da443287a0a3bf144c29951dd8196476e40a91d990921cf28ebc13b027e00728eac13d027200728e9c133026200728e8c66f030212a28e7c09d019107760ee81d70cba0bcc34891cd8f5221dc43551cb86460cda8e4c0850181471e1c183f7070947160f181eb0391470e0f281ed039147061c4838f1de9) (ReplayFast.packedGroup 6 0x4a6a9b2c67b09594cae0828152906b081c0429301265620540eb91d9018d185630b812f08a1162e32e8171064a13043768207101e20443d4875710a60bcc178819f03421a44347887f00b615042e280dd0ada20d49038169103a08fc14986150b16208a9b1c13505a54c9e2c09326a6c3027c1f6838d0b614d7e04e935da3964cec063535b831612aa9acc7570ebd4d5e0bc866705e54d5609a82d4a47b1bbc8e540c18e7e1d6491e80c0a6a7060425553518b020faa9a7c65b09314d361d784aaa657081c995532da65a0faa9a5c3b300ed4cfe375933f26014c5e32e88690b0608d4421923f0f524c5c13241dd8cba1a440ee886b269348fc1325347875e4d160c5867b095516ce082819e8b5b16cc36085aca68708149a0533f902220544298847267d4d0637c91caa67f1a4436285aea67b08d4132533b8e7e1ef299cc213266f1bec8e593358f7a4cce40b84dea663472c12d87810f754cbe37d91caa65b0e8c1ef532ba60248ec0d05329902e1e2a993c09f07d54c968ec80c8a647211c2d8532182e2068298fc1a1263b48ec26d531b8b020d8c1f6484d8f7e213298cd31109bd4c5e0eb82f2a62b05cc32d92baa627136c988c81710954c3e3f28736a61b1634133530b8cb6125a984c1f302cd4c1e26d8691260b214c40852eba6024b168ed80c8a56f024c0e2527f86b249a63e58764a4bb208c40752518e3a203a924c7190ec947768ee9300a48b077c4124741818e16bc3a0884ca47b075c0d052318a124baa916c36b08d5487632d922ca423027c06451ff8dda47ae26084daa3931ec440d51c78efe096243fc68f0a0a1a42309c32d0c2521f610192308efb08943be413b86a204ea43dc34323d521e630692c4858f088c1634877871a49fa43ac207247921be1a1924890db1bcc26d48698dd64942433c5052421219610191c890bf0cc495b4859804649a228bc3290a2d0cd6191833490930d0c92e481986864912406c34523fd1fae014921c86bf0acc1af428f844e0a3a19cc32306710996194826484830894120423f844a08fa1b4c34506d10b2e19382ca8463088c118422d844608b2117c223045d08ae111822a84cf0ca41334261865209821d5c34707550b3619382cc85df0c941774269865209a2131c32904c50a5e1138296852b089c14a4291844e0a423e0c34d238d0d661a1835886ab0d0c1aa435d86860d7220ac34908290d9e1a283668ec31f043b047bf8f821efa3d8c7c10f611e7e3e0879e8f1b1f043c647538f821d4a3a0c7c10e81077e40c81de8eb320643ac47b390321faa39fc8190e7d1d4640c8750801f1ecc00747358f661cd2394c7b30e511e5e3d987968e33203438c4733901a1cca3fac80d0fe9211e42488468fd321243f447d790921f5a3c4c8490f111e0642487808ff3217c3fc47ff90be1ffa3eac85f0fa9214e437886c900b21bc40247f790de1fda3d5c86f0f551dfe437877e904721dc411471d90ee1c72401c87710051fee43b87fa8fcb21dc3f247a990ee1ea23ccc8770f31210642088528f4b21043d2466990b219a2405c85910151f7642c87dc8e5f2164397458f90ce163a3d1c8670f452076432881c8e17219438547ef90ca1fba364c87b0d9120fe43f86c8904f21e4364482590fa1b22411c8750d9119a643486688b1f20fc2c744ef904613ba410c82109dd207e40f84ee903b20742774767904e13ba3b2c82509dd077e3b281de8ec71d8c0ef47618ece077a3aec76103bd1c763ae81de801f1c7400747198e32003a38ac715001d1c4e389800e8e1f1c3c007470b8e16003a176c32505d90bc619282f085e70c9417943a9868e0ea21d6c3470759105e1a48416a607084c96b52b9865a4ae23b9c4d10ee54a0e1959282a50f0cb4943527d812649f2980c21109b94bfe37d9226a49717749254f3d86863cf2910c3252441486e1a2921aa3a3132c8e84271866209c21fac4d507e9129626884a4877b0d3c1de42d1865e0b4216ac32f05a9107e1a8841e86170cb41854305865a0c12181c32d0605109e1a8842688430d442104383869a0e0a236c4d308d911ae269846a88d3134c23442cf865e0b3a169c32f05a50e161a6838487030d341c0437d869a0df21bfc34d06fd10961a8842488cb134c232446789a6119a19fc32b067d12b626884ac8953134425444a789a2129a255c4d109554a361a8928c9f1b0cbc7c652fd81ba0a4c9278110a5f7054c97cc8130e9b217c3a652f79e66407412a90028ebf1d7c0ef52f5897a4afa979c02906b54bc608892efa4b20d6a400c81910011e6e42f879aa5db4ba42fb52eb8bee0d6c974c7cb10a94b9e06e92a0a0873e5c82152e5a05a401412a8f34a5c709ac970c06f049d4b7e3a488548cd719c433582a4a5bb02d4058801ca5b748ec954435b86860d6a96cc32f0c3e04d416952d78df6136a96ac6fb097e0414954923b25994b4e9698433085e3f52969cfeb08764592968c66f09961ad2211c35108453e5e9688f97087640d2968c433085e3e52967c4bf257d4b3610292cb82e2067a964c43322cd4b1e21d843322d14b1637992bd080e200c402887710de203c3fe84db03a2113a961c6f3097e4aa4960c2071036067c3adc7c10eb54afe109929aa57b05e433392bb880e125a95cc671060948c6042923103394ade1228304a56b134c23b52b38b26)) (q (ReplayFast.packedGroup 6 0x360e15782ad29ba361ca6d8d831c8a37d4a5c84311cba34eca6fc14f071e4a82a6ed4dd0a02142470e54dda9b6140c1578e5ca9b70abc71154d98f963cf2a6bc35d23ca15b2a5cc0d72971535616d82dd1881534e018814f0095534616c82dd1559533e0188050a99b10bc2fb54cb8c6e17daa64c43106b9531e069948490cf15044334d4980ba12141d64d0d9a1a008c00f8d489a1b34940138d0ca98b0e7c8fb54c38a2214c2a60c77b0e66523aa5fc5d1250152f616b8a06a97730f416d8c9284a713dc12954b981be0cb41978d87054a174c72254b780460d6c923804ea96b1f4c3b254b380461f343e287291056014416d9274a9630b6c16e8b98a95f1e6c3ae54ad871e49d2a55c0e70e151f6e3ed8152a95321042fb54a7804621daa52c49b083d4b9e21d92e6a94700cc02854a18066053c028549f80b6022aa4ec5a50509526e4008824a7df4fbc29954998a822072999d3330f39525e05481de8fa31f443874dab93ba0b644f04da58c5a12026cfc11b0901365e03285470759364e02e808c9b23114c23c4bf397e60b6c5574d8d863e2c426c4c5d10c09361e196832f1abb03dc2ee82a49a7f20dc2b84d1599720b6c6224ad395a635741598d9095a72b4c15a8d9095a703ec6d28d3f1b12361c6c681f5065a1b4c0f386df066236ac32586371a2a057c0a78abb155208d45694d89865a0cc4a464d3f9b1a07d436981e70dbe0cac6c882b3056a35746d58d3f1b4a192c31b8d1502be053c5704d3f9b4a34fc6c882b31aba009415a8dab054e36246c685010c6e1e5421d8d9f1b2647dc1cd8d151b2e053c43b549597860b5c5d25493865a0cc49c847958b8a0374a4982930f2a05a43a4884f021e0b742fb549385b20b5ca48c10f25be17daa47c05b01195236035824aa9170e34288948980660da2a43c3890a2249d2a42c33106560a12a41c453251152062e285f6a8ff476c9db547d8b0616baa3dc3250cba208a9aec6f90bb7083c9ae45d78bb6175aa3cc65d0d2151de306863aa8eb1c2ca39c743021d4ea605493a8a823084404f941109bd51c60498217039151be018802300a2491c1ab546d841a054c3a6881309bd51ae0c5867b0951501e3769406a8d302ac056801ca6774cec19c546782e2197417854658dda12cc26d54638df64edaa30c203101e205438e91d90322030a9e5c2112795517e30b812f0595517611a9392a8b713040d05459824e183422754578f3e206aa2ad1d5003a0a6c16954538b0216ba912c06b244951461038173096a4c7a9fbc20727ed513e16d81250c1e0b2aa26d44d17d612d4590544d8966130458d544b828211b2a24c4b31525511e32d9306a88b08340ab54438c1a18f25d0c125024e2e82a20c17b038550fe07a80f103f950f655084bf15054dfe379820d26fd50ee0bf8313038550e632d84b724c550de196817f03f950d60bf8308a86706041da84aaa78701249e154318dee159c32d84b30d2150be10c9282a69702cc9a553fd825e4ff2a16c14303f94cbe10982350cce05e499782f328571eac3db542980d65092a13d3e306b150962a7824ea7730c5c9dc542384264cba9c2c4c7270950860bf9286a6b74fec0c5935b0611507e0f692e306114fde0b88667096a0bcc9fb81a0a777208c9dd541d813e080c8ffd1ff2837476c06353c98dee08449e453bfa77e031a9bbc21126ee0322928c12724a2137aa0cc0310461505e2ab8250a82b081c8ff5413a7ee067aa08c3eb0fd31fa440a540f897a0834a03540d828211aaa05c13708d5502625e933ea80f136c982d3050d1d5016164879f107d500e04f809d1845077611a81dca60f1bb4983540186a20d3c25353ff83b203229fec61705914fee1db818909554e2637582030ace02143a047e7a7121f9a3f6c7610fd94fe6097861724894fde3ac87aea67f159c99f53f58062144c924522d826e48b29f9c28705a54fc60b98496a7df20ac40f53ed87da0fac28893a107594fae0ba82f0a7d31cd43e653e7848200c49f2c7190ef54f8e29993e190561f129efc16d0e154f7698284daa7b71d343dc8338a7b314741c1534d8cde4d329ebc75703414d6e127824b0ab24d6a9eac7ff10254f4e338823306114f46082819ca79f201440853cda39606843ac87bca797027c06353c98b02027c3a047fb8ff6203c26f53c78246048414987930e29171e2e385aea78b05ec0be801ca78704940ab53c183020722968d2d1038e174494453bfa3b21d8a9dec7e52777210c2d753b982fe49ea9dbc21109bd4ed69bb80c6a767137c9d2c583013a203c40a923f23b2211c92a93a5018d4ec636686d50d6d4ebe2b893ad8e6a20f29d5c6210dc94ea62c683ea8baf175c37253a78b1a09929d2c2550b5d4e8e2e2881ca7431f843b2539f804e02329cec67906114e6e04e85830e814c3e98780c6a733080c2c591fea72f027406353958dda136a9c9c1710cba0bca9c8c54f0499481626992048faf1f5c40a538f822a00729c6c23505e54e2e3d98824a7131ffc228538780920322396c82b0e594e16337938383024d3298cd3190b5d4e06108804926ff137c97c8156a6eb02149ba537d83da1dca9bdc74d0e754de602480cb26ef476c26f5375813a08d4063925526e748fc39b537183e6057a9b7d1d505a94db605483eca6d7159c3a05369898220d29b3c2050982) (q (ReplayFast.packedGroup 6 0x170c24685f10c1a18d47be4b7398aa387c72d840f0a0e26dc1a88b730bf1396e21d842f25be35fa726c68919dd3156a628e4c8e2f0e648fb46af8e2e1f22207c40f1aae0f6472d440f9cb62a3471b81f70dba134420783d51caa0f4470f95211c7e121422384291afe37c46d382d50562315415f8dd0888f01e40f481f109a203ec0cc81c5090a10b45b5440f9cb6397c2238e550d5e546c71f85c3081e13441ed8e1f004e1424217835d0f9221042fc867f274d1abe72f8d7f004a54dc71f86af0e8e1f2479e92348d5f037ca9a802509a2042c0c78e0b0d5e133aa9bd53509a6134421080d707b6043c70f87470f923cf2a9ac43b246b0f6c70f44479cb6111c01383d11c3d111ea9a83d125be397c70f84350a120d743e187ef23f62a3471b805d0b8612146a483a9082e15140728a8d1c6e121472f8e1f086a26dc68586d109a61b742238e4d0c9611da223c4d107fa0ffc6758a6b0dee084404f8447246954d694a840e90cf0954433552d89ee109a546c4d309a22a3471f84d52a5a0ef400b8420a9db53b43e6552d951a38fc27b928c951b2a341e28d569b7713445b884b519dd2a367168dbb151a35fc1e18e5b04aa54b472a95350572397c344842b17c554d65468d7f078654b436c86d1194554b62078a8d1afe0f0c72d8e2d1b7609542a083492a5a06fca9a867f0d5a397c28283c70ae2387c41d842f0f964982a9ac4d1099d54b6a9686d90da254ce15c86b2aa5b13449d3c11b099d38b626884d515ff01d42ac83bc951b2a341e18e5a951b2a3457f8b03804a037c1a484312a5a4982546c19907823952224c67f099d111e224844707ca0f8c92248d180220252207ce4d09a611e44688e37081e0e7471648d187822a32207c9b7160638fca998e1f274e355c2698e4d08f20e1c546840f07aa396a207c05d004e0d24283853f06b21f0c3e591fb29fa0eb41b28407081e23443b25533879e2a32581cb03274e355a581c4d1251a13dc26a84d30842005c1de8e37068e13cc009878f1c5a546c6bf84231ba2089c06b8a8d160619fc267818f004a017408487430e1600cc69b53a787ae2a3296fd51b1c7d2dce26984d1081e171471f924b1ba12c0e5468b73099a2c0c6bf92df1cb612bc26a83c107ae0f3c71b8d571c3e14fc012805d0a0e54ac1ae8a8b15da1f343e38735106e1dac2b588350b0254ca5b9cb031afe2a3457d952b079e387a051c0a3014e1c2a581c9b709a2546c71f8b731606101c57d4b7396e6180c57ec6d109a61b743258afca5bf0f545464cf789a61344a8e4ce989a6134426a837d06fe13c400883bc99cf4b7c2fc4a8d8da21b74546864b16e52a3672a84d119ce33a454684b509822c0a674c4d319d1339e72a8ce71c1533a63018afc99cf134418f8ce7160612f457a4ce7896612c457d4b7389a62bf623d8e4c95df02a49d349e98aee100a4dbc9b713d2395457e8aee95ff0efc70f4afd9caa1b6436884d309a233dc25884bf19d22dcc57e83d307b2387c35b952b037635fa57ec4d31caa12c426884bf16e607a40f8811b03892bbe26984d109622bf24f4c4d3095e3934673847907fa134c26a8aef15fe16041ff952713d1339e1e78e1f136e54ac6bf951b1c7e10bc72f84d10236133c3568e0a99cb180c26749b799ca26dc70f83cf19cb13442698ce50db21b440f481f11caa33dc25a8ce916d2339c71b84851c7e4a34a8d85d1038a0f643584ce79caa134c2688ce5096a2da467b8ce90db21b440f481f1078a0f0c0e28ca385721ac24dbc9b7078238da4dbc4af09a2134c67284d519aa26dc1d38ca319ce16041ea83d71cb6355c93080270f9a1cd4a9395338dee0224a98c2072a5f549426d4ca389a612bc95f827f194533de26984d1096612f46724ce989a6134467484b119ed54b692c810aaa5710ec2188e5f2a4238faa94d3230671549e37b93012a4b4c442d85323a6461eeaa8cd5191aa5548e26984d10b7e170c6a880ed084d546e26984d12a3d5466a8c80231a1d54666ab95190a06351ca91835b0f8a20aca8d862d0c6e356c15c82af1a7a350c06e92a1028a4a42a91c6d10dba548c69e952525220ae43255525aa4634f426984d10572045c6ad8421085e3542a91c43b0862356c6a895218ba24a32a8fc0ed084154761a8924aaa37140c6a085130a6654661c78d0e8d271bb4349551796e254562598b6aaa2719ec0c58308a9af141ca6b45c98b92197414a5511897a17ac43692ab0c79512618a9286951b5124546550f8e061942329c6ff0ca5493e06e85c5021e493c14a550da7c214c2a85d43f2501501601c822e8b0f08bc11885870c1e5012a84c4eb082d541e33784a4aa0b1dbc3c98294aa07060425655018902187423c54ff8a2600c411754fd80ba53e2a7dc511071a00cc1b354f98a7e0eaaa7bc54104aa49c2a7ac6710d6553ce2899418a9e314441c68532a9df47b438754ed8e96043aa25c629289553ae1fc8284a9d308149e654e781ce172c20b54e58a8215c2a71c20f0df64de2a70c38f00a120e642088388ecf0a543cb8766a97352e408854dd8446017c01a800ea9b713dc30254d981ba00a4087924f052552e63a387c906b9391638f87cc9bff13a41494d878e161d0a6c1c42f06b935ae1538dd91b060a9c15694dd1b0e37e46b58e090c6e39142e18dfe9c8b10ec2fb94d910a9) (ReplayFast.packedGroup 6 0x1ca43e78cbf1a0612bc2688413031e05cc267867f0ed602146898033009a0da4100812726b2067a209cd71004e103c281838906b21f1441587cd0e6a32fc26980890176104c2d283fd0a5a18b423b8d78882713542018d7106c2103c1d084d3252a064c23d40a7806e029c1e78d7081c31c2c209881c814f00dc6b980e11abe088c1a3840f197e140c01383a906b21f2c1ea8d810a7e1d942df928d1aea102c01b8d7301c2357c111840f197e009c281835d0f960d1c3b2865f014e0ea61c78d12814f357c1118cbf004e140c1ae87cb068e1d943e191fb00ba0eac3e2882b0a62357c65f8d030b4e16a43e2882b0f86478c2998609104a1ecc1f680a7015208ba070c3cf1ae2103c68980270a06357c111805d068e32fc6818031071e03841ac8d850f861f14a9091e323f61c2c4158d7504620eb409480e70a6614c4a5985450de2161a070c5010062007c02e838f06b21f0c3e291e323f620ac118822f075a0ea429985310c1e02a42c185450c664e2c1f6403780f2103c0f481f11a6e03846bd8d731a0607146c2834700ba14046bf8d71004e10d41ae87c30f9a1f148f191fb0e521cd44158cbf006e0eb427685430a8a357c6898031071e065c385927500a208c4094862f0c6e18cca9a8152806f32fc21a8501004e0d743e488410f861f3c1a38d0309a6134424284891aea0d449258d63044e1714a40862f0c6620742a183a5104a20045b1844b089e0e2401b836696c7134c26a84b516c532fe2898d5e890f1b4436e8e3e81c3335469b80e1090e546c72f8e530db21b442688e3b085612141e886b11c9a393a324d3a71ca5121e72f8e3281c3335469b840f2a3653741a18503004e03842438e311c7210a42e1835d0f86192440e8227055a3722324c5131b35121e20785030686546c02e8cbf1a0e391c3248435071e216424387c30f9a1f148f191fb0e6a20ac1d681971b3a144c01894f3045e51bc29985310c1e160c092863325bd32fe01384291a921f641ae4649aa3634b20c9c62d290d038666a8d370c925374207951b09ce03847188e4700ba14fc2a185451c8234b40138503086a0d743e2882b0f9a1ca43e187cf2a36341c26a838f032602ec2dd8403073a38a401983690a6601443178633293651620c9c435090e009c281835d0f9a1cd40cb838f0f8a20ac6838089032652b4a5b862f0c6600bc9224487871e140c0168e2681c313ac66a8d370c925374013840f0a0610a41ae87c30f9a1f3c3f787351a36341471c8d2b071e121c20b800d001603840728cbf0b0a065c3f68e27817a52da3f6c7ed07d5065e0138197017e022265fc4d109aa53ec7138cbe890f0e3c68280270a0610a41ae87c510561f0c8f184e70cc6121c6cd803129e608bca378533296e14c43078583024a18cc05e80bf2489389e1ce8e26aa6b1d4c41f4d1b99aa34dca6e8027081e140c214835d0f861fbc62a8d1b1baf0ab46eb4dc1813e4dda68dcd3719aa53742148027081e140c1ae87c30fde315424284d11b82346c1c78cc29a370ab468d4dc19a6e3354a6e8429004e103c281835d0f861fbc3e2882b09ce0e1c299840f0c6e31541568dc0a9bb103c7098e2529ba18dc6ef552b8a263652a6ece252a36385421584850da21b7432594dc95fb0d1c62a80e715f919263248e16a9bb134467652df8916122492246498dba34dc368864919aa103c72992df274f18dc6f452df9ca6009c28184d1086a0d743e4884119da12cc2fd4cd59a6e335291ac38f1a65335666a801f1a65335672c840f00f233541ef8e491cbf1b4436e839f1c7f192c95a4cd599aa0f4470d4cd59cbe546c71e85c31caa140471a805d068e10bc1ae87c30fde207466a94e71cb53356a8d8e3d068e134c26a8e3f074a335272fc2271cb70ab46e64e558a26368a69bc2b91a6d38fe208870b1b4600c46994e378b76387e2a785789be31bdc98c4dd1a62216ba69bd52100f207a40f884d11af635cc0e28d75090a34dc6f88dd116d537c66b98d7b2a4235d4242807909a202146b68df114d6130467786ab07be382e1ff91f69be354846ba8dd1885235c46bfcd791aaf4a544044d37890a13445ee8d0b897e2c6a62ac48529cd2dce2dd857896071d8440d84d88c6b00e428c8366881f18d42078df11a6e053c15c8d7e95fb1fcc38a480989a62022546c4d309a21084946801309e61e3a4dbc7130fba53f2404c39f08f1201e95586408b9317143a5850906861fac06e85f90bee08040b985c9052a0a4c25d8497024a201c404879b0f621d84a2794dd272518d6207814515f9103e5468e37081e14fc62a8e1f0c6a39545818e3f090a10a400189b71cbe170c20b800d000a0eb43ec8848936f2c0c71f86351caa2a3471b848518aa387c214840f0006539c6e889b7056235fa001c53f0fe21fcc3ee87c9075a000c42449b798aa387c31a8e55160638fc214840f0052037c4db4b038c6a39542078c551c3e134c268835124963744a8d8d7f005210dc06e89b7a9da212231acc551c3e134431a84cf136e54ac6bf81bf1c1526de2688635099e063c62a8e1f07ae355c013840f09a621243e6874b1c1606fc6bf8b03021638fc06b84208c6b315470f83d71aae009c5468e3700ba103c283853f136e342c33f8e0b0d5a397c72d88490f861f243e391fb108220dc1d694fd0ad616046f88b731c7e)))) (q (q (ReplayFast.packedGroup 6 0x36668c49185090a460a6c5c6731b15365601e837e9b1f07ac0f181c49b17060420c84c90951360e28d83809b0300ec0fe4d7f886a10ec7fd4d758a2608ba46ac20b02a5202e25a84da8fe3235427e44c5890a3154262880b0fe135ce25f8ff29ae3160404f87bd0f761cfc3d9884726c203226b6c59909f935a604e941b2601358e10386fb279935862b386eb0b5d357e04f858107d9356e03582509ab31b3c36b86b09aa319c414c8315060e07ac1674d4d84320cfa6a5c5812a4d35260b98d3c9a8f4af49e784d89a87081c0cf4d418422519269ec207034134e637994429a57171414947fb8de608343fd94589a07153c6814d298b025042683c6f328a132fe39494a283270ea465f87171a5636541c48d290a060d6c3e2882b1a0e3684950814503264a4269bc4852a123522695c0fb1aae3682694c029075132fe6948cbf1b2a10ec6d64cbf997e34a42188d949a530f3ca628d292a42392421c8e529a5339242168e3a9a370084a504ca38da2134c36e92951945345e00b83bc8e2f36641d48d1b151a36741a48d1701f61c5c6ca88590f8a20ac6d08d29252a4a42694cd17071e0e6c31692749a372a346ce84311b42479c6ca4d1381a615ca683c0df01ba341c6ce85dd1b15343e1c384769a0f134c26880d701be109c6ce4d038d5615e267ec02906b61f0c0b480dd0526513c9504cbfaa423672404c7230e891e3e3e388370ad50e6e2898da10a26363c270839b19ee345c1d480fb252a36743c788092a551e3e06f843129bd0e6e28985111b1e33a465f8d990a26138428584d309a213541be878f1b16345c1c3839b002603740a7952b254210c42108d9c99d303ec1d44ca38c9611ea62fd1e30e412d8e01885330e1a08ba417c06b049d0f6e1ce847687530ea41eb83da890f20041aa43db875200dc69e840f03ee1b4436e8d4705aa350415c864b1ab60f6c31b8d4d0572356ca8d8d51090e316415f82ad1a85121e2178d4b23ce354a1edc3611a8e103c6a0851304460f6c6ac84ff2a3635441a486d10dba192c6ad86372a46354c9488487028a0e1c5b18533078e20a46a7853f103917c610891dc87b754641ed8d4a8b0f089427f949887531b6436883a90be2328c2f883a90b0e0ae4159882f1c212d8e6ac8d4b1a1e353427f94a6905f20bc34482b31c1920be1598e048b0f17c401b840f0da21b7415c864b0b0e39646f586371bd607dc36e82d51b46319415f8e5a8b0f0acc36886dd0572192c207882f16c6546c62f8ce90b0e12c467a4ce9890a103c67483c51c7133a631b842b19e9317e6f183c5090a37825b1c1e90da20cfc15c84d119fe32dca8d858716c637dc2158cee96c707dc36e84d105b20b5462f482f83d207c42688d5b1a8e072431b8cff096a2e022f8cd7b075236042f88d850d121b6436886b1081e1b7441784b11ad2192c31b8cf4905f361420786d10dba13446b4864b0c6e33fa319c63316fd17c615a8d6c882709d42b943a9806e0f64a8c83d11a95013607385cb0ecd00de01b83c3006e103c41785f1082638b46b084ff078e35c401383a9009a0d62209c5f1006e38b46b0882f1af6104c6c2886716c5104e207882f0be200dc7168d611af62d8ca908d750692150465f84ff085249843e184131ad917c64178037078217c2026c54104aa016c013804c90034f8493a45f1877e103c27f8e2d19fa20046dc8db10686546c6db842924c21f243e28841105633a42e185f099d338b42078d1b24ea521c1c38ce91b6517c634485f090030efc207951b1a0e200420783bf2a36341c68d84ff1a06344c15c8e470b96375a68dc40f0a260ae46d64d13804e0d0c2a08255044a208440e920d0e5e1f0ca4784c324c1341e2a0822509fe341c1a188671caa38f421785c324d24982683c54104aa089427f8e152a56341c70d4cfd877e103c27f8e2d2a360ae467e8db11c2a54ac70d8e25044a09542a08d0786921a242e1920c99fb38b46898cfd1b7a18dc6d74cfd99fa341c6814d13870e0e241c78ce91a51341e2a08255004e13fc43d83590f9a1cd4260948e9a070ae472c4cfd84aa009ca8d88671c7a48d42e18cfc90cf0d0c21a886723ca498267ec541044a13fc1a183590f861f1c40e88370a4215b2417c40f1b0220bc2808d12905f20bc00f8d38905f103c01b8d8119fa346c1ac8e211a2633f41e38d03105e210472b951b1c82170c2158d070bed346e6c08cfd0f8a20ac681cd030a6637cc31b8d1385723982683c6371be5340e2898da899fb0e1c6748e2f071a34e25b1c3bf1ae118ce25a8cfc8c5f015c2a1805d00b636d2026c4d1009913b61c78818809b1f343e38735106e02342b8818f089100de3178037009a340ca8d8633079e103c5b18e21057213b46f987c323c636a469c94f30a2600c4682c38f2965340e01b83cf081e13fc01b804d0c66546c15c8d031bf638047088ddb09da170c217863725d9340e159804c99ab2dbc0428a6e8c670f3c3194b638a061404400c2b91c4918ce013801f1a4d18be1ea80368b0f391c31b8de28a87153c12844ed8da21b74325835909da0e1c95a452d84261bec19c9229260513b670b8e531b0638ea053d3e906b1013601b8d73009a029a209c2a7056a358c6c28227274501361e78d71004e103c281838906b21f0c8fd83d51b0253f41f2805d0a7e0eb43e388370f9a) (ReplayFast.packedGroup 6 0xdbc01f55ff83c60b52afec38929852a1e54482d9150d57ee0b88d3cabf31e6416c88c6a7bb264c16b89688faf13049ee43958fae0e52afbc0ed023957d61929358815b02b401f518b8a32462a793c01f00423c9a564cac905b22b7a68acc611a2940fe0198031207d57ce6488ccf05ba2b9aaf8c213040e08345445189a2de3c1c1c59188abdf44fc88f838f1dbd330e25a84bf198557b637b959cabd7146c1be55e98022475401f55e796aa12d465b55e58a064a6aaf1c5072535569627a95a4abc346441c59176abbf01a403381fcabbb0f441d055db80760e02999c60d06c64ccc22855d98aa6093aaebc07103f902d605a803ea81711c4a0555d588622162ad7d1d32b5e0072ae9c6b1056a1adaae8c2a70615573e08d9292ab9b04bc98e55cb871e39c2ae4c0170239571e31b91b29883049462055c5820a130c376959c9c5f197471755c380220e02ae0c4bf2abd4d669ac880aa63b12d40b98f3a9c63130498e8e30ab7f154c12655bd8c023562addc5eb0fb54cae100932aab73081c0b8953923920bb2adbc2db05ba3112adac6d70d9e1acc1ee86b4a4c30c4c93055b3aafa07543ce52618542498242dc6010bbd1e7608292c28f33232c16d895a8ea336a43ce8799102e1d4442d886d02a610e431e55b186c6137c3f4936cab5f045c0af44198832177aad6c09d171556ae27984f70b4552ce082820b09860cd43dc87bd0e9a1d64a5947db824a183c3ed54ad830e093a3aed4ad0eb956a61ce846cab4f0494abe55a589f2168a026c22700994be697c84daab47083472055a18a9215e2acfc17f06260a64183559d8402136c40988110e9a1d5ca59d4b302a5566ea3d865d10d61a3aa09d46702e2504a6b6c59d1ad956661508306ab2f1ba42f5863cab2b12fc08284d92b274be40a8559185ae2e9aac7c52b2569241e1a8834d1246512c483558d8d9e1b6cac5c4750ca1562614e82d0ab0f1b3c36d85ff0c9556162348465027e0e02ac1cbb705ae2e6aa58c351069a1192a4ad4b1292956061a885dd09f955fe45f84fca56b0b6495a557d841a041497d92a88c87199c0bc84968c7f190c35f863eaaf70604212557983020712abbc5eb0d1d55d610389f8aae7131c2554d3d9a7a1362ab8d281095955be0f5846caadb0834092955eaad705c43ab8d428fcf02a409787e68e1b44cc8a69127205e50143869486a7bb4f74a3c538385ba4e0a3f3c3630c2e1f9aab4c20d1b41559e0828158aacb132c9a947db8fb618f2ab1c2f50499558637984deaabf4bec26c555d85323e32aadd3dd0d255566097844ea5834b0426d4d3da47634f2aabc7d32809555637684bd09b51f9e3f383ecaaa7101c2274c6185ba0b5c6305551898214b2aa7c1272a7d553614c9448aa970a64a24954983d60b4aaa3c1251b515516027870f8e461c3aaa1c2072641550625584a5030a4a02a9dc6f32a7554fe1b1953d8c1a1142a9dc20d24dd54e637b84deaa6f04940a955358dee135aa86c52b2a194cce0ec83eca4df4ccca274eeba4de3baaa95c38f1d49548e0048142aa33183c16d8640aa2314ac609550d8dee16ac26f550b8d02208aa84cb8705ba2a52a6fc18b03061092a6ec42508d146560a082d49e2b3c548be838b2329532e10884df23b6030aa02c51928094cb640b87b309ae137c25781d32659532662f94fe834b081419a41a3a87e10920acc1a3039e06920aac15903a20552a59c1d5033d52b63cd8da8a94f12b426754a19922312c16b8ae6a93733c465382d918ad52668898ed3071e439a9e6c0692799201e3798806a92f131c358546583160c2a923d24700a93cb63078f2d1c51516e018929aa8a3144ca7f94478e1a14c262ec127024a31728e0c60f1c813bae78491c11dd5510e77d8f1707123bcaa19c03d08b60e0aa17cfd91afe4002922c60f024a4912a07c6f3281b083426f53e98e4e1dea9e6c1ab01291f4e3b887d324354f0e5e682dd176d4e9e5f082dd17754e8e16c8a968faf1f5c26f538b85f209429c1c20b26c14de61099360a2b30e341c79158a6c31bec9afd33525fd3c8e791804ea6b718dc8dc53598cce4972334c66910414d3600b8094a62b50fc2134807900e137a976c72f0ed94ad63078640a537008c94d52a1a4d23cf294dc04f2523491c40c528da556137a930c17f060d16ae40a88470b5549463e584ec9b0f361c088524b8b8a037414a5235aa1a0d628f3ce4529fd47767228358a3a314fc43d519b82220034046518381ba34aa730c85b0c7901361a4804c95fb089c57e4e5f8a06537a72dd5212a15395e10692509cab08249bc477d84aa1df209dd28d027521ee283887a9c9f1404a6544c5885213126a3c4b11a8d393601494c8888f12bc2234e418dd2544271fc4b3288d38c6103945a9c5f1bb4a074e2984124f0a713c67b26b53886107935e9017081c4054d69842235a26a4c4b51a91194e19686529c0b009c1ae476b8a0e1daa6c6c31b1b1937de19494969be708740af4deb84224a6a6f0c4b9262936be12a8dae9bb704f416a4dd7899250ca6e4c319285d36f6102923c9b6f131c9a64db589924e0a42fc67910bd36ce1a1926090b30d0c42c47858e021e126d8c4d123a1369e0c98da689db140c2764daf80b6150411f4dad8c5250326d4c60f0591368626d87e907d936768cd91b1090a468a6cdc1810951)) (q (ReplayFast.packedGroup 6 0x5ab62e58292ad5714fc1d656a98a2600c43e18d0523c65062b53c47300a55a96a9c93d508a11c8e3d187231056144c2808637029e534c29782e50176169419982848ebb036c06c80dd0eb95a8e197861f0dc95a8618f86b8a0f718743255077a0ee41ec1c68ea6a82f0beca0b569f8bb2175437246218c421b942ec846ca39b4734179569d8b9e1734372542b840602140d044b78cb612dc345530d82324b72177d42b05dd4c1698284d69bd302a49864de79bd2379c0fe569b8f7a205c9db41138df2044ab4cc61b0c3213f29edc20f05ae4f6c71456978d8a1a32b4ac7052c4d2356257852c8f73187c9aa4339824e183437a83390f721d343ff885d11aa5164219863caa7b049ca9e56938e025882b48c6f7276d5a3e37e86b0ad1b1bc49db8813102a2174423863b0d8e16c2b45c2dd25fd015622f803d0705014e30e846a800301540008052ad130df4af596878a3a1b9260bc5810b06305a9c7c429086a46ba08ac11506624b740fe817d271d5a1693b82709b1f363cb03403b80760dfa0b0c16103895a0e10791caad0314ac9154d71841e1be46b891caab0b1bc4ac2567f846a0432b3ec57907bd4cee04f933b018d59ee88e9139071e3b72b3cd67b2cfa59fc2179678acff3fb421d9678acfb10d421b8429056a3fc2b3dd67b2cfa3f4c21c82b522d959f6215842d056a3f72b3dcfd722ce10ccb3cc2b5254959de8bb842d22d159d6a6d8578ace7174420f5671aca645fab37c11b02c959b62c0884ca6bb027c9ae566b92320072b34c4f10af159966ad966504a1599e2a58578ac4f0c646a6535f8de2589a089c21326bd043657793a90f661e2a002c113000a0432b32c071039110361a483ab0fc61f84007840d0ec954c637b9530acc71bdc3768cbaacc312fc2588b4ea9a70084a694879896221e259ec671167958461049610ab13188cac4565f8c3e4652aa3c2db2a8d4db62c6936ca4c319d493055658cde5592b2ec6292329375e33b8dd6a8430c5ca1040e1869203823b3c2270ecd4f1e09293c6ac7f58fca9c565b8ad647941aa5593841a564ab2ccb4b096a3292b2bc4b5191d3d8e7b1842f1ed959562198f70aca746bc21890009ba31bdc6e89534a6271bdc98985aeaca30a6495c564f8a7e150482f564da57e2edab25c52d176d570610381052b81557e106955e909b21349a056479cce0e3c7a656458c06120273ac43506b939b673683891ce9465e1c7838b232d57962968bba909b2134b0f5533886a10a4782542d843e4f7618d9282a49300e49244fb99f6a3f0c2178fb8a2071dc4a7f4e8b9d1610ec21891029d1743a421990de95872b0c7418e89085e3a4a561cac3087610c47824ac39de610cc77446e18b8617e22d1c2071a79154e2408477026e11b20d1c5a32c820ffc0d1446585b22b0a0d1c4c7050209d406985a32c8e19fc05d86e30dc21b6ca9991f702ca035406783fb2b56068c9ee84651dd646349d78e8b2bb2154c1268011002e01c4aa5942ca75f13fc28391709d174ebc7388e8b2c8a3aaa9d7cf272bca3dcc9d79078a48f474c0b351b99032008c92351a5a2e646e421791a4abcb40fcaf1518da2e646348da95e51e154f766c193dd00261092918c029087648c2b23d6232c8d58262ee9608ac8f591c2d195332c93086c1ff9632aa671b5c36782b32a65591e1ff8480ac8b00949d7c54104aa016c9d7808aac870b6429656418dae1b3cae95495a92a2a6ab1fc6f72a4958f610395faaa5f1bdca9753238df24c8c9a1563b846a203c91f8aeeac731fa49d4563788e248dab1ac47724b558ce0af8165026e11da61fc2db187d4e8ea4a93a315512cf618a83088fb70b6c3ed4a87950e2cf2b17c20b05ba569ab15d43f08412a1e16e8a86ac5308d45775627aa7214aca9255858a5616c29eec6db0a365614af541a38dc61b840d153c3a7862a723ccc79927b958967f6842f1fad3eb615f8facabf305cc25a8d42abcb00ccaf2485b8dae1b6c42d55a78df20ce23ccd5f905ba1e62ad2d53526234c442d6550d846a098a2d1c5490dae1b3c13e82750502589c06a80cf01a60fec1ff83d5078656942d1851b2c46569ca869625049a58aaad3c31f28e247140be817b015a0072a86c5490aba15ec36d962f2c4a0934b1495f10de64c64ad3950c9ef70e2c7bd5631857e0bb2b17cae1197258b61068df0ab4f1bcc68a95a69ae704146b955a7988a2d44ad38ca6aa1b2b7ca868ad4a7a308049e85627850209d42a49627063e033c06983fb099a51c4ad285a3238a05f40bd851b007e0072b13c28104ea09f42a486d70d9e035406983fb07aa0f0cad29625049a589cb15d61902be0acc15c86b4ac530b549b781eb00ed589eaf89336ac4b1b5c36783150d6a0abca5656238d9e1b6cb10c6030c9552b695c94ad250d587e37c85aeac3b0d341a583a0967b2cf416b8a90a39350548e49392a7bb4f7446d4c6596120b5c632561b895e49e2b0cc1eb03e601dc8e956178bd6585625e9406ac2700e411845b3898616ca8f5c6e923d51a0e3418822ac23082c10089f898d7196c635560f89662d3ab06c21309bd582e429868aa45b11c4916560981ee1092b03c11b2515552641186810c7536ae14c9549060d28ee51d8dab05ba0b6c5174a3b94ae27bc16b8a3aac0b1bb46d056038422201ab00c379007d28de3068a3686df) (q (ReplayFast.packedGroup 6 0x24849da9665030226ec0bf89732dd209f44c556e986960d3c10986fb265e251413d89bd23961eec42383df0aba0fecb0f858113554ed6b3281ed276a262cb7480d311515ba637d80792dca176a9dac0792cca05fc4b980d311524ed413c8921128a08d49b983f913554dce9e5937315dd4ed6b3281ed01a622a4b7289bd0dee084403c93b4adcb0d341a7809d013e5b92b32d6652dd25bd66e4898aadd31beca3896e8ade30d341a88125024e5b9ab32d401137627042599665137e5a5495f898aaccb50044dd89c109665bcc469820d10da206c3df96652d16262ab32c81110a6599235dc0b90d75599610c96f112e650044dd89c1096613e44909665286241c44de823504f22512b78d6f113165bd400c84f904e6093ab7ac3090d96589ab78c9c12de65bc446956f3842a046c0e356f1a80226ec259852d05ba0b5c4df89612ddf187c14c82d0addb0a645d246e18a121b82b75c34b069e0f7c2ae8e3eadd322a4b4dd69b2d055b9e4b0944b13715b964d586bb1289515e13b824e82f705ec08c81c6a3d708348f594572a8d5b8e10a9436aaf30854abc56e182f24d3a177c65d05dd5b7e32387088d4704dc23981628d331a8c34c86e4adbb08341098ade89c7138c1d543958dee14ac1ca56db897e4c7ab6cc4c1040e4c1ab6bc07307795b5637696d48a9315242a586e4a88b049416d9444adab02a42c68da0aa7b1ffca9e56d38d96177ab68c7e526d95b3e2e88424ad9b1b6c3678650ad9717f427e535ba6b646d271ec7051c7953d638094f4ad93155c18356c79f3e0ad47c956b78572193ab58c61d08d15ab60148358ac3714242819114abaf140c2899234ab9b56647fc82b32285566615c82b51f8d2b663a08ad8a63704dc30e847308d11fa604f931b0fd25a42ab0c54f1ab5556e1089560a9ef171414952efa5de0012400c38f100213b2a60d4c129ed549610e91f4a747445c9d18f5ca95f0fbc6ca4e518c8a11da725c0d7088a109a701c0750ab2093a6e5c47502c935de25f852c9a5f0494a5795468e471c14b5b42ed82e2203c40887a90eae550c12a82ec83f3380c0fc82a71b9507e67018ad303ea07e40f381ef056a0acc7288d771bce037415f8d2b0f222b4c1988d2f0e46392aa91c4351c0908a60b482230b8a037440e870b045234aa9d5c4d32755175e2eb82a4a92305c417641d38b86037ca4840cb9a2a2c12062c0c503a6032aa5bc327024a1d829bac5e90aca1a2a57dc1eb060d1fde26d84430fee2042545c3d90d6d126626d93cf09311d069ba8aa104fa279c3a08a8b010a09cc55a93691ad22bec70e94b6a9df0e741fa54b7959e12bc25a83111c4e2bd2a4ac6f32b9951d633a9598a77f1634b0253b38ce21cf29d6c503071e52da3a0d3751b922bec3a08af90e0a086419f830f15422b3c139931715691d0618c8aa11b922bec37482192c4e1c1c57b82730e822ad2988d31126014e8e12a9068a29f453c12a9074a6eb09fc57b4741a6ea160c2b3809d04224c5c3a093a509b62b3c03c961aa6eb09f44f3534983a64d24421524983025594265922f079a07228aac5e10d693ee626696a09f63092c03795d69cb3180c3274e3d8c3e194271ac5831c5b1bdca9296909c471bdc9d94e1d84064dd224ec49d083d386e7458fb89bf35824a254ddd880e51626e3c0e72d5936e6a9181fc9af735eca4a4d6f8a0e140c28491be9ad7140c28491b69a4b3ec48aa4ba58c3e0b4a14dc29b059d2ab69e281c2852353bc117428f95a635ac6e38e1d1a4a37742898031057e08c43b78793155a0a3c14880dd0b8a35bc15c8e22955b2b4c70e85131ad6371c6ee82bf1a4a00c4118876f0f262ab46fc82b51a56388a556cad31c3a144c6b58dc71bba0afc69280310462478c414876f10822ab4369832f0dbe0a3406e8d6f0572388c32586370a022e942f993170a5d2ab65698ddd1ad6371c15f8df9056634946ee81f503ce0cbc1988d6f02be053c5564da3844600c40a794749af70ccc9d14d578de65a6a3f3c58d0fcd355630196b09a670d549748e4e8527144c15f85331052478c0b4823100160a4a67bd3ad291d018e6ab8e1b00c65b1c699406380c60ea46ab8e1b1af610c471e8e5880c734cc6ab8e1b081e140c1d4802906b21f0c67b83431b46018c71a8e2d078a36e46aa8d09844a016c38540639b46355c70d840f0a060ea401483590f86478c67b839b068634246d3822328de08bc385929b028e053404e805d00c64efa71ed5211c79392611192489aaf33a46ab8e489af710ec217955b1af5368e0188da2ad8f0e3c207555baa3638f2370c42f1c0a4ba43704dcd81a6025267bc0df01ba373467b8e3ca30b1bb4aad4fb1a31e10bc8c244178b86105a7d5d6c71f6210bc7d556c7887610c485e56c58982081ca035229ad2248a4ad353f189724fc2402c09d277d1afe35f86bd080e113c24b87fd900a1ff2b61c3310b3e1b9298fc207263d5ace26393fa83130624b5951f1826e47c2b60c2af060d2b1eb6082dd05b22b1ab60cadd05b6310ab5fc67309fa0eec25556bd8a5618eab5cc18b26ca108cb5c56bb83165ae633d8306ad6f087419f56b58f7e472ab59c18500395ac637e864c9e5b0b6c796536583164d9233bc31b067d19ce339867709f95abe2a5854d094916d62da86e482eb004c08e4061a40e018412081750e15) (ReplayFast.packedGroup 6 0xe2c7b8495b891e265400c88cb099a0252465c98b091e26542bb88a32e4e5bdc4c7807907f208442588989119623bc0b98d3c919701e4451848f132a102449d801909f2093c48993b926e608d44b64871813a1a2e10880c6891f3e5c477895b09921a2c9968401131e256c46586ed1146084426d8813101e206c3a6848f11961bb4451821109b620548ec880f0f5248fc204893b013a1a2c43885051f2e5c0c19483411322160c2b3855f1ad2495406488230a2e007c01882c7244253024adc68b2e9a232e7cb88ef095e12ccb8a48718d161574376840912765c3437688711146084426d88130e9a206c40796ff091f1f944518211081224ec04e86ed1f2e23bcb818329069a0d44a5884c91046263c1fc83fd2e3626244c1899307d656c44c6944b2636256c4658e29296e0124161848f1d315bfe345932d9322159c48948718d1615743769703081224ec1a596ff080226442c183fb13124cb44389262ae9b1574376840912765c36b7b80792dfe5d3445156ff9f2e024c477468b9f2e23bcb869401131e12cca5886ed2e06102449d83290d1659f6ba788248d173e5c477970d2802263c259967d13221bb4b81971b1326135c40888530d161784b7f570da96259f44c886ed1f2e23bcb81840912760ca425797532e1a1a2c4c985e12eaa203c41196ff8c0e5bfabaac4af0dda59f44c884db042210044515753895e1bb4ba8c8712e9f205c26b574d813a506e108941b09b559f6b3e84af081224ecb94c5831ba159f62d28f9711de50044c784b32e5219fc7cb88ef09f20d2c1a780932cf95ca6204893b0b065d144515703869e0d4432e97029f2f52c47cb89930dd25c6c204893b06520d3c1a882070982136c4078817104a51ecb8154b1881224ec2c1858d13220fe44c453cf87f626227cbc4c1040e1bb41a5834f06a2262c9e7936512da05c432e84db280e203c40887a90eae519c2d98d43050e232c07d843308764b6486f895b057e3e5a9e7c98b0982081c0c7867f00360d2c1a68351131e133c6f0898d2896187498d895b2962232c08e812508de04147ef8fd713060e2caca4de18982081c3768de1279e136ab90d7212e5223faba5c4792a0211b2204c27508115d261a5834f01265d1e26683deae8b08449895743869e0d440b98171124e4d94486574191ae4d94464573f869e0d444b7936513355cf63038822ae7715742d757398ace51e244dc89b289622aab9bc1e1067d5cd637984d6ae6722a425f84b12e63224ca0088acae5f1bcc37b89d0ae5b08446f8440984e61022b95c8e7289623dab94c4b5139d5c9e1a783512a0d5c9632e96d8ae4716046f85721898212cc47c571f898212f447a4e8991ea3a24478571d88de1874a58571b869a0d44307860d12b6512c4c64b03ad4618744ad898d025e2c0ab8cc21109b25c5e40a91d927955c56a00898eae1b13244c7898b0bd612da98cc4af09b1102613b8408a4df44e48a284292245221e9af8992881326448ce898911460974b8684030dee08442c0888706820d2c1a7838724de18b4b0e846f08ea137c98c9411131a232c4c58813101e20542ae8041008a1fe43f291d9108e357c9e585b106ca01e402e84ff0a6620041ef8829095e1c2c07f8409087d49be1c386f7042216044438341132649bc0a2970f131a183426f94111026203c40a87ff0fca47646af93cb0066017400f80510e42262cb89c70b2e2304ac204844eae1f0d341a8813708e2119a937c993070e1bdc108834b069a0d44465940f101e1f946af83a108f61114a25955724de256ab86c8a3132246744c4809f2e1708440649709a3b22054b485707899250028cec5a123395c0e4b6865b26ca263a8cec34d069e02e41fa518986960d4487190ff085e444270cc1eb03c6071a13cd6651c3209e48ce970323115c161a583512df95c0e1a5811b22425bee1a6835128ae0e248c384311fbd515e8d484311ff546261c3834b069a11e48c4519da33a09e41a683512df61c0c30e846d03d6078c0fa81c72dfe0ac4a009456ae0344341c78ecea8af018c27d801909f216dc372867d28ae0c0ab7fc7030c955bee13c838709f60d2c1a886052df61204b7ed1a122de10bc8d956fb89f618141a683512896006c10a811b038e05fc15282baa33b16ec8ce51918d724ec41a6835123215bae1a58351234245bc2188ff2a33b0d2c13c86b9070e0d3415c8603252612048c451918c06154a13cd40106960d3c25e84b1139e1bfc2bb83df0d6e01e404983f90ce222b449389af12ee457c4c78279129208d49b9515f8df65a6a70cd665069e0d4470c84bd096223fca8388f89c330d2c1a691892cca386420088930422136440796eb069a457c77b838f2321457e1fc88f3069a0d3c1a8838906c623dca2588e7064e46a4b7d919c9c33599420088930422136440796eb06960d341a7835122de459c8ab915f1c325bec1fc88f2adf70e1c1a6834f06a20d8c1f188f7289611cc47388fd0aa61bcc30786d51046129424688f8add7006c08e84011d1322e41a5889300923a247808eed08623a32780c42d08523a0a744c34b06a23a2478084371dd150060c09400add30e348ab566591ea4ed69da9665030226ec0f696e911520844b7d96eb13815bee10896f70aba15dc4de86f726325be61a6834f0af616041fa89aaadef0d2c1a783deadd3))))) (q (q (q (ReplayFast.packedGroup 6 0x26fc4e684b107f226cc1a5834f0aee0f7c20080792e3222c2226c9bf139a12c41fc89b3069a0d4422684cd11fa081c0b984d9101e206c4d38409018625543c283290152236c4ad871c934f26fc4c6c4b1257d25a636a83fd0aa511364df89cd09620fe44d984fb0c0a2754267865b080222c44b48d41138e204c40784070ffe200c24b81d5089a0d8c1fe89a692d30d341a8944b12d2196c4df84b11162350440788031fd2125c0b5817912f65d044c6832d09f20d341a8831307fa12042a98215240a1b54a0f574192d203ec08d88db2ada09fc3cc4fe99a82203c193865b0dda26fc2588fe9042226fc1fe9741085e501aba0c1bf0696367c88f4fe987f226cc4df834b069a0d3c1a8898d1fd210cc218916322b60f8c1fe88230c0e154a7f4c9bf131a0fe44d9834b069a0d3c1a8974107fa154c303882307c63f442178fe8ae830d2c1a68fe3085e3f3a77bceed1dee0e24787463f8c7a18fc307895cae63030c3cc852cae5723ec71188e4ae4f37240615703aab620548ec821106960d3cb93893d272e388c03c970313415c9eaad881b0f7e508c204553f901e1f9440987ff2a7e0d8c0ec83e8ae371bcc4055715864a0ca449c570d90261e6c40788932e1a5c5438e809f013a23cc8ce88e4ae2b05ac0bc88e928925534143954711cd5c36191832908122392b81c57707bd5bfe10082091125235e1a683510c1a235ab7bc27f13a60ccc204895704fa24d445b8e238422388a4aec95d0a56259ab75c4fb09f213d41a683510c1a183c3f8944b118d5a6e376969aa66b084c376933524a55b961a78351104651ec32d893926ca2522b35c6ed0ace21a44728939098251e2b09c58326bd48ae20480c312ae09fc91589d2ab631634ad8560b85ba0692a87c34f06a25d024afc34d06a2257ca2589ac91370d341a8889a92b752dc093895b12d1241e10384db10362414194809d1e7652dc0938906a9d30e348a9493b869a0d440938125127534e6379834d06a218f469c88d78c1e24ea19ac33521d60b7446b4937869a0d4449b944b128d53661a683510c1a183cb9554cd86060c140f086cb067d530eb4580c2a963270ca258964a7c3582c40853cf8cba196c4bb533b812e5b92997c93f07ee24f2996c81710154a468ce8944a3db160c4d8518d87fe0ff445489bd106a24828c5c97526ca270a875c65b0dde1a3a7f2c08529d134f61a583511a7a5bac216843722c934f61a5834f06a23f547f28feb1fe612142148d3c9b8f14242e28dc70f2e215ca66503f8c3e0b4277ac2bf1dea371a77fc40912893bd63c891ed13211e5601287948fb31f64a7e4e9982fe0c0a6ced7172d213666193832305bd355619f87989a7b26ecb9394012e3e2702682c6ed2639266e2d283e10805265e3768e3091e3172ca6c401586960d347758014919b0c5435a40159a7a233400c801b002a5874b3582bd132e13e468288f115f625bc128899b055a0abc6aa499b869e0d4416882cf0d9a1b5436d81e303e6129419f82711336030c997893c95f70a6416882cf0daa2bea682c3d506960d3447890eb275e20643e191e3204e53cc8c59418932f0d341a88ef51dfe3c2474d85030a2200e411887710f960d641aa8027085239c41eb8f06919b58744ae88cd1d9a58741a583511d360afc75c82ad055e2b0c4cc48cdac3a257469e961d09f20d341a78351207e23342dd83d50af25c9c4cd8d9d1b3213b42888d0521fa43d4242910491e30ad41598d54919b587474c89a1069a40fc00c801b002a59ac69e802306960d3c4cb88cd07be12bc87593af0ace20644d487cd07d613343948999133623c4028810502e61bdc0428874a1d744247cbd1b5208e3dc6b5484ec932f0d2c1a695e32319233603c961d1342006405d80952cde23341048f71233a10244cb86f905ae4cea7b8c9a10032006c00a966b1c4624f274cc0192c3a34f41a685a504fe0a040618e99012a59bc46682d7220e43ac28184ed27c2530a74cc34b069e0f7c722c4af257d35564c689989a7b0d2c870834b2c3a006c00a801909f234f420480c3127a59ac1279079046a25bc186911e9a7b58741a58d3d119a0594159911e9a7b0b5c16e895d134e006400d80152cd613e41a5861f1aaa543c4d485791342159c8b94b038b0616044d9919d12a926569488050932712146cb49918a32584a4c7c8191c8a50124c6c34b06a2262e96991751ff210c48d34989856a260e15c81ca92db1b54359495ba896271a49dc96b28962722489c4af098212ccb9848ef810a4e5a465c327065224da443c32901524c72247c387091e100c2e3c27f0185123e13e80c2891b15746e840c3891e265406183eb131d030e204893b11962624054858d0b8e23bc103848d01860ca41a6835102e612d426c880f0fca4db438e8363023e2634200846d1322187444348cb87f6030a2e3c0c3279e123c4ca84090b8e232c4b645c7881224ec054858d091e265406184012e9226442ae86f7122608d42e382649197006427c88a3849e4ee2246c0c307fe260a1f5c4c72e4d030e2048285081224ec451809d091e2654194834d06a21bfca5888cb095e133426388ef131e080c0b9895b07f20ff44c489832632203c40a88170fca1c748ec83ed07d6047c1b1898d09a611b430386d50db62c0c4c986f3104a123406180851225030e1a583510186) (ReplayFast.packedGroup 6 0xa0c057970711fd068614189cf02f225ac05788ff034203844e084b12e6a203c40d87a905e609ec3df856d88120b6497f427b92ae08d449a41a1869e0d4432a86672a06273a057c28301c20d3c1a88171015e270425f86f3040e136c407881110361d5c3df81a10caa199c4e784ad03d609ec061819f0f3a03ec6f988dc84f7038414180af040e1bcc4e084bf09b6203c40d87bf034219541a783510cce273c25688110eae4b5496688dd034b03ec94b41a1840e1bcc46b8325104606844ab91cb081106862c68583136a0fe44e940af831e5c7c10380af0e1e26ac19b80e10dd21f5c4a28409034216042c285892d6a1c3c4de840911120384374865d02e20d04439868f10fe51e42f1882104f620dc4548fe50ad90686374865d02e20c9441f959b0eb61efc3d885e903424b2c0d2879528cd1f5e32e83250b1a209440b84da815f02bc387833701c21ba432e8171064a0d048ce83fb07f2251445489bd040602742c18f3b107e566c3ad878d0f6217a40d092cb24aa099ca33805b004a036411e822928e502be387833701c21ba432e8171064a24843eb89450812582c7f287b51152208c05796f904f626f23ebd6f1040205c4a2e87af0eb237dca1589ab07f622a2387c65d01c217acb6244678e1e0142141c3eb05050e9e378852b1e590cde070834d06a222c2141c0e1066e0a0c49386f307f226bc1d3840111590e9e9db880f103648fc3df9683081258a44a44283866e0fe414183a707fa23d425a8999257e123a1d3c577099a5d249da88a9063a457c06142838aee0a0c26683fd002a0c7c8c842838962038443c86f307f2199c192834d06a20a0ca6c88f311ee512c4739643081223942c6967c85070a0c96784088507038443c83f9002a1f5c10380e10de605e4333832508ce0a0c1d3446781c25c6c40d820702f2119c49f8937013e52dc447446781c21bcc192834d06a2027498e811f08ce257c2c693590c0e11b43c2847a88cf5c6c40d82070de605e4192860f296e4d642c68785119d0e9e453889911361e14054858d248a224219bc0e1069a0d3c1a8972f066e26f44e5887909622714a258967074e15ecb2184090186253c2c689b107ea0fdc0f984670ccb1e1424043a7869a0d4443c89c52896259c307866709620c94b3e4337ae5e19fc19280e106820e9c4dd888d0b160cdc4d7919d07f62524456858304225a447118e35101e37c4290852710461984332920c866f236c91f858111fa583440d87bf066d23f6204894901524cf449348db8b02203c42192a92d2223e4456973b2e9118c608f96068c170494995440b880e55621d3d72f01c2102c30583fb074e16042c189ab127e21e425884092c86257a1d3d72f01c20d341a883a70c6222c6306860f2dcd18c6333832510464d6440788f52c1a5bd21d3d72f0816182c33383250962135c1d3880e8c17199c19280e1115221e4258889b0c1e1264411880f2e6912662c08583114e467444c440b82f2199c19280e104225a44407840b0c1a351c24c440bad22203c070834d06a2102c4dc944b12c2183c24cc8230b02160c94889aa88175a444078803042219fc2588499092e102c458888b0c16183c41185810b0626b48ce89468c175a4440a8847101e08441a088fd104616bca93860b0a7e149c318920d2452388c204893691635a4440d880f04220d341a888b111fa208c303846d023e1d8404e809f11b523f62c0858311b7257c8ce893691635a4440782110c1e208c2bd85810b0622c420482d9245122c6b48881310ba206c108834d069e24fc1fa932f012e563ca5b80c3111f1e1446247d7a59e030a308c5810b1a253a2c5c34d06a2183430794b0889b3dd47bf842f1f0d0f9690494f081c31f5c4478341069a0d4422689d12e5e2c0c2c5880f102a48fc3f291d9108e236c411860701c2255447e88b104224954a3e809d1c6a150400a80c909fe143c2a9838707ee14cc4d9882926da1f3c40e86112915038644789bf089a2744b978b0307ca27342c588130ff2203c3f2881523b2211c40d87bf081246744d980e1116223f62c5880f089a5cbc4e88b030fae236c1d3c8230c0e0d341a8801507fe154a070c2130962569cb0f93cb013e357ca089527019214441d283a709fe007c1c680330a6621dc4008829029e038421f48db937e0f944e684b111b6102447e8deb116123f646d840907ca2734333897b0cb627542c5881b0f7e11344e8927d268623f246dc3e5139a26fc25888db257e030a46dc95507ca2734333897b0cb627542c5844d13a2223c18888db1162256e10f928291b70d0471186128faf0c8c194840912a9162e4df83e5139a12c4226972f09ad0f961f2970711f90f964df83eb13aa12f41a8834f26ca25ec32e8325090611344e88b032e5e223c1a0834b069a081c9548171101e2044a0387d71c621ea43f288230eae17bc2f3855f2726181c965801500b6154c219843b07ee45a48ae915313660f949f6444d937e223c1a0834f06a21694226936507d625ec4ea86ed11b6132447e8207255205c440787d71c621ea49c982550b15236e22683eb13aa26fc25e84fb0c0a0d441a7834d094a25a4b82444d87f226cc4ad840912aa163419489cd11b6275432d86ed089a26fc25884fb0c0a5c141a6835107fa135c2a9973d101d256e46d89d52d36100445848db889a)) (q (ReplayFast.packedGroup 6 0x3940708279114a1334b814279831e039426683e3063e09e21f1c0e5003213e4201919d11460f8a1d2c3a508ee00521d2c36301ca006427c834d069e0d4409b846d0db60e94201919d07ea0f8c0f6886a874b0e9472285c68923038437a863b10c20f9e40b9734874b039400c834b069e0e942bb809507bd0e961a6835106c604dc23686db069e100c8ce83f503da0e941f1c0af01c225bc4bc889d07d224e21d2c403233a039400c84f910d50d8e2408014866b006c08e8e8885070d3c1a888ad26ca2272134c34f06a2462a072c3a504d2102497a80e484d3038407283a5097a5cd41b1881110a60f8c24883e704d20b7440d87bf102e0a0c07086f304260c8c057834f06a20cd449c88c90b1a4d5495888250daa4f3c25682ad252d0cd61a7835126ca0a649588334892309a407283a5097a14b2134c3e301c203941d284bd2e6a204c42e826907ce565a134c3e307ce030c13f826887cf0d341a8944b015e0384303860d12ea005414c936308f509a61a6835107c6512c15e826905be051423d801484d3038437980e5074a12f4b9a881310ba0d8c31d828307c21d6c1f182bd101e1f9491f881709f618141a783510f421e8c8f191fb07ce4d9424896e5104a02a49d4936d0cb6365c4c8826889230d441948e431292101c49b43e7815e03841a088852e2a25e441285270a42196432b881e87c7038407283a5097a5cd440a88471026217405783e312b2183cacb82d90812030c49c827f12f221a448643e381c203941d284bd2e6a2054423881310ba205c3798283069e0d449b283e3064e183cacb82d90812030c1f388250cb609fc4e58d61124d0f9e13f861087c70d441a7936501c203941d284bd2e6a204442983630de60f8c4b243a586c603840728351069e02bc4be9365139e12c4b9a881310ba34e43ff88d709f618141a683a512d6512c4e484072356469c22784cf0c6211ea1d2c2d92dee030a1b1c0e101ca17ac1a8834f015e25f49b289cf09625cd440787e510261ffc40d88d70bca17b4379828306820d341b183ff07fa22dc4e98211013e357c2c09351074a0f9c4b5944b05322724203836528b2113c46e812b26c61d9c36a90b92b3e133a1f3c3270816208c4e484912e1e52dc46e436381c203942f58351069e02bc4be9365139e12c4b9a8815108e13ec302834b069a0f9c20088b706c6512c4b584930c6e462470d8e8b10e6133a1b1c9a90506039427d860506960d341a889c908ee0d8c692449391ae580c37982d924550f9e4d480e101ca0d441a780af12fa4d944e784b12e6a2054423828313a61604ac2428381ca038414185eb092626d2141c28307ce124e8ce80e112ae0fec1fc83f7116e274c4d483e98a5638d21f3c0e10de60a0c8ce80e5015e0d3c1a884bd2e6a204c40a885d108e0f9c1fc83f72e7e0fa49b2858b2d7a272a1f4c0af01c225e4b40893887cf038407284bd2e6a204442986f307c7196c347428381ca02bc070834f06a226d44b886e926ca12f4b9a89af1026203c40888170cb61ffc42e880310a612dc141895f0c1a101c19bc44f03aa4c2a141c6e9064e183c31d88252b2e169c16c85c71361039605780e1069e0d4419b897313824d9437489bb0cb622640728283135503961a780af12e60d2c44788f506260f8c88d83e301c227041a8834f015e25cc9b289bb09665cd440787e510064d3c0eb83e90cb6124c07286e9066e22644118581137a16242c2881310ba22241a083e70bd2178c40e87650f861fd41aa953f08290f9e07089c10dd20cdc31d83fd071226621f1c88f11ea03844e08351069e02bc4b99365137612ccb9a86e9101e196c19b8899104616344a28409062616044de85890b0a2044429888909f618141a0834d07c60f9c453889b11623f8c8c783fd1b3d22c607086e911120d042f485e3103a1f0c1ae8e050046532c13a88a8914f0d2c1a69118913743ac2f485e32541223e1a8834f015e25cc9b289bb01c2270437484b32e6a203c32d83371132208c4088757100613ec302818f243a133c447489986460ca477f488f86a20d3c057897326ca26ec1d284b3111203841a0834b069a16241f19157232617a42f1881d2bf21f0c79e4873869a0d44a25896b02362374b9a820d12760b6c97d47958c1e1e52435c24f167920fe30782d90c791f5e0bf83172de51c3e29682d92a96259213dc34d06a225d4a258958839f4484217913683431b5435a40af84f602bc07081a111ea17acb8f86e90cba1c3cb0b868f039e4732387c0af01c2068447a870f0812239411a88e28adb3eac857427b8ada50040d080af01c21f5cb3289bb096609ec4b096430632030a3ebc0e103421ba432e85eb097a4c123cac2db2b4515b625780e103421ba432e8325099209ec2b680e1034217ac25786e90cba4c123adc61123da24fa387c65d0426585a2b6c33712c20a0c4d5974f0f7a20942c6856d128909ee07081a10dd21974192827b066e0a0c4d5974f104a16344a292bf08110a0e8ce83fb07f2251445489bd2d22160c92e427b834203842f5834d06a2512c15e86e90cba09ec4e181791246585c347821310d610243d4938d126d09ee0d080e110f218342f586e90cba585c3478211042621ac456840928f60fec4a4858d135d0686057828301c20d341a889c111fe0684a2589c910f25c1c4e741a18342) (q (ReplayFast.packedGroup 6 0x241c9b4894e866b02bc382833f03c65bb214bc409018609e4057870501ca03840e888f51196258409280af0e0a0cfc10f8351069e4d941738297066a273c98e827f0dee274a19acd0504fe249c9b489ca852f22dc682828284d3187c16a41d1861a030a072c30f1a99038613c80af06a20d3c9b281450c5a006c1a5834d023a09a426780e1020a3fb47eb8fdf085e4a94a2b96fb0a0614447cc80390a6620a48f182af1f5a08c2070c01b028a047413c8351069e4d94061830d099e34f40578705067e087c0ff88ff11f20cd4aaa846f102623dc3ff8407024e113c30b8afb11cd02be07081d1015e039416e829681cb0d441a780af26ca0d940e8820d01c21bcc0a280e500360d2c1a683a5023a23d4a6c88f904d221b4409885d0c7a4b4c240847b2896239c09283ff2e190e96057836501ca0c5c1d284cd2cc90e9605780e528420a1c3388351069e4d940e8820d01c209ecacf83a512ca1ef4258881710d90e9607281d101c23724a61427b841a1bcc30781250ea102be1b281d1041a0384379814501ca02bc1a6835112e623a41d283eb099a25dc258886d10261d3442e83e302a603ec69e847b063e111470c827b08da183c36686d522aa18f21f1c1d101ca038416e972686cb038437981d101ca02bc1b2897325520fac40989770ffe0e94abe82db1bba09ea1d2c1d1015e0494093827a86cb0d441a7936501c21bcc0e8829705ba56cc07081d105ba26ec25a852c86c71ad41ea86b2852f039413cc0c306221c042048671003213e419f81e1049e0c220edc21f067d074613c83ff01ca0fac13c8387015e038400c84f906960d341a7835103a213341b18365110a25dc44e88c9052e094437984b104225c3c8cc918722ce420443689750a8e204c407860d0ffe200c22781d5092e197c0ed843b02363fb21b2c0e503a2133400c84f92772093c20483330ce20d941d2959f2e610e963eb80e486cb03940e884cd02fe0c5c1b180af09625bcca874363831e03940578973062e59920e8c0e507d6074413489bb096a23d2134c4b1097e23e20e8c0e507d603840e882690de621b49548211112509a607089bb2e3623d20e8c0e507d603840e8829704d20d8c44c89bb115223d499d94951aa225821b1c269088a074414b80e507d602bc07084fb09ea101ca87878501863544315870e868308743808311067d09a60e882971026217413c80af06c65c3c134834113710d8e07086f301ca13ec00d801909f213d41a6835106c50d0607082790de6074414b88110eae204c42e80e52e1e22ac47b817306820d9407d878501864a5caa6883f12c50d9613c821101c21bcc40a884710221d5c40787e510261fe41c380e50cfe110c0ce8081010a0ff41fb89c5135a027c2c085af23a24d421a0c2110866067a14bc0e507d609e4057897312ee2324203970f12e907464088757101e200c40987ff01ca0fac13c8387015e03840e88973110a23a44bb88c90de64fc4b8786c30cbe198c4ba844b03b60f8c21d95f883b721743fc80e10682076a0e8c81310ba039407084fb0036006427c84f5069a0d440e886f3052e0d8e3f896eb023a512c46383630c7a0b643cc84090e020c446aa81e110d50d8e46388d30bc2039418a867101c200641a583511c360b643cc84090e020cfc35981e1284a2cf214bc0e104f2074437988110eae203c4018813070e0394057834b06a25c3c45589b904d223dc108817327e21b0c32f8663052e17843c280c31aa2258c16c8e8b033d0a5e44589b910ba1fe407280af01c20d041a683510c7618f4220843d0a06040401483590f0a1f0c0618169103a0b6414b851112c60a6485841db8c76110421e85110a0600a493f41d181c21bcc0e880af2a1e03941f588130ffe0384306844f025e259444689bb03b60764225880f0fca1fe413c867f06820ff41fb89cb135e16049a88365104615141b1844101f64a5caa643638bca17b433441d181c21bcc40987ff0c1a113c0ea880f100603941a88495092e151432f8363074a074431b83152271074607085ed10261ffc306844f025e04ac0e8844b088a206c3df885d015e0d0432085110ece005413c83fd08f603941a887852116030c14c95a712cd1006011899487c71fe421f80fb06a20d2c07085e122d218dc70d43a584f2463447a4363901e200c40987ff01c2183422781d5092e197c24a85450de6112c42e8279070e0d0431d851106c622241d2850324d20d521d2c0e506960d448b691670d5a44721b1c0e10c1a204c42e86f30ffe112c31d8511101e200c22781d5092e197c24a8545025e1fe40728341088210f4014850306b21f0c40e8d51110509e613c8363002a0d341a8855301ca0f8c1d284810f0a0d341a8847728961b3430380e50aee0384379867101865834409885d080217841ea88cc880318fc200863a87c70a0407086f301ca0e94338834d06a2005423b85530902512c30386cd07c612bcb9a881310ba1e1418a80c30d66178431f849108030b644ae43e381ca19c418a86b6874b0fec07283eb015e0384474897712de25c4b8d8813101e1ffc42e87e5091e0e941408978874b02bc07086f30b02563c999827a86c709e407280af01c20d3cab283fb24fa5d24200897312ee25bc4bc89710aba5cbc25895350a5616042d5427986c60e9413c80e5015e13343eb890c84f3) (ReplayFast.packedGroup 6 0x567c14c88a70fe123ee10b92b691f3085494b81c289970864380831d030236c426592d091ef02dc00e48f58422585a479c21125d523a6a5a836691cf19bc35948e5964e2cd45a487e716991f4e32d84b31046203c9ca45378db61b3c32545358fa62642270c53709c214d2471c51b2d0d1846308840a802b0054b6548dd802a5afa339c0150ce5062600a818891b7005455648d9802a4f1246bc0152d31234e00a930c822b005408a48cf802a491a466c0152c31232e00a95e8919300549b748c7802a56ba462c0151ad922fe00a946891730054a2a48b7802a4892458c01524e522be00a92b2915b005494748ab802a4932454c015248119b600a866c914f00548ea48a5802a474a451c01523ad007600a801c89fb005427e489d8a5651da351c6890add0ade30e86a308e60adc326486f8a0e21ba44dc4b51ac5226606e85c50ecd225e013835691272b4c6d381fc9123081c4cb488f8dde5a0a2ecc213245112762ec849c911b19bcab9488b8a12548a33bc7050ced0a6e09c829a91131becb314885862a5942441c01525b92206193924490f7081c960487384025652435c227278d21861998a868b6708042d9481f8ba2396a3fec2db1c510dbe05b836e8feb1bd495a47f18daa0b4a3ebc5070ad50d3e37b834e8f33160c42642c785e20b1c179478f804e523a3adc2d1059e1b343a8c1e3067d1c3e10c93c0858f08f4163468d843a4a0a334cf8d08f5198e09b96a68cb30e7cba3463f83e609c2318c20f2cd918463fe92bc8bd303746c345c78b0216ae109884c8b1719bc35a45858dd6159c34645298dd65ce224cc59b04e1125e36a86cd061a5cdc1834495861e544a249c38b0a12008c15f91dd1321123e2ab882e887b191432386e48813139c3c7434b886e10c487f40e18c36147a061c5191c9102be011887a80371be4a94401980323b5c1c6912280330e2c1c48ee2802b125c00a80c31232006c2c28408802b12540618921018600540578475117e006437b80e10696041425f959c869702bcb4a88e301870054057834b08ea124c057834b087a161406184970032038424788ab11521bdcb4a81272afa224a247c0af069610f42c280c30812006407086f71c46251c4a29695024e55f4472434b8b0a102424b8019091e0d2c4528e231279123e2c280c3092e00642498499091e1e1445b44998186102400c8e23128a1e14a04895689271614249434b815e16140618705092e006407086f7041a54e440a91d9069612642478df1116e157418d860312da5a4a27cc61f074912de284835a8927030c00c8409118a388c13e8890869f08449cd434d8dee51b21a5c21100924ffc9c0401b803203841a5834d120a225c04e8e352d22084440a91d9019214a41c690da803300641a7801b13410d3e1a7852909f10d3e070834b069a436c87284b7069e006413f82810926030a2c4d0db069e439225bc0e106960d3486d90e5003226841a7c38d1d89006600a80af08ea10f400c801b8b0a171a00cc4b701c20d3c4b389c5137a2364097801901861bec296957d097a12c447d89d32aca272a00cc8d9137a02bc070801b003209f4b4a88af125a025447d811d020a021478e458581c24de227cc0e106960d342a98ec4896f13e425b82810b0a038429684af2e651616070820f26c112de27c84b711b2082c07093608aa73b1c1c48ed08a5303841a684fb87160e3c87744f9815e40fc06180af0c3e02bc38284f5855e192a25bc7b9015d102e30b840a86a30f5c0e1427987ea100a070d339015e030c382827d01c208741a88279112e123c33b88b6891f1264489840d8ace37421a8c0e10186102413e85c7115e24b44de8211129e02bc391870506a2274caaa881523b24e5c042962711f50d4610883111b9225e4b958085097e57ea13cc0e1015e030c10e840904f21c147118945281219dc4ab4279815e03841a8931b0b8e1024247834b069a0d3c482892d1102248c2c1809d124238d410896911be21fa42918529101e205491f91d90a2e495406480c70062150402d8047071e0e348a9840d22a1038607084fb09f213d4abf85c701c22364061827d1122102446282791192387498b88b91b92237213cc5c701c2236406180af04fa224420488c5013a160c382827901ca23749c488b8891f123c24bc27d092b4ce4061448f891e22942498409018624f413f89a11c462462249d15f1149124608d84cd2525123e057848f08ea5872247c0e1112208441fe88d9117e388c462933708110386070820d04fa4cdc061444ba0f611e4327443dae3a02ba1f1c4bf106903860708145015e13ec00d843d054a112c37e860307c6589c18d811d05750f8e1f180c28897112c07083e3018609fc05781d12c4e123c4be88ff12ae274c45b8e1d1269123eb7f86ed2e3e137c4078811102a1ea44298847091e238c44b9743120d123eb35894f12f2517447d444b87c6102221ec0af0c3e0f8c06187050c960fae157903e87c7082c99b43a58dfa58821b2c14508f10cd636b86b4852f0e3c83e41d18e0a1c0c14240e181c20b5c0e88351069e4d944b2898d12c10a0e1898217012649e20e8d6ef015d03861a8834f26ca0b9c057840901861c1413c80e501c2074419f972103fe087c47a8335052e0d9445b8283272a09fc4088897115e214ca18436583ae02744ab86ed04fe)))) (q (q (ReplayFast.packedGroup 6 0x2b24674c6d507492a1e2898a86994701a404a4c5188b6050a5f5c345068e44a25eec14f1dc92e9e62382db15c52e966e584752d6d2dae21a914c87530ea42bc4b69829e3fda5acc14f2b312c0e0a78fc692fb25f48a54ac98c062ac637e86b2955b09144b74a8d83da07940e341b78daa1b2c32541ad836e06b40fe4a8b8836133a543c029139d29ee289902294d744bc1c78ed894630e3c73443a991ae0ea24eac69f0c91274e4c991f918a9274622d837e939f140c91a40d198162ac416e8c1c819b034406681fc939b07b40f980f8939719b435849c99462297c16c8a4a938f282c50382d9142d27160c484a89387004c21349c18ce61292399c0250e921ccc8cd40cb9a2a2b2406549bf993e0b5c62849bd9fbe50147cc49bba93e342439549b98aaa0ef24dacbe7179e2f645cb87e7174d1fce33984aa89df037c0cc802512aa1d0c08844858a7e013220bc2230a0a14fc1a384850b86208427787dd0fe6105a1dbc189076e01da0c3c187003926ce84780dd1f7926c626084b316b126be0c389ad83060072231c46327b126aeb1c9414935307949b849a78b065432055c0b30156100a4d0d5132c11266608b88828ea30a64186875083f7130c0fd499791622656441827092fb3f2c8988ee512fa1ca43e684ed224a53148a0497d80660e344be498d8a02477a4bec14f004201424bdd2b112f3597421149778a124bca4bac43b0fd6496425b497392e625d47f884351fa525d6214842b1fb925ceb128ffc92e319c418886b492d701c40fe49678c3e192a482c65d2d89238e10c817f061e070a45bc61d08de194201bc037120922ae01b88e28b6b00dc2da443d806e10f22a4c0370a9120c601b96e28d3300dc34c4769806e36e238bc0371f61175e01b85d68dcb00dcb6146dd806e58aa310c0370c41045601b81148da300dcaef4653806e5a7a324c0372d3918e601b96888b5700dcb514519806e194a269c037286d134601b88b6881f00dca1f43a9806e22aa1cdc037243d002601b8008858300dc37241fd806e07f20fdc6e92aed058610a816083ef00dcb4f931483e300dc482838083d3146440e41938a124b9a031c5c5057e460c3b48e4e806f00dc0fb84d303d2018c674815f08f635e42d58e531a62008420785010c9221dc57c8e2b08662a3471d4063806e1b4436e864a806f103c1d48ce903e200dc031896703d207dc674815f075207c41cd81fb006e018ca908193079e38520c9c1930752053c38b802100a21c848f194f3057e1c943a3803700c6134406f81090582063c27f84cf0d520abc6e9439b89a60e1c8fb84791c2d0b0606f8349029e064c38b802104460e6c01b80510e421c9439491e30e161d1c3d2883329e653fc05081091b3214cc160816f0c723cea0fdc3a919d207c401b8063079e349a0f8c1e903ee057c0c9839b2a42134c014850303e234b4698843108f211ec1c3896a83e300a40f481f702be0e6c2698717071e07c423d862d24ea20c439387cb00a221640a784311bc507c60fd81f703d207c46f38e3b2d5257524b7d47509f925ae31693e306b525a62818e4c92cf0f3c6ef4965802e09424b1d6a910b125568fd87ef1a6d210e79e87c302d203742e291830a123cf422387c905b652a22d5c1fb03ee07a40f885aa8db354b41de462f80524bba20bd6ab001a105a26ac39d0a3d122e281802906b9111e79e802929d900de6749295006e111c24584d30c0611ea223c44703f607dc0f481f11c2e379c26a8d308b57379c698814f1af1111ea6283a9077e0f4c01b95211c7638cc2238d5289ab103c7b88da6806f1b4436c84af09161ac41e1803689172554245862f1b75122e25884d1097e12f45bd4037806e16ac245951b09aa10e41d444d59b0a10dc26a45ab885610a426ac3d11c49122e723843507a2385201bc55d12aa12bc36c86d109a213543178dbb0d6a15dc01b896316c22dac5b68489091616042d5965906222d0c19284d516c2160437b84d316d207dc36e85af2776210c30b87a916724fcc178496392aa18bc6dd85770aba134426a84b5040e335cb918cea806f1b6436884af12aa18bc6dd86b5006e38e2317c95509a21304a8a40378c5e0f646a78199006d18be2bb855d12aa134426a8b6d16c20f641e88d4f1c26222c01387cd0e6a258c044862f06224ce4b2c49638b021bdc9de932692c300bc233495f813e16049b5495592aa0ad44b0895f194525864aa831f12be1b4436e84d10c9a394c6bc8439081e192467684b319e9257e159895492bb25645f184b317b9256625e84b117d525560f884af03d207240e389552a36134470083d3078a0f646fd8dfd1c1a10a4242800319de539c3448dc5056238424abca6b097a29ea4aac4af03d207c40e486d90da22a2a38bc03100661c5a4a7c61727fa251c22885cb2a0a50124a4c6ed2701251e30b95588ea3125c6d582d30d961d424a2c6ed2ea2498a2dcc7050ea22e922dac5b90b6924fe2ba88d6927b0ad4b60493b8bfe13f21abc02906ad0f961f2948a9273053c0e9441581be10c420a49378a1210d434486af109124d613286c5271924b604291fe924f19bca4b49238e56523a490c52b2d192466042963c92270274479490d902e5a42483c757285523ee264818111f5241601e8d8091ff062c33d946b08460c1a2edc0850bb523f618d86b48fe3) (q (ReplayFast.packedGroup 6 0x1d3a9b0c4f70af14cee99d8382a6b314b4645473383321cca9a8c42d22394d3e4588270a67b160c2c08b2aa6771ddc45552eb83d64baa0d7c1b9035e07f2978c18909593e6633984a8835706d40d581fc81e700a497840ef81de03ca7c3ccc30cd925ce7c3897308723e62369c6df0da6192a99bc5490d2a15e2999c6970cde26e41ef52f38a22361a6bfc6fd0c951556a178d7f25e515462a88554a5f3126c210415582aa083497c4d7fa85e35fc21b91bca65f1bf46aa532b8dfa1ad2421c43b1085094e17e825305494c562ab843c8c9b24ec3264b5f897e12f45af530da6f22a6a985c31304414c2621491a6a60b016c57e52fb8b0658b2979d17f087245da977ccbb2e4a31b2975c1e3038524e62198938a5cf0794984427b85b609ea968c6e925a1045610a81148673082c19c4da78502369a4bac02912e920fe37a883e86af10dc1ab489d8de22272959c67525654b7609a960692e31c044b852d38de64aa23cbc133016917263cb85c89b4700846d1429184460a42699c5091a654b4616d95ba83a710cc0e94d2f864e34ba030c22500c11d76193875ca59b0954a6052c98de24dd2960c5c50ef93f568b7917508723f5295bc70b22db1f0c1ad4f99885a3e648b652b58c460b52565c2dd05b22b2a079c0f303f94ace1508304a54b228c23448af915e41f27c3d2a51f0e4b244b952a18dda4f8426d5295979a2edc16c8b9aa5230d84b68528fae02438a796cf2d058149d65899273979e55445db526ba6f22eda92cc2992959493636b86b6a48f10ec219911ca48b1bd49135241822e0072682c0a91a0948d61e5855aa4574afc5e1519d91b24672914d339176d48962c88593127614da7e7c8ab1f9d487e76b90c9029e3f1290ec37106e637f2904d6612cb113be21684ee8ed323643b451ff8846262a8fcc67b2ae147c62608b56a3db32546508c4719621f9c60a51df8ffe18528ebc0090239475614c9362a3a7192430251d189824612312c6250a3d3be627e8cc38c4a3be24d8c9b119862d7a5bdc4b116f54736289944729e546ae12a9072a33b26bc190486f806621ba8cdc4f30c0924e60108938a333141c21a86892cb5464e78c8ebf03263a428c8c5570499463e01980312045463675282551cd1462e8738f4d04aa4172061c3450185462612584610e2d274601b89d103f9461e0db907b0c71459e99c8c94a2b34494772838f2295455e99c8c8aa2ab435c12a905a852f39b414b82551ad944de1538fe885f304dc31541f19fae446419688ab22320be40f842d3854e0b4a898c03f11b14466126824b09e2570a574c6ff0d652b066268ae915820b6456a4c4da9760b5c16e8c4ca1d7188c16950b9aba20c82858c071271542a60a7843b1ddb10e4776508b829e3c4c21b8ef2a1030acc0b244478876111a83ec55b09f9079e0f381f502bd41de03882508c831bc4320430b861619d433c4b77a4760562319c633098212cc5bb464d8db61b3c3264f2f865a0b041cd8f2e9fdb0b4436a8fec9bbb377438b5037a7aa251a7fec54d00ed3fde260960e9fe315242bc4fd78aae3f5a7f6c55b0c453fa633d94649fc7144c28890149fc30a9c4d7830a9fbf1c1445b4ddf8aea188a230c0111bbd07de23081f69faf0bec1264fd38ca64a027c2cf830c6e3e124b3c70512cd3f3e01b83829f63085c0e246a78d3a1a9a7bdd541083d3dbe23891f09cdb3dbc736838f1ef53eb627992809f573c2c8b9838f236916ae37e85aa9f4b04cc01f4f6f9ede3ddc1c68e6a9f3310dc4b94f8792e610ec9524f8181f200727bfca4f13ce0b5c51a4f758a963cbe33a84fc9e5b4eac31284fc9e4b45d487090a922e234e481b4f158f92122a77fc48120f611e25d3cba719793be61b8851e9d5b084447a86c31c813aa67548a4e98bf317c0284ea994de0b6451a4e89864e027ca4a4e85896212f465b495792ae12c42598a709d0708344f04e5b897a4c1a729c0150a6d0f96280863707c919e633c84fc96d32da47854e4fa4d639c2726c08516f9106633984189c933ffc7ed838f1d21391e23c86fd20f5390e22c84769c773de431b8f769c7310c421d8f809c67103c9404e319e423cbc2178f248d4f1a9c1604e2b83720882714c215038938966538af705ae315a70ace151c2f385c21b843921d1385e871843b2221385638d8fb5086a3ef2709ccf509822dba708c4bd1701383621d843922dd380645583808c4f189c7ec8e8f07163f82313c627071e0e2474246279d060e347e746238c4e188c27e4dfd8ce637ee0c484aa9bef09446f5c4f7054915562aa82c09bcf564ca064de38c560b026efc0170285377617c81fc9ba70cc435285750ca613f26e2c42d15f928c67b48a311ebd26660f281f31332057a6ddc59b116249841284b0396063b7a6dcce671e9a0e2c7a74da783465682231c03d08c53666868913f0c6e450a5fdcbfb05ae2aea6c3c027139d361631b91269b030a3c691838f1c11339e67381109af3228c6ca4d6d9e2a456477883891df10a5e83b8d6d052e3aa26b6c38907163ab24bec97d21ad358e6618b569aab235c3254d53810a2d1a6a7c15b02ba07f2535c01914d644626a0cf832b963dca69ed6471eb134e631b850129ed34de35a86d51a63147c3364d2d93fe2914b928a7e9a4f0c2433c896e9a4b3e940a7905c9a2b28e416b8a5499db) (ReplayFast.packedGroup 6 0x24e631b8501127116267af8f351ed24f5473445538502511ca2e832089772d2c65284bb195513ee2c484fb0aa54dd6b80939b0fae3b541c791148faf10d434487d6a617108c70d4c5998b20b5c65452e38c364f3a93ad2811c3513d62c885931ca50c060db8ae883e307c43818301207e187c27a430183e218b4180828f24ea1b4c15a92c486a30d440e352c5851e2b4c7048d81293d49d65698d1f26ea37ba738c6ed2672137c6a9880f1ada239491f8255010a39c28d2d33914963224a0e8b4695d70db41bb847886032bac18050698502169493a89cf1fdb4de46a9cd5314952bae0f882b515d53eae555959117893dce02482111e5f4b14a064eab95060b5c58649d393a62762738ca4d15de287a53dc51114f537169bc8bc495d71c0c575430183e21c0c1808aeb8c9e0ff477f4ae5992a2bac16b8c4e860316ec13f82b912c60c045724c51a42256b40644ae597ba487c99c8bbb0502274c1fe8ae50e8a11e453584532cf601242188e8097bb4ce454d49d3a97a282a3a2d5831539121630d93f28603274c0f88281244a09fc13b82af0572258c31683fd15ca10f4322847906023c7c5ee8c5114620a5c229967b01be12143a2918d1dc9121604289e7259e2782180cae503e20a04912870304fe18b42d291911c060c041738f2f0442142c070818f08a63714518967b1ce23b947718eb11db613fc2424e719ce2037c3a2c14f003e04243a287a38f460b9699c82e49ce33f144008fc89b8b3144a4b921f253a361c543cfc9029e3b8a4e9c27f04ee258c0f8922515ca10f42478ae505720abc2f085a507fa0f5c1e28479150e29ac229967b1b463b847408ea51dae3ac476d843713a5368e1a48da3071e3f1488d902120d6448484b802100ca00c46e24da3a4de3f248159073226a427c06e80651b452a1e628921f1ce23a047718a871d2d39c60a796c727aa3f22628d33915a92b9689f95ef223e3b7c9ea902692c71694430d0d521923b0c1c7941e86031c0c8c885571e5e0c0412792e301c2004400b8c5103f920be41787f19c060f7a360c13f0d811f5e3eb88488d8302dcb0046a39b6653043e38541106e418c351906883e316ec1fe848103e11026042832f90c22cd454482db16a507c613f832f284a0ff477581f1081235ea0f8c32f0b7a3eac13b827f0d8250941fe81f127c110261fc8f3883e33eac6a082551dd60a0415382b505664f641fc81f11ee63aaa0f8d119261607c2197c3fd284a1b0413f8ac12cba11fc2de85b72cba0cbc14d8fd30fe239c414085a512c64f849d782a705663c949ec898b004e102452d969b1915258e8d289628fe30ad49f094308d830ff4240827f04ee1fc403c942507fa0a0477583f906c23ce451d94370e6e47643f2881528c64edcaad86c128060fb464f47f1a84a0ff4140827704fe2b042db87f11582597423f83c51582530cb2e8ae51fd9530e1578fec8fe301ac2b987f129192b9615691ff198e2b9416e8c8a939f273c7ac542587fa50942408fcaa9774de4505542587fa1204a125199a736466488a95d7203d50962d29424a96352eca5854c1804e535aa5dc0270a82535aa5acd3d231652c412a9113071e3b4aa58d065071e3a8aa54c09d12593d8e9ff8f631ebd525e9ff94971b0e487aa4fd3d51a45525e771902b22463f240a7946ea92b282c50b82dd13b1273e7338f4d00463ccc2898f59139e3d32a00d0e3221a3b3ca009018a8cb462ca1593ab285e4e6c12a9464a5e7443497990ec9fc33f84190547783960ae435c54739ebe51a68358255224951962048f58a8bb1b5428f8f2ea8ab597423d544b96222ee45e289ab170d511e9e6857321714e9e9d38aa092c746d48b9904712c63c2aa1fc68b279656b2a1bc211272e4f2c60694d1184550c68a591251dca4f54816542ba0ca4174a159002a85f444c873901d28574e6caeb48af8cda22bc3008ae8a84b441c766901728024382a0fd0d51d86432480894018046575a204c3590812273a936c211040e275a8f2d26d15222c24a0089ee97bb3c7c5ee8f1f029e46323ebd1e50fad5006a0e8af0a7ff3d7c7b48f3512c639a29fec6d101293f2e8838ecd071e43827d1c653083d371e15f8dc68cfb155c33e4f1f9f463c7c12a8fca8e0f0874383833ea7e71b5430c88aea7e30cf47eb82c0a7db0dcc01f5079a672324a123c24704e13e0e2d086bb01725a127b9c38f20f13ce6b2e837d1b2a147416a4e719ce23e0c7b98f3927ab140c9ea53e3a9fe49469288770a7c34ebc813913f1dbe447c1c793d4a7b345c47fa91b7108642fa9ead6a910314f162d093c4a79f18741c153c785a2118c1674381850223441fc8380a0df3d948a0825520dd3aae7858e7104aa3aaa660ccc119a6297ca0e8b5ca78b02e413853c187f20df29ded40312592cf694181e116794ed631182d0a757140c2839112a737008c0148e7ea7173efc87291150326424290ed21d2c114e268748fb5249e421a8aacfc11f42095478e497992f23572075d1551e95033608e95c901d603a406680948bf707b413845f5831a00da272c5fb09ca17d2919d4532466357a9c0c7a505c94dd62898800a61f357c04f930ea6e309b4aec536f83ae1a2a9b5c5670b594d8e2c18df09a9302146a449ad8e0a353210fc21f0e0a0cfa182c305060e090c4d64b7b897e12f45bd474f8f12))) (q (ReplayFast.packedGroup 6 0x131c25783810aee0fe4399828104fe0e1c37f81f10a3211dc13b8a1f0b6e0b04353860708aa35b47368315056658cc0ff82ed24564afc3798b8716222ee45df8ba90b1a57d2176c2ed26722cfc5a98b27169e2d2426c83250de6199c2c6925c85db021475492bf09b2410c5178a3f057e0bb228cc8af00331ccc14082fb04fe15dc1c386ff070207c413b83f90b6e14641ef93b10d721adc2a98e0326aa19bc99981650cda004428f8a3106fe114c5b893f3003212c46854b71acf63c7c574842d03322ce4b2c82d916dd2ba68388255228d14662db83f904ee0bec1c0873304fe15dcaf78a6b070e11dc257828108b2114c28c911914622ba400cc38700312ba61c3867f1b0259ec574869716e209548ac4b71a0d61b8483a483b970e4db45dc473392c615dc7e582fb0b6e526427d83811a7a0e1c33f81f10b4a09dc50f86a707be154c70194b50ade20ec94782b51c2a52c43998fb4943f0acc0f346a79c861a9a4dcc24d1c06092c27b80172ae122be84081f08aef0bec13f838103e20ff42db83f90aee1bfc14088af056a0acc4938165137212bc4d58e50937315dc37f892707be486495189b90cda004428f837f08a625cc8ab48af85f622bc13f838103e20ff413b8577050250c42c489ab095e0f7c2a993b11c064d5494a91571e3e095421b906a9357273cb2648f1a52e24f2457c2fb070209fc13b84178cfe0a042d28577082e0ff445784af07be380c2a9946524d5154e15c855285f716ec17d45f5a676004400985f48d472cdc16c8b5c897700fc00e42fb8702287c1ef83f9074609fc17d82772672512a17dc381143e0ff41fc83df05f609fc0f8828104ee380c14b86a31c0623c415989ab19820ad40b289b900220dfc2298973267212ea478ca31267223c4108808516aa12f4a3148f194b213044fc46a39c060a5c1b08c6906420acc1968165252e26a44e881ff178e23c217dc381143e0f7c1d183f907fa0bec0f88b7104fe09dc4d88e0319821a8c430c8610b113306190867b1355287e25782fb03e20a042de85b707fa0fe41e08b7104fe287c13b8cc09a63597479c84771dd5330600c82a72562271c91592bf04221bccaad8b87178a2ee45cc8813101e0ca404e858d1b82183c42e923f1b42145c1c682bf2a92430a00cca6b00323ce491589c72ab64afc4078b872da22ee250fc4af05f62dc413f838103e20a0413b8c6906420acc1538165252e26a49588a1f11cb0c8419684af257e2f1c1b082971fae0b04a1b91ed11ca081c7384a1f865a12bc736836113a207fc478d2bf09b2287c47888150b4647649b74c69946200645e3d2bf143e0214478c21116aa2c9c4788b48943f296450f89f9149a081cb6a4b71870207c4140827f04ee59344e78cc10b121bcc15392b113925d3c3de968318162d1c64a809d125b084449649cfa57e354a4d5c2b3252e42e2430d431231a0954839906b27aa4012351cb89178e2c4c4d58bce85f709dc13f83810b4a0bec1ef83fd1c06273c2d2841703e205148349499296a218419082a7056a385417386a31f6a00949c442fb8b4a09dc13f85bd0b6e0ff41fc82fb139f0acc43042fb895e16941c0841703e20a040b292971352079c45784fb06c227440ff82fb297637149bc8bb9170e23c604f93be85f713eca5a911910c20bec17a82c11fd218e2457cfed2c95105e69e89ce870316ec1eb83810572105c2a9c2b30d71105e0f883810502328c04a80670566105c6a792c512c514c68ed955a882f0e0414083fd07f20acc15c80792bde33041598d9887030f5c0f88165252e079c13f83fd0b7a16dc9e78553082e0e0413f853114d60ad490c92a31a6114c6140809500da22341fc83fd0ae623449a68079028a38041bf86710cd6114c29882b512e620b699c965918d258f45a54531acf6368c7588e971dae3a047708f01057e23c21c0c67f05020254036857304fe0e04298856b856a272c951851e8a634ec428f88ae87030a0404a806d07fa0fe42b988d10b4a0e041bf850b08a6455cb3c943124de13fc298882d106e15ac2a0853f20d9105e14081f1012a01b41fc83fd0ae60594468934d0b4a2dc427d949907020dfcb27850b08a6105c15a886096e31694a17964f24d61694a159401285e07c40a28861056a48648cc866b21ca3ed4762901321d2421c27f8e170042514411a924e8aa70a040f883d702ca0ff42db93cf0b7a0fe413b827f03ce26a494b8079251a4dd42a989c726722f145dc941d1621154e140809500da09fc5b8855314d52dc614083f907fa234403c89d107020dfc0ff84532336129c4b98ea928c633bc5b88d0719e9518e99c8c0f29522d2a9bad28d05020f5c04a806d07f20ff42b981f102ca23442d284fb29320e041bf964f0a16114c8cd841792e64dd480990e321ba437c20b90e8a51b09fc14083fd07f201e48d2d1a522cd394695f8c93168e341c6474ae98dfe2ba416084591ca1362e6eb8d8b09f918ee379928d0de618eaa2ecd5d0cf65822a1bc455294d272e15a82a70616272c19054258cda1aca7f4c4551fd2133a3fac7f51619507e452803ea807188c9aa53ffa0a6581a9f9cb9f17c20b645dd53e1823623e24b5c8a5251501be037896aa7b32664138505381222292804d00920a6095479f53cfacba11da9d7c15b27f93fa67f4929d9c064d92652d29d27fd) (q (ReplayFast.packedGroup 6 0x483c44551a99476032cb4891c7102141368bd8f1327aa413220bcd7b082e43b480f843521e7436caab9012a03f43ccaab901ea1db43b4aab9018a34b13341ee91a5050a234c8a951a59356454e8a98284a33323640e451978c7e0b528c6d371058133fe26084b519fd45de5be8a011c462cc28b2cb1f17ae285c5f6915b84065c8a8a9ce1f2b4209c2898cfb321a606647a540e981d211b26c2cd852245447635d8284a0e3153ca569390882f105c5505069a0d2283a836c2ff058141a65e88bbb0c622f7a82bc5831f9637c27f6c0851fd321d40eb941a9f9708349364f87873a3d8e8e191c5226207224c6c63713190e6e366839a86df04f41b74f1f8c4613f4462836d0a3d3c0610895749ce302746974b3996722dbc16c8b4a9cdf17ec92b4e519daa3b142178eca9c8739ac737842f1cf138e692182709c631bcc37b8cb89c2f3fcc8d984332341384ea8f8181143d384660a93a9194138065978b3b16ea1f9c5b24da380ba0a42243c503090d35760c48552966b2cd430a8b4c9a630e2475a4d0b914606ca660c8d313553296a0f801c98d31b149894c418c2e5a925e3c21911b52dc610384de96d7384c25f8e10967f1bc42d74b278de618f256dc18b099d2afea3c8c6c943f4a24a8f84f30fe5273e229842293974bb4a4749b99dce45349d69126935707b40f281c293434de46454997803e4084835909722364474018930492cb22bc1fa49638b06209247bd33d1be1239637986ed0dee3402457c0b311ed22961089722866b1b3c19a48618d9e147a0d0c6cd034118961bb8624905f547c2ef41b3836606a40fe482d958607c4a799042900b01dc45145b78b6e44f23bbc66d0d691cce1c78ee6894f55bc25347258dae3e1a381cee122420e3c8a246dfa71e1b7a1c0c3812df91b7e8b4842b22fd1ab65b591228c7346f48bb842f2351073e0e791488bf754cc774842b1de50e062fd8435070117ee98491748b6f450c21a911e8aef2afc5668add0c222b6a13cc3c304f115be9598303116217ea242c29f132d105ea36937918810fe6194880487371b5436d86df1e590e062159164860326846ae42e5915613f2124cf5725e6438a0f8d671258e3fbc2178fd8803316ec00c41cd861a1c8a00cc1f100321a9c23982810e0609fc0e686d30c96186412482b302ba056c08d928927fa0c0400c86d303e21a9c23a84170e060a047b1839b0aee29aa124c0190e06073432586d304fe48940f886a708ea11cc20b862d028a169494b824907f21c94190867f090a0e049148d6d0ade20f43d382e487030a04381832125460f5c153862d070239b46b686270dfe009428281d3124e3e8c3568639010a4ce452744858e061b4c2bb43818e060f5c15386190c5a16942db82771f4652941c084848e4b0fe415381f113524a5c00c8703039a192c30c81b70da609fc353847508e6105c31681450b4a063c10a8e331f9e4ffc2db86ad9cda35b431386ff004a14140e98639000a1d1c3a487c910aa36cca4090a68c732b0c963843b10ee454a2dbd15705f6410c5618031003e014439287290f4a20cc17184e1057e59c49638fae87f309240f880190e060734325861b0da609fc14092250d4e11d423984170f720c0415d84230bae004c098838325164d346528a6b07371ab48ab424984ee07c494b8019039a06dc13f839b062a0c4c85c82330502511c4d487030da64894353847508e61ee47018d55049222946ee81ff07f216dc4da922926721bb45de8b872b622ee22dbc28107f20f7c31c84af0b6e239473646ffa886465c8ad838d22fd16de4e782570f06205c26c439b83e24a5c00c8703039a192c30d8619036e0a04353847306020aec184829f0b6e23e494c91f9099e0f7a0e6c27f0032489438181f10d4e11d423984170f7205142f0860305720ad415792971352079c21e81cd04ee0e6cae783d711f11626a9590728737464432a839b0dfe0a041fc89b50b121ccc535837f13a2004c0ff8fd32cf60d24b0a82810b4a247458b8a0f27322eb2399c6ad1791162651885888dff3c7c1fc886114d628c41be837f0eee00ac00984831fa659ec37f843128d11bfe06f8349004a043c3a187ef1a12539c82b439b850201e446883f906fe29ac8d241cd80320a0491281f10d4e0ae494b82af056a180c3228703039a0e6c18185b711f2133c13b882e85ff155c17f89650bad1ab65af89aa8b6f4ffc2b944178b76105a2a9c6730959105e4b182b303e20064353896308e62e9413f85530e064a5c0f38417042a4a2c0e28131095e16dc7e982b50c96386c23184fb26b1105e0f8801912c6105c27d81e7174a1c0c15a8576882f07c400c8ba504ee09fc2a9841720d11a9eb5b81648aef0fe48c345538aa600640f8828105721b4c327815d02b6581c9fe455383e2154c2b5d0532515154e13f80190e060a044b182b50c9606dca2383d72545146698582ba803300640f8811b03e20064176c16503ce085494b89a9240a0bb217dc2fb1c610e067eb89b885f738e4b2a8f7885db0ff423b40198b7615dc1c382fb05da14649e782fb04fe0bb428c838107be15dc1fc80190e660a041c386ff03e209dc2a985b71c064a5c2b58315056a272c49384f1077a00441bf845312e64fcc34ecea9267220b40428b4a8a3307c42a9816485db15dc1fc83871a620bec00c86ad0d3a) (ReplayFast.packedGroup 6 0x48a407d8a6b06fe12bc1fd8b7b0dce34321bfd22922b229ac05d870307f60dfc4da802b0d1212f44dc44a1828a02ec2c4915728e635bc25084cf093e46e47218ee504aa3a92250cd6f028a02ec1fd83df237212842fd8ee08b13456451882550b1251a2686d3391ff907be23b83a904fa033c10d80bb056647dcb2e81ef1a1a29ac94a926a9a1b03ac14b889382b603ec0a2908b1b02353c449828f1a1a348cb548d6f06b136060b5915720f24b0c172d339168d07be23b965d02b647dc07d821b050207bc172816b1a9e224c251c28f1bb2348c7b88e08885f12f425f8b2085cb10bc86b905b21923d2c86c886705c910be9f993391bee2f0a172cec3219243541c7964a83df0ab48fb815b01f603ac0f78d4f1126383c6c08e091a72370a0f7c47708b2114c8fb816b1c621c240f7816b085e4ce42578ff707be128c1da85df05c938c635c84af085f4ce42178e3110f510be5a58b4722b228c4b3d825528d210bc83a4ffd90f62c426fbd2c316210ea6067821b0502057c94b81e72c6604cc09b8df721fe14dc07088c71ffa0ea26fbc21b02be04dc099811f2c664a5c8fa827504fa033c6fb82bb060247dc46381b719da01dc8a983c109520fec6824df784fa033c10d815f026658cc94b81b7118e3f8403b83c12d1d358ea3583c1095922666b1935885fb14fc44c40ef80e203bc17e8df6a2a752bc46651519ade44348bf850522f9443627f8501230144068388e1ea1ff0fec6ca4d0594d6341287ec24d09e250ca682d339187a47b46448c0b191e2d1c1938d04a1d7439488a91011f7e037c22350df84e24f14af550a99cda3ddc7958f8b03263d1a357c5090d5d422e535886e9f133e248d6917d0dc246fa437d14b22463b8c437912e807f00fc8ce46d98daa1b2c99b44a180e6128436c507fa21a3efc0cc8f589bd70bd46f595628fcf32746088c450fce32ba82bd4c90001094e0fe80ef04a50cc6ad09669066141362d3950a9d07084c7414a378c1e28da80fc6ed09bd3fde7fb95e687f308241fc4611977a2e645df861117513a0e1088e82937f00744df80949f0f4de45274f81810a2e027bac65d260d37f69bc8bba9bc70d0c1a2915088cb119456b4dbb885a437a6b5d25b25ce01da430c6cd10c134de46c8f809a4f0b0468ac51f0ce533fe89f8513204d1b7e6ae84ce8c731b7c31c49cd84e227344ca4ce39be2032a66bc05b00ba41fa62acd1513d926fe46c80f891df23bc4df495f8dd6257a59ec3111679094e038825286730b7419c46258b3a1892123c0b1048d2fee18894f4929f04bc4a742c78d860b1a2e4c0290b9123a61a288e896f71b4c8c34aada152422a3cbcdbb2bb11c965568d268d3b0c9c9fc463f862a496208ac3d902290cc69b09667060b1c246f1413b96f6545a08ac3d107aa0454124821d25064d8419f86cb0d9a09cc23883870aba0fdc1ce83c32a8204ecae7830516f6073a182c725060a0cc47c390d28663255ca8b84b5010a335ca0e8cee860b2e345ef8583289a374208ac3d5049211c41fb839d07860a143cb83310aba045431f867f0aea068419a93550a3e19b427e899927b237f41828543002e01c42108d4f12e641a434e8bfb26f259625fdd0ff2222438c3708f56860b0a8418247ef8afa15fc40e463f850a26648a94115a526471408a42a5a7c64322124c3d104920e841e183f707aa0a942ae863f070257dc1c082bb243a47fa31fcd990e490a961e8824917f637249b083d5043205ec2bc8dd7084a589c366863f2cd2387c51182a50a9a1b9c13983870aba0e841c083f706c23c943928d6b06aa1f0c3f78ce3234a423488290f518aa43f2671cbdf141e48cc5e84bfb87b20f441ea81cb055a470c8a9942123f20a141388543002246640ff8575238a43ac1198249070e15741fb8f2517f646a46bd4bfba216441421a8bfa987f21042724bfba6f22fea612d3450cde4fec2a14bfb992e5c8c6534b7999fe2e042598b7894473dd4a1a463f9192376c0489198853b0a7431182d5116218fa477c2dd187d1a0e5fd8c12882f5c945d9424987aa47e41ec839d073e0fdc80f8417070e157413994551a6e415c67186f30d063f2c5b8881523b209249b1972314464da46124249849230dc4778a7e849313041248f87a09a4512341c6f30d064cf459f884b102e3f2c26f46838de62dfc5478b6516762cbca07858d064e183c16d880f04921a0c86c4ce3a2ee47947c3820119c64d8c9de8a7ca0af157482b91649a6f1c0469b50578aba415c8ad8201240a483c5c5d3632e462e2a907cba309820b6c1245057963a415c585515b93b22a7c8ad8aa699c7338cb918d00a40b2e5c82b8beea09b18dc826480583d607cc402501f87b2407a8fcc3352b4112161508484a37b0c042a79580a03f105c1c383d5073e0e7423d84450aba0a14b2e825d203e35ec1978a3b01960214b4888110efe096a20bc3d9082d1c965378cf1114a336a11fc05b291e499c11f4417882e086439251a58e820b6c5fb8c571c4628d27c3cc3514522aec61182092e4531fe6168c7f19ea4c5c678472587aa3e1a20bc3d908f646940e582ad1f1a046407d91c3088a1574142915304ba1c942ba833503421ad466189950dce13f411985df08a60f441c384172352407e876901f237a555c86d90ef27c63b1a8decf33203640548098e952916)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x8c41448d2e86cf2c542d08b0b013a0d9c4c8c5310d150d9e5418b150b422c2c04e8595163a15ec36d821126be2c4c9168b192ab638d4409880f102a14843ff923f23b2145c0648031003e01449aa8721161a1f3c1b386148ebb08442989211003e027c379857b11c2237caad9411101e017491f87e507da0d840198dd915064e0c588808d0e56478c385812113220b6c3ae946c932315ec4c882730a2e2c2a6ecd55b10261ffc02e801f0db6238446f940b16322c5c306808d2e261caa6e3cdc7244a2c726e3c62d0e5a370e4f98da784fa22fa396c20d0dee15ec47088df2d2237c44078815103648fc3f291d9108e16c427f8d811616168458a8dc12822357c9e5804500ba53c4396808c9b0313fc1068329013a145c92a868b019200c42898541003e016c02485331052478c3858061283204a43b04d63a70609fc5884d27861a2c3a691c5831615343616885d309f93416a0b918c99cb150412040a7804e029c9cf42e18f4a0b82645d2ef16a1316e367924c989f476c062403d88b600f2624c4cd03953106024930c95b71204ad4847a959346ac8a54ab1a05a4f8c89249d1899a1ae24e1c6cd2da523ee37988fa93732f7c2958be0936b471493c871693633f1c7b28199227923ee37b8bec900f1b1c4034143897e57b201ec03d0285233600b829f0a8522fe99c8b1091274bac38b92eb09a521be9bc8bc28fe72234b3487f290af115c719485195fe0c0a34cc3450066551210dc9c3070907d62898230815b3c8c299400990a2002405681f5251502b60698009023602b20c3c8bf036502b60b2800911f259242398009043626a494b8fb107aa0fec47d83cf0dba26a410d83ff252e2744316827d056a086c004818f0176057c0998145054e231c05680571ada13ec37f86271cda1a64012808903a61cc40c3884103e2520485d48558d9e1b5c359485182360022427d07704e10cc697096c90e2d0026198800903f120b68a1912d1dbe426c868911f0926409a198c0d30012086c0b3923707fe382c87f800904fa086c13a816502ce04d491b8145050202ec15682b30572193c427833120e220b2427ceeb10de409c76f90d11ee2447a416c3c31199207e45583828fcf00c47614641a55619023d3c12f18811b4e02e96aa8b1337e47c6400981a600222b6ccab18b60b6467a452f9916312416c8cc689cf334c64a82d9189d12b6869909d2052452469c914483df180c0f744a1886e4d42129d51317f6133a045d587118901ce871834b1f79002613a827d00e6033c14083ff0012022c2a78e1f03cf235c1d2408b819e01cc13e827507fe00248fb8e0304360f7c045815b05721b4c0db8d4f0e2e37745648ada811701cc13a8e0307fe47dc1ef80cf04fa002423983fb0436057c94b81e71b2a022c3228647103e339425686d71a4d022e1ff83fb019e01cc13e8275001211cc10d815f1b2a04c494b8e0323ee0f7c31684a3028a0a0405d81b704a6133c24184ad2ae2108c2df84f7049e015c045922922ce0df42b3832d1ade46e48c9437da6723242196d0ad230245f481d8d3921cd022e14080bb1ada1bfc27d8e6d0c4e1a64012808b06fa213c42a91fb0f965aac79e832d22c1022e045933927021cc2196c37d10a20cb441584e70ac214ba1bec5f30bee159c70092cf0fcd0cb6427885723f61e9c1d682e3214a0afc8194253836e086c0af8d950262079c3168145050202ec37e8ab1094237ac0568d6d0dfe13ec73686270d3200940e9818722d2210c85d4187830e210c1c78d30830f53a477440ad86fa455a004c21b050258cc00493910a9e387c15682b32959002610d96330572056c8fb83fb1c0602ec1ef8253015a00241598a6b11263762004c15b0012353c0c3871684a711dc10d96330572056c25191f71c06051405d911908a60b9c19693651bba094c26794ad0cfe14e42b685890d3220b48dc8ee3132f3a5c7738ec31a723ac2416c67b22451cce79b8d391e8919ee8109127212e34e486445899f1216246b791b91e3239dc3708f028adb19ec2b686999ade13fc282917e8adb15b4518967b0dc21ccc8a6456da04259ec84b856d224519ee7c494990cf6162688685888cf70e3c78c8e9f1e063afc2fdc6371b8d1626856903b22d615b6289804c894759743dc8476894338ccad58fd2876f2f2460c8c73198a4c5c664407387fe01ca155c2ab061501ce03982b900e6033c13e8275056a128410d815f026e04cc08f91f507f636548fb88c7076e3412250c21b0c060ae4b1944598cf6358a039c3ff00e50ea616c8bb886fb410c70d8ac303e20004390872923c620cc416898d057e15b20f7c66d265501ce039847303de0ea40ad827d019e086c0db86d303fa47dc159837d015a0f540c4932b2a3e29ac4d881cf22ad0df60db837d07aa4caa1bfd33917750df6140966907f60df2039c1ef07520acc1e880fb04fa033c0398a6b1b02353c7048dd91c1e18dc83c407383de0ea46d3811705660ab410d83d102b603ec13e80cf050201cc0c6c4a315a501ce23b845908a607f403987091fe101ce1e8867f0d324ae40c688c700e636043818a312cf60dfc77386e11dad0dfeb3d837f071e1b848a6437fa24e10ac4cb418d80220dec1e1818d0cda12920f7c1ef08e60ea40ad827504fa033c10d86d303fa00240b591f705661ee467684a119da) (ReplayFast.packedGroup 6 0x95c486878296171c441e984c48e1b0f4c3864a83a27640bc77a91328e1b1c3435684350cf527ce4bb81a70362165c08d88d303fa228c23d4769836e11ea2cbc8d300d6165c36b82708b2f01ac469827100d600440d88977034e234c0fe811b055a0ae436d86cf0b2e589c168876908ae177c2ca44c5a1a6433c8649085098a43324e5c0c726f6054a4bbd4c707a60062388d0d921a61a2486b46618e2253ca146c661051a4faa4b6c437129300a4a5c48e18906582246fd2bf149d22fe00c828490af45ac8c084331fb520c608d821510620f5ca1d483182fe08540e29053135220c2427cc2f19e6388c53847e78fce404241fc0df0fa106260c4842486470c9c1918b988ffb26bc93d41dd8b06159c0ee47f589fa22c412347e988c201ba3b6c4ef01991d7679e873b987e1f22396c43b12ed13be0ae84ee8e57187c6bf44ef80124eba0fbc1f706bf00641fe91f683ef1cec7a49095218a3b04807801f00623dc485781f704ba53fc3b8872721420d7c0a7872b00a107de850875d050a431484a8ec10e5a431c39d8f49201e3dc4857835f06760c64186833d03ee0f3c86041f79baa12bc0cc801504aa0efc82c90b71fae1c5c12595bf09de0b040f993fb03ee42f23aed0c5212a3b048078f711c1642ba39dcec1212a431480783d30e751cb680790c51d8242547b8872c8e773dc4857472d87a242ba395c38723ed1b8e7869175071e46da358d32924a9198e336907c8c871b7410a847a8b6b1b344b645ab9876190c621459d863e573a2ccd0df0d7516569a782848b27215c0fe4591836e1ac22b8cdc9050914c62c08583184513d66928ea6882f4a041c0436783da05fc42742a9882e2fc2105c1cb13620052046c1732575006e3f29326802b005458e827f117d005645f820b0cfe005458f808d150600244f982112a72205442391d9101e48fc37b82731616006c92a809d1c6a51f42a080c70a4e15c400f8cf684170aa4586820b002a2c7c30682a9161a2c840468a83001227cc1089539101e1bdc45f875104e62c3c691947a855302345418b21002a2c7c00489f3042254e4409885d05522c5c0468a83001227cc10885eb2c2e20fc32e8d2716210aa63078b21101e204c42e86f706ce2c3ca3d858305510d9e0468a831642204c42e800913e6238446f861305532c2c58b85eb107e09cc5884015811a2a0c00489f3042254e440d87bf0dee16440468a830f0a0234541800913e60844a9c880f1006206c3df8015161a204c3ff8b2106ce2c3c32e82a886cf02340e68a82855302345418b210e0a1c8c10e832710061bdc58782b71632185c30a882306c2160c2c08b0b162a1aec1d183af16365134b704015811a2a0c96c801506ce087439182a923e900560468a8325b200542d586710cde2c5c5878b1b2c1212c495e931b16310d9e588808d150600244f9888f16410236106808d16421bb427a8b1d0a6227cca9c8367103609cc3df8591ad062c421b3c20d09ea2c7429889f32a72205442391d9101e48fc40d8591011a2c8437688e111be2c2c2c183671c69164627a8b1d011a2c84376940f1026203c40a881b10ba211c3df962f16221644586832705b6183ca8c863d04e64134a3e8b0a8b2313d458e853113e6503c40d87bf2c5e2c4440a91d9101e48fc10682bd04e62c2c00d858324aa145c04e8e35008a53cc4e580c68a6314c41ff8b128a6322fc13e808d16421bb4a06881523b208344f98049003609cc45f42318dda08c44a444f5811a2c84376820d09be206c3df808d1642083413f923d16210ba640a81d9264909ee2e280dd19cd023645f827f011a27cc33f820d163a1bdcb48880f102a48fc8ec884704f609cc585801b0b0651f428b8e3524aa13fca7985411a7e1db213dc08d13e62c5cb488815108e4764407923f10361bdc199820d11c2237c19381251b1a09cc585858328fa184c04e8e3524aa2c3c38e8d8105d209ea118c1d926ed023613e8281163a1bdca06881b0f7e0514588808d163e044c27c8eaa811b5a2c588401ba39e2c2a00ac2311626005458f801b163a0a042ca89f3162a023454180490412484439d874d0ffe1ff4aa78b0d0417597458c408d80362c742cb8b0b0b2a2c5414089f3002a2c7c1188b130db61bcc9db8dc11026203c42e87e526da09fc1c68b1126aa1fd200dc015163e08c4589857b2b0a212c40b801b2d2227ca00dc015163e08c4589852b0af60024541827d1622082c16e801a802b13d4257808d163a16642c985910dc61b5c36d80150b6a5a3a046c08d150600244f9823116261b3c36d85308b3310bc58b44f5811a2a0c00489f304622c4c36786db09ea2c74298d6cd0c9611cc58c87e9162a16742cc893a89eb14c427a8b208a630234541800913e6165458a809f0b2e2c2c1088231162615ec37696052b620d843318b1884631cb43958231162a00244f9809f042214c43ae80c68e5b2c7c36786db2b161cae0468a8286cf3604a3e408d811a371c58f408d811a358c58e408d841a15ec9af8b131b4e27ccb488815011a47643ae93ca84630f842ca8231011a370a118cb1f046227cc0048dc7150508c658f8b1d0e5a5634541408d86ce082458a85a1161602742ca8b1d0af6238446f940f1be238d440788150a4248fc8ec92550a2e1a2c064805b0a82007c018808d259a1cac8f1870b00c2)) (q (ReplayFast.packedGroup 6 0x135449d441382fe24f2127c06b2336536c6ad824f056a25bc0bf84128f2f0b6459b413b827612d425f84c119dd058e004857302c6536c6ad92610c09058e056806b163a0854829883102361e5c0b1931504a12c76004857296370a1c2f080fb05752be62608207282a48ec9904ad385660cfa3d5c4370f552b16554852b154d1fc6a4687f0936f26e45e4496392c62f2a4bacbab010a2d024b1c08516b5220610493868c9b166c32648639cfa0e3c7d74827840254da403d35f0a56201a3d7c5e105751eb630084fc8e5b03744b640f981f212acb3942ab85560c82343c7ad0d0e1cb47e247ad8d0e47dc7e246879d021a1c7e447ab886a0c12396c39f1f8d1a1e7d98f711f2519861fd94ea8b1f0ca44b1453b8a261982286c50d29aa2b1416c8ad88a1b316457c41f98c6e0c12056c1f923ee02b225bc05d0a7e4fd202fc5c500bd11962e293f480bf151c02f4447829e06640024441868e01744db42f391de119457841f9815a0e7c0fc418d8c1e2c9a056c0ad031a34d2147c503284d0636056818d051e347c1598d1115a60ad41538d3b1a3210ec03140ad831a0a3c569802300620064a4280bb08820e3c056804f0e421ca48f187cd29e60a9c1794441a90a02ec5698def056635f4a6984410e52373c3e682af1e7a3972220c843056a3972179cad3056a0acc17984411be90bce39686371acd02b601880230a06144c1c780ac85970374084425f88a652fa051c34300660e2c95b402d8a0a171401084b70e5a48c434386810f8600b43e2405f868e01949fa4059887600a41a185c501ba2c2c6d9844712921a1c34087c30f9208040c881691082460c9259481024a4e4c30787ad0f5e1eac3cd81df104e0b2c02c853b045100b64ba8193040205a492581712306171406e8227087600a41a180a305e6150440e802d10c61434440402d805a017c38540a38c1e0c9c09280dd044e00a41a187ad0f5e1eac3cd885d03be209c67e9519014614342d3853b04be163a243c4ed0f9a1ca43e191e3071e144c01894ff29e6121ca378e71009d2c661c795d6962f45140cc8f68962b171497e4b13804a00840148e6a9623491c7e64863a96e218ca8c4b0f8dee506a586c3df07ee2bfa216ce17087210b48d346af9faa383421b91b2896f1abc25b4b0b8a0a17e49748db283d30d140f44a1f80620e3c94d48939356224a0eac1d510221d5c9e8432bab7e0caa133c58304cd152627e866d0a921ada4f9c0d30055174e35585d293ab10dc24541bd869206f225cc5032bf9023625c808c8b3302e42cc42ff8d960bfa45fc4bd117d26c618893b2931f0d1c6f142478b36091a2a7c2810a9d25de10995f100123c024a7c94f28bd259633f8d2c8b9310ec2e4432b86564fc23e9c6ed0fa5256e2638c2485ff1b5c17f40cd92ee03324acc61f119122fe1069394905b0ba49bf463f8ce20c5449e86b48a9f153c70f8959117e09d4838939124fa19c431f942912b620b400483d52656434419782ad136125662a790b104ea4e44ab194491c3d22fe13a88be921b330c23d421b88a6086a45fce1f07aa22fc9c8882d0ce20c5499548bf87fe002424045d3a92627542e9826d20e120b66818275055e44023edc23527ed077637581dc885f005421784c117c51f4662094ba8ed31bcc37d8c928e1b51fc3454597951a0f744d5451ba4ca5b342ad44ef8062008c28384ed071e144c3e195d72536100440091e30b5208243ed94f289a30e2c4c7446d8a820182182d00108da3f7474984ed060a3e7a236d4c51ff1110615f81f688330f0435d4305ad523f0a181c0330fa2522a0e2c1ed03ca07120d3c1cb002900ee9e2803b21bd00ae4bb802b269a069c277811c837b089ca5541b1a04a3dc486741a787a600ac04a95c90362087403382ad056615cc46882b901f60064142859504e24f142cf85bf0db656d40de81a71b0610641c384cf1e4a44fc2db95cd1a6643420dec3a1080506c615682b3057220b401580952b9248dc0d3c02b012a019c651806d055a0acc2b9830311a20ae403c801907ae0f643e08a1f0d72146c1c08271034e0fdc0d8801517c62f44a0e8a0e83631ae43278d9918fd069e35c8155abde0eda015c2b312ee069c0d88119005605541e98019050a35343678091003a00dc1d08403078a25920aac277057206c44bb81a711a607f408c82ad04e6055418286db0dae22c42ef81bd012200720dec1bd027e0f147094305857200ac32781b112ee069c46981fd037a0f64b50827100d6356c45388a309e213dc2ab830482ab06c40d382ad056625dc74c872504860c1c3cb84d10daa00dc28f402b8232046c0d881a7037a0ab415982b912ee01e407d8597012200740aa83d3005505562cb83d3117d04f609e82ce8057006401b802b2d2a35346e4848108f61b9c3668861070e092409f8d8b08da07f420280970e1a1da4a06820d102620543fc91d9018e255c220843f1ade4a6c7878ebb1d3a34e40aa47698ed227644ac941a8ed300643b48b0913e22c1c55e955b04224e923b4c4bd09591c363a0820d09be20548ec8847018e29b45388a2510d2283a2cbc1a7055a0acc15c811b0b2e06c44bb88d303fa228c3b483070232007401b88a704ba06f40c7827713e65a5429b8271046649dcab08a1f0e1a0e1c8fb8a6a8e1b18b403c84ad0e1a2c2c7128f7f06fe) (q (ReplayFast.packedGroup 6 0x22e60939552812722e42ba81e7012522e626680930c065a82049c093099a0c7c5638ddb117202448e282d4958f4ec435481a0891b1a5c35082c0812737241af80cb063e35ec28684cd17e61a0c1428583042e51c404989b503020ffc2408ac720de12c42464bf39b9214341af80cb0dee09d451d8bf309622b1c9c2956505e60e8c6944ac7958e4ce465a4bf39b920d7c13a84cd063e032c5f9855d0d521eac62795a5158247dc8b7838f1e0d2fce6e4835f04ea28ec74184cd063e032c5f9848122792fcea9c881523b21bdc1fb82f30b0250449e583a300f20f7c1cf913c8d071a0ca688bf2989f1aa4124493582e208d449a475fa7ae1d7a617c567002930b652d8c4098571b2c19e8306883310642014c29877e0fd2613d33917813086627955a84170ad4105463d942e18f45034c19842a58ca607c5091ce930061f895ea8cc34f143304bf78ed2506c4e44983801215c2354c6a90d560f644c14b8d84da56fa5afc6011189164637e85908f57092424046af9faa1abc3d58ff28c7b1bcc4ec820d024a0b6c5c6863d102621b45af8a1917ee0054abe8a0e97ef1c0418e82192492284c2588a0e96bf183c5af463d971a183c16d81250de608343a6879b10ba054caa3863d01f60a1c2f082bb06360c64186827f04e6286400a8a09142a2814a0a865d102e163a5c6d38314152d7e7208a0e965b176c0eb8fe496172d7c8f88cc8956b2f3c50c804915551cf618d873c944b0e3c064494f8d3e15d445584fc9287127440f49418db2568421e9674849f127c12745d5a906114c4a085d5074a11da4a0d48308a613cc9e0936091fb0fec64f4859804e162628383588657197463542f9849a0cac38b84f109ee04d417c4585927e0e92287c4c90b110e9e2d49413259617143aa881d0a1e41320e3c17f061e071a026cd0504fe0e9c42c8dc9165a33bc5128585156a08240268c2b0c060c6c5c680851afe0684b4884af102217c45878757029e075c0ce4859809a09fcb4a8858913b205c80f4859965a30bc6158cef144a4da45c643a7a672303c6778a250b0a2ad442c8c1902ae5a441d341578092082440988150e9a47640ab81d9110121660269339181e33bc5128585156a082442c846f184e049c47e84d92abe204c40887ff0f361d5c44e8b2d01fa2e3404295431802253c3a88bf6913b22746e48c2e91fb013447e9695165923f6257804d0e0a130425a8c2f185219bc30188fc90b30e1c026885916162cb41fb83fd184230ac4a084c11cb230ba4a0c58119de289404f9339181e161455a8209009a18b44a0894309b6352c47993131b42203c40a881b0a2213fc02280410fca476471e8533264e4f2c5fb882900ba4f7ca5b4b0ba672303cb4a804c90b31bdc42c489d99de289413f8c2b267e2e3242cc3fd185516166858cef050a1e146178b8d009a33bc512858518564da459688592d2a303a42cccef22be28922c2c27f266a303a1cac3d307410136685804d19de0a12026cc2b009a2ad46778a252d22205442391d91022214c3ab8c2d171a0e5416d8bf70ea230043f78b2d1b9230bc9b5865d0c6e16123f7c209010a05c4062814f03350e565c68c2b19de2894b48881523b20e543f78b2d010a4f2c1fb8c208fdf2e34615804d19de2894b488815108e204c42e8395185a25044a183191b9230bc2b3936b1ac2149c3638b270bc2178c12487ef22121f0c1cf90e710b23b4a026cc2b19de2894108821d072a30b4b1b8c272d22204c40888150ffe1e6c42988470f0a30bc5c6936b1ac24da42b385210a4e1b142be8b2d02364b74b038319252e071c5fb811f095e251c9508529009a18dc6d443a784fe30aa1cbd2e707e90e566858c2b1a0a30b460c852b19de289437993b7102a211c409885d0faa08446888ab5090201241ca839706c222741d38c271b5a2fda44eccef144a14ac37987fb113a170c5c6936b1caa2c2c2d64d118a5633bc51286f3276e20544238d11171a14ac6778a250de64edc40a884726d60c6c6174d118d1a30bc2d685671719342e13f8d05a672303a2c4c58908f1271600e841b1389155e2ab843c99ff08cc12b4cfd973e0b5c5504cefa67233ba67bc567262533be13e8275181d02b69d8851f0159339e6bd8409881228ea62cc2851887167c13847758eea53922a4d197050910b600a82050406282a215c42d1c2e0c142158fea815b02b42a44c41815a475a3f4c0ad0fd11db6056876c80df02b40374643815a190a61fc0ad1a0926d605689b4912702b4449481f815a207a198c0ad0661061e056818681df02b40774c3b815a4622612c0ad20d9308e0568d0a836702b40d94bab815a3e8a2fac0ad0be906b605681ac85ff02b417f41af815a06ba59bc0ad1fe11b6605686d8835702b40d54551815a1542590c0ad1e592c7e05691d2963b02b47e74a5b815a353a01bc0ad006d22ae05688aa887b02b421e4717815a1c5a2ebc0ad0bad1b7605686dc8c4302b431046d1815a1b42329c0ad0ca519260568648881f02b420748a9815a22a2160c0ad058107f605681fc913705cc44d459394b62f240428b56849f02b42c94163849e18b415a83d302c6123a26ac09f0e19123e89f8edf223e33fc4004163815a0f4c00c806b26e2093c0b1843d0c8a155c247893b04ea147c26a8aeb08051356056806b26e2093c21e86450aae) (ReplayFast.packedGroup 6 0x42e1ec83d70d6d038e8e593410e35028e27893b481130ec41fa40658dfa24fc160405f8f16100a016d23f0f5224d2011c065056a019415c804f00460f4402f802d1d86434c89890c9086e416c112805b0fce022406e82af210902261a180250e261c54385872f0e8e1f0c044810b0092225a032c02307a20194864802d00460194761801f00be434c86c85bb078615740718435009e0ab40519011044e1714284834306ba1f0c3e488410bf219fc2bc8539103a144c86a40e380ca436401680231d86017c1e1855d01f63cf489887cd0e961fac051901100ca416c018806521b2008c01683c31e7a1f0c8fd80270686342486680df1b2e2384867406580460f4402f802d07860acc0278e15004a01940cc819100fe065487190631d9e43dc88885471e7a1f0c071828720fe121c80c40e38a120d0c027908f04524062051cdbf1d5e4224847909120160e3c2774065805a008c159804f004a0f4402f8e1507860a9c03280a31d8a437482e9013210e0d1c02e8225006217a2051c04f004a586c4a4800d01b603744d98eaf201642440cb848680cb013c0128e150e621cd43a387cd022203744d981f71116421a02fc3d5004500b601183d509d6008c1e8802d0786017c02782b31e95017e7338f4d1eae3d447a08f5d1e7a1f0c8fd89931ea601942a383ab07c20eb424187cf005210d428482250b76017c9b09669043636e47a78f590a22028c725948880bf399c7a68f571ea23d047ae8f3d0f8647ec4c980650a8e0eb424187c910821f346a2867f1a7a017c1538f430b92064a02fcf531e7a1f2442087cd0e961f0c3e780fb1eae10d428491310fd63d0c2fc84e50c5e547427487fb08a652247a7402d856a3d2a011c2390046017c7a640238472399c23282391eb6141c1a18f410a820894011838f005a455415c93a325ee144c0188a1f09da158415694ff1e8608dc2e282c5103a4fd439080e307f20142016c465071e08e40164561871e008c28391dc89db4944a79402d9eb603ac15a82a727463d0c21d802c88cb3d6411cc0eb04720ad49d142398472017c8c5423981d60a9c2848027068608e412a8ea320aa089c2e2906509da1f0c97b85131632158440e4239a126171483382251da6142401383530686444ca4c92f727c6144c11c927e80bf03ac15a83bf054e0acc97b93a3009e088c02f8f5b1cce3d647a88f411e86593c2828021068e019406e846480bf088c012805f04aa4194751905520be03742e284b7868e12da02fc2231da6444c833909321f2140406e805e8f1f055c9db4707874a540472c46a18dea1bc45e041a781f612bc0cc81a68c8f191c3508d8882d305a48f182bf1a56002c0fa4167843a0cfc383816687670ecc2014167843a059c099827302ca48e492d86cf00121e3c6ca838309e200ac15688cf185609349a5478fa5ce002420188cf07670ecc1fa478b915e30a23c3ccd316ba4da466744b7803e13fc25b474f8d3e1aac1e1874f0c0223141fa81e5067d1d3e1e1911c8dd31a54635460983c607cc8e28c408bc74f14aed4589855a20ba2c3c48109d73b341a5d107202e0d2c27591090b0e16241a584eb22120f647aa8de509de0f548824589869613ac884838f0b0f0f44870434ba1ea0d2c1e19108869743d41a5921489d714fc2f1434b803e43d4304834b09d61f0c2c4921689d743d428991e329fe097490b83430b0e1d3a1a5d0f5003e379427586e921c213b4aeb87c30b4e478c1a594ff04aa09743a7ce0320c11ba61df90f48c130e3c90b45e38bc6434415a82a72426442a2f1c34709fe144c01882230eca1f2c27690e107a63d5400f805d0e32434415982a7009e0374846434b8a260e3c40080af0c12195c2f186e910463982039c073069636ea3a1d50917291c6e37a86ef1a0103d607a957a8c931b6434f8649129d194e45583a08a8b00940108e68811f2eac3298ef880cf023c035806718b10d5601082bf029e03741aa43a7a69a15cc4ca4355821e1d0c164d1e302d237fca0c42418062119a0efc6cb1b350306042825701821e0a0e9c02503a5013e02781df079e3ed20efc1df1f820f5402741df83be3c741eb804e83bf39fc7df80270a0e0d0c6b2838f09da1f0c3e691e30e52341405f80bd1f22088c2898b19006253cca7f880100a20494307825d048208cc70192551f6e1e1c3c5805d0f36077c38580e3059109067df838f1f22144c40084ed0f86478ca79860f004e2c642d385a90446141c68280bf0f8e20dc3e68735240e01e42ae8343009e12bc6b28fa122aa150402d82410f1e53941d3959a809f39fc2a28fc1009e3c741aa8fb5004e3efc68585890f9a1ca43e191e30a0e3ef46828f91017e2c6401894f329fe0144092871b10ce49543a781528a8b3efc1e18fb71cfe15740278f1d06aa3ed47de8d651a163e44277c05d09da1f3439a81970f8647ec8f18503004e144c0188b1928b653cc6ba880108021bc405e81250c1e160c9dd92df0a8a0eb21aacc4f23ed013e1ec83d31f6a3f040278fbf0bc23e442778e7e809f0f4c7da8fbf1a163f042838e1506aa1f0c3e691e30e52013c73f4d0b871e39fa027d39b009d3416a2d8f9098d71a7c16049cb89e2500a027c0791f7e3e4401894ff29e6013c0288209013a04944e541c78432071a627c39f1f752fce2e29230958f2f5c54f82dd1771)))) (q (q (ReplayFast.packedGroup 6 0x21459c811b18911296248949b0df614340048ea904ee38840264491a67214340048ea927e6129459c93690ada12442868009293912962d2850d094a01344c1858310f215b2252c50d27e600247548873092312941fb8c971b3a02145a5831f0921129628680091d5208444398ca90de24fcc297953926be14acb468811102a16042f0875723b2211c64b85ad0aba3ee459c887508ee222c263866f075e129422986ba9117596441a487590ea07846db81652cb203ec43e4875831e021438681d72c66496c07d8db72cb221d2439c56d10e621e69f985670a1a0024b968ea890e74fcc2b68567195214340048ea90b02325cb488815108e16b429583f70a5d219e0b896da87532e741d48bd690a3160437b94109073120435746bf8dae1b2c58f440f8e0a41ea0c4c1fd081e0622314cb0321a116ce237864e86030c04afb82ba8b1711e427544cb8022150c01d44c5a2621312203c00905022ae460882dd18690ce60d083d50b690cde2388422840348ec96541df86262bea046c12d154e08045f2808d0c1a0cdc5f78bdf117e0ce42f5879510262f045d187ff0ea2516445c8bb1080a2fa448280152c4e13240ef433797be0cdc046862d025a2a9c1008be5067211ec5e087010636101c265866f002a222c35a86b71ae62e8c6ef82b105a1101e0968aa7011a08045f28339178218b423d833717d221e420384b117624684b398970866f08045f2808d0c1a04b4553820d095e131c4368bdf17d2204c10fc7ff117102361008be5025a2a9c0938bed184e1c1419b80150b662fbc10f8bb10622162c25784c717be2fa40b986bf2552204c40787ff100602322c5c6710c061ad210fc5b317de2fb419b8015184e1c141008be5025a2a9c0938171043e0c6c301862917be1afc5f484c70b15087e5f68337002a05c419285b317de309c382820117ca04b4553820d024e50b433b831b0c0628540f0862909b63cec409880f013e1ffc4018bd51b6e087c5f44629895e12d435a866f17d116ce5f68337002a309c0968aa7041a1bb4a0a84c1101e20443d4875710a618a40b8865d28ce2414b929321272616cc43f85c50bee20e48f9462984022f94a0a88130ffe1bb43828bb1061a1d440ed8ba3142a0c9c4a3840504e608045f2812d154e049c5c9809d263a2fa494e9512866f5a54613421f811a2f7a096cc27025a005418c820117ca2f7c0968015001228543918bed0c1a556c409880f0ffe200c10f84c917d20cdc2668bee866f101c25e8336843f1c8c5f6811b17be08045f281c72de62ec40c0887917d104b60968bef0f0a309a096c009142a080c0a2820117ca24ac49494151026205440d87ff23b21efc6de8bc10c522fb410f81d9025e04ac096868b01922e8c040807b2446343c2334629a82a206c3df8dbd1782002450a88510e45087e1008be517be37845f4860d0bd6113c482840503162ec2100cbdf0c52005410092cf1781080610f82010f0a2a9a10fcbef043e12f45ef421f97be2fbc3148015043e08045538471282a206c3df8dbd24722f0210fc629002a1bb41008aa70012285410881371796137c407881510361ea48ec87bf1b7a2f0410e8851043e1c8c5d18bed0c1e17ac957815f04e603ec5c987f7013a2892314c201154e046c09b928a840318a45f69383178208341008dc917de219c5ef87951c822e8c303919490cf18a45f682db112d18a60a282010c5209f45e0937901262fbc97a8bde8c5318a45e58a1500920804433937904622f046e48bee90cf18a450a8bcb040205140498bef0dda5a545e093db112d18a645b8705184d080600a862917de08045e0886717460b5ca598bde90cf18a45f7801504022f046de87b710a61ed43d487bd0eb22f7caae8872840308045ef421f90ce3e32100c0150c522fbc2608201117e041440988110e9a1d5c9658bb1002a04143148bef04021d441868ba3024a4b440a88bed043e1c1450a8049116e2f2a314c0150c5222ac46796931781233e5ef8d7725aa0b5c5d8955d174522ae5f6801517be041496988130e9a209c44bd65d1745209e16d88268c5318a45d1861d002a222e5f682db024a23ecabe8bde90e700545f784c317821bbc1028bb106421974965946716361a3a433c2870532519c5d84851925624a49cc830d176120be19d82848fd70f548fc44f184e60132277c4ef09e23dc424347e791ae19423e5ceeb13160eda3afc1710ebd1e2e28b93e704c91e1e1818d5e8d8721cc0ec88f2811b023436188b88ebb13049cc808526411a5e34b84ce8e67046c6c7416182360582398c6d509491cbe1ca84028e37144428990408e270a240948da88b9308cc9e2454787de0f7a284d35b09d513c679b8f3f1e36210c79844ef9cd639e47328e630c6e2fca276d1f7070113a6b6b8850890f3de43998f76834f01e40d3413f827e4fb2232c13302bd07a630d865081e3088c0f4405581e2015222fc6f90e3503be0f680ee88b30acc15a830486070d141814331866207f20c5c18b08b110a62d4904c87f310ec3ae40ef83c203ba1d8c299059d0d2e3c38a5e847308e47fd8fd908523fba11cd677086e515a02ac45f1f5a015211bc92d282a075c483881083ab12fcae081d509b1086e37693b6832f081c260856719ee1b14b6c41958902064e10e96328323005c035899482233ae41a5814f1d71) (q (ReplayFast.packedGroup 6 0x46c049406584fa01920ddc1bb0ed905d6afb81750dbd012e01880250e4e012c028874901ba0b24165852b010a023234ec05b27ca36ba340c4ff28a1163e267842a85871bdc340868909ae4ce4407881717722e645c3923f0b1e0b0c6f4464980120a046678c9127062b9a309c86f100e49aa2e6d0fd0e2d16f61a38da28b632d7c324874e8ad716f4384455984da309224cc559093100fe0f581ed007d14ee6bd84ea89e3362430285cd08d112ce33796b2892b1bdc2c185b1269258fa20bcae31536065c5444363a50a3a321a7c4af0c0a36242e784a902750ade036809480e701cc02741a58b020692102c2d91675069637885b08337105c1c080ed0d5d039629d851680cb0194096819b01ca069410284f10dee0ccc56c8329013a388c5ed891f123a5a4472b8171175a0c343094205825a066c1998ad900ca3f7c139804d013a5a4440a91d91c4622045e441a5802a388c2784065941e03944fe806514e2065c09640658636180c67681b70fd60192072c1a5025a1c14507827301ca37240268a43262e29c20d2c19b034a04b44d6830f063a1bdc1c3833315b2082431682731fbe01341948583013a4d8c7118e352d2213fc5f18bad17b6203c40a865d247e208c8ec85170c2e14ec06441a5825a225c37b833303362b64104870504e6039402683b7013a0124797419b825a066c4188dc90dee06945078be3175a19741088273009a160cb3787b9173e0c9c239901f17b6203c30b8822834b066c6e4811b1062087409681a51902290c2b38211267e12cc2578c7b2af2060403c905312be0d3c0fe892d18ed06960cd8dc904e604b40269317109d066e0cd827313fa04b400a8e230099066e0cd812d04e61e140268be314e238740e68c80833704b4382821d0e4609cc026819b032e07345d6419b8b061ee437581710cba0adc260820703ba2e7c5078bdb013a1a72096c73d025a066c67986fd0c060c6c0db8362825b04b40cdc0bb16da023447d823714d904b667880bb16da23ec536808d010a080c679812d0f0a329c37a96830f7a1d6439f8205279633ac66c8db702d606940cd412d99e62bdc678812d2706329a096c6f3011a02ec5b688fb14da0c6c096928304e6315c0f0804d064e049404e931d19d6131c4468db71c4e0e8c66c967f18f9081640b80bb040a2db205dc49515ee23ec53680bb194e083c483897119e512564838cf30176329c37788fb14da083c24a940c8177241c67986ed0176331447d8a6d276e203c40888150f52214c8ec856b11162bda2b5c90719e6046c2b584af099224fc67588e30cb631f4910868f050e0c643d74907a672372465340bb81762bdc483892919e5241e47d8a6d01762bdc108856b095e046c37684db101e204440a87a910a647644bd8ca7011a132449f8ceb11c631f4a3c935704aa4f2c483497b91f629b405d8af7042225c62b584af0dda136c24ac81b0f7e48f205dc0bb07ee336447d8a6d0412063c139804d011a25c467886f3281e37044078815008a48fc8ec8aef2c524f2c11992cd18fa4ee424a8cf31c7e33aa4b8c08d009a23ec2b8870519e6039480f963b18f902ee47d8ca714da051405d9378927f24a467986ed0ad612bc47d8a6d035b01e482981ad012e506a2b5c11b0ad6363a496c0b9009924ae30782db164d24a626695cf063a1cf2174c211281a0ba46f348fb84fa1cf2467d23f2c511cf699c8ca685df12d495f42dd8cde1cf2096c12d05ba09746778a6d15ee08244678ca711f62db404982ef25fe355c67848fb85ba02344678ca715ee23ec3de873f04ba33bc536808529c64f2c662890787ee3362467c27305bb013416e8ca71b921d44941942d16da31f40f08a6d011a08d4042937327ee33646db8cea85bb0ccc142800915ee13e467882dd0f6b5154275412d8f0a329c3dc8cf10dea04b40048a6d026a0a149aa92b112f60ec436d828718fa5a0c3da87a9244233ac6d88b6d119e52447f28233095e4df413848fb95ee5a2c27c8cf0919f05ac0b8954d18f902ee10780bb0666389457b82dd19e20a14177c61f2b120b5481f81f3050e0a6463e88b109f209c4679823305de48f245cc1050d0d22de9bc8c0a8873155437f8627087610e4b7486ff1dda189a455c513051d225e30184cd036e0c7c995488b91020274278487982363dba43ad14f1ed91f9e89b832086d3231413c400b8e0a1f9a002c0290e960424005800508760b2c394835306d221d437180511e1921d643a805110f121d643a838f10f30abc75c4875855e42fa1b4c7290e96001401482cb0212002c43a80d708620abc43c94bf04be11141c580511d7a0da475a438b871634c475e438b87160e3c85948799d6e538485d4875886210ec01480fb03ee21d4b2994e11e0921d601483530846111422986ff00a23c5c77d83698a0614441b487cf0f865ab2164c2bf0592480a439c3c507e91d7691d856d89860214ab3452f8406505491d875c846f130411b4205840a12d496b450d85ba325a252ca6f13ce0b7452742ed8a1a002475493f30922526c13b804d094a32a4379821105da2ce4042939723b220545b842ed8922526c286811b05d9129625293f30a1a002475482110a5e15b491e87bd102e01e40428b390236363c25793028a5f4fcc28680091d5214bc18f8b39010a1292297d3f30a1a002475484a500f2) (ReplayFast.packedGroup 6 0x60493b823307fe033c004827d2be2050413a95392672092c4078c6700e21ea49ab888d191d060606a83ff001209f40a081391aa22b0209cc0d507fe00242408141062a04e2069c0092be254e440a88472672304c29581a5076d03461ff80cf001209f4af8828104ea06042ae80d1011a035430993630e8503460c080d3004603542ae827507fe033c004827d2be2050414081a32672085c9b1951101a1068e99c80d30046035413a827d0282033c00482810346085e2038b51019632e456f8885281e31b4407802d0152084e1fd8c9c834706042ae80cf001209f4af885ad1096205ca9c418181aa06041ff80cf001209f4af88281034602346bd86128347060413a80d307fe033c13e802307f60024705828101960cbc34182f315821bdc5b882972522203a0c0c27501a60ffc13e8141019e382c004888509f20fec79c818100460a5c3b480d105ca4ce45b88c671912203c054802c83030024af88281011a005430993c3158e54e42c0881b26be1efc9a18bc281ab03540a0c27d02810546303947a82830544067814126720024af883fb0302061c0cb97231941061eb918bb883035c8c5a44141850222240a880cf03020504a0693351916203c91f875907f6327413a8c1115de08cc3f3951282a3033c13a815105020234444818102824cd4a068b51120e203c40884c107f648fc3ab8c9d15de0954ab388fa83030a0499c8cba82a30a0444482750aba033c0048e0b02a206042b39339082e241ca0683fb101e328491f87e515de4db4119836101a60a5a0c0c18126722f120c0c0cf002a0544140888904ea0024af88e0b282a1304407881b0fca1efc6de8417170e160c1fd963f177220ecad8836107122ef427d965d05862eec08287f682a3033c0c0801507fe05449b38bb68303159c1ff8151819e325458592be828300241408a8f26ce2b7a067c21701a600240d1809304fa033c2ae828107f60f541418275028222240a88181041a137c4078815247e211c99c8c1109a632ea0c0c0cf07f6157413e8141041a4ce43b6415184fa0a04046824f041a09d45c54141842e034c06780090346024c1ea82830aba09f412782130671033e13e80090346024c0a880cf00120a04126884f0ace4ce456f41399c1657ba067c0cf0272382c31482b91b32123a09cc0cf07f60ffc0a8827d0012068c049847904ea061c0c0837f0282077c79c850f027105069148281011a382c0048fab11124ce425e8bb9170e153c054814114d50606069827d1c1651ccb2e88811462095456490051ee23a9209cc009019e034c1ff950107f6054413e81a30126085c705828103920f7c8cc818102fa0e8c1de8ddb0aa24ce4373827502722574195414186c255a2067c0cf06260544069827d0012068c0498e0b05020fec1ef83a304ea222409c820d2672137c5dc9639170d04e6444820d2672137c483880f102a48fc3f2884709a63842067c31302a209f400481a301260a0425782751112391406784c90655033e26480cf035e04e40a081bf02a20d9c13a83130012068c0498e0b05020ffc1fd8f3908420ad43e54367819e06bc257831304fa00240d1809305020ffc2648479028209d495f888906570d9c1fd82810656083426b9407101e205491f88470586241c269c86909a631b2161c28105860232269c8692c52222a1b3c3fb00120a047d5940d257e203c4838c71119e32820a8c27d0012068c049828106ce17342578889041a136c40d87bf04ea05448e58609041a136c40d87bf2396204442982810b8e2afa174c39d08b611e20a8c2810b9a12bc1b3820d04fa00240d180931112136c409874d019e034c10b8e0b2876134c07d811f05d205447cb917285d3034c10b80cf09a60ba4a1d45cda67200240d1809306ce083413a827d05021734304cc1526c632ea2e6c21701a60a0c1b3820d04ea09f414085c718da197472d812c8b8f08346f8854f8b02160c1dbc3fb18190d9e1b384af04ea084a1b3c275001209f414092bf15be5ca4557433984fa002414092bf04ea1ebc56f4283862649e2109c0090346024c1408213160e12f409642138012068c049827d049e084c5578ae3262e0a0c56642138012084c3cc85c707f62aca127c0090502023454d827504261e6454a424d80122f720d1c1a304fa034c13a83ff00460a040468009261a382c3048361041a4de4a9c880f0fca0fec41d41a39c16153c13a80cf042e002414084eb0346061c1898fd7171a093412587f107fe13dc00b81bf09021734127843d09f6386c1db418781a6085c44989b50232061c174c3ff05d1068e0698217063e13344da40f588ae07f407a84f706cd035667485850c06068c27c86fd05820ce418a80d500124cbc83d8275187616441e0855a8c1313ec011926a881b0ae48a842e987f6002423c814108b65404240811f01f6034c13e8e0b05020e9415c82b30c1212bc1ea827505d229ac8b3837d182e1032174c27d1c16002414082e9011a1cf47d586ff058635b2483cc150ace3042445cc9d266a3382440c009050252842b38ae4909f4ce45714831a786159c8b347eb8c0616423d7caaf15c64c5c566476da6c65c8c606475980120a04b6e8cbb1c7e32ca127c24f08491a8637c86a117851cf600487448deb14d46f442e9850202341a6930c823b012417440e9823a57dc074847a8dbf))) (q (ReplayFast.packedGroup 6 0xc5ea108317055e1ae2244c5bb04f111b60db8591246a4cba223ce47090110467778fd9215640e4078c14f01e10eae5ad889119a10d5e2b391c685970a6c00e4059ac3637b488a8059212103c606e82c8812b088c25b4029833214b2002d0d501e2448c00280bf0d0e00a41ab8f69012a451421b88490f9a1d2c2238ee2812b0d5c7b48005017e1a1c078912300520f0489a805d059621243e187cd23f61d2cb558483012a043c05f8a86812b037c06e809522710b2e1ab8f69078244d402e80bf0d0e03c48918029068610ec8a6902b055e3b8c111909f029e00c406e87150e8e1e9416542178a0e1f343f1883d10b20e1c10b435787ae451400280f1224602fc3438029086e21243e191fb078a44d403c8507019e0eac8a68489091e41cc4c98d972272120c9a696ce800b44fc8a585bb017e1a1c0789123019e0f541e183d9228a44d47b48b17086e0d5c20183e11dc6053c002805d0f9a1f8c2718e0486af0f5405f8687228a03c48918029070e0e741ab8ee3225e1f340a78cbe817f02fc078d4c5227d02fe249914b017e44d4771902b0062088c067802b1ed2007c00c913f01e20e7420183e107e611041ef82ad213e039c89c84532a3e11e424f8a5a81e3448c283853f00ba0d1c77180310446007c8978a6b10b21f0c3e791fb0e1603c490d96ab082216fc2229289227102fe7718493229640ac01880cf00563da400f8e070746125405e80bf077e448c00c83430a0e44fc272885908021f0c0a587cf09ae44bc26886350b1a04343f6825508d9135e1ce84d689cb0efc06784e4892b12547718493229640ac01880cf06a6578c272c019070e29ac26bc3ef0805124e1e891231dc6033c0158f69003e0f0c81582ad057244d4018909f229a0174249913f225e0e741ea91450baa1ab457e913889a7041402644c385721a1a24ac3bf2245123e2b98489831e0abc396909e8757033c7b4802b0d0e00a421d8e071e7a1f0c3e687c923f61d2c42083d9078a452c89a853f001a0eacb5583d7228a1a243eb8937091213942c085c10de23df204ad609213d0036006805723fa0252219d47b101d105e5e191c11775101e9d596ac85bf3e9c79582551ffd0b2e16582bf259e0b7a1ffc6af05d90fee6fd935311a10e269a6825e86cf06bc190433982e2197426186ed09b64c7cb628813101e204404287ff0f521d5ca3392cb050e10cc96c8947173507ee32e81fa8657033c52542e1865202a4b1487890ec50b361af95f28513033c063835f050904f600e82ad027909d615693b483bf0074153813c833b0b34063c0c72cba0d7c13a82891d060674049916703be0b8499a837d10625c8c64442e19d061da47c1836109be4ce483c881315aa54f4646419d818e09d41af82e115f60c540ce42e1a7861da474184df26720b94408881514962b54633875723b21fba144c0c706be04d44e5935525620ec436686db2c0e4f641448543055e0a9ca12819da6720b941be819d22cd0a2606393550db626641af82752cba004414483b2859b4ce46054289870614749aa40c7818e2b0414482830d450a261448ac100122724063876905990a2614480c7158212bc1db859d0d450a2606384e705121a8c17084c305d90b862738ac10012272406382890d461bbc166cb2d25290a260638ac107120ce213bc6ef041e472c3de87b30e7e16049ae86312422357c99180810aca21da0cec197176d031e5608283168e2b0400489c905c20d9c6058c93187a25fc4c08c4d07f609dc648832b059a3224aad8c210512204440a875723b2031c0eb8099000e09041768101097e0672166cc91158200246ce89c885132d1c170860f12fe2604aad8c211026204440a879b0eae476406381d703b2026404d8007059a119c14480dd18ce06749a3965687f7354c5db432b9582002464989c9252a0cac2578b472602204440a875723b221f45608009139217c44bf8981189a0bb458781070202026404d846686cf0fec1b38ac1023613241c4957887f72b0400489c9013a324c5a3929506561da4a0d83b7897e0bb21b3cc8f158200244e48c9304220d9c273865b2c2e0bb21c4d3ff15810d9e56080091392027418f93e12b9e01e42578bf686733914399432b9aa602143cb42ab8b761aac681966905550b86101820f168d0b0e288851320610af677b95e1071e5ba2141c11b18310a066508c5305ae2bca13eca3d14b20b5c4f8426388f613aa091c54d11ae0e942bc41218242048c38c424f88ee13aa126c60f1049085e06794fd1336482a109d2b1207e19a20d1cb110d0d06062f59438828331a4950413995b611a206ac47f09d5034e1218c3e81a3216440c8e66819f0ffc13e828101aa0df406a80d301a208cc1ff80cf001209f4af8813904ea22da09cd539101e48fc9bc8aef07f6322206ac0d301aa034411980cf001209f4af8813904ea54e49bc8807101e304c91f8aef11f904e606980d504fa0024140937919722b7c379940d04ea203c91f827d0502034c9bc80d104663044577821281a703541ff827d019e002414080d30c9204e499c8cb918da2d4456f81710f3a04b2069c27501a2035411980cf001209f4af8953901a6203c15e923f0d062bbc1fd82f281a7050406a80d10466033c004827d2be2034ca9c880f247e160c24a935f04ca098c05281f526720b843b7414181a2) (q (ReplayFast.packedGroup 6 0x212e06788d0907b033c4b2483b819e38aa41bc0cf1efd20c60678ca283a3033c0e8482d819e5842410c0cf1475206606793cc850b033c1424221819e08823fbc0cf13cd1fc606789ec8fdf033c50e47ed819e22523f3c0cf11411f8e067889e8fbb033c45a47d7819e22ca3e5c0cf141d1f260678a188f8f033c4ec47b3819e282a3d7c0cf142d1e860678a068f33033c5224797819e28b23b6c0cf148d1dae0678a088ed3033c51f4763819e29223acc0cf14811d1e06789de8e87033c4fa473f819e281239ec0cf14351cee0678a2a8e5b033c5344719819e28ca38ac0cf14cd1c2e0678a648ddf033c4f246ad819e2932351c0cf13e11a4e0678a608d07033c4f14665819e2832324c0cf1441191e0678a628c63033c4fe4609819e29c22fdc0cf1469174e0678a6e8b9b033c52745cb819e290a2e3c0cf14e517060678a548b3b033c509458d819e297a2b9c0cf13b515460678a288a9f033c508453d819e277228ec0cf13dd14460678a3c8a1f033c540450d819e28ba27cc0cf13f1139e06789fe89cb033c4fb44e3819e275a26bc0cf1401130e0678a7c896f033c51c4495819e29fa245c0cf144d112e06789e08893033c5284415819e295a1d6c0cf13f50e2e0678a028713033c53a4365819e29621aec0cf14ed06f606789ea834f033c53c4169819e294a079c6f7097e4b6cab3403999b61434576402bacba09a423f400f812e1c32001c0031dae531476f400386ba3b0c00280390d0e000c773863708762f8400789ad06fd003e0678a0f005639a40d38ee1000a005403d83d50782122c772800f1db5000e76f80390d0e0d74001802b1cd2069c7708027000a140c1a9844b08623b9476e864701e65ab43e6873507823b6c0a4c05d1b26063c00740f3870e29ac12f84530026250a007c53f0f861f1c8fd8837075a1dac2418448800700e4343802b1cd2009c00282af1d6203740018145021e1d1c78a400380721a1c1ae82af1d62037476f802b1cd2069c0678a0f0422136448e8ec3004e0014281835306863484550814900063b740b4835b01e61f3403d94610136003a0b4c3871b2229aa001c02b1cd2069c77080cf141e084426c881110a60abc75885e1000a140c69085cb02d20e1cb22847907822f8c2228edb0d26501c20a865b000505a606e802706b603cc3e1807b28c2026c0de4039855a0ae47738ec31d620e2476e80050c6e0d4c74b899702d20afc01c83872bde1e84171845306c90e2624a800486bb3b0c0158e69000a0e2475282551dca0f0c76d835d1dba0e2c34382ad05723ac477384958bf63a5a1c5c02b1cd200144b4843101be1f0c4aa838a86bb00ac73483891d4a095477283c31db63b0c002850306ba1f0c8fd8d97090612dc34384c307aa3b84953872d0929130e3438ee71086582475844b7800a0ae41568ee71d6205a474b444b886e0e2e1ea8ee086bb00ac7348027000a140c1a9835906ba0e1c53595ef07aa175477084370d0d0e26761802b1cd20014281835306863a5c00c82230a26112c7728edf00720e7424f83ef07e20e2c76d91fb0fba14fc3e188211b6616fc1ef84b71dba114ca41849d08ee1a1c21e8388896f170c21884c31dcd127e1ce8403819e100a1c5c02b1cd20f841f7838a80730014289802b1cd2009c28183531db229ac1ac828f0f8618dc8f18ee7007212561578eb08897001474b851306a608cc0158e69004e140c2ae82590efe211424a844b1db229ac1ac828f0f862cfc3e785810c69112e7618005005639a4013835300320f547708e1f0cfe112a24ac35300320f547708e1f0cfe001474b85131d8600ac73480271b0e29ac225c44b1dce303c21a86370e75112e36c85d3129d0eae2b381f4871310ec773402b87561254752800509fe3b0c067802b0d0e0f5c1e283d31dc23b6c76b89d50f86478c8fd89931dba112c77382af1d2e3ac439680391dbe063c1c48ed8892b3b0c067802b0d0e00141e9857307ae0f6476b818f1dc23b94281872d1d620abc773844b8c6e1a241fc43ab87b23b921c5d4fd1db507d61af800880730afc01c81f486fb0d0c934885886730e2c85590a3071a3aca0edc09104421b420e6c82d281d05be301892681b712fc026400986fa05bc0048a5d0422036c09682cd0756332c0e68b5a82df05bc06d84eb2a02076c1d28cd083b705bc573837d07562d6cae2812c82df04b419c849516b605bc19c80db0e0a076c66886030895076e06d870515ce04b424a8b5b020a12fc10688bf10221d5c9658c75061a076c52e856d1795125606d9695025a024c66884bd257e324219cc33906fa0eaeb4a80da8673002452e821101b604b45ad837d059a332c0e6c785039a334419c8c74859b11cc91c40db825a0b345ad80db02df4b3c64840db892a0b345ad8ccf025a036c573810505b6312c3a88c7502e24b0a06dc12d199e0b345ad92d3102a476440888530eae203c91f8207097e26744cf800914ba1e1466885eb120a31d43a88c4b0c1e4ab41398bcb12c6306c1d5809d2c2e1a4c0ac80db02de2194362853d0cae13fc08393f50a2d125624a8cd10cca13aa24acccf025a17ac1668b5b040e390427589052382181c2408c7523aa312a166c283199e04b4573849519a217ac2c382cd05b6312c3a88e2f18e91256049858689273ca47ab814f1ce5123e04986df2525) (ReplayFast.packedGroup 6 0x26a40af9297026601dc46340898b76100c04f85bb0af21534b3493612cce061404481e503e602cc05b83f707aa231c7bd974b091f13b40d043818b761574440918517b22d9c396883519c10906b84868a840b44c40118014834304b40c3c64f02761f745b78cf50ba64da45f041238b760a14091809f0b760f0c2018e370b31048e0c385bb0342193c23a809f26c222c4b348387030a387c091859501aa035c10282b3055a234c0ba813b0959081604f85bb2cd2387c9b0859524861fd40c2841f139a0a9c2cb8dcd099e04ec7708f672052434c5f58687003e053c66b81e7844609020d0c09f0b764d840c2841f1162387c15c82af1399061e04f85bb0e124d84b348e37034218ac14d8186834316ec59b41878b764d8406ac5bb1106165204fc0d50d361a9404f85bb06360c5414280b90b420fdc13c84cb103d035604f83f7013e23e42dd81e7030e16c41ec83d5066a06842ba827907a20814279877707061c0400880131bb60a144ca854324c225bcb1a80d5158222d46a04205813e0f542dd81e7030e16c41e883d90cfe06140cd824f083e123c0f786e31a82081431b88cf137108168d186e122e107be66385931079079e2ba85fd265d061e23b83f7013f15d41ea867f030a061c0f381ef013e081434694030702180420f83c307a20f6415c82af000a000c34384c5092212848148f7122410e062ba82052806061c34683d503ce06141ae83d102ca547c1c082ed09d50d762dd811508ed0bbe2ae8821116a4f241794205830e16ec2ba81e7040a092445042058aea079c2dd87ad0db21a7c23d83d10ca6100a0f7c3d50aea061c0f385bb2b9e024c354824901a9027e2dd808d030a07bc37d8205013e0bbc1ae42058aea079c2dd81ef16fa4e0c5479379280608120f7c5bb0aea061c0f381ef030a176c259835d0b821c2c26185c70fe209cc3798127110e122a2edc57503ce16ec5a88b7d151e4a0c0c681e3256a2cea259c5bb011a02140c284b28b471c041ea863e83df061c2ba81850b761a34a0181ee896712cc67d857b82e612d42d144b39a0e556cb8b8cde830f06142dd831b062a0c7c4bb8187011a4ce465985c118da2d4425a8918830f0c6c18f8585030e061499c84b30d5a2d2464d854b896a20d2259c1850aba16049049312830f06142dd855d002a10b43508187109a4d042c087bd265a2f4a0c3c55d030d027e04285db013e226c66f41ef996632e42e08c9d195e31147448b50830b0f543f981850a9615d42dd83c3111a256c0f081ed250623ec3d681ef0492045492d41858fe60f542dd855d0786250c35584b30aea22344ad950706364cbc0f581ed030a0a1495a8c431ba615ec4ab925b113e338c2754957873a12ea4aac08d168a02143cc47f387aa1fcc4aa89430b7619bc38086b50b6222824aac7f30636250e1ea854b8b764d845b9854b0a9a55023f9c3d50fe616ec14283c3096622344ad81eb03da061401d84ba8fe716ec9b08e1f0b2a15e40f6854d0fe5250623c872308ed24fe0328bba926f0c147d48d391f2924d673d843b1d4124b62dd869f0d4a1bf408a49299e9a3d3c7ac8e671e66140c268491f9eee3d1c7ac88431f1524760a98f2a920f0cf412448fd8b76100a47cc5bb03ca02e4941828491bb1c1459b46258c4a100a324cc1f171219249b48b2887930f24a5348c5838a1652452c8f9012520f67c28f548fbb4414ae391b08f635c8c54f8bd705b62e723cfc7cb114a2f423c6c5bb12811d862a984ce8e9f16ec1b481ed11b917f62dd85fd0d2a253c3a747538b76157441e84948e2716ec24484028cf34ce42e6464d8b3e1932244c5a1017212220abc5bb26c226a42ca40bb8c9e11bc382804f0176385474584530832074205dc0bb1342044e44f81132a72237c0ab8ad88b9f173c0db42f9a502004c3e041f986e64a94545801c831b503c409885d0f361bcc16d81252a8e063458d946c83b7173c33c415383f2013a044c4fd118a0222050c329013a1d8201ac0a1006a23f2050c3650a22076c9bc40358a22076c3df803525fe0d9201ac31907161f24186876302e214440ed850f0f3e1c4c10381530d4608743d8878d04fe09cc24a873b05f208d449a89a7006a182475192c3020e02820a9c50f0ea61e7c28881db288a0494a279547041a054c0188319004203741c5830d0ec605c4a5b80a18fba1f5c139827f0e76125405088072a89076e28782d906ca076c47ec50f06320e2c40d92d30c11076e186876306320e2c0b8827f092a1f240ed82730e75076e3d8878d046a58c44d340ad98b602b2067c0cf03b512260678488801b033c00648fb819e316213ec0cf04f90fee06783fa8b63033c2d8463d819e18f21a5c0cf06950ade06782b6894b033c2524369819e0da246fc0cf1f0d1cbe067872e91a3033c62a4593819e164a417c0cf105d017e067805e8767033c1d948cf819e33521d3c0cf074d1d3e067874e8833033c20c48b7819e2ad213cc0cf04f110b6067842c8813033c20448b5819e339a2a4c0cf0a911eae06787aa9167033c46f47d1819e1f422b8c0cf0ae1165606785949143033c4f4489f819e3a0a44ac0cf146d224e06789be822b033c08a4891819e41a2124c0cf0491222e0678956910b033c9a64881819e3f2a43ec0cf1aa521de067949490cb033c4e34859819e274a427c0cf2975))))) (q (q (q (ReplayFast.packedGroup 6 0x2606a8053090202dc03b878d0b76100c1ec8e3700460f441ea809f011204b400482bd08a60de41f98973089a39bc31c8a5b071e26bc8bd87530c6e393206ac0770b76014c044846f0f1a0454159805300ee02243c685bb08de04541ce83c307aa027c06a813b268a0c8419e80ed0e62129a06ac053016e01dc044878d0b7611bc08a847107b238dc01183d107aa0354096897301ee032c19e80ec81ef022402983d507a201dc3c685bb01aa04b44b9845508ae11bc169811481ab02dc044965d00a601dc044878d0b7611bc08a83f708e20f6471b802307a20f5404f82ef067a03b44b9888101a903b62dd8455166d03560298077011211bc1fb847107b238dc01183d5013e15743a08493119e5c8cad28637070102de029809f00ee02242dd855d016e11bc238808d002a10bc3c68115040e0f441ea83f70f3e0acc70a85550f62557415486372e460e0205bc3d100a6027c03b8089002a02dc239878d1dfe103c37381d12cba0354389845300a601dc3c6809f002a16ec04680ed02261f4472840ed90b23eac9b38bbb1536041408e40d58e8a49ca05bc09f002a081c03b809f085e16ec046855d016e2f245e68bcf0bd6050205bc077013e10bc2dd855d011a2394a9c93132b4a2044362852b10a61a445f840538112014c03b85bb1c3e15e42a683d91009014e1ec807700a602240768373016e38dc0b29241078635aa05bc09f016e57dc02980b700ee02242dd96b12cea0acc12440b780ee014c2dd8089016e5ac4b3a80ed06e64a7c04f85790a9a03540968d5d0b1d035602980770b7615e42a680892d6259d40768373253e027c6ae84cf0856061a05bc0ed00ee16ec0299361013e022422e8b3701ee1c242d980d5016e0aaa06ac0770b76014c04480ed08ba2cdc384862d1c3e56842a4828526c24a7c04f91bd01aa000c31487f501ae106c0fc813b213a40a416490d281ef16ec07b8fdf120d03de2dd936111ba1812076d5dd00a701dc04485bb01da014c23586cd0db62c7c47e8279091207941428ad3078623f404f839707aa0f441ec8eeb107207ba076c077011203dc27880892cba03dc03b85bb26c259a470f91f70af203e423486cd01da04cc159898b07aa16ec096809f00ee5abc0c3413380ee16ec2bc854d2cce027c19f813303c2262c1e484ab034103b60768284826701dc2dd85790a9a599cb34809f01120cfc91c81e102ea12ac24740f9813e01dc04485bb08ba2cdc3849239067a0c0207bc64f0112187403b85ff0ca21c142dd8e1f2cd20744076c5e30b2902dea6f8320813f16ec04f82850632353436586cd2d2a086403b93610112181405b83cd07ba02441fd817b2b9e228c21287ab08d102de03b85bb26c2027c14296950c0a0c646a686cd043202249f087ab07aa05ec8e2870f29b9027e1ea8089013e0f6405b80771c6e16ec9b0898901da330412496950b2903b62dd83190566231205bc47102c1027e03b8e37278a23f203bc5bb00ee1b5c044866d1986189203bc57501120e6c2dd8077050a027cb2e83d5016e1bf435280ed07ee24b412495cf02ca27cc07b83d10b6d03de2dd855d05da22447a58d99119d03b607b80b70aea02241cd85bb00ee0a1404f80ed01f213f415689c281f302242dd862481db03dc05b85bb00ee0a14076888323ee1b3c13c85d50d4a1bf42ba8089073616ec03b8285013e59741ea85b705da434207bc0b70d4a1b3c2ba8089073616ec03b8285013e597415d80f701f246f42ee886106f622b207cc57501120e6c2dd8077050a027c35282bb2cba1b3c37e80f7132a03bc8fb83d512e61dcc09682ed0b0e0514ae790eb11320e9c4db8d3d0a56233a07bc57501120e6c2dd8077050a027c00b88cd01ee4a949ec8446816f16ec03b82850aea022459083d50736027c35a831f0b7601dc142826d0b4215d4044839b013e59741ea83d107b22284b1182b301f204cc238808900ee59742dd80b68267008c70a8dfc81f316ec2ae86af07fe008c44840b785de032a04fc69f0d2a1b943d6407786364a0c0f285bb0b0a1e1438083d5011201dc3bb8335049209e41bb840280ef0f641e883c306364a0c0f085a303ca16ec3808dc9011215d41cd83d50d2a16c430087ad0dd222844a786e52b7e0e1c09f898f00ee007415c80d7040a02dc953809f000a1a1c07c8e5e82473cac7b88f1a81f30014343918f0a060414200409f8d0e2c4c04f40b7811215d41cd831b250616ec3c286950b621c043d686e503fe3724199855d11ee176a04fc0031ebe41ac90f918f044a016c233408987a2027c09180b72d2a0f6c044409f824602dc18c809f0b7659a470f8a232d2a09cc9b083d507b205844c482490336055205bc5bb013e59a42bc808902464d840c280b701f20ad415c83d107aa0f643e08013084e536c09d862d00ca0d8c11c8f272bde45bc455904481f30f441ea80b70b76027c9b081850336068205bc089013e048c0c2839d128202ce186833d067617d2044c089055e027c2dd82b5057215e42a696671c3e048c0c294db0e0a5a5419f84cf03c2078c0f280f909760f6403b40898246022418c821907b20f547b140898b7602241e883a107b2027c2bc854d1c3e048c05b847501660acc1ae40b78b7602241e883a107aa027c2bc854d26c2599c09181851ef604ec23d806512e60acc0e740b3843a) (ReplayFast.packedGroup 6 0x33746ce860884f7141413d457788ba159c1c545758aba02142b8ca930ace10922aec6a30ace129a1d5c3ab0451155e065832f106a20822a9c25d05091536042825684531a4c10881f52a721bdc8b38bcf274a08a22a4c27f04cd048637b880b102a211c8ec880f0f5248fc40d8173096a08441948583013a0284133925510e2244ca3e9527005e144c02d808109fe048413c435f86be255205dc35f0175150e1af893e840b0d7c10241f986be07e224fc35f093d141e1af96de80970d7c025412d86be04b2278c35f0e5d13b61af88d0811b0d7c04640e386be038a02fc35f00bd01de1af807688bf0d7c22f406786be019a20cc35f083113a61af898289cf0d7c56244cb86be18ca262c35f0ae1130e1af859489730d7c63f44b786be2392065c35f019512ce1af8888895b0d7cadb44ab86be3182254c35f18b90a161af828488070d7c20144a786be1fc2250c35f0f3112561af8b4489270d7c568448f86be320a245c35f157112261af8c9c88db0d7c582446b86be170222ec35f09cd11361af8b50888f0d7c65c443786be31b2212c35f151d106e1af8cb287fb0d7c61a43f386be130a1eec35f096d0f6e1af849487b30d7c24543d586be30121e8c35f165d0f361af8b6487970d7c59d43c986be2c021e1c35f17f10ece1af8cfa874b0d7c4a6439b86be252a1cbc35f15bd0e061af8cae86fb0d7c5ba437b86be2dfa1b9c35f16f90da61af8b0686c70d7c65d435d86be33e21acc35f18c50d2e1af8c84866b0d7c61b431786be3402180cbf11f02143a167c8a7059d0be692f8605055e4ae2177c365178a02145aa42d38ce612a41e385528593420c12a91be8193026c06442ab87961d82055c0ab1b990aa627f91cc84f70664344827a853b004c72c424f8dbe2292114c273183d088e4bb966f113d043627f90e480334bc4267400d801a0a74762400d801a0024769400d86a63a54768851304463b142838343003227cc9cd83c51d9214fc08688490f8620741558ed50b8a170c7578ecb10921f343a587c323f6013c00688e12d550436027843707ae3b3a00cc019049e0aa200ccec51da23a5473382290466144c11185071a3a36cc3e187c50f9e478c8fd882b00323b1c27d921b0c6a12e4a4394050c1a16042d48aef021a1e2402e853f2d561b2432f837c80333b147338db300321f0c8fd8e6709d6127c1f083ef29fa3b22127ce671d8a009c283843b086210dc2758ed51d963b3c2e8824f06b21f0c3e791fb059211142298ec724363a52164c41f294a120c3698ec8845308a41558ed4849f0e1c27d8453049e1274600843c85570ad400142299d2a399c751805b0a823b14013850706860aa479e80030f8608a41538eae8553013c1598002853b5314275428d863e06320b6c583013a0ca410895392e16388c9b18e350482203c40d8041008a48fc92a85170a82016c090806180c205b44914121a96e1c74a7981210ee105b604e816c84ff00c413c416d82e205b43c542798a82016c00f805108ce1c84903881d051a3392126ce2d2a721b1c32042498c1a5a940ec824084631304980881110a61d5c40787a910361bb4192947928ce05c4990865d239201ec34785c510d60284118871c84734d9c11b85cc8463026c34e420588060efc35d401383120c6c0b4835f00260a142d08402802705a4102835f0c0606dc004859103120c5444b86fd0c5a0b04383907b0c3618640a283cf05660a9c94b89a90462092493b823916f64b8c58e83e1002620bc17c927504ba07c456182fb20863dc4a7f88570ee21dbc3f087a529fa0b8c15f90a48493062430181b70dfa0b0430c831b0b2908e60c4831524ee0fd420142318c06344c236421f810a15ea105d20910690816102818906360dfa102c603001216441af84af03120c6c44b812d041622ca0b4c00903120c6c18f820502d21fac25788b307fa04b4105d339106a2d2a0b4c20503120c5418f831b08ea11bc00486030dfa1cac1d287eb0a6e181c25789271756082c0b4839f07ae0acc17d420b913e136499c88130aee2d3410f8b4e82d3227c04284d9257e204c2258449043e05a2102c3fd03120c7c00a8315063611d400487eb095e0dfc046889f09b21bdc408881b0eae1efc8e58a9b1752041496541f988de100a0a5c14b1e7507be04286f71fd1019613f806483ab06ac0d783de83a30024a3b41cf8b4a1a820d0d6bb09d1066e44b847683130024676418788e248e20c2c0091f71058600489d082af002418b4155828a2202099c009063a1c0491740c18406030208ac2b9041503e610381d481ef0a749da40ed92ea1d6206ac049046102de3118d0c8157046c4b5409f80621102044c557127501de05583b280a70c9c1264009801216ec06a840307860f5403b966926c2014c04f808902762704229874e80130224b2e805300ee1e342dd80d5080638dc0448009081e1982004c05300ee035471b8481001206540ab400981aa014c24085bb080601dc9b08089022e22bc004837906d1002602980d50902057404f85bb0806045c4578c2d0012022409b80b700ee1e341ec8e3700464d840c489af01da0bb407b80f90a5609cc63f40f98aba569207bc09f00ee15746398b572e4a3322076c0d507b202dc03b8e3700460f441ea8e6f0c7203b431b82b3229103b604f80770b760d2c1c782b32241)) (q (ReplayFast.packedGroup 6 0x155c767421b80360a14062819d08fe081477541dd803606740ee804926722b820eec01b26721052062c587018a0a9c9e340c586c2006c142819d01960314204809303ba16549e285670466227c12c889d0f05031641080cb050a086c062804915c21be41078d7123960bcc3db93c50efe33fa145d65d007601ac15382ce8437208406582850e6e1ce43f2877f1abe095c2e482f283bb0d8479c80cb0b2a208414582f2803709cc00d41a78ace0c0200dc19d062e006c0ee855109ae065c287821b03ae02a438a93dd032e143c10386f703c208746db8173034e503425a88110eae067c08285d28437065c28785830dee086c0f0821d067605cca06880f247e00b413293d30ed9086e0cb93dd0a1d07760ce801b03ba388c18b41dd862e2cc406dc0db1069006e0ce83171b92077400d821b094e30e455d86eb1ca9086e18b8dc90036046c10d82f11872502425c42f1813a090200dc5510a1e006c98b811b0eda086e03488e283bb01e46e4818f033a0c5c0ee801b010601f42538c3912a2254c55d86eb0ace084410d811d1ee6203c6f880fb03ae026c3d486c511c6301c17894090bd1129e711801b8aa2143c00d856725f5077603c8dc9033a0c5c08d873311c612bc25385510a1e07743b644a780f21ccc2578dc9033a0c5c711933f18710c5e1f983fd013a0c5c6e484b71ee604cc386807906324f8218bc3f3013a0844004859106e61a2c11b873723b20c5c0168815091e4c644d8449380123a447ff82291f3906760ce829d01d911a69e2840284530a1412e851316c50676663822908d2163410881f50dee4c049d28c1d04e6163410881f50dee4c049d28c93033a14b2114c58d042226944d181f5075608a425e931119ee05042bf857d0a02179c9f74469896212fc6668b5d0cde36d4201444b85721c8439491e3106653cc4c682bf055a07da214c2a7056a07da076c40301da0a149e2823303ea08a41d582590f061e0440b87bb24a60edeb48832a81db0edc58580ed075610a21dbc0ed075609cc11481f5085219241db8869108a1dfc22584cf2a2608cc12c444b875600248a34429935a00248fb83c902ce161c8b990471e163dc48da4427935a0f266cf8194876f07d498b819716810e5e004904b2376443c8bc8f711e2103b61d58273045207d418c864910d24c5c422877f04b60c34076437198722e046438e1d0a1d0b261648f8a86d3259c15785b886a3208417980cb12be1652199c557076e0cba158d16b1de245f47ed893923010a561d7840285171bac2b392328463168405c887280d30c3403440cd86761b42034c06902fe08644f9835080d308c46e68d1300d20c24365833f043a0332118c84b110a344ca8994cd10621ff41578309273a1b5436586d70cea06dc19f81e3043a25bc28f82310516109c1bb837108050a2e234813b099e098c8d091b11fe646cc49c8f0684630cfc10e890d1dfd071e59981bd9c460dea099c13306d202340de8425046e05ca0dec1bd038e4afc1cb41c7ad2a04cc1b481bd025a11b418c85eb02e60844b0b865b0cba0f2424984c90b4a071c1589148837b04cc1b484bd025904ce09681bd097e12c421283c902664ce41cb41bd811a05cc108828b08da21b440a91d9037a08c421241bd82e6084404292bf272e06f41cb428b83124afc18d83968463024c2968dc9072d06f6139848a830b139c54e417382e6112c00d84e3259e1fda0b9c7c7094e1bdc00d84e3051606f4405880f0f5205cc11887470cce4e340c24231894e006c27181970d461bdc14581bd101612d4103831b03121474407923f00122fec3a885e10a7a183c9568b3d0a5609cc11986830ae60fdc118428b85161fdc004801b09c6131c16e92cf08950a2e00d84e30f8e129c0cb86a284632bbc377418584e615ca00dc2310896006c35192f50fed006e118844b030a024c30187f70a3a006c29642319b921a8c25387c70aba09cc2b985830fee12f46e8401b89623724049937908960e5c56e955b2aca4e1440783a300362b5a081c333050903f608180fd10f5043e980881110a61d5c40787a904221bdc32e932128f24b2c8e4946710fe498c04080dd1b5e0a2c3bd87790e92210408785f7052a54ea081d30110221d5c108823102064b2a14ac60f064e4c044088853102621743cd874d101e1bdc16d9547288a55b449595190b8a037429394ff0ede21043c985f9052a10a4a3c431d83120c7400a45c1897e170c2f685c08b8714842bf95308b8312fc2f28637262254c42be920c84ff05b413f45bba5ea04b22dbd555025916c6185956480c3145c018805b003e01822d2c30f2d75168e7478eef08763c5a2ccc04f21ce10ec88b4597a9fe00c462f45298b3232f420a852916a608dc5e142c7858e51ea294c599197a10542238ca9097a4c0440a88470a5216042cb4529882a111c2cc8cbd195212f4980881110a6132464f934718de14a45e14599882a111c2cc8b53270a559464f83a310a116662238415178620d425f8ca88b2f35845e14595974e2b2c63245939fc614ca2c8c373010a0fca2c7c1531fe91616153829b03be0ee49da430b878a0c7c185449b823638a2185c4cd03a10bde24d94a525f213dc68b42a1827e11ea033c28500d60244033832106160bdc15088b120f9042601081091012528a2bdd01d21ce13448784579825a) (q (ReplayFast.packedGroup 6 0x47dc00483df24ee0c5418980ef052a132c15e40c788d200a404f838f23ee002406982730116003c29583df24ee0c4c15a8153001a161431b80c70175034e04582b50052003c04f852504ba002420183c107c2003431b84291dfa39e478c8ea129fa0afc900822c813f47dc234808b0566034c15982b5046600a412e800f00120a9c20183c107c2027c85581f71e8e430c7d790b50fb23cf204fc0090246027ca4c8d3d00b2013a04fc1230012027c82888431f35027e15f809f123a3924747824b006253f4900822a813f089c58980dd123e210c78b91bf013e467a091c22700123ddc7ec917d20723bbc8b08b1301ba027a069c00923ee022c15a8029054e03bc2aa86270dfe0ce473684fb01a641241aa8f0e81a70094004819904f62c5415f904e81930a6c0ef82472769031e78981991cf1022e0458468805309cc01440c5a9fe03246ba40298052003c31680c709d500a620193c50466003c04580290656556c062881107561dfc18f887d04ad00a601493c4818b11a4007862d018e07d411982590f061e0440b87bb248a0eda014c233001e18b406381f50de2489c3db877f01160acc0768257009e0c7c01482e48117003c316808b018a09cc06340c580ba097403591f7046102ee22682d90795022e059808a80d701ac05540b3801a00141c791f72191022e006827300ba051412e80ed0336344c00290111e960b94042905680bb3694007401b81a6091446b400fa3ee0674059805d13e6022c15a801b0c9e0a140628537074e070408981b50322256440c80791dfe11e409686f7114602ec0fe800f106d044e21c8d9112e50176045801b00ba0ad4327405d81660a14045801b033a00240f2811304da01743138d6d1cda2c4c201807708323e0ca0b82bd05ea10f419c843904f61bfa02ec08b056a002424f83ef07be02cc142811304d6022c00d801300ba1b9c3258d5508c609141b3405d81160a9c089823303ca0674004805d02460034a4c8d3d009e0e3c02c412380ba0d0c00d801301160a9c00480b322a2127c1f783df07c20a14089826b03ca06740d7822702be392418285c503a6092c12f81231cc5097e29f80b301160024a7e80850fbe1f8442087650be6142c2b3943303aa4ce4226424b9d0e0e3c7f341d3a67211ac2b3836482bf067400d808b0166079424f800907de0f7c8a882a700ba06bc81f84af06c20a14089826b04660374421824b0862074c229805508f2057c0ea81ff04be136c99c88130a1a477c2244297a67213e212fc4db2672204c40887ff0efe153459a424b825a22cc41a894883a746bc1c78f04835f12bc0fb886307f210ec096933f1165017604582a7001202cc8a8849f07de0f7c1f08285022609ac0f2825d033a03c4208805d035e0ba402a9433028a142c0e981f903ee3ea47598939214d074e79b903d1f2a074c81a41f9857e0b8c8f0822c81e3002400694991a7a013c843901321ba008401880dd044e110202ec08b054e127c1f783e103ca02cc142825d0012104402e90ad1d6640347a2831721490176004915103ca0174182903d01e23bca02ec5c5044e02cc0f2808b054e104400d801306420b9c004849f07de0f7c0ce84cf0906062c2298479028a07e47248fd11f2a3c841a3853f00ba5aac28993a083f3492c3d18790822702cc142801b033a0024089829683cb0acc04540b3a3ee02ca077c547080502ce05982b5011502ce139801b01161c14325861b081e14dc0ce8009061a5a546aa80b3070601dc6e6824b052d02ce00d969501160c3419d8677081e06dc29b8705033a0024008884b04960a5c2ad80b307762dea045d1f7003603bc382833f03c609a44d681f913e601a4442808b0a6e175c15d408b833a006c07789ad03f2100c15b884b0e0a0cfc0f281e10e46062404583f504be4b8c328425f910a2bac12f884b1aba0aac09d870283f3006c0778723033a29acaf781f90602127c575808b01110c060ce801b01de57bc38287231dfd07e60ce801b01de57bc0048a6b0e0a26b4391840307e20fbc1ef81f9036e156c6aa41f9887a1a5c575867281df067407781f923ee0a1412e8231801229ac001800522b228c41c7902129fe127c3b883e107de1f84a7e911a83f3086c0ce40ef850a006c0c480ef0c9e058c23440ef850a006c11880ef02274f140fc803a81df067400d818907a608c41eb8285018a27cc03c806b12b2227c201950102c611e457581b70c960aec3608453138a1b9c14380ef12e604b40899539106e203c3928e550f522bd49108ace84630f1414286bb08050316055806b08d1006e0ce801b050a0314118846908060f840018005071e0974004830107ae0f3c1e08f5f22b2408488d8317a9fe017490094f88603100cae78d1323ee151c535423184620c5400d80c504620acc94b828324ee0c7c4469339082a32d410f8b52850711a41424231a3ee006c0ce80090462456499c81dc8463006c14180c5028a0a140ce832105660a9c15a82e708060c041188e6d0c4e1bfc19c8419004a10e4927430180360a0c142800908060fbc2d083a707be12bc99c8447082a20d45a94283850603120cdd66f2c0e04dc0cd42f1ac0e414c9f040c5818a0674240821ba3ee57ba0eec4470ace32f2062c40303ba031400d82850b4202e49e28f8307ea0bd410d8f8d07820ebc189831516f2) (ReplayFast.packedGroup 6 0xc05d80b5031205140a780e3116902ee014825d00123dac79a94ff0ac23d7c1cf8f648173002455840b5803a00a41c3825d001202ec05a8005000602e406083db010a3dac3408f34818316ec11b846a817325dc226837b28461ef440b85b6816b02ec00280c1016a02e4071c0b70d0d030605d8003000a028c00e8029070e09740a28ba50ad62c7c0608f6d205e034e00f85968183002431b8501045240b40d38f34817302ec0018005003a00a41c38009044202e405a862d0d0e0ae4620826b10ea140411492e4817700a41c382a7056603240608459017618b46e580d3267203c4071827d07c62d52078ccab04722d2a071c5670bde124a069c12d026613b406982d725ea0d62069c363089a1d7445f40bb8182116415380c9014602e49ec82ed0466034c05d84470bd60d8a069c0e305d9030615380c905660ad4051802901a605146e593d905da08cc06080e3a672038c27c80cf16a9038e25b84bf255220d4408835706c9030600e8029070e097405d844706c6113423585eb097a041c06080851f16165c79f40bb92ee117c07187bd0f6e205c3bf82570b224aa405d40d381a604b4099810507960b5c22640d381a64ce41778cab15c603cc5aa40d3819e05cc41b92f5020a13e2067d33928124da45a540b9865e208406593690b2902de14d8275048e04f205ac003003a00a41c3825d001215140a78597205a15d479a40a3819e028c05c84af04da166c2cf85a1003a002445880f72b0e02d405b84cf05da001406988750c6e4afc29440d38006002415c85d1252e1a1c1699473086206c2067c8b112ee167c2cd8e53014602e4257826d0d9e00a400480f70f5a509415382b3062a155c42d8165080a11c495f892709b2204c40788110ffe200c3ab85ab128e32b45a68d49089103361c383cf073a13bc85440b984da007400488b12b7a008c458958704da166c07b859f0b4200740148387001202dc05a8005000602e443a82b90ba2033494b8f99027503360048ae91ecd02e6280863704522dac81440b784da168436b86db21720acc7f092971bb602d6af888b506a1028e1368023003b00a41c3800900f227cc01c83d3003a0f1405680a31b9a0e9c41882470db61b3c36b859f01a60e741eb827312ee02d415a80b702160d440028003231e25f40a2834f09fe100489040b584e6028c1eb802900720e741d386d71062344c00e83d313e60e1c12e800922a2356485c800500061a1c8c78021029e10042cb9020814700a401c83c5015a09cc05140ad8b4202e4a7740a387ae007401c89f300f200a41ce80910156227c056809306a2028c15a81630bfe2a3426140ad8596229c05a40a3805201e401c801d113e028c1e2839d07a627cc1a881b707f6033405682811b3a09f2066c0290c5a0e1c12e812d026625cc2aa8aad084613841828937105210d48f189bc815b159c37583972662222c742895f192d028e237965d06a1025e1898724803b0f5c4f9804f00520034010803907a60e1c1ce801d0c5a01cc87790151156436a039c029001a0e1c004827300e6439480990e7021a08a2039c029001a0e1c12e80092756101c26887c5203620ac2c9401d805200740c883a7031e02ac01c83d300120f141ce89f3009e0e1c12e847b088a228c03980a30d960fecb0480972d9e035c87993ab12da43b204bc6e700f2385415d81ab067a025c38688de814700e400e8191015600a423d807308aa228cb2e83a7078a0e7435d89f3009e003401083d300f20b04310945d015a385415d812d014606ac2b380970af2372412088de815b002415a80ad0d7d01ce00e8191007202ac014847b11460f141ce86bb13e6013c006802107a601e40048073027204b405186cd0daa159cae98578803b0f140148039073a1aec1e9800913e6013c006802100f21b6c36786d70b3e166c13780d3003a01cc09680a30ace59042bc401d878a0fec4f99609003a373444284212d9e11c422b82bb019a033a00ec3c507f658244f980090122190c451813f0356007435b82bb083a1812069c93b0c95028e014800d070e097400490e7203a444c28191e706b500ee020814d0042327c64c8985049a09043fd824929f6026441f403989d60f4c01d8039055e03c406980a3059e56243fa40f184e627cc301864d0bfe058c1d384c307ae2a32069c02907420d8413989f302ca01e40658821018e344caf893c5261e0bca063c8210196024c02585950dd648cc1fb82f2807309cc4f9864f0072031a04fc04b16d100e601d89f3057659748ff80290742193c1b0827302ca01e41fb812d094a227c9878038807709cc4f982b50c9e0f4c1eb83ff054e0322014d1f7006e09cc00780290076027c15a89f309d618b4775828b018f0f5c1ff409f806e13ac01d82a704e600ec01b800f0c5a002415982b502ca0324284883d011722d4025c0cb0126159c2ca403b8052086c01bc08b009606ec007862d013e06d4b19804b013e07040da831f04e60a9c0648819056a06ec1e9800f0c5a00a404880c7006e00ec13588a908f900ee02593c5007635e42298892818f00246b682bd0dfe13ec3448594813f012c68984688097022c159827301160ad4014800f013e14ac8fb825d018e048c20c80d308060f041f08153054e4f1c07886371c7612b4214903d0096440a091c08b08d200a4007809f0a56)))) (q (q (ReplayFast.packedGroup 6 0x49417083f70c8d03fe0838105097e03fa083c12d009a388c2e940ff82e2350c3aa87570f52204426d86bd0dee4e341fe40f381fe04140798c07091e388c3b640ff825a013471185ca81e71bcc25f886d10261d344138fed0f2d039e3388bfb2506078449e40e3897e038a06bca85084a388c0b940118012454401b8057050a0fdc12e809501ae2e942378011113e01f421181f1025a1bdc26f8e2d102a1604423936b19b9035e02b80b110f208548fa96070e660bb409884c9084207c2058c05728aa012a04ac00d21ca406c26890ee8023015c5d2846f00fa02b481f8057095e132404a81f10022107a04ac12d2672352c64b407d820e05ca00bc057015a1324142802908de004420f80cb01c233041388089002e02c402b82850052032c0708cc104e202243168387055a02fc0018a7b10020e7c33d401780ae0a140148387002e0ab405f9133204634e484c40178c5a015c1428029070e00244be8003000a44cc81185050451004602b8285005211bc5d280ad0992002427985bf09ee49842ff86190b9e162403e8aff04a2004400b87e9070a108441d80b10d0e44ac06f897d2252000c0028f61012a408a058c057050a00a41c3825d0162035ca0287710e4e1a1c06f8d1b1db9035e34380df204902c602b828500520e1c0c7868701ce000a03ec0ad0bfe186402b8285005211bc26485cf0b1213dc2df84f3019618b401b8271132a38e405880d705460ef41cf807c81cf053c084407d850a00a41c3800922a2263c03e82c903ee0a4c804407d850a00a41c3800901ce074c03e82df126e13bc013825511563e3a03ecb132462121c12a807d09ea3a9c0f3900681cf00248a8828500520e1c19692310925032eac388b0815b015c142802900121ccc07b83f7015a0acc15680b711a612640d0927701d6130c1389587009502b63998285039607142c2831324ee130c13895870046012e44f804b05e65c8c0654057ad2a0f2418c80ad27c25a5410c838701e603fc08581c9038607f423d82b9055a1114611845b08ae015c001800501ce048c0fb83e52131048e0028003150634e41f2902281cf42147a590cb219e089c00f80e70605042e10c81eb02fe09cc38b40ff81e60c6405693e12d2a03fc15088d881ff03ccb1386cf063202b49f09695043207240e181fd08f60ae41568c231986115c40289c3077213f2079d6270d9e1b2c18c80ad27c25a5410c800903da07cc4d58cc123860ae4156847b0662330c43a80eb0782156c27e89c308a60e7c05f86370012000ca398a7b100102b60568387001e18b44f98194815b27cc10c8037063203b404883d7151a38640bd8956806f02b401b889709d21202056cdc906160024142801d0cb1022e01493c524ee02b201dc107021600ec04585d8807700ec0918107050a00a407f808501e503fe01d81230116041c085828500520fdc37b870d03b22d24abe8c968077048c045810702161bdc0a2889f050a00a412e800902720c2c2d880ad1936327c4c28987049a07342908045008213341ce80f700f21c340ec809928da00ec2228c9701fe12c41818291208104e6091808b020e042cb488815108e204c42e828500520fdc64f8ca11ac21b1c1fb8c972b2e3282091c10702165a4440787e50f52204c3cd86f7028a227c1428029070e097400484d52e4621446af807904aa159c1d1802f024603dc266847b088a555ca27965d188d048e29481dd196a13349ab815718dd022e083810b028a0a14014847b2cba022c1fb88ee81171bdc44f84d501165c8a086c6230a3d042e0a2810b088e0434a2a84ac821b042c22386f3020e0a140148009025a0fdc24484d500f202142268ead06c60c2c32c410b828a11ec9bc965d0955041e1428029020e11ac085938307e5042e09692f502d20f6a083d3390b9a042c08384f9028a227c23d82850052004c1b284bd0ace5c8c7ba86ad0ed216840bf809706da0382085c10709f20a14014846f082a1734b2e850d0f2a0a341b241078dee0a1401493390b9a041495488130e9a065c1b2810708de1054413965d0a19041e0a2816908f5038e099883502e5033e37b81732672135456b402f820e021433c82850052033c083808502e611d4071847102160fdc017410ba59e1122017c60d010a021c03f828500520e1c96992cf1026205423587e70fc61ab43ff8847034a5c440178003001a18dc15382b50852032475082bf0a1900be2338699005e1142083c29712ee033c1428029070e01f404181072672113454488eb11da5a4437b847508e2204c0718b4d0ffe1834b8880331b8203ce1fb8b488067119c01780332d49033e067808501e64de423585cd020a050a067c297028a0884142802901e6003400f882d00f201f408393790046113447580cf04d65a4414e880f08f62d4c62087e5088a0fdc126804f169203fc3c34107a6722d2a07bc39f07bd033e042844d019e0bba079c145050a030414280b5053a0a9c06488b481e305cc04293391511038e2c8933916a61054294820a81830074014838704ba002400280030176007c071902d0182165a071c003003a001405d801f00520e1c12e84ff01c603c49f182290b2e361415c921e81e3038c00280292042030427f8003070e10048c7839d204d038e002801d000602ec00f8029070e09740608597073e409a060c01d000a) (q (ReplayFast.packedGroup 6 0x8443d7408f8daa3452045c00901dd01fe1938617104901f640688e90f9e179c8b64073a392241457c85e70ef901be05e871d028e03644b0403b82e21bac26080fc806f0f3c1d0402f8d625a42009c013002200bc00a930d109e1ed404696910bb2204c5dd8b990e9a182a017d4551af5008e00280b90005004603f8007050a004401b80b5001a008c00e806f070e00bc01d80f1013100be14280b5003a18b40178f591e663d742808228806f0a74008806f000e0a14084802f062a022c01d80cf0265008e00880070245005e135826d01ea1b72008c0cd0022005c46a401180fe001c00b8285003a00dc03780cd002215ac131802304d609b409f8cc3163e236404b807300fa0e7c70d407d80762b62039c97908ae0d9c15d4011800e0a140658073036e0e7c1ce801080e7001c14280cb08de007406684c9006e01fc15782b50bfe59cc21e89cd25d619f40ed82430249004603f8007002e013c0068285003a00241c3862d087a01cc8a880110452405200bc007050a00740568007050a1324257806f00fa227c01b80170626022c058846f257e023c99f8cb7195632c46a38c70811f106c09683811a8e10da00bc007050a007403f806f25d626ac04780e9011602c4134839d002d03a60bf83b128ea025c242829f05fe090c45683750975023e03f8007050a00744d592eb099200dc15d850701d20784075841310be15bc12180970dae1afc04781259a6e0dd407040eb806e001c142806f011602c4065843d0bfe19f413840e980fe001c142801d13564bac0e1944102fa255a03fc007050a007403f806f055a084c07480ad0566046446983f7036600f400b40e9800e0a1400e807f04ba003405681bf000a40441e782a4802f001c0378285003a005c05840cd800e0a1400e80ac80ff001c15c8285003a0024159807f016a03ac135806f000e0884620407f80de00240c485b5073a03a2037c0cd02ba056c003828500fe028c4cc93d9022e01bc4ab40cd800e01fc0668123856a0422085c56b163d042601780f7850a00740608f4a819b0424003828500fe028c4d48271003a05140048387005e02640608315054e49dc06680f68133002404c800c8213001c142807f003a05140048387016a003401780999eba3d6479980990a0a3d6a03fc39f00fd0266142825d0452165c010815280ff001c142801d27c20e1c0a28475023608548fa82b50e660a9c4d4847109921b740c7825d001245441ce801100fe0bb40668ac301a6410a03fc00d009e386c010862f0b2e404a003c07f061a01fc041821d067e0264003815b02125334615806f03da060c1ce8ca482130ab4003c07f0106001c47f821d067e1b2c0348009252e0c241cf8b0c8133042403f80830682001c02b809882130ae4041821d067e1b2c478807e8107001c23d807f061a01fc054800700ae020c084809984e60262084c07f01061c140348009067e06dc0f0830904e60422041c07f01521c1400380570c8a0cfc0f182690106133c15794cd04e601fc03480090213380c07b4083aa265aecb5c85591c0501fe03f801301061e1403f410786e6164424783fd0fb60eca043c207010a02740ac87550eae00b4408886d091d020e003847a80ff015c0418475096e041c03f837b07b604b41a5808510cd01fe003808308ea041c25b83870212042c3eb850f07121d8c30492d30c1a05c440996db25861ffc03f808701f604046f99525023e00d422886990005042e71180850482075c085808b2db60132085d6db0af1042602b827301c5041e02b80ff0ace041c0848b430c624c5c108804d2e46022c5b04109a81212f427284d70cba17ac4a241078ace081c9b4972523a2172c2f5876c81ff04b407994151022214c11b83f303f61282079c49506e6117432e88f48107001c02b847b00ca2204139808301c612fc061833507b60d74099834b0652027404281270ebd038e0e3838a81871bdc25f92a9106a038c4088763020a55aa041c2731102555425e88110efe020c7ba80c301af065c2728e231649030e1af825a81072204aaa88110efe1d5c407923f10261ffc40d84bd0e0a159c2b485630266035ca0385e10bce192c4b38607095203cc2bb849506fa0f44050823508a25c4404e826102ee095c04180c281e7559c08292cb06bd035e2b3865d092a15b425040a98622062204cc009099e0264129409baa26026670196b8800f0e1c02b846f000e11c404d83f702aa111413980a92a7223dc407923f0fca02645958e230759026604c8e2301ae2cc204cc7430aee2bbcb1482330132139206bc4451c46357caab953b2cba2c8a054c3d1025a0dcc1e6845d2ab6203c91f87e515de58a46f4936d0466125429a80990f2a071a04dc27301ad001e23880a9000e1d0204cc00917f60c4417c400782e602140998e230dee12fc1208fe90be2026c04c800702020e1c13988c11186119a054c20708de015c139965d01fe03cc0548107020a042c08481971872388c287410b84e6041c25f8591021212dc5bb92a882130c3400480e6815311bc10382732cba03fc07986f30212041425f886d1026203c3a6923f0fca209c0548fed07b902a625f965d04e602a47f6873c8153597422283871c46160c1fb871901521bd41f64109acba04b40268e230bf60c340c640ff840e11bc0b880ff0f3a04b40268e230bf6) (ReplayFast.packedGroup 6 0x2ed47118762804b00ec37b8583030e0e1c1948025008a24245d7890b0ed62eccb48809d04220904306880f26c6208c3428040808b0094008966f01ad009601d9317008a061c01280150236581c94b804d095e414c24d404d8cba1bdc2c1804d0422025c3d083e700a50136b03811f0dee160c9ca880f103648fca3d804d013a09040178913014201e4112823d00c205e439984c91249013644a87ae804b1bdc0b884c1040e0ca4a0a931f101e204440d87a90eae519c9c9819f01f603740128df3023e1c7405080a50fda26ea022c21d026a47d4911960701f6001c00a842f282a081c1004041813a160c98095271226203c27f8521247e1ea42a4925480770a1401d805700e601f407d8285008a0104053867f135a020c26080931fbe013404d84cf0152004489e40a9971e37845c84093808218b4376800f17122a5408e873e80fb01140398285009a029c02089ad010602a4049807d0e7d02a645c813281274da445c8a948107010431683d1002a159c00780110c9e01342f084bd028101ce02280410e460a12022c057050a011407880a9135a1c8c37b8b970e762ccc55e8085009a12fc0828fe8808b020c022403b861a00ea022c0450185016e1c7844280af0a1401dc0ef0076015c0498a9501b20b343dc8b8f1706023402d8b9712061cfc0399695002901ce32e86ed0c2e04bc1929725098250542b2810f101e01cc41185152d49036601d80570126030e07480da81271e1454a40578076015c3c28dc9001203640b94057807603bc04980572cde05cc2458abd0422159c026865d1cb5024e01d809302e6122c55e93691509024e049800f174a036a049c62d010500ee01d81450126030c078c62d066a180c046800f0022193a061c1450186024e041809301b5030e14e803b028a5a540268b9701862cca01dc0ef00760104316800f0022193c2f08e2f009900ee01d9695008100ee00a80ef01e2240c480803b0e7d03c604680410c5a003c008864f0bc22414b4a83d081df03bc07e8c0681df03c40778c0881e3002437e816f01e2131459240f18fde03c45c240ef8fde03bc5928237170903beb4a8bff25ea013206dc0411871011614283fd012603bc0228b3101b62e52049c10301de024c07e8abb182637245988b95009a021407c4093812603bc02680fd07fa2aec5988105097e07bc5ca40fd81060a12075c4bf04220c940b8963d258601ec040806e81d3020c02093391829020e0418041172e03bc108804d01d22ccc02b966f157a0c64b13818d0d9a1b2c5fe8dab05a2376cb2e8c0912f230c46a382af055a262c2158c33078e4bc2074c0ef0082020c19a83e3172d020e07780090f0a37240418a9501b32a1406c821f156d020e18d928303c63724077800901060b6c074804d01d62c8c1e18105097e07ba074cdc906361e143798015011a03a43a88b85064a05c4026969110221d5c25f93d10d8602f40a5408386364a0c0f18dc90f0a1bcc077878f010603f400a408389d6020c015818d17e903f627580e90cd20ab4269804e81eb004427540f187aa152c60140ef8aa2010439d8009098a1d0c1428785063605cc94181e3009a4b4c08288130e9a209c39e80eb85aa1d6c15785b48083002402083d90e7e159c142807d00ae0c648a0407d87b2065c3a1404180820ff41088b95001e159c1fe8df107ee14c2022cb9500ae59ba020c28501d6010437683192b9e4f8425781ac808303ac077821100822a542b3804d1be217ac25e86c52541010607782110dda0024a078813102a217442380f5100e093427581cd0a4e148402b8041008a24045c480f128a616bc363857d073e0e748f490e700fa43c207ac0ef281e2054423881110a61bb407885ad0b5e18dcb4b40f181de0c64108856701d21d445c2865d2c2e0132077c48b0632023402b84eb05b60f0c3ad82af1b3103ae0758b3107a2084402685eb097a30bc0a040eb850a03ac11b80ef0982084404689032602170c40788110f52214c0788b85061a1d445c1860f009a02342f58181255a2e4429595131712380c0c396b881e31304376865d15f24724b9294670d1e4b2496040eb81d603c49b48a951206240401d8b8481e30e6c1d2852f07a903ae186875100d203ac077c3fd26d22e52075c0e926d2021479a848b07863d2c15f91ea81d303a454a40d9898e0b72053c211041a05ca02dc2110e7d00f601e83f7023600f406c89ad08f659740048273031e0f3c20680110c7a02341c384af2a6a0844075880f102a2e2c1128541247e1ea48ec943f18a2016c00f80bd014e08fc1ce83c11c6a099c4c782c304fd03ae046802f152a2e54074c18d1705036614280b711a606cc08f803d0022023408d80fb01b20334986846f039e51b206cc285016e046408d82b9055a00f446981b3002206a42578d7b08de14dc0db8461132a0c1c1288dd701ab4afc068c611177500f608c811b084e0a1446980b7036600f420c40cf86ee100a013c009222e43a47ae90fb004e0342066c08d261a2e841a640b9909e4c3493580d51b89009e3e68735004e0522058ccfd0a8502660db881e80bf00a41424019870e087419f868d02ce1b2c04c811b13e611dc02f91f7003102b60468bf10f920fa45cb401988a60e1c004840307de03bc1bc801880bf0e1c04c8117043a0cfc367805f14d502661c38192812f))) (q (ReplayFast.packedGroup 6 0x114c6af81f100fe2b0c1c783d707821dc415887e100cd01e65cc8615177901d614e805f0aa600ec046861f207e02dc134965f2b12232414d82991bb601e414382af054e07ac0f180c300ea08cc0db88db2ae20054a2695b9257e2ea2037c25d00dd00ee065803a8193097407140b5816a00ea00ec01d007502de05b803a804b0974012400184ba0002056c25d015900d612e80348137097404d40c1818200ea05dc0bb0075031e102803a8187064401d40ab883200ea051c8b10075027e3fa803a812b273401d4079a32e00ea02bd3d90075014e12e9190807f091c01d4027933200ea010c6bb0075007e441803a803709ac01d4017803600440468285002e19fc1c3831f053a0c5415982b5054e10b40098015039e0324238803306fe007c99c84df097e2f0c5d48911121e034440780eb0b82131c789401f80260514008828504ba0e1c006804f004201ac93b839f22a2385400f843b004d0086006804f0042004c23882851332051414e8011011a09741c393c504e2130c6ac85bf10b621bc17b839f22a24e2c2cc839d07ae165c290898f12521df4801401f9e9a439406990128037005c72c8285063e0acc15380c902ca13ac1998d7a802f0acc15a82a7050a0324029801100ae2e9429b837f002e01e41e983a7038238547d58859096612f495f84d507ee2ee200bc09f050a014c02b8ba5113e004415a85b3036e14dc31682a701920c8c04682b3070e0e74070803f00360c4c7c180171f5612cc99c84df17522e645de8bb9101e197430b85811045005e0c7915106fe0234142825d001a166470a8e1b12524c346e28095003e157c0dc84c91fc60a3c11f801709e9027e1cf80528037227c14283212172091400d88d709fa1b9c2ef84052672137c5cc90371779015e142805300220a9c0648085013e206402b80aa813f0ad41428053073e454415380c900220214008837f08e2027c1898733095e132495f8610813f0dfc04681cf064210b4217801505ce00cc99c84df12222f0c5e28b99177a204c47a85c30bd647442af860f0ffe195c0fb97110ecd014e14282a701920ad4159864f02ca027c06183a106c2035c0b983f7010a014c05180c709d5028e05185710a11035e06b84eb018e35ea04fc2b302ca0ad43278285054e032406180d9010a036c04f84ea81b705cc09984eb0b2a502424840859af6021206cc2b505660c8406b83bf079e0fdc9a280a302761f7206bce4f116a13aa061c01d0a7502a602f9228814b017c309404580be0112051c173152211b45848ae104ee2bc2050c43309bd025e28d893a8127023429593391785021e008805e810b227c31e8083811a020c2ec8b98810702342ec8417178901be0a2806f050901fe82181f129fe2b0a03ec08d1af606247d586eb10b203ec08e8bdc80e7227c2f08d7b031210f47d586552c2901be01a816680db4a0c2da95fe80d3273c0f8406785f653f48b18fd112724572028c89f008b184c046403980be35ea016c08d10ca4ce44908bc2805301140148011010a080c0288053007200ec1429397005a01a439b87e509e20d849b6823718f1015e036806680a701140148011070e0214004818f00a60a1405180b51eb63ccc0068f5909fe08a4316810b1079014e0148011008a021413980011c9e0acc0148011010a3d92028c3f7005101160298045050a01440148011010a00e41598011107a193c0b28e4f02662b849ae83f715e1014e0c7808501ee011618d805100121ae425787010d6616d4473818917f600a40088085031e0cfc13981e300760b54022883d1ad2041a028c02900220ae40288273004a0ad43144051810a063c15a80f6809b09cc01d402d810a080c04e9397005a1cda022c9f3110a19ac15d4029810a00a401d809d1322003a020c7b3259e1f2a01ac025050900ce3d988651aee1f2a012c0010f0a000401d8025026605cc3808009070e22ec45e803315520c740b78121154900ce0b98133117a22ec1c380351b9250f2000c387007600040b981330066009455588bb117a2aa402680358b065d140208d68806700ec0008fdf006a0094316813302e60e1c5518aab117622f40538033002a0c3c54c865d008a013625e8aa0808b1bdc2c1974512264c04a978565101e205c91f807f01c900ce37b809d065200ca01ac705026600ec0b9809d070e0ca419f8d4d03fe009400a8aab117622f437b80338982137402689132836203c0b8808100f601bc43d4025826605cc711803a80032e9401d8001011a00440b2966f01f60094019812d097e03fc04383da80670dec079812c804b0004046801102ca496c10e830d00890006012803b0066000401a404d8b060274ba289131ad24c042af801f101e48fc1338265006249c49f48050806b0b9c01d8387006a02741089691048200bcb859363101e1504938801f247e1dec1338727299d00d60348187061a1f2c2a793e1013600546f0859c800300241c380110ace059471184eb208e3c2c000844b236900ce10e803300220594911925b1c4600d4022c33f055a30aa019c2e70f9202741088e35048200bc9b184ff0a821dd493840258076160c0c3838706521bdc0128045009a2f9c4988bf112661f24306809d04225a44120802f2e16203c11d801f104600cc175812b0e39013601d801102ca59bc91182b906e2388c01a8d98808b) (q (ReplayFast.packedGroup 6 0x11bc0008065085e041400e87c90a9e1bdc9548de1101e20442ce80170eae026c965876a803b0034b4a8015053a00040328105085e0234b48802f102608943fc816d06860d2421f4011811a004454e89150cca006e48b816c80230034b4a8015040e0a740468583065200440b988bd11762aac04e86f72a7200bc9b184c12e1609044078541008e01ec91f87a90a2e018479d811f00562a5c162812928ce1e2a008c00d2d2a005414e808d0b06004402488b70dd650342608813101e20543ff87f9002e211c1b487a123de00340249695002a0e3430a854f081e1784032810500b5004614e808d0b0600443e486f7281a203c0018017801a1c1415a830d0c9605443b54013811a160c008935f0f5d0046046809d2e150036008800d0aa6002400e80172cde059400d82b900261ae401b8361003e0304275401f802200340b280b7095e0034275808d10ca4c0440787e51abe0fdc1d4401380220034b378553002602d4275401380360044006801d02ca0ae4b3780150012005c6cc8012803b0034008805f011a0594111801b014a0a248fb82b32bdd006e008800d0d4d004e5e1936717e10036006839f0022021c0068145006a0024009801b002e009c00e806b08e200847d2801f252e008c157928724ee0f7c26384af01a9008e008800d028a00d40138009002e004c00e808708ea006c1788015006601ac0108fa5003e0e1c15d833706fe0bec561904303e202042cb4021873a003200fca5b00e2490200ec0570986180442a401ba5620abc00e401380220034004801705e20044006847108ea021c046842d002a10bc009803301060bb4980881310221ffc429933917322f0c5de8bc50c1e102c097844f03f62efc202818b1751004e008800d028a00d4028400da3ee003400980870aa60044013808d0036066c2168015008a11dc251803305da54e425f880f0fca0a0c035801f00421c0c03f85e10059008652d815d00e2231c3608402803f0ad4159807f011610e200ed35525620a9c2da401b801a004c0438011011a006c23b81372c0e10b402282ed26722e645e18bc50c1e14ac2f5863a803700440068013010e4ac415380930009004e043828924d500362a980110076015c035802723ee0a74054808708e61ee40048013001a0ad4157843d01124f84039850b002a10bc1b08703003a1274b3d8687000628c42a280410692037c218804300f60a4481040138022021c04680fb02360acc52d8015085e05ac059915910f616a405f400d802200ec02b806b046647dc14e80a9010e11cc3dc80090c5a0234201802300420d8400e80130b32146470d884f009e003469e82a700aa011c0219607002a040400d805921c9006e291838f202616f486e4013810e100c011802106c200741ef83e10022009c0468145002601a42d1841103e20aec02a81d5002a0104021801f0afe00e400d81f9218500e67cd843b20a1007e0438e2d0119006e11781f90e3e3d1c10b90b48027021c1b0801d22a2023400881450a46004c00d81f9003e40ea00dc01b215a108c42b401d810e02343e58b9f17762f6c10787a68027021c04685230022009c0a28013003a410c211805505760d9c173801f207a3e54819900d068e0bf200fc38f126900760fc801b003a53fc900801e8047100c14a83c107de257415e401f80ce108c7a294fd2149007656184231d65006e1c78ac3084607dc21d88628027021c1bf40118072007407a801d09d600e400e80110f6a007c04282af0572002400b800d070e154c33f8601002611ec051830b088a330c33184fd013e006c29c88a3027e34dc2298455091a07441e990f3275602bc2bd401f802200e400e87b50012005c0428161002500762a9803d003a002401c8017003e093c060401f8022154c01e8039016a007c1fb804a803f00f42a980b5003a002401c8017016e007c0e58361095e008a01ec011113e00e42a9808d10ee35ecac4801f06c254e440787e51abe2b1c1b78f1f007e0b2a008c03d09d600f401c8009002e06242a9803b08de014400882b9055e0e74039c43d01c2023c0449673012900460088dc5002e1c441e780110e2212bcaf2851901f6033201ec0390012005c0c48553007a004400e80b50c9e262415c84af006e0d84011c3990022227c011862902e604cc002800307ee159c2d485a701762bcc05e8da0807b227c01c8009002e062401e864f07d602c47d584bd272a204c407881b0ffe1f943df8073072a0e841e7811480e73eac42c808d06c2357c039836b111e2ee2039d33900f100f601c8009002e154c01d8051016201cc1cf8039001245440468553002e014442c889f2a7220548ec81891f5602c425e846f007618b41c3839d01c200f48a2871b0a6620a48f180c5205100f61e08075007a05d203ac2bb0846068a028c39d003f0a6c00f95890146232c165803f021a027a01cc07500be02342a98051113e0a2401c88772a725974409847f0faa02dc03e8eeb278e4e9c15791fe80fb0d4c03e8361018d01f61c983910092139a03ac07500be0a7405c4075815201d432791f7056a57ba03ac29d00be01d47d580a90aa647dc05884bd00fa02ac15e407d80be01d423c80b1015201f415782b90aa600ec2298095019e022203ed1f700be023444f9539101e1f9442c855301860acc03e40c3822601fe055800906c2) (ReplayFast.packedGroup 5 0xd009a0024003800b0002000c006878502e61c0418d80e70c5227cc15c906f00a61aca001c00d009a001c0008003002605ca001c00d0012001c0058001001e13ac00282db00320e1c00885770632000c00683190ace005c288401189d60b6c008801b0ace00541ee401b801a007c2884019801a0024003800b0002013400784eb05b60014106862d0756584c1ee8015003a005c22e4015801a007c008c4eb056a0a9c159858f029e041400d400f801a01340078025041a004428783f30b06159c6f840118c9e0ad415c8628800b00542754001801a002c003804d000200440068025005200242758e23000a372418d837305b600641e54005801a00a40128e23070e002400e8003800a45040019027055213ac3149027055a0afc84d401f8eb60ab4314401d801a13ac18c830d056a0a9c15980c906e603cc2c7814f003704447848e9b00c63c3200bc00d2c4e1b3400f40158a120ae45b44011801a002c007804d013a001c71186f303ea3dcc0098132800300340058029000e0134316864f24ca0a74b6687052d2a003c03285e100020b040de8e231c5e1254157849680170034003804d0012002c0128145002200543d7863d0ea259742a7860d002e1f2418d801980da0abc3ad4017801a1dac012820d011a1bdc2c180a0802b0034012864f2d2a01942f08015020a5732008c00d009a0084005c00d009a02342c180070016199400887af26be029c009d08100dd0046006800b009a02342c180070652193c932829d2d9a1c14b4a85e105821f2400a86070c3a2414103876b0fa60c3404d859c80170034026800b002e023471a8185011a00bc11280130035002e0068007009a193c93296cd0e0a07a416086070c3a002c15a872280170034b4a8015040e002c14e842f0c9e02740468583065200242c5802f11e608cc45b80970fa60ed45ac8aa4800f00340088007001e18b400e8785043a03b400c82b32c650076006800700b90046006804d0022007401281450046515431e4023801a0086012808d2d22203c3f2802f044a05b41a28d5f07ee246a00fc75b1192376c1568091178d0076006804d011a160c24080170f5e199400c935f0632081c00a4017801a0514026808d0b06027437b82112d2238d4017970b26c6090440782250a8213fc91f87a90a2e144c0188017122e09e200bc00d009a02342c1923f0a2e00c43d482250f0a006429580ad061a24bc5d98061058d004e1048049002500460068705002208745d284730e462b4c15a84650a6e231c04c807680230034b4a8015040e0a7404685830022)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38911 : (runProg 6 (evenMask 217) (s38911,get4 s38911 0) p38911).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1_H1_R1_H4_R1_H4_R1.H1 := by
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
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
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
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
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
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
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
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
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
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
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z736 := (m.upC 14 0 [10, 30] (by decide))
  have Z738 := (m.upC 14 0 [6, 30] (by decide))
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
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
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
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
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
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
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
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2520 := (m.upC 48 0 [52, 16] (by decide))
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
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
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
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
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
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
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
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2982 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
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
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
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
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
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
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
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
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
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
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3910 := (m.poolC true [21] [16, 32] 0 1 (by decide))
  have Z3922 := (m.poolC true [26] [16, 32] 0 1 (by decide))
  have Z3926 := (m.poolC true [28] [16, 32] 0 1 (by decide))
  have Z3930 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z3950 := (m.poolC true [42] [16, 32] 0 1 (by decide))
  have Z3954 := (m.poolC true [44] [16, 32] 0 1 (by decide))
  have Z3966 := (m.poolC true [59] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3987 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4045 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4047 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4057 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4059 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4061 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4063 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4093 := (m.poolC true [11, 41] [16] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4125 := (m.poolC true [13, 21] [16] 0 0 (by decide))
  have Z4127 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4145 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4253 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4255 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4265 := (m.poolC true [21, 28] [16] 0 0 (by decide))
  have Z4267 := (m.poolC true [21, 28] [32] 0 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4269 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4271 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4273 := (m.poolC true [21, 35] [16] 0 0 (by decide))
  have Z4275 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4283 := (m.poolC true [21, 38] [32] 0 0 (by decide))
  have Z4285 := (m.poolC true [21, 41] [16] 0 0 (by decide))
  have Z4287 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4295 := (m.poolC true [21, 44] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4301 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4303 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4307 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4309 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4311 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4341 := (m.poolC true [22, 41] [16] 0 0 (by decide))
  have Z4343 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4357 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4359 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4361 := (m.poolC true [22, 59] [16] 0 0 (by decide))
  have Z4363 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4521 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4581 := (m.poolC true [35, 59] [16] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [30, 46] 0 1 (by decide))
  have Z5930 := (m.poolC false [40] [30, 46] 0 1 (by decide))
  have Z5938 := (m.poolC false [45] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5981 := (m.poolC false [3, 27] [30] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5985 := (m.poolC false [3, 29] [30] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6053 := (m.poolC false [5, 27] [30] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6121 := (m.poolC false [9, 27] [30] 0 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6401 := (m.poolC false [24, 27] [30] 0 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6473 := (m.poolC false [27, 43] [30] 0 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6481 := (m.poolC false [27, 51] [30] 0 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6521 := (m.poolC false [29, 51] [30] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6553 := (m.poolC false [33, 45] [30] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6669 := (m.poolC false [40, 57] [30] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [18, 29, 40] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [18, 34, 45] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [20, 36, 45] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [20, 40, 45] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [24, 27, 36] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [24, 27, 40] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [24, 29, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [24, 40, 45] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 40] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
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
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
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
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h30 h44 h48 h82 h84 h86 h88 h90 h102 h104 h106
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u66 := (R u90 (R u84 (R u82 Z904 82) 84) 90)
  have u114 := (R u90 (R u84 (R u82 Z905 82) 84) 90)
  have u20 := (R u84 Z970 84)
  have u83 := (R u88 (R u84 (R u82 Z997 82) 84) 88)
  have u92 := (R u88 (R u84 (R u82 Z1007 82) 84) 88)
  have u68 := (R u88 (R u84 (R u82 Z1008 82) 84) 88)
  have u116 := (R u88 (R u84 (R u82 Z1009 82) 84) 88)
  have u24 := (R u88 Z1182 88)
  have u26 := (R u90 Z1288 90)
  have u38 := (R u102 Z1924 102)
  have u40 := (R u104 Z2030 104)
  have u112 := (R u48 Z2454 48)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have u47 := (R u63 (R u48 (R u15 Z2411 15) 48) 63)
  have good : Claims4 f s38911 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3722,(R Z7171 u116 116),(R u1 Z3 1)⟩,⟨(R u15 Z759 15),Z4766,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u104 (R u102 Z2072 102) 104),(R Z5447 u106 106),(R u104 (R u102 Z2072 102) 104),(R u104 (R u102 Z2072 102) 104)⟩,⟨(R u90 Z2998 90),(R Z6512 u30 30),(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨Z258,(R Z3910 u86 86),Z7475,Z258⟩,⟨(R u88 (R u84 Z1227 84) 88),Z4903,(R u88 (R u84 Z1227 84) 88),(R u88 (R u84 Z1227 84) 88)⟩,⟨(R (R Z2294 u106 106) u112 112),(R Z5692 u106 106),(R (R Z2294 u106 106) u112 112),(R (R Z2294 u106 106) u112 112)⟩,⟨Z3182,(R (R Z6737 u30 30) u68 68),Z3182,Z3182⟩⟩,⟨⟨Z466,(R Z4253 u86 86),(R (R Z7675 u92 92) u116 116),Z466⟩,⟨Z1493,Z5048,Z1493,Z1493⟩,⟨(R u49 Z2543 49),Z5872,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u127 Z3294 127),(R Z6870 u68 68),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u79 Z648 79),Z4515,Z7768,(R u79 Z648 79)⟩,⟨Z1814,Z5192,Z1814,Z1814⟩,⟨(R u63 Z2814 63),Z6164,(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3531,Z7026,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3769,(R (R Z7343 u30 30) u83 83),(R u1 Z37 1)⟩,⟨(R Z810 u112 112),Z4803,(R Z810 u112 112),(R Z810 u112 112)⟩,⟨(R Z2131 u106 106),(R Z5481 u106 106),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u127 Z3056 127),Z6564,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u15 Z314 15),Z4007,(R Z7587 u30 30),(R u15 Z314 15)⟩,⟨(R u90 Z1268 90),(R (R Z4945 u86 86) u106 106),(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨Z2339,Z5731,Z2339,Z2339⟩,⟨Z3215,(R (R Z6778 u68 68) u83 83),Z3215,Z3215⟩⟩,⟨⟨(R u15 Z513 15),(R (R Z4288 u86 86) u106 106),(R Z7693 u30 30),(R u15 Z513 15)⟩,⟨(R Z1550 u86 86),(R Z5087 u86 86),(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨Z2652,(R (R Z5985 u30 30) u68 68),Z2652,Z2652⟩,⟨Z3351,Z6891,Z3351,Z3351⟩⟩,⟨⟨(R Z695 u30 30),Z4580,(R Z7833 u44 44),(R Z695 u30 30)⟩,⟨(R (R Z1868 u68 68) u116 116),(R Z5346 u86 86),(R (R Z1868 u68 68) u116 116),(R (R Z1868 u68 68) u116 116)⟩,⟨(R u127 Z2852 127),(R (R Z6276 u44 44) u83 83),(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3581,(R Z7070 u92 92),Z3581,Z3581⟩⟩⟩,⟨⟨⟨Z146,Z3823,(R Z7366 u83 83),Z146⟩,⟨Z1048,Z4839,Z1048,Z1048⟩,⟨(R Z2159 u44 44),(R Z5601 u106 106),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R Z3096 u44 44),Z6668,(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R Z374 u24 24),Z4061,Z7629,(R Z374 u24 24)⟩,⟨Z1349,Z4981,Z1349,Z1349⟩,⟨(R u48 Z2364 48),Z5766,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨(R u63 Z3234 63),(R Z6817 u68 68),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4341 u106 106),(R (R Z7725 u30 30) u44 44),(R u79 Z557 79)⟩,⟨Z1659,Z5128,Z1659,Z1659⟩,⟨(R u49 Z2707 49),(R Z6040 u83 83),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3399,(R Z6934 u92 92),Z3399,Z3399⟩⟩,⟨⟨Z717,(R Z4672 u106 106),Z717,Z717⟩,⟨(R u104 (R u102 Z1952 102) 104),(R Z5370 u86 86),(R u104 (R u102 Z1952 102) 104),(R u104 (R u102 Z1952 102) 104)⟩,⟨(R u49 Z2914 49),(R Z6404 u92 92),(R u49 Z2914 49),(R u49 Z2914 49)⟩,⟨Z3620,(R Z7116 u92 92),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3863,(R (R Z7429 u44 44) u92 92),(R u1 Z211 1)⟩,⟨(R Z1150 u24 24),Z4867,(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨Z2231,Z5650,Z2231,Z2231⟩,⟨(R u63 Z3137 63),Z6712,(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u1 Z421 1),(R Z4127 u86 86),(R (R Z7647 u44 44) u92 92),(R u1 Z421 1)⟩,⟨(R (R Z1416 u20 20) u26 26),Z5010,(R (R Z1416 u20 20) u26 26),(R (R Z1416 u20 20) u26 26)⟩,⟨(R u49 Z2509 49),Z5836,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3260 127),(R (R Z6835 u30 30) u68 68),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R Z613 u68 68),(R Z4444 u106 106),(R Z7745 u116 116),(R Z613 u68 68)⟩,⟨Z1765,(R Z5165 u106 106),Z1765,Z1765⟩,⟨Z2757,Z6112,Z2757,Z2757⟩,⟨Z3463,(R Z6983 u30 30),Z3463,Z3463⟩⟩,⟨⟨(R u79 Z742 79),Z4740,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1977,(R (R Z5401 u86 86) u106 106),Z1977,Z1977⟩,⟨Z2965,(R Z6464 u92 92),Z2965,Z2965⟩,⟨Z3668,(R Z7142 u116 116),Z3668,Z3668⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3741,(R Z7306 u83 83),(R u1 Z7 1)⟩,⟨(R u15 Z763 15),(R Z4787 u86 86),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z2087,Z5453,Z2087,Z2087⟩,⟨(R u63 Z3019 63),(R (R Z6522 u30 30) u116 116),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R Z269 u38 38),(R Z3946 u106 106),(R Z7570 u92 92),(R Z269 u38 38)⟩,⟨Z1247,Z4910,Z1247,Z1247⟩,⟨Z2303,Z5709,Z2303,Z2303⟩,⟨Z3194,(R Z6742 u68 68),Z3194,Z3194⟩⟩,⟨⟨(R Z480 u26 26),(R Z4265 u86 86),(R (R Z7680 u44 44) u92 92),(R Z480 u26 26)⟩,⟨Z1497,Z5056,Z1497,Z1497⟩,⟨(R u49 Z2549 49),Z5938,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨(R Z3316 u112 112),(R (R (R Z6875 u44 44) u68 68) u116 116),(R Z3316 u112 112),(R Z3316 u112 112)⟩⟩,⟨⟨(R u79 Z659 79),Z4524,(R Z7787 u44 44),(R u79 Z659 79)⟩,⟨Z1821,(R Z5317 u86 86),Z1821,Z1821⟩,⟨(R u63 Z2823 63),(R Z6242 u83 83),(R u63 Z2823 63),(R u63 Z2823 63)⟩,⟨Z3540,(R Z7034 u116 116),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3793,(R (R Z7349 u30 30) u83 83),(R u1 Z44 1)⟩,⟨Z937,Z4811,Z937,Z937⟩,⟨Z2141,(R Z5489 u106 106),Z2141,Z2141⟩,⟨(R u127 Z3063 127),Z6580,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u15 Z320 15),(R Z4024 u106 106),(R Z7592 u44 44),(R u15 Z320 15)⟩,⟨(R u90 Z1320 90),(R Z4950 u86 86),(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨Z2344,(R Z5736 u106 106),Z2344,Z2344⟩,⟨Z3220,(R Z6784 u68 68),Z3220,Z3220⟩⟩,⟨⟨(R u15 Z524 15),(R Z4301 u86 86),(R Z7697 u30 30),(R u15 Z524 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5092,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2659,(R Z5996 u68 68),Z2659,Z2659⟩,⟨Z3359,Z6897,Z3359,Z3359⟩⟩,⟨⟨Z704,Z4588,(R Z7837 u116 116),Z704⟩,⟨(R Z1893 u38 38),(R Z5352 u86 86),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨Z2870,(R Z6288 u83 83),Z2870,Z2870⟩,⟨Z3589,Z7097,Z3589,Z3589⟩⟩⟩,⟨⟨⟨Z159,Z3830,(R (R Z7392 u83 83) u116 116),Z159⟩,⟨Z1069,Z4848,Z1069,Z1069⟩,⟨Z2204,(R Z5610 u106 106),Z2204,Z2204⟩,⟨(R Z3118 u116 116),(R Z6676 u44 44),(R Z3118 u116 116),(R Z3118 u116 116)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z4076,(R (R Z7633 u30 30) u92 92),(R (R Z378 u24 24) u40 40)⟩,⟨Z1364,Z4988,Z1364,Z1364⟩,⟨(R u102 Z2383 102),(R Z5773 u106 106),(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨(R u63 (R Z3247 u47 47) 63),(R (R Z6821 u68 68) u92 92),(R u63 (R Z3247 u47 47) 63),(R u63 (R Z3247 u47 47) 63)⟩⟩,⟨⟨Z568,Z4352,(R Z7729 u30 30),Z568⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5140,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2727 113),Z6062,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3418,Z6970,Z3418,Z3418⟩⟩,⟨⟨Z721,Z4692,Z721,Z721⟩,⟨(R u102 Z1958 102),(R (R Z5375 u86 86) u106 106),(R u102 Z1958 102),(R u102 Z1958 102)⟩,⟨(R u49 Z2930 49),Z6420,(R u49 Z2930 49),(R u49 Z2930 49)⟩,⟨Z3637,(R (R Z7125 u30 30) u116 116),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3869,(R Z7433 u92 92),(R u65 Z225 65)⟩,⟨Z1155,Z4882,Z1155,Z1155⟩,⟨Z2238,(R Z5656 u106 106),Z2238,Z2238⟩,⟨Z3149,(R (R Z6720 u30 30) u68 68),Z3149,Z3149⟩⟩,⟨⟨(R u65 Z434 65),Z4144,(R Z7651 u92 92),(R u65 Z434 65)⟩,⟨Z1464,Z5019,Z1464,Z1464⟩,⟨(R u49 Z2515 49),(R Z5842 u106 106),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u63 Z3265 63),(R Z6842 u68 68),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R (R Z617 u68 68) u92 92),Z4464,(R Z7756 u116 116),(R (R Z617 u68 68) u92 92)⟩,⟨Z1789,(R Z5172 u106 106),Z1789,Z1789⟩,⟨Z2771,(R Z6124 u92 92),Z2771,Z2771⟩,⟨Z3498,(R (R Z6989 u30 30) u116 116),Z3498,Z3498⟩⟩,⟨⟨(R u79 Z746 79),Z4745,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R (R Z1999 u40 40) u47 47),(R Z5409 u86 86),(R (R Z1999 u40 40) u47 47),(R (R Z1999 u40 40) u47 47)⟩,⟨Z2976,(R (R Z6476 u44 44) u92 92),Z2976,Z2976⟩,⟨Z3684,Z7151,Z3684,Z3684⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3759,(R (R (R Z7332 u30 30) u83 83) u92 92),(R u65 Z24 65)⟩,⟨(R u48 (R u15 Z767 15) 48),(R Z4793 u86 86),(R u48 (R u15 Z767 15) 48),(R u48 (R u15 Z767 15) 48)⟩,⟨Z2096,Z5461,Z2096,Z2096⟩,⟨(R u63 Z3030 63),(R Z6532 u30 30),(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨(R u102 Z282 102),Z3976,(R (R Z7575 u92 92) u116 116),(R u102 Z282 102)⟩,⟨(R Z1257 u26 26),Z4919,(R Z1257 u26 26),(R Z1257 u26 26)⟩,⟨Z2315,Z5714,Z2315,Z2315⟩,⟨(R Z3201 u30 30),(R Z6746 u68 68),(R Z3201 u30 30),(R Z3201 u30 30)⟩⟩,⟨⟨(R Z484 u26 26),(R Z4271 u86 86),(R Z7684 u92 92),(R Z484 u26 26)⟩,⟨Z1530,(R Z5077 u86 86),Z1530,Z1530⟩,⟨(R u49 Z2597 49),(R Z5958 u68 68),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3320,(R Z6879 u68 68),Z3320,Z3320⟩⟩,⟨⟨Z676,Z4544,(R Z7791 u116 116),Z676⟩,⟨(R (R Z1839 u40 40) u44 44),(R Z5322 u86 86),(R (R Z1839 u40 40) u44 44),(R (R Z1839 u40 40) u44 44)⟩,⟨(R u127 Z2834 127),(R (R Z6250 u30 30) u83 83),(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3555,(R (R Z7056 u83 83) u92 92),Z3555,Z3555⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3799,(R Z7353 u83 83),(R u1 Z91 1)⟩,⟨(R Z941 u20 20),Z4828,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z2145,Z5498,Z2145,Z2145⟩,⟨Z3080,Z6608,Z3080,Z3080⟩⟩,⟨⟨(R u79 Z340 79),Z4044,Z7599,(R u79 Z340 79)⟩,⟨(R u90 Z1324 90),Z4956,(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨(R u48 Z2349 48),Z5742,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3224,(R (R Z6807 u30 30) u68 68),Z3224,Z3224⟩⟩,⟨⟨(R u79 Z539 79),(R Z4309 u86 86),(R Z7703 u30 30),(R u79 Z539 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5100,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R Z2670 u20 20),(R (R Z6012 u44 44) u68 68),(R Z2670 u20 20),(R Z2670 u20 20)⟩,⟨Z3376,(R Z6919 u83 83),Z3376,Z3376⟩⟩,⟨⟨Z708,Z4640,(R (R Z7843 u44 44) u116 116),Z708⟩,⟨(R u102 Z1900 102),(R Z5360 u86 86),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R (R Z2884 u24 24) u40 40),Z6312,(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩,⟨Z3596,Z7106,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3843,(R (R Z7396 u83 83) u116 116),(R Z165 u20 20)⟩,⟨(R (R Z1074 u81 81) u86 86),Z4853,(R (R Z1074 u81 81) u86 86),(R (R Z1074 u81 81) u86 86)⟩,⟨(R (R Z2214 u44 44) u47 47),Z5630,(R (R Z2214 u44 44) u47 47),(R (R Z2214 u44 44) u47 47)⟩,⟨(R (R Z3122 u92 92) u116 116),(R Z6686 u44 44),(R (R Z3122 u92 92) u116 116),(R (R Z3122 u92 92) u116 116)⟩⟩,⟨⟨(R u88 Z393 88),(R Z4093 u106 106),(R (R (R Z7638 u30 30) u44 44) u92 92),(R u88 Z393 88)⟩,⟨(R (R Z1389 u83 83) u92 92),Z4999,(R (R Z1389 u83 83) u92 92),(R (R Z1389 u83 83) u92 92)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z5787,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3251 127),(R (R (R Z6826 u68 68) u92 92) u116 116),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R Z587 u44 44),Z4361,Z7733,(R Z587 u44 44)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5145,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2738 113),Z6080,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3437,(R Z6974 u92 92),Z3437,Z3437⟩⟩,⟨⟨(R u15 Z727 15),Z4724,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u104 (R u102 Z1962 102) 104),(R (R Z5390 u86 86) u106 106),(R u104 (R u102 Z1962 102) 104),(R u104 (R u102 Z1962 102) 104)⟩,⟨(R u113 Z2946 113),(R Z6440 u116 116),(R u113 Z2946 113),(R u113 Z2946 113)⟩,⟨Z3644,Z7129,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3878,(R Z7440 u30 30),(R u65 Z237 65)⟩,⟨(R Z1181 u83 83),(R Z4888 u106 106),(R Z1181 u83 83),(R Z1181 u83 83)⟩,⟨Z2277,Z5662,Z2277,Z2277⟩,⟨(R u127 Z3154 127),(R (R Z6726 u44 44) u68 68),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u65 Z447 65),Z4152,(R Z7658 u92 92),(R u65 Z447 65)⟩,⟨(R Z1470 u30 30),Z5034,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u113 Z2530 113),(R Z5850 u106 106),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u63 Z3269 63),(R Z6846 u68 68),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u15 Z621 15),Z4484,(R (R Z7760 u44 44) u116 116),(R u15 Z621 15)⟩,⟨Z1799,(R Z5177 u106 106),Z1799,Z1799⟩,⟨(R Z2778 u38 38),Z6132,(R Z2778 u38 38),(R Z2778 u38 38)⟩,⟨Z3505,Z6995,Z3505,Z3505⟩⟩,⟨⟨(R u79 Z750 79),Z4750,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u104 Z2009 104),(R Z5417 u86 86),(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨Z2986,(R (R Z6484 u92 92) u116 116),Z2986,Z2986⟩,⟨Z3701,Z7162,Z3701,Z3701⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3763,(R (R Z7339 u83 83) u92 92),(R u65 Z30 65)⟩,⟨(R u79 Z787 79),(R Z4798 u86 86),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z2121,(R Z5466 u106 106),Z2121,Z2121⟩,⟨(R u127 Z3045 127),Z6553,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u15 Z302 15),Z3992,(R Z7579 u30 30),(R u15 Z302 15)⟩,⟨(R u90 Z1262 90),(R Z4940 u86 86),(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨(R Z2319 u47 47),Z5726,(R Z2319 u47 47),(R Z2319 u47 47)⟩,⟨Z3211,(R (R Z6773 u68 68) u83 83),Z3211,Z3211⟩⟩,⟨⟨(R u90 Z491 90),(R Z4276 u86 86),(R Z7688 u30 30),(R u90 Z491 90)⟩,⟨(R u90 Z1538 90),(R Z5082 u86 86),(R u90 Z1538 90),(R u90 Z1538 90)⟩,⟨(R u49 Z2610 49),(R Z5978 u68 68),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3325,(R Z6883 u68 68),Z3325,Z3325⟩⟩,⟨⟨Z689,(R Z4564 u106 106),Z7804,Z689⟩,⟨(R u104 Z1845 104),(R Z5341 u86 86),(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R u127 Z2846 127),(R Z6260 u83 83),(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3572,(R Z7064 u83 83),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3814,(R (R Z7359 u83 83) u116 116),(R u1 Z104 1)⟩,⟨Z1027,Z4835,Z1027,Z1027⟩,⟨Z2155,Z5508,Z2155,Z2155⟩,⟨Z3089,Z6628,Z3089,Z3089⟩⟩,⟨⟨(R u79 Z346 79),Z4052,Z7619,(R u79 Z346 79)⟩,⟨(R u90 (R u82 Z1334 82) 90),Z4963,(R u90 (R u82 Z1334 82) 90),(R u90 (R u82 Z1334 82) 90)⟩,⟨Z2355,Z5750,Z2355,Z2355⟩,⟨Z3228,(R (R Z6813 u44 44) u68 68),Z3228,Z3228⟩⟩,⟨⟨(R u79 Z550 79),Z4324,(R (R Z7720 u30 30) u116 116),(R u79 Z550 79)⟩,⟨(R Z1631 u24 24),(R Z5120 u106 106),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨Z2700,(R Z6024 u68 68),Z2700,Z2700⟩,⟨Z3393,(R (R Z6927 u44 44) u83 83),Z3393,Z3393⟩⟩,⟨⟨Z713,(R Z4652 u106 106),(R Z7848 u44 44),Z713⟩,⟨(R u102 Z1907 102),(R Z5365 u86 86),(R u102 Z1907 102),(R u102 Z1907 102)⟩,⟨(R u88 Z2900 88),Z6336,(R u88 Z2900 88),(R u88 Z2900 88)⟩,⟨Z3616,(R Z7112 u92 92),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3854,Z7422,(R u1 Z195 1)⟩,⟨(R (R (R Z1098 u18 18) u24 24) u30 30),Z4858,(R (R (R Z1098 u18 18) u24 24) u30 30),(R (R (R Z1098 u18 18) u24 24) u30 30)⟩,⟨Z2223,(R Z5636 u106 106),Z2223,Z2223⟩,⟨(R u63 Z3126 63),Z6700,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u1 Z408 1),Z4112,(R (R Z7642 u30 30) u92 92),(R u1 Z408 1)⟩,⟨Z1401,(R Z5005 u106 106),Z1401,Z1401⟩,⟨(R u48 (R (R (R Z2476 u40 40) u44 44) u47 47) 48),(R Z5820 u106 106),(R u48 (R (R (R Z2476 u40 40) u44 44) u47 47) 48),(R u48 (R (R (R Z2476 u40 40) u44 44) u47 47) 48)⟩,⟨(R u127 Z3255 127),(R (R Z6830 u30 30) u68 68),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R Z591 u44 44),Z4424,Z7739,(R Z591 u44 44)⟩,⟨(R Z1735 u38 38),Z5152,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u113 Z2745 113),Z6096,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3456,(R (R Z6979 u92 92) u116 116),Z3456,Z3456⟩⟩,⟨⟨(R u15 Z735 15),(R Z4735 u86 86),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u104 (R u102 Z1966 102) 104),(R Z5396 u86 86),(R u104 (R u102 Z1966 102) 104),(R u104 (R u102 Z1966 102) 104)⟩,⟨(R u113 Z2955 113),(R (R Z6450 u30 30) u92 92),(R u113 Z2955 113),(R u113 Z2955 113)⟩,⟨Z3661,(R Z7134 u116 116),Z3661,Z3661⟩⟩⟩,⟨⟨⟨Z247,Z3882,(R Z7448 u44 44),Z247⟩,⟨(R u88 Z1217 88),Z4896,(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨(R (R Z2290 u106 106) u112 112),Z5686,(R (R Z2290 u106 106) u112 112),(R (R Z2290 u106 106) u112 112)⟩,⟨(R u127 Z3165 127),(R Z6730 u68 68),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z455,Z4172,(R Z7665 u92 92),Z455⟩,⟨Z1481,(R Z5040 u106 106),Z1481,Z1481⟩,⟨(R u113 Z2535 113),Z5861,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u63 Z3273 63),(R Z6854 u68 68),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u15 Z634 15),Z4504,Z7764,(R u15 Z634 15)⟩,⟨Z1809,Z5185,Z1809,Z1809⟩,⟨(R (R Z2801 u86 86) u114 114),(R Z6152 u44 44),(R (R Z2801 u86 86) u114 114),(R (R Z2801 u86 86) u114 114)⟩,⟨Z3522,Z7000,Z3522,Z3522⟩⟩,⟨⟨(R u79 Z754 79),Z4757,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u104 (R u102 Z2059 102) 104),Z5440,(R u104 (R u102 Z2059 102) 104),(R u104 (R u102 Z2059 102) 104)⟩,⟨(R Z2990 u26 26),(R Z6494 u30 30),(R Z2990 u26 26),(R Z2990 u26 26)⟩,⟨Z3710,(R Z7166 u44 44),Z3710,Z3710⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3733,(R (R Z7295 u83 83) u92 92),(R u1 Z4 1)⟩,⟨(R u15 Z760 15),Z4767,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R (R u104 Z2081 104) u112 112),Z5449,(R (R u104 Z2081 104) u112 112),(R (R u104 Z2081 104) u112 112)⟩,⟨(R u90 Z3004 90),(R (R Z6514 u30 30) u44 44),(R u90 Z3004 90),(R u90 Z3004 90)⟩⟩,⟨⟨Z259,Z3922,(R Z7487 u116 116),Z259⟩,⟨(R u88 Z1228 88),(R Z4905 u86 86),(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨Z2295,Z5705,Z2295,Z2295⟩,⟨Z3183,(R Z6738 u68 68),Z3183,Z3183⟩⟩,⟨⟨Z470,(R Z4255 u86 86),(R Z7677 u92 92),Z470⟩,⟨Z1494,Z5050,Z1494,Z1494⟩,⟨(R u49 Z2544 49),Z5882,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u127 Z3295 127),(R Z6872 u68 68),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u79 Z656 79),Z4516,(R Z7771 u44 44),(R u79 Z656 79)⟩,⟨Z1815,(R Z5314 u86 86),Z1815,Z1815⟩,⟨(R u63 Z2815 63),Z6166,(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3533,(R (R Z7028 u44 44) u116 116),Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3771,(R (R Z7344 u30 30) u83 83),(R u1 Z39 1)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4805,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z2133 u106 106),Z5486,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u127 Z3057 127),Z6566,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u15 Z315 15),Z4008,Z7588,(R u15 Z315 15)⟩,⟨(R u90 Z1271 90),(R Z4946 u86 86),(R u90 Z1271 90),(R u90 Z1271 90)⟩,⟨Z2341,(R Z5732 u106 106),Z2341,Z2341⟩,⟨Z3217,(R (R Z6781 u68 68) u92 92),Z3217,Z3217⟩⟩,⟨⟨(R u15 Z517 15),(R Z4292 u86 86),(R (R Z7694 u30 30) u116 116),(R u15 Z517 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5089,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2653,(R (R Z5986 u30 30) u68 68),Z2653,Z2653⟩,⟨Z3352,Z6893,Z3352,Z3352⟩⟩,⟨⟨(R Z696 u30 30),Z4581,(R (R Z7834 u44 44) u116 116),(R Z696 u30 30)⟩,⟨Z1871,(R Z5349 u86 86),Z1871,Z1871⟩,⟨Z2855,(R Z6280 u83 83),Z2855,Z2855⟩,⟨Z3582,(R Z7071 u30 30),Z3582,Z3582⟩⟩⟩,⟨⟨⟨Z148,Z3826,(R Z7387 u83 83),Z148⟩,⟨Z1063,(R Z4842 u106 106),Z1063,Z1063⟩,⟨(R Z2162 u44 44),Z5603,(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R Z3097 u44 44),Z6669,(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R Z375 u40 40),Z4063,(R Z7630 u116 116),(R Z375 u40 40)⟩,⟨Z1350,Z4983,Z1350,Z1350⟩,⟨Z2367,(R Z5769 u106 106),Z2367,Z2367⟩,⟨(R u63 Z3237 63),(R (R (R Z6818 u30 30) u68 68) u92 92),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z562,(R Z4343 u106 106),(R (R Z7726 u30 30) u44 44),Z562⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5131 u106 106),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2712 49),Z6052,(R u49 Z2712 49),(R u49 Z2712 49)⟩,⟨Z3412,(R Z6959 u92 92),Z3412,Z3412⟩⟩,⟨⟨Z718,Z4676,Z718,Z718⟩,⟨(R u104 (R u102 Z1953 102) 104),(R Z5371 u86 86),(R u104 (R u102 Z1953 102) 104),(R u104 (R u102 Z1953 102) 104)⟩,⟨(R u49 Z2920 49),(R Z6406 u30 30),(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3632,(R Z7117 u92 92),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3864,(R Z7430 u92 92),(R u1 Z212 1)⟩,⟨(R Z1151 u24 24),(R Z4876 u106 106),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨Z2235,Z5651,Z2235,Z2235⟩,⟨(R u63 Z3138 63),(R Z6713 u68 68),(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨(R u1 Z423 1),(R Z4128 u86 86),(R Z7648 u92 92),(R u1 Z423 1)⟩,⟨(R (R Z1418 u20 20) u26 26),Z5011,(R (R Z1418 u20 20) u26 26),(R (R Z1418 u20 20) u26 26)⟩,⟨(R u49 Z2510 49),Z5837,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3261 127),(R (R (R Z6836 u30 30) u68 68) u116 116),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R Z614 u92 92),Z4448,Z7747,(R Z614 u92 92)⟩,⟨Z1770,Z5166,Z1770,Z1770⟩,⟨Z2762,Z6120,Z2762,Z2762⟩,⟨Z3464,(R Z6986 u30 30),Z3464,Z3464⟩⟩,⟨⟨(R u79 Z743 79),Z4741,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1989,(R (R Z5402 u86 86) u106 106),Z1989,Z1989⟩,⟨Z2966,(R Z6472 u92 92),Z2966,Z2966⟩,⟨Z3670,Z7144,Z3670,Z3670⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3745,(R (R Z7320 u83 83) u92 92),(R u1 Z9 1)⟩,⟨(R u15 Z764 15),(R Z4788 u86 86),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z2089,Z5454,Z2089,Z2089⟩,⟨(R u63 Z3023 63),(R (R Z6524 u30 30) u116 116),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R Z270 u38 38),Z3950,(R Z7572 u92 92),(R Z270 u38 38)⟩,⟨Z1248,(R Z4914 u106 106),Z1248,Z1248⟩,⟨Z2304,(R Z5710 u106 106),Z2304,Z2304⟩,⟨Z3198,(R (R Z6743 u44 44) u68 68),Z3198,Z3198⟩⟩,⟨⟨Z481,(R Z4267 u86 86),(R (R Z7681 u44 44) u92 92),Z481⟩,⟨Z1499,(R Z5073 u86 86),Z1499,Z1499⟩,⟨Z2594,(R Z5942 u116 116),Z2594,Z2594⟩,⟨Z3317,(R (R Z6876 u44 44) u68 68),Z3317,Z3317⟩⟩,⟨⟨(R u79 Z660 79),(R Z4528 u106 106),(R (R Z7788 u44 44) u116 116),(R u79 Z660 79)⟩,⟨Z1822,(R Z5319 u86 86),Z1822,Z1822⟩,⟨(R u63 Z2824 63),(R Z6244 u83 83),(R u63 Z2824 63),(R u63 Z2824 63)⟩,⟨Z3542,(R Z7035 u116 116),Z3542,Z3542⟩⟩⟩,⟨⟨⟨Z88,Z3794,(R (R (R Z7350 u30 30) u83 83) u116 116),Z88⟩,⟨(R Z938 u20 20),Z4812,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z2142,(R Z5491 u106 106),Z2142,Z2142⟩,⟨Z3068,(R Z6584 u44 44),Z3068,Z3068⟩⟩,⟨⟨(R u79 Z328 79),Z4028,(R Z7594 u116 116),(R u79 Z328 79)⟩,⟨(R u90 Z1321 90),(R Z4951 u86 86),(R u90 Z1321 90),(R u90 Z1321 90)⟩,⟨Z2345,(R Z5737 u106 106),Z2345,Z2345⟩,⟨Z3221,(R (R Z6788 u44 44) u68 68),Z3221,Z3221⟩⟩,⟨⟨(R u15 Z525 15),(R Z4303 u86 86),(R Z7699 u30 30),(R u15 Z525 15)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5094,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨Z2664,(R Z6000 u68 68),Z2664,Z2664⟩,⟨Z3372,(R Z6898 u116 116),Z3372,Z3372⟩⟩,⟨⟨Z705,(R Z4624 u106 106),Z7839,Z705⟩,⟨(R Z1894 u38 38),(R Z5353 u86 86),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R Z2880 u40 40),(R Z6290 u83 83),(R Z2880 u40 40),(R Z2880 u40 40)⟩,⟨Z3591,Z7101,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3831,(R Z7393 u83 83),(R Z162 u20 20)⟩,⟨(R (R Z1070 u81 81) u86 86),Z4849,(R (R Z1070 u81 81) u86 86),(R (R Z1070 u81 81) u86 86)⟩,⟨(R (R Z2210 u44 44) u47 47),Z5614,(R (R Z2210 u44 44) u47 47),(R (R Z2210 u44 44) u47 47)⟩,⟨(R (R Z3119 u92 92) u116 116),(R (R Z6678 u44 44) u116 116),(R (R Z3119 u92 92) u116 116),(R (R Z3119 u92 92) u116 116)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z4080,(R (R Z7634 u30 30) u92 92),(R (R Z379 u24 24) u40 40)⟩,⟨Z1366,Z4990,Z1366,Z1366⟩,⟨Z2384,Z5776,Z2384,Z2384⟩,⟨(R u127 Z3248 127),(R (R Z6823 u68 68) u92 92),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z573,Z4357,(R (R Z7730 u30 30) u116 116),Z573⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5141 u106 106),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2731 113),Z6064,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3420,(R (R Z6971 u30 30) u92 92),Z3420,Z3420⟩⟩,⟨⟨Z722,Z4700,Z722,Z722⟩,⟨(R u102 Z1959 102),(R Z5379 u86 86),(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R u49 Z2932 49),(R Z6430 u44 44),(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨Z3639,(R Z7126 u30 30),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3873,(R Z7434 u30 30),(R u65 Z226 65)⟩,⟨(R u88 Z1158 88),(R Z4884 u106 106),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2240,Z5658,Z2240,Z2240⟩,⟨(R u127 Z3151 127),(R Z6721 u68 68),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u65 Z437 65),Z4145,(R (R Z7655 u44 44) u92 92),(R u65 Z437 65)⟩,⟨Z1467,Z5020,Z1467,Z1467⟩,⟨(R u49 Z2518 49),(R Z5844 u106 106),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u63 Z3266 63),(R (R Z6843 u44 44) u68 68),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z618,Z4468,Z7757,Z618⟩,⟨Z1796,(R Z5173 u106 106),Z1796,Z1796⟩,⟨(R Z2774 u38 38),(R Z6126 u30 30),(R Z2774 u38 38),(R Z2774 u38 38)⟩,⟨Z3500,(R Z6990 u30 30),Z3500,Z3500⟩⟩,⟨⟨(R u79 Z747 79),Z4746,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R (R Z2001 u40 40) u47 47),(R Z5411 u86 86),(R (R Z2001 u40 40) u47 47),(R (R Z2001 u40 40) u47 47)⟩,⟨Z2977,(R Z6480 u92 92),Z2977,Z2977⟩,⟨Z3686,(R Z7158 u44 44),Z3686,Z3686⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3760,(R (R Z7333 u83 83) u92 92),(R u65 Z25 65)⟩,⟨(R u48 (R u15 Z768 15) 48),(R Z4794 u86 86),(R u48 (R u15 Z768 15) 48),(R u48 (R u15 Z768 15) 48)⟩,⟨Z2102,Z5462,Z2102,Z2102⟩,⟨(R u63 Z3031 63),Z6540,(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u102 Z288 102),Z3980,(R Z7576 u92 92),(R u102 Z288 102)⟩,⟨(R Z1259 u26 26),Z4920,(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨(R Z2316 u47 47),Z5715,(R Z2316 u47 47),(R Z2316 u47 47)⟩,⟨(R Z3203 u30 30),(R Z6747 u68 68),(R Z3203 u30 30),(R Z3203 u30 30)⟩⟩,⟨⟨(R Z485 u26 26),(R Z4272 u86 86),(R (R Z7685 u92 92) u116 116),(R Z485 u26 26)⟩,⟨(R u90 Z1532 90),(R Z5078 u86 86),(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨(R u49 Z2598 49),(R Z5960 u68 68),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3321,(R Z6880 u68 68),Z3321,Z3321⟩⟩,⟨⟨Z680,Z4548,Z7793,Z680⟩,⟨(R (R Z1840 u40 40) u44 44),(R Z5324 u86 86),(R (R Z1840 u40 40) u44 44),(R (R Z1840 u40 40) u44 44)⟩,⟨(R u127 Z2837 127),(R Z6254 u83 83),(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3559,(R (R Z7057 u30 30) u83 83),Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3800,(R Z7354 u83 83),(R u1 Z92 1)⟩,⟨Z1023,Z4830,Z1023,Z1023⟩,⟨Z2146,Z5502,Z2146,Z2146⟩,⟨Z3082,(R Z6612 u44 44),Z3082,Z3082⟩⟩,⟨⟨(R u79 Z341 79),Z4045,(R Z7602 u116 116),(R u79 Z341 79)⟩,⟨(R u90 (R u82 Z1331 82) 90),Z4958,(R u90 (R u82 Z1331 82) 90),(R u90 (R u82 Z1331 82) 90)⟩,⟨(R u48 Z2351 48),Z5744,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3225,(R Z6808 u68 68),Z3225,Z3225⟩⟩,⟨⟨(R u79 Z543 79),(R Z4311 u86 86),(R Z7704 u30 30),(R u79 Z543 79)⟩,⟨Z1606,Z5101,Z1606,Z1606⟩,⟨(R Z2671 u20 20),(R Z6016 u68 68),(R Z2671 u20 20),(R Z2671 u20 20)⟩,⟨Z3378,(R (R Z6920 u83 83) u92 92),Z3378,Z3378⟩⟩,⟨⟨Z710,Z4644,(R Z7845 u44 44),Z710⟩,⟨(R u102 Z1901 102),(R Z5361 u86 86),(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R (R Z2885 u24 24) u40 40),Z6316,(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩,⟨Z3613,(R (R Z7107 u30 30) u92 92),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),Z3847,(R Z7397 u83 83),(R Z166 u20 20)⟩,⟨(R Z1075 u81 81),Z4854,(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨Z2217,Z5631,Z2217,Z2217⟩,⟨(R (R Z3123 u92 92) u116 116),(R Z6688 u44 44),(R (R Z3123 u92 92) u116 116),(R (R Z3123 u92 92) u116 116)⟩⟩,⟨⟨(R u104 (R u88 Z395 88) 104),(R Z4096 u106 106),(R (R Z7639 u30 30) u92 92),(R u104 (R u88 Z395 88) 104)⟩,⟨(R Z1390 u92 92),Z5000,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z5788,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3252 127),(R (R Z6827 u68 68) u92 92),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R Z588 u44 44),Z4363,Z7735,(R Z588 u44 44)⟩,⟨Z1712,Z5146,Z1712,Z1712⟩,⟨(R u113 Z2739 113),(R Z6084 u44 44),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3439,(R Z6976 u92 92),Z3439,Z3439⟩⟩,⟨⟨(R u15 Z728 15),Z4728,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u104 (R u102 Z1963 102) 104),(R Z5392 u86 86),(R u104 (R u102 Z1963 102) 104),(R u104 (R u102 Z1963 102) 104)⟩,⟨(R u113 Z2947 113),Z6444,(R u113 Z2947 113),(R u113 Z2947 113)⟩,⟨Z3649,Z7131,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3879,(R (R Z7441 u30 30) u116 116),(R u65 Z238 65)⟩,⟨(R u88 (R u84 Z1213 84) 88),Z4891,(R u88 (R u84 Z1213 84) 88),(R u88 (R u84 Z1213 84) 88)⟩,⟨Z2278,(R Z5665 u106 106),Z2278,Z2278⟩,⟨(R u127 Z3162 127),(R Z6727 u68 68),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u65 Z449 65),Z4160,(R Z7659 u92 92),(R u65 Z449 65)⟩,⟨(R Z1471 u30 30),Z5035,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u113 Z2531 113),(R Z5851 u106 106),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u63 (R u48 Z3270 48) 63),(R Z6847 u68 68),(R u63 (R u48 Z3270 48) 63),(R u63 (R u48 Z3270 48) 63)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4488 u106 106),(R Z7761 u44 44),(R u15 Z622 15)⟩,⟨Z1800,Z5178,Z1800,Z1800⟩,⟨(R Z2779 u38 38),Z6140,(R Z2779 u38 38),(R Z2779 u38 38)⟩,⟨Z3506,(R Z6996 u44 44),Z3506,Z3506⟩⟩,⟨⟨(R u79 Z751 79),(R Z4752 u86 86),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u104 Z2010 104),Z5432,(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R Z2987 u26 26),(R Z6488 u92 92),(R Z2987 u26 26),(R Z2987 u26 26)⟩,⟨Z3703,(R Z7163 u44 44),Z3703,Z3703⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3764,(R (R (R Z7340 u83 83) u92 92) u116 116),(R u65 Z32 65)⟩,⟨(R u79 Z789 79),Z4800,(R u79 Z789 79),(R u79 Z789 79)⟩,⟨Z2122,Z5470,Z2122,Z2122⟩,⟨(R u127 Z3049 127),Z6556,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u15 Z305 15),Z4000,(R (R Z7583 u30 30) u44 44),(R u15 Z305 15)⟩,⟨(R u90 Z1264 90),(R Z4941 u86 86),(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨Z2326,Z5727,Z2326,Z2326⟩,⟨Z3212,(R (R (R Z6774 u44 44) u68 68) u83 83),Z3212,Z3212⟩⟩,⟨⟨(R u90 Z497 90),(R Z4283 u86 86),(R Z7689 u30 30),(R u90 Z497 90)⟩,⟨(R u90 Z1539 90),(R Z5083 u86 86),(R u90 Z1539 90),(R u90 Z1539 90)⟩,⟨(R u113 Z2632 113),(R Z5980 u68 68),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3326,(R Z6885 u83 83),Z3326,Z3326⟩⟩,⟨⟨(R Z692 u30 30),Z4572,(R (R Z7809 u44 44) u116 116),(R Z692 u30 30)⟩,⟨Z1846,(R Z5342 u86 86),Z1846,Z1846⟩,⟨(R u127 Z2847 127),(R Z6264 u83 83),(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3575,(R (R Z7065 u83 83) u116 116),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3816,(R Z7360 u83 83),(R u65 Z127 65)⟩,⟨Z1037,Z4836,Z1037,Z1037⟩,⟨Z2156,Z5587,Z2156,Z2156⟩,⟨(R Z3092 u44 44),(R Z6656 u44 44),(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨Z353,(R Z4057 u86 86),(R Z7620 u116 116),Z353⟩,⟨(R (R u90 Z1337 90) u92 92),Z4964,(R (R u90 Z1337 90) u92 92),(R (R u90 Z1337 90) u92 92)⟩,⟨Z2358,Z5751,Z2358,Z2358⟩,⟨Z3229,(R Z6814 u68 68),Z3229,Z3229⟩⟩,⟨⟨(R u79 Z551 79),Z4328,(R Z7722 u30 30),(R u79 Z551 79)⟩,⟨(R u88 Z1646 88),Z5124,(R u88 Z1646 88),(R u88 Z1646 88)⟩,⟨(R u49 Z2701 49),(R Z6026 u68 68),(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3394,(R (R Z6929 u83 83) u116 116),Z3394,Z3394⟩⟩,⟨⟨Z714,(R Z4656 u106 106),(R Z7849 u116 116),Z714⟩,⟨Z1911,(R (R Z5366 u86 86) u106 106),Z1911,Z1911⟩,⟨(R u104 (R u88 Z2901 88) 104),(R Z6340 u116 116),(R u104 (R u88 Z2901 88) 104),(R u104 (R u88 Z2901 88) 104)⟩,⟨Z3617,(R (R Z7113 u44 44) u92 92),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3858,(R (R Z7423 u30 30) u92 92),(R u1 Z200 1)⟩,⟨(R (R (R Z1102 u18 18) u24 24) u30 30),(R Z4861 u106 106),(R (R (R Z1102 u18 18) u24 24) u30 30),(R (R (R Z1102 u18 18) u24 24) u30 30)⟩,⟨Z2224,(R Z5637 u106 106),Z2224,Z2224⟩,⟨(R u63 Z3127 63),(R Z6704 u116 116),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u1 Z411 1),Z4116,(R Z7643 u92 92),(R u1 Z411 1)⟩,⟨Z1404,Z5006,Z1404,Z1404⟩,⟨(R u48 (R (R Z2477 u44 44) u47 47) 48),(R Z5821 u106 106),(R u48 (R (R Z2477 u44 44) u47 47) 48),(R u48 (R (R Z2477 u44 44) u47 47) 48)⟩,⟨(R u127 Z3257 127),(R (R Z6831 u30 30) u68 68),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z595,Z4428,Z7740,Z595⟩,⟨Z1736,Z5154,Z1736,Z1736⟩,⟨Z2750,Z6100,Z2750,Z2750⟩,⟨Z3458,(R Z6980 u92 92),Z3458,Z3458⟩⟩,⟨⟨(R u15 Z736 15),Z4736,(R u15 Z736 15),(R u15 Z736 15)⟩,⟨(R u102 Z1967 102),(R (R Z5397 u86 86) u106 106),(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨(R u113 Z2956 113),(R (R Z6452 u30 30) u92 92),(R u113 Z2956 113),(R u113 Z2956 113)⟩,⟨Z3663,Z7135,Z3663,Z3663⟩⟩⟩,⟨⟨⟨Z249,Z3884,(R Z7450 u116 116),Z249⟩,⟨(R u88 Z1218 88),Z4897,(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨(R (R Z2291 u106 106) u112 112),(R Z5688 u106 106),(R (R Z2291 u106 106) u112 112),(R (R Z2291 u106 106) u112 112)⟩,⟨(R u127 Z3166 127),(R (R Z6732 u68 68) u83 83),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z459,Z4180,(R Z7666 u92 92),Z459⟩,⟨Z1482,(R Z5041 u106 106),Z1482,Z1482⟩,⟨(R u113 Z2537 113),Z5866,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u63 (R u48 Z3274 48) 63),(R Z6855 u68 68),(R u63 (R u48 Z3274 48) 63),(R u63 (R u48 Z3274 48) 63)⟩⟩,⟨⟨(R u79 Z645 79),Z4508,Z7765,(R u79 Z645 79)⟩,⟨Z1811,Z5186,Z1811,Z1811⟩,⟨Z2806,Z6156,Z2806,Z2806⟩,⟨Z3524,(R Z7006 u116 116),Z3524,Z3524⟩⟩,⟨⟨(R u79 Z755 79),Z4760,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u104 (R u102 Z2060 102) 104),Z5441,(R u104 (R u102 Z2060 102) 104),(R u104 (R u102 Z2060 102) 104)⟩,⟨(R Z2991 u26 26),(R Z6496 u30 30),(R Z2991 u26 26),(R Z2991 u26 26)⟩,⟨Z3716,(R Z7167 u116 116),Z3716,Z3716⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3735,(R (R Z7296 u30 30) u83 83),(R u1 Z5 1)⟩,⟨(R u15 Z761 15),(R Z4784 u86 86),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z2083,Z5451,Z2083,Z2083⟩,⟨(R (R Z3012 u106 106) u114 114),(R Z6520 u30 30),(R (R Z3012 u106 106) u114 114),(R (R Z3012 u106 106) u114 114)⟩⟩,⟨⟨Z261,Z3926,(R (R Z7567 u30 30) u92 92),Z261⟩,⟨(R u88 (R Z1232 u86 86) 88),Z4906,(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,⟨Z2300,Z5706,Z2300,Z2300⟩,⟨Z3185,(R Z6739 u68 68),Z3185,Z3185⟩⟩,⟨⟨Z472,(R Z4256 u86 86),(R (R Z7678 u44 44) u92 92),Z472⟩,⟨Z1495,Z5054,Z1495,Z1495⟩,⟨(R u49 Z2546 49),Z5922,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u127 Z3297 127),(R Z6873 u68 68),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R u79 Z657 79),Z4521,(R Z7782 u44 44),(R u79 Z657 79)⟩,⟨Z1817,(R Z5315 u86 86),Z1817,Z1817⟩,⟨(R u63 Z2820 63),Z6168,(R u63 Z2820 63),(R u63 Z2820 63)⟩,⟨Z3536,(R Z7030 u44 44),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3773,(R (R Z7347 u30 30) u83 83),(R u1 Z40 1)⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z4806 u106 106),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z2134 u106 106),Z5487,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u127 Z3061 127),Z6568,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u15 Z317 15),Z4012,Z7589,(R u15 Z317 15)⟩,⟨(R Z1287 u81 81),(R Z4947 u86 86),(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨Z2342,(R Z5733 u106 106),Z2342,Z2342⟩,⟨Z3218,(R (R Z6782 u30 30) u68 68),Z3218,Z3218⟩⟩,⟨⟨(R u15 Z518 15),(R Z4295 u86 86),(R Z7695 u30 30),(R u15 Z518 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5090,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2655,(R Z5990 u68 68),Z2655,Z2655⟩,⟨Z3355,Z6895,Z3355,Z3355⟩⟩,⟨⟨(R Z697 u30 30),Z4583,(R Z7835 u44 44),(R Z697 u30 30)⟩,⟨Z1885,(R Z5350 u86 86),Z1885,Z1885⟩,⟨Z2859,(R (R Z6282 u83 83) u116 116),Z2859,Z2859⟩,⟨Z3585,Z7072,Z3585,Z3585⟩⟩⟩,⟨⟨⟨Z152,Z3827,(R (R Z7388 u44 44) u83 83),Z152⟩,⟨Z1064,Z4846,Z1064,Z1064⟩,⟨Z2189,Z5605,Z2189,Z2189⟩,⟨Z3100,Z6670,Z3100,Z3100⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z4064,(R Z7631 u116 116),(R (R Z376 u24 24) u40 40)⟩,⟨Z1355,(R Z4984 u106 106),Z1355,Z1355⟩,⟨(R Z2373 u38 38),(R Z5771 u106 106),(R Z2373 u38 38),(R Z2373 u38 38)⟩,⟨(R u63 Z3238 63),(R (R Z6819 u68 68) u92 92),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z565,(R Z4344 u106 106),(R (R Z7727 u30 30) u116 116),Z565⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5135,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2717 49),(R Z6053 u92 92),(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3413,Z6961,Z3413,Z3413⟩⟩,⟨⟨Z719,Z4684,Z719,Z719⟩,⟨(R u104 (R u102 Z1954 102) 104),(R Z5372 u86 86),(R u104 (R u102 Z1954 102) 104),(R u104 (R u102 Z1954 102) 104)⟩,⟨(R u49 Z2921 49),(R Z6408 u30 30),(R u49 Z2921 49),(R u49 Z2921 49)⟩,⟨Z3633,(R Z7118 u30 30),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3866,(R (R Z7431 u92 92) u116 116),(R u1 Z213 1)⟩,⟨(R Z1153 u24 24),Z4880,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2236,Z5652,Z2236,Z2236⟩,⟨(R u63 Z3139 63),(R Z6718 u68 68),(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨(R u1 Z424 1),Z4132,(R (R Z7649 u92 92) u116 116),(R u1 Z424 1)⟩,⟨(R (R Z1420 u20 20) u26 26),(R Z5014 u106 106),(R (R Z1420 u20 20) u26 26),(R (R Z1420 u20 20) u26 26)⟩,⟨(R u49 Z2511 49),(R Z5838 u106 106),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3263 127),(R (R Z6837 u30 30) u68 68),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R (R Z615 u68 68) u92 92),Z4452,(R Z7754 u44 44),(R (R Z615 u68 68) u92 92)⟩,⟨Z1782,Z5169,Z1782,Z1782⟩,⟨Z2764,(R Z6121 u92 92),Z2764,Z2764⟩,⟨Z3465,(R (R Z6987 u30 30) u44 44),Z3465,Z3465⟩⟩,⟨⟨(R u79 Z744 79),Z4743,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1990,(R Z5405 u86 86),Z1990,Z1990⟩,⟨Z2968,(R (R Z6473 u44 44) u92 92),Z2968,Z2968⟩,⟨Z3680,(R Z7147 u44 44),Z3680,Z3680⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3756,(R Z7322 u83 83),(R u1 Z12 1)⟩,⟨(R u48 (R u15 Z765 15) 48),(R Z4789 u86 86),(R u48 (R u15 Z765 15) 48),(R u48 (R u15 Z765 15) 48)⟩,⟨Z2093,Z5456,Z2093,Z2093⟩,⟨(R u63 Z3024 63),(R Z6528 u30 30),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R Z272 u38 38),Z3954,(R (R Z7573 u44 44) u92 92),(R Z272 u38 38)⟩,⟨Z1254,Z4916,Z1254,Z1254⟩,⟨Z2312,Z5711,Z2312,Z2312⟩,⟨(R Z3199 u30 30),(R Z6744 u68 68),(R Z3199 u30 30),(R Z3199 u30 30)⟩⟩,⟨⟨(R Z482 u26 26),(R Z4268 u86 86),(R (R Z7682 u92 92) u116 116),(R Z482 u26 26)⟩,⟨(R u90 Z1527 90),(R Z5075 u86 86),(R u90 Z1527 90),(R u90 Z1527 90)⟩,⟨(R u49 Z2595 49),(R Z5954 u68 68),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3318,(R (R Z6877 u44 44) u68 68),Z3318,Z3318⟩⟩,⟨⟨Z669,Z4532,(R Z7789 u44 44),Z669⟩,⟨Z1828,(R (R Z5320 u86 86) u106 106),Z1828,Z1828⟩,⟨(R u63 Z2826 63),(R (R Z6246 u83 83) u92 92),(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3543,Z7036,Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3795,(R (R Z7351 u30 30) u83 83),(R u1 Z89 1)⟩,⟨(R Z939 u20 20),Z4826,(R Z939 u20 20),(R Z939 u20 20)⟩,⟨Z2143,(R Z5492 u106 106),Z2143,Z2143⟩,⟨Z3071,(R Z6592 u116 116),Z3071,Z3071⟩⟩,⟨⟨(R u79 Z331 79),Z4032,Z7595,(R u79 Z331 79)⟩,⟨(R u90 (R u82 Z1322 82) 90),Z4953,(R u90 (R u82 Z1322 82) 90),(R u90 (R u82 Z1322 82) 90)⟩,⟨Z2347,Z5738,Z2347,Z2347⟩,⟨Z3222,(R (R Z6790 u68 68) u116 116),Z3222,Z3222⟩⟩,⟨⟨(R u15 Z530 15),(R Z4304 u86 86),(R (R Z7700 u30 30) u44 44),(R u15 Z530 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5095 u106 106),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2668,(R Z6008 u68 68),Z2668,Z2668⟩,⟨Z3373,Z6899,Z3373,Z3373⟩⟩,⟨⟨Z706,Z4628,(R Z7840 u116 116),Z706⟩,⟨(R Z1896 u38 38),(R (R Z5356 u86 86) u106 106),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R (R Z2882 u24 24) u40 40),(R Z6292 u83 83),(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩,⟨Z3593,Z7103,Z3593,Z3593⟩⟩⟩,⟨⟨⟨Z163,Z3832,(R Z7394 u83 83),Z163⟩,⟨(R (R Z1071 u81 81) u86 86),Z4851,(R (R Z1071 u81 81) u86 86),(R (R Z1071 u81 81) u86 86)⟩,⟨(R (R Z2211 u44 44) u47 47),Z5615,(R (R Z2211 u44 44) u47 47),(R (R Z2211 u44 44) u47 47)⟩,⟨(R Z3120 u92 92),(R (R Z6680 u44 44) u116 116),(R Z3120 u92 92),(R Z3120 u92 92)⟩⟩,⟨⟨(R u88 Z382 88),Z4084,(R (R Z7635 u30 30) u92 92),(R u88 Z382 88)⟩,⟨Z1367,Z4991,Z1367,Z1367⟩,⟨(R u102 Z2394 102),Z5781,(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨(R u127 Z3249 127),(R (R (R Z6824 u44 44) u68 68) u92 92),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z576,Z4359,(R (R Z7731 u30 30) u116 116),Z576⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5142,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2732 113),Z6068,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3434,(R Z6972 u92 92),Z3434,Z3434⟩⟩,⟨⟨Z723,Z4704,Z723,Z723⟩,⟨(R u102 Z1960 102),(R Z5380 u86 86),(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R u113 Z2940 113),Z6436,(R u113 Z2940 113),(R u113 Z2940 113)⟩,⟨Z3641,(R Z7127 u30 30),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3874,(R Z7436 u30 30),(R u65 Z227 65)⟩,⟨(R u88 Z1159 88),(R Z4886 u106 106),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2241,Z5660,Z2241,Z2241⟩,⟨(R u127 Z3152 127),(R Z6722 u68 68),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u65 Z441 65),Z4147,(R Z7656 u92 92),(R u65 Z441 65)⟩,⟨(R Z1468 u30 30),(R Z5029 u106 106),(R Z1468 u30 30),(R Z1468 u30 30)⟩,⟨(R u49 Z2520 49),(R Z5845 u106 106),(R u49 Z2520 49),(R u49 Z2520 49)⟩,⟨(R u63 (R u48 Z3267 48) 63),(R Z6844 u68 68),(R u63 (R u48 Z3267 48) 63),(R u63 (R u48 Z3267 48) 63)⟩⟩,⟨⟨(R u15 Z619 15),Z4472,Z7758,(R u15 Z619 15)⟩,⟨Z1797,(R Z5175 u106 106),Z1797,Z1797⟩,⟨(R Z2776 u38 38),(R Z6128 u30 30),(R Z2776 u38 38),(R Z2776 u38 38)⟩,⟨Z3501,(R Z6991 u30 30),Z3501,Z3501⟩⟩,⟨⟨(R u79 Z748 79),Z4748,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R (R Z2002 u40 40) u47 47),(R Z5415 u86 86),(R (R Z2002 u40 40) u47 47),(R (R Z2002 u40 40) u47 47)⟩,⟨Z2979,(R (R Z6481 u92 92) u116 116),Z2979,Z2979⟩,⟨Z3688,Z7159,Z3688,Z3688⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3761,(R (R Z7334 u83 83) u92 92),(R u65 Z27 65)⟩,⟨(R u79 Z785 79),(R Z4796 u86 86),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z2107,Z5463,Z2107,Z2107⟩,⟨(R u63 Z3036 63),Z6548,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R (R Z294 u66 66) u86 86),(R Z3987 u86 86),(R Z7577 u92 92),(R (R Z294 u66 66) u86 86)⟩,⟨(R Z1260 u26 26),(R Z4937 u86 86),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨(R Z2317 u47 47),Z5716,(R Z2317 u47 47),(R Z2317 u47 47)⟩,⟨Z3208,(R (R (R Z6767 u68 68) u83 83) u92 92),Z3208,Z3208⟩⟩,⟨⟨Z486,(R Z4273 u86 86),(R (R Z7686 u92 92) u116 116),Z486⟩,⟨(R u90 Z1533 90),(R Z5080 u86 86),(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R u49 Z2606 49),(R (R Z5966 u68 68) u83 83),(R u49 Z2606 49),(R u49 Z2606 49)⟩,⟨Z3323,(R (R Z6881 u68 68) u116 116),Z3323,Z3323⟩⟩,⟨⟨Z682,Z4552,(R Z7794 u116 116),Z682⟩,⟨(R (R Z1843 u40 40) u44 44),(R Z5325 u86 86),(R (R Z1843 u40 40) u44 44),(R (R Z1843 u40 40) u44 44)⟩,⟨(R u127 Z2840 127),(R Z6256 u83 83),(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3560,(R Z7058 u83 83),Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3810,(R Z7356 u83 83),(R u1 Z100 1)⟩,⟨Z1025,(R Z4831 u106 106),Z1025,Z1025⟩,⟨Z2153,Z5506,Z2153,Z2153⟩,⟨Z3084,Z6616,Z3084,Z3084⟩⟩,⟨⟨(R u79 Z343 79),Z4047,(R Z7609 u116 116),(R u79 Z343 79)⟩,⟨(R u90 (R u82 Z1332 82) 90),(R Z4959 u106 106),(R u90 (R u82 Z1332 82) 90),(R u90 (R u82 Z1332 82) 90)⟩,⟨(R u48 Z2352 48),Z5745,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3226,(R Z6809 u68 68),Z3226,Z3226⟩⟩,⟨⟨(R u79 Z544 79),(R Z4312 u86 86),(R (R Z7709 u30 30) u116 116),(R u79 Z544 79)⟩,⟨(R Z1629 u30 30),Z5116,(R Z1629 u30 30),(R Z1629 u30 30)⟩,⟨(R Z2672 u20 20),(R (R Z6018 u68 68) u116 116),(R Z2672 u20 20),(R Z2672 u20 20)⟩,⟨Z3380,(R (R Z6921 u30 30) u83 83),Z3380,Z3380⟩⟩,⟨⟨Z711,Z4648,(R (R Z7846 u44 44) u116 116),Z711⟩,⟨(R u102 Z1905 102),(R Z5362 u86 86),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u88 Z2889 88),Z6320,(R u88 Z2889 88),(R u88 Z2889 88)⟩,⟨Z3614,(R Z7108 u92 92),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R Z167 u20 20),Z3848,(R Z7411 u92 92),(R Z167 u20 20)⟩,⟨Z1086,Z4856,Z1086,Z1086⟩,⟨Z2218,(R Z5633 u106 106),Z2218,Z2218⟩,⟨Z3124,(R Z6692 u116 116),Z3124,Z3124⟩⟩,⟨⟨(R u104 (R u88 Z399 88) 104),Z4100,(R (R (R Z7640 u30 30) u92 92) u116 116),(R u104 (R u88 Z399 88) 104)⟩,⟨(R (R Z1392 u83 83) u92 92),Z5002,(R (R Z1392 u83 83) u92 92),(R (R Z1392 u83 83) u92 92)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z5817 u106 106),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3253 127),(R (R Z6828 u68 68) u92 92),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R Z589 u44 44),Z4364,(R Z7736 u44 44),(R Z589 u44 44)⟩,⟨(R Z1733 u38 38),Z5147,(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨(R u113 Z2743 113),Z6088,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3451,(R (R Z6977 u44 44) u92 92),Z3451,Z3451⟩⟩,⟨⟨(R u15 Z731 15),Z4732,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u104 (R u102 Z1964 102) 104),(R Z5394 u86 86),(R u104 (R u102 Z1964 102) 104),(R u104 (R u102 Z1964 102) 104)⟩,⟨(R u113 Z2952 113),Z6446,(R u113 Z2952 113),(R u113 Z2952 113)⟩,⟨Z3654,(R Z7132 u44 44),Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3880,(R Z7443 u30 30),(R u65 Z239 65)⟩,⟨(R u88 (R u84 Z1214 84) 88),Z4893,(R u88 (R u84 Z1214 84) 88),(R u88 (R u84 Z1214 84) 88)⟩,⟨Z2288,Z5669,Z2288,Z2288⟩,⟨(R u127 Z3163 127),(R (R Z6728 u68 68) u116 116),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4164 u106 106),(R (R Z7662 u44 44) u92 92),(R u65 Z450 65)⟩,⟨Z1478,(R Z5037 u106 106),Z1478,Z1478⟩,⟨(R u113 Z2532 113),(R Z5852 u106 106),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u63 Z3271 63),(R (R Z6851 u44 44) u68 68),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u15 Z630 15),Z4492,(R Z7762 u44 44),(R u15 Z630 15)⟩,⟨Z1801,Z5180,Z1801,Z1801⟩,⟨(R u102 Z2787 102),Z6148,(R u102 Z2787 102),(R u102 Z2787 102)⟩,⟨Z3517,Z6997,Z3517,Z3517⟩⟩,⟨⟨(R u79 Z752 79),Z4753,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z2029,Z5433,Z2029,Z2029⟩,⟨(R Z2988 u26 26),(R Z6490 u92 92),(R Z2988 u26 26),(R Z2988 u26 26)⟩,⟨Z3704,(R (R Z7164 u44 44) u116 116),Z3704,Z3704⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u81 81),Z3765,(R (R Z7341 u83 83) u92 92),(R (R (R u65 Z34 65) u66 66) u81 81)⟩,⟨(R u79 Z790 79),Z4801,(R u79 Z790 79),(R u79 Z790 79)⟩,⟨Z2125,Z5471,Z2125,Z2125⟩,⟨(R u127 Z3050 127),(R Z6558 u116 116),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u15 Z308 15),Z4004,(R Z7584 u30 30),(R u15 Z308 15)⟩,⟨(R u90 Z1265 90),(R Z4942 u86 86),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨Z2327,Z5729,Z2327,Z2327⟩,⟨Z3213,(R (R Z6775 u68 68) u83 83),Z3213,Z3213⟩⟩,⟨⟨(R (R Z507 u66 66) u106 106),(R (R Z4285 u86 86) u106 106),(R Z7691 u30 30),(R (R Z507 u66 66) u106 106)⟩,⟨Z1542,(R Z5085 u86 86),Z1542,Z1542⟩,⟨(R u113 Z2634 113),(R (R Z5981 u68 68) u92 92),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3327,(R Z6889 u92 92),Z3327,Z3327⟩⟩,⟨⟨Z693,Z4577,(R Z7812 u116 116),Z693⟩,⟨(R u104 Z1849 104),(R Z5344 u86 86),(R u104 Z1849 104),(R u104 Z1849 104)⟩,⟨(R u127 Z2849 127),(R Z6272 u83 83),(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3578,(R Z7066 u83 83),Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3817,(R Z7361 u83 83),(R u65 Z129 65)⟩,⟨Z1038,Z4837,Z1038,Z1038⟩,⟨(R Z2157 u44 44),Z5598,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R Z3094 u44 44),Z6660,(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨Z354,(R Z4059 u86 86),Z7622,Z354⟩,⟨Z1341,Z4965,Z1341,Z1341⟩,⟨(R u48 Z2360 48),Z5752,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨(R u63 Z3232 63),(R (R Z6815 u68 68) u116 116),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u79 Z555 79),Z4332,(R (R Z7723 u30 30) u44 44),(R u79 Z555 79)⟩,⟨(R u88 Z1647 88),Z5125,(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨(R u49 Z2705 49),Z6032,(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3395,(R Z6930 u83 83),Z3395,Z3395⟩⟩,⟨⟨Z715,(R Z4664 u106 106),(R Z7850 u116 116),Z715⟩,⟨Z1923,(R Z5367 u86 86),Z1923,Z1923⟩,⟨(R u104 (R u88 Z2905 88) 104),Z6348,(R u104 (R u88 Z2905 88) 104),(R u104 (R u88 Z2905 88) 104)⟩,⟨Z3618,(R Z7114 u92 92),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3860,(R Z7424 u92 92),(R u1 Z201 1)⟩,⟨Z1129,Z4865,Z1129,Z1129⟩,⟨Z2229,Z5640,Z2229,Z2229⟩,⟨(R u63 Z3128 63),(R Z6706 u116 116),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u1 Z414 1),Z4120,(R Z7644 u92 92),(R u1 Z414 1)⟩,⟨Z1413,Z5007,Z1413,Z1413⟩,⟨(R u48 (R (R Z2478 u40 40) u47 47) 48),(R Z5822 u106 106),(R u48 (R (R Z2478 u40 40) u47 47) 48),(R u48 (R (R Z2478 u40 40) u47 47) 48)⟩,⟨(R u127 Z3258 127),(R (R Z6833 u30 30) u68 68),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z604,Z4432,Z7742,Z604⟩,⟨(R Z1737 u38 38),Z5155,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2753,(R Z6106 u83 83),Z2753,Z2753⟩,⟨Z3460,(R Z6981 u92 92),Z3460,Z3460⟩⟩,⟨⟨(R u15 Z738 15),Z4738,(R u15 Z738 15),(R u15 Z738 15)⟩,⟨(R u102 Z1970 102),(R (R Z5398 u86 86) u106 106),(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨(R u113 Z2958 113),(R Z6454 u92 92),(R u113 Z2958 113),(R u113 Z2958 113)⟩,⟨Z3665,Z7136,Z3665,Z3665⟩⟩⟩,⟨⟨⟨Z250,Z3885,(R Z7458 u116 116),Z250⟩,⟨(R u88 (R u84 Z1225 84) 88),Z4901,(R u88 (R u84 Z1225 84) 88),(R u88 (R u84 Z1225 84) 88)⟩,⟨(R Z2292 u106 106),(R Z5690 u106 106),(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨Z3175,(R Z6735 u68 68),Z3175,Z3175⟩⟩,⟨⟨Z460,Z4184,(R (R Z7673 u44 44) u92 92),Z460⟩,⟨Z1490,Z5042,Z1490,Z1490⟩,⟨(R (R u113 (R Z2540 u81 81) 113) u114 114),Z5867,(R (R u113 (R Z2540 u81 81) 113) u114 114),(R (R u113 (R Z2540 u81 81) 113) u114 114)⟩,⟨(R u127 Z3291 127),(R Z6862 u68 68),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u79 Z646 79),Z4512,(R Z7766 u116 116),(R u79 Z646 79)⟩,⟨Z1812,Z5190,Z1812,Z1812⟩,⟨(R u63 Z2808 63),(R Z6158 u116 116),(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3525,Z7015,Z3525,Z3525⟩⟩,⟨⟨(R u79 Z757 79),(R Z4761 u106 106),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u104 (R u102 Z2068 102) 104),Z5442,(R u104 (R u102 Z2068 102) 104),(R u104 (R u102 Z2068 102) 104)⟩,⟨Z2992,(R Z6504 u30 30),Z2992,Z2992⟩,⟨Z3718,Z7169,Z3718,Z3718⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3737,(R Z7297 u83 83),(R u1 Z6 1)⟩,⟨(R u48 (R u15 Z762 15) 48),(R Z4786 u86 86),(R u48 (R u15 Z762 15) 48),(R u48 (R u15 Z762 15) 48)⟩,⟨Z2084,Z5452,Z2084,Z2084⟩,⟨Z3018,(R (R Z6521 u30 30) u116 116),Z3018,Z3018⟩⟩,⟨⟨Z264,Z3930,(R Z7568 u92 92),Z264⟩,⟨Z1235,Z4908,Z1235,Z1235⟩,⟨Z2302,Z5707,Z2302,Z2302⟩,⟨Z3188,(R Z6740 u68 68),Z3188,Z3188⟩⟩,⟨⟨Z477,(R Z4264 u86 86),(R (R (R Z7679 u44 44) u92 92) u116 116),Z477⟩,⟨Z1496,Z5055,Z1496,Z1496⟩,⟨(R u49 Z2547 49),Z5930,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨(R u127 Z3299 127),(R (R Z6874 u44 44) u68 68),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u79 Z658 79),Z4523,Z7783,(R u79 Z658 79)⟩,⟨Z1818,(R Z5316 u86 86),Z1818,Z1818⟩,⟨(R u63 Z2821 63),(R Z6234 u83 83),(R u63 Z2821 63),(R u63 Z2821 63)⟩,⟨Z3539,Z7033,Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3774,(R (R (R Z7348 u30 30) u44 44) u83 83),(R u1 Z42 1)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4810,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2135,(R Z5488 u106 106),Z2135,Z2135⟩,⟨(R u127 Z3062 127),Z6572,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u15 Z318 15),Z4020,Z7591,(R u15 Z318 15)⟩,⟨(R u90 (R u82 Z1319 82) 90),(R Z4949 u86 86),(R u90 (R u82 Z1319 82) 90),(R u90 (R u82 Z1319 82) 90)⟩,⟨Z2343,(R Z5735 u106 106),Z2343,Z2343⟩,⟨Z3219,(R Z6783 u68 68),Z3219,Z3219⟩⟩,⟨⟨(R u15 Z519 15),(R Z4296 u86 86),(R Z7696 u30 30),(R u15 Z519 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5091,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2658,(R Z5992 u68 68),Z2658,Z2658⟩,⟨Z3357,(R Z6896 u44 44),Z3357,Z3357⟩⟩,⟨⟨Z702,Z4584,(R Z7836 u44 44),Z702⟩,⟨Z1886,(R Z5351 u86 86),Z1886,Z1886⟩,⟨Z2860,(R (R Z6284 u83 83) u116 116),Z2860,Z2860⟩,⟨Z3587,(R Z7079 u116 116),Z3587,Z3587⟩⟩⟩,⟨⟨⟨Z154,Z3829,(R (R Z7390 u44 44) u83 83),Z154⟩,⟨Z1065,Z4847,Z1065,Z1065⟩,⟨Z2203,Z5607,Z2203,Z2203⟩,⟨Z3109,Z6672,Z3109,Z3109⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z4072,Z7632,(R (R Z377 u24 24) u40 40)⟩,⟨Z1356,Z4986,Z1356,Z1356⟩,⟨(R u102 Z2382 102),(R Z5772 u106 106),(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨(R u63 Z3241 63),(R (R Z6820 u68 68) u92 92),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z567,Z4348,(R Z7728 u30 30),Z567⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5138,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2719 49),(R Z6056 u92 92),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3417,(R Z6968 u116 116),Z3417,Z3417⟩⟩,⟨⟨Z720,Z4688,Z720,Z720⟩,⟨(R u102 Z1955 102),(R Z5374 u86 86),(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R u49 Z2927 49),Z6410,(R u49 Z2927 49),(R u49 Z2927 49)⟩,⟨Z3635,(R (R Z7123 u30 30) u44 44),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3868,(R Z7432 u92 92),(R u65 Z221 65)⟩,⟨(R Z1154 u24 24),Z4881,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2237,Z5653,Z2237,Z2237⟩,⟨(R u63 Z3140 63),(R (R Z6719 u68 68) u92 92),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u1 Z426 1),Z4140,(R Z7650 u92 92),(R u1 Z426 1)⟩,⟨Z1447,Z5018,Z1447,Z1447⟩,⟨(R u49 Z2514 49),(R Z5840 u106 106),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3264,(R (R Z6838 u30 30) u68 68),Z3264,Z3264⟩⟩,⟨⟨(R (R Z616 u68 68) u92 92),Z4460,Z7755,(R (R Z616 u68 68) u92 92)⟩,⟨Z1788,Z5171,Z1788,Z1788⟩,⟨Z2768,(R Z6122 u92 92),Z2768,Z2768⟩,⟨Z3467,(R Z6988 u30 30),Z3467,Z3467⟩⟩,⟨⟨(R u79 Z745 79),(R Z4744 u106 106),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1993,(R Z5407 u86 86),Z1993,Z1993⟩,⟨Z2971,(R (R Z6474 u44 44) u92 92),Z2971,Z2971⟩,⟨Z3683,(R Z7149 u116 116),Z3683,Z3683⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3758,(R Z7331 u83 83),(R u1 Z18 1)⟩,⟨(R u15 Z766 15),(R (R Z4792 u86 86) u106 106),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z2095,(R Z5457 u106 106),Z2095,Z2095⟩,⟨(R u63 Z3025 63),(R Z6530 u30 30),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u102 Z277 102),Z3966,(R Z7574 u92 92),(R u102 Z277 102)⟩,⟨(R Z1256 u26 26),Z4918,(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨Z2313,Z5712,Z2313,Z2313⟩,⟨(R Z3200 u30 30),(R (R Z6745 u68 68) u116 116),(R Z3200 u30 30),(R Z3200 u30 30)⟩⟩,⟨⟨(R Z483 u26 26),(R Z4269 u86 86),(R Z7683 u92 92),(R Z483 u26 26)⟩,⟨Z1529,(R Z5076 u86 86),Z1529,Z1529⟩,⟨(R u49 Z2596 49),(R Z5956 u68 68),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3319,(R (R Z6878 u68 68) u116 116),Z3319,Z3319⟩⟩,⟨⟨Z671,Z4536,(R Z7790 u44 44),Z671⟩,⟨Z1834,(R Z5321 u86 86),Z1834,Z1834⟩,⟨Z2829,(R (R Z6248 u83 83) u92 92),Z2829,Z2829⟩,⟨Z3553,(R Z7053 u83 83),Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3797,(R (R Z7352 u30 30) u83 83),(R u1 Z90 1)⟩,⟨(R Z940 u20 20),Z4827,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z2144,(R Z5493 u106 106),Z2144,Z2144⟩,⟨Z3073,Z6596,Z3073,Z3073⟩⟩,⟨⟨(R u79 Z334 79),Z4040,Z7596,(R u79 Z334 79)⟩,⟨(R u90 (R u82 Z1323 82) 90),Z4955,(R u90 (R u82 Z1323 82) 90),(R u90 (R u82 Z1323 82) 90)⟩,⟨Z2348,Z5740,Z2348,Z2348⟩,⟨Z3223,(R (R Z6806 u68 68) u92 92),Z3223,Z3223⟩⟩,⟨⟨(R u15 Z531 15),(R Z4307 u86 86),(R (R Z7702 u30 30) u116 116),(R u15 Z531 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5099,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R Z2669 u20 20),(R (R Z6010 u44 44) u68 68),(R Z2669 u20 20),(R Z2669 u20 20)⟩,⟨Z3375,Z6900,Z3375,Z3375⟩⟩,⟨⟨Z707,Z4632,(R Z7841 u116 116),Z707⟩,⟨(R u102 Z1899 102),(R Z5357 u86 86),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R (R Z2883 u24 24) u40 40),(R Z6304 u92 92),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩,⟨Z3595,(R Z7104 u116 116),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3842,(R (R Z7395 u83 83) u116 116),(R Z164 u20 20)⟩,⟨(R (R Z1072 u81 81) u86 86),(R Z4852 u106 106),(R (R Z1072 u81 81) u86 86),(R (R Z1072 u81 81) u86 86)⟩,⟨(R (R Z2212 u44 44) u47 47),Z5616,(R (R Z2212 u44 44) u47 47),(R (R Z2212 u44 44) u47 47)⟩,⟨(R (R Z3121 u92 92) u116 116),(R Z6684 u44 44),(R (R Z3121 u92 92) u116 116),(R (R Z3121 u92 92) u116 116)⟩⟩,⟨⟨(R u104 (R u88 Z389 88) 104),Z4092,(R (R Z7637 u30 30) u92 92),(R u104 (R u88 Z389 88) 104)⟩,⟨(R (R Z1388 u83 83) u92 92),(R Z4995 u106 106),(R (R Z1388 u83 83) u92 92),(R (R Z1388 u83 83) u92 92)⟩,⟨(R (R Z2397 u106 106) u112 112),Z5786,(R (R Z2397 u106 106) u112 112),(R (R Z2397 u106 106) u112 112)⟩,⟨(R u127 Z3250 127),(R (R Z6825 u68 68) u92 92),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z579,Z4360,(R Z7732 u30 30),Z579⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5143,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2733 113),Z6072,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3436,(R Z6973 u92 92),Z3436,Z3436⟩⟩,⟨⟨(R u15 Z726 15),Z4708,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u104 (R u102 Z1961 102) 104),(R Z5381 u86 86),(R u104 (R u102 Z1961 102) 104),(R u104 (R u102 Z1961 102) 104)⟩,⟨(R u113 Z2943 113),(R Z6438 u116 116),(R u113 Z2943 113),(R u113 Z2943 113)⟩,⟨Z3642,Z7128,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3875,(R (R Z7439 u30 30) u44 44),(R u65 Z232 65)⟩,⟨(R u88 Z1165 88),(R Z4887 u106 106),(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨Z2276,Z5661,Z2276,Z2276⟩,⟨(R u127 Z3153 127),(R Z6725 u68 68),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u65 Z446 65),Z4148,(R (R Z7657 u92 92) u116 116),(R u65 Z446 65)⟩,⟨(R Z1469 u30 30),Z5030,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u49 Z2524 49),(R Z5846 u106 106),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u63 Z3268 63),(R (R Z6845 u68 68) u116 116),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u15 Z620 15),Z4476,(R Z7759 u44 44),(R u15 Z620 15)⟩,⟨Z1798,(R Z5176 u106 106),Z1798,Z1798⟩,⟨(R Z2777 u38 38),Z6130,(R Z2777 u38 38),(R Z2777 u38 38)⟩,⟨Z3503,Z6992,Z3503,Z3503⟩⟩,⟨⟨(R u79 Z749 79),Z4749,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u104 Z2004 104),(R Z5416 u86 86),(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨Z2982,(R (R Z6482 u92 92) u116 116),Z2982,Z2982⟩,⟨Z3697,(R Z7160 u116 116),Z3697,Z3697⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3762,(R (R (R Z7338 u44 44) u83 83) u92 92),(R u65 Z28 65)⟩,⟨(R u79 Z786 79),(R Z4797 u86 86),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z2108,Z5465,Z2108,Z2108⟩,⟨(R u63 Z3037 63),(R Z6552 u44 44),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z300,(R Z3988 u86 86),(R Z7578 u30 30),Z300⟩,⟨Z1261,(R Z4939 u86 86),Z1261,Z1261⟩,⟨(R Z2318 u47 47),(R Z5725 u106 106),(R Z2318 u47 47),(R Z2318 u47 47)⟩,⟨Z3209,(R (R (R Z6768 u30 30) u68 68) u83 83),Z3209,Z3209⟩⟩,⟨⟨(R u90 Z488 90),(R Z4275 u86 86),(R Z7687 u92 92),(R u90 Z488 90)⟩,⟨Z1536,(R (R Z5081 u86 86) u106 106),Z1536,Z1536⟩,⟨(R u49 Z2609 49),(R (R Z5968 u68 68) u83 83),(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3324,(R (R Z6882 u68 68) u116 116),Z3324,Z3324⟩⟩,⟨⟨Z686,Z4560,(R Z7795 u116 116),Z686⟩,⟨(R (R Z1844 u40 40) u44 44),(R Z5326 u86 86),(R (R Z1844 u40 40) u44 44),(R (R Z1844 u40 40) u44 44)⟩,⟨(R u127 Z2841 127),(R Z6258 u83 83),(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3561,(R Z7062 u83 83),Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3813,(R (R Z7357 u44 44) u83 83),(R u1 Z103 1)⟩,⟨Z1026,Z4832,Z1026,Z1026⟩,⟨Z2154,Z5507,Z2154,Z2154⟩,⟨Z3086,(R Z6620 u116 116),Z3086,Z3086⟩⟩,⟨⟨(R u79 Z344 79),Z4048,Z7611,(R u79 Z344 79)⟩,⟨(R u90 Z1333 90),Z4961,(R u90 Z1333 90),(R u90 Z1333 90)⟩,⟨Z2354,Z5746,Z2354,Z2354⟩,⟨Z3227,(R Z6812 u68 68),Z3227,Z3227⟩⟩,⟨⟨(R u79 Z545 79),Z4320,(R Z7719 u30 30),(R u79 Z545 79)⟩,⟨(R (R Z1630 u24 24) u30 30),Z5117,(R (R Z1630 u24 24) u30 30),(R (R Z1630 u24 24) u30 30)⟩,⟨(R Z2673 u20 20),(R (R Z6020 u68 68) u116 116),(R Z2673 u20 20),(R Z2673 u20 20)⟩,⟨Z3392,(R Z6922 u83 83),Z3392,Z3392⟩⟩,⟨⟨Z712,(R Z4651 u106 106),(R (R Z7847 u44 44) u116 116),Z712⟩,⟨(R u102 Z1906 102),(R Z5363 u86 86),(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u104 (R u88 Z2895 88) 104),Z6328,(R u104 (R u88 Z2895 88) 104),(R u104 (R u88 Z2895 88) 104)⟩,⟨Z3615,(R Z7110 u92 92),Z3615,Z3615⟩⟩⟩,⟨⟨⟨Z194,Z3849,(R Z7412 u30 30),Z194⟩,⟨(R (R (R Z1097 u18 18) u24 24) u30 30),Z4857,(R (R (R Z1097 u18 18) u24 24) u30 30),(R (R (R Z1097 u18 18) u24 24) u30 30)⟩,⟨Z2219,(R Z5635 u106 106),Z2219,Z2219⟩,⟨(R u63 Z3125 63),Z6696,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨Z406,Z4104,(R (R Z7641 u30 30) u92 92),Z406⟩,⟨Z1400,Z5004,Z1400,Z1400⟩,⟨(R u48 (R (R (R Z2475 u40 40) u44 44) u47 47) 48),(R Z5818 u106 106),(R u48 (R (R (R Z2475 u40 40) u44 44) u47 47) 48),(R u48 (R (R (R Z2475 u40 40) u44 44) u47 47) 48)⟩,⟨(R u127 Z3254 127),(R (R Z6829 u30 30) u68 68),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R Z590 u44 44),Z4368,Z7737,(R Z590 u44 44)⟩,⟨(R Z1734 u38 38),(R Z5150 u106 106),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u113 Z2744 113),(R Z6092 u116 116),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3452,(R Z6978 u92 92),Z3452,Z3452⟩⟩,⟨⟨(R u15 Z732 15),Z4733,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u104 (R u102 Z1965 102) 104),(R Z5395 u86 86),(R u104 (R u102 Z1965 102) 104),(R u104 (R u102 Z1965 102) 104)⟩,⟨(R u113 Z2953 113),Z6448,(R u113 Z2953 113),(R u113 Z2953 113)⟩,⟨Z3656,Z7133,Z3656,Z3656⟩⟩⟩,⟨⟨⟨Z244,Z3881,Z7444,Z244⟩,⟨(R u88 (R u84 Z1215 84) 88),Z4895,(R u88 (R u84 Z1215 84) 88),(R u88 (R u84 Z1215 84) 88)⟩,⟨(R (R Z2289 u106 106) u112 112),(R Z5680 u106 106),(R (R Z2289 u106 106) u112 112),(R (R Z2289 u106 106) u112 112)⟩,⟨(R u127 Z3164 127),(R Z6729 u68 68),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u65 Z452 65),Z4168,(R Z7663 u92 92),(R u65 Z452 65)⟩,⟨Z1480,(R Z5039 u106 106),Z1480,Z1480⟩,⟨(R u113 Z2534 113),Z5856,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u63 (R u48 Z3272 48) 63),(R Z6852 u68 68),(R u63 (R u48 Z3272 48) 63),(R u63 (R u48 Z3272 48) 63)⟩⟩,⟨⟨(R u15 Z632 15),Z4496,(R Z7763 u116 116),(R u15 Z632 15)⟩,⟨Z1808,Z5184,Z1808,Z1808⟩,⟨(R u102 Z2793 102),(R Z6150 u44 44),(R u102 Z2793 102),(R u102 Z2793 102)⟩,⟨Z3521,(R Z6998 u116 116),Z3521,Z3521⟩⟩,⟨⟨(R u79 Z753 79),Z4756,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u104 (R u102 Z2057 102) 104),(R Z5436 u106 106),(R u104 (R u102 Z2057 102) 104),(R u104 (R u102 Z2057 102) 104)⟩,⟨(R Z2989 u26 26),(R Z6492 u92 92),(R Z2989 u26 26),(R Z2989 u26 26)⟩,⟨Z3708,(R Z7165 u44 44),Z3708,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3767,(R (R Z7342 u83 83) u92 92),(R u1 Z36 1)⟩,⟨(R u79 Z792 79),Z4802,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R Z2130 u106 106),Z5472,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u127 Z3051 127),(R Z6560 u116 116),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u15 Z309 15),Z4005,(R (R Z7585 u30 30) u116 116),(R u15 Z309 15)⟩,⟨(R u90 Z1267 90),(R Z4944 u86 86),(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨Z2328,Z5730,Z2328,Z2328⟩,⟨Z3214,(R (R Z6777 u68 68) u83 83),Z3214,Z3214⟩⟩,⟨⟨Z512,(R (R Z4287 u86 86) u106 106),(R (R Z7692 u30 30) u44 44),Z512⟩,⟨(R u90 Z1545 90),(R Z5086 u86 86),(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨(R (R Z2645 u83 83) u116 116),(R (R Z5982 u68 68) u92 92),(R (R Z2645 u83 83) u116 116),(R (R Z2645 u83 83) u116 116)⟩,⟨Z3328,(R Z6890 u30 30),Z3328,Z3328⟩⟩,⟨⟨(R Z694 u30 30),Z4579,(R Z7816 u116 116),(R Z694 u30 30)⟩,⟨(R u104 Z1855 104),(R (R Z5345 u86 86) u106 106),(R u104 Z1855 104),(R u104 Z1855 104)⟩,⟨(R u127 Z2850 127),(R (R Z6274 u44 44) u83 83),(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3579,(R Z7067 u83 83),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R (R Z139 u68 68) u83 83),Z3820,(R (R Z7365 u44 44) u83 83),(R (R Z139 u68 68) u83 83)⟩,⟨Z1046,Z4838,Z1046,Z1046⟩,⟨(R Z2158 u44 44),Z5600,(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨(R Z3095 u44 44),(R Z6664 u116 116),(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨Z364,(R Z4060 u86 86),(R (R Z7624 u44 44) u116 116),Z364⟩,⟨Z1343,Z4980,Z1343,Z1343⟩,⟨(R u48 Z2361 48),Z5763,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨(R u63 Z3233 63),(R Z6816 u68 68),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u79 Z556 79),Z4340,(R (R (R Z7724 u30 30) u44 44) u116 116),(R u79 Z556 79)⟩,⟨(R Z1655 u92 92),Z5127,(R Z1655 u92 92),(R Z1655 u92 92)⟩,⟨(R u49 Z2706 49),(R Z6038 u83 83),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3397,(R Z6931 u83 83),Z3397,Z3397⟩⟩,⟨⟨Z716,(R Z4668 u106 106),(R Z7852 u116 116),Z716⟩,⟨(R u104 (R u102 Z1951 102) 104),(R Z5368 u86 86),(R u104 (R u102 Z1951 102) 104),(R u104 (R u102 Z1951 102) 104)⟩,⟨Z2912,(R Z6401 u92 92),Z2912,Z2912⟩,⟨Z3619,(R (R Z7115 u92 92) u116 116),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3861,(R Z7426 u92 92),(R u1 Z206 1)⟩,⟨Z1148,Z4866,Z1148,Z1148⟩,⟨Z2230,Z5646,Z2230,Z2230⟩,⟨(R u63 Z3136 63),(R Z6708 u116 116),(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4125 u86 86),(R Z7646 u92 92),(R u1 Z415 1)⟩,⟨(R (R Z1415 u20 20) u26 26),Z5009,(R (R Z1415 u20 20) u26 26),(R (R Z1415 u20 20) u26 26)⟩,⟨(R u48 (R (R (R Z2479 u40 40) u44 44) u47 47) 48),Z5829,(R u48 (R (R (R Z2479 u40 40) u44 44) u47 47) 48),(R u48 (R (R (R Z2479 u40 40) u44 44) u47 47) 48)⟩,⟨(R u127 Z3259 127),(R (R (R Z6834 u30 30) u44 44) u68 68),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R (R Z612 u68 68) u92 92),Z4440,Z7744,(R (R Z612 u68 68) u92 92)⟩,⟨(R (R (R Z1762 u66 66) u106 106) u114 114),Z5156,(R (R (R Z1762 u66 66) u106 106) u114 114),(R (R (R Z1762 u66 66) u106 106) u114 114)⟩,⟨Z2755,(R Z6108 u83 83),Z2755,Z2755⟩,⟨Z3462,(R Z6982 u30 30),Z3462,Z3462⟩⟩,⟨⟨(R (R u15 Z741 15) u47 47),Z4739,(R (R u15 Z741 15) u47 47),(R (R u15 Z741 15) u47 47)⟩,⟨(R u102 Z1975 102),(R (R Z5400 u86 86) u106 106),(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨Z2961,(R Z6456 u92 92),Z2961,Z2961⟩,⟨Z3666,Z7141,Z3666,Z3666⟩⟩⟩,⟨⟨⟨Z255,Z3886,Z7464,Z255⟩,⟨(R u88 (R u84 Z1226 84) 88),Z4902,(R u88 (R u84 Z1226 84) 88),(R u88 (R u84 Z1226 84) 88)⟩,⟨(R Z2293 u112 112),(R Z5691 u106 106),(R Z2293 u112 112),(R Z2293 u112 112)⟩,⟨Z3177,(R (R Z6736 u68 68) u92 92),Z3177,Z3177⟩⟩,⟨⟨Z463,Z4188,(R Z7674 u92 92),Z463⟩,⟨Z1491,Z5044,Z1491,Z1491⟩,⟨(R u49 Z2542 49),Z5868,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u127 Z3292 127),(R (R Z6869 u44 44) u68 68),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u79 Z647 79),Z4513,(R Z7767 u116 116),(R u79 Z647 79)⟩,⟨Z1813,Z5191,Z1813,Z1813⟩,⟨(R u63 Z2811 63),(R Z6160 u116 116),(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3528,Z7023,Z3528,Z3528⟩⟩,⟨⟨Z758,Z4765,Z758,Z758⟩,⟨(R u104 (R u102 Z2069 102) 104),Z5443,(R u104 (R u102 Z2069 102) 104),(R u104 (R u102 Z2069 102) 104)⟩,⟨(R u90 Z2995 90),(R Z6510 u30 30),(R u90 Z2995 90),(R u90 Z2995 90)⟩,⟨Z3719,(R Z7170 u116 116),Z3719,Z3719⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38911 ok38911)
