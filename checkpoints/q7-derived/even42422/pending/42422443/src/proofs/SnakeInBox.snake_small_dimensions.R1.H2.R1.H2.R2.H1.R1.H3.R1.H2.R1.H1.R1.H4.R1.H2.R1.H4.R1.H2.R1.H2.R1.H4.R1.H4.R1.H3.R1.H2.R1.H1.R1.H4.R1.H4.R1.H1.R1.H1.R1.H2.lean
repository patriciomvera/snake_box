import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H4_R1_H1_R1_H1_R1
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
private def s37831 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3285391) (lf 1044925280483532836) (lf 57349)) (node (lf 86441664369572614215221262) (lf 107214866432044) (lf 1044912086343680012) (lf 86441664369572614215221262)) (node (lf 1908873) (lf 117657945423896) (lf 1908873) (lf 1908873)) (node (lf 7449927719) (lf 9150449853951027707962) (lf 7449927719) (lf 7449927719))) (node (node (lf 13745036271621) (lf 3277113) (lf 945860937054306354) (lf 13745036271621)) (node (lf 127005338443943) (lf 15033983072) (lf 1044925280483409956) (lf 127005338443943)) (node (lf 8929206034056162730178) (lf 8265069172313467502620) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 138554573168868) (lf 8855392031758801862734) (lf 138554573168868) (lf 138554573168868))) (node (node (lf 9346855575561) (lf 3490145) (lf 1004423676470984774) (lf 9346855575561)) (node (lf 4362444817) (lf 954855489643642896) (lf 9002956972751445442630) (lf 4362444817)) (node (lf 2040033) (lf 11677319212) (lf 2040033) (lf 2040033)) (node (lf 13724936103172250681444) (lf 1004400582565707784) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 1253401) (lf 878307490117713936) (lf 1099008064269221996) (lf 1253401)) (node (lf 9224227823600260169882) (lf 9150512881256066826256) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1827031) (lf 1135043453861691436) (lf 1827031) (lf 1827031)) (node (lf 68727732019293) (lf 1099000914021089292) (lf 68727732019293) (lf 68727732019293)))) (node (node (node (lf 1597575) (lf 3195157) (lf 891817740720455718) (lf 1597575)) (node (lf 1318945) (lf 131948911886371) (lf 9003074034455920082956) (lf 1318945)) (node (lf 1053955576127045770) (lf 8265123213309972791320) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 1621361843598311524) (lf 7822347334334842257472) (lf 1621361843598311524) (lf 1621361843598311524))) (node (node (lf 2885787659) (lf 3260741) (lf 122609103093816) (lf 2885787659)) (node (lf 1044928033423917192) (lf 1008922877850550356) (lf 8707746001783609655338) (lf 1044928033423917192)) (node (lf 12544308438262509879316) (lf 123156577386540) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 16040714415) (lf 9298122900026426048596) (lf 16040714415) (lf 16040714415))) (node (node (lf 1812111379) (lf 3195245) (lf 1044946177043005514) (lf 1812111379)) (node (lf 16308953267) (lf 1116971880478507024) (lf 16308953267) (lf 16308953267)) (node (lf 104576584825607806998102042) (lf 1080963973643681836) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 8121147507) (lf 1004418174752014344) (lf 8121147507) (lf 8121147507))) (node (node (lf 1946378259) (lf 89620398571544) (lf 8707601867903835865096) (lf 1946378259)) (node (lf 516143) (lf 702645107706527768) (lf 516143) (lf 516143)) (node (lf 876647) (lf 9150449847353957941294) (lf 876647) (lf 876647)) (node (lf 9445872513900345131228) (lf 891794096455729172) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 4630683653) (lf 3440927) (lf 1099000915765919782) (lf 4630683653)) (node (lf 12953329817) (lf 1080971124630487086) (lf 8117450179329202356244) (lf 12953329817)) (node (lf 131405532684431) (lf 10469343260) (lf 131405532684431) (lf 131405532684431)) (node (lf 7315742795) (lf 9298239982621621616704) (lf 7315742795) (lf 7315742795))) (node (node (lf 7453250302387237781643) (lf 3457359) (lf 1004411581708681284) (lf 7453250302387237781643)) (node (lf 3020251173) (lf 6715299469142098378768) (lf 891820483057057848) (lf 3020251173)) (node (lf 16443416725) (lf 1080963977402253366) (lf 16443416725) (lf 16443416725)) (node (lf 1153054011731837160) (lf 9150593986731289870426) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 46730922074131) (lf 3506553) (lf 129755190755408) (lf 46730922074131)) (node (lf 2007189) (lf 8855256889685120040976) (lf 2007189) (lf 2007189)) (node (lf 68725718605909) (lf 1080969471201902636) (lf 68725718605909) (lf 68725718605909)) (node (lf 2039929) (lf 860277698176778252) (lf 2039929) (lf 2039929))) (node (node (lf 51129237069845) (lf 878297595318222876) (lf 6124985642184786214924) (lf 51129237069845)) (node (lf 1663171) (lf 819738698689380376) (lf 1663171) (lf 1663171)) (node (lf 1925283) (lf 9298239972726016966702) (lf 1925283) (lf 1925283)) (node (lf 2023647) (lf 1062954525352886292) (lf 2023647) (lf 2023647)))) (node (node (node (lf 4764803079) (lf 3359023) (lf 1044957720505810986) (lf 4764803079)) (node (lf 1315106069726666786) (lf 13087801408) (lf 8560054952304818077732) (lf 1315106069726666786)) (node (lf 63227757764691) (lf 100066027552796) (lf 63227757764691) (lf 63227757764691)) (node (lf 1941613) (lf 131955757547606) (lf 1941613) (lf 1941613))) (node (node (lf 1140973575) (lf 3408215) (lf 1062957277017636932) (lf 1140973575)) (node (lf 61026049777679) (lf 85771570872336) (lf 9002902928456405270596) (lf 61026049777679)) (node (lf 16577650887) (lf 15033761888) (lf 16577650887) (lf 16577650887)) (node (lf 16577896691) (lf 127558314950719) (lf 16577896691) (lf 16577896691))) (node (node (lf 1237015) (lf 107212852977692) (lf 1098993765584724050) (lf 1237015)) (node (lf 66524816023607) (lf 8855301925681393827856) (lf 66524816023607) (lf 66524816023607)) (node (lf 123709890928797) (lf 963886874261880876) (lf 123709890928797) (lf 123709890928797)) (node (lf 8389615731) (lf 1004411577950584844) (lf 8389615731) (lf 8389615731))) (node (node (lf 121506840682645) (lf 11275624492) (lf 747674507715854348) (lf 121506840682645)) (node (lf 12027664488512300269574) (lf 8264925054926368129048) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 16443580645) (lf 131953610063926) (lf 16443580645) (lf 16443580645)) (node (lf 17249050873) (lf 1004410480049553444) (lf 17249050873) (lf 17249050873))))) (node (node (node (node (lf 548869) (lf 3350935) (lf 1062972118612672548) (lf 548869)) (node (lf 1564833) (lf 1335340) (lf 8707745985290935238668) (lf 1564833)) (node (lf 50033081278475) (lf 136349643374616) (lf 50033081278475) (lf 50033081278475)) (node (lf 15638257831) (lf 8265069188806141919290) (lf 15638257831) (lf 15638257831))) (node (node (lf 1188963496369373188) (lf 3506491) (lf 1044940128856637490) (lf 1188963496369373188)) (node (lf 127005875364007) (lf 16644595832) (lf 8707908128071660404772) (lf 127005875364007)) (node (lf 8929206034056095482002) (lf 8043744272225569259548) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 7449960527) (lf 8265105228598277226574) (lf 7449960527) (lf 7449960527))) (node (node (lf 44531361882121) (lf 3195235) (lf 1062958376529264710) (lf 44531361882121)) (node (lf 1369129474180087824) (lf 1134999474738790416) (lf 8117513259410799607882) (lf 1369129474180087824)) (node (lf 1794139) (lf 1008901980485435436) (lf 1794139) (lf 1794139)) (node (lf 16712114419) (lf 882780300131205128) (lf 16712114419) (lf 16712114419))) (node (node (lf 84626873552489231146975240) (lf 1008895936393117712) (lf 6051162634893771505672) (lf 84626873552489231146975240)) (node (lf 1532061) (lf 9150539902853831098384) (lf 1532061) (lf 1532061)) (node (lf 53332555735073) (lf 8264961095818015064110) (lf 53332555735073) (lf 53332555735073)) (node (lf 114852675792889672658419804) (lf 860278798225293332) (lf 114852675792889672658419804) (lf 114852675792889672658419804)))) (node (node (node (lf 1335443) (lf 3375385) (lf 105014501179430) (lf 1335443)) (node (lf 6509830173) (lf 136347495268387) (lf 765693304271880212) (lf 6509830173)) (node (lf 44535523139655) (lf 9298167903037351002136) (lf 44535523139655) (lf 44535523139655)) (node (lf 136905372803301) (lf 8265096213702441074752) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 2885902347) (lf 3211591) (lf 122609640030264) (lf 2885902347)) (node (lf 1400875) (lf 1008926176385433690) (lf 8707908131370195288106) (lf 1400875)) (node (lf 14295916693) (lf 819750800967778350) (lf 14295916693) (lf 14295916693)) (node (lf 62129856946257) (lf 8855446078252865290324) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 5570453523) (lf 3457393) (lf 1062960569982378058) (lf 5570453523)) (node (lf 102816619585683) (lf 7084333429808762830864) (lf 102816619585683) (lf 102816619585683)) (node (lf 138003542139035) (lf 12482723884) (lf 138003542139035) (lf 138003542139035)) (node (lf 7986798647) (lf 1044940126038065160) (lf 7986798647) (lf 7986798647))) (node (node (lf 6107127819) (lf 864780748853870616) (lf 882780298319167496) (lf 6107127819)) (node (lf 1564847) (lf 8043483061248158040088) (lf 1564847) (lf 1564847)) (node (lf 106994141370981130044981282) (lf 119858445107246) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 974943) (lf 1004413777510744084) (lf 974943) (lf 974943)))) (node (node (node (lf 11074084997) (lf 3178789) (lf 882810541734133802) (lf 11074084997)) (node (lf 15101075617) (lf 13087719478) (lf 7748542319452104507412) (lf 15101075617)) (node (lf 1071978770998018190) (lf 981870486713892892) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 8255266891) (lf 119860592590926) (lf 8255266891) (lf 8255266891))) (node (node (lf 9887580933094851559428) (lf 3211601) (lf 1004413780731969604) (lf 9887580933094851559428)) (node (lf 59926403964965) (lf 7600743184681767469072) (lf 1044942872669356088) (lf 59926403964965)) (node (lf 134704470204565) (lf 12886278208) (lf 134704470204565) (lf 134704470204565)) (node (lf 140753663541480) (lf 9298240000213807661152) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 10182728842672787832836) (lf 3375485) (lf 134155384815696) (lf 10182728842672787832836)) (node (lf 31339772796967) (lf 102264245534736) (lf 31339772796967) (lf 31339772796967)) (node (lf 53332555767837) (lf 14227767340) (lf 53332555767837) (lf 53332555767837)) (node (lf 70926621122665) (lf 1004393985764278284) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 51129505521677) (lf 864776894858919964) (lf 8559955859918876213260) (lf 51129505521677)) (node (lf 1459212463387459588) (lf 927825091356885016) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 1876069) (lf 105565330604086) (lf 1876069) (lf 1876069)) (node (lf 9445859000902036996286) (lf 1098959680724262932) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 4765048839) (lf 3244337) (lf 1098983323848310826) (lf 4765048839)) (node (lf 11342749829) (lf 1116998271643877440) (lf 882795691481956388) (lf 11342749829)) (node (lf 102158438020456222141603906) (lf 8265006121918684200988) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 110016824881924623630630956) (lf 131956025983066) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 5301723143) (lf 3359067) (lf 1098986069003329604) (lf 5301723143)) (node (lf 131403384971407) (lf 8043483056850111528976) (lf 1062957271447371844) (lf 131403384971407)) (node (lf 15101255893) (lf 1080977171541786702) (lf 15101255893) (lf 15101255893)) (node (lf 16577880275) (lf 630578720997998600) (lf 16577880275) (lf 16577880275))) (node (node (lf 5838659603) (lf 734172510832263184) (lf 1044957723861254236) (lf 5838659603)) (node (lf 1405189058262908952) (lf 116557896908816) (lf 1405189058262908952) (lf 1405189058262908952)) (node (lf 1008927827197329564) (lf 1117009263874179116) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 8255266907) (lf 945832893937762316) (lf 8255266907) (lf 8255266907))) (node (node (lf 14832345237) (lf 107215269986368) (lf 765688907835981836) (lf 14832345237)) (node (lf 15503843527) (lf 7822239225953552613400) (lf 15503843527) (lf 15503843527)) (node (lf 15906676933) (lf 8265069186607118663734) (lf 15906676933) (lf 15906676933)) (node (lf 17249018097) (lf 909832139095752740) (lf 17249018097) (lf 17249018097))))) (node (node (node (node (lf 1106053) (lf 3227913) (lf 860280998456541222) (lf 1106053)) (node (lf 1564827) (lf 113262784528428) (lf 990868890010124300) (lf 1564827)) (node (lf 12175256455500754599946) (lf 8043708241229526974488) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16577781927) (lf 113262583201856) (lf 16577781927) (lf 16577781927))) (node (node (lf 10268778629) (lf 3408193) (lf 1098983324385181746) (lf 10268778629)) (node (lf 8486322021408760414342) (lf 963883583041880142) (lf 1062940778772758566) (lf 8486322021408760414342)) (node (lf 51132995624981) (lf 9298275991627431346204) (lf 51132995624981) (lf 51132995624981)) (node (lf 16175194347) (lf 9150566958536455831630) (lf 16175194347) (lf 16175194347))) (node (node (lf 88520417976457) (lf 3342691) (lf 1098987168514957382) (lf 88520417976457)) (node (lf 1466419) (lf 864770297587662864) (lf 1062970465587003472) (lf 1466419)) (node (lf 67626206978123) (lf 837769590141796396) (lf 67626206978123) (lf 67626206978123)) (node (lf 16980582645) (lf 1004411577682149384) (lf 16980582645) (lf 16980582645))) (node (node (lf 10330428900450345598984) (lf 1080943082922860560) (lf 6051198663690790535176) (lf 10330428900450345598984)) (node (lf 2072769) (lf 8855419019271705673744) (lf 2072769) (lf 2072769)) (node (lf 106390194929471084095471648) (lf 102266258800686) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 14020102025498824900700) (lf 860285395295158292) (lf 14020102025498824900700) (lf 14020102025498824900700)))) (node (node (node (lf 872488965) (lf 3522841) (lf 990896932522786854) (lf 872488965)) (node (lf 4362346513) (lf 138549404860460) (lf 9002776801278559600660) (lf 4362346513)) (node (lf 61028197556295) (lf 783718704608559132) (lf 61028197556295) (lf 61028197556295)) (node (lf 136904835899561) (lf 8855401031261475225664) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 10403029131) (lf 3342663) (lf 127558314950712) (lf 10403029131)) (node (lf 102816082649227) (lf 1080987066810892384) (lf 9002893911361545863218) (lf 102816082649227)) (node (lf 134704470319301) (lf 927837192024866862) (lf 134704470319301) (lf 134704470319301)) (node (lf 7584194665) (lf 9298239993616737894484) (lf 7584194665) (lf 7584194665))) (node (node (lf 14161191059) (lf 3277173) (lf 1099000918181838922) (lf 14161191059)) (node (lf 1466533) (lf 8855220860888101011472) (lf 1466533) (lf 1466533)) (node (lf 8191345281055680184474) (lf 1116994970222805036) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 16712130775) (lf 1062924286098661384) (lf 16712130775) (lf 16712130775))) (node (node (lf 12550643867) (lf 927848735823216664) (lf 7748515291257270468616) (lf 12550643867)) (node (lf 140750441922720) (lf 92369177640984) (lf 140750441922720) (lf 140750441922720)) (node (lf 1876163) (lf 8265069182209072152622) (lf 1876163) (lf 1876163)) (node (lf 2105583) (lf 945837291984273428) (lf 2105583) (lf 2105583)))) (node (node (node (lf 13221601413) (lf 3309861) (lf 1004411579963850794) (lf 13221601413)) (node (lf 352291) (lf 1080971125167358006) (lf 8117513229723985657876) (lf 352291)) (node (lf 62127843434513) (lf 1134992876326191132) (lf 62127843434513) (lf 62127843434513)) (node (lf 16846266603) (lf 138552290541646) (lf 16846266603) (lf 16846266603))) (node (node (lf 86321394720901) (lf 3342673) (lf 945863680263340100) (lf 86321394720901)) (node (lf 7315234829) (lf 9150269686876188377104) (lf 1062960569982206008) (lf 7315234829)) (node (lf 47834326425623) (lf 981890283158061120) (lf 47834326425623) (lf 47834326425623)) (node (lf 8255348851) (lf 122606687084582) (lf 8255348851) (lf 8255348851))) (node (node (lf 10268876947) (lf 3359103) (lf 1044950575089516626) (lf 10268876947)) (node (lf 93696104730989123407757334) (lf 9150422809263519252496) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 12839366271999406669852) (lf 16107044908) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 13872528070710259515448) (lf 1004400582834143244) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 10478164982626875818004) (lf 954870333855924252) (lf 6272631652368769122316) (lf 10478164982626875818004)) (node (lf 15369674949) (lf 1008889885857513496) (lf 15369674949) (lf 15369674949)) (node (lf 7047258149) (lf 8043645207327418089526) (lf 7047258149) (lf 7047258149)) (node (lf 8658067553) (lf 860280998322323492) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 11208302727) (lf 3277107) (lf 882803389875388466) (lf 11208302727)) (node (lf 30239724199943) (lf 14227767331) (lf 990882084149461028) (lf 30239724199943)) (node (lf 102158438020456222074355730) (lf 116558702215196) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 13429788193594314358828) (lf 136354475212896) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 11745239183) (lf 3539291) (lf 1004413780866187334) (lf 11745239183)) (node (lf 1071961176664227982) (lf 9297861653864642740240) (lf 8707854102468317904964) (lf 1071961176664227982)) (node (lf 16711950551) (lf 1080981569588297814) (lf 16711950551) (lf 16711950551)) (node (lf 16309182643) (lf 1004384089891045384) (lf 16309182643) (lf 16309182643))) (node (node (lf 12282175639) (lf 79169333854224) (lf 1098999268176199772) (lf 12282175639)) (node (lf 67623924949035) (lf 131951059927056) (lf 67623924949035) (lf 67623924949035)) (node (lf 1135030266232471708) (lf 1117010363385823276) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 16980599003) (lf 1004423672578670604) (lf 16980599003) (lf 16980599003))) (node (node (lf 270359) (lf 136352529449080) (lf 9002776796880513089548) (lf 270359)) (node (lf 15637995717) (lf 8855274908481676066840) (lf 15637995717) (lf 15637995717)) (node (lf 15369543845) (lf 8043744286519220420662) (lf 15369543845) (lf 15369543845)) (node (lf 17248952513) (lf 122606553006116) (lf 17248952513) (lf 17248952513))))) (node (node (node (node (lf 1597573) (lf 3244301) (lf 105014500982822) (lf 1597573)) (node (lf 1826967) (lf 123151745122339) (lf 8117513225325939146764) (lf 1826967)) (node (lf 129207314800843) (lf 8855392002071987912728) (lf 129207314800843) (lf 129207314800843)) (node (lf 66528037642341) (lf 123158187999296) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 11342585993) (lf 3547567) (lf 122608700391480) (lf 11342585993)) (node (lf 128104447402121) (lf 1080977171206242382) (lf 9002812842170206535722) (lf 128104447402121)) (node (lf 64327672045637) (lf 105564391079980) (lf 64327672045637) (lf 64327672045637)) (node (lf 16040943823) (lf 9150666037728258162766) (lf 16040943823) (lf 16040943823))) (node (node (lf 87970662170764) (lf 3260777) (lf 945866978798223434) (lf 87970662170764)) (node (lf 11289920813158002606098) (lf 963849490866208784) (lf 9003074085033454960744) (lf 11289920813158002606098)) (node (lf 50033349713947) (lf 954863182198259756) (lf 50033349713947) (lf 50033349713947)) (node (lf 16980549845) (lf 105012487913480) (lf 16980549845) (lf 16980549845))) (node (node (lf 10805780629) (lf 1135014318145765392) (lf 6272631650169745866760) (lf 10805780629)) (node (lf 1564735) (lf 9298167898639304491024) (lf 1564735) (lf 1564735)) (node (lf 1153045214564941984) (lf 105564793733166) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 139104664527069) (lf 882810540257738772) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 1409392645) (lf 3490077) (lf 1062954526560845862) (lf 1409392645)) (node (lf 10805813393) (lf 11678277678) (lf 990873288056438804) (lf 10805813393)) (node (lf 100949364644900102929432590) (lf 783712100156801052) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16175145129) (lf 8855446067257749012544) (lf 16175145129) (lf 16175145129))) (node (node (lf 13624270987) (lf 3260747) (lf 134148203995192) (lf 13624270987)) (node (lf 1053944579064422562) (lf 5756068777307456864272) (lf 9003001997752602951730) (lf 1053944579064422562)) (node (lf 16443482325) (lf 1116988376374771758) (lf 16443482325) (lf 16443482325)) (node (lf 7584161873) (lf 9150566962934502342742) (lf 7584161873) (lf 7584161873))) (node (node (lf 14161436819) (lf 3375481) (lf 122610311200848) (lf 14161436819)) (node (lf 16443138213) (lf 7084369458605781860368) (lf 16443138213) (lf 16443138213)) (node (lf 1810525) (lf 954868679756480556) (lf 1810525) (lf 1810525)) (node (lf 16577781975) (lf 1099000913752653832) (lf 16577781975) (lf 16577781975))) (node (node (lf 14698111115) (lf 1116999920173121560) (lf 8117513223126915891208) (lf 14698111115)) (node (lf 614467) (lf 11275534360) (lf 614467) (lf 614467)) (node (lf 1892547) (lf 8265123225404600696878) (lf 1892547) (lf 1892547)) (node (lf 2056431) (lf 1004423673115541524) (lf 2056431) (lf 2056431)))) (node (node (node (lf 1105927) (lf 3260711) (lf 990896932791222314) (lf 1105927)) (node (lf 1400995) (lf 927848738104918074) (lf 747687701855387684) (lf 1400995)) (node (lf 1513271052884099088) (lf 7600842270470639566876) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 16040943787) (lf 131955623329876) (lf 16040943787) (lf 16040943787))) (node (node (lf 85771571798154) (lf 3277139) (lf 1004423676336767044) (lf 85771571798154)) (node (lf 3154468879) (lf 6420169578360718196752) (lf 1062970465587003448) (lf 3154468879)) (node (lf 12618104422856248573974) (lf 1135012670488936512) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 7986896947) (lf 14965932095) (lf 7986896947) (lf 7986896947))) (node (node (lf 14295441557) (lf 3473791) (lf 1062964968028889170) (lf 14295441557)) (node (lf 1107989974220161174) (lf 7822284257551779889168) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 139103053766869) (lf 1008919572671741996) (lf 139103053766869) (lf 139103053766869)) (node (lf 16712114409) (lf 882782499154460684) (lf 16712114409) (lf 16712114409))) (node (node (lf 10537361557) (lf 1080971123422527516) (lf 8117306059743079727116) (lf 10537361557)) (node (lf 56630687948871) (lf 6715398552731947221016) (lf 56630687948871) (lf 56630687948871)) (node (lf 7852564549) (lf 113261912113206) (lf 7852564549) (lf 7852564549)) (node (lf 8658034753) (lf 105014366765092) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 11208417415) (lf 3424567) (lf 909832140035276850) (lf 11208417415)) (node (lf 10847144907794593103878) (lf 14362894422) (lf 8560172045895129923620) (lf 10847144907794593103878)) (node (lf 133605361361107) (lf 131951865233436) (lf 133605361361107) (lf 133605361361107)) (node (lf 1135039063399416036) (lf 138555109113976) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 11745222791) (lf 3375457) (lf 945864779774967878) (lf 11745222791)) (node (lf 7583686701) (lf 837761899331797008) (lf 1044943972181082182) (lf 7583686701)) (node (lf 1843413) (lf 1135039058768003184) (lf 1843413) (lf 1843413)) (node (lf 66528306159701) (lf 860278797419986952) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 12282159239) (lf 837748699420712976) (lf 1062977070374420584) (lf 12282159239)) (node (lf 11585104751532957843482) (lf 7896134284241535614992) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 778327) (lf 1117015860944044076) (lf 778327) (lf 778327)) (node (lf 16846250171) (lf 1062926485121916940) (lf 16846250171) (lf 16846250171))) (node (node (lf 778267) (lf 100066497314860) (lf 891789696731381772) (lf 778267)) (node (lf 15637995657) (lf 8265006119719660945432) (lf 15637995657) (lf 15637995657)) (node (lf 7986815079) (lf 9298239977124063477814) (lf 7986815079) (lf 7986815079)) (node (lf 3187075) (lf 990896932388569124) (lf 3187075) (lf 3187075)))))) (node (node (node (node (node (lf 90117) (lf 3293443) (lf 1044957720103157796) (lf 90117)) (node (lf 1319067) (lf 105564055535660) (lf 1062926485121597452) (lf 1319067)) (node (lf 127556637982856) (lf 119856968712216) (lf 127556637982856) (lf 127556637982856)) (node (lf 6912794663) (lf 113262180548666) (lf 6912794663) (lf 6912794663))) (node (node (lf 9739988966106397196292) (lf 3326265) (lf 1004418177570586674) (lf 9739988966106397196292)) (node (lf 100616656707719) (lf 16107462768) (lf 1062939679261327396) (lf 100616656707719)) (node (lf 8043744303020015894674) (lf 8043735265026314502172) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 1957999) (lf 9150539936938691559502) (lf 1957999) (lf 1957999))) (node (node (lf 1140973581) (lf 3514795) (lf 1044943978019749958) (lf 1140973581)) (node (lf 7583834157) (lf 1008898685172187152) (lf 9003002008747719229510) (lf 7583834157)) (node (lf 1843353) (lf 927837185984806956) (lf 1843353) (lf 1843353)) (node (lf 13724918087124272316500) (lf 105012487716872) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 18143619751945) (lf 10939924496) (lf 1099008059235991647) (lf 18143619751945)) (node (lf 1581243) (lf 9298086833846011674640) (lf 1581243) (lf 1581243)) (node (lf 1827023) (lf 6863008546213539004462) (lf 1827023) (lf 1827023)) (node (lf 70926889558109) (lf 860277698713649172) (lf 70926889558109) (lf 70926889558109)))) (node (node (node (lf 1204363) (lf 3277077) (lf 1004411579695415334) (lf 1204363)) (node (lf 2214830105) (lf 131952334995500) (lf 6272631656766815633428) (lf 2214830105)) (node (lf 1053962173196812426) (lf 8855419023669752184856) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 1621361844068098148) (lf 8043708263219759530048) (lf 1621361844068098148) (lf 1621361844068098148))) (node (node (lf 5033271307) (lf 3293509) (lf 12818448440) (lf 5033271307)) (node (lf 1044928033423917192) (lf 1080980471888609364) (lf 8707755008982864412714) (lf 1044928033423917192)) (node (lf 14832804051) (lf 131952670539820) (lf 14832804051) (lf 14832804051)) (node (lf 8855513644349823500462) (lf 8265123246295321624660) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 3422724115) (lf 3244397) (lf 1044946171204460618) (lf 3422724115)) (node (lf 12550824083) (lf 1134986279256424464) (lf 12550824083) (lf 12550824083)) (node (lf 121510733439179) (lf 1116992771199516716) (lf 121510733439179) (lf 121510733439179)) (node (lf 8121147479) (lf 990896930509520904) (lf 8121147479) (lf 8121147479))) (node (node (lf 3959660571) (lf 83567380365336) (lf 747672308692598792) (lf 3959660571)) (node (lf 1581247) (lf 6420169582758764707864) (lf 1581247) (lf 1581247)) (node (lf 942183) (lf 113261375242286) (lf 942183) (lf 942183)) (node (lf 1056863) (lf 1004411578487455764) (lf 1056863) (lf 1056863)))) (node (node (node (lf 4630814725) (lf 3473695) (lf 860285396771553322) (lf 4630814725)) (node (lf 15100813465) (lf 864791194952532022) (lf 9002893894868871446548) (lf 15100813465)) (node (lf 1071978770998051014) (lf 927827290380140572) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 7315742763) (lf 9298276011418640646208) (lf 7315742763) (lf 7315742763))) (node (node (lf 1155085) (lf 3490127) (lf 909834881834975295) (lf 1155085)) (node (lf 3020251149) (lf 6862873421732043227152) (lf 107757508788280) (lf 3020251149)) (node (lf 134705007206597) (lf 1116992774421282870) (lf 134705007206597) (lf 134705007206597)) (node (lf 1153054011731837160) (lf 9298167939321234718810) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 15944596496389) (lf 3539321) (lf 129749620613200) (lf 15944596496389)) (node (lf 16443023509) (lf 9150404794865009737744) (lf 16443023509) (lf 16443023509)) (node (lf 51133398294557) (lf 1116998268757737516) (lf 51133398294557) (lf 51133398294557)) (node (lf 66528440393833) (lf 738667311078342668) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 51129237069837) (lf 878301993364799516) (lf 6272559594774731063308) (lf 51129237069837)) (node (lf 1728707) (lf 837753097467297816) (lf 1728707) (lf 1728707)) (node (lf 1990851) (lf 7084387493895012302902) (lf 1990851) (lf 1990851)) (node (lf 2023615) (lf 1062930883168428052) (lf 2023615) (lf 2023615)))) (node (node (node (lf 2617368583) (lf 3408175) (lf 1062954526829281322) (lf 2617368583)) (node (lf 10773348923200854310916) (lf 1008911880586788928) (lf 8707628904894762926116) (lf 10773348923200854310916)) (node (lf 63228026200147) (lf 8855256896282189807644) (lf 63228026200147) (lf 63228026200147)) (node (lf 62129722712109) (lf 136353804124246) (lf 62129722712109) (lf 62129722712109))) (node (node (lf 3154255887) (lf 3424599) (lf 1062957271447494724) (lf 3154255887)) (node (lf 91277957943849737030778894) (lf 7600761199080276983824) (lf 8117477227315245695044) (lf 91277957943849737030778894)) (node (lf 14430036119) (lf 16107503728) (lf 14430036119) (lf 14430036119)) (node (lf 16846332147) (lf 127556167467103) (lf 16846332147) (lf 16846332147))) (node (node (lf 3691192343) (lf 13086588963) (lf 1099000918718709842) (lf 3691192343)) (node (lf 66524279136281) (lf 9150449830861283524624) (lf 66524279136281) (lf 66524279136281)) (node (lf 139103322218653) (lf 981901273039798316) (lf 139103322218653) (lf 139103322218653)) (node (lf 8389615723) (lf 909832137485139980) (lf 8389615723) (lf 8389615723))) (node (node (lf 10805813389) (lf 11274838060) (lf 7305658327697637818380) (lf 10805813389)) (node (lf 12027736546106338197510) (lf 8855220865286147522584) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 15638241477) (lf 136351656640566) (lf 15638241477) (lf 15638241477)) (node (lf 17249050865) (lf 891817740586237988) (lf 17249050865) (lf 17249050865))))) (node (node (node (node (lf 90119) (lf 3457287) (lf 1098983323445657636) (lf 90119)) (node (lf 1826977) (lf 548908) (lf 8117459182130410602508) (lf 1826977)) (node (lf 58829174300683) (lf 138548666662936) (lf 58829174300683) (lf 58829174300683)) (node (lf 16040911047) (lf 8855364999165921312826) (lf 16040911047) (lf 16040911047))) (node (node (lf 1188963496839159812) (lf 3522875) (lf 1044957721042681906) (lf 1188963496839159812)) (node (lf 6715398561535624495238) (lf 16912449571) (lf 9003074047650059616292) (lf 6715398561535624495238)) (node (lf 1744981) (lf 8855446047466539712540) (lf 1744981) (lf 1744981)) (node (lf 7449960495) (lf 9298122896727891165262) (lf 7449960495) (lf 7449960495))) (node (node (lf 5435957261) (lf 3228003) (lf 1062958370959122502) (lf 5435957261)) (node (lf 1369155862459154448) (lf 783705503087034384) (lf 9002956974950468698186) (lf 1369155862459154448)) (node (lf 51133398278219) (lf 1080959575597105196) (lf 51133398278219) (lf 51133398278219)) (node (lf 16980549875) (lf 1004410478170505224) (lf 16980549875) (lf 16980549875))) (node (node (lf 10330320810210796666888) (lf 1008913528579162128) (lf 6272523563778688778248) (lf 10330320810210796666888)) (node (lf 2072763) (lf 9298113855443775946768) (lf 2072763) (lf 2072763)) (node (lf 12987084341976450695248) (lf 8855256906177794457646) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 14020102025499227619436) (lf 1004393986301149204) (lf 14020102025499227619436) (lf 14020102025499227619436)))) (node (node (node (lf 1597587) (lf 3408153) (lf 122606687223846) (lf 1597587)) (node (lf 2214797329) (lf 136350381572140) (lf 8117333085738890510356) (lf 2214797329)) (node (lf 61028331806795) (lf 9150666008041444212760) (lf 61028331806795) (lf 61028331806795)) (node (lf 16175145189) (lf 8855392024062220468288) (lf 16175145189) (lf 16175145189))) (node (node (lf 5033385995) (lf 3227975) (lf 120959097602104) (lf 5033385995)) (node (lf 32438747504683) (lf 1080983770423492698) (lf 9003074050948594499626) (lf 32438747504683)) (node (lf 121510330785989) (lf 837765199477293102) (lf 121510330785989) (lf 121510330785989)) (node (lf 7584211053) (lf 9150593983432754987092) (lf 7584211053) (lf 7584211053))) (node (node (lf 10134659219) (lf 3482023) (lf 1062972121162809418) (lf 10134659219)) (node (lf 133603213631667) (lf 95667175669776) (lf 133603213631667) (lf 133603213631667)) (node (lf 138003407855819) (lf 954865381221548076) (lf 138003407855819) (lf 138003407855819)) (node (lf 7986667575) (lf 1044909887320743944) (lf 7986667575) (lf 7986667575))) (node (node (lf 6107389979) (lf 878307490654584856) (lf 74772159856648) (lf 6107389979)) (node (lf 1581121) (lf 8264843990133075312664) (lf 1581121) (lf 1581121)) (node (lf 1892581) (lf 123156980039726) (lf 1892581) (lf 1892581)) (node (lf 115457138689183988937637950) (lf 105013293219860) (lf 115457138689183988937637950) (lf 115457138689183988937637950)))) (node (node (node (lf 13221568645) (lf 3195173) (lf 882798991828877354) (lf 13221568645)) (node (lf 8265006124671490523280) (lf 927848737836482614) (lf 945837291111841812) (lf 8265006124671490523280)) (node (lf 8781650092016033906830) (lf 1008892084880769052) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 8255266859) (lf 123159127523406) (lf 8255266859) (lf 8255266859))) (node (node (lf 9887652990688889487364) (lf 3244369) (lf 107764957970500) (lf 9887652990688889487364)) (node (lf 59926403964941) (lf 7822104113566684741648) (lf 1062957271447273528) (lf 59926403964941)) (node (lf 9003002017000365523092) (lf 927847087629516864) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 140753663525096) (lf 9298276037806919712880) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 83418980732527781374738436) (lf 3391869) (lf 990907379560972370) (lf 83418980732527781374738436)) (node (lf 31339772796951) (lf 7600896307069098344464) (lf 31339772796951) (lf 31339772796951)) (node (lf 68725987057693) (lf 14362001452) (lf 68725987057693) (lf 68725987057693)) (node (lf 70926621122617) (lf 860280996711710732) (lf 70926621122617) (lf 70926621122617))) (node (node (lf 51129237020685) (lf 10940022812) (lf 8707529812508821061644) (lf 51129237020685)) (node (lf 1459221259480481796) (lf 954846689523761176) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 7315726437) (lf 7600923349557583544374) (lf 7315726437) (lf 7315726437)) (node (lf 2105473) (lf 1099000914557960212) (lf 2105473) (lf 2105473)))) (node (node (node (lf 79187223900077411688054791) (lf 3326257) (lf 1099000916034355242) (lf 79187223900077411688054791)) (node (lf 15369314469) (lf 1116999922857476160) (lf 891802890870915108) (lf 15369314469)) (node (lf 102157552558725185994768402) (lf 8855301932278463594524) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 13429734148749317144620) (lf 136354072559706) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 5301985295) (lf 3391835) (lf 1099000917779185732) (lf 5301985295)) (node (lf 855780147877691534) (lf 8264843985735028801552) (lf 1098986069003206724) (lf 855780147877691534)) (node (lf 1761493) (lf 1008922876038611028) (lf 1761493) (lf 1761493)) (node (lf 16577880243) (lf 1004379691844468744) (lf 16577880243) (lf 16577880243))) (node (node (lf 5838921751) (lf 878287698908119056) (lf 1062970471157170268) (lf 5838921751)) (node (lf 1405189058732695576) (lf 117657408552976) (lf 1405189058732695576) (lf 1405189058732695576)) (node (lf 9298167940976811344028) (lf 1135023662652096556) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 8255135803) (lf 1004418175020449804) (lf 8255135803) (lf 8255135803))) (node (node (lf 14832345229) (lf 1597608) (lf 8117333081340843999244) (lf 14832345229)) (node (lf 127008023109831) (lf 8855256894083166552088) (lf 127008023109831) (lf 127008023109831)) (node (lf 15906676901) (lf 8855364996966898057270) (lf 15906676901) (lf 15906676901)) (node (lf 17249018081) (lf 909817291058266148) (lf 17249018081) (lf 17249018081))))) (node (node (node (node (lf 1138821) (lf 3260681) (lf 1004396186532397094) (lf 1138821)) (node (lf 1826971) (lf 116559171977260) (lf 1044912086343876620) (lf 1826971)) (node (lf 12175328513094792527882) (lf 8265069170114444247064) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 15503777959) (lf 116561118134336) (lf 15503777959) (lf 15503777959))) (node (node (lf 11342520453) (lf 3440961) (lf 1098976173398679602) (lf 11342520453)) (node (lf 8486322024707295297670) (lf 981897981551394894) (lf 1044926379995037734) (lf 8486322024707295297670)) (node (lf 64327135158341) (lf 95668786282540) (lf 64327135158341) (lf 64327135158341)) (node (lf 16175194343) (lf 8855446074954330406990) (lf 16175194343) (lf 16175194343))) (node (node (lf 720655664502898824) (lf 3178857) (lf 1099000917913403462) (lf 720655664502898824)) (node (lf 63225610002451) (lf 9664036880) (lf 1062977062656868432) (lf 63225610002451)) (node (lf 51133398212635) (lf 864791188308672556) (lf 51133398212635) (lf 51133398212635)) (node (lf 16712114405) (lf 909832137216704520) (lf 16712114405) (lf 16712114405))) (node (node (lf 84122774184073) (lf 1080971122617221136) (lf 7231790284410349322248) (lf 84122774184073)) (node (lf 16980123805) (lf 9298140877041540218896) (lf 16980123805) (lf 16980123805)) (node (lf 12987084341976450596896) (lf 7600896323561772761134) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 16980599021) (lf 1004400583371014164) (lf 16980599021) (lf 16980599021)))) (node (node (node (lf 1409359877) (lf 3375389) (lf 1004423674323501094) (lf 1409359877)) (node (lf 6509830161) (lf 138551552344108) (lf 9002812830075578630164) (lf 6509830161)) (node (lf 43435743043599) (lf 864783497901375516) (lf 43435743043599) (lf 43435743043599)) (node (lf 15638241449) (lf 9298122889031309770816) (lf 15638241449) (lf 15638241449))) (node (node (lf 11476770955) (lf 3162443) (lf 129755190755384) (lf 11476770955)) (node (lf 129205167055019) (lf 1080987068958376032) (lf 9002902918560800620594) (lf 129205167055019)) (node (lf 117112149942421) (lf 954858789789138990) (lf 117112149942421) (lf 117112149942421)) (node (lf 70926084186193) (lf 9298276022413756923988) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 14161207443) (lf 3309941) (lf 115461539381328) (lf 14161207443)) (node (lf 1466517) (lf 9150368766067990708240) (lf 1466517) (lf 1466517)) (node (lf 9224371956933029675162) (lf 1135009369000722476) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16712130743) (lf 1062972116733624328) (lf 16712130743) (lf 16712130743))) (node (node (lf 14698127515) (lf 981891931351760920) (lf 9002893888271801679880) (lf 14698127515)) (node (lf 1597507) (lf 783718704340123672) (lf 1597507) (lf 1597507)) (node (lf 1876131) (lf 9298086850338686091310) (lf 1876131) (lf 1876131)) (node (lf 2105567) (lf 1004418175557320724) (lf 2105567) (lf 2105567)))) (node (node (node (lf 11074183301) (lf 3326245) (lf 909832139498405930) (lf 11074183301)) (node (lf 417827) (lf 1116999922186387510) (lf 9002956945263654748180) (lf 417827)) (node (lf 62128917192721) (lf 6715398554930970476572) (lf 62128917192721) (lf 62128917192721)) (node (lf 15906726091) (lf 117661971955796) (lf 15906726091) (lf 15906726091))) (node (node (lf 702640716170477700) (lf 3162451) (lf 1004418178778546244) (lf 702640716170477700)) (node (lf 59926403915789) (lf 9297843639466133225488) (lf 127550328799288) (lf 59926403915789)) (node (lf 12618104422856248672326) (lf 1008911880922333248) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 7852679251) (lf 122608700391487) (lf 7852679251) (lf 7852679251))) (node (node (lf 10537312403) (lf 3383707) (lf 1044950569250971730) (lf 10537312403)) (node (lf 100617327796375) (lf 9297996761853464100880) (lf 100617327796375) (lf 100617327796375)) (node (lf 123709890978005) (lf 16643981356) (lf 123709890978005) (lf 123709890978005)) (node (lf 13872528070710259417144) (lf 105012756152332) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 10478164982626875817996) (lf 963877533110681628) (lf 738667308461096972) (lf 10478164982626875817996)) (node (lf 14295801989) (lf 1080947480969183256) (lf 14295801989) (lf 14295801989)) (node (lf 7852630117) (lf 8265006136212335362102) (lf 7852630117) (lf 7852630117)) (node (lf 8658067521) (lf 1004396186398179364) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 13355786375) (lf 3309875) (lf 1004410480989077554) (lf 13355786375)) (node (lf 56628540203047) (lf 14228414548) (lf 1044925280483213348) (lf 56628540203047)) (node (lf 120410953392339) (lf 117658213859356) (lf 120410953392339) (lf 120410953392339)) (node (lf 139104396091627) (lf 138553498501216) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 13892722831) (lf 3244381) (lf 108864469598278) (lf 13892722831)) (node (lf 8781505959233624260750) (lf 92368640770064) (lf 9003002007648207601732) (lf 8781505959233624260750)) (node (lf 15101255833) (lf 1080983768611553370) (lf 15101255833) (lf 15101255833)) (node (lf 9224480056519836713138) (lf 860277697908342792) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 14429659287) (lf 107212047745040) (lf 1099000919389798492) (lf 14429659287)) (node (lf 67623924949019) (lf 136349106503696) (lf 67623924949019) (lf 67623924949019)) (node (lf 1826911) (lf 1008926169741606956) (lf 1826911) (lf 1826911)) (node (lf 16846315739) (lf 1044940126306500620) (lf 16846315739) (lf 16846315739))) (node (node (lf 778273) (lf 95668450738220) (lf 8560090967907697573900) (lf 778273)) (node (lf 13356277897) (lf 9150422813661565763608) (lf 13356277897) (lf 13356277897)) (node (lf 9003074085041038983332) (lf 8265123229802647207990) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 17248821441) (lf 945860936114782244) (lf 17248821441) (lf 17248821441))))) (node (node (node (node (lf 1138823) (lf 3293453) (lf 122606687027238) (lf 1138823)) (node (lf 1564815) (lf 123156241842220) (lf 8560280119092047478796) (lf 1564815)) (node (lf 120410416439435) (lf 8043744270026546003992) (lf 120410416439435) (lf 120410416439435)) (node (lf 13282196226605860044900) (lf 131954281152576) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 11342651529) (lf 3178821) (lf 108864469516344) (lf 11342651529)) (node (lf 128104447385737) (lf 1135020368882270286) (lf 1044928579018096682) (lf 128104447385737)) (node (lf 51132995510293) (lf 1376300) (lf 51132995510293) (lf 51132995510293)) (node (lf 16040943791) (lf 9298239990318203011150) (lf 16040943791) (lf 16040943791))) (node (node (lf 87970662170760) (lf 3309929) (lf 1004418179181199434) (lf 87970662170760)) (node (lf 11289920815357025861650) (lf 981863889644126224) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 67626072629275) (lf 963870381587218476) (lf 67626072629275) (lf 67626072629275)) (node (lf 16443547861) (lf 122604673957896) (lf 16443547861) (lf 16443547861))) (node (node (lf 10268876937) (lf 878287699444989976) (lf 738665109437841416) (lf 10268876937)) (node (lf 532543) (lf 9150666003643397701648) (lf 532543) (lf 532543)) (node (lf 843877) (lf 7896071250339426730030) (lf 843877) (lf 843877)) (node (lf 16980549869) (lf 882786897200971796) (lf 16980549869) (lf 16980549869)))) (node (node (node (lf 2483134469) (lf 3522845) (lf 1062972118746890278) (lf 2483134469)) (node (lf 12953329821) (lf 13087653934) (lf 1062930883168108564) (lf 12953329821)) (node (lf 131405532717255) (lf 819740897712635932) (lf 131405532717255) (lf 131405532717255)) (node (lf 16712016041) (lf 9150593972437638709312) (lf 16712016041) (lf 16712016041))) (node (node (lf 11476885643) (lf 3293515) (lf 134155384815672) (lf 11476885643)) (node (lf 1053937981793255562) (lf 756688309945827344) (lf 8707908135768241799218) (lf 1053937981793255562)) (node (lf 14832803989) (lf 1135002774884286510) (lf 14832803989) (lf 14832803989)) (node (lf 111225898279995991999184976) (lf 9298140915524447191126) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 7748434236364146507923) (lf 3408249) (lf 127556167467088) (lf 7748434236364146507923)) (node (lf 16443138197) (lf 100065222246416) (lf 16443138197) (lf 16443138197)) (node (lf 53332555817045) (lf 963875879145439276) (lf 53332555817045) (lf 53332555817045)) (node (lf 16577781943) (lf 860268902083624972) (lf 16577781943) (lf 16577781943))) (node (node (lf 14698373275) (lf 89620667007004) (lf 9002956938666584981512) (lf 14698373275)) (node (lf 680003) (lf 1080956279747117080) (lf 680003) (lf 680003)) (node (lf 1892515) (lf 8855446057362144362542) (lf 1892515) (lf 1892515)) (node (lf 2056415) (lf 1044940126843371540) (lf 2056415) (lf 2056415)))) (node (node (node (lf 1006706695) (lf 3309863) (lf 1004423674591936554) (lf 1006706695)) (node (lf 1466531) (lf 981891933633462330) (lf 8707610890496253411364) (lf 1466531)) (node (lf 12396716473473078771728) (lf 8264925057125391384604) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 16846250155) (lf 138552693194836) (lf 16846250155) (lf 16846250155))) (node (node (lf 85771370446980) (lf 3293523) (lf 1044942878508122180) (lf 85771370446980)) (node (lf 3154436111) (lf 6715317483540607893520) (lf 1098999263142838328) (lf 3154436111)) (node (lf 14430134471) (lf 13825802318) (lf 14430134471) (lf 14430134471)) (node (lf 8255332435) (lf 122609640030271) (lf 8255332435) (lf 8255332435))) (node (node (lf 10537312389) (lf 3506559) (lf 1062972121699680338) (lf 10537312389)) (node (lf 1107989974220062870) (lf 7896071233846752313360) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 121510733455517) (lf 1080977167783411756) (lf 121510733455517) (lf 121510733455517)) (node (lf 17249018089) (lf 1004410478438940684) (lf 17249018089) (lf 17249018089))) (node (node (lf 10537361549) (lf 1116999920441557020) (lf 8560027917512914272268) (lf 10537361549)) (node (lf 47834057990151) (lf 6862972505321892069400) (lf 47834057990151) (lf 47834057990151)) (node (lf 7852564517) (lf 117659958689846) (lf 7852564517) (lf 7852564517)) (node (lf 8657969249) (lf 122606552809508) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 13355901063) (lf 3506487) (lf 1004413779524010034) (lf 13355901063)) (node (lf 10847144912192639614982) (lf 14631067738) (lf 8707745998485074772004) (lf 10847144912192639614982)) (node (lf 120410819158163) (lf 136349911810076) (lf 120410819158163) (lf 120410819158163)) (node (lf 131957302051044) (lf 7896161339924160348238) (lf 131957302051044) (lf 131957302051044))) (node (node (lf 13892706439) (lf 3408225) (lf 1004418178912763974) (lf 13892706439)) (node (lf 4362461201) (lf 864783497096069136) (lf 1062958370958999622) (lf 4362461201)) (node (lf 2040021) (lf 819750793317302316) (lf 2040021) (lf 2040021)) (node (lf 68727597867109) (lf 1004393985495842824) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 14429642887) (lf 837748700024881168) (lf 1099005865245966440) (lf 14429642887)) (node (lf 12550824107) (lf 8043708236831480463376) (lf 12550824107) (lf 12550824107)) (node (lf 778319) (lf 1135030259721961516) (lf 778319) (lf 778319)) (node (lf 16846119099) (lf 1062972117002059788) (lf 16846119099) (lf 16846119099))) (node (node (lf 188431) (lf 100060054863916) (lf 909804095509299212) (lf 188431)) (node (lf 1908933) (lf 8855301930079440338968) (lf 1908933) (lf 1908933)) (node (lf 7047274567) (lf 105565599039546) (lf 7047274567) (lf 7047274567)) (node (lf 3195139) (lf 990882084351082532) (lf 3195139) (lf 3195139)))))) (node (node (node (node (node (lf 155653) (lf 3318163) (lf 1062954526426628132) (lf 155653)) (node (lf 1319063) (lf 107215269134380) (lf 1098955282677432332) (lf 1319063)) (node (lf 1663051) (lf 123155503644696) (lf 1663051) (lf 1663051)) (node (lf 16040927463) (lf 117660227125306) (lf 16040927463) (lf 16040927463))) (node (node (lf 9739988966106397196292) (lf 3359035) (lf 990896933328093234) (lf 9739988966106397196292)) (node (lf 127005875314855) (lf 16107724912) (lf 8117513238520078680100) (lf 127005875314855)) (node (lf 8929188018558074372242) (lf 8855392004271011168284) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 7584211023) (lf 9298113889528636407886) (lf 7584211023) (lf 7584211023))) (node (node (lf 18143082815497) (lf 3539297) (lf 1044943972181205062) (lf 18143082815497)) (node (lf 7583670289) (lf 1080956279210246160) (lf 9003074066341757288518) (lf 7583670289)) (node (lf 2039961) (lf 954858784151683116) (lf 2039961) (lf 2039961)) (node (lf 13724936101522781798484) (lf 122604673761288) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 31338296188949) (lf 13087408144) (lf 1099008066416705644) (lf 31338296188949)) (node (lf 12953542813) (lf 8265096187314162008080) (lf 12953542813) (lf 12953542813)) (node (lf 1843297) (lf 7084369475098456277038) (lf 1843297) (lf 1843297)) (node (lf 70926889492573) (lf 738671709124853780) (lf 70926889492573) (lf 70926889492573)))) (node (node (node (lf 1335435) (lf 3293461) (lf 909832139229970470) (lf 1335435)) (node (lf 2214830097) (lf 131948912074796) (lf 8707601874500905631764) (lf 2214830097)) (node (lf 8634058124478159274122) (lf 9298140881439586730008) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 136905372803303) (lf 8265069192104676802624) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 2885804043) (lf 3342661) (lf 14965932088) (lf 2885804043)) (node (lf 127554691580040) (lf 981902379597906006) (lf 1044928579018293290) (lf 127554691580040)) (node (lf 14295916741) (lf 136350717116460) (lf 14295916741) (lf 14295916741)) (node (lf 1974385) (lf 8855419056655101018196) (lf 1974385) (lf 1974385))) (node (node (lf 5570207763) (lf 3342701) (lf 1044957722653294666) (lf 5570207763)) (node (lf 16308986035) (lf 6715398548333900709904) (lf 16308986035) (lf 16308986035)) (node (lf 121510733439131) (lf 1135007169977434156) (lf 121510733439131) (lf 121510733439131)) (node (lf 8121147447) (lf 990866691188293640) (lf 8121147447) (lf 8121147447))) (node (node (lf 6107144219) (lf 107212584615960) (lf 8707628889501600137224) (lf 6107144219)) (node (lf 1564859) (lf 7084252369413516525592) (lf 1564859) (lf 1564859)) (node (lf 942187) (lf 116559910174766) (lf 942187) (lf 942187)) (node (lf 1007735) (lf 909832138022010900) (lf 1007735) (lf 1007735)))) (node (node (node (lf 9463472261) (lf 3490079) (lf 105014769418282) (lf 9463472261)) (node (lf 12953329809) (lf 878307492667850806) (lf 7748524305053594992660) (lf 12953329809)) (node (lf 999912930287337614) (lf 954848888547016732) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 7449960523) (lf 116562057658446) (lf 7449960523) (lf 7449960523))) (node (node (lf 24740957921293) (lf 3539279) (lf 909834889686761540) (lf 24740957921293)) (node (lf 7315234859) (lf 7084234350616960499728) (lf 945863679390810168) (lf 7315234859)) (node (lf 121510330671253) (lf 864793394311331898) (lf 121510330671253) (lf 121510330671253)) (node (lf 132507124990184) (lf 9150666044325327929434) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 46731190542357) (lf 3187075) (lf 129757338239056) (lf 46731190542357)) (node (lf 134152365310100) (lf 9297978747454954586128) (lf 134152365310100) (lf 134152365310100)) (node (lf 68725718605853) (lf 1135012667535654956) (lf 68725718605853) (lf 68725718605853)) (node (lf 66528440393785) (lf 1004392886252634124) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 18143888187405) (lf 878304192388087836) (lf 666609714423037964) (lf 18143888187405)) (node (lf 1613893) (lf 864774695634173976) (lf 1613893) (lf 1613893)) (node (lf 1990819) (lf 102266795671606) (lf 1990819) (lf 1990819)) (node (lf 1958111) (lf 1062972117538930708) (lf 1958111) (lf 1958111)))) (node (node (node (lf 4764852231) (lf 3178801) (lf 1062942977796333610) (lf 4764852231)) (node (lf 1315106069256880132) (lf 1080969474624847936) (lf 9002776810074652622884) (lf 1315106069256880132)) (node (lf 63228026216531) (lf 105563585773596) (lf 63228026216531) (lf 63228026216531)) (node (lf 68727060930605) (lf 138552827412566) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 5301739535) (lf 3490135) (lf 1062972120760156228) (lf 5301739535)) (node (lf 96218744414351) (lf 7822122127965194256400) (lf 9002920942854914785348) (lf 96218744414351)) (node (lf 135804116164807) (lf 16644374648) (lf 135804116164807) (lf 135804116164807)) (node (lf 16443662547) (lf 129755190755423) (lf 16443662547) (lf 16443662547))) (node (node (lf 5838675991) (lf 1597475) (lf 1044956072647655516) (lf 5838675991)) (node (lf 66524816023577) (lf 9298023783451228373008) (lf 66524816023577) (lf 66524816023577)) (node (lf 139103053717661) (lf 1008922871206674476) (lf 139103053717661) (lf 139103053717661)) (node (lf 8389615707) (lf 909804096918732812) (lf 8389615707) (lf 8389615707))) (node (node (lf 10537312397) (lf 13087604780) (lf 765688906225369100) (lf 10537312397)) (node (lf 12027736550504384708614) (lf 9150368770466037219352) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 15638241445) (lf 138550679928886) (lf 15638241445) (lf 15638241445)) (node (lf 17249050849) (lf 891802892548751396) (lf 17249050849) (lf 17249050849))))) (node (node (node (node (lf 155655) (lf 3178761) (lf 1098968476817285156) (lf 155655)) (node (lf 1269911) (lf 1597484) (lf 8707754992490189996044) (lf 1269911)) (node (lf 58829979607051) (lf 7822347312344609701912) (lf 58829979607051) (lf 58829979607051)) (node (lf 16040911015) (lf 8855446063959214129210) (lf 16040911015) (lf 16040911015))) (node (node (lf 11342520455) (lf 3350935) (lf 1062954527366152242) (lf 11342520455)) (node (lf 8486322024707362447522) (lf 16913031292) (lf 9002812839971183280166) (lf 8486322024707362447522)) (node (lf 51132995625029) (lf 9150593952646429409308) (lf 51132995625029) (lf 51132995625029)) (node (lf 7449927727) (lf 8265123242996786741326) (lf 7449927727) (lf 7449927727))) (node (node (lf 5435957257) (lf 3260771) (lf 1062972120894373958) (lf 5435957257)) (node (lf 1369155863667130384) (lf 819734300642869264) (lf 9003002010946742485066) (lf 1369155863667130384)) (node (lf 67626206978131) (lf 1116988373152940076) (lf 67626206978131) (lf 67626206978131)) (node (lf 16443662549) (lf 891817738707189768) (lf 16443662549) (lf 16443662549))) (node (node (lf 10330428900450345598996) (lf 1080943082922598416) (lf 630578718380752904) (lf 10330428900450345598996)) (node (lf 16980074653) (lf 8855401004873196158992) (lf 16980074653) (lf 16980074653)) (node (lf 12986944728738600452128) (lf 9150404811357684154414) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 14020102025499227619420) (lf 860280997248581652) (lf 14020102025499227619420) (lf 14020102025499227619420)))) (node (node (node (lf 7158066364012550996100) (lf 3424537) (lf 945860936248999974) (lf 7158066364012550996100)) (node (lf 4362346521) (lf 136347495456812) (lf 8560054943508725055508) (lf 4362346521)) (node (lf 61028331806791) (lf 9298239960631389061144) (lf 61028331806791) (lf 61028331806791)) (node (lf 132506789388457) (lf 9298113881832055013440) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 5033517067) (lf 3260743) (lf 122610311200824) (lf 5033517067)) (node (lf 90068884478223274941366282) (lf 1117012567442522202) (lf 990889780730855474) (lf 90068884478223274941366282)) (node (lf 134705007206611) (lf 864786797241565230) (lf 134705007206611) (lf 134705007206611)) (node (lf 7584211049) (lf 9298167936022699835476) (lf 7584211049) (lf 7584211049))) (node (node (lf 10403094675) (lf 3178869) (lf 1098989372571549770) (lf 10403094675)) (node (lf 133603213598867) (lf 7895990169053459496976) (lf 133603213598867) (lf 133603213598867)) (node (lf 120410684874907) (lf 1008908577555300396) (lf 120410684874907) (lf 120410684874907)) (node (lf 16712130803) (lf 1044957718224109576) (lf 16712130803) (lf 16712130803))) (node (node (lf 10537361555) (lf 10939990040) (lf 1044909887320424456) (lf 10537361555)) (node (lf 11806492703664705568800) (lf 8855139800492854706200) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 1925349) (lf 131953073193006) (lf 1925349) (lf 1925349)) (node (lf 2105595) (lf 122605479264276) (lf 2105595) (lf 2105595)))) (node (node (node (lf 10000375941) (lf 3227941) (lf 1004410480452206634) (lf 10000375941)) (node (lf 303139) (lf 963877534855512118) (lf 1044916484390387732) (lf 303139)) (node (lf 62128917192783) (lf 1080949679992438812) (lf 62128917192783) (lf 62128917192783)) (node (lf 7181262891) (lf 131955220676686) (lf 7181262891) (lf 7181262891))) (node (node (lf 9887652997285959254020) (lf 3260753) (lf 122608700489796) (lf 9887652997285959254020)) (node (lf 3020201997) (lf 8264825971336519286800) (lf 1098986069003108408) (lf 3020201997)) (node (lf 1761367) (lf 954868685393788992) (lf 1761367) (lf 1761367)) (node (lf 1990771) (lf 122605479125012) (lf 1990771) (lf 1990771))) (node (node (lf 10182981044251920580612) (lf 3416479) (lf 990907373118521426) (lf 10182981044251920580612)) (node (lf 31339772698647) (lf 8264979093723850162192) (lf 31339772698647) (lf 31339772698647)) (node (lf 68725718556701) (lf 14630469676) (lf 68725718556701) (lf 68725718556701)) (node (lf 66528306077753) (lf 1004396184787566604) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 10477894764999764770828) (lf 13087506460) (lf 9002677717688710758412) (lf 10477894764999764770828)) (node (lf 11953940565910645915652) (lf 963853888912719896) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 7852597349) (lf 7822284278442500816950) (lf 7852597349) (lf 7852597349)) (node (lf 8658067577) (lf 860278799299035172) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 9597689991) (lf 3162419) (lf 105015306289202) (lf 9597689991)) (node (lf 1026913085091496068) (lf 13825761358) (lf 909817289648832548) (lf 1026913085091496068)) (node (lf 102158438002440724053245970) (lf 9298023790048298139676) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 13429788193594314407980) (lf 138553095848026) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 9731956875) (lf 3440987) (lf 909835989198389318) (lf 9731956875)) (node (lf 1071961176664260774) (lf 8855139796094808195088) (lf 8117513256112264724548) (lf 1071961176664260774)) (node (lf 16711868629) (lf 1080980470076670036) (lf 16711868629) (lf 16711868629)) (node (lf 16846315731) (lf 860268901815189512) (lf 16846315731) (lf 16846315731))) (node (node (lf 10268893331) (lf 107213659176976) (lf 1062970465587028060) (lf 10268893331)) (node (lf 1531963) (lf 119856431841296) (lf 1531963) (lf 1531963)) (node (lf 1135030266232520860) (lf 981902372551442476) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 16980599027) (lf 990896930777956364) (lf 16980599027) (lf 16980599027))) (node (node (lf 8117288054694580748428) (lf 131952670957680) (lf 8560054939110678544396) (lf 8117288054694580748428)) (node (lf 8486466157489704943750) (lf 9150404799263056248856) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16443547845) (lf 8265096208204882935862) (lf 16443547845) (lf 16443547845)) (node (lf 17249018049) (lf 1004413778584485924) (lf 17249018049) (lf 17249018049))))) (node (node (node (node (lf 1204357) (lf 3293449) (lf 860285396503117862) (lf 1204357)) (node (lf 1237135) (lf 116561319460908) (lf 1062926485121794060) (lf 1237135)) (node (lf 12175328519691862294538) (lf 8855364980474223640600) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 1908841) (lf 117660629778496) (lf 1908841) (lf 1908841))) (node (node (lf 92919001391241) (lf 3506497) (lf 1099000916571226162) (lf 92919001391241)) (node (lf 92919941079177) (lf 1008919577168183374) (lf 9003074048749571244070) (lf 92919941079177)) (node (lf 46734814781461) (lf 100066832859180) (lf 46734814781461) (lf 46734814781461)) (node (lf 16175194319) (lf 9150593980134220103758) (lf 16175194319) (lf 16175194319))) (node (node (lf 720655664502898824) (lf 3211625) (lf 111063492853834) (lf 720655664502898824)) (node (lf 63225878437907) (lf 927820693310373904) (lf 1099008059235991632) (lf 63225878437907)) (node (lf 67626206978075) (lf 12214255660) (lf 67626206978075) (lf 67626206978075)) (node (lf 16712114389) (lf 909801897895477256) (lf 16712114389) (lf 16712114389))) (node (node (lf 10268893333) (lf 1116999919636250640) (lf 7748299118475156291592) (lf 10268893333)) (node (lf 2072733) (lf 8855446040869469945872) (lf 2072733) (lf 2072733)) (node (lf 17248821469) (lf 8264979110216524578862) (lf 17248821469) (lf 17248821469)) (node (lf 141304224719085) (lf 105013293023252) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 2483101701) (lf 3391773) (lf 1044940128051331110) (lf 2483101701)) (node (lf 6510092321) (lf 878304193596047406) (lf 882786895388934164) (lf 6510092321)) (node (lf 100949364644900102929465414) (lf 11275567132) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16712081641) (lf 8265123235300205346880) (lf 16712081641) (lf 16712081641))) (node (node (lf 13624254603) (lf 3195211) (lf 129749620613176) (lf 13624254603)) (node (lf 129204361715851) (lf 1135030264486920288) (lf 9002920932959310135346) (lf 129204361715851)) (node (lf 134704470319253) (lf 1008901985317683246) (lf 134704470319253) (lf 134704470319253)) (node (lf 7584194641) (lf 8265123247394833252438) (lf 7584194641) (lf 7584194641))) (node (node (lf 12013756563) (lf 3342709) (lf 122609640030288) (lf 12013756563)) (node (lf 2007219) (lf 9297942718657935556624) (lf 2007219) (lf 2007219)) (node (lf 9224371956933029609626) (lf 12885426220) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 16577880279) (lf 1098983321566609416) (lf 16577880279) (lf 16577880279))) (node (node (lf 12550627475) (lf 1080953530968047640) (lf 1044909887320621064) (lf 12550627475)) (node (lf 565315) (lf 819747501359153176) (lf 565315) (lf 565315)) (node (lf 1925351) (lf 8265096203806836424750) (lf 1925351) (lf 1925351)) (node (lf 2105535) (lf 990896931314827284) (lf 2105535) (lf 2105535)))) (node (node (node (lf 13221666949) (lf 3162407) (lf 105014769614890) (lf 13221666949)) (node (lf 1351843) (lf 12483584058) (lf 9003001981259928535060) (lf 1351843)) (node (lf 1513271053890756686) (lf 7084333436405832597532) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 15906726059) (lf 119860995244116) (lf 15906726059) (lf 15906726059))) (node (node (lf 702640716170477700) (lf 3195219) (lf 990899682979577924) (lf 702640716170477700)) (node (lf 1433647) (lf 756690508969115664) (lf 129749620490296) (lf 1433647)) (node (lf 12617996332616565440534) (lf 1080969474960392256) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 7852679219) (lf 107764958093380) (lf 7852679219) (lf 7852679219))) (node (node (lf 10537345173) (lf 3408255) (lf 1044957723190165586) (lf 10537345173)) (node (lf 855784546461073558) (lf 105562780467216) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 139103322218715) (lf 16912449580) (lf 139103322218715) (lf 139103322218715)) (node (lf 16712130793) (lf 122604942196748) (lf 16712130793) (lf 16712130793))) (node (node (lf 10478164982626875768844) (lf 981891931620196380) (lf 7231862344203410636812) (lf 10478164982626875768844)) (node (lf 1026937276495052932) (lf 1116976278525018136) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 7315693637) (lf 8855301946572114755638) (lf 7315693637) (lf 7315693637)) (node (lf 8658034801) (lf 860285396368900132) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 11208351879) (lf 3326259) (lf 891817741525762098) (lf 11208351879)) (node (lf 10846928735012479320070) (lf 14228676692) (lf 1062939679261130788) (lf 10846928735012479320070)) (node (lf 133605092925651) (lf 119857237147676) (lf 133605092925651) (lf 133605092925651)) (node (lf 139104396091621) (lf 136355548954736) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 11745222795) (lf 3277149) (lf 122608834707526) (lf 11745222795)) (node (lf 4362461229) (lf 783718703803252752) (lf 8707908145663846449220) (lf 4362461229)) (node (lf 2040023) (lf 1080987067146436704) (lf 2040023) (lf 2040023)) (node (lf 2007157) (lf 738665112055087112) (lf 2007157) (lf 2007157))) (node (node (lf 12282159251) (lf 878297594512916496) (lf 1062977068226936936) (lf 12282159251)) (node (lf 11584834533905444192282) (lf 138548129792016) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 794719) (lf 1117012562409111596) (lf 794719) (lf 794719)) (node (lf 16846315707) (lf 1044912086343999500) (lf 16846315707) (lf 16846315707))) (node (node (lf 221207) (lf 107214061027372) (lf 9002812825677532119052) (lf 221207)) (node (lf 1908935) (lf 105563317338136) (lf 1908935) (lf 1908935)) (node (lf 1892455) (lf 8855446061760190873654) (lf 1892455) (lf 1892455)) (node (lf 9482761497348356702400) (lf 945846088077295652) (lf 9482761497348356702400) (lf 9482761497348356702400))))) (node (node (node (node (lf 1204359) (lf 3326221) (lf 882810541465698342) (lf 1204359)) (node (lf 1826959) (lf 123151745310764) (lf 8707854071681992327180) (lf 1826959)) (node (lf 1053962173398212802) (lf 8265105198911463276568) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 13282196226605860044900) (lf 136352327729216) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 6198790635083801870468) (lf 3195205) (lf 122608834625592) (lf 6198790635083801870468)) (node (lf 92919873962120) (lf 1008922871206674467) (lf 1062942977796014122) (lf 92919873962120)) (node (lf 64327672045589) (lf 113260972589100) (lf 64327672045589) (lf 64327672045589)) (node (lf 16040911055) (lf 8043744303011894837332) (lf 16040911055) (lf 16040911055))) (node (node (lf 87970662154376) (lf 3342697) (lf 990902975072010314) (lf 87970662154376)) (node (lf 12550856883) (lf 1008885487811002384) (lf 12550856883) (lf 12550856883)) (node (lf 104576584825608357357961242) (lf 981884780365135916) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 9298276040563618513108) (lf 945860934235734024) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 720660063086346376) (lf 107213659242520) (lf 738665111048454152) (lf 720660063086346376)) (node (lf 516155) (lf 9298239956233342550032) (lf 516155) (lf 516155)) (node (lf 876645) (lf 8265006131814288850990) (lf 876645) (lf 876645)) (node (lf 16980549853) (lf 1004410478975811604) (lf 16980549853) (lf 16980549853)))) (node (node (node (lf 4630618117) (lf 3359007) (lf 1098983323579875366) (lf 4630618117)) (node (lf 15100813469) (lf 981891932828155950) (lf 1098959680723943444) (lf 15100813469)) (node (lf 113813078204559) (lf 837755296490553372) (lf 113813078204559) (lf 113813078204559)) (node (lf 9150666052579048063144) (lf 9298167925027583557696) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 13624369291) (lf 3359055) (lf 891820491177246788) (lf 13624369291)) (node (lf 1053944578863022218) (lf 684626311150501904) (lf 9003056040948131495986) (lf 1053944578863022218)) (node (lf 16443416773) (lf 864791195288076342) (lf 16443416773) (lf 16443416773)) (node (lf 132507192107241) (lf 8855446079352376918102) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1220629) (lf 3424633) (lf 127558314950736) (lf 1220629)) (node (lf 1351829) (lf 7600878292670588829712) (lf 1351829) (lf 1351829)) (node (lf 68725987057755) (lf 981890277923356716) (lf 68725987057755) (lf 68725987057755)) (node (lf 16577650871) (lf 666609717040283660) (lf 16577650871) (lf 16577650871))) (node (node (lf 1286173) (lf 107212853051420) (lf 8707908112678497615880) (lf 1286173)) (node (lf 1614019) (lf 1116985076766146584) (lf 1614019) (lf 1614019)) (node (lf 1990891) (lf 9298167915131978907694) (lf 1990891) (lf 1990891)) (node (lf 2056383) (lf 1044916484390510612) (lf 2056383) (lf 2056383)))) (node (node (node (lf 1543577607) (lf 3162411) (lf 1044940128319766570) (lf 1543577607)) (node (lf 1351717) (lf 1135014320964337722) (lf 765702100364902436) (lf 1351717)) (node (lf 1728595) (lf 8855220867485170778140) (lf 1728595) (lf 1728595)) (node (lf 15772246187) (lf 119861129461846) (lf 15772246187) (lf 15772246187))) (node (node (lf 85771571798148) (lf 3391829) (lf 1044942872669577284) (lf 85771571798148)) (node (lf 7449468943) (lf 6862891436130552741904) (lf 1062977062656868408) (lf 7449468943)) (node (lf 16577650899) (lf 14228455508) (lf 16577650899) (lf 16577650899)) (node (lf 8255332403) (lf 122610311200831) (lf 8255332403) (lf 8255332403))) (node (node (lf 14295474325) (lf 3539327) (lf 1098993765584617535) (lf 14295474325)) (node (lf 9076653868811560468630) (lf 8043645186436697161744) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 139103053766813) (lf 1117005965339246636) (lf 139103053766813) (lf 139103053766813)) (node (lf 1153058410315284712) (lf 891817738975625228) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 88521223348365) (lf 1135014318951071772) (lf 8707601870102859120652) (lf 88521223348365)) (node (lf 56630687883271) (lf 7084333434206809341976) (lf 56630687883271) (lf 56630687883271)) (node (lf 6778560549) (lf 119858981978166) (lf 6778560549) (lf 6778560549)) (node (lf 8657969217) (lf 882810541331480612) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 13356032135) (lf 3522871) (lf 105015306485810) (lf 13356032135)) (node (lf 100617059377319) (lf 14631329882) (lf 8707755005684329529380) (lf 100617059377319)) (node (lf 133605361377491) (lf 138548935098396) (lf 133605361377491) (lf 133605361377491)) (node (lf 138554573168874) (lf 8043735292514105196622) (lf 138554573168874) (lf 138554573168874))) (node (node (lf 13892968591) (lf 3440993) (lf 990900782491205702) (lf 13892968591)) (node (lf 7583834159) (lf 11275468816) (lf 1098987168514834502) (lf 7583834159)) (node (lf 1745049) (lf 837765192095219756) (lf 1745049) (lf 1745049)) (node (lf 68727597867093) (lf 860280996443275272) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 14429905047) (lf 878304191582781456) (lf 1099005860212703327) (lf 14429905047)) (node (lf 12550758555) (lf 8265069165716397735952) (lf 12550758555) (lf 12550758555)) (node (lf 1843423) (lf 1117024657037197356) (lf 1843423) (lf 1843423)) (node (lf 2072701) (lf 1098983321835044876) (lf 2072701) (lf 2072701))) (node (node (lf 516119) (lf 107214597963820) (lf 76971183112204) (lf 516119)) (node (lf 1613961) (lf 9298023787849274884120) (lf 1613961) (lf 1613961)) (node (lf 7047274535) (lf 8265006138411358617658) (lf 7047274535) (lf 7047274535)) (node (lf 3219847) (lf 1004423674189283364) (lf 3219847) (lf 3219847)))))) (node (node (node (node (node (lf 286725) (lf 3326211) (lf 1062939679261450276) (lf 286725)) (node (lf 1319055) (lf 360483) (lf 8560172032700990390284) (lf 1319055)) (node (lf 58829979639883) (lf 131951596797976) (lf 58829979639883) (lf 58829979639883)) (node (lf 16577798375) (lf 123157785346106) (lf 16577798375) (lf 16577798375))) (node (node (lf 1188959098322862084) (lf 3391803) (lf 1004423675128807474) (lf 1188959098322862084)) (node (lf 100617059360903) (lf 16644333688) (lf 8707854084876131860516) (lf 100617059360903)) (node (lf 8929206032956583854226) (lf 9150539909450900865052) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 7584210991) (lf 8043744299713359953998) (lf 7584210991) (lf 7584210991))) (node (node (lf 1140957193) (lf 3162467) (lf 1044957722384859206) (lf 1140957193)) (node (lf 7583834129) (lf 1116985076229275664) (lf 1098989367538090058) (lf 7583834129)) (node (lf 1117015867253227672) (lf 963865983540641836) (lf 1117015867253227672) (lf 1117015867253227672)) (node (lf 139104933028083) (lf 882810539452432392) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 31337759285257) (lf 927831143100301328) (lf 5460866824533992112136) (lf 31337759285257)) (node (lf 16980123835) (lf 8855391997673941401616) (lf 16980123835) (lf 16980123835)) (node (lf 70925010313297) (lf 7822239238048180518958) (lf 70925010313297) (lf 70925010313297)) (node (lf 68727329366109) (lf 1004392886789505044) (lf 68727329366109) (lf 68727329366109)))) (node (node (node (lf 1597579) (lf 3326229) (lf 1004413778718703654) (lf 1597579)) (node (lf 4362346525) (lf 131954482479148) (lf 8707610881700160389140) (lf 4362346525)) (node (lf 1695823) (lf 8855446045267516456984) (lf 1695823) (lf 1695823)) (node (lf 16175145191) (lf 8855365002464456196160) (lf 16175145191) (lf 16175145191))) (node (node (lf 5033287691) (lf 3162439) (lf 115461539381304) (lf 5033287691)) (node (lf 127554691563656) (lf 1080981571400237142) (lf 1062942977796210730) (lf 127554691563656)) (node (lf 16443416787) (lf 138549740404780) (lf 16443416787) (lf 16443416787)) (node (lf 62129856946281) (lf 9298140914424935563348) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 3422740499) (lf 3285391) (lf 1062960575552520266) (lf 3422740499)) (node (lf 16308920467) (lf 6862972500923845558288) (lf 16308920467) (lf 16308920467)) (node (lf 121510733373595) (lf 864793387331960876) (lf 121510733373595) (lf 121510733373595)) (node (lf 7986798679) (lf 1004423672310235144) (lf 7986798679) (lf 7986798679))) (node (node (lf 3959644171) (lf 878301993096364056) (lf 9002812823478508863496) (lf 3959644171)) (node (lf 1564855) (lf 85772107743256) (lf 1564855) (lf 1564855)) (node (lf 876579) (lf 117659421818926) (lf 876579) (lf 876579)) (node (lf 1007711) (lf 909808494965243924) (lf 1007711) (lf 1007711)))) (node (node (node (lf 10000343173) (lf 3522847) (lf 122606955462698) (lf 10000343173)) (node (lf 15100813457) (lf 12215148598) (lf 8707754996888236507156) (lf 15100813457)) (node (lf 1071978770998050958) (lf 963856087935975452) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 7449960491) (lf 117661569302606) (lf 7449960491) (lf 7449960491))) (node (node (lf 80999653353768227677749252) (lf 3178833) (lf 909834883244310596) (lf 80999653353768227677749252)) (node (lf 24741897609229) (lf 83572547584016) (lf 990899676335603768) (lf 24741897609229)) (node (lf 134705007206549) (lf 1080966176425508922) (lf 134705007206549) (lf 134705007206549)) (node (lf 140753663541484) (lf 9150666047623862812768) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 46730922074117) (lf 3219847) (lf 134148203872319) (lf 46730922074117)) (node (lf 1499191) (lf 7084387473004291375120) (lf 1499191) (lf 1499191)) (node (lf 68725987057749) (lf 13825065004) (lf 68725987057749) (lf 68725987057749)) (node (lf 66528440295481) (lf 860278797688422412) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 51129505521685) (lf 864776894657355804) (lf 8117234002149041668108) (lf 51129505521685)) (node (lf 1459221260487139394) (lf 10200907800) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 8929278100447367282850) (lf 8855274924974350483510) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 1958079) (lf 1098983322371915796) (lf 1958079) (lf 1958079)))) (node (node (node (lf 4764917767) (lf 3211569) (lf 1062972119015325738) (lf 4764917767)) (node (lf 10773348923200854310916) (lf 1080971125838446656) (lf 9002812838871671652388) (lf 10773348923200854310916)) (node (lf 50033618214931) (lf 7600923335263932383260) (lf 50033618214931) (lf 50033618214931)) (node (lf 13429788193594314408036) (lf 123159932829786) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 5301723147) (lf 3539287) (lf 1098986074036666436) (lf 5301723147)) (node (lf 131403384971431) (lf 7895909104260166680592) (lf 1044942872669454404) (lf 131403384971431)) (node (lf 9076798001593970114710) (lf 16912810108) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16443662515) (lf 860264503768612872) (lf 16443662515) (lf 16443662515))) (node (node (lf 3691175955) (lf 878285499884830736) (lf 1044956066809110620) (lf 3691175955)) (node (lf 1405158271937331224) (lf 113259361976336) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 1135030266232520916) (lf 1080980466318344236) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 8389615675) (lf 1004413776973873164) (lf 8389615675) (lf 8389615675))) (node (node (lf 121506572181645) (lf 105564391891008) (lf 7305676342096147333132) (lf 121506572181645)) (node (lf 14430101703) (lf 9297942723055982067736) (lf 14430101703) (lf 14430101703)) (node (lf 16443613413) (lf 7822347328837284118582) (lf 16443613413) (lf 16443613413)) (node (lf 17249050817) (lf 1004411579561197604) (lf 17249050817) (lf 17249050817))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3211529) (lf 1099000915631702052) (lf 77978150488493595035746308)) (node (lf 1269903) (lf 113260637044780) (lf 8117477196528920117260) (lf 1269903)) (node (lf 12175328519692063694914) (lf 7896134288639582126104) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 16577781959) (lf 9150666026733141884986) (lf 16577781959) (lf 16577781959))) (node (node (lf 9731907717) (lf 3375425) (lf 1062972119552196658) (lf 9731907717)) (node (lf 8486285992611741450374) (lf 954876376337989667) (lf 91264834273318) (lf 8486285992611741450374)) (node (lf 64327672045651) (lf 9150666010240467468316) (lf 64327672045651) (lf 64327672045651)) (node (lf 7449731119) (lf 8855419053356566134862) (lf 7449731119) (lf 7449731119))) (node (node (lf 79724190736521) (lf 3309923) (lf 1098987173548294214) (lf 79724190736521)) (node (lf 1369155863667114000) (lf 837748699420786704) (lf 1098993765584617552) (lf 1369155863667114000)) (node (lf 51133398278171) (lf 1135002771930857516) (lf 51133398278171) (lf 51133398278171)) (node (lf 139104933028069) (lf 891787499385962504) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 10330428896601853558792) (lf 1080953530431176720) (lf 8707493781512778776584) (lf 10330428896601853558792)) (node (lf 1581213) (lf 8265123208911926280208) (lf 1581213) (lf 1581213)) (node (lf 12987084341976450695200) (lf 9297978763947629002798) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 14020102025499227553884) (lf 1004396185324437524) (lf 14020102025499227553884) (lf 14020102025499227553884)))) (node (node (node (lf 1089541) (lf 3490073) (lf 1004418176765280294) (lf 1089541)) (node (lf 6509830169) (lf 136352529055788) (lf 8707628896098669903892) (lf 6509830169)) (node (lf 44535523106831) (lf 92369446076444) (lf 44535523106831) (lf 44535523106831)) (node (lf 16712016101) (lf 8043744292016778559552) (lf 16712016101) (lf 16712016101))) (node (node (lf 9597722763) (lf 3293511) (lf 127556167467064) (lf 9597722763)) (node (lf 90068884532266470469812234) (lf 1135026965952036954) (lf 1098976173398360114) (lf 90068884532266470469812234)) (node (lf 121510330785941) (lf 11678318638) (lf 121510330785941) (lf 121510330785941)) (node (lf 62129722695761) (lf 9150666041026793046100) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 12013707411) (lf 3195253) (lf 1098989367538212938) (lf 12013707411)) (node (lf 8929061901273685835922) (lf 8264925050528321617936) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 9224371956933029675210) (lf 1080966172666970156) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 16712130791) (lf 1062954524547579912) (lf 16712130791) (lf 16712130791))) (node (node (lf 10537361547) (lf 13087473688) (lf 1062924286098341896) (lf 10537361547)) (node (lf 17248559265) (lf 9297861658262689251352) (lf 17248559265) (lf 17248559265)) (node (lf 1990885) (lf 136351119769646) (lf 1990885) (lf 1990885)) (node (lf 2105591) (lf 945860935041040404) (lf 2105591) (lf 2105591)))) (node (node (node (lf 11074117765) (lf 3260709) (lf 891817740988891178) (lf 11074117765)) (node (lf 319523) (lf 1080963977066709046) (lf 1062930883168305172) (lf 319523)) (node (lf 53331750412305) (lf 1116978477548273692) (lf 53331750412305) (lf 53331750412305)) (node (lf 16040960235) (lf 136353267253326) (lf 16040960235) (lf 16040960235))) (node (node (lf 86321394720907) (lf 3293521) (lf 945863686705791044) (lf 86321394720907)) (node (lf 7315234853) (lf 8855121781696298680336) (lf 1062958370958917688) (lf 7315234853)) (node (lf 65426781003847) (lf 963875884648546368) (lf 65426781003847) (lf 65426781003847)) (node (lf 7986913395) (lf 105014367084580) (lf 7986913395) (lf 7986913395))) (node (node (lf 10182981046450943836164) (lf 3539325) (lf 1004423677276291154) (lf 10182981046450943836164)) (node (lf 93696104730989123407855638) (lf 8855274904083629555728) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 12839492374438441861204) (lf 15033172012) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 13872528070710259515496) (lf 860285394758287372) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 85837127537679366701088780) (lf 927848736091652124) (lf 6125057699778824273932) (lf 85837127537679366701088780)) (node (lf 11953940565910645915652) (lf 981868287690637336) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 7047258181) (lf 7896071254737473241142) (lf 7047258181) (lf 7047258181)) (node (lf 8658067569) (lf 1004393987374891044) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 10134560903) (lf 3195187) (lf 882810542271004722) (lf 10134560903)) (node (lf 1368103) (lf 13826023502) (lf 90165322645540) (lf 1368103)) (node (lf 102158438020455122562727954) (lf 113260167282716) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 13429788191944845590572) (lf 131956428636256) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 9731956871) (lf 3490139) (lf 909835982755938374) (lf 9731956871)) (node (lf 1071961176664260750) (lf 9150287701274697891856) (lf 9002956971651933814852) (lf 1071961176664260750)) (node (lf 1843415) (lf 1117009267095699540) (lf 1843415) (lf 1843415)) (node (lf 16846315699) (lf 666607518017028104) (lf 16846315699) (lf 16846315699))) (node (node (lf 10268893319) (lf 89619861700624) (lf 1062972122370768988) (lf 10268893319)) (node (lf 32439015923739) (lf 123154966773776) (lf 32439015923739) (lf 32439015923739)) (node (lf 1135028616763703452) (lf 1008923970718318636) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 16980599019) (lf 990868890211549196) (lf 16980599019) (lf 16980599019))) (node (node (lf 270363) (lf 131954482937968) (lf 8707628891700623392780) (lf 270363)) (node (lf 1630405) (lf 7084387477402337886232) (lf 1630405) (lf 1630405)) (node (lf 16443547813) (lf 9150539923744552026166) (lf 16443547813) (lf 16443547813)) (node (lf 17248952545) (lf 105014366961700) (lf 17248952545) (lf 17248952545))))) (node (node (node (node (lf 1335429) (lf 3326217) (lf 1004400584578973734) (lf 1335429)) (node (lf 1564823) (lf 117660831105068) (lf 1098955282677628940) (lf 1564823)) (node (lf 99740291233317385788735498) (lf 8265096191712208519192) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 66528037642343) (lf 119859653066816) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 10268844169) (lf 3522881) (lf 107764957872184) (lf 10268844169)) (node (lf 128104447402149) (lf 1008919579315667022) (lf 801734197529428010) (lf 128104447402149)) (node (lf 64327135158293) (lf 102265856147500) (lf 64327135158293) (lf 64327135158293)) (node (lf 16175194287) (lf 9298167932724164952142) (lf 16175194287) (lf 16175194287))) (node (node (lf 79724123619464) (lf 3228009) (lf 122609103142986) (lf 79724123619464)) (node (lf 11289920815357227327522) (lf 954842291477250064) (lf 9003002015344788996178) (lf 11289920815357227327522)) (node (lf 67626072694859) (lf 927841584031383596) (lf 67626072694859) (lf 67626072694859)) (node (lf 16980549861) (lf 1004413776705437704) (lf 16980549861) (lf 16980549861))) (node (node (lf 88520954912905) (lf 1134996725959720976) (lf 9002677715489687502856) (lf 88520954912905)) (node (lf 138551351525532) (lf 9150593946049359642640) (lf 138551351525532) (lf 138551351525532)) (node (lf 17248821409) (lf 8855274920576303972398) (lf 17248821409) (lf 17248821409)) (node (lf 17249050861) (lf 122605479067668) (lf 17249050861) (lf 17249050861)))) (node (node (node (lf 4630585349) (lf 3440925) (lf 1044957720237375526) (lf 4630585349)) (node (lf 10805813401) (lf 878307492130979886) (lf 945837291111645204) (lf 10805813401)) (node (lf 100949364644900102929465358) (lf 1080956280015552540) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 136905372803241) (lf 8855419045659984740416) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 11476787339) (lf 3244363) (lf 134153237332024) (lf 11476787339)) (node (lf 837765199679471754) (lf 1117024662070427760) (lf 1098976173398556722) (lf 837765199679471754)) (node (lf 14832804037) (lf 1080959579355742254) (lf 14832804037) (lf 14832804037)) (node (lf 8657969257) (lf 8855419057754612645974) (lf 8657969257) (lf 8657969257))) (node (node (lf 14161240211) (lf 3252619) (lf 120959097602128) (lf 14161240211)) (node (lf 12013838485) (lf 6863008529720864587792) (lf 12013838485) (lf 12013838485)) (node (lf 9224371956382669815962) (lf 927847081589604396) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 16577880247) (lf 1098953083654496264) (lf 16577880247) (lf 16577880247))) (node (node (lf 14698111123) (lf 1080971123154092056) (lf 1062924286098538504) (lf 14698111123)) (node (lf 581699) (lf 864783497632940056) (lf 581699) (lf 581699)) (node (lf 1990887) (lf 8855401021365870575662) (lf 1990887) (lf 1990887)) (node (lf 2056439) (lf 990873288258060308) (lf 2056439) (lf 2056439)))) (node (node (node (lf 13221798021) (lf 3211559) (lf 1004418177033715754) (lf 13221798021)) (node (lf 1368227) (lf 13087752250) (lf 8707908119275567382548) (lf 1368227)) (node (lf 1513262256791076880) (lf 95667980976156) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 16040943819) (lf 123159530176596) (lf 16040943819) (lf 16040943819))) (node (node (lf 79174300680324) (lf 3227987) (lf 990899676537126980) (lf 79174300680324)) (node (lf 3154468903) (lf 702640709660016656) (lf 1098993765584617528) (lf 3154468903)) (node (lf 12618104422856248672278) (lf 1116998271979421760) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 7986896979) (lf 122608834625599) (lf 7986896979) (lf 7986896979))) (node (node (lf 10268876933) (lf 3441023) (lf 1062964973599031378) (lf 10268876933)) (node (lf 1107989974220161190) (lf 7600923328666862616592) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 123709890977949) (lf 954876376337989676) (lf 123709890977949) (lf 123709890977949)) (node (lf 17249018101) (lf 882810539720867852) (lf 17249018101) (lf 17249018101))) (node (node (lf 86322065875085) (lf 1008913529384468508) (lf 738667310071709708) (lf 86322065875085)) (node (lf 1630279) (lf 1134990677302935576) (lf 1630279) (lf 1630279)) (node (lf 7315693605) (lf 9298023804341949300790) (lf 7315693605) (lf 7315693605)) (node (lf 8658034785) (lf 1004400584444756004) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 13355835527) (lf 3359031) (lf 1004411580500721714) (lf 13355835527)) (node (lf 10847144912193109418018) (lf 14362632278) (lf 1098968476816965668) (lf 10847144912193109418018)) (node (lf 118211795902611) (lf 123155772080156) (lf 118211795902611) (lf 118211795902611)) (node (lf 1135039063399416036) (lf 138554572243056) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 13892706443) (lf 3318163) (lf 945864786217418822) (lf 13892706443)) (node (lf 3154485265) (lf 819747500822282256) (lf 9003074065242245660740) (lf 3154485265)) (node (lf 1761433) (lf 1117024660258488432) (lf 1761433) (lf 1761433)) (node (lf 68727597867123) (lf 1004392885984198664) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 14429642899) (lf 878301992559493136) (lf 1062977062656868447) (lf 14429642899)) (node (lf 11585104751532957909018) (lf 7822347307946563190800) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 778331) (lf 1080987063388209196) (lf 778331) (lf 778331)) (node (lf 16846250203) (lf 1044957718492545036) (lf 16846250203) (lf 16846250203))) (node (node (lf 516123) (lf 100059182366755) (lf 882782497342423052) (lf 516123)) (node (lf 1630345) (lf 7822284261949826400280) (lf 1630345) (lf 1630345)) (node (lf 7449944167) (lf 9150666024534118629430) (lf 7449944167) (lf 7449944167)) (node (lf 3162371) (lf 1004418176631062564) (lf 3162371) (lf 3162371))))) (node (node (node (node (lf 1335431) (lf 3178773) (lf 1004410480183771174) (lf 1335431)) (node (lf 8191210140627507527822) (lf 123158389325868) (lf 8707908114877520871436) (lf 8191210140627507527822)) (node (lf 981897982089117834) (lf 8855401009271242670104) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 1621357445551800420) (lf 138551351017536) (lf 1621357445551800420) (lf 1621357445551800420))) (node (node (lf 1138699) (lf 3227973) (lf 111063492804664) (lf 1138699)) (node (lf 127554691580068) (lf 1008922875703066708) (lf 1098971775351849002) (lf 127554691580068)) (node (lf 64327135043605) (lf 116559507521580) (lf 64327135043605) (lf 64327135043605)) (node (lf 16040911023) (lf 8265105231896812109908) (lf 16040911023) (lf 16040911023))) (node (node (lf 1204243) (lf 3178861) (lf 1004423676739420234) (lf 1204243)) (node (lf 12282388627) (lf 1080943082922672144) (lf 12282388627) (lf 12282388627)) (node (lf 104576584825608357357895706) (lf 1008906378532012076) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 2023543) (lf 945830694914506760) (lf 2023543) (lf 2023543))) (node (node (lf 1269787) (lf 83565836787736) (lf 8560027915313891016712) (lf 1269787)) (node (lf 516151) (lf 9298275985030361579536) (lf 516151) (lf 516151)) (node (lf 942181) (lf 8855301942174068244526) (lf 942181) (lf 942181)) (node (lf 16980484317) (lf 891817739512496148) (lf 16980484317) (lf 16980484317)))) (node (node (node (lf 2483200005) (lf 3408159) (lf 1098969576328912934) (lf 2483200005)) (node (lf 10805780625) (lf 1008913530592428078) (lf 7748515297854340235284) (lf 10805780625)) (node (lf 131405532717199) (lf 864776894657429532) (lf 131405532717199) (lf 131405532717199)) (node (lf 1925227) (lf 9150666030031676768320) (lf 1925227) (lf 1925227))) (node (node (lf 13624500363) (lf 3440975) (lf 891820484734795844) (lf 13624500363)) (node (lf 8633913991695749628042) (lf 6420151563962208682000) (lf 9003074055346641010738) (lf 8633913991695749628042)) (node (lf 14295802005) (lf 12215189558) (lf 14295802005) (lf 14295802005)) (node (lf 141303419347177) (lf 8855446081551400173658) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 15944596496403) (lf 3449251) (lf 129749620490303) (lf 15944596496403)) (node (lf 2007205) (lf 8264961079325340647440) (lf 2007205) (lf 2007205)) (node (lf 53332555816989) (lf 1008911876090232876) (lf 53332555816989) (lf 53332555816989)) (node (lf 9150697582724241866934) (lf 1004384090159480844) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 15944730714125) (lf 783715955829489692) (lf 6051198665889813790732) (lf 15944730714125)) (node (lf 1630403) (lf 783709901133545496) (lf 1630403) (lf 1630403)) (node (lf 1925315) (lf 9150666020136072118318) (lf 1925315) (lf 1925315)) (node (lf 2023663) (lf 1044957719029415956) (lf 2023663) (lf 2023663)))) (node (node (node (lf 2617319431) (lf 3195179) (lf 1044928579018416170) (lf 2617319431)) (node (lf 1315075282931302404) (lf 12886237248) (lf 765702101975515172) (lf 1315075282931302404)) (node (lf 50033618231379) (lf 7084369465202851627036) (lf 50033618231379) (lf 50033618231379)) (node (lf 9224444023324234301610) (lf 123159664394326) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 1171471) (lf 3359063) (lf 1044957722250641476) (lf 1171471)) (node (lf 25841409253391) (lf 7084252365015470014480) (lf 1099008059235991608) (lf 25841409253391)) (node (lf 14430134423) (lf 14631108698) (lf 14430134423) (lf 14430134423)) (node (lf 7718199347) (lf 120959097626716) (lf 7718199347) (lf 7718199347))) (node (node (lf 7822122132367603810436) (lf 107212047671312) (lf 1098993770618060882) (lf 7822122132367603810436)) (node (lf 35737953558553) (lf 8265006115321614434320) (lf 35737953558553) (lf 35737953558553)) (node (lf 139103322218709) (lf 1135020364117164076) (lf 139103322218709) (lf 139103322218709)) (node (lf 2056315) (lf 891789698409218060) (lf 2056315) (lf 2056315))) (node (node (lf 10805813397) (lf 11274649635) (lf 9002749775282748817420) (lf 10805813397)) (node (lf 12027736550504854511682) (lf 95667712540696) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 15906709733) (lf 123157516910646) (lf 15906709733) (lf 15906709733)) (node (lf 8657838145) (lf 882795693293994020) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 1122313) (lf 3211577) (lf 122607492530226) (lf 1122313)) (node (lf 96218610196615) (lf 15033720928) (lf 990882084149657636) (lf 96218610196615)) (node (lf 120410953375891) (lf 7896134290838605381660) (lf 120410953375891) (lf 120410953375891)) (node (lf 138554371817700) (lf 8265096221399022469198) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 1187857) (lf 3473761) (lf 990900776048754758) (lf 1187857)) (node (lf 7583686673) (lf 927833891879370768) (lf 8117513257211776352326) (lf 7583686673)) (node (lf 16711852185) (lf 864786790262095916) (lf 16711852185) (lf 16711852185)) (node (lf 112434676557187077582389332) (lf 860285394489851912) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 7896026202252887867526) (lf 864780748316999696) (lf 1099005867393450088) (lf 7896026202252887867526)) (node (lf 16845856939) (lf 8855364976076177129488) (lf 16845856939) (lf 16845856939)) (node (lf 1827035) (lf 1135039055815114796) (lf 1827035) (lf 1827035)) (node (lf 68727732084829) (lf 1098955282677751820) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 778263) (lf 102265520603180) (lf 990868890009927692) (lf 778263)) (node (lf 15637979273) (lf 113259898847256) (lf 15637979273) (lf 15637979273)) (node (lf 7449927751) (lf 8855301948771138011194) (lf 7449927751) (lf 7449927751)) (node (lf 3227907) (lf 1044940127917113380) (lf 3227907) (lf 3227907)))))))
set_option maxRecDepth 524288 in
private def p37831 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1b229f0c31927c2053aa3bc11b28eb01d414748358aea163c47d894d106a0e740d1936503a6037c0618112a8e70634a38c8fd105b24fc41642ef85160a4430682ee907f20fc100546f80820f32a36d3f1079951ae092942ca8d321ec472c90311c921e649f8878a8cf1a5c3615465847e046aa31c70328c30f344518932a8bf048ca16545d904a24caa2dc6110c121d72a2cc5e907a9515e33986750b8d515603e861307d9514e07c80f500590f361da83cca8a316e4010828ea89f15d43ef858ea89b50e4360544b875203c49ab544984aa0124a0a94478b560372a22c2550c124f540088290a887089c0d181d083e31f5c2bc943d08be23a44758953129a23e4470858f03e2135aa20c7d70a9250d4a1fc229120a074441dc899107550f60d5876b08be1472a1dc23f0339164e2ba8592a8731a4c34885c6a86f23f449ec93f127950d62ba82290a92163a5dad435176e0d845da543586ca0d8c65e499d933a0d944f454339c5638c422f8e36a863182431e53ef8be24fba979d25525e6125498b542f8f5e1edc3d0542d876a01040a693f10799330e6618bbca8573f2c8b1849521d550a663d85491ce1509e3f193ab2822171aa12c3c10cba171aa11c203041a0672a10c04900e20272661ccd706be330aa0fc20b04320672a0ec05707a9506e0988486a8335044a0a54178b0215f4283541580e20a42a09c57f0b021202a08c6110c1a1f2218cc2530631503e11b819c890b0f0c0988484a7571f8c9d5540d87861212a05c5fb00c2188404492eb9236205647b8814a5c34b84972842925d5502612b86090519501e32e80bf05790bc61d482f0a80b173c310540385da500634f869b0b8d0f261da83c8855f094405082ae87631fcc1d853ff8b9e0f329fec25506b20a4a9fdc10b021a46329fcce691cee14f473753f7807a0f3a9fac251015a0aba1e7c5d5079d228e47b88a2904b23dc41253f3876a072c9b793a327e32294413c88d104d4fbe02b80dca65b184c99644478afa03cc22353ed81e204629f5c7d307594fa62ba87db08a616429f3c3b50baa0f2a9f2c10916dd4e36050938ca7c7175c32182510142099c156885d10914f86436881ea7bf1db43f087c8a7bb0efc2c1858107d909b6123826ca7b702b4156486d928a21b208ecd4f0cca39ca08bc11d040e045a9ecc13909110d3e1cf834e810b00dc1e5808527af203c44e53d58bca03729e9c037079501de1df807701fa0fb294bc25104a64a5a9e8c5e5279f013c06e53cd816a107a9e5c58102ee00b40d6821ea793114c2268b6690c3254c43053c78412086c08a53c591f64f0e4a688348edb1dbc3b685c6a7830914136c0f10235037612a826c81b3036400980dc851f095c14753bf816a1082996c25726594ef61d187ed07614eee1d183b0a69b160c07e934ca77302d421153b78ee611e429953b58ca619ea9d9c8951203240c48053b1809a04ac01653af8ed606ac1bb53ad874a1de49d5c6910f914ea612483b0a74f03c41228112a74b142c72e53818b524e0433753a3893e048c0a753a18ba209929cfc60300d20f929ced3232737021c9ccc84b101f251c40753978d2e1b1a9cac24d109209929c9c92310994e4646f895310514e3e3c3866ea71b00c408480caa7171fe444d53898f3e19f29c3c2c126454e163cf8396a70716a49c0c91f128a241a133c24d00760b4c133537f8c8219aa9bec0d303ae077410f537b86fa087a9bcc3cb26ef19bc9bac89f124724dc491537383c604440694801900224c438253718e7a05f41ac48b39166251444d4263839603320cbc03d04a20b1c2ee82628327065c0c9821ea6df1764020849f079d4db62e185af07a94dae24b9369824a053a9b3c5db04cd4d9611482010b1e20f44a988f8a6c7053c9b0c84f1047249c411535f8a3e0804475894d107d4d760b2872303221d4c9adc82f120625029acc207040a0bc43df835aa6af1a5c1784805873e058c39283510ea621dc4a989388eb71d6c16782cd231d1d6e8c482d123411d5605980d28d971d543ad87c88ce30f04402466d8ce2167433646c58d8a1ec436553558c8219ba402c65d017e10823fec5cd101e20543fe8805125e246c38193538b4618829a8c33f24794d2e19f8331246504b60038005269504ae096812b043d4d3e2f185e925114d0e4368945125921569a18854a69b1a84223533b87520bba004c00900064cea9a5c6d506314d262c18446915f23dc45748a7928a22ca3fcc7f9114d4d1e00380010bfa09e29a2c8a7268725144895337877a4cda42ec94510b9220e45488b482e705cc10f48099012220a46cc80111b14d060048001267f17ec1f1533d8c4224563fe891490e3200443848a98ffa22a299dc6410825215e42b894710dd4ce64a38856a66f17b426483d485d70ea417548bb900a22ea99ac857128e217a340c94510a905ee2fe862082ef05dc0bd802c8cfb1a042d6867c82f305e40ba802ca66705bc0b6802ca6631dc40d98532a65f1b1c2ef86c8a65b01f4148532b910a254c4a451ef859e0b3416091eea6534a2c16891dea64f1ae435a92dca64b17343a686fea6470934131532194fa117c53c531f94c228ec17e8a84a63b1ed43d991bf80ea01e410f519180a20f528c3d31d230e00c401a91bea30f4c748c8803b230d4c760198039007e462298dc2350759) (ReplayFast.packedGroup 6 0x22ec42154f98c72519aa7bc54b0fa21642a7ac1a30ece0de2a79c7ef0b3153c632a82b8a9df0b348f441738b0205caa76c7f10d9153ae13e835b042a4d5aa74c8c3121d539e48688e309b151c63f993eaa87b164ca388190a7d31f6ca1e93e8a9cb0bac178869b0579538e03f811a8b1b4f0c47d858ca9c30994a6fc8531149537604a823f29a6536e10a819ca9b30eb4a498190a9af05e41ad54d58ef614da9c3c6390d911ca604c93c08d1b1d9c0d1839d0a961f44114857511f223ec44293c312620de41bb81d103a61e3c3c693870142190c36a81230cd6247c42e886d108e0ab418c87290d1a242aa69c09529a308fc08954cf82e20d62a66d1d7058247a2196c04d01a906d63ba81b5065a0e02a65c09904d953260dd8534929f1e3c41dc83b129d531e04c8116a98b18e436254c381e6046aa60c1ab0ed60de2a5fc17106b552f604b9464a97701c414754b981e6112436494b787f2046aa5ad43d0b2152ce304828ea96308f42b18598a95f06cc29a54ad841e0452a55c1a50a8a1d9428f54a987ee046a9c9d3930cdd527e114949ea94f05140e854a5912a528e4808592a94303c499d549fa7d252769e281d2a93703c4a47549980360af2a4bc1a303a5525605a80da90574f0c4155493905e2252a48c1a50eca117c28e548f8d2e4ceaa46c6a12675522e46c88a0a9131d9428e543d8f1e509e49888fa87630e8c1d854199146210aa01c90b11f14ffe40388f880df08ec9dd406d80da01bc10f53f38bbe18f29f5c24127754f8e100890ea7b71a5422453d3803602729d5c5d928c54ea634a86c8a7471f449d0c54b29094e7634b82eca71f0de49c6c88b12094e1e3c685d30f1d20d61148834a6fb095ca135379809a4df29b2c57526c94dce1da937885df095c17741f18e4607c29b3c3a928054d6612b9418810b0ed4042534b806a4e722c7c7d70b1d4cfe2e9938e900b0d8c402531b8aee50f24f8c03727fd1dbe3b793aa933b26744f843d587820f52661cbb5198525761cd93ea879f0ed41e7495b85a64f8a4acc3b527a5255e02093f292ab19349ed495385964e324a6c7f10d8d252e1049358928f1fbc9d44945876e4cfa49fc03f26cd24de12693a0925701149b9490380824e8a47bc5d1270d23be19e934a84bf093412f42ad84a20ab220bc3b9082d16462ba859087bf0edc1ef43e5876e0f921a8c39f06a109ee127827a84ef093c13b4279849e09e213ac24f04e9104e1dc841285c70e841714265849a0992130c24d04c10c6e129831a862f094c18b489987364c6a1d6c39b07590f2e1da83ca878f0ed41e3446d877611b21f0c3b707c10f8e1db83e288d30eec2344471877611c2235c3bb08d5147e2bb851e886f15ec21b483d913220f244bc899112d222e44c888a90fb226443e4831913220c2100c903040120e648188389187240c461488d920623ba417c903105d003e446800e90d722344354853911a214a40ec88d1039205e446881690eb223443a480391ee200a467c8f7119d206e47b881a91b723dc46d406b925601aa494c92b1251230649588c091c724fc4714931929a252a475c94d11d523764a688dc910f2534443490b92a6242a403c953100d23a64a988e891bf254c46f48bd92a622f2442c953110921de4a98876924f249c49848f5924e23d2440c927110123ce49b88f2919724dc46548b7926e22da434c93710d1206649b88189193251c464487f928e21fa433c94710cd211e4a288468fef25143fb48d3928a234a3d5c9590f5525464ae87aa922325543d5490f92b61eaa486c9570f55242e4a887aa8b5324342d44909921616a2483c9090b51211e48385a8908b24442d44843921e16a2100c845040121064218200907b211c100480b90820802403c83d040101ae405806a801f201c00748039006003a3ffc7ff001d1fee3fd800e8fef1fdc007548780aa1314a3e4375873a0dd21bbc39d06ed0de61ce83788a4315dc290451d8aee1472269c57909a5135e2bc84d689ab15e426a44d98af2136221ac57b086910e62bd843888230ee4208441587721052207c3b9081d11be1dd846ea90b15d42c7458b8aea162a2c6c5750b1951661de9458a89f08d4a275449852a5122a22c2972889508614a9420876309241d8541584ae50528c8c3bd232150761de941ca84b0964a12541b8786506a9f4c23327d14fd632693f4a90709149f653cd87824f329ecc6f127b14ee61e093b8a6df0ed49b754818bae099a9d7c39d275d4efe1e093bea73f0edc9cf536d80a24db29dbc57f276d4d5e1d49356a69f17c49a753318aba4cc2176c3a905d90bce1d482f28897160c22542b784b20ada15dc25905750ae612c82b8a8ff0f048c8452f8afe14baa3ec3bd07a910961e08424883f0f0420f441d87821072222c5830889110e2c184428893160c2244357874e0d5a1adc3a706b50d761d3835c89030f0c2404381874a0e02148c25705210a3612b828c8527095c14942bd84b20af2244c3c30911120e1e184828517095c14544e78b02139a1aac3a706a90d661d38358865f096c19742bf84b20afa1f6c3bf07d910861e0842088470f0421144878786121a29bc57f0a6d14ce2bf85328a6315fc29845358afe14d22ccc57d0b3151561df9454a8f717ac9e754138786504aa03c259280d4dc61d39370a66f015499b54798d2e)) (q (ReplayFast.packedGroup 6 0x406410b83a50f6a08243e183a9207a1d742e6874d2c32580477c819d030e2f945ea82ab17e5580680c83a92c020cc480a86d52c061c0c496886d025a0d7cb0d82f506022ccc04a8be4ac372f54686809505f62c82b0cd03d20324fbc80e8041093e580c1989014ac2f40d480c87c70f6a1f0c1d1833f20521b2481e875d0d721d3471f5615867e1d725f7c13d1c0257c48089019042e0e9410483a907463be40ce818717de2f741558bc4abe30e941d495f89c0340641d287b50f860ea41d18f47067e40f4af896152c2e40d43ae874d1c02368415590112c0a0b4481c5617ac2a0cf47c49019042e08241d1961727aa012477c819d030e2edab0bd615067a3e247a39019042e086c10483a305363be4089819d030e041c5625615abe23d1c19e8f8900720cfc81e8331202a4064b0a90352c1a580c2e990392c0a0b0c808560d867e5832b0acf47067a3e2401c833f207a0cc480a90190b9a1d34b01849f203a58041f78ef92042583e0c3940aabe30cf419f903d2032085c104960f2c2a40d43a6960917aa57c46525615ac1e58547a3833d1f1200e419f903d0662405480c96132c16580ab0ac33f207a0cf480c821704120e9c1d18d431a260d8c3a68bc5206a326414d819cac1f3d1c19e8f8900720cc480a8123067e40f436a90190f6a1f0c1d187410eba583cb0987032c0624cc64c8825053605340c38ef8ac270cfc81e833d1f12406410b821b0412176480e93ef053640a408d8ef9033a0434b08c1871579583e19f87b50f861d74b06d03d067a3e24b05c49f2bc958261d383a32c0f350c1af8d22ac0b0e941d494f0ac071b540919603063221cc4368825125a05341b28702ac070d841af814d28ba1c0ab00c49f07fa4072affc6b10cd557f605080cca04b0e941d4863f0c820afc05f9024abf7022c0849028abf302cc15b5361829a4d8449b55f78bf601841f255f5807e57ce0a6936104c957c604d819cabdf17eca02448589b61212af6c5ed097a012aaf5c3f7280a17ec81055e9a6461c0c493884eabcf40e41698f46abcb0fec80e404b809651f2af1c6d50e055786428881505f6022aa34d46909b1577e1d383a900e20a2aaeec39d0ece242aaedc877111d537e02183c729be4c8aaecc25904ae0bb2aebc7f127d51bbe3f486370d851bae37786eaabab1d9c3c755d3807e097aae8c7ef2b9f091c2cc55cd81d65412ae5c7af0f7e1b0aae4c72302ca1362aa4c53d0eca1f44114954929ed554e11980e52aa6164aae3c0350bb6571604495c3a7320992ae0c05f006e0224adfd3d7079156f639181650fae08bc0c68829105e237c4a084d90ea60f5caddc6150805552e3e8954aab7303b4077802cab6f068c3b38376aa770924a9d531d8f624c7417855b58e5605ac1a855b3848a4ef2ad8c38529c956be15594f4aac7091407895632af64ceaad6c54b03a556ae0b2872309ad56a61c780daab4f152c4a755a58a7a39aaad0c54b0cca253a9c6d38d2909558e1c79562ab3f164cacd887d90fa2412ab1c24501e2520c05995a105ce0964acf956327761ebc1c182bd0b7e568c02293c0ab4705e4016831f06b156861c194e4ab3f1ca4a4180b301e20e0ca7282bd0b6a0a4400880daa76302cc12c93b0a93b08a40d2853f293a5212ac1c3632b054e3e3b381a3271d56760d1822929ee1d9c9c7559b86c6058c3928350ab330b4416791daab2f0b4416791d2ab2b480c1669274ab274a24166921e823b04747375591a80e096429b80bb036e0af42df802cab1f19943c8558d82fa139a5d7c53d175d562e3b294b4ab1308bc0c855878e461d42ac2c16302ca346aac1c1632879560609b8133043d55fe6638cf929ea30da943c2d1250d55f60e58c40a87b1f5c117943caaf71ec49dd55798022006c06d557781fe0362abac5570b313a0e3d687750ef24cbc2e34b899d06113c5c45573889a393a5c0cb811d8e2e6c2278e9897032e0422984511d292e065cb844d170155c635080fd089154f60b5953caadf0aaca60556d83be04aaab5c0b32ad3195415d5567857602dc0598118aacb2dcc73884531ce9558e07c828705e1558602280d2aabf017c13d553f8d4254faaaec2eb042a0d72aadc65b057955663b2878eaaaf39c42a58c7aaaab0bac158817886530ca4a295553886e554646088feaa9f151c117954aaa9b0c14652554ba90a5526a13878caa8f0d3caa2c87d12a152d63e894b4aa87514c178554187860f04298553f81fa0bc2a9ec72b069d20ae9a694072919073641581ccaa771fcc2cc55398f5a1ec429a9537841e4d22a9ad3bb0f5e1ec4a94494f83461d9c4a781d2aa67173c1e5527fa4220b3493f483b90761e32a98c39d110a201c1bb816106220d62a97c1a50a3954b61078534aa572454483552784fa0bb417587bf2a4d53eea7d8414aa5309f41789527842a0d6aa46c0fd2919549640e88a4aa471884a90c9151139547e03f826f2a3b1854152551b8132046aa79c23d29e5546620086c8aa2f0144a2c406d808e01b4016551587ce110aa89c06d01395446a139484aa1f083c08d54c985760adc32e94c8aa1b537c1e654b18fca52c2a85c7ef270d4f2e46f88f90b2506be06893ca835b06b40d7802caa1309bc1525507903a2492a82c68f086d1bae37587c8aa070994a7f9404aa031884a7fc915109553f636a8846a9f7) (q (ReplayFast.packedGroup 6 0x45d482e80350c86112489d82650842212489088a7085202b42094427876e1b5412983a507520afc2fd90290ff2211c77f894520c6109c320842120a540a642489130c3e3c648028f2f8d5e3fba78cc035126d3bfe2fd83b71dfd3c4e1d283a9057e440c8798fe32212413c35780350c860b2449b884d124619aa77fc7f9108e25143268643084e10848934efd9e6a3cbc7868f291de63bf477f8643076e17ec12682c90daa211c42482609c0b190c42342dd87f6085c10483fd05ba13f4a3e805503390b7670283fd1e523c643e387b505ba51f402893c71dce1b2435c8e7782162dc216ece05124a40741fe8f0d04361f1c22484a5096e40a427d84eb09f23c747918e771e260b749d24f638c9a104a7a5c01528f93816492901d0f8e086c1d383a90892381473b902928fa004400982930b6a1082702c925203a086c3e3844907f63814266807f0f7a0e9410883a707524454a0e947d0022004c00a802f00aa014414993c70b6a16dc2fa82bf065e50347a585371ec6028c1dc913700c254047d59297227644cc7f7905520fa049400785d10c9a1b7c4225137a1e643dc0848b6908be2db288ac3fb124a40741d384a5096e13f481484fb09f2445416e90fd21ee142c6018e6b1bba0594acd872328d10b76492901d04361f1c22483a707460b7470b8c031cce39ac7248ddd0fb208b4acd84291c07528c43d42dd924a407410d87c70892380c16e5115a22a448403f87c704361ed410486c90236043435c8b709c0710a489b42dd8af20e941cc83a70752392c7018dd91b46393c5ff822f0fae06ac3b5872b02d6566c43d887904020b744865137a26e142c89950798a1631d2702ce0500fe0ea41d184fd09ee51f470a8da700a24f1c17d8b6a9c0b01fc492901d074a1f1c10d83a707523814a0e947d0022004c00a802f00aa01441fd829308924f1c2da85b708420afc19790791e95574e3ce871caa0304242148b66a0f31f1c3da83a907461b240838b2b16e20bf45aa4e05924a407410b87c3094a139c60083a7042e249480e87c3094a139c6ed81630746385411683a51c0a40a472e81ab0752369c3e3821b073213ec2248e631c8e41e4acd54e191b222b29b0c5d12a0224da83cc87b207b15ec0758200a0732b041b08ac4a06b048c9b05031899a50348404f639f4a43b48298f131fd241e41db8251058e028403081232062574a7a5cf731e763d747a78f631dce3d047a583b704a6048c03080ad126e40c64018850a0531ef410884a5096e14ca80ec3a70752184e309807d05253e2601f818726c139de1d383a9083a107c5f9c5b500360a4a55fc653277124965f98f89157e407402a8925097e51f2492cbf31f122afc80e9337205224943de87c70f6a178c2f490350d8240e43d086af1cee24948188bf31f121e1c81e4fcd83ca035255fc92520622fcc7c48abf093240f255fcabf1f9a4d4e02185dd202353841e64925957e3f348088925203a2fbe2ee9014924b40a45f98f89098a0154a2c903926a640d43578bef290e17248088abf1f9a19ac492885304c151fe4248851109a229c40d89230826032c228866aa07b0d0481e53538bc6521a816c5fb07bd40560218ef9a646380642888a307952fce8148e01202a40f424f901d1df217a481c8bef093a40c48088bf32c1640d44268923157e3f342ed90218d5e19aa7a3c52327713be67009015207a127c80e8bf310a220542458abf1f9a00fc8c8804b1e8e3be41f79021205201840848086a02b38042459603157e3f3401f813d042e1ef43da8209042240548169031093640742f6804b17e621444128149039615242a18f4728fe067429a8599184140b681685ed0bce407481c8bf310a2228c55f8fcd007e4f9a816cbf31096245480a8e0109164d4c80e8495205a1b943ce96130e3a40d43a095eb157e3f3401f813d2c36085c10483a91df2067415195e117654d4e5f98851102a4054700848b157e3f3401f960d00963d1cafd8ef8a0331ac433450159c02122c80c81871df2588480e849b2062586c1b28e012c062afc7e68bf30f3a212442595e510da245481a90150ba24d4a80ad61b066a406480a835f0631404655f8fcd074a0e8caf3901105920b1c81c8f470f3e585e0f583969c032afc7e6803f2c4a40f42ed82652c4a40f47008abf1f9a176cb01803f10a2213c41289272c2d5896b018abf1f9a00fcb128ef917e62144412814d030e40625f9cabf1f9a2fccae95625957e3f3401f95ed203a1774b12885104c9589655f8fcd0bba00fcb11c8a3079958862f6804aac2f053c382877d2c2d587e0f583a5074658763ce8396ac370e8c5f98d34ac33127c1e6560d8bda58326c2c3a707520e8c6c2836317b92fce55f8fcd17e6579e55f8fcd2be25814af35617837a0e941d18396ac27122c2f08495205a1d64372871cabcb122c2f087590e3a1b9481684952bc9583626191909c031b547009014ac070494091902d202a58061d283a7204b04e4378832e9c030e941d386cd0da60cbc09c902c97e70b048084bef8c8640948084be59c7e0d8c6ea4abf9c02013c5f293d505362afc5f78bf2957f2f94700804f27aa0a6c77c9019042e086c10483a906620cf419f960d202a3e240ce903d0066061cb01961305ea0c0408d8abe97cb2f945f9c33d1f112f9619f9617027a40d470095f12022) (ReplayFast.packedGroup 6 0x436c2ee8ffe857f0b7449282bf21ee3c34a8190daabc3324c17d8c98aa0742bc021901d22061ed43e1826510a22054a818f2900c2022436c81811f7657841a0875cabc342bc1d383a3054e330aa81c3a7075201c414985ab0b6a19ec893c7c70f6a1b22786c92505ba43dc15f87b50f8657843a0875d0bce1c4489383a70752010c1328dbf10962454786807f2a0617d4153828c9e1b40741d383a9122e3c3430e80710d4a0a4c33bc5b50ced540e0219502abc3249416e90f7057e579caf082dd2c060984b0282c12091580e4258915124a407416e90bd0bf618843a69096abd71a9433d55e7924a0b7487b82bf2bce122caf595fb80864042af5c2dd21ce179c38c9127924a407416e90bd0bf6449c42589150c3e1a9433e5127874e0ea413280351e0e19fc0389126abcf249416e90f72bce24744298265008600fc87383411f31579e49282dd203a579c85e85fb0c3e249416e82bf21ce1a943cd85e70e3a16f433b55e7924a0b74af0cefd21ed540635c8faaa78f0e941d3812f065d4a5e0b2958722a34d6c0c650f7857e3f7487b8fff22a24f1c80e8fe30bf657847c18041252e229440b861f2a021a941d383a90bce579c14985b50f3619daaf3cf83203a3f8c0388ef320aa061c7ec55e58d4a187aaf0c2bf1fba43dc7ff9151278e40747f183412a03402c7ec94a38e9a57baa34c34120154f1e48d88a3252e3e0c9e38ff90682402c24c83c6a8bf194c9df53c79236228c94b8f8328be402c2f393c6a8bf0f1c2498ff302620f2c4ac802f007a3bcc7a0819b03ce057a9e3c3a707521e6438e85b7051a0a4c03882a6a52f01041e69175892a127c24d8ff320163fe437291578bce1e6438e5151a03a3f8c1d383a909164544779807105263f642d585b522ae246c45183c6a2af17ecaf7861f0e9a1a9480587190ced45462fd806109160ed44f8889b0ff20f8c44e8915114a205c01b80870c3e11447f75141924e1c0a87bc741203a3f8c7ff87c70f6a0e9c3e183a91fb21d742f3871121ee3bcc03882930b6a1b2433b50f7806e502c0c383411f0542262918480a0c7127ca2f4dbf808636fc132505580c20222814cf350e9a3c0a36cc03f030e5712213c107010d0c563728131096a503215fc315057e436c7ee90e1203a42f42fd9097059e1ac43a6826129fe187215fc315203a0afc36c84271fc640a480e90632211109e36c8427200a010c85982650e9a36fe42589152bdd109e36c86d51dfa36fc77980371d9e17ec12983b50732109c7f4907d1fa2190c423889b27cd36fe37a87c70f6a1f0c1d483a32bbe1b0c7ec875d0d621d346df8e3f01320bec5cd42bf862a0afc7ff90890086580477f9150857f407415f8fe320ea4424021960121ee124c132885111460f3a15fd0552c020afc802915700863bfe2499010857f58042fd83b5074a0e9c1d48efd1fe61b4c2498eff052616d42db832f004604bc15f8f831fa20104128864328320f3277fc3b5074a0e9c1d4805900360074038832f1de616f44f882bf11363f441288efe9dfb010c700ce0104c90c561d283a7062a450482a8efd003a01c419786e721ce3cd480580372242099277ed0551dfa45d2846c061030e022277ec3a5074e0ea414985b7065e04bcb008efd200a455c7e08043126e3cbe24a950c9dfb0e941d383a9052616dc197812f0bea580477e8ff31f06125402083cd113a2454797861ea0ab407483790751faa423402189370bf641528bad0e7066a41ba8a0d17b066a422218ac31521b61b6636c8ffea22b02cc15f46d9808644548ba46698142032a18ac3a707521b6418a89172282439c78390e100e2425c14982cf0d6216ac2da85b704c22124426884b10da248c48a861d0e8219a424584a70982433c7cc86df025200fc81a8363063119a6870871d0efa4a5c33486432091450648b804320c624dc42589150c3e1ae48a05297874a0ea415c50638086245c1679062a2771fe489bc89b079544561678ef8a1e70b3c80a4917a03a0e9c1d485f50bf60a4c0388f0c862b40743e387b507520e8c7f190050bf61b0c358861f122e248c18a8fe90c82386c6d682f50cd50c5683e8fd10c860b1433543138c860ed412983a5074e02b41e5889b108e1fdc18a83131b891b6680e86d9217a3f8c77ec0431dfa0f2a36cc39921e63f747679005084e1b647f44427806e17ec03083b704a619041e5889b114a22743fc8847102e109a36cc0371d9e17ec03083b704a60e6483e8fd10c86445448d88430c3e188436f86dd0db21f54353890f11ca0f2c44d88a50ff2205c1f295ab0111449e2da8292a243214488ac8a312b143ce2fd8061006a40a449b884910a2212c3fc8815122a2514043861f08a2432a83ec3a50752197405f82bea0c74c8c82ac84b20a72454818c6b10c3d40a602189591dfb22944298936884f24544a283e50dbe1b7436c80890c3e188434295ab0faa0f46472890e85bb249480e83a5074e0ea416e85ab0b9216b42d785f10bc617b42f4829300b2006c00e8071057e0cbc77e83d1084e443c8bd90912016460483483b70bf6094c01a864305924c8c42487f9108e0f9436f84cd1e2750348af4427874a0e9c19783a9057e109c83a8fd52112410c84683b70bf6093401a864305924c8c42487f9108e0f943699030884f0e941d482bf0f8e086c78984271ffe)))) (q (q (ReplayFast.packedGroup 6 0x125c07f803f024a0e941d383a304ca2124428884f109a234c412892710d211bc9b5814d0e061c142a2818506c61d2c1b28dc32196253c16786b5061d41d602f8187010541b612f83a9074657c482482c105ae2c2c6498cff060e18e4685505d874a0ea488a504f8926429a797c3331e5d40763a687029e5f40740218f2f126e212c48a825f0bfa540430f4f2fa03a010c49b96011e5e212c48a825f0bfa187c35c9132a03b407449b803f06663e6280ec84b122a4072814c33521cd407612f85fd0c3e1ae48654fff874a0ea432a91149fc7190c99f4fcd8a1610527d5c023065d3df62fd8f6d8d5e187a79ac0cd0a8a4d52791c5fb11053bb641e88e72b55220e35c861e801310a400488832681377617b83011b3d24962fd861e85bb1b2408c86b902162dfa15fc35f16190a2e1af8cfa84bf24941d383a905ba0a2ca0482970532377412f82bf1dda3c7602180371de53bb61d383a928120a5ca3485dd1dda0992789c1e501b53bb642888a3102a0e9c1d48609052601647768089074e0ea4a0482991e253bb61d383a928120a647768f1386823cd2776c181074e0ea43048293003a01640088341010e0f34083848b1efa07940af42bf84be37741a090e684bf377415f83a707521824149805928120a6414b8eed1fba3c1c7cc8035030e0224407884b04be0b048bd90489ddb0e9c1d4940905321824149801d00b20a5c80e8f130bba010c78e8eed04ca214440a8f6c9e3b010c2ee826510a2228c1e6848b093612547e68fab030e3c747914fcd874a0e9cb00832f0dce457a7d5c0430bba0994428881509363eac24a848b0db23c7678e8f0d868a17847864faba1fa41547914f13874e0ea4a048299052e40747f18ef31f06402c01b81870bc2415440988231e060534245849b092a3fe47f98f0d8eb21b94ae94f03824604947ea96011fe5377615f83a707521824149801b00b20044a048299052e40746ee8f030bb23c347f18ef31f0600dc0c3849f20aa4f5c1e64f0d8bb2010c1328851102a3c4c78681871edb021c0868faa9e271764021826510a220540448f0d9dda127c7864f039fba3c1c7cc85db006a061c1328851102a020c07f810701ae3d5a6eec2bf074e0ea4304829300360164008940905320a5c7818fdd1e0e176c01a826510a220546ee808701fe041c7ab81e701a937762ed8f07006a0994427892710a2205400e801b00b200447898ddd010603fc7e64ddd8bb637740f2818102be122c0c083a70746057c25490cf0da61c0c1b1836518bd37760c090d50f7a08441d381bd02be122c25490cf0a661b4c381870506c615146ee4f138bb63c1c01a826510a2206c7ab82cd020e032c05080a3209241f48624f03874e0ea43048293003a006c02c801128120a6414b85d91e063c4c24584991ff23c8c02182652b8e21440c0881502be021c08381e51ed93c4e2ec8f0d006e0f3479488a501fe214c7e68265020e3d02786c5d92bf63bca781c3a707521824149801d00360164008940905320a5c7868f031e253ca601b8f289e2717647898ef31e8200dc0838f29879a4f5c0434f138bb257ea786c48b1e0607a42ec815f03023c347798f41020e0212786c5d91df93c0e0f380da857f425c1d383a928120a6478182971fb2010c304829300b217747869323057e2142786c2c122f6411215fc815010e0434851428b85ba249414582be9b43129ca064917915e210a400c80111591be60d19440884f00dc452889d102e2454044836328090c4e40b808885173ca487b8f0d203a0a2c85e8f070626246c40a90971b4200cc19e8f988627407485e85fb212e43dc310874d1ffd0a2e8bd901d074a0e9c1d486f9122e00dc1458f132136411421385fb00c2021c07f80d701b2006c01180b50526427c2d585b50b6e0cbc836831321660e5433f4f13a03a1be448b828b006e0ed48bd83a5074e0ea46d0904f04a23c4c044808b00b203fc08382931eba16dc2fa80d7067e008c05a910f065e43b43a690750c9a501436a952a9e27061c7894da18f6a1f0c0309055010e58540c083a707463684b048f7386c60d946894da187520e8c18082f71b0a3682145c2690515109e84d8f5300c2109a145c3a707520a2c0088f72922f0cfc7868f352052440c7868917280a246c45183cd093e4172881cf0d0082417619e8eec9ee70e9c1d4944705191be640b891d1e1a1be401b8041122e3bb41a1902928091be68bd8f0d203a3dcc19f8817114a0f3437c910f093e3c4e19e8f9e8df3205c45283cd0df2122c48e880d0ff20ed42fd95ef0c3e1d3481486a520d2018412886b107ca440c26691090cf6193405685bd108e1fdc230811f1e251be648e83b5216e426c822905d0bf657bc128861f0df21a94422912d8c7e19ea884c5fb2bde187c3a686a5276a44b27b9c3a707523dca881d1812946442282ed0b3213617ec8184f29a1ee3ca486d4f738b5609ac1464f29a2f641747868f29006e540c78690af1ee640748818f2900c2021c04480ff030e03640f28fbaac0716d433f4f739e52085c10d8209074e0e8c7b981130586041c5888b0d06be2af419e819cabcf004406e55039e1a3ca401b8817114a0f2a8bdc3a5074e0ea45f9c2b917e60ada87bd0f721b6176419f917aa1ef173c2e68fff867e439a786c2952bbd0afe16e82bf1e1a17442e78fdc9e1b) (ReplayFast.packedGroup 6 0xa7a5d7c5750a8e1bf42c794370ea12ea65d48baf17553ebea90861e9b4356046d04fa5840652b27cfc36d05793e5603482789f2309e413d868b0e4a551a7c6c0a31f993e0e169893e9ebb028c09281cb0a16053c40f88a711a610542d2846e9083028c320947e80d701ac4204f53a70640827a0c45d0a723d027a7c7710a5d3d06297850b1ca93cee32a867e9e5f195433d4f1d8e72171a786c5d126453c0e32984209dff172c7be94ff26453bce0c085069dcf028c0654ecf8ace06cc2b84d878bfa017c13c4d85814619042094be98bf601841f142af8c860b2c15749358bfa557a46dc5fb0c4121fe99c87fa90eb209c0a648338e7a5632404c02301b51d2e291941a859317747974277810609dc2ee80430592122c8084399875a0b7c3a842778106061413b825e8593020c0c2825f059209de8378f571f3257c401f812320920e6416b82768e8b008c06b46018bb61b54132831910da212213bc601109209942cf859b0632215c13b46018d0221b46c34399830a41bc12f8349212d0b26041818504be010c2ee82c91e9e3cec0918f5306920994424868110da0c642d1827b00be01a477383f71eb90b261d283a326a60b247c8849b093e42141cc909085934d4c2ee80430c021d143a5849b093212347dd8fc71f5e178437287590e3a1df43cd8fc10592190c9c982648e974d4c300874504be0e9c1d4874b092a127c404917122ca452c2f086e50eb21c743cd90ab22d60d2416482d719f5202630085dd00860994424886d068a097c13783a707521e7416b8809215e0a7c1a48ca89013127c24a812304be17847868eff214e1c741a486cd06311d2e7dd8fb52c3e3f1c12f88090c060fd47cf47458e8a1d2a404c5dd00860ed412f824f0daa124c1328faf1092211c31f864d1e8e3e923a5c25f0bfa17740218f950692099442486810e951d162ee80430936127c13288490d021d140f5825f0bfa42ac1a4874b85ae09da3a2c5dd008609944268923074a0e8c1cb877d0e961e743cd874522d51d2e1d183a5072e1df48b8879f23021d16164864320311806af883a507463e3424d849f20b241a41ccc1eb2c390c3e3cd830e86d304a41b443718bba010c991436f8bba537a1b4c6df08dd0d9e81e890e862f57c4824430f8bce194c33f42df912e250a13ac31b10ea2112041c1851fba020c7ec4127a8c21c12031c24f014a018c00740839e820c3c04183a50746049c7c1849b2135049e1d283a303ca0e5a041c77d024e3fcc1ca808306821c4443f40838106122c7ea825f0692402c1a285d90daa1c040268131126a057c404818106d1049e249848d20161e747fc40839faa097c1a4808303020d946c283a707460e946e195f11a260aac7e840838e8221fc0268833200a17542458fd504be0ed4767834120161b5424984990e961d147f98ff90262079c0af819b1de63c7402f95f11fa2190c09395770105049e12f8349049e2034409868110da211c4408275063218041b38127062e097c16f8399074e0dbc1b882ab121e30ec113820090ff122c7c18495093e126c7f9900b1ff21e743728fd504be0d2413783a707521c7478685ad20ba3f4414f82d7195120ce3a0848b106645d47c14833874a0e8c1a0900b09323fe40f39384861f3f5412f8349061e167c2ea85d9200a402c1d283a30f360e5c1a081bd1f06048c02093e0861f3f5412f83491e820e9c1d188331f060c3c0c0887f1b9a0d941a08fd504be0d24026900b0daa1c0c0f2892d02be21b408f831890ff3f544198f83061e1304805887f09523fca43fc6d504be0d241d383a302520c64439886d11b624b423787050e060d940ae84bb18be15147fc430f9f06097c1a4830f000a00340948ff309522fa477983cd27ae0222187cf8310fe51a412f83490daa0c3a43fc25f06920e9c0008f1d17d21304805812d10de4ce443f827506ce0bd40cd8bc097d30e9c0cd8be890673d047ea80410246097c1a48833037a053caf8881f1fa21a0443682d71b0f09dc2d1831890673fbc7ea825f06921f1c3da83a71066401436386b51bc120ce7ea813d04be0d241d283a707520e8c7ff8fd105ae361c1a28719072d0c3e18c962310e506160c28331061e0cd4805430f830a58041988ff30da640a47a08fdd092620cc9e38f83074a0e9c197811f1e061c0c0208fd91fd2208c0a7830f02993fa6450936e9e0701042499460906758047f984930da616f42d7907d200a3c0c84f8705125a234c237850927723fa428588331ff1427e2de85af0efa19fa781cf03213d41f683e909f86663e0a83ed6011fe6124c369907d12661c143be83a507461e1c84dd6171ff141f6451936ea0db061ca165029830a40a42ec83311fb940a60c283350662402a0c2c1850bba176c814430f84460c3a797c04304c93bfe24a875922bd253e02f95c4830b061402183332c02253c7d783351dfe3f1a4a7c18500865804132885111465864afd8495066a457a419c79f0cfd0c3e37a960106220e941d383a306c60d946e18dcd0346132c29c81d3106622141bb95b70da21c120c2c3331e5e580486d8ed51eae433c7cc803f20da40a40c282650da6125c09283bb04be093c1cc884910a2213c4698825124e11b4237936b029a1c0c382872302ca1d942a281a504461f343a9935d1282017c44682010fee029c28f41858da6)) (q (ReplayFast.packedGroup 6 0x175433087c50f6616042bf913d0d8244548c09447184a45547fc84831f7e047ca164c2592ae3a9c86f8c251c8e119c23294611e5a42ac44d83cf0082066c7df50ab92ae3a9c86f85d52156449432083b90b02160c45384130852441ca2a8073206e4f7412785f5108d51864ab8ea721be175485591250c820ee42c08583006e256444d88a7082610a48839455206e093ca2ec05f0fed511e88a8957215644942c184090d6a3a0288ac9571d4e437c2ea90ab224a19046128e4721363efc7fc915508be066c796803712b2226c45288a7102e10540058088a0d3127c24991151f7d3a9ea2e8ea720d250262be857f03d615a2834c7c512ae19843d986c1227a511c8aa8e472812117ca2e90ab224a08742be820b0b0641a473f8ea9085211448839461170941a63e289570cc21ecc360913d288e4554723940908be51748559125184a08741059069085211342279107170e51861f98114a0d3087410585831d02114c8348b76a81342ac892857f0b060fbc883913d085239228c0c5830afe39f42be8ea30f8a1ecc89e86c123013a9ea2e944722aa50248bf89570cc242ac89287bb0f6615fc8b487a1091e142c3c38ea6a8bb511c8aa940922fe42ac89289570cc21eec3d9857f096e45a43d0850b0f0e39b2a23c4a50afe160424194130b5e3d2aa04c5ed184a12f40259337283d4d561a19002a13f16acb014957a772255c7bb91790b0215fc84f915507864f647fc848328263ffc8458fbf002a047c36685af22fe4d548b4849d28fa437c9f0c5d928594d562be857f2a2e4e0c2b3856921be1df40de85d90e0a5174481509fa2f2427c7e39168a13f427c8bf90ab26a946062268ea4a13f45e4802909f22d140162be857f2009427e85591250a1641e4248848d213e3efa83cc57f1ca9255e8bc90ab224a15fc4ab918122d241e486f93b91ffe4554285848d1ca94f1e1a4908aa77313f46125079897a46042f390ab20f244929dac10908522dea9c9c0c30416084c2bf813d039607b42858491190541e68b480c30b02082c109857f28fa4cdc00a8fbf03da120c0e5907922a946063cc84b92301443e3cc857d0afe131c2b34957a2f2255c8879168a70b17a4a4353778efa3fba887cfc726ee443a9c1c5810afe122c24f849721be4554a2c801509054dde2be857f037a4d763cf856c92af45e44ab8039007a3efc9ae90de92af45fc612895726ba4ddc8aa81591ff14dde61284fd215644948bf90df09323d729aed0ab22fe12cc8aa84bf26ab123c8928f5d8f763d02259c4b31ff1255e7df849d12ae437c2f48f5ca67f0b348014957893a072c4ab936f21162294867882722aa04940a54f5d9f7e42ac8928c251eba507c8aa84a5009542ae855917122a93f8e1658fe2a2e316042bf8583083e107401185bd091121d643a88a4a15715fc2c190ab279a3dda855d0ab1f7e0cf48b89002a30315f42bf8566a2e300ec7e8917905a6175c8ba906122e245ee40d8851264545d62bf8583017e19742125171807642ac7df8fd122f20b4c33491711e5a042489e5171833630928b5c79d0ad542ae85590fd9fa245e2855c13d21fa42ac86f916b22e212dc8845171a2fe198406187bb0f66082c109916903da1e843c38c7ca2d712f488450ab807204941dd849521564fda87ec57d0afe06f40e5916921fa45fc8b2c79d0ad943f60e59169037a125c8b281cb22d206f42be857f0ad2431487e51658afa15fc8a5c77d0ad943de26884cf086610c49f14c11a1ee3082606c57f0b06304422f8c0ca26704242148ac8a22b3fe48aa50f7889a308a612c57f184a15f487b877d0ada06f42b3910f891612ec25b84a309723efc86f915522fe01042ec812528da052a87bcc25221e302c3ce84bb21ee3efa887cc250afa15fc2b483950acd44262bf8583083e107400985ad28f903a62268c0681cf039c07487f6a20724f43a950f7891645fc61290f721fb12dc86f50f78b0215fc02085d926de22944508827124e0534382811f024a1b342449154a1db142c86ad3cd2249433e2c0857f1fe530968b48c25072a433c2bf8ba7980614fc5d350cf8afa3012865c35906b60c8414285c6984b45a42be8c25180a30a629e8c0a984b15fc6014ba9975230a4610854b184930a629f8545185143162bf8583279a1074338841f1fa23ddc31f85b520c2006c8bc93dd0596441c1db85d526ee4fda85ec5810afe397429e8e64983b15f42c08583181e30742268c1ea16715fc2be81e90ad142ae9f8814a9c8f391c853c7c50f661b2284fd33721bd41f620e91249c8f15f42c08e5f20fa16042c1913d089a391a84dc49f092a45fc7ff9154a10b2064408507d8b023982834c097022941762de867ea0b316042bf86cd0da63dac814c1310911246649389189fab3f547bb500b8b0215fc08f812502463dac7a886f1091140163cc85669ff316042bf8ff89fff1b94a094ff98262120a7f9c3c327b13fbe0f4856a9fab3f542e783cb114a2274429891502f63d543a68f81067e09947a24fe9913a245445288170bf6018430f8305010d3f667b094551e913f5602180411e8a0cf479f4fd18afe160c7e6c65308393f1e2be857f0f3e159a0bdc5cf0b02160caf78f6128aa05ec7a44fc19a9e14f46a647918fa21e42096c5d9125a24cc43688a3025a0f327ddc6dd0ece0c6a7dac25704aa) (q (ReplayFast.packedGroup 6 0x455454e84c11f7e010425c916909160f2403184cf114223d444d895702ca04941da86f51dc215f42b9858319d6211c36d81830352154474682230382039c41e41a98ae615fc2c18587121624e43a781a9089a13ec74841a989f63b120c1c57f0b0610b428640a98a3e437c2bf8abf22f217548ba90610c8609443e287b30d82029c0a084a722aa2a742608fbf008212e48b4848b0792018c267889d1192228447a889b11a604941da8ee10ae6160c0548ceb108e1b6c0c1858703522544286c6a91d1d060e2be85730afe153c75f87850d522542054c4cf0b4617fc1ec846f0a1a25442c386b308a9018e452889b12ae2a740b280a7028212e48b484a722aa16042c1910728aa40dc12780a90a1633ac892872700c6239c26c40a98b0616048839455206e093c45088f51136234c45388a512ae2a740b2851f21be050405384c11f7e010425c9169094e455409283b509163b842b9846f0b4a1b6c36b84d911ce23940319125081e1054073842b0156243c41e858704461542031c5830b02515481b824f12ae2a740b2851f21be050405384c11f7e01042539155024a0ed4770857322ea41841fb80631e5a060c02f883d0152003a675ca9d014e050425c9169094e455428f90df076a15fc2858465224a45d455f906122f2190c2ea8846953b15fc2c190d50282029c25c9169094e45542c0857f2749191e2be857f0f3215b228fc0a7097a05021e2d085010d029e05390df02820f1499b8fbe87ab1e742b343c5814e437c0a089572c423cb40c390b0814f05047ff91550afa15fc053909b091a3efc8b4879d1fdd029e0a083c5014e010402193551f7d0f162ee9003067e0502053c1411ffe4554053812502523efc19d908a814f029c83c41a9885a161c4a840a7879a226c1ea8a9d220e05047ff91550afa15fc05381a90a1e14648b49125218a1df42b341a992ae0f542be85810302141c0d48429227906a64ab822f11a61fe40a08fff22aa0eec7708573224a45d4830825101ce06a423685a307ca0f1436d806726bd0f160a085810a7a1c4475041a9877611941e240a7879a226c1ea8a9d220e255c0a08581113e248c45387f9114a3ffc8aa83bb0afe160c73d8a8f02ca133c89e851f0fee0f8c04f85a10bfe029c20f9124814f06a44ab822f02823ffc8aa83bb1dc215cc28b850b014e45a441e900512a245e43ed87d10ccd147e0a08fff22aa160c2c08e7b099e11944ab8165151e08bc1dd8ee10ae601941ee88470c7e33ac41e8201120a23c428f850b0c8245a4a4291790fa21e64742451f8ed23b842b991250a3e45d42c390610c8e243a675c57f0b06146483e4b6780d2180c1f14a9d828216044ab90b104321f042c1945507ee40dc1ad8f2d227a061c02f8f291f7e113c19d93c71bcd0f560a0857d0b02255c8588fff22aa0eec2bf85831d463a7c73f8a9d08ce11941e2910728aa0fdc7968ceb030e0a8c1a18fbe878b15fc2c183db07b21fdc423809f081218fc212912482830f1486f83d51b0a45a40a084a522aa44f42bf8583279a44942858b6682830f1486f83d51b0a45a40a0917f0f8a1eec3d9857d0b0644f4a8b91790f421b043c38ead1d0a11347584d85896e50225b3c57f0b062d9c72443d5878a437c1fe83c521be0f5489291091e5a12dc8b48f77043a082c10984bf1f7e07b40e5913d022a042457043d587aa0f1486f913d16cf10a41f79106895716042bf84ab0fff120ca09801d0b6e4f721eacf2d1eee08741058583227a04540a3c10916cd05061de917f12ae16042bf848b20d23efc0a38497028245549ec941309064e0c84585af26da00541f783fd22f2094c1ea8f77227a441c7969125076e018405184290ffe22dc6c25069891645fc10e820b09664554247916928120fbc1fe8f77227a04548838f2d02122de4214910922492de62c0857f0b062de422f8b7a878b45fc1e2848b20d10f168bf83c500823efc75391550da600f47bb80050bb2255c0c087b30f8215fc2c1875d230245a41e3889b11a643b423743c5a2fe17641e688a1124e4ee4369870312ae45fc9dc90ab027a11741e281810e82505c8a584caa8d350dc3a9514b8afa1b4c2ec83cd1142249c452882721fb15fc9b58705037a452a053c0a700ca104c2d3800ea15745fc9dc86d3215617641e688a1124e255c0c08fbf28d21d0438290fd230245a2a34d17f27721b4c85585d9079a228449386ff21fa3efc3be91690afa15fc25d8566a1fb142c3c390fd22494ee6855917f0bb20f344508927113621b445289571dc216042b9857f22aa0f0c9ec908b11163a9c7df488b8daa209c2ec83b51206048c3828703044606947dd831b0632151428e816311da23c443c888b107a566c03194f4a15745fc2ec83cd1142249c4528827113621b41da89571dc216042bf90ab22aa0f0c9ec908b04a61b549dc91691d4e3efc48181230e06088c0e0831928c2152c38254618afa16042b9857f0b063ad4746816b2b56039ca23c8e310154ee68bf88a1124e229441385d927721df425185810afe0f0c9ec908b0afa3fe42b58fbf037a240a9dcd17f0b0215fc1e193d921161b5438251818976505a88ac165045e1f44a399484a15745fc2ec83cd1136234c369846f024a3efc1b4833321153a9e2548ff89c8f16b415e4957a772255a612c07327b9255e4ab8ea721be) (ReplayFast.packedGroup 6 0x63c24791490186087410583ef07fa444c08a8f39038710a40848b78831f05040d4810102d212fc7ae416980c644c40e1818f02d1070e3d987c10eb905a689884b32236123c061821d0afa16041058583097e141c7559117033604545c44101835205040318ea70bf20ed42e7803d02d2040488d9131091a1b4c1e6889b0386211c12682531fda0cdc83d41c38b02160c2fe85fb204e51548784101807a018c2e783b51d4e16042b9858301460f4476d9163038612644f881011136229444e87f90d02229c40b881d122a105420981050a22072487d9455205e17f402f893504f25704310861f0e4a1a1c0b187490bfd07262fd8061086207241f243d1807a12347c688b30799070e03185cf1d4e458c790849907ee0f3487d889b114e0f442094169835205042fc803d00c6173c753857d0ae615fc2c185a10b4a05a476d911b22c6028c322864909320f3444d88a1124e070c790819b07ee43ec45c806500ce44d42148e491c962ffc289853d0b12201c9928829032122e675383f721f61fe488d894507a310a489a41c39d4e041c0e141c98c4202243a1874907a256aa0e1c499020200f42e783cd114a2074082889d122a3b6c2b980c90386501479487430e9201749f141018b9e016c0808f28820b00f40e4810501911dfe27e8c0482d305040b49131035217e403185a50efd20c641889508eff00f42e7848d079a22844938703031f1d348504169835205042fc803d00c6173c24683cd1136234c2678169212a0cdc80788a510a600f449b41698b4a05040d485f9091a00f403185cf079a226c469850b08de11a40b4800d114e028c20888a1124e063c3bf87028f07004c15e477f8b9e0f3445288170e9a1dfc0c080891e091dfe3a6857d0afe399cade8c02831f15f42bf807f03361c0c3a1874d1cce300ca1e818f085220a446f84d88bf3018c86490eb0bf21d3484c47278b02160c2fe85fb0d53407ca2a90c08bf343ac75390d3091e1b4c03185cd1da615cc3548fe1049a17e42d087030d674cf449745f9891e142c36985cd07723e3445c88bb124e236442186ff08d211bc2fb85f90bf61dfc3c1816929cd1aa62e686a9066e41ca354c48f0da6133c469892d0e0517fe289851127c5167e2c0858320825154889450d8b0215fc81443dd9d4e453a0d4c1410352018c8b983dd097e43642e6848b079a227448a850d0e9a42b2286c06307b2173431043dd807a12fc86c41a9835200f4018803b21b23c9c7fe85f1009506a68b98ff9229e1b4c03185cd223e028c28683dd0b3a436424985810afe160c7298e551c8a0f3423384070352226a2cec05528b114367fc914f00c61f143d985810afe45bc89c86c10d5e39a4730845f1cb10f7612682531ffa0cdc84343d98b02160c2fe85fb030740cca2a91008283018c1ee850d266e060c0a083d921b106a645383b90352104a1ecc03d00c6173c7ff914f01460ee42c0857f0b060f647298e551c8a29c41e6846508ce101c44d81a98fee211c02c83db0351147e453913687b33ffc8a783d90b0215fc6a6845f1a950f661a18ffd05a60b1c8b780a920b505060c180a31ffe1eec2ce85cf007a167c1ec83cb114a227c40e814122b6179c25880cd06863fdc16380a720ad12c62be857f0a8612c21eccfff07b2147c8ad459f891a3d022cecfff0f7615f42bf90d30a163d0473385471cda1e6c8728d4d06860b4c7f045878caa19e20c1cfff2236447c864848d030644ac28fc57d0afe395472b853d0f36396a0c1cfff2236447c864848d030635220a0c8b710320502286cfff0186087410582130afe3ee47d481ed1f66142c2868c83091a3e74b108ef11f5a04540848ae88a1b3ea47dc8fff1f66142c3dd8f410afa15fc258c5491ccd0f7603184c11f723ea4286848b07ba234c2c38f870ba200ec28f885111460f347ce84b1066a3ecc2678f928b0f0f74469848b06723e4c26784a71f650f7642483dd0a3f174401d93228a1b130419f82cd1f0d133e285836887bb0cfc7c343d9807a0f3444d88a5113e229c40e8141924605020d4c5f527ba44020c1c2d306863fb20a0c0a30c823e3420a814105a60d0c7fb414181463cd2054c5e7014f1e6c79d40638282018c7bb81a9014e3efc1a1933e814f147c86f80631eee00f4053848b02820f648b484a722aa02a40c183cc8153029c0a080a900c60f642539155024a45a428f90df1eee122c2ce859f0baa11bc8bc88d7116e3e347e8912487b3029c25c81408353029c0a084b903520f6405480630416084c2bf81ed1891060e452882703050f6605384c1028106a60538141035213047df41a980c63ddc0538141039612e48b4418380c63ddc28f90df007a029c24581cb26d102a628f90df00c63ddc01e80a70916050425384b9098245548b48fbf0a16072c89291751fa241848bc82cb2bfa54941e7406380c644f2052c57f0b064f32031c51f21be050405384c11f7e010425c916909160f2444d88d3114e129c8aa812500c60294892850b085211bc2d2840e814b147c86f8141014e13047df8041097245a424583c900c62274464889b11a622944ab8a9d02ca129c8aa8125076a3b842b9917520c2094405481830b460f741ec846f001e143c052883d045e08ac22b41838152147c86f857f157e45e42ea917520c2190c12887c50f661b040538141094e))))) (q (q (q (ReplayFast.packedGroup 6 0x227c49195fe895b190c16582510ff61e1c7ce84a51f660eec3224369895a3ffa0b4d3f702d2226a157c5f9018e0324157806322ea3f4c2648ffd06d217fc7f043698c860b2c05085cb076a00f43fd900f1d4e3fdc24693f71136229444f88d3103a248c19d80cd0cde3f5c2a28368899345d47e984c90b4e3f82157c0630bf203242ff82af07a245d42c4866b0dfe169c82b46ffa2ea1b4c21385a720d519ae1e890d30da6109c875458987a2172c8ba8589209a1c9c86982510596190c1dd8f53219916268ba85a70b12411c3a6866a8b4f00f42e584bb02030f2c32182cb014200f408045898b9612ec2c4842720d516261e89057076a15f42bf849327ee228449393770dfd0abe2ff80630b9645d4157858920b641341da8ea720ae12349fb88a1124e1c8436985a68e4345d4335c34320d5169e3c386fe8b130b2c12885ff00c6172c8ba8ea70cd61e0439090d30776169c48f85888e43018c2ff8ea70cd61e042e588450e420d0c8b186df066e42523c0c0630bfa17ec1a1859e8e4300f41da86430596094448488472702206444d95fd0a9a4fda335c64304a2172c33583b50ff60f648a784930d4f1b4ca0c93f68cd7190c16582510b96434c393866b21b10abe2ff80630b9645d47538343055e4134869872721b243ac12882cb0c8619ae1dd87870c8b1b4c9c042afa2ea1014157906b0e9a411a157c831108a190c16580a1007a172c2be85730afe160c9b9864507961e143c087211136229444f885d103a248c15782ad2bfa19a4810866b073a15142a580e30d4e3a34a749504908b0d0c8b94831859600f475387fb229e1b4c32247fb876a12647f1937527ed191632182510b960ed41e5889b113e211c49186170cd517e606480631f8a17e42e785ff21c917e603180c91f8a45c48ad917520ce118c2bf8583083a18fc2ff90e5007a44dc12885f88bff12fc88444638b02160c2fe85fb08c517e61dd88470dbe1b4c847833b2309169e32188470dbe1b4c839833b21d513262629108818f03247e880630a26212c48a85d10192031c0c790311f89031e03180c709923fe4289884d1246214445182cd007617442bf85832212107431f95ff22de456c872848d07991326289884d12460b342e8857f0b0645c420f841d003618fc2da93dd2bfe122c42888a310a600ec2e8824d22b644341e683bb0bf6439442284c90da646122c4d0e5209a190caff40c780c612ec289884d1246214440d82cd007617442be857f0b06107c2b48567083a027c0de877d0c7e031c08590192289144e01d85d1059a4c8a288c5f1283912ae2c0857f0955134e2148b668987030c10e8581041615fc88b8119021612aa080c57d0afe229444f881d0985032626980c921660402269c10109760322261c923019a19bc0de84b38efa15aa255cb871722117c5c64463a21a515481d442783d215f42bf84c722d5101e32a82bc87a312bc7fc42dd8c9a211a0e4c5fd0bf606a67e794551fcd03267d480c91f5a10a47d680c300c61f1410e87b30416160c16e416986620cfc7c98fcb04a653f20a0c57d0afe130c1ea40c99f4603241f78f9c819304047d480c90b0616047d194551f16093c1dc8063031e173c01e81690796228c7e38fc50c82210c36694131f66118c0a0416980c63e8c2e785830b0251547c5848b07ee3bc402f8f2902123eb20b3c6b10ccd0506031818f007a173c082c3cd20a62272064cfa3014614e4031857d0afe160c0a081bd02d23e742e7803d020a122c2b283cd1cce3924736889b114a229c40e841501921904324844f046652d2082cfa302d23e74031810507ee3bc2082c03d0b9e160c2c08fa328aa3e2c12780a30772063c766857300be04141e58fcb113622747ff8681114e1fdc48a8fb304f610540b381290c42187c21386490faa3e420b4c5830b0251547c5824f01460ee4031818f0afa15fc2558fb3096e159c7e3879d1f8a3f2c2e586410da653ea0a0c0630b0616047d194551f16028c0c78ecd0afa15cc2bf83f71de200c40a08f9d020a173c1e58fcb113612e4453856b082a1e640d441418afa15fc25b8568820b173402f803101460f2c44d88a5113a1a044538817122a09ec13c84150822021c310861f0e4a03ac343864902121d24a7484388203030c03185810416084c2b98583028204047dc8fa91d9a07b47e583b9014617340b48f9d007a12641e6889b114a227434088a7102e207448a818f039210542d386450c920f447d1945507ee3e2c778805f020a1fdca02808904f6059c3a1874d0e9220c40c643d19f963ee47ce84990b9a00f41e6889b114e028c061820b042607b40e4841108523eb20e4c18f0932173401e83cd1142249c44d87f907723b342c085730afe142c2888fb307864f647c982530daa578c3a18749108e1914203890f11ca072426984d700ce0f8a0e4c57d0b02160c744853f18fd063e2c085830bfa17ec7c594551f4505a603181691f66142c0c741a98c823f120c7cfad01860874105857f0b060fbc1fe8fa31de204549da4169877a028c1dc85810afe4f642528f932826120c12985b70b5e047c00e804b27ba3bc47d18fad006210a403087fb11522fa2080c141018608742be820b0afe160c0d48101096605a425f83ef07fa04540c7913521f63c84214810916ee2df429d8b7a831f05040d4810102d2) (ReplayFast.packedGroup 6 0x518c39348b386d6433c2fd83f721f620dc0c788430c46166c1fe87272a1a188c2cd833904ca0722440c59b0b464072421c5fb0bfa122c24a84970e4e58842cf48378336029a311c04107fa1c9a1b5c5fd0bf61e042fa82190f820d6441b818f0c46408c1b5803f006607244378f1086d717f42fd8781106e063c311902304321f041ac85f506d60724421886f852a5052421c837031e17ec2fe87810c4641dc0918785108621160c385fb0bfa166c2d1848b20da05343938825097a24cc80e859e908720dc1b581c910861ecc3e086152c2a505a264c5fb1ffe43ec2fe87850f8a08743d9820b0c2a1254248872707b2015cb06945921ea3d8408a84630d821322311c5fd0b3617d42c0857f0b0651549ee83f7202e3bec1f7801d0246061c393942d092a122c241902e86d720dc0c785fd0bf61e042cd85f50b02160c1328851102a0daca2a83f71df6061c418436b8bfa17ec3c0859b04ca212c48a884f110221444518815106e210c0c79077024621143c28f89030e122ca0b87410c460dac183808a908b166c1fe83cb0e4d210e10c87c106b217ec2fe85f5283e0fdc811809b282920de10c87c106b217f42fd859b0bea185409e82af0392029c0c0819b0f0a00d41328851102a20c4811808900b20a9c1484831a7ba016404447858b02160c78894551df5029e2fd8615027a0abc0e487850982505c3a080a708c61fec02180350e4e0fbc1fe8f108ff717ec2cd826510a2212c45189150c461abc3fd872707de43d23fdc59b07951e1630a813d055e07242fe85fb0f02166c2d187b30afa16043e0859f0eba1d34283848b097e1c9c02194628f0316042c1909d28aa406a390c5810b063f6237fc68110191b3e2de85af0cfd07262c08583039112d60bd8101018e018c2bf84b5014e3fdc7a28abf266e443c7f68fe11ffa173c24683c71136234c26786451fad1a9e05982ba8c8b0cec0bd461d902e22c2053c17b00c6191430e87410ba2179c99b87270c42247442982610582029c82646458c3a19140bd8063266e174425a872721a6407c84c833b20e61b7c0948349063221bc4389339109e09ec00082648c8b160c2c0945502f64cdc26094170336100a30ec5ff00c512d625a8ff88b4f4cdc0bdc101018e018c79f8f870b4e3f140bd85d10c3a3e7402183cb113a245445288530bce191447b8f8e8c3b12f4a8b417b9f9605ec2bf80c71e7e169c7e28abf1f520ee403181011f0e1744126818f1f5a17fc7ce85e90c3a241c48a866f8ba2220a322c5d1031e1954af2867a8c3b169c7e287c50f6618fc364867a8bff174477e45a7818e3cfc2bf85830c3a04047c3824d0bfe018c2e880c71e7e169c7d6461b80860f2a2d3c645031e3f2c0bd83b91212248c48389150d5e186c33385a70f0e3e746c28fb88bff018c0808f870ba217fc2f690f31f3919ae2bf8583016a1092322c6410c863ea48ba8f8e8bff04047c380c71e7e018c2ff8f9d00a212f4a3e461da79a3ea22ffc5d121e5040619f81008b4f242442189231146199c37e83c682f716042bf86d30daa3ecc7f98f928203018c157817b0202031c3d987c10eba3f2c7cb874d0b9a063c02785390afa16042bf8583279a3ea41dc85a71f8a07ac2b480db091602cc7c784b71f3a398c63d8e71078e08a40ea84fd113620dc60482dd11c6059436986cf09ad169e0f585a68bf31c0c48c861c8b4f15f42bf935c898f079c2be857f097615a2157c10102f6079c2be857f055e15a2256c21d0416046a157c4bb020105ee08080c71e7e018c2568f7b0b960f447b583bb04321ecc3e08f55098e0d6c7a4824f0bfa109c3ae8f81055e1d3482c8f610b4e13147ad817b1226211c16e86411e9a45d47b345a7884e3e041e88f6b0b4e37bc1a483371ea1169e24983ef1eb50abe1eb8f5500c6131c7a485fd049e12b47bd85cb07a23dac1dd87b30f821d747c0874d20b212ec8c0818103360abc310910912263d9c32088468b13066c8c044c78b061604a2a8f611eaa12b47bd80630f8a1ecc10587c127761b0c35884c7052a0d0c3ae8f810e9a33da263c6b10bf6172c1e88f6b077608742c0820b0afe3bac08980612062244c3fc83e5098e0b7425d8f4d286612ac8ba83011ece19045108846898f0f447b5857f0da63e042328461098e3a92256cfd5270a3d6a16ec2510b963812080c33d02010abe7bd8f5b1dd63d842e58037281505a628590a082cf0634a4983ac8203040406380630f761ecc2c0857f0b063cfc0c78fc51f72172c19f8fcb0f421e1c9e68fa9077219045458a8d1cda142c7d993d91f261b54484892302cd040619f80c7067a15fc79f8abf1f520ee40278fb900c6063c2f587b30f823f2c2e683311f263e5c3ae82530daa1d340b483950cfa040433f41698e9a17341dc818f0afa036ca14955701664c947c782dd12590406352863f2a561872064c4a71ffd031e0648fd1019245d403185f90b960abc0c78f8f04a2190c06381010916128c25c84b71f663f2c7ce83bb0d4d04068ba8f8f0b9644247ce803d0201031e15780c922ea3e3c2fc80631f7212b40638fcb0ff61622063c0630bf20abc06491751f1e031c7c384ad1f7205a42c4d1091f3913263578109095505a67ff8fb30776190c0c785cb091a05a2256cfb90c860b2c0c785cb091612b47e584a7097a3ecc7ce83bb27ee)) (q (ReplayFast.packedGroup 6 0x17b41b5940907fa070a0c7c48b0096122c02e85810afe063c0e2919103863d2c24141c383863c8424b81411e71070e09e91870916442410e820b06963d147f68ff7022a070c7f8434b8ba20d2cae190548697174424580a70302099442589150d5a18820e2c48b069607142488ff71e4244d401a806107b202240c390a887b320343fc8be90852442488d41c5814e15f42bf8ffd229e3c9c89c85d100c2071440688170ff224745f483e50c3e117c2268e6686d70dac8b98497229d0dae24e849122c50d2e24585810afe160c7ff84832826008c2de842506d612748078f3922620d2c8a4436b9ffa3c9c89c911f069710a478c8be9038f22bc42841c5a15a3c9c0d4c0332119063e245941c80d71ecc2be85810f82507c3ae850680bb063c0d4805d0b9e1aa402b85c928fa01742e6859f0b9e188a02ec06b0f0a18540c781a902020f6402e836b077a071c2cf81c5091618540c781a902020d2c03587850066053441289330e061d343c041c786d612f402e41c19206518ca168705063207040e3888b0a9651821b5c6a900ba122c03587850c2a063c0d4810106d60f660c3878086d70d2ca16405d8c2a063c0d4806b00ba0dac080813d0f0a1ecc2be85810f8215fc87a90a70f02507c0c38507183a1d747ff85f508be3044606436b831e06a428886a9076a01ac3c289f1113a2454053857d0b020dac1ec850686d701ac30a818f0352040409e941e80bb18540c781a9020204f40358785029617d41dd836b00ba015c286405d831e06a430a810100ba167c2f7836b029617d41dd806b0f0a04f4a3e850d8d5227c444e89150a1a507ca0b450d814e0f663a0940486d7052c2fa849507b101760a585f50c2a063c0d48101092e052c02e85f4829716042bf87fe80bb0efc0e28615031e06a4080834b00d61e14019836b0ae60eec28687410e86505c0c083ef0d5227c444d88a511a6209c40b846d08de052c0d2805c8a1b01ac3c280a70c42246c45189f107b30fbc35441a98b02160c0d4418f80d61e143d987c10c2a09742e8818f0bea17fc2cf83d90e4214343c0875d054e1d3467747218da600d41a5849704ca57cc4278181124e1c0c356c741282d0f660358785006a1744132848b031e17d42ff859f0da60eec0358785006a17441b580a70ae618544248851109e212c46988251146249c48a89f10c3e188435486ad0e8612fc1ec817a8bff18543fd818f0bea1c8424a84910d520fbc2ff472180d61e141a58f890f01188e25e86a8831f063c064859e831f16042bf83c327b2063c0358785006a029c39087270916120ca09801d0b6e4f74311472780d61e1478c884f124e00d41a5860110962454424886d0daa17441b580a70ae61c0c38290350e921d0cacd8fbb10f22434356861e8e431854753817a8db318fc320866b204d1aa62c085830d51143630a80c70e4205ec2be85810afe160c2458ff90bea1434a2a86d9218212340e491008db31854063872102f6122c7fc85f50b0616042869455266e167c247849322023614860450d8c2a05ec2458ff90bea408c36c859f0926143236cc61502f6122c7fc85f5018e1c842be857f0db2407c24681c920651b6624586458bda46422ffd0c1028244021a5c12502460d2c2fa86f1031d14361f7901e877317447c4800d0db101ae1fb90f507ee01ac19f8fe7014e18541a0817b007e13221a5c5810afe047c09284890be903360f2832c80d701ac2dc859f038a0fdc06641c58b0215fc36986d50bea4f640c740cd838a3f9c126902300e2167c2e6806b0b7616e42db85b5014e1854066834b018e05ec39080470a1a19ac2fa90f10776211c3269051016600b408f812f1062063a1a5c1c50c8a3f9a066c8490b9a099402180cc838b408c03585ab01c30a5402480dc80d71854612902300d6063c86785f50f0203847f38101052a0ce42cf874d038a4fbc86041c58da6173c020849528c5038661285ff019b0ff4860406b984a408c038807f06d6029c3e2821d043215cc3e0825306221e041ac829105260a547f3933b0ba245d487883b90e4e167c3fe8123007e0994424885110da206c06485f50dbe0c6418d883106961c8416680a30fee033406581a3038a03840354831a2ea43c41dc80b310da094c423831b0c7e3e7a3fec6150ff70d040bd4727a0460a5430a86f5068a04f406387210166079404c95608c8b00fc0538623a1ea13262e8866f29fe0992231d33b0525063e2c08583031d01760458089044a017402d944709b10f66092849708da053423787030e0a05943a4876529cd0dae2c085831dae515476841c983ce15a20c7d07728aa405a053c5fd0bf61e042cd836b219e063c3c280a708c600cc0c385f5024a2114311872707de43d41ec8f89067207221ecc3ef0bfa17ec3c280330b36124426483d9039258341328f6110a2042440a808a8c47049424a906c8beb16042c1902f28aa43ea231c0a706d6185432240a78bfa17ec3c0818f0f0a0dac867859b0bea18542cf874d0c46031c080817b0e4207240538159006a060413287fb10a2213c2318815124e545c41888810e4e124c87d46238bfa17ec3c0859f0e9a1ecc3e086150eba063c3c2857d0b0204f40198187283e141c2458845001a1ff4044418f86d6433c2fe85fb0f02166c2d183f721f620dc0c78623108622cc2cf874d07fa) (q (ReplayFast.packedGroup 6 0x63e2c0857f0a7e3972070c58118e5003e30a80e1031e070c872800f0969071601f936304c9003e070800f031e3f8401f80a7099243320e1c0e1031e4334070800f031e3f8402e857f0b0618540e280c71eb6070c00493cd21910716070800f031e3f8402e803f03870b3c77f418f897a070c0c7801d0bda57b400780c9038a3fc41dc90a4838b007402e821d0416464408a81c5085244243e287b30afa18547b3911b02122e1422686c909850716053857d0b062fa473f8b770ff2042422989131e8a174430f41c38c2a169a0c7c6150b4e0324af68f21097a17b4a3e80511dd605048848f2727263c5a007c0c9043a15f410585830c2a040409e801d001e57b425e941f214e505c0c781c31e423c6c08d86b909563a042278ea88387185408081872152429410e820b02361ae408684aa831f08741058c19277a046c5fb83071595003e30a8101003a0384064800f00ba434c09281c31e1600cc84c8187211a204c411814c81c318543fd833f031e03842e7801d008204941e688a5104e214c132814f0afa15fc0de91651e8a072c7fe41c186f60d620c7c0e101923dac30a80c70072173c00e83cd114a214c01c8265067e3fda070c05d019203840c7801d0082173c1e6889d122a3c8c89a418f8b9e15f42c08615020205ec75384c11fee010c1328dbf22421d04790819b0a0d038630a87fb067e03842e7857f003a010409283cd11362294469882710a6053c0de818f157e191c1328fed1ffa133c19a8fd6831f099480441058fae5272070c5cf014e18540708101003a010408240e180ba03842e795fb0b9e0f1c44e89151efa3fc2070c05d0c2a122c00e848d02f603842be857f006e010c77b8ffd0b12079c388856a81c3123424585cf076e029c070818f0ff20704423824d04a60cec7eb41c1891a173c05384610dbe0f94030833b1e023f5c84385890e8236fa0c7c57d0afe212413281c91ff903862e7863f0c8219ac7f6911f1b7e09943a091210b123c5a007c05d076e029c30a800f018e04040bd8f491f9e3a9c12685d1205e063c0e0833b202e1b7c0e2901f01c212d4132903b10921b6442341c58c2a003c080817b018e3d24753902f031e070424587c50f6615fc052960d2a2e57b4813902b0d8240cc81d82a30a161abc67941c1a082124c247901f1b0a40ca0c7c18f0c2a003c0808fcf0ba2070480f80e12021070630a800f020205ec26080c71e921f143d995172bda40ac360903b05461abc676418f8c2a003c0bd81011f9e174402e87b30f8241043ae901b0e9a36fc80f84bf07fa0a8c677400f803a063c007901f0b9e50b40e0801d00ba003c80f861501c2173c1e6889d122a0604a0b87412bdd070600e800f203e185407085cf079a228449388a5104e070481781c5206612e482086d30afa43f20e2c01d00ba003c80f861501c2173c1e688a5103a226c46988a7038240bc0c78ed10afe160c0e2902722ea107c7e893cd2026027c81d8f490596098a0e2c57d0ae615fc2c1850b08d6399c2378e490b4a1b6c27e84fb082a300c73580ab045e1f5c87b400f838240bc00784bd20821b4c2e684b7206601741db80a70afe160c81581c5204e45d405290131e92094420e8fd10c7e40ec1658f52838b15fc2c184290a163922007c1c1205e063c00e805d0afe160c0e295ed1df640ac0199109204e10a40078e7d0b96142c81d8fc72065003e03083b7014e16042bf858308522a3c73d8e7d17d2119445888a9001e103448341c5838240bc00e805d076e029c2c190410b9a1b4c8159109204e10a454783fd1df607145f4863f122d0716019805d00c2070481786d30b9a063c00e83b7014e15fc2c18a8f17d239f445888a9001e241c04f840d084a409a0e0c13d0c2a070480f83fd094a3ffc03541c18b02063c00e805d076e15f430a85cf01c207047ff941320821b34a31942d0e823bca0e0c3cd1142249c4528827113621b42c0857f07864f6480b825308ba063c76885730946129c81990410daa07020c7c5810afe0494091902f1fe6405a070c041008604047e7401d891600747ff80e1031e01741b581c521a612441a590d8838b122c7ff803f0ba212540e2436b81c200fc2e88e01091600747ff80e1007e17440c780a704321f0480f90d309224364132884b122a102c3a083d906b2187c86686e70d5e0daa205c84b122a1744053862087b301c4053857d0b02141c04d861f219a0a4435785b706d7455c872401d81c209740c7813d0b0215fc00e90eb092e434c1e193d906890076070803f0ba209340c7848b027a01741db80a70afa16042bf8583093e126ca15917320820f0c9ec84832826425408f8023003a16dc36685bd084a44c41b58319068e0a446df87410a0e0f6404d8f3887b3174412683b700c2099442487f90fee211c2058be886d721c42d486411f8e4612070c18f0c2a0dac07083d91fc2127c80743d9891604f410c85810f8215fc286901f07b2434a286c48b027a08642c087c10afe127ca15904107b30f0c9ec941300d60d642db886e81c30dac0c7848b00ba3ffc8698ff7205e173c02085ef01c20716854813d1e42507c0e2436b831e122c02e84950922125c7f0901f21d643640e1834b8696172c80290e486973c2c019813d283e42640e2d417030e1d04a0541c38bde03820c7c05d031e17c424585af2826) (ReplayFast.packedGroup 6 0x9ac1534b299bba0c0c18282f9165142ce99392d50d624b4a858cccb089a334a855c62f214f338c850c3031991426e5dd836519a9423e03c8290a0a32eec66a835f198140de81b9050a11b08b4a6c508b9c360bd46d6508580d2132283ecdc105ee2e72801c0b1200541ee05a80d6a0f32e6c1808e3ea0ef49ec16891d4a0d7496c16891ce8db7254435886daa04f409c18282f915e938167028303060a2bea834c0451ed5419e07a80d6a0c34a0c16891d6a0b30c0c17c8d98a0af152c7795053a0a60c0c17c8caca08f411c944505399aa0bd465b408ba7ae022a60ecc1d24f5414693182c323b9411e1629260a0830b149324f5d81ea3d7281ec38f01b11ffe3ff8b0490ab17f46c388550c3d40ee1629198a06f0b4416291d0a06b4a0c81782d105ce1a9c8eb4faf8fb208b47d7503396e240c61808e27089e38e2817d283058a497a815c22d1ef540a63928a8e9f17083c7c582eaa04f2c1417b8cb686530ca410a955486531f1c3e287bf043e0ca41ae50239c720bd46dd4ddd9bba2d8417a8b309c0b381458246ff80661bfa03dc6a10f8e1f141f68077003601ea810c6b125d1407e0d29440a03b407435c86b524ad407692786b124993df61c183911a5e3df46bf501b8f621efc389875ca033577441450178e4a058c9f147ff8ffe475c083919ca0271f5c1178592a02318543a9462f8c5e3542801c1db01a53fe6aee89389fdf1d94485407b80f653949bd82ea9fc74cd413c48af90b622bc9cf4fd995e60bfc6494f6d81e252f27b5c0b103b6036a317cf6d0f623dac1c18391071e0ec49dd8ed70442090431786331f053e2655e82ff177d3dde67d82ff1619320e19a83588db7320c944462f994e18bc20086db0d6a1ac4940462f97623e2436d8fd90d6a1efc7bb862f1e813dde7bb8c97185e32845798767034615d4440854b293e23e408195309fb3466c06c91d3020e2c4a7c4c6db0d62467c64b8c2f19422bcc0d1854b020e527a36dcc97185e328457987670db53dae7b68f6b0c663e227eace9f012a2f1417e8bbe9f8f4f0c0e9c1a303a53efe69a8fb385fa34027d7d59b2bb60eb27c4c631054e0a7c7c4809901363a7c7698f4b04fa3dca7d4cd4305fa0d7c686827d1a453e7e1b08bc09f274d3c3a6928a9f233b4c04a8bd49f1349d435892728c631ec43df87130c621d727b5cde71eda3e447b58bb1047e3cd40788f889ed732947b592750d6a49ba7c8c7b10f7e1c4c317875c9f1f558c55e4f8d821a3ca27c4c0970235039e073892c9f073e0c7c492889f170df405d94e49f131ad49404f838d62320a7bec68d27413dee1d6910311253b861168ee09eef0d8c64a4f6d84d6326a7b5c36519313d9e44b83ac9ec302c41c04f5d81660baa7a9c20703c61d541754f4da8e6164a7a5cbc5060e2af27a0d54d16413cd664c82fd19253cb611a8ee09e2f08ec06c4f0d992a32941b18bb09dff08540894ef3a89e4ecc41b4ee18fbe529441b4edba5d6021a76bc24527753b4e6a18ed1860e2c82766d2d50e9a4c52758d3bb1d5b078c06c4ea796420bfc6864ea19a1e0bfc5914e9f9d3e0bfc17e8b109d3f33fc1838b0a9d2307ac06c4e8f82fa09f41ad4e8581360a9a741c27d297d38067008b129d031c943a94e7d91fa1c948814e23837614da702c30119a938061838d349bdf113c6ad4de795e60c1c64c4dbfa86e164a494d49905d523fe07882ea8d7723fc49486ba9b432c7c6b2c2fb1a1533ce67b830319ad33be0788239023533ae05980d699071ae49414c1d806e1bfe02f8d870dfe021a608c04501ad30362fe861f1226246c34088a3268e0f2a5fbc7672a892ebe7d783ca96f316b42d58b78971308e408941c9824607225bdc90b12721d425bcc2e7051e006c15d4b7785ce0ae25b3c5cf20d92ba60648da095971ee47414ac18b9a407254ec5cb1ed92a3e3e68bae9517172c8104a718b9640c24f8c53d2b15255e227955292ab173c6df4951ab32564a4a3c7cf2b1d24fe11495ac926f1f44aa74935abbe4d6225ac22909690f6629f83d8924700fc13249198b9e51ba48bc24d1f05242601e83cc920f172c7be48f7874240f2479c2410339235e07c931c9177150ca48458f8aea163a45cc7d71009186e2ee861a8e870b2c3a148b38fe24eea44cc0351e1912162548484911708f4aba4881845253da437c3b513e109461288954908b0e8c4a34843849a24fa41bc7df113117fe02485fe855f04f415748318afe4cc240dc203041e04623ffc10b021a46223fec9e705ea27823fdc017003250e23c2c5cf12b11e063588ca28e93336c2278ce08e87028432182ac8e4f148c2114721a9ca0ada302c6050c0e1f2236dc54b27d11b66392834e8d5b0a742f282a48c4702cc057933a8bff0a6c9ea45a9836614ca2d3c7bf0f721bcca1c450d86ca0d8456044cf847203bc10f44c98bfa09e2261c58301e6087a260c22d031912d629f9484895723cc46b446b88d614fc635844d18cd11ae711844d1c6d118636482a10d260a4a212c6990b8d107e07284510d0a10e220ec0b3057910563f693ea881b091c08c440b846e537404a80d1019e4ccc0ce43e59aca1bf46bc43d9834a074a1dcc22903a1074e11481d286d7089ca4b434b86060c1c58e433b8fae561a131c4291c99072e2e6874d2c1d072636a831883871f5c11793cb2b55)))) (q (q (ReplayFast.packedGroup 6 0x411e5a083011ba941063eb8fd4a06b524c2605031911e20da7eac22f2b3d3ea63ed85928b171f6c2c541cd844607340c64f918702349a7b0c5550a69380e70195b49ea734fc5e2822f178a34fc6898d371a861f6c226959e9e6b2ca474f8b1f1acb35946a04ecd978a2efc17e8bd297bb3b3417c830317b93b365fd82f517c5256ead880da9187010c1e648699db624923a3c72506c61d4a35dc7db0d76164a081c0f328c901ee2d9807b04ba040c4ad80991e69192e3258fd51f2209f47cf46b7889a560a325c3651f51070601a889900c24e6a081c95b00f609743d88f610c66040c8f782a7053e0704173820527762ca2081c95b00f63d840818d5084cf06449ad875084a304340c8410382060b3c16686332069040e3d8903104ba16ac3df863302061a847a9808d053e4eec149820506b2070412886b10d6a172490992a504ce212442e8743086f0bfc5894251a06a172401d9323109624548209313086e18842fd8250886f0cd4766425187ee4bea081c6330b5a17242d586a305aa3d4c08186b50d620944173921304ce212442e8743254909462e492130076099c42488510d02228c2e492931e2e4be41f983cb25cd040e2d685ab0d460b5431987b120620eac12e85c90d060a7c1d893bb05ce088481a803b26462124426884b10ba21a448a83090216040c98990b3228644fc95386b70142094415685a10c9618843a3890f1202230c2c984371ab140c612e8e01059e0b34319903112a141060858b12a06b487c818c6b924291c5e38b85f29fb30c1c5894f959a6e0c1c58a4f61a07a01ec3d88f61059e0b0459486a11f2a40c402280d901ae02cc7ec50319f2a3d8459486a100f60b04167895b0c6609743d882a105ce03647ecce9103c64a9c2cc90329f2b3d841828f9386062d527b0c95b1ec2354474f809b008a18cc06b8f5d216618c674f827d1d5a3d2c1b186311da53d864ad807b1ea7097479ac633054d3c5e3018f949d5b344c1838b0c9bcf225c41b4ca3a0a63cd46514669807645ec334495b99c6379c64d895b05f2558c6574de7a14e326a6eec303216133560d1838b1a4d30761bd834496ef1d94486495b92b601ea0e8c1f503a1256e31786a10a1a1ec41d893bb044208ec31782d50a1a0e0c1c88b770d5a256c16782cd060a2be45818b090fb6569a4adcaf3183a328464b8ca70a9622040d1876711f2527c9f4888512b653d24a3c54b1102509c4a34c1d95e6114464e4b77994633a45828cf9198e30dc67a82cf15ab113c36dc7670a9652d2356cad5060a30ba317d0271fb2328a286ce051bce328a03dc7b10c5e1ab403d850d277608141358c1d206e1b6c0e0c5ad0b561efc03882e716ee07041494c1d8f623c5a286c07b0d5a0264317850d00f609ac81b8b2905ce1b6e319829e8a1b01ec35680990c5e1ab403d86db0c6614325bcc303060a2d6249ac303060a2d8a286cb29053e0b9c49a8ead04fa16b47c1903501360ff42f98b290d4201143dc87b10c621c5c19a850d0b3207ac06b8f61072d14368188b810a1a2d8249ad27512530b1492e46db81320a54594804520ce011467582ea80f71ab431785ad0f6201ec49a83b127763b5c1038241204e24a420090270d421b6c6748b0519ea113c83049298092508404e8383125124d620090531c0a24d481b90f116f203c47c18119047e252c82849359c0a1ec43df85ef0eba0cc460e893506ae025c66149358f7e1ec4702905301e21ee43e2893506b2081408c4c1d8f7e1ec42f7875d19e60cc4702905301e243b45bc83570232381403f823f216633546608bbb06531f640b1908c80f71ab43d88329080201ea194c04527763b5c12093d3125501ee31786ad183a01142d885ad0f8e1f147029053021e04447c1807b1bba23fc7c5841d0166087c194933320a137767c18e0516f2377404b909b0e2633ca6eed0470f621efc3ae85f319e63e4c3a6904080f70b5402285b10b9216ac3e387c524ea49cc162925d16f202cc7c59259043e17f40bb807b24d6187c03489130d02132260ec5ab0f621efc60e93bb1dae0e3c7a99026983b0cc43df87b10bde1d7402285b10b561f1c3e28e0520a633cc0878111183a377405880b3043e23fc84794cf2142426a6eec7c70f8a1efc6ee8f8b06ae087c9998cc29bbb1ee43e287b10f7e24d403895a2983b3814088810f0f7e1ec42f7875d19e6414c022807f0b621f1c3e290b31bba23fc7c580b3043e05849998c1c9bbb42cc3df87b10bde1d74679833100fe1ee43e28935299e0d640b08c1d9c362eec3ffc7d921191ab631785ad0b561ec43df90ab21be4eec10287ff0d5a37742f2903705ce2ddc15d837b00360d6414947ffa1be1ec476b83b1204e1a8460e85e50ffe0c145818aff089a418260ec7b121be3b5c81382d50b9243ec3ad903712a243c45bc906b1b0e17f43408913203643f43a693290bda187c18286b1183943f6583830519ed43ee2f787bf0f623b5c9dd820504821d7487d90b319c543ee87d8bbb19ee0d8c87b8cc0a1f70c145838abb06c62bdc87bc33106b143b6876920305864a72879d20505a24b7a878d59724e943b616882c523c9437e08b8e0516521ab4173826b206d42ae3d890ab1e2f4eec76b8f16a1ab0c1458050c5960a2bfc2268b029ea7081402780d31ea60cc400d8359052142ae85586331bbb) (ReplayFast.packedGroup 6 0x1c94acd887712721d441f283911af5269626682d5193622bc316895b09d60f5c28ec7d50f7e326c74787b127d64eec11082050476164c27388f908ba11f447489a517962e845e78549034a14743b2839117ad26967ea8d19187634740a2901e92b71efc74784cd0f624fac34d869f0d420b543419313141e1f6c50889a1089a2854117826f115e45c447c88bd083e10e48ea80df254e171c00c88ff01324e9c059895a934326844d285c6942328ac51785c6941f283c50885c6a627286c50f85c6942b2854a0089f91faa268250ac9a51faa27f2509ca13142a171a97dc32106b14a0e395816b0f721efc471887925054be619094cea5d708bc0a2947328694ba60b281c32b0e125c7a652a784b2095c47f528389ae54f422e83110de5162e7d4858b286a08bc2a38ba107262f5a0dcc52f03721082927c391194d47564b9896f0b8d333665982f5199940be59082fb1a192dd65ba8b1c9693493c817462d969201ec34a91d525062d2403d86970c5a2bca742c7670dfa1e32316c62d04d63a12952c6a7057602dca6951d58b5618ac8ea809709ee17a4a32840301de0fb2949c097022d4a2e3d893eaa5071ec49f58b48a50315246205165a2ca2c4a932c0b70575498e6538cbb05ea336292dc537041a139a927c2cf254e0b0494152178f623b5a230c11708c2485c8f7c0110036477e11c80da996b47bc65a4b49a49e477c5a4807b24b618b436285eb23b9496e03d925b24bb0bd4664525b8d2e32ba92cc36512b9493e3d88ed716914936a8895d4a42f046c0778460a4271d9c486520397660bd45db51ef85ea334a66bc4a30a6d32e665c82f519ad47963b1827304e9477e5a4807b0c5647542f58c9b23bb026415351d58c561b128e8d4bb28ed473e0d19016a33f32848c38c9ea33b068c0b19364a3370b048d25199a3322d5281bd1ef206d45ee44983ac969301ec34b917b16922c4c8ccc2f516552d265a4917b16a9461e1178a8f0dfa1e9449b517b969201ec34b917b22ff0c0417b8d98a2f72d2403d869722a945a62ae94aea2ab34d417d8d009a0734dc17d8d02a287343c17d8d44995b2efc17d8bc496eb34fc17d8d08969301ec8a1862d195a1b1433a9155108a1a5c5898b7316de2b1c5958b75045e1f5c1c78ae10a960e0ca428b4911f22214ad7501ba2a21d426d1c37b057132b603d91430d2a1a5c2d68cad05ee09ac1c783b107060ae46d180d9203653326d1cdab089e368a80dc0c518ad32b603d91430c5a1a5434b85b30b6216b42d587b1195a09ac1c7901b07624eec153829f07060e441108203040e01c415c829322d245946a751699a9e45e406c86950f7e45a28bcd1711b02220462751718fae164a8b4c8f9117a024cad180c1080a57346a35165889e351a2c6cd691a6215242c651558c5a3a9c2f386c4a297353c2778d4a995b01ec34b8d0095e732b45798af505ea2bea656d5e106020bdc656501b8c52406a8a1c07b0d2e450c64d458d834616341dc514395fa0bdc65747498b0a1d223c8d5110f21040e04b8102a27f2ec417c8bb29e2f2ec41828aba95ab05ac26b487f9eba539237fcb411bd637e46e38ad518c50ca66bc83631a3d020611787db1e822bfc35d8081060a2bdc0b186b71faa02ae37f8f4c810308bc3ed859311f222f42ba8af313be278c64a895701ca107c1cf81630d6e3f544038f1700d23d340408121015621fa03dc32921f601ea89ec44f19d11646a1f8590a227444c6bb4defa4ca0b0c8ef4c9d9bde2c7a57fcaff060a327287ecb03060a32827a0d0fd1e8144de9e294848c3b0184afb861d010d44c61978344a24b484c3a69216a24344848e982c123c9448616682c324b9444e5ca82f71b75443e57682f718b94436aa8841ea1f70e4433e4ea78f621efc3ae4b339d4e0be41828b329eef3ddc17c830516494146828830505fe3422828cb2f05f22c72457c8af1e2d0d2e0b187d52b06562435c882f12823a02194c3290696338a194c34b20a20ca404c809b21f6441e567830117f543ee03d85df0bce1ec43df875d0652414404c8b290d420d2c03f807b0bd6177c83c9107060243ec88684ef0ffe05945c6510d860202645ca807f0bd6177c8868b412066560a886d0b11651441e1a58e1aa1f742c46adc36506be37da194c34b20a201ec2f585df0bce350404c8b1f05f6342c04c8b1f01362f4c03f8d5b1aee0ca42808d7c86530d9485883291a41356e3508d5b0f621efc227906b0eba35f286fd391032142866bf9057189941ae1b28ee086970d2c835834b19911aee2268631845e1aea1a5c34b214243ec18186310a023b4a318d0fb06064284325905100fe01ec04d863121be3ab418183291e95440e1b08e80a1f7428469a90f1860a2d5286fc5eb0bbe42c2318c5eb0bbe18c414f464b96523a7a1a5d05100f617ac2ef85e70f621efc1a590a10c961d7449a464b860a0c0c5af8b290d422d5c03f864b01362b12325c44d16520c14181958321622ce21a5d05100f617ac2ef85e70f621efc8508e9f0d423e5486f834b0eba113404d8f4b0c963b8286fc09b1e9601fc3d887bf1a7e437c3ae8ed2a1bf2c442298e9f2b063ab4858c27d053d428604c90508c97192c14f5051a0a2338c850830320a2326a855c1630db142868288cc8a0d70c0c64d50678a6a14bc0db940ca0a301ec2f585df054d)) (q (ReplayFast.packedGroup 6 0x2c62212c30916661f543d886a50c964fac7c4862d0f7e414411784250b2623e444288c51eee4eec102823b06b2285418886a50c960e441c18ea12b6e252a462c22f0faa164c47e893d0d4a18bc1b18725069601fcacf826f2a3a1d4a212c44d08a625c458a42498d3a10920eac4eb03170c24352864b126e4ef411d8a150492414446285490f624fac7c481450fb650d447d93c30772068c11081d511fa20b44d089a52b0a062c1c18107161d285661c82ff15ad269618486a50c9618bc49b93bd040a1efc1ac87b10c760cd43ae49a189ea24da4b8c69d0d3247524a1c1a3107924de18486a50c960ec418487b10d4a192c9f58f890a0e0c2459988c50d4a192c828822f126e3ddc1b18725151e250a49bc30916662314352864b0f7e05f41ac8391063a3a8437e89370ece252e67e82ff161d250e1c88ea0918b341417f8b1691831eac47e48bf915e10e2438c7cd0dfa1d42184c69706123542432c019004e036a124c2492779216623c85a886130c2464d94cb1c020ec418447ab927a4a0c37a95868e571ee43df84750e1a1bca184c3091a9d0d7613e835d11fe0cac20e451da50645ea28dc365045a440c7b3894289b31bd4379441f84de3eba194c09904fa05f447f835d0656107408b4309993618b418483290a0a1a6c34f872b13410ca61848329083e136428d80f119361a84226809928ca2f2228dcd350a3a146c6a9451d8f7e18b4350869f0d36326c26c851d193634543df864984fa0c841ab451da54e283c50889a10b8e11347418a0513fa146e1b08f2c89b3326c34d869f0d4218b43df8ed31f2a3d2c26c8e831d5a1c9422687db0a360c1c11a836116323ea447e893d25061bd43a8451b873e11343ed85750f721a0c5888d3b046603944ab816b1f52101447e88f911c6242c40384d7033e146c22e85178a6e34f220fc3090d42107c22684f71791107e194830919361efc27b8bc517aa3cb41b08e8f17810c2619483090a2e107cac287db19361a84316851d01e2192422680991a6e345c08d835f0472310c97584fb1aad1926953863b0c92162ca004649940a27f41af8f2c8a3b326c34d869f0c5a1ec43df863b09b21c243ae44d9a3aa0c1c5018a050b8d107e27a83098fb60ca435085170da20c2435c844d1a6e357468b8e811bce250a184c51706521b44324851d045e3ea447e893d0a2e561419486d10d420b543418309045e3ea447e893d10f2238c47c87db0da23d342ba8ead083e0e7c7ea87251d021b640e1958725d213644858619210a048c3698859124e21c47dd87048a3b1a0c16a86a119360ca428b84cd083e03c436887db01321474226811b1a2e08e40b18c4325d613ac6ab46d19ee6581a28ec3290a3a19267968d428a3b08bc7d488fd127a1a0c16a86a10652145c2668309083f3b4c7568363083d0c2607f8ee1061110d60b1834b01573f540558e80861306043ed83091a263d4c432834b1d021a046c3441f845e1f6c2ba8ed31f2a3ab439286b7089a0e7c0b18fa91faa3d3447e88f9049e22bc02f8033127a22f4485841f086a021c74087510da219244b8880d0c32185c4234517993609f431687bf2a4e0d5c12c82e906420c74a00802729c90dce12d83c30de2171a194cc9b0d361a7c350862d06e60ca428b851d26261cae31d858a8a3b326c9de823b040656cc3d893eb0d361a7c350862d0f721a0c3ed872b1792268455e8ba10c763a9c37a87070dca2f5c4ab9549080a1472395cc9b277a0884316859311fa20b41f29585277a08ec110869b0d3e18ec27d8ea71f6a1cac384807f2802284c0c5814513791cae7538729867e0a9a2c5c7091d4d145e19486a119360f943d893eb0a2e2f446ac8d1f1af256142c587d50e4a0e7c2bd87b127d62f4434180e504560e3c1c88383189635ec696858d8ece068c9f1451786521a8464d837307ca1ec49f586830aea1f6c28b8d7117aa35746918165045e0e7c395859311fa23e4471890b09ae11742c68ed7164116362ba87b90d0603944ab8807080a146c0cf85371ae9145eab187db06521a8464d837307ca1ec49f585170aea1ee43418bc917822af45e6839f02d61c9411980e50b26255c47e88f9080a238c485880709ae146c0cf845d0a3b14dc5e745178fb60ca43508c9b06e60f943d8822f0b2623f449e93bb040628541178593120215d43dc86831a2e346c58681c30e46255c22e84050a6e347428b890f073a0e0c68843e5aa6a09f44a5432989ea0ca464d86a106e61ec49f58bd51af213ac1178d69277608ec1c18c4f028a1632194c6a119360dcc3a0832886e70dcc6ac84510e522c721b9c44d08a61ca458a432999361efc74787b127d61a841f2851d17a2356468f832906e6162eab18b1c86e71c940b1839f0af61f5434180e50456107c45f88c5118221e441e87ab0db20dcc1c18d2c8a3b0f9464d87bf1d1e1a8428e858b048a03c4a54458b8f624fac27587d5134a2f245e58abd221a162a4d2c7d5045e164c47e88f9127a22f44d28a1586c6256e7ea95832a3e3a0228ec3e50faa1ec49f586a109d614745e48bcb0b1623e445e841f1f1d1476275956319361f54117859311f222f447e893d07ca18b44ad87bf1d1e1a8428e826f134a560c03f83632a3a3a024d2cb0d083e345a1f2c7d519361efc74784cd0f624fac16a88af134a2f4468f832909d6) (q (ReplayFast.packedGroup 6 0x311c1ec8d6c94332834a1c4a1786ca3bcc9408d4893c7062c6a842739452062c184862d0d061efc4f18d771a7e286c50f8d7b0d2a1f641b2822d287235642bd8273071234b41d6888f2bba1c943918d1f1ade27fe0be92fa84e715ec3668d3f045a0d943ec839b1af6342450c8a1d0d06312c1d68893112a223c43c893d10c227fc68f81630e4a3ebc36c88f72bba242c13981a10ec609d437d875093ff03ac3dc86830f7e0c8497d835702c2083413788f705c6068c15483811a59278e51489e313ef0d9469a49e3946628a40c583090c5a285c4f18d510d222f041c48d350fae15d434189ff13ee27f45878a0093ff1f5c2ba89f913fe2c3e3928b1493ef062c6a8862d1a6a1ee4a1c8ef3179214e442c49e3942e28cc514818b061218b4587869117821f5c2ba868313c60e6c82b8c3b137a26ec0b18725287227dc18883250db22fdc61e49f7937626f4a1c870d0d061cac2d38c4708f24a0c5bb8c4893c71f5c1178c3f13c6152c4fb4a17946628a40c583090c5a2c6c6a8869117821efc4a583890fae15d43418d3517960f0c1df8a011066285c41b87232bba223a5e5c7b90c5a1efca1c83210e1a1bcc23c8bc99f823bca58dca33145210e40c583090c5a2c3c3488b1b178328949314b1b8c5a1efc58d9057137a26eca1c8c2f25f6081458ec2152a352c6e3eb822f0f721efc5018a05187e50e42a583210e1a521439586f311fa34ec22e88e32b552c3e8508d40946728a40c583090c5a28cc3488b0f0da2289458e4b15abba40c2587c18b145228cc3eb822f0aea18b434187bf162a0e245878365129628146a28d391a4e50e42a383210b1e4dc447c8b1b1a752c768cf9262962b062c5148a330d2a1f5c1178575061218b43dc86830f7e2c3c1b2894b19fe281469c8d37187e0e84a1c80eb286a0c8497d88f906ae0584106886104de201c17181a305523e42587c18b145228cc31686930d222c3c19093710a0d2c3e50991870a3128ce6a08d7f1ace0d948c34a2d842a046a514c7b11dae10e2512c67f298927ee4fe89f9287127de47e948492c73fe4ac3495b842a046228cca311466171a21cc18b0612258c5ba8a0f144a10e44fd4517845e45c4a1b895a88730c244b18a0f144a2dd41178af3031618b43418d650d2a340c072844f22e223f447c893d117a10e428b86d113ee256c17d8d128a2f0c245128b75045e062c6b286951a06113c8b888f90fae1a0c4ab840501ca15d431687b90f7e252c514836519fe28141d0943925f60584106817d100e34ec0e1845d0a32145a514c309144a2dd40c58d650d2a340c227862d1e5a1efc4a5822f22e223f449e87b9140a50e497d832102fa34ec0e1833b09b3117426c4a25995a2af2507d02f1a8527ee58f8b110d2a459483549f7845e45c447e87d713ea27cc67d94391faa1eac45749e390f2280c5028d132872058c3d586d91a76277e188872a934730fc17d8c3892c7062c3d889631afa28b45148b211af21a541198d5d089e4eec11d8c4f07060e446988d810d1a45e24b1c18b061218b43d886830f7e258c6bb8b1d1a12286c50f8bd10d2a08ac1d094391ab215ec9dd82050476312c1c183911a5a35ec0d187cd0ece4bec68f899f82c61c941b3496383161ec43eb93bb044208ec4b18bd3157a267c4d18ba10d2a0e0c1c88bc917862f5c227868d0b25258e3d893bb047608843eb857503160c243df8963163e2c2c56b869507420e0c1c88b15161e2c8c07581a30ece152ca42936511f2058ca988b0c92c71ec49dd823b040a08843eb818b0c5a278c34a89df06c6258c61d89f713f6345c1c18391089e34445128d2492c71f5c4f186930d2a1a443df894b06b22f041c18321141e50e422783b312c626f45008a258d1a45c24efc18b0fae1ec49dd82210476278c34a82050c5a1efc4ef8a25137a26ec6219439089e45c447e893d12b64bec61d4a2583161f5c3d893bb044208ec4f18695040a15d4184862d144a2f041c183911a66343c6af8d25073a068c071844f02c64ffc8b84bc18f7e252c1ac8391064228cca1c4a2583161f5c3d893bb044208ec4f182050c5a152ca4288fd11f220b449e8885144a0e0c5e0816312b60434ac44bc193f62f024adc7d712b52f0668889f70d1928963df894b06b20c44adb838314020c84a1c49df8f624eec11d89de94434beca1c49e3944228947be8c4c93bf30bc1c1818b249e1f5c117854b290a277c64b89e30d192cce14982a4839f08fc3e387b90f8a1ec4a08829300ea05bca69821f033a030c0cf813d039d2c6e39195dc963316fc3514a15841a0e02439c22f151d1d860a2901a827f08bc2ba872502c60e7c3ea854b290a23f447c882d10f25774485818d0db2566c3b0813f00660c6c02f8087102a21ca4d2c64f0cf1268604c82a49297095c12d835691bb196435341d183a20632250d5ab094223744704937abba1d9c462c9490f19192e2bc88bb0eca23ac4884515833e14da212c8951072510a0c5c18b06121ec476b8fbe83ab193c33d418b831613ec0c583090f621a9432593eb1f121a0c59987d5129641442128575045e075449b872302ca26847bb839f06c623143d5890d0d72114c47e88051d022c2ca42894105b614e4100819f0a2a4edc58d49a186121ec4352864b129610944b8c7bf2776081497d494b89f2062a49bcd0705fe) (ReplayFast.packedGroup 6 0x287c5ba8d3f194208fc04a840b05be312a205c7bf0d221a4c98992f91a3e0d8439287d90d2a35642bd8d0907421ee4341822702fa35ec385838b1a5a068c1d68893112a223c49e87ab11ee242c8818d6f02c21dac30a819d1ae60a9c19b8942869b059c0c582731a920c24316834d13460d842508155137627f44fc88e708163252250c2350fae0c243df84a10b86171497c8c3b11ce32542a49435047e025447d93c30df3073c14e826928ca0854adc851982a20672250c6930d220c2431687bf094227ec28c823f012a05c44a594cf033a50e418e813d137a1be450049a38c5a0c240b3818b04e635241a68235134605544dd89e50b8617144f9840b11ce1c945478395143927ce1848235192a1c94547839524c527960b3815504e6062c3498691061218b42508519012a503c10a94649377055411b86930d220c2431687bf02e24be40ce84a1012a14624d1c62d06120d349408ef290c3095c12a829c8a3327942e387fd13e50d363eb85750d261a5434887b90d061efc67f8a03140a34dc1d085c725f2344c392851919320d3461f838902aa102c6938b1112ae109420288f9121657743b58d4522d234f21a6c7bf14061a4c3488a050b8e4be46898cff0d2a34dc07583a10fae15241a68d450716349c0d1936502d6268a1a6c7250fae1a0c2ba8cff074250d447c890b10c223f447185490f721bf449b87651a4e34f419281bb07020aa415d80bf05c614dc1a6845d08fa135c69d45198f7e280c3498691140a171c97c85750d0626ec1c48519072a351228cc6fd0a3126ee3df8a030d261a4450285c725f2344c3eb8c3f286a23f43d589a389ee34ea4a1c47d0de5239e67d82fb1619164e31c82a6884b08cc227859284e74a2c0b3418b82ce062c18487b11446289c6be8d771ace4fac6518d65163e09cc62682df82aa102a139c095047e1ec49f58d41046a1f5c3df94350a9223f447d893d278609cc69081cf2a3a440a139c171299e067418e813d288634ba0b3c167178d05f6113895d05be21c20b3c27309f20c240b38d0d031635f434a8d5d01d618b45178a2b28721a441d082730f7e285c5078ca52ba205f46278563144905f66a1822d048e35a42bd814513fe1b446918a1902c636040c68555105235d40d2880682cf09cc0b3817d13c618b434895d10ac619fc212417d82fa0c24325d155162514663e68cff1a4e344c1d087670e4a2dea212c1eb0d8a100408b417d871e059e13984f9142e0c2431687b90f7e278c34a842502ce0d947b9894b19fe281461f8d3728720e8407582230af61c2c19092fb26e21bcc0b08d3b08ba0e2cad58d271286239a0b3c42504e6285c4f183090c5a059c0be8c412ba2155429c86950a3205144d1864a8a33088c34986950d2234e46828d57142634646b1839b0fb203ac2bd8163034a202c3d584ef1ac105f61398a1713c610940b382470c5a1efc4a5817d137a50e44ff8c2e82fb1a4434982730a321efc4a595d10a7218b4111814502fa268e3ec81d08a3309cc123862d0f7e284c4ff8c9e82cf278c34a8309145214640a281670c961f644d141d1844607441d649a3828a088c1d68893105a06340b18d1489431a4c34883090c5a475425082fb13e5192e1118cff1a6e344c1d080eb0af6058c0c6882919aa201a28cc9a315ad059e18487bf129628a43168223028a05f43ec84a125f605840b344a18d261a44184862d23aa50e416dc2fb13e905f63dc87bf140a50e438592fb064205840be86f3031a34ec22e82da884b285c4f18695061218b43dc86830f7e10941b28f7319fe280c5028c3f1a7235141d09439028a153437e87cd25f60c84106817d1a761c8c32584a11a7a11741cb85370ce20e02212c7b90c5a0c2450b827313c61a4434a86830f7e10944d18c3f1872310c4de89bb18a2311456b839b0fb208b4075857b2872091c617956713fe30ec0b18725161e21c2212c7b90c5a0c2450b827313c61a4434986950446109428c82472ace0e5c5198d451ad634943ec83ad028a2852519c2231466051469c8d051aae284c68c839b12ba03ac2bd832502c622541c0819f040128ce1118a331a7234644ae8a1582c640d228cca1d1452051451944258d261a4413983090c5a1efc4a58b15048e574429c9567084a498c28c89ff963a4bea212c6930d221efc21281451a72284c97d8161042a538c3ff442584461a4c34887b90f7e27fc509842525f60c8450a49ff8f9a088c3df89fe884b34e4695842512b92c563df83091296088c3168a1d14521f340a289ff8dfa286494b8a051a7627fca1c4b0f928224e410088772bba067c36c8c3d06220e02519c7cd04461bf450c84611a2528a669c8d0505f62c5a50ed143164528660a2822d0a9a25740e8c893112a20b441c81d083431c940b183a10f9a088c43b88071216566c36c81a123c9285e1d8827288c3058c392901a84e72f1c1398d5288731a44512427384e6353a16dd3912b5509ce139839504e628a421c862d14321b4469a82db142e287462083090f623bcc64d85390a7e18e404c8d4d08c2045c9db82691ed528765068a0928710b6e1cd822f0aea062c1848d0b189a34840b1838b106e3ebc697888f05b6068c4034a198c5a1ee43df894b1a6a278c50b871914320c84379872b08ba11e41b288371936224c44a809911c620e408b95ab0186)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3b245ca83e5044615ec3e680e51bea0e7c392816307061634706441f8446051437e846087b3558c0b3830501020f6420f83b113110f661ec83e50faa059c18280810d421ec434183b127762df459f820304760e441c1857b0e4a2bac5cc8b4d2bba19943b389490f161e3c37e85390a8a2e149db8b8e883f059c18280810c5a50041d8898a87b302041d890fc86bb0d8c1b28dd4815705943ff40818d2e1a6c3df86f9010203c405583d918561f5c37f8bfb177602641ae811b022e2fac101823901860d845d6949d1de6308c29c8549276e30621ecc0ab010203c437c86970d361a840b387b90f7e1bfc20f8e3f19e61f7c04c86491bee356c0b1811b022e080c11c80c3191e4bac41b8eaf112a20e41ec8ec508f24efc29b441f8156020434b841f0132338a20fc6ff01561be434b87bf086a192420f83631ab6375220fc7bf0df210d432487d70dfe02ac04080f10d2e046c08b82391c36378420f8f5d01b6146c134899488d714e49db443581560dde34b8ce28697565caca40ab82ce0c0c37f80ab1c3909d616782c1245d02ae0b380ab06061bfc5fa41c386620a9a055c1c30fb6059c181808101e21be42c286970d4208bc37f80ab0d7211346ee8dcb01320d8c740811b1282080c11c890118ce5214a1a853908d64edc71040ab8dfe070c0558167060604fe1b18dc88157020416a86a101fe059c18181c30dfe02ac04c87db0df204fc1ca834b04ea317a1a5c22f22e223f449e87db086909d60fa822f22e223e444288fd127a37341c58dc3034609d4188833106ee0a9c3d2901083eb4bac0fa86da84eb13643958dce827f059c18180ff0d9a0b543dc8683027e09d470f822f22e223f443c88f90fb60c0c2ba8665230e27c43188617073e1c940b1834b2b3e1b644858f4d1b0e048c42b8fba8c2f37346e8855b10b109d6117917111fa24f443c88f90fb615d462f89c9138e31b41cf872502c63a0436c890b2bba3d3430b861902461d8c13a413f845e45c447e88790fb60c0c09f8dd702c61eac36c92eb1c660c443958e2c827f08bc8b888fb12621f6c18186830cca251c2a5918713e21bd4aea86b7027e0d2a35bc7b90f7e37346e88dc308f20c9437940ab845e45c447e893d0fb6332c65e8bb50d6e058c05541c382ce0c0c04086f90d361efc0e19563176e02641ae41c38fb6059c18186f90b0a15d435087b90d061efc11786ff0c920c846ee917111f20d5c97d937105ce083466783810e46070c66295dd08ba336438586f289b308bc8b888fd127a1ee43df81c309b2561a1aec0f10236045c102835c8dff558c04046db828a5102040c6970d42059c3d880810db641e467b8e99173630ac9dd83e501ca08ec6fb8c8f073e058c1c183911c1e3b2c0d187d10a964d9236dc0810df21a5c35081670f721ec434187d711821b6c5678beb182a0c043928bfb2776080c11d8bad018a10944ab810511fa101461188e30a6e117423e8ad5183d1b6e46080810b0a1a5c35081670db6381482383632066145a36dc8c10fae020437c85750d2e059c3d88683277608ec36d8b4115da0e7c392836302c64bac5c38383072222fc5a7921317391b6e3d893bb047608bc3eb86970d420e0c1c886ff06c6058c39287d70aea1a5c35086830db6145c227810d1c163a6c80c95888dff37ac63186ff1b8e37e421282c5271d1b6e34b86a1117a33a2040c5850d2e1a840b387b1060a020449a8b8115a24eec117823b15de0e0c1c88b510db62e7a040c167060a0c0c35087b101022b1456493bb089a088411d8ab907060e4456186db15a502064608167060a0c0c34b86a1010238145ab8b39089a25c61b18516810308bc4608167060a1a843d893bb047602041b18383072225c2040c7b1277608ec11788c102ce0c14350868301020e0c1c889710696145c2268ae3027e2e0a4b8cb3d15b62cdc5a2844d0db7199436d48c182ce1be434b87bf1182192470248c18df21ec44b848bf8e4a21e43d5834f13be2e3245ec7d70d2e1a8416a8683084a22f44608cc0917b1f5c89e842501ca330447c8fd5117a22fa040c1670d2e102c3eb86a105aa1a0c1828aff1e2e2bdc226822f010245c43588e7c92cf26ac1b18a448df31be44b380990c5a4a9ca008027003203c408d91df022d265630a82a092ef45c4391946892cf1a5c0b3862d0f6226ec4f29401132a27a44b3830514a20d8c4db496792ee0d8c4b349e98032009c0b3869712da1ec49dd823b01a61a6c316838307220af44d290ec932b2adc182899493cb096412b82eb040e4eec4f1c9e3131e0c0453249e386060c144bf49bb8d2e1efc1f286ad280225b64b68a6713470c044c9496d86060c144c046f98d2e059c31686f9254e5004ab188f793de0c0c4f446f98c5a1a5c0b386f90d2e14340b3862d002e09640128255071e0e4406989a5206d1be6a00896d060a27ba356c25904ae096caae44a18d5a30da205cf4119ed0d3667c830516110c2686a8cec82cf18b40b389e3193618dc3df87b10eba1a4436287110cfd062e0b894cf033a0cdc153416782ce13f40c5427382ae036a0c5c18b0a06059a0c5c18b04e60d346bc8d6906123294507862d0d221a4c5088a2f1456059c20582df189d102e6a187df046a025411f8a2f14561efc2a4943511f64f0c97c86f8869b059c0c582731a920c24316834d1436) (ReplayFast.packedGroup 6 0xe440e8c06f0f623b5c0b381b905ea18b421c8cc8837302ac0408dad00de485c0408daf0c2e01bc04081d10372315c0fa8daa837309441b2822d03a2120c2ba87d9073618b43418a3b1472315ca1c856503720e341d68d91111e1dac48584eb0e46369a241c25103a21a4434a87b9195e315c6d283651de614ec6d480990a3a45a2128c1d1090507d62b195d083a336640fa81d11b56157cae841d18fb20d946d595d10a7207440a28da483eb1f641b28223075a2254480862d0f7207d477984b50a72094230cc20512b5185e34880810c5a289465744d986ca1362235c365143101be037816708d60bdc56341d38a9656bc36c888905a220e40e9446b81022f7c037c46b0102185c03781670c320bdc5b946d9ab5e4cacaea4619810211ac30b806f010236ba30bc16716521a443168af3144a2ca2235c08102ce0e4423586170602366230bc46b01022caa235c16707220bd417b8b5487b3036481b406f87620e4403741a181e6546a037c06f0f6206841ec8ed708d514769df811688d71a540b382f7074218b43d886830f7e2e644c5898916fa1f34a1c857b071e0e0c57593bb169a0814ad7876725f6221c59f872512210f660d080ab01021ec476b91128343059c03782f70156020431687b103420f641c18ed70f620e3c3eb822f0aea0e8434187bf12d22bc44b58add28721d9c9dd820525f62b6c39283632052243457287ab09d62b9a1ecc38f1dae443a0d0c06f015602043d88ed70fae08bc0b382f70c5a1ec430b838303420d8c9dd820507b22d1459b854b271a56ba1ecc7bf25f60d644a59439062226644be95b70a964e320d0c62d07061a543eb816705ee0e843d886830a3a0f640d08b8b132e26645c18b53168a50e407581a302c64eec23c9365040611ac5c941a18fae08bc2ba83a10a96521447e88f910f224f444295af12f225ec59b8b4b0e4a42ac075890b0ea21b7437d81a08c2f059c17b8b9d0a96521447c8383110a56bc5a744798a7e06949b2406f872201ba128cda5037211e412845178a2e488a23cc3c3078214bc51e41b98d2a1a443dc8da9276e11e40dc4517858a4892128ca39287101be3d88ed7015602040b3862d0f621efc03783632776081411d825118a6443c4e089bf144109463d893bb040a080c11081670c5a185c1288d89164a363c3eb80c507061adc0d18d8284a31a443e387b90f8a1ec43df894b06b20d6ca08837325f650e41e089750a6e031451e8105147d01be055808100de094430c8517071e316a28bc695071e2b646298c310a2e3162318d5dd11f118661c78c5c84a301bc0b386830446094434a83830c322cbc6de8db11b1236543e687670af603941cf91ce8c33088c2ba87d70c3218c459a8b25164e152c3b3839f0e4a500ca4246318fae088c062863103461adc6c785171b651ade2a59137127d18c66c18d930a2f113c28b46198fae2bd465d8cb1195232ac2a580e5073e4672128c2231b7637043178b311b161f5c2a58163290a23f428b882d04a101be3d8861900de0f661c783d88c3306f430c83d982ce18b43d887bf07060f649dd894b040a0d6497d83310ff650e401380d32241186611181670c2f36ec6e08b310fae152c0629485070623ec7e38d9680df01bc62e451d8fae07d2241c39518a910d616291ec869f03b406d40ab8156059c17c8081069d02ae3d880811dae02aa1ecc65905710d4e17c8cae869f0c0c6cc40ab82ce0c1417c8b2a8103059c34b808107b202ac21a8bfb184e0c0456794cb177502ae3168697069e02ac28e8247254e03c41ec869f02ce1f1c3dc87c50f621efc27c94cb09de09b4a5881190b3223dc04780db0aaa500401180b11eba120c10f941506a61e74379451d886a020434b8e6e869f02ac21a83d901021a5c0b39079069e0ca226cc1450a86074220fc01b01f253921a7c7bf02ce1a5c286862d13c625b4a00841f069e0c0411687d909de2e34324870b0a3a411a1a7c6971c350ca671c8301172902ae1ec869702ce0ca41a784d907b210d434b8329069e185c1b294cb09de09b4678807f0155185e34b869b0d421ee43418e3f1c821f34713857b048e03c427c94cb1c5613bc08c909b0dfa38c49df87232b0e250449c88e52bba56ac6ff845d1c4650ca1a7c3290c5a1a5c21a83d902ce1efc83c850d12da278ca00841f069e0c045ce822d24b2224c49e861709f22e1a30bc7d90dfa561c2778b8c869f0ca427c834e883f19241ae434f8d421a5c21a83d91c4e15ec720862d02ce278c4b694010a1a41e419486830f7e38ac1a7841f09de38c220fc6fd0f9a1c8c324838906ba258c6ff434f8d2e10d41ec8e2b1c8218b40b389e312da500428690790f7e31ac324835d083e3752194c43507b2020434b869b02ce18b43df8ec715662ac47648e390f9a50041808365045a2e5467a83ad112624f419488790f9a1a5c3df86491bea1c940b1834f0f560c443958ebc86531f3475486fd10e2561c3928ebd065237d22c6c69703a9146e8a8875289b3532c679443582ce02041ec8303086a3864a658cc8886b059c182830316aa0f66ab183d901021a5c21a83b1184d10d61ec808102ce0c141d88acc87b31a5c04083d9086a0ec47634435aac6059c18283d901020ec45cb43d9871e558c1c883d901020ec421a441f8f9a107a21ac6970d421a0c67a8c8b1d26)) (q (ReplayFast.packedGroup 6 0x272609284952859271e24993aa937f55e414849bb8baa173c94449b98ba2175c2ee92f4936f010c9b049ab806e4eaa4d3c4a90f1d26064c0849f092a4b5a4c0d2cd092e4b12404c8092326465424991969013202424f8495237520268d9849723611bc627385068b770134257878e884b0054404432b8da61c1216fc2f5196109ce05880da83af0b9c19541cf806a4e6c132408b92b200dc04541cb8066072a09cc041093e4eaa081c6f1027101be03781cf298901be037809503ae01bc0818095047e10942dd82df022e135c139461da0c20b3c90a82cd20c101be4c0806e890700d430e447b88f6120a368c6d11789266629f8e54932f0954134802c932b1b447cf8bd488c30d8c230497d9cb2152463c44838b4e120a4bdc017004a036a41bc26b0be520d641b883492cf494424992408773069429f83b890cb09ac33d4837906e0d944b341cf839e193c34b897a839f0e544be86750d7a193c3df8099054e135c08b826910ca036c1bb801b039e0a924c0c63b129525f6327897b8cf609ac2ef91dc92971ec43df87118e221d72334c78f0de50dde4a590ca858f0b1c3344273833a0ddc139447b8b4e08b41138baa836f06dc23d4979aae639d241ac835137124de49b8b7286771f5c6df833a92ef026c152496d8dfa151caa54969a3fa041c8d5427b80d209ea4b1c54d294d256e3e693a092af155ca574947845a088c56f493f915e4a5249bce1d05f636ba243c7d712ed04e609c8486921b0554a0748c18e4a0d8438548bf88a6386a45ec8bd20720d941b18b38917b2d8c568835f168522e61018598911322e445e8b2c90c7222443148b9917e0bfc17d8e30911322e41838888917f366c1838db690c7218c5ca48bd96b60bf45c648b99c720bec6dd488985fe3672431cb2f05fa2d7a42cd3bb040a0d6a42bc6b9117120e63dc87bf24b520de4b38361134d20d6535835f14a51a8e2a5924c875b1f741d645bb8b76170435147fb8fb20eb23d5c53f1c2d1e96aab8e788f1f04c40af478b8c160fb223dc47b0a6d1d8e3b186b90d6246da3b1d1b50d6a46f23a4c0f308891cae3eb87d91c711c2e3ec8f7a88f714d423d85708dff01849a546f997d60d845fd46dd9ab62f9236dc6b504c51b663ec902a8b4f08d42d346579c723ebc6fa45a7845208bc5d24519840a3bfa28ad3fd0549135e1028a2c89072fe41118c688873386c70c844d1c2110962dc8b18839f1f1c3dc87c50f62073a210c657084110162b684ca86ef1f1c3e28375816202bc10f42e38e922bf203ec06f00fa0b8c1ba869702ce4a2c702437585c601f403787b127d62bca1b9ccb305ee2c02171c16705c60c0c03e837702ce0b8c17a807d195d0d3e8cd91a08657196415d42e380fa1ec476b8cc883eb100c27b83ec81d702ec10f407d80de140c0b3807d01d607d4180830316e107d603781670f624fac07590f10f7e01bc03e81670f624fac0758b291d061a843dc86831c7e38e48238b611c4e1f5c2ba839f0e4a08cc07284fd084a255c47e88f9080a238c27b8e3102d6135c403845d0a2a50ca075c06f0a0603aa0e7d411052503ae03780eb012a075a075c0eb02ce0c0c17a807d1b5903ae03780eb012a073c0ebc0f128c9074699985190059073e037807d0f624fac0b390591b3d03ae0378095047e01f43d893eb02ce1efc17c8a6514ce03ac0b88359033a04bc08d8117009a56e2075c06f05aa07443d893eb00fa059c17c8e3f20461f5c2ba8a6714ca0e846ea80eb0e4a390416f8c6b03a608a42a58dff039e163a0e8c6592549073e3d893eb14ca299c16f8c6b012a1ee434188f911f6242c9e18765039e38dc14e81bb03170cc41c040eb82ce0be403e87b100de4fac6ea87b100de4fac03e816705f238fc16a90230fae13dc04a82f90f624fac11f8e3102d613f47158395071631ac6ff8549106902ae391893680fb1a5c3d8806f27d6059c31687c70f721f143df81d1015601f4a5f80eb03164be49be40eb8d221a4c3df94cf06e60c4413786950f8e1ee43e2868305ee0bd45ab898101d64df41958b4705560b8c4318887275e0dd45ae81a310622b7a03ec6930d2e18b404d8639054e0a94134829300fa100c27e947c815702ac03741d18c5a10e20c5ca37060225d2055c7bf047e02540558639031502ae3498697015506e60eb80da81570254a3280ef052618e41524081a27e2eea037c167010202ac0dc87b100de3b5c5ee41b9810202ac0dc806f0f62059c76b920283731a44037862d0372091c04c8639298a045c153811b0cfe52c4134834e83730204037862d0d221a4c04c8639298a045c153867f04aa09a40dc81f528fa219406d840328ae006c283870b09b6169c1908b3283730e5436c40ab83a2059c0dc82f501561ec40378ed71c350c9e101950e84a31a4433f41d183a20e5412841f583ea08e404c8639022e046c15386c501a2545c12a84030a0e0efc26d94392b721c2c19385a684a307440b381b905ea01bc31682510906332436cc0990c72045c43282a704d2036c00d82550e321a4c34a84eb07da100c25286da890709440b381b924ba0744037862d09061b6412a80990c72045c36295170806219428384db28721c2c36dc3310b4d1b6603780990b25185e02680db0ac7008c0af44838906074228ed22d24621d34914448380de57443cf94c484a3) (q (ReplayFast.packedGroup 6 0x11c02c807305a60f1c44d88a10ff2229c46988f507c2190458780b921f243bc87f8633032d12be257941a85a7011c03980590bca027c2bd85790932127c249855111361fe41f08adf05a643e22a8c61b27ce3fec7c28ff5007a066c2dd8f42808f12ac0cb804703361542319c4af0e951546319809c832f027c2f2857b0aea27fc7c2936f0327227446480bd8d6a115205cc5770aea2c2204fc5c91082010c5718ae50c362a3c44d88a5114e214c3fc80b90bbe456405e809f10863f0a04fc5b30b6215ec2bb8047026200b404f8411225202d405f8f79032e419205ec57b0af2016403983e1221502e6420861b11361fe445288530af615e44218fbd0172016403983e1220902e62e4804315c6454c09880471dc6186c45088f51136229c2d985b10af615dc2b98575162e00b48b3809f0822448c05e80b9093215440c981bd134d210e1828842962f16cc2d885af0af615dc02384af0262506c0168523013e10448914ae389262c5a420c84122ee17ac80044ab81fe12ac02c80730af615e42ba8ae508ae231c3fc83e115bf44142f28fe4895703fc2d7857b0af215d458c849f09262b7c5728457118e23243fc889d27ce000425583e10bca3f947c284851fe92b7e07f85c90af615d456f8ae307952c6607f85c90dc12c5e1e6948b161d2c568b68f7922523d1c8ac4b0f8aee15e4369846895bf010c25588418bbe179480346e18af615d422b86e1078d12ae020803d008616c42b98ee320023dd47de85eb0222043c8bb86c527621ad482f82c51aa10f3e3698ed50b6616c42bb857908e211a408f812509163e6c02681e7005a03540af816f0332130a1b8c5770af21b4c2478371095611a21b8c5770aea1e1c247854e86df15dc2bc84930da62b7c1e742d3808616bc2d685c9161e3d7c169837106de21042458499093e43bc87f874b1f412c3e2bb857516020f3c44d88a1114e23d432090ef1e8e43fc584c7870a9d2c0624c849f21fe3e8457fc19b0b752b7ea4584688dbf042456f459d815e02d49a444bf897e1672320c57b0aee1904207459d8dbe16748be44bf8dbe45f446387f915ee444425f83ef21d12bd6043881711a11b7e57a8f370af615d436f88ab1196043422b46df95ea3cdc25f90e90af615e436f4af5897e43a457a83ff22f92bd657a88c70ff212fc8748af707e6444257bc57b0af240b257ac59d080245f22cec5750af6167225fd0b9097e3f24020857b0aea2bdc8be85cf15e92bde25f8fc90af615e41fa840122223cdc03083e11162205c0d44af587962274578c8c90b392bae05184108dbf0fc4575459d8d72115225fc6df21d201542bd85750b3a460c25f947d0bc645f43578455118e1fe42bc83fd07de3cdcafb911095df0d9480d44bf8dbe12fc8744aeba2222b9e03083e08b3b1b7c87484bf0b392b962bd85750c362b8e37084568dbf1b7c80685dd0af615d430d8a8f113a232422b83052029213622d88cb10992a3e2bd8575151d1b7e2bd85770af215d412a805315ca3dfc573917d0b9e2b8c79b86b908aa231c46487f9114e234c44e83cb000600149a08411222244bc1df8073016a00b4098812f22c2424c36f847095cf17fc5718f3695cb2b8c79b803d00a615ec2ba810b08ae2b94464829b113a54cc8be4ae5807a15ec2ba8457119222749f389fd23052b8e02980370af615d40868ae3010e017c81f8457119222743c2917d052e4f52571c57b0aea2044465845686331b7c18c4adf8062021a56ec3a70e661f224a5c697143d10363f7949b081a4e5c997826d0c46252c79d4adb8e621d7256bc62d265d2b466f782cd058247c23a2c0150e892ade00b802501ad2ace8df829286ff0dfcaad4aa38d2e4d5c55182ec9557176caf446ed803603d414893568dd31bb437487c8954f12642499284954703d415e4a8f8c361b8422a4a6b8c120a42533d32b06f1227e3e6876729ea4cac3c646e19196227a0adc6e30dc21f220a9c15302b6514a532c72f0e5a171a529c7e928ae1cb4383875c94a31fbc3644a4587ce55c251fc6950fc608e4a5c440d81e21032307c60f0f9128f6aec802d28a601c417842f384ae0bca51bc54108be4c5a517c171033928b65178a2d060e0c046b34a2f945e2d62519cb9b060235f2517cb8706062c5a516cd3916f238aa515cd43126a38fa33bc5ab0ced28a62a086fd25e528963dc87ad0d85288e3dc87ad0d8d288629c858e801f003c0314a1f8c6e1fa4364486980c21ac42e58868943b00cc83a41f18a7607c24ddc5dd137516ee0f385ba928f08ac4a3472b8faa1caa50dc7711ec1192639b864894330d8c8554a178e6e4be250ac77122d1252e022894a94271e6c1a2494ba962036a037c06f00fa10044a54a11809227f2507cd471a9e11346a84a05954e2aac22f8aa293ff177477e49fd8bd603724dfc9bf19c519b646489210cd927ee078811293f31294a3e49f58ba201840e749f3993232941b08c9493e333946648361197d277e64c8bb106ca32924dfcce1089a336a47bc4db027501ee0568f6280df045c03784d7064e1a5403e863509f61b14a8b84f50806277c3c5406f80f60e4403787bf072a0e2c65181670d361a7c07892a710fe23dc2e384d725f626fa4f7c5d928d527a609285d9092650b24f2cbb919ca0d9466449e3a46a48f4249923693bf1f1c3e284cf2af1) (ReplayFast.packedGroup 6 0x23d41e782c320963cec3be85770aea0cf43cf8f9b21ae12742a740bd8af615d435c810b08b5016630a804700b202f433d867f0fc60dc49d4857b0aee15d49df8a151d190dc635286150af615d406c80ff08b6231c46888a710a651e4ab5904b06e2431ca4a8045009e3c2478c8fde86e315ec2bb80ad0c9a105a05ec57b0aee15d431f86530caa431c82580ad082e22d445488c915ee42fc1b880d901fe02f21b8c447142a0dc2223c57b0aee15e42ba8eb507ce3a321b8c57b0aea19f4352845480b3011c25f857b0aee15e41b8863f0b6a194432786530caa431c82580ad082e22d44548af7217e111ca58895709f2016427785011d761bf475c444781b255e422384ef07d90dc62bd85770af219ec33f94b101b2574427785551d0e2afc34a844684c319ec33f86950fc61dc43e487351e39011e02385f10b920dc4130852684bb1abc2bd857504b915762bd85750c82115446488b488d3115446488cf1242246c33385a115390986357857b0aea0ff41308ef5021a11a422d42618d5e0b3c2ae826110921fe457b83ef1e1d15762bd8575021a213444c45278bd217c42bd8575200e1ae41fe825d1e61120e2bc83fd07de3cc4241910a8a270fbc8854469918e1fe457b83ef1fc9108e2bd85750d5e1154468885329010dc602385e30bd245dc36285750d6a15e473084ef1cdd065e2bd85750d72144c085884c817b1ae422d4047832e011c25f837101790f3e2bc857522950dc63cf85eb1fbe177c86e857b0aea0dc4863867d0d4a115446388d111a6214c1e785131eb10f3e2d680b5157e3d1c1e793be86e317ac7ef85df06e2437205ec197008e12fc2bd857521c611a421188c70179108e2d688a711a6190486380b51e8e4efc21183cfa1a2149c1e74469808e3d6402390e30af615d4085845711a2214c23485e529023f7a234c04721c612fc2ba857b0216115c46388a70c82431c468881d11a61fe40cb85ad21ba17cc57b90bf07ee3c244a9904b017e1c9c8688b0f092e0cf47cd4197808e12fc0cb90dd0bbe438c2f28fdf21ae1e1c2bd85750d6a0b3c3368454832f011c0cb84be84bb043422d88d110a63c620cbd0d70af615dc2bc8575032e4344369848f08d22bc446a41978b5e435c0cb90e30bd63f7c12e855d0c663d6429284db217e144c0e3c1c715ed18ce2ba8abf0a4a11cc30dc4ef1cad15762d790d7032e438c2f58fdf218e0dc62bd85770aea1ae422a88c7119e229c48d840f0b4219ba12ec5af21ae065c87185eb1fbe12747cd8485217e17ec57b87f9122619ba0cbc57b0aea1abc1b8845521a2231c46687f911ea2bdc05c90bf093a12147cd4047897e1724023819704ba1574020861b09320f1c44d855111a62c3a30dc5af0b9245b47db84ab118e23243fc889d15ee0f1c87f8493090a45322aec25d0b922b8c1e58551913622743fc88c915ee12ac8b691592216126426d8524895715ec2ba86af08a909762f585c906de226c3fc8af704b90dbe30d83c709323fea12ec5eb04ba12ac7f2425d8b9217ac2a8825d09562a9c1b78ff489571ae4547425d8b9217ac2d7857b0aea097426d8959114a227442988c908ae03fc2ae84ab0e8a50322aecf191e8514962bc85248aa317242bd8575007a0f2c44e88c90216115a292c4ab1ca5097626d84ab04b912be27c8eb4895715e42ba84f91cbd097626d857907ee394c24c8f24832f011c25f85af0b9215ec2ba819704ba00f457183cb113622743fc88a711922bdc0c984550d5e12bc2f58ff51fca12ac7f544afa2b2442c89484ab8a46136c251848084bb12fc2e4825d09260dbe58788d911420f1a12ec4bf008e065c12e85af0b5a17242bd857706de17ac7fa8f471fd6128c2558fe515ee22ac3fc88b71136104400183ca895715e424284db1f0a127c729436f897e011c0cb825d0a7215ec2bc857509562bdc1b7849f26de227446484550d5e456488584db0946394a255c5ad0b9215ec2bb857511561fe446588b7113611541e586af0006104458a436f8b5e15ec2ba836f08aa1abc8ac8fc3090a442a1b7c5af0b5a17242bd8577118e2324453889d0f0a0f2c00184110a4a0dbc88c848521dd0dbe2d68f4721f20b4e1fb8f1e84bb16bc2e4857b0aea3d0c2f58f790d5e115446388c90ff222740f0caf726de0f1c24984aa832f011c30a825d0be62a3c3529388832715ec2bb8aea808f12fc2d785ad008e064c2ef85e505a6226c4528197114e214c0f08f311dea1904021836f1e2a3c7c2918f47095e3ba448b8eee83c32274464889b114e16b42e4857b0aea00dc57181e10c82115c08489ff1e863fd47a38fea8a4b3e9c7a38fb089573da479e84851ebd0b4e2e489591e623bd402193e6832f228447a81971e623c9424c80b8832f226c3fc85af0b9215ec2bc803715c6065c24c849f229a3edc2428ae721fd065e2e4819683c321040868ae483271724795819322ce12640cbc10d0dc1064e2e4803715c6454c2d7809f095e3ef424f84a300b1027e2bd85770aea148c89189591136227445388c90c82104422b845522ee028c07f86a51eea03642ae867c808f12fc2d785c90ae612ac04f8661008e3b8c2f980490326122c24c849f0926459c7de91530336506c3c78525106e0784a8941938af615d40c983c680b315dc2bc85751d3a13bc7514047813e16bc2e4857b0af2)))) (q (q (ReplayFast.packedGroup 6 0x12c1b283911c4901ce02c8005008e14942bd85770aea13ac73f8a9f1d462a841f38073107211f412440598a0213bc00184bf0aee15e428181971d72016460d86fd1d7652c4644814500960d941c88e2e832f13e42778005097e15e40cc87e5032d06667318e650dfa394a0cbc5551172286a039c4432692136c1f5820f0a6e01b63b987770b8d015634a9348800b06642778199000a000c25f857500da459c02a90dd093201ca02ac005000601b48b38047097e15d40cb9153094a395ca3e849d00aa3ef20cbc575000a000c0369167033212fc247807280db0fec02383c1033215d400284bf0336065c03681c680e713ac72b406d8af615d472585771cce106c53f8199000a0f0402384bf0ae6136c23f852d08e611f472b824900e612642248fb71dbe3dbc10380f327ca01b479241978af615d472585771cce29fc0e784db08fe11cc23e8e57032e01cc24c804d1f6d073e2ba81c789d6395c24984992299066e25f83c1000a06642bd85751c9615dc733841921ae066c87187871ce61dc43d087e30d6a39ba0cdced50af615d472585771cce29fc023857304c106662bc85751cbe0014a9d8003097e15e428085031c2a14947318c0106ca012c24e807307f6459a0c9c5790aea15ec2808e8880e7127c24e90d680971ea40f981ff0f46146a002c4bf008e000c0258523032610041fd81310af615e400290d11e3e43e42ec803700c244ec1f04005897e000c02585230262011c0c9840107f615dc2bc86d300e6066445888ad102e23645878471092600140068f09021a021a039d0bf00e63c3a0ccc57b0af20f7c1f0859b000201845718f08832704c42bd8579220a454c0cc83fd21ba17642498ae3161e00040c94199a2a604c4882857b0af2100c795819900c22c3c0c9d4e107c104c61f783f707ea3cac86e915300e700dc2ec8ae28097012c2bb85791cb9012e039804a81731efc21d84e681170d8c9b88df280e713bc275808b083612fc0238003017201cc2918177093e124c7d8915303363da41e0857514fe04c40e383e70802064a0e3c57527ca100478f419b83ce01342b880d501e60f9c037844882ef15d472b40bd8026158a039c4bf00e612fc02380030a4602f40cc80b90782106c0bb4199a90e0fec8a984971f7905de1f38003008e12fc2bd85770af2437486890bf08021b4c24b8f091f3601841f088b1115a205c46c8471025241c412d813109ce05dc02686df1eb1064e28c84e6817b148c27784eb017904c630387350b8d02f627a857b0aea39fc0018047097e07cc0ff87a31d5613dc1f38c17106655c46f68db5100a1d1c1b18271128220bc0c880bd232214441fd90011eea176c08481ce817b15e486890bf161e53849cf40b980961064045c4bf00e715ec2ba8e4b09d215542788e451ca21bf4727404b89de15dc2ba8e66800702e4045804b097e000c03985770af202f486384ab118e234c09890d10da62c3c238849702523e6c19990708263136c0cc40bd8d5e157205cc3ef0095022e02583ef097e000c03990d7097e000c3c386af0b9a15ec2ba8468809712fc00180730d5e15ec2ba804b026242fa025c0030d5e022c25f80470af615d405e804b08aa231c46687f911ea2bdc87f8f0f0172127412e8fa1067a3f9205ec0030d5e12fc2bd85750916129405e88c708a9022e25f800300e6011c0c990bf096e022c28884231fc9064e00186af0af615d4098caf71156232c22a408b80964644288819280e71abc2e684ab0aba231c46487f9113a2bdc9b783c727ce256424c8493005e00f422d8417078e124c4ac808b05a602d41e083c7093225649b784db03320dbc7db8f2504aa04c4039802c833315dc2bc85231cb9022e24990f916023c3a02cc5770af215d42578e9c8007000c0458058832f09242218449016a03ec01640bd8ff2234c57b8b0f21f1022e023808b09161444a8b804b07de02f40c9cee91ebe3d0c0e38f18817b022c24583ef008e012c288857b0aea065c77a8fe502122bdc22b88cb1155022e02385790aea022ca3e84f909d6397a045c3d303c101660018047097e01648b680bd011623544548af70a2502f6245849d28fa01547e1408b897e2c3c8ac84a503c101660018047096e14448c8804b200e120c7bc81091e61000e25f85cd0aee15e402c8003011600f405e8ae3079644a48ac889b03261fe48b68af70a46442c26d8e5c8117016400184bf0b9a022c2498ae3161e00dc46a8f3111522bdc1fb910a81173de477285cd0ae645640c9916d0946078424f8fc3009a079c2dd8181033606640ca8f3106ea035407f808a83c315d430d85248327173429c84990aa20f1a05ec03d0a3e064a001c047097e15ec2bc8575079e02f4001845708aa03fc352867b03aa18fc2de865306e203640f080c518de545463943718aee15d4a588a151ccd07862e6857b0aee3d9420788b5114e22a444d81e0800717342bd8577118e23243fc88a7113a2bdc1e5895926de0f1c0178003007a1264249841106e219ec20b845b292a02d49df8a3f01ad116e7af83f71dd1105e7b2911d22323c5457f8fa686e316f4329911921de12147d340bd897e1734023857b0aee15d433f867d0c7e16f432986a508aa231c46487f9114e227457b840f26de0f1c8778fa70926121488c4059808e12fc87180591eb2065c05e8fdf119a) (ReplayFast.packedGroup 6 0xdec1ed8e088333032c7938f71007602a42ee932310a2228c484848b032645cc7ff914f092a10040634193893e124c1ee8fb883073f448b740cb9ee200ec05481070306447c05180cb02fa0f120c1c57f0b0645d482d82c70bae3f348b7417d8b02160c02f8061030502a60be81990152064c0ccc2c120b5064e0c982cd1ee1064e8b98193026205dc05981c7210e073c436831b06da06620e7c03f0bb64e520e3c0b306f60666203817c83273ee41668f7101660134789417d859e45ba098c125024604c20bbc6d50da604c684390cf229d040e3e8879081f71b4c23740f79fc60ab205cc7f10d85022e2a582292a9501ce2a0931a80b3150ca974047840a4eea00ac8eb11c10016a1c86c8800715ec00180050aee00542bc84ef1d0d000e00a84f900b2022c00a80050006011c11e94b1111606cc0e387ad0a6a1c742d693bf068207b2023c05901160054a9d800500061bd43d4857b03e607fc3d180470fca16641218c6f17fe391470880731c9d011e00a800500061bd43d3857b03f207cc3d18579008d022e00a800509e2064a02cc015000a000c37a87a70af607e40f987a30af2154c2ab8555008f13bc2818e8b18fe39ec04f8c0e802b00142bd85751c95001600180590eae005404580f70f621eb43d785790aea397c002804709b655c422480f301721c743f387e310c502e602c87b10af215d400a8e5f008e136c22480fb0116110c20d841908fe000c54080f70b56073a023c575002a000c02c87af0f5a1ec407b808b0eae15e472f800509ee02e2002ca7f1502129c002804708320fac38d85c6817302e42834015802a122c2748524802b022c02c85952a72106c2cb87f30fca1fac07b87b50f5a000c27785791cc6394c081825d036616a418a940d15d207b400a80f301ad040e2bc850304c1022e02c808b0fe605dc09884ef07a5022e02c813102ee15dc2ba85791d6a1ec43d783e709d613dc0238c210206022a0bbc13100b21ec400186f50f5215dc0f981ff0f4615e42ba81771d6a0f9c27b8449184203cc133810d171d05de098857900b21fbc2bb84ef1d6e1ad43f2874101ee000c27c871d0bce42d2098c059026215dc2bc85751d6a1fac75c413189de016400185770aea1d5c76040f780b21ec43d780030dea1b9c37280f702621fac3f980b90f5e1ea42bb81f30f4615e47178eb9073215e42bb8e2f079e0d84a678df0826315d407b857700b21ebc3d880030dca15e405c8eb481ef04c402c87ad0f62000c37280f70a66083c22485790aea0f9c72f413180b21eb43d880030dca03dc2d485330262083c22487eb0fca1fcc1f387a90af2394c7328e6318e63854130817d142e376a098c70d000503de2bc857501ee397c2ca8058800b110c002934881ef016400186e50f621ebc05cc3e7008f011c22440598262016400180b9097205da05cc577026215d405c80f700b213ac75140b981ee02e40cc84db033502e607b80b9041e10fc0f087b709ba14ca05cc0f701721ee41f38448817304c402c85751cae03dc2b984730a66083410880b90f921384224413189de03de292805980b204c413894b104ba016407b813104e2122c00186f506de1ee416985992a76080c12183df2a8214cc372940d005209242f685e106e10f7e3d4857703e607fc3d18579079e1d8460d43d38a060f3e2bb85791c5e0d9460d4371800617bc1b8436f86de09c400185ef0bc217b41b8c5e70e2d0dbe138813100060dbc3ce953a86df000c02c81310ae615e416985992b9e081c104934908920fa41fa86c91112056ca12948c85a709c409880590aee15e42aa8e5c82fb0d840be4271826201642bb857904e2222c72e427180b20974098850300b215e473280030dea1e9c0fc81f30f4615e404f8c0084c33854732846b180109762bc8c72838f1b8c37285a8826301640e340f780b2071c02c85790a02398a02cc0f700b213bc2bb857509ea3b0202cc5750aee016407b84ef07ce03cc5c784f70916000c37a87a90aee07cc0ff87a30aea30840988df306c6043413341319066040c9b840f789de016407b81e109ba03dc02c81e104ba110c20c83c10e721cc439e87b7043615cc001815b01e6083c24585750a66455c27b813114fe171a098c0030dea1ea40f981ff0f4615d42f685e10d82100cab2807f1bbe04c4602425d8f6e139400241e1843608542b987c907ce139c295844281ef1efc02c82150882139c23f80030dca0f0c07d80f709de1a6434e80030aea073e53f85c7005a17b42f0840301263382098c36304cd027e2a6883b12c501ce0a28aee80b313d41f3807d08910016107843d0a6d000e25f857b0aee15e42ba800500b201cc0018eb51d1a4d346dc809f09b6110c34a8ebf09ea3b0437e82fd1d860e4471a409f800a01642bd85770aea000c74685791d6a111c025c443088a1efc023c21509cd000e0028003097e012c0238131088611143dc820f0a6d011e0258005013e110c02583c300b2011c2ba81c708fa29fc124409f80e6000c25f83f507de0fdc86e8f2b0bb2126404f9166838f15e42ba8e5e83771dc429b419b888611143dc952c833314bc29887b92a6d012e0398059097e15ec2bc85751d12012c74b86fd09ea3a520cbc1bb29a9012e02c8003000a01cc2ba857b142a32042bc8e8909ee15e42ba857b1d12304c0a284f51d2a)) (q (ReplayFast.packedGroup 6 0x16a614882f08b4303cc225454f81ca038c2a7459b805600840138019039d165e3b287d30f191646340827a8ac7149c27993208abb065c2b745578fa211e22aac7d10d6d154e03794a08aa31a1c342854f947611c4537427b8c0609ea296c3bf07821d220ddc3c1078606ea237c3bf078211ba206c697081912fe24b84bf13b914ae04c84028a4f155425744a7894e558c0f0c02b0042009c00c81e08a4b0e3c4e14523871e298228fc23b2779106e120817108360d6228dc1bd0ad9144e1c88a6089d320cc52444a7894e2612272c2bd05d9129e2538a60897f12fc55a44e1938620cc4e944bf8a7e2aba257c3c107863d3a220c7670881129e4f584a7095e16c42df83910cfd12be54287f129f112ae227959c894f0c145064497892e15142a58aa8892f275c29e89d4890b12142a6854b154112164e8854713ad120e154959c88fb057426544738aae06ca238c6a1077e0f0407e844a88df1a5422141b38366550216dc2db12e60bd44ba42db86020b6a235c73306b208149de44698b5616dc312944c88b71d9445d87cd0dfa23a44624457845e256c43e8a18887710ec58144558bce1062223c53f0b2111062a58229296910fe32786510f9110862108ca2887b058c1b1958888770c0466944238a8e339a210c50d00fa0c521b8c69706e1106e3d793ba883350042e386552675105e0d68239043e046406781788823193c32a94a0881f328464c8c2f20ae329a1f9d53f084219c417643eb937226ec93d85cb24f10fa6383870f0b8d0f9e1f386b920410f9e97386b525e90f8693782cf25a90f7e311956087bb28ac51989351da10f6e31689a48573195415c43d381ea391a1e7c62301ad0c6e36a831a878b173c6064399807a173c2fe8bae86e31f8c364436f8c46036a1b6c7af0f7e1b2215cc407057202dc178431982ca437cae443178d2a1e2a18ac0f105e10c2e0798054858f182416342f38caa1072169c7e90c6a51e2163c171211d0ade1208a2e855b217c433830a84e309f4178426785ae1d0a130c4dd0e7d0976375832e849b1b746154249873e058c41e40e9980a03a45ff42318cee4fca0ffc7f11dad07e607888ff2676087c34f908e81d70adc05b80ea83e726044f141e194c2297c01641cf935e26b4016412982520c620e3d21f0e9a48820dfc5c10b6619fa033c0670da1066612c90371411064e2ea85cf0bb24c620bec5b50b5a18f20bbc25905e5051e399835881970c7c1aa40a98196438405482d1058a0c5c7ab40a9a12e032c3e38c9b02ee02a4377814682ef032c84b817d02ee097c10d83a7075233ec1a4835f20de2efc0c280c329a502a6065909702fa05dc10d83a701520bf4af88d2129a6060e1af8bd282ef1f1c1d483a31d3e05dc3778da082fb097c1d283a707520e8c67f8d1301520d2415c82b720de16f47d54177874e0ea4817836111cd051e1d383a30263345469a83611aa5032e0658f072c0a02a4824825f042e08241d383a902620b0c16081851fba41bc19e8f99033a425c0c3834917b104c61d383a92c0a02a467d83a319fe097c0658c9304de085c1049097053a0d7c19e819d177d032eb0280a920920e9c1d483a3019617fc7ee82c1192633fc67d909706c20d7c6868bbf0c6e025474f8d0a819704c4b0280a92092097c1d383a9028e0b0c67d8177212e0cc406541778262097c137829e828f097c137829f030a41bc86d825f0f6a0e9c3e183a9067e425c3ae90e706921d346c64131ac0a02a482483a902623d5ca3d8fdd0582324a098d605015241241d482c31925032e1a4906e8153097c16b904880cf0eac4ca403b845a08c4566400180ce3c9c01d8063227200047fe87c5043a1ecc2be820b0b061b2435c80a9052a026417893bb1652327443140a9815244e401d80630d721f143d986c900ce3c9c0008ffd0b064f3c2d585ad184a19ac8808263223d02a689c803b00c61ae43e287b30d9208741058f71023239da033c0011ffa00ec080803302fa01fc0988063014e44e43e2821d0f66082c2bf85830d92046c35c810d16fe26344c880871722203440b87f7123a10245388183223d00ee03390d922721004793817d006e043401d95bf010d019e89c87c5043a1ecc1058067014a3f447b8916f02321b1c08586b516e1019e88f806722de0fc488091390f8a1ecc2c186c70db5019e89c80011ffa087410c87b304161f04033947b07fe545c08d82970c7613f4793810d215a0d6c9dd88bc80cf0fc488091390852087410585831ee204641ff81471e4d00ee0008ffd0916064c8b983431ffe3ee424a914e803b041c4344001803a018c2e880010d7244e200ec03b07f64362000c01d00764364052911f0152029c30f8913123a1fe442993231132000479383f32202251421491388077177402180a91df100760658f271ee2066486c83f32202007488f8fd122de5204425891507fe018c4839138803b032c793819921b200742ed95ed22e500767b880a301963c9c0cc90d907e644041db803b01520934991885102ee04c44018069003a57b40339172803b00741ff806282ef0ffc063406782ee02a401d9323109e249c42888251092234c42e80a3076e093476e857d0ae6160c09888032bea053c3828aab00d2019c0328223037e201c41f820111f2221c43d895b2b36180484395b7219e4fd48a7905b08da) (q (ReplayFast.packedGroup 6 0xd9e1808a0c848f001c53a4059800e29d40f894b1139a07c453e8a89048e129c3ea853903561dac2bb839d005600840138019077e0f041e1855114760cec446931b00b229e42b188330096073c5248a6f0446267a19dc7d5077e0f0c2a8890f04f31c8c39284e914f1091e12383071309091e1d586a50a7207c4544824704f2030c9f6931e84f3089c1d586a500560084013801906d64f0c98f889104da27ac3fd809506ca073a0f8ca7d1502144c00382e115120efc1e18a7503e229e4419827914910b8629d8a7484f30d8477941f788be2b520d3c3bd077e14aa0c6c7251491050e1e083c30a6e3b3c29740e7a68a236a072c3bf07820f0c924924b08524912003ca8909d629e427e800681c70efc1e085a0800f001c2cd405b8fae12d2003c05b000e0d9c53e400780b605940038513010f0d943ff400781c61c8c2bc805b0efa122c1d980e7105220bc46f89412b5657242328061031a03fc0a180e507361f643a887530b9a17ec1dc8705125a24cc4978815122a021c49280070d0a211c3b4890e831b237cad584652b921c8c3be848b0a261f641b287510ea61734382892f122a249418384f91315039e071805b0e3205941de83c302860394260813d0996157c54040e58a26016a071c05b0e3205941708723077a0efc1e187d7045e038c29680e501ce050c0d3818c81cf01fc04c958907222672072c22f0fae05942bc8829105a237c47e95ab2b92163c80984b50a1e0cec4e7842f1015038e170805b045e1f5c0b2857901ca04f4073901301c6069422340e781ce07dc4b540e7845e1f5c0b284b511fa20b40a1818c81cb08bc3eb871902ca15e41de83c3099614e42c788fd11c6572407180e704f20efc1e080df085e111453740e391f225ac19d8405100e039407189cf08e22702202c1ab0716271219dc39b0742129c4e040e7845e0ef438c83c3099614e42c788fd11c656ac23384650fae0594073827988f20e6c1ce83a1094e07841c18a3481cf08bc1de87190786132c29c858f11fa238cae4877d0a9e257c073814386ca144a073c065045e0594391848b076609e419d8487028617341dc80e70e090ee62e6880112890d9e2ac84ae86371f9c76b42e180b615941de83c30e3211f213cc3bd07861f5c117901b031a1bd441684cb11fa28820fbc453089e07dc4ec4249818a04120fec0f104e107de23789ce80b713f402d41218af215dc552405b80b613e4540408b8fde1b1a02dc59b151a016c2a587d10452521447c888501160f041e1812103ee129c51d8a7d032e295cad78a0c83ef415c1b28a88824306f42c283bd07861424090813d0809066e1df83c3149620cc54841218a961f44114948511f64f0c1dc405b805600840138019039e2a241178a8d0fa2022c2c28575077a0efc1e083c300b620a441688df11fa404ca428539099605741b38497032e5504297819b138a08343db89cf2bba139c21695c913a5016e546808b09160ef41df83c300b620cc090824902ba132c29c855b03ee1c8c53c41f7877e0f0c41989650fa208bca4288fd127a1d4437d86f70ea6238c1d981f703fa56240c682792b5629e213cc0330bee04949b5881f0ff2234c423846d0d122fa4ae441fd82ca29e20fbc7d1045e521447e893d0ea61d4447c88e911c624042ba81f7063609e40c881fd02ca0b8218dc22f0fa2521447c8575031a44540fe82e19fde2a920fbd5ab154a1d94a4481f7121d09e601986f711fa238c48083b3077a0f04092936b103e208c3fc88d3114203ec236886f0eca5724487806117d2430c20487f6849308bc3e883bd077e0f0c1b389d302ca56240c6807f034f04f42658539290a23f449e95bb0ea504861b284a703c20e3c4e0812112d63b5c3f889d905f226f2090c9c105ee26f202dc05b06c6149441a405b845e1f441de83c30242132c29c948511fa24f402d843d1491048609e815d031a058c4e1405b845e1f442ba83b3077a0f0c43c805b024229240b1872514321d1cacd818d0ea2094c09185cd0bfa017c09e803326d6132c40f85390d0221b442394850992092447c868b2bb9048636b86f70ea1016e43c88e3045e56ac02d818d02c6112a02dc22f0fa215d424583bd078604f401984cb0a72521447c890500b604840a7881f10da069c27081ab089609263928a1906361d420d3c3b307820f0c0cb855b138a25844e181a728ba566a02dc8e90a7200cc24583c10786522427081970ab627141b389c32bba1d4c50c82492b360b842fb812300b609e40a7882510b513862758aa4833f065c52e408b951a1bd42dd84b9033e129c27089cd07820f0c82b854b01160d943af87650a5e26ca270c3c10786276c2a5808b0ebe1d942978aac833f16ec25c86f50b0a0f041e1819f0a5e12fc27081e10b4e513c47d89051262225c2e4895d0b2e0d944d944e18dea16fa225c4eb1499067e37a85850ebe067caa084bf01150d9e1df83c30e461c94270419f8f721d7c3db87d10aea0efc1e083c3033e083410784e70896175c2a5899b13b627044e989cf045e0e840b2872306cd175e3af86f501150d9e34783668b7f0f041e1808b0ebe1d9c3b2852f0706296a2ddc6f5097206cc2dd85bf289e148a2dfc1b30fa223ec4828931112e16fc117852324b217262cb8aac8b7f06cc4d987650f1916ee29e8a7c8117022caa5822f1335) (ReplayFast.packedGroup 6 0x27e30482992829016e36a812d0e05009e2298b128043150c2a685491d8500661c482bc8007000c50640158bb20f32001c01500060c0c02d801505f20c1418184a712e9005600189eb004e252c00a89eb004e006416d40158006009c4f5863b002a00842dc84a705260a7c50f833f1d4d009e0138993013e129c52082f7144d027e4c98301144d009e001802713d500564f58015013e02aa00cc019000502ae06a8015015602644d140ab877a0efc055840281ab289c00a809f80061ccca7580730c6e1ca404c82da802b000c0f087ed094e027ca2880470029027e00181e10156027c23540ab8c76000a04fc1e10006027c3f687330eba0ce4153409f800607843f6873308021d7419a846a80e71fa431b875c80b756cc0f0404b8fc21c42015c33108d5009e31d81a6803318dc0d340158e660d6a003c7d12909000e00180ab1399000e00a8a570056001c0018181003206f40af8027045e2a243eb809f077a0efc1e083c3032e29d42b481450a9249449208507092620cc2308a48804f027c5404003813e000c00a800700560084013801907820f0c52b8a8101c6073c0cb82e109ee012c02d8985015627342b480d524320314039405b80b602ae00a8a57071a000a02dc021003200ac01381cf012e03fc54484f714f21c8c0258007013e2a0407182e10fae0f0c1e0801514ae065c1de83bf139a15a402d92ff25da46e447e8061010a24f42ec85cf0e9d027e27780032962012c04f8a6f0a0627340038a75005600840138019039e057c0a280e4813f000c07194b1139a06940258a790a4e0484544802b0042009c00c83bf078211c43a484451476261406f83a1044a140c0e781651dd9012e003809f14e9000e5468003048e150407140038286170c2d880070e3a000c1238a890dfa451c055804b031a10c43e6857b077e0f0c3c6894904f2242a0c6c3bf25f9050e3b280e3802a0f041e18a57032e29f2025c3bf07820f0c071804b14dd038e1238a8903de091c00185c30b62001c38e83c3261e027e0dd93208007001c53a800303e22a240f78003031a170c2d880070e3a027c0a183c301c64c5a0a1c015000e0f041e184bf090a067a071c18d0006038c2e185b1000e1c740cd8429013e005454483c1078606cc52c8197028506ce1df83c100fa110a04fc5c30b62001c38e802b077a00641e181b303ee123404f92f283ef00ac00c83c3262e126c04f92528367001c015801907861264249849f013e49420cdc3bf0786066c24c849325fd066e1df83c30365000e0c680e30b8616c4003871d077e0f041e1800303ee066c11e85990f62110c537842903674c04246930283372a040018a8d03ee06cc07185c30b62001c38e8a89077e0f041e1854726064c5c214814308de1d240258a0508a626120a1c14308be2a4a001c1bb0005050e54d8a9703362a440a184f71361000e07180030b8616c4003871d15120efc1e083c3151a159c53e87cd0dfa1d94108845f14f220cc02584f3149229bc2cd839f0e4a0d8c2158b7a8423000c54483bf07820f0c980915d085229bc237804b0a062a1453c859b06762394ad5418d802a0f041e1818d151207bc2e185b1000e1c741de83bf07820f0c97092ef14fa117c537804b14f107c600a800707820f0c2ae8a5681c7170c2d880070e3a2a241de83c101c607bc97240e3802a0f041e1818d0b8616c4003871d07860f040fb930b01c629f422f81f081c7170c2d880070e3a0f040fb83c3261612342b380e282871c940a141f7951207be37e8a8c837700541e083c3031b065c52b40e3877a0f041e192e32612124c98640ab87824c1a04fc50302bd01ce00a838b1401016603786c6802b2a2407187cd0ece170c2d8800700b21c741ce83bf078602ac04f847314ea29f437e85770a8200544198a790e4628dc03988ed11d222342ca893d12920cec487874f0f122a1434186150cc21b0200ac00714ea038c055809f151211cc53e8a490e4a005453c84f30a821f342cd836310e224ec4988e84813f027c4e640ab831a027c54480e313ae001c4e886fd090a1f343b380ab12da1e340f78a668157027c54480e313ae001c4e880ab094e270415589bc831b001c54480e314ea2a04055852282870d8c43940ab8ece08d44b6401583ee0054039409f837a170c2d8800700b21c74544802b077a00641e180ab013e15bc071876714fa29d40dd8a2908b6057c2798a7881c70164546409f80b2027c3b38a8c81572a342a68a74813f050c0de802700320f041e180e301561edc29b809f01b6206a071c3c107861eb42ca852e8157050c02c839d1512001c1df83c107860844aa085370a721ee404f80e3151a29d453787cd0dfa15ec44f878d055224c4a508a3b0d1e02ac48888330319027e0d1800700b22a240158021004e00645468a75130a1f3437e8225013e140c0e74211877e0f0c10684e7042215fc12185390a521f2434180ab80b22a240038a8d14ea29e43e686fd0af202aa121c2030b32050e02c800702861d7c12141bb9512001c0dd4243800e016454481bb950229d4114896d1519016602c83c31062009c00c80db0486016440d81ba848726141c8836703c107c62778a7880b329f40f887e529620164a9d859903c2090c54487d9000e00ac0108027003229d44e684d9039d01660f887e500b22a143cf807d0d8d))))) (q (q (q (ReplayFast.packedGroup 6 0x113c3ef8165211a01fc10e820b0a7e046c57044318f56319213cc42b0f661eec29c818f0e321e8433a86730afe0d7c1b2827919be14fc61a427984321f0403982791bc510b622580c90f8215fc216839508a610c41c7845506ca116c228871500e510b621683950afe116c27d8452885b032410588b3089603243e287b30afe0e5485e843108aa1c8c117842d0e15112e27e857f0896063a232c05f00b9118609e80c688bf427c148445bab4a39e222ace170a7a387a228cce70a7a337a225c395088d10b630a86c8819315f42168d4f1cde112c06481bd072210aa216c0c90f66082c2bf853f1cd2353418193bb1c2d0326064842d08a20574229c57d0afe111c7338e730a82395a228c3950859111e22385470a7639b2223ce5b0a7a3952218cc29180510b66208c79085e0c0c63240c98a721ecc1058213019207b42168c4118f20c0c9dd8c64885f1ecc10593ba885b14e4109820b019207b42bf842d0a7e39a46a6842b06060e4470b442d8a72084c10580c903da10ac2be8d4f1cde0e44225442b8afa15fc1c98e731cce151463b4393886231f429e8c74819314e43dd87b30afa10ac0648fc507261e8419f8f87085a0b3c6a7442d87260e54064857f083210bc7d64393885603247e2857d0afe160c9fc811d085a1994728844d1f590326215857f0a7215f41c980c927f2111c7398d4f1cce151463b838f08970c0c70c44478afa15fc29c842b072603249fc857f085a15fc21884470a7a31d41c783031c2d111e63e838f0606387a218c53f0a9639b2064c7bb0f6603243d04393885615fc2c193cd0a721eec3d98393086244ac223857f0b064f342be811d27f210b43328e51089a445a218c42b072610c42be857f0b06142c7348e671c923534226844b1cda19948a2444b8a721eec3d98446886314e43dd87b322b610c4223c7190f4110c62be857f0b0604749fc842d0cca39442269134885b353429e8d54872710ac2bf8393085a456c218915b0a721eec3d987a122c61e1c24e8e5a886315fc216833f1fee10c424d864521a510c61678d488727063c2bf8583279a15f488d84911caa352472b8e590a7a396c1c983031c2510ae33e8395085510b628584911ca910ae0c7842b0a7210942bf8581085a122426583fd095a0362217c44d18f214fc734418f8afe063c2178549133110be63a853b18e110b62de85af0cf510ae3cd867c883315f42bf85831c92392c29f8c6e882f017c030805c88130fec36444058da61b5486990cf20e5063e2be8c770afa12c472b40e1831e03821f9c0f3296e1122065d0b104fa1924134826b0196090c19d43e9808a544a1e1cd531c3a0c0c73a428fa3a247bc14743c18e261c240e943bf83fe330a15dc1e30ea906ce02083c881cf039cafb41278bba010c24981268333260c0cc801705ee0bec0d98a0283331df40df8ab7033102fe05f865d05750ef61c0821f05ca51d21dcc061021a3b6c79142ad85860ab43a141b99bd2230474a40b1816206e2003c7650a7a242c47c80068767196c0e9439d8c16183a001c00308310dde001841686d7000c22a436780060fa21aec00308d10cee001954280db000c036400580060012183c003147906be00181ae835b000c0d642e18006294a16dc00314c9054e00181528557000ca6b427980060dda138c003132d074600181d084b7000cadc42598006568a123c0032761090e0019400847b000c56542258006515a108c003287107de001936683e3000c9ef41ef80061db20bcc00302f107860019332805b000c01641d38006171a0e7c1cf058253ba0e7d25f0586475a0ddc2cd059e48220d9c3911461069e6619120833f1ee43644121845204820cdc2290aa9066612a8198832f1a5c138418d8fe24e5a0bac5d1124500ee11a803a819705d406541778ffa005a0b5c0b306fd050e00182d5002e514a096c35d0cad04863e886a281cb0d9436c40e38fa2074a06ac6850d7500a63728ae8804b088c4ad401f86be3eba00bca39003e005c95380d50052113c071898e802f28e400b825704b24a9caec939d05d61ec44c78207277625fc181896e802f039407f8a3904ae09649ce812113ce09542d980250b82096400b838f0722034c4f08679206d048651c80e52bb21efc356825904ae0bac10387b102424eec52141219472007c072812104ae095414e8fb5013601fc4d495830c7629a2090d5d904b2095c17582072af5039600f8a39060e038c4f6825504ae57643df86ad149e3cb41af829d013626d2014c02904ae09649ce8a98803f007c51c80e31562095c12c92a72bb20bac4c487b1040e0c1c9dd8a6281c7095c12c939c81ab007c51c802901c603544c440e3803e28e4014845308a22a5206ac44d130d00a607e86a102ed007e51c825b0052007c012825704b2005c95395d92a7e4e7417587bf0d061ee406f820f0d5a0e0406a80e312ae140c2808a6d14aa260c5418a4714f6073c543857b073a1dac0d5822b0faa405a071c257004a0fca06aca3904ae00941f98a392bb2095c12c82eb040e1ec42cc8a39254e576412b953f04b20bac06f87bf0d5a13e410787b90a72096c12c838114da272c52a8983148e15ec0d1822501aa13bc53b40d584b609641c08a55073a29cc2e28029099a05aca06883d0a6e23c498d8a7a808f0d5c1aa87af008d02ae11e856103d9) (ReplayFast.packedGroup 6 0x94c0ce8f870a0e061c25b820084a7022430a813d018e084e1098f44810b0424042422780e65024000421380e6131c000420180e600047f085cf13923fdc1b490cf201e10b47eb41cd80e600044e4913506d2433c8a4842d20fd072648a89248353022477b8f0b008610aa0a6c07300023fdc1e88f868293167c87585dd031d048e091813d1e0a02247ed81492132053407090bb093e4d4a0a6c13d00c610249a9848b00d50526039800107f60fbc6c28063213a42947aa810913e9048e0448fdb1e0a00d403980010afa16047cb84bb0246141c0c0814d2132052485d805f07ea427482a880f10960b220c7c035129d017e031800f00be3c620a6cf9700e6000425d83fb2812031c7aa414980e600041e890a909264d4a091c07300023e5c1e890a9006a1d04091875907f642ec84c86d3138d048e01a8063014e4d82044c089029201cc25180008113048c8548073000215fc2be8089024642ec0a4848b0da612dc84c85d90976063c00a88a1124e1c143be84311f2d048e0d481cd00e600040a484b7029a048c113848b01120724031810104262ef440b874d114a21bc87541c9844e048c3e282190f66082c3e085e5039251ec9dd86c7198650c41ad41c9811205242458073000212dc25184bb039a089c100814d0246087410581150392042455d41c99e7e3d6c7c0900b039108067d69149226a27bc86641cd829201cc00084bb096e05342458089030e07340808f9d07ea17647d1806104a505360448f39024605242458073000208743d9857d0416160c25b84a30976063c7858f211de2176409286d3277650b4215811b1e360d9457d8cd3089e332a091c123052e053477d80891e7205242458073000212dc25184bb07ea063c7858f211de23c4409286d30bb20054a168201027105360918149091602240398001029a12dc25d83f51f963e8c7ce80610bb2094e7c68fac829b061c0a641c98bb241b20d4c4fb029105360918297043a1f1417887c104320d6c2178227029213ec033863917b9048e0a4848b011201cc00080630202048c3a684b70946112a091c10101121f043d9875d00c6089c0a4848b043207240c3803304a60cc41ac909517da048c1a4814d00ba208440781a884a704040e481870066018c2e6940b2a1201720e4c063014e0224135814909163ce42e681c900ba0edc20c8f0104a61b5456085f9125a1a943588847225a3cca20cc06301123ce42e680a70292122c18884190da61acc56041c980c6022479c85cd014e04043e087b30eba10bc13582270292122c10c826f049e0d6c03381c908320eec3698ac10bf224b4423863f0cc657ac79941c98daa0d240e493431581112e79c90eb22c604945b34227829201cc00084bb283d052610c857d0b02082c1138149033a141a0a4c22700e600042be857f0292505a1bccf391e42124c785422781121f043d9875d0afa18ec31a8073000215fc2b380890f821ecc3ae85e5043a082c1c893cf022a14320a4c1550ad102261cd8089044e018a044c073000212e430a8101055e102403980010112050484c40898c2a0abc080840906f201cc00083690112144486940898c2a04040928187082e00cc03980010afa15fc0448813104605240de916a86f3185408082af081201cc1bc80008813082c10c819d014e01cc00083690afa160402085cf0736112c79084950812141a225c041041608640ce80a70afa160420b85070e82501448d8815114602244378187092a42a2218c125114a209c28d814e885b1764831442b9e164eac79c43b5876a0edc86044198b0215fc7808ff31e41017e9cc805e88131d04a9183cc873701cc25c800080bf00d402f808886f3050478540e180e60384000427980e6050400040e189720382113c0e100e6109c0004213806602240d48464839b42ec0e68fca8403226c1b1859083574dbc44d886d024606aa0e6c1871e7106ae36a81c90bb24dbc9f088a106c645020c7c18f008200dc778418f9f3a00cc7854169869204a20b2d0c922ea41320acc6d30daa3fdc8678fd6807f00fc9b040e18432082c3ac941708020672064c6cd0da61b54a09908280e708642be87c10afe03240708d4f1cce0564867816902ca0e2c1ca83910e3210647038c771c3201cc0c783591ce2377c27f835f180901ce2be87c1035639c40398ce08357089c2be857f1cce1dac3fd888f110a55bc1bc8dab05520c04a4d8b6e82cb03842be816902b2433c22e857f1cce10ac739838f0712386470381ab02ca1dfa0c7c2190afa1f041b081cc82cb0e6c2be857f1cce1d942c18e4b0b02397c10c85730f820594116818f12ba0d7c0e6c3591bbd063e449889511c6223410084d5086614820b4c18f072a114a0acc16901c215f42bf8e671a9e160472f82190f8210641ca8391031e31dc70c8213027a05641998279180a0d640b281cd06be377a109c1690a7203241ca818f0e3210220b4c0e10afa15fc73380c90a72086410582130f82160c215845302ba0e3c0f68e19279a102419a87151ce20d646ef836102d242a2204c7c50f6610242654419834a06ac63b838d1c0d09e610e857d0416030c062811916dd038621680e10afe112c5d3816508561064064821d04160e4421887df04f24234796807f089e114408d8b6c88a310b420c842b0afe0e4421880e108962e9c06482791e5a)) (q (ReplayFast.packedGroup 6 0x18e479a420b9652026482942018b9e2eba0fcc5df1e5d07c616f8cca83cf30cc17a8c30837306e471241cd96222c341b08b2083534a1c8ec40898f2602220d2c209043604620c7c06d0a5d06063d787bf0d8d05ee36e86f9049905d6036853482cb0d7c1b28de282b70284abc415984d619fa0a7c20729b505361d381710069052e0a881570285000e2f4800282931774461414180f201d401a4015893e240c9f88014827304e40a09253093248fa0a0c48d091e490a09cc96724a903f607e93da825f1e4c33f412b8e661d72094c3a308d6028c04283b2800300041de412780020fa2092c0010739048e000843e822b00041bb410180021b2a075c00101d503ee000825c81c300040fc40c980020dd2063c0010dd1029e000815a814b000455940a380022b72050c001099d02260008604810b0004375407b800255b2039c001048d01ae000937880cb00043b740638002504202fc00103e1017600093ac80b70004095403f80021f2201ac001043d003e214806115ea1162005c37b063a118a000c0a30002017c0634001814601ac01a80730002002c01f8f3f0b12017c3a080630202029c4db8f448017016c05080a300d600d400585cf0baa1764031800f1f0e02247e2400f806a01cc00081e7001e0a6ca3d83432309003e03980012012191c807400b814a028c032806b006a01cc000807b00c605ec0808fed078e226c45087f9114e249c042805d001e10a4807800b01c21c0a042c06b00ca01ec0518101078e226c3fc80a51fda00d426980c880f700d41fc80a5008a028c032806b0f8a03ec04f8085068e04547f38fed1f0e05341e38429113621b4453812900f63f5c7e9812f01660c1a08ac03505324f4207dc03507f2048c08a80fb1fcd048e07d8fce822b029401a85ff00ca01ac7f683c72716134a07dc5ff0069016e051806b006a01cc00082190f823cfc0508f45055e3d541a183371f020d647a885d9013e3d241a4805b01c31d042c4400b8b4a168c209800b07c503261fb8fe6814701ac02080a300be54cc03140a380be227448a806500d6018c05385cf1105022614d947a80cb01ac039800100ca1d0427d80a3226a0da41e890cf229202247d640a380ca1d0401a840100c6029c1fb90f500d62554a028ff11236040445184951231019603580350802018c2e783f721ea3b6403f8073000215f42c085730b123eb402081cd0302141c24584b909460f348a491351136229445086d3024a1fe44698827124e11b407d814f15820cac26881a50446064441488e9100e52ac0328433128902869a9806a810b01c414c94b280d701ac1fe803480d7433401a83f7218201ac8648429010a160c01a8e4d0d7210040314085806a1f143d9951880d7433401a83f7076a01ac875840522ea3f44052904d21ca3d6c16586430802018c05382dd123e2a2a035c05f04f200d4042806307ee43040358f5b00e600041cd900521ca029486487c50f66160c04d90cd0d8210a43578ce8810b09e40358f5b014a432401a807300020e6c802941707ee017c87287412182018c00785cb014e4334310934509a501ae13c808500be031c01c806a810b028c050816480d701cc000836904f2434c092803507ee430402f800f00d24264031824f07761fdc401884910b605d413d8fe106920ce4839405f880200d201fc48b044d00d601a803f1e1627fc042403f807e00d40398001096e3614a0b8eeb07f61184a0f403f80e600043a0805f00d6109c01f406b8e82017c01a807300021ecc3e08f390eba0fec785806b07a2433c7788089819204e2035c0351e723c841bc86d30351017e01a80730002122c25c84b7094606a479c86d31e4100d602f8073000215f42bf80e10ad200d41fd81e900d500d6070805f010a00d408a82c910a220540448123030241540a441238f6615f43e08583282e1d7431d8635137e4522044c0850592213c49393530bba15fc2be8073000203842b3877d00be1ecc3e085830112127c0918181282e1d043ae863b0c6a1c044df86cd282644d2091c2c910a220542ee803500e600040c790550bea0f440a58fa2822b15fc2be8073000203842b3877d00be048c04280350b0243ac20285db04ca21444278815124e1c043a0874d0a0e018c0c083f520aa4302070c05f024602140398001091612ec25b93531f3a43ac0c3808509164d4c03980010bb6571c0c7800d082e0184afa80630d520fc42628fa281131b4c093405f80e6000421380730002050402f403f841608640ce808501c2505c031817b0e82029c01f405f80e60004042857d0afe017c9a9848b07a9017e04281231f3a03840c3805e810b022477b812300e6000410e82190416160c0428213027a061c0ce815907de12dc6c291091fce3d1408a8fed22663fc20acc7411fc208040318759201e056409c4213810a1d040448ef71f0e053412980630eb20fec8078fe102b2124c4d5408581123bdc0398001043215f42bf835b00c60fd47f38061076e3e1c0a684bb23020fec0c08fe11fe2102480780850baa40243cc890d0ad502160428212881300dc03980010afa15fc24985d9002a02144508f45124e079c259832a876f0d6c03180891dee048c0398001043215f42c0820b027a061c0ce80e10a0e403c25b84a31fc227a47fb435b81123bdc0918073000208642be85810416) (q (ReplayFast.packedGroup 6 0x59418280c518f105965b88265158d04ce0b2811d0726486c907920b24221ac4131400f80da016c134826b28f90026879800f05a2174c8fd918d240247e48fe8009077101b613f805b049a0e0ca0383b1067e0e441358331067a0b5400b806d277a1fb456d8203040a1d7416d872d056a09c409d84fb0f6e06dc240401da3524b0496592c923ee00cc00e406d85ca09fc140805b052a09341c194070762558c19f82d5002e09ac129839106620cf41f283a90266008c15a80bb03a6089c16a80170a0e1cd4110856b00da250a110c3cf0a0e1cd41d48379080600d426d82210de604e43af8c09181625b46024227844e0b2c2654227818e11d41d78226826f0cfc19e8369079d04ce172827f0502016c14a824d07060ec4ab182690eaa0b5400b826b04a60e44198833d07ca0ea41bf8271057a16f409981372b2215b20d5c74d04c20f8c16881dd03564aea1f1d207035647ca130d1c905a2495a09bc33f067a132c1e78139101230245638107021a0eca099c133026e09821e7cb69060a3962130c03502760ebc130803e8787013c67541f3a3820b449134139827220240c381f283bb4bdc3a692f483971f843f2819186560f7416f801f03ba0fa20b2d221241a472c8c781cb243d04fe12783c3027e06446e489711c3104fe0b2813e86d747dc900918d23f2064c0304337a38a0b4491d424d849a02641234329866e0c041818b9c849b093408b824683bb566c43d882f0652077421e425d84ba0b4490291c5093a47fa1b4c36906d6126c24e92cc86d74b1c24f92da86d34d4491a84992471093602d82d5002e09ac1298269049900861b483cf07c600841b543cf879e0f9a082d1fd0d7204121f3d22d058647221f1ceab1d66152c64343cf8a3a1d3416191cc86d732442a38c8c86d3471c161922a865b4a6c161920083b347141619228814f016c05382d5002e0a541b440a7854a0a0416a8017014e016c19e85eb07520cc4134836b03b213ec196933b0b7a194c32884f5041e08540a1813b09024e2429a436b80b609a419882a504fa0a0416a8017014e0cf41b5933b041e08540a1813b0cfa0ea43c98797007e031c130436b80b617ac797434b8e761cdc0e9405b854e0dac02d83cf0696147c0ddc95107620e4427d81a987fa18740dd86b913fe39bc2b8897d03510d2e02d83cf06962544153809b06d60ec41f291dd0706187441586b901d22e041eac3631bc10f3e153809306d6477416a801707aa147c1e7430d8d72229444e886b122a0c34791861f021617f48f141c9927e4c12030c06110de3ca444e8305039109d613a8516879f09e41ef436ba3ba091a19bcb65060a39020eed59b10ee24e439583291d020774820432986520c0c1f1424b9bfa38f471a8e290a825304995955884574b3c167926a837706ec83b421f85aa005c1bd82b307820d120c8c3031e5a04b2082ceaf190a3aa40828ea4825b309c0968ec683133e0c4ff83e682ff0fac944927d23420cdc93d40d5893e127497840bd865e008c203405b80b60ff4153407385720bb202dc2a7079e01cc14f827d05020b5400b80a70136023404c84fb00b64ef428f83910706081c99d8655078202f202dc661065619f41ca838b09ea0fdc28095710496016c89081cf01aa0dac1948301117d016e1d482e507a2101c01a802302fd002e17282d5002e0ea41588389001600b4125805b068904f61fb8189059a47dc90091fd23f2010c09e4189a4d2474c939926f24d600f409ec6b9043d01ce153807f0132023404d83cf053e0a0413e90fb00e503ee93082c323b502f62c384070b5e008c05e913080e701f416a801707520cac16f91210caa0b94039826f07ba007c1f4959b10ee24e443d882f0e4a058c03e8191145a04f41a2800b080e409401184cb01f61e7c27c87f4827b04f40ae8947031106464388191128e08ac1ca8b6487d32ce41828dd487c70c145af43cf854e026404982d5002e029c1e743d580fa0f3a173d27705824a7a06ac303060a1ae45af80d516ad076616a801707521954173832c803f0c04181801e80f701ec0ef81d9044d0f461be80bb080d0f361078215028623dc03b43c790ae41021e2c36317f1052e10382150296067200cc69b00310ef603789a48777082410d811a876f1ed43e386c2876b1fa41e082db0eb90ece89291fc873b331c65b8c3719ea038c67c439ba5ba4a4496590b307890de6271840286ef370462e8d97024236ea0cdc1a303350dd65768b4f172a2e740718b3086d72d041af8b60848f091c18083051c3509ce1398fa486d3029c176834307160ae2053c69f014d0d6e75386ee868f375c1b18bfc868717ac2c343379fd221ba196c05f0cf10cae1958303220d0cae562830517f50b7e0bd83051179003e85992d5259e46bc968923b0066043400742dda2fe4662165c56d0ae201b466b42af830e2ea213dc26f04be00d40bc80a484f318b412942658ec6061c80e425da5be4b6424e923a84a701f42c58242835b0a440d681790069093e5fa8303180d093631180d719de036a123cf9316e101ae059806b0659077635c810d16c1029e3df87b10c5a01f432789a506ce1d72039c3a90bce0dac053867880d702cc03581dd00f201ca113c17f0069007e00f8b40843f17ec100405f85b6017a053c795014d0876208867a84334164845421395e6) (ReplayFast.packedGroup 6 0x4d4048830680c3003c073806d082a01f40048091013a0e3c030409da89203741c183d305e10186007806d012e039c20a807d07be018405c895127d60e443f984fd035101b600480e700c20274095956300fa02e4154806c80030a2416a801707520dec158837d02f2000204ec09d071e039a04ec00901ce003c06394490092558c1c1841f0139031e099800f01ce018406387ed28ce06ea063c0e700120184082807d01720e4415480c6820b04cca4180e6801f039c007810508360ccc15b410581ce003c20a800900fa041419e814b070623cc178816f052216ac2da878301b904160738061001204149d38124820b02cc08280cd02d6039c007841500fa090400483a902660e140ed841d0b6a16f427b873f007e235c0a785a88267041406c400f81ce0184007812b00fa02e4073800f026604ae3f6846b066a04aa099c0e702664e9c154800900db102c1c8838f00d904761d8840b07220092063c40b00db0ec4012400f81ce04cc9d3806100121b1409293ef08064cb4a9f806d0fda13d406382f101ea0dfc00740c7a7de18b4af380c680db4cb4154807d08160bc407a839106fe04741c7802580ee01b41a684a1004a23e4442838329ea55fc1828af8824b1b144a8875b024a1872099c105207a039a092c6b9021a2c1208ec7f309de003a063c0c7080504661c1841c820b558c073c0d500c21b1206ac009214d031e27a878a81471f8405140bd85aa005c1d4803f05e20d2c308829080ef2aec1828bba80c71a5c16a801707521fa416d803e80c31954004807707161e5c3c98391080e006c03080630a19018616a801707521a5c33a80611545018e1c5840700361e4c1c887970caa0b5400b83a900de0ae401f806305220d2c33a90a680ef19f434b94ed00ed029e21d82e319920c0455d906b160d01de03b809380120236664830115f901de0788077071208e4179811880ef19f40048077289601c484f94150d2e1b243d7839705620b5400b808f04b101de33e86970caa19fc2f385eb022e33bc1b7804d183a0e5a036cb03060a33d2030c03f00c60d2c148400ba4de49ac214926c80130024005948f040e22cc00480610d8901ae0bf82c126a64a82030c08d013600241b8800900164e7413e808d00da01aca4780f5040e083ca4d948d0d2e0b5400b839702a6252c1cb866114a2024c06b81ed224214e445e830100ee029c1198061296a1d9c6fd408d80120dc404640ab867a0a9a046c0090016523c10782d5002e01ac1cb8153038608549ce807501ea0a9c138813b04d2052c004869714a20b5400b800b291e01ac1cb815301ea081c107949b1296035c0f684a30a0e11fc2b3407b821604348c482c1231501ae00486c500d60024005939d0502523c07a820f0d2e0b5400b8093060e08f4191838080d70a9c004800b273a0a04a47820f05aa005c2f5818b0ca2016e3ba81d28017002c1b880088017002434b94ed00121b1402d800a807b0d04334400b80121b14035803d0126002434b8a510136023404c90b1053e0a0479d85af0bce0d1400580bc80ef0d1c721406b875200f404c829f05ca09f414083d10126002434b8a51013602341a0800b072e077c03d803509be00241d4829f04fa00f404682e501360a04049869714a202641a0800b072e01ec27a81e902ba501c03583d10cc20aa429880210d921f2c415813d117a0c041258061088e49fa030c44f1c2100f6004837100c1007619b803d21e6127c00e4061801201dc362403d866e00f4879801d05a2176403040a79ba60f1471d4077854e016e1358f3a804317a479d400980b60024036802105aa005c19e833104d609a41c7825301960e54a5082ed26760ca41378281041e03d40a78077079a13eca3e840280ef0cac1ee819105be007c1f4872502c60d4443b893910e228b406b80aa80db0b5400b829504f20bb202fd2172941008600480a700b60b5400b833d066209ac1348253067e032ca5082ed26760a0410380f50286034c02f8391277a03d406983b1041e08540a1813b00ee12941078215028604ec0a783cd0a0e133423f802105860b4495492a32556469494e85cd00d900862b580c7004204cc16291eb055e462a063c32d04ba041203bc3cd080501b63a680e680bf4cec0a7933b041e085409d82ed04de528416a8017075201b427a84fb00ee0e5c0e5804b00be50bc0f780c72112197a03bc1b507021dec240406d86560f7416f8191003e076427c8a2d028a42cc6354009849a0e3c0044061a59e4b2c8d7806125b9003e1d4812500ed00260048977049a00249f587ad0f5e09041c1805b04d20cfc16a801704d60cc414a828104fe074415a81d30de627e4007403d866e43cc8fb849f06d5003e41581f4801309341c194070762558c02d82690eaa0cfc16a801704d6094c1c88331067a0f941d580a7001254fc7c582a506760bc4011820706fe0af49de85b5002e0fdc1fe82cb036e003c168839b00da122c01e8b810f4a4c4201ec2d103ba06ac0c9803d07964c64186931480db141c1e784cd039203540f988af248d003e03683b3001e4c9c9fc91fe80db2e043d29210801f071c1d9811d01d24f241ea40098502016c14a824d0706501c1d8956304d21d5419f839104d60cf405382d5002e01b400784a5096e063c0044133a43a472c157918e801320ac1f780090266)))) (q (q (ReplayFast.packedGroup 6 0x1bd4167802f0205003e04e831b048a22cc00295b300fa01e400e800f0132146433e83a3067a0e0c075903680f30274007804d03ca558c1998005067a09141d18ed70f5e0264139829d01aa135c1ac400f801e531a00ed3a705320c52007c0e3000a003c04e83e52b6601f418a809f2781003e04c809d07620c6c12288b3000a218403c829d0c12003c06781db070a034433e95f904f602ac07980e91691003e03c809d1dae1f2c1d8831b048a22cc061801d2bf2003c33e80aa803b027418d8245116619f404e8079053a09144598ed70f5e0ec412283a3000a0c9c26b84c301aa0d641bd8009003a09d45a4818701d1003e00780e705f22f845f38bdb0452568203cc0790139039e00782f91745027604e80e7012a045a073c09d012a039c19e829d04de097c0f2804d047e065401a40e7813a038e04a80e1829e519206ac609014902ee0ab81d0813b027400285df00ba087405d409d8132001431d809c81a705ac05981d70201027605d94cb000a02ec03e831504fa0a5c13794a100ba33bc23d83f52ae219c412780050c2a034c1f0822b0872027418189790fbe20146f040d382f60c0c21c813e81930d64063c31d072d02ee02e821881730d541ab81790f6e0d2c05a865e81570074004818704e9027609681b90d6a021e21492d080bb18e4002405b874a00fc02e805a80a31dd41c0402f872602aa010c0cf035d003e5d68bf117c6309c0718c2c800b0084362805100421b14002400980124a74160927480130b3c4944005800a0024105838f07060014004820b0762003c048402180420e4400780c6804319f4010802e80ff01148018126805f003c004867d00fa53b416e400f800a003c362802f000a002410583b101320e3c1c1805e801f003c3cb809d001e0146002802f80120e44105400f801e19f4010c7e9005d003e03e800f000a02643cb8391004100d606480da802f005c17c89ec804300243649052801f003c0ff867c801f00240028099011e32e404b920300fa414c36487b5001e18643d78a11006a19546d1835900422ed409e4035801232e405d8c83034d003e002810f022201fc7b5803502c2021c6644005801e0144002819901721fa41ae86c30d220f0400787e900a23a9c36140b980120014007805100fa02e416e40bb95a2034c3a6912080a3003c05d839100a1034e07d82c1059a47b2063c00905b902ee004800505b902ae70c82f51b55001600786c5022e00141ca8239001e002406780d103b6427c0df80ab066227f4152826f04f6097c10a80ef27fa1ebc01740ab800a0e5400780ab005f00bc36440ab800a03441ca81bf0472046c12d811f0012076c84f82a70776135c0ad800f03d657441c78cb5298607c40f2945f2ad6033c0de87af0fd202ac1f684032a2e129424584fd097a04ec18f8cc300160b9c16085db038a48a2055ccb9072a498c27b920304b2330c8c3809389d63332028c7f129da00be56b8250800b003c3628117001e001412293bd00fa53b2002c00f01420024ab58051001e0e5c93181e7005e0c9c1c0831106660c9418e8177001e002426b943b01262b5c0024093a4061fa43f78cb9198632d422b905719790146007809300a202863f1809d80de1b22049c1170012003ca62838b038655ac153804f02b23dac328838080a307fc1cb402f8f5a067a007c00f071e0144017800f00120e441c1867d07620284048c0930122199404e40a187060e8c12285191dae03ac3d790f7206d02765b882f71b59024e83e830505f22cd2028c00f07220144017811680a30024813800f054a0e0c5f98613076202ac01780910cc20b4416280512386479c8c591e90b9600cc1dc409181220dd417b837681230c1417c8ad9166a2c9c0908b2e80a3014421a921e80a30b0c16892a8805f02440078245071e00bc028897b084a096c08d402f805e024681e800e805f00bc0078079809e09141d184d7019256a2017c00f072200ba02fc353073900be33e82a70312338a00ec34f059e40ea007c2190013002434b94ed0039002606a8391001e0354004802f00f90026007800901aa017c176867d00f25124a108331083501e699d80f500be304481b4009801e0074004948f040e22ca004c01d07220074007802f0cfa003c03e933b042a081ca508009003a0e3c9dd87af06b20cc41ec406d8ce61f8c33a879300d70d2c01f401d801e0354a4d8092801300740078009082a018603e814b2675002600e800f001202341d480f111fe08fc03694d0803b003c030801d005f0b5400b93bd040e0bac99d860d0d3600961e08ea6803b0024007806100f201f4176933b265a01d41c88291005e19dc0129037067a0cfc1c793ef0816047400e82c50586071a017c45f01710096030838f001e01f499d80f50012018403c80cd05da01d414885ab279e0e4433b8275081601dc99680d3094200bc0288145061213e4004800f004a0b140354079875203c447f8245274e01b617780e10022076c1394061801e00240308e05273a523c03a82910b5616d403687e900c604bca33406d80c20024702869714a2003ca4680a680c3003c00482d5002e0ea407894a111fe0bbc3dc862d002201e4121806100da02840ed8b8880db01bc1cb406180c206c41394061864a0e02007c0e7001e01b420a824100fa018420d93bb0f5e52fc172814d0176) (q (ReplayFast.packedGroup 6 0x523c02f83f527b60fec31a86270bbe0e4482e802b000a0cc402280170d7e4eec103948f27aa0044a59804700260cfc1c8833d0476080c1d883a30bbe00040cc81d31e06048c165873f09ba04e42658372808b016c00b865500560e8c00286bd0d7e177c00081991166081410393570c12074c042804506960d62022c02b00b6001400b85df0caa0174022807680b7005c01580050bbe53c4022c3871e7500f61a594ce8057000400286390119006600080190002005c00286bd005600bc02d8623019a011401e948e808b000400b80050bbe1afc35e802b00ba00bc02d84010c46033432a816b007a011405e8011057500be748802e80b70004015800500ba18d41fa80fd014d00bea7980d8805700ac000903c8057000416e40178002001400b802b005e01e4813805b0802140c03f405b800a01e400b802b0002381420a807d0482409c31180cd0802011601e819d058e0bc201ec401029d00be0158017000200142f285ff27aa0cf40a78013005e409c7028415070650c4a72402f8bfe0cf4198814f2bae2bcc34b9357288a533c3d786c68057001400b803d00b601140158079005e00041d8840100ff1d6c1fa861d2ae20434862402b8fda4f549dd83830056004c103944529c9011601780450002001400b84010eb601e430e810d007a0fd4ab8805b0762431203cc05b031a00f203bc2bd15461824376404580fa016c01e8017000a17949ea8383002606340be943109c900f600b8001000a18bc31a8078805f00f41d4807f000a005c9e8800101021fb49dd8207010e01dc01780cd008a02ac06983830e4100be00b8001000a01fc01e80810fda4eec0438077040e0ea400d80b31eba00bc177833308d5021e10387ed033218a43128697291e4d5c09482bb002229aa040c07f000a005c00086350a1901fe000807d00f2188c066805b000a005c20093d100fe4cec0558207116601da03fc005002e016c000801902fa046203cc001002e01f4317894d00b5017e0008bb305ee2aea02dc001002e0232022c92b00fd00f600b80010c5e2bcc00cc7f11d61005e002863b00320ec400b4019800a100400c803d206e003c14e82e50eb601f402e8001000a0fd430e8449021a2dc49e48b6e807b000481e8016803b0004137827d03210066000800f000a17fc14b801700fa0bc410393bb0fce1f2c1f280f505da0dfc15485e5067a053c07c821501be3e2ca9f805d033218541c78331070609c415e9407027616d422e801907f60b2c0db801d073e058c01e874706c6250409b88e508ee56ac6398e5d16d6092472f403d9ce239e463d85571cd500766ef8dd91bca371463084ab167500660008019060a2eb46138c2d17e203140cd401995a62ae45668ac915862b3c226959c802f01740008246801f01740008f35076201740008f3500170e3c0008f3507060e4404840098412085c0ce40078bbe08c4a18879708420e8c0034001800a10040008116800f08c404493f28003003c0008007012e09140ff80170011001e0009563000a00040ff800f2b6605f435382451dae1ec41f9831b04620ec49e88b49000e079401780e8800f00142008005000256cc00781ff063608c40be86a71dae1eb41d88327010200bc199838100bd00060038f6d000e03c41d4800f02ee00140008239019e076c068801d05e2006447f4001800a00042ef800700165284a4d81d48017001c0008411000a177c33d800102d6001c20880050bbe03c400786970d7e55e405e4001800a10040008007000a003c9e8826d001652344df8b48801755e426b8001000a003c9e8816b0166036c026800b0c12075c148803d0146031c0a3403d800a18f40be85e1183a0af2005c00f000e03c400293d105e221fc210869f043d0006003800f000a512c31380010022011400582908003001c9cb87e3072e526c0b580050c4e512c00793d1007a04440009414807b00143158627001e05dca4d93970fc60e5c15981d306f61ebc31a840d2896002c26b932d00b60d1437984a90079016e372870d0de1007630481410359002e9cb84d70f5e1f8c0644007801e05dc003823f012e0026a5e80ef01da02ec0a74007801e414c0bb800527a2001c02681e501620ccc30b80db2af202cc1a094b30c6a189c315800900b61e4c112808709521bca004c07d02ee00149e880090172330a003c00f2406414c0bb800527a2030c00e8239019e07ac0ed80d12ba232d400586bf0d7a177c31a862707e632e414781f11e0605d400392630f26021c03c803e810f003c9018cb9000a185438f80e51991001e0bb80070e3e1c941558cbe800f1f5c1178575000a18540728d9907421a3c0038cd08017003c829801d01a2033c11c920302ee00149e886350c4e01f414786c707e61ebc0f882ab005e0efc05f83e107ea002c11582cf010d0076007905302ee00149e880c3003a1afc35e956b0c4e022c02d82251426021403cc3bb07fe09da02dc00f20a6001431385df0d7a1afc0bb9263072e19fc3bc805b070216f403c408ba0d20c9a03cc00f20a6001431a8cb90c4e0cd418e83bf0e7e0b9c37e8092803b003c901801d005f00149e88401015500760079053144605dc00293d101661a9cafc88dd017e0df41bd80db0b6a16b4363808b061601143d787e90fc632d423d81f109ae0d6493183f505960efc1a2800b2992) (ReplayFast.packedGroup 6 0x1204cc09905fa0a2a04cc0350006060c690409786921802034c60300d1025614b829b0011024e28c811301e203aa045c003011502460018059062a022a047c001006a000c766408b800234d47d98d5080d30b5c03480f6806b4a4c04b803503ca038201ac097022e08fc08d83bb09ae053c02680348113413c85b408584de097c5179423014902066aa8c41140e282c69480891a9d00fe02c8f35075200fa03dc401001101de02e80ca805f196401740658002343c59182ff1afd01560008c3905fe3132028cd351fb23542017c2e924c900a61fe82a0804b0194175820f00a1007e04c805a803701940da814305d5005613783c6801f050c99d4009801e14140048395003d002600f800f02aa003c004801f046e508c0a78173281e05b400a807703da1b3c84f802502de28bc1c4832f029e000c20181f5062e015400d830f0689005600f800f02aa005400f800f071e08dc5178025005d005600784fd0a06000c00f940f046e01dca1181ed02de00240a78173037a00945128403062e0024a11814f02e60664014807b009e006c198836903c216dc00a8e57016a419c223407b8546022c670842319b900a619f80290546022c299844719c101de00f81e9001e053c03b802500060a9403d402f854a27c200fc025054a003caeb808506da00bc00f4077abae003a012c639004901c667f836119f500bea5f89f0804b00942f2800f2bae000c040814f00f500960078025053a05440ab806b0006575c5794025801e053c14e95d7000601ea007c00f0a0200b415280248037013c00d4025804a00b4017801e809701643634025804a279201bc0010c9500be0078003005d00961d8800f801e00dc00181990fd20094364403b957a0afc58840378c6a003e01b800f00760a944f2403b8096198401b82a50075012e36280378c7200dc330800f13ca00ee0008076806f003c31c81810002277c78687f110b1003e0078037003f0a9400f4037801e0a9401b939d00e100de00782a5011e000c352956b05aa54fc0258090801f00ec31c8627001e4e7404786bf000603640f193bb15e5003e04785df0d7a185400181990126021c79d82b9001e0e1c01b40938caa177c00182f301b20e3433f408f805a1b1201bcb5516e600dc59d403b8006021c0008b12806f00ec460401f80061a94047803715f900761ab835506960854329801e8037035c00d801c806f025401b810923520e648d14037a31a47dc01b809323c102568d681092401024e2fe9201040247da048d2d325864a3c8d585cf10a9005696392db24720054956408fa5a64b0c947839923f902368b28d4e81174b1c4ff927080d71a5c035405380a627f2044c68d00c101de1c78391070601da043d3fb12d1021600180d8802f0e0cab195f8801b005c452800d0625020602980dc80ff000c6518059062901f6001867c80f714349ab8af280f31f0c3da875c804f35440138d4e80ef30bc6508ca70242325a038c00300b253b4579404180060ef200ac041002901be24d81b280d7576419d406580ba07da030c2292745017e0b8890c80bb4a9c0cc40598002059a025c2e319c1005e020887507910046773950726fd002e16b82ac800b08bc5fa4003805a000c02d80951f6a0a94001823f28ca135c00880ed002d000e02586390002001464a89e10096002c001400580022ec40028ca503fe3264116804b0c2a2302025c0a10005001631a80050005011631b8fb5008a3ed43f183b72b960d741ad806506cd00163f186c50d921e6c7534003800a512c0ff800100be000c033827d13bd000e002944b0002000c13e8c9a80070014001944b013e001420681ff000218e4677840e80070014a2580f1081a4a9c1d481ff00021b1420886cf213e19fc001804b04fa0a1c02e840e80971b142f580052896012c20180992829012e1fb82a726590016002802d800218e464d400580d61b141b6806104de097c12b805f03fe00040378099050a0a0c26b82a7022e00142f580c3063e0c8418e802d0422294402c804b13ee354a025c04b17a101be362806100de045c84f828e80df1b14030909f297501ae03086c504de097c035809909ae045c193909f02b60a4a035d09f051901864d0805a80bf000431a87e90d9200947da89e0802309bc12f807100210176677808f0229003e1d387e3001e1b1a005c3a700de1f8c313800f0015016636286610002353c02c8d45187e0484693405b8002326a016c0cf01a200b202ccd5520ae3102025cbd71786066c5d0404585c21cbc02540258d221a4c012402b978e34d46a58d53045a0c6200fc20d018205e200ec59d07d9004600881411ed63e9200cc397063a0e0200bc23f017650ea007c6730cea07bc035400b8fc60162003c25504d20742002c515054d0006015800b000200640028017000e381481387ed2776081c99d839107b5002e0028401000a18ec007802b00c2007400580050c7601f4015933b040e4eec3f380190cfa005a005c019003a0ec4005401d800a18ec03e80450032000430a8b2906560f74015933b05da081c137801d04fa007c16f83e922423a4440287cb0b3101160008005052e00ac31d807d05da084c1d88019001500ae00b800503f2006600284010032575c015401980ba011400c800100b6073c03d8afc80b7001400b86bf00564eec103805d008a))) (q (ReplayFast.packedGroup 6 0x16c00583e5001a00041c8838f00b22f1c0138d151a9e355462089711aa64ef410383832676120c694400d80b60034007801b0b25003e02d809b00b6002c0068639054a09f4362800f001a002c02d894b2bae00d40008b130262021a00dc09b00b5003601a800d00330004028400d806a016c005800107ca4fac20a94710f961f9c1c783831aa635440138d4f1a2a35546948c410e4a15d422088810d5618c2005c00d001600041c88d54801b002c0068001003221146a740198b0a1df4005800d0d4a00041c78383010100360068001003500360058001001a0e3c620400d801600d40008d01178e354411183911aaa3b5c3d787f31a9e0e0c2ba854b00c234a447c8767034600340fd81632a623452005c00b000234d2005c00b05f600040458b12801700046804009aae202fc0044007803a001c12f826f00160064014401d800e086c10493ef003a007c08d401d8f8e1ed41d483a3270e3cd200cc3fb000f006430a87bd0f6a1f0c1d18007224e00fa003c003003a030c00382772be2000400c861504be0ea4010904505ae428c35c8d0a803b1ef43da87c3074600740d2803e80430e8c1d4808f006a000412f83a70042019c04c807919fe0ce416b9042803b006430a91268033006400e802304ee030c0d283a907463cd41d48277018606941d1863915e5008e00c825f04de1ef43da87c307520e8c01285ff012a0eec01f402187460ea4047800104be0e9c1a480991a25007600c8007034a1ef43da87c3074600fc12f826f00f5006600c825f04de0ea41d1829f00490066000825f04de0e9c1d483a3004a42bc152833f00f2026c0334017941e000c04640138d2e542a008c239004100360d187cf074204849b286b505b25672003c0c3001a001c19e8082800f0794003803501b1001e061800d030a02a416488511146212443681e5068201340a4825f09161e3c0af8089023e0044003816922bd0046021825f0926025c840400d80b60ff412f826f07f60a92005c25f04de0ea41d180248013110c0178444800f001c9338009257a1744000800b202a4ac2005c00b256e0434008400b8002001c933800b001a00461fe91a6801b001c9338009257a00040e0807e80172fbc95840098802469c004800724ce00042ee83f5256e4acc08686fe80130fec958400780b6002c001800723ea002495792b70026469c08486c50c6e0a5c0c0800100960d5c3f881cc8017016400585ff052e4a340068315006a469c0008007255e42444778187011e2efc122838305ae024c94c400d800e47d400585ff234e041c0188297251a01640008009257e4abc19e88ef143a00ec4068811029e217440c82f104ce3b9c039400b800e47d400492bf257a1ac4000800b163e042c95b400b80124afc35885cb00b2000400391f5255e03fc01a8bd311de00e40c391a7052a4a3418a800b253202fc00892b4800f002495f92af000e000c01a800d002e0a5c14a92bd234e00043588bd3030e23ba00bc00700060062006c8ef251a001c9578059062a00340c3801f234d00360008035011e2efc00b809e800f013c00492bf255e424400680d9003a0cf49199003071e078c79a8023052e0a540a092bd234e000402c86b1030e188c0038bd28047003406c838f1e6a0f0c02c82ec803b003400cc009257e013c9ea80572579004e2ff86c4801b013c06b80d9078602bc1c7948f006d002600491f528f6013c00691a70bfe0a5400792bd251a0004ab5929905ae004c0018d0b0d724ada009c00120f64ad432680ad00d20fdc959400d801247d400692b12a2e13f447792af030e00045e3400d91de4abc0c3800923ea004c95c849b0066003403740139d221e7c03e40098002006402c8023003a004c94c92af067a23bc00491a7020e00ec0a7933b1e6a2c2c1c8824105ae19dc042928c801319842ff8295257a4a3400482d71e6a342c585838307220e3c1d886b900aa33f403284411a11008e00c80130bd64abc02094a111de007c8d381872712023c95c838f2af9007600c92af1422014c8d39233030e007401a8bb0803b43ec28640198026030c2f58255004600640248a11052a007200cc059008a008c00180130bd64abc12a9091234e0cf4477806d007600f402f94230ca20062022c02300064abcaeb804711de508401d91a68047000c95780230fe2575c02c88ef0076469c2ff86c88077041cb08402380461fa40018013006e016495782ed26765124a2d820701ea01d48d38291000e041c01d40238006004c94c92af13e6073408391a7052a4a3416b800900e224da009d2af0caa000400981590142000c03180b700464abc000801304d20e2ca78819700d60e440228295039a041c8d340a18caa4abc00088650025018e95780010026195443284072ad24abc00080130caa17ac12a800300120a54140827d052e469c1da810707060732009c6550bd609544fe80132ad2101c1bf8383071619e403189f3007a277a04fc2d7253101fe1f792b280e74ad405f929880af00043c0402580fe2bca00dcd01086e3542004c5eb0012163403940098bd6006c024805706620e2c00483430049006e2f5801b0caa27f41c58158801f027c007838b05e5027e02785eb013e188c33e800301ad027e34b89a4801f013c2f585530e8a1634007409d8e6654a2002c0051c3208b46024005846a) (q (ReplayFast.packedGroup 3 0x224c43c95b51a9613c46a792eb09da3522001c00d00b2016c0058003001e0c5413e80068007000402d800b005a000c03b8d14800700046a9800d178e004c69a836500062c4c02d800b0022353c4b88017021a52340048a4507ae00aa009c02d00b253b2008c00b0026016a003d4cb00290016007800d0032147c00d801d000e001411c800b01e2016c02e80011aa22f1c6a780911a6a34543ed826f04fe0d7c00f81a113f6005c0088e031a950076007805b2996002a00dc05b0a3e002c13e80908033002c007805b2996003c006805b001601640fe80158016000402c8d51178e34546a78d53002a0c52007c0190762) (ReplayFast.packedGroup 1 0x16402d800b00060274001800b05a600040068bc71a2a058c0018059001600140078d51188256cc18a82231a6a09bc3ee835f075a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37831 : (runProg 6 (evenMask 217) (s37831,get4 s37831 0) p37831).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H4_R1_H1_R1_H1_R1.H2 := by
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
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z733 := (m.upC 14 0 [12, 30] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z736 := (m.upC 14 0 [10, 30] (by decide))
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
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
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
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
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
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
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
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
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
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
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
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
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
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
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
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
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
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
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
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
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
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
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
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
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
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3894 := (m.poolC true [7] [16, 32] 0 1 (by decide))
  have Z3902 := (m.poolC true [13] [16, 32] 0 1 (by decide))
  have Z3910 := (m.poolC true [21] [16, 32] 0 1 (by decide))
  have Z3938 := (m.poolC true [37] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3987 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4001 := (m.poolC true [7, 28] [16] 0 0 (by decide))
  have Z4003 := (m.poolC true [7, 28] [32] 0 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4037 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4057 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4059 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4145 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4189 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4261 := (m.poolC true [21, 26] [16] 0 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4263 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4279 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4297 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4299 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4301 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4303 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4305 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4307 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4617 := (m.poolC true [37, 61] [16] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4621 := (m.poolC true [38, 41] [16] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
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
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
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
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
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
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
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
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5887 := (m.poolC false [17] [30, 46] 1 0 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5914 := (m.poolC false [33] [30, 46] 0 1 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5926 := (m.poolC false [39] [30, 46] 0 1 (by decide))
  have Z5930 := (m.poolC false [40] [30, 46] 0 1 (by decide))
  have Z5938 := (m.poolC false [45] [30, 46] 0 1 (by decide))
  have Z5939 := (m.poolC false [45] [30, 46] 1 0 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5947 := (m.poolC false [53] [30, 46] 1 0 (by decide))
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
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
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
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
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
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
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
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 36] [30] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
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
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6645 := (m.poolC false [39, 53] [30] 0 0 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6649 := (m.poolC false [39, 57] [30] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6669 := (m.poolC false [40, 57] [30] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h20 h24 h38 h86 h88 h90 h92 h94 h100 h102 h104 h108
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u26 := (R u90 Z1288 90)
  have u30 := (R u94 Z1500 94)
  have u36 := (R u100 Z1818 100)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s37831 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3324,Z6223,(R u1 Z3 1)⟩,⟨(R u15 Z741 15),(R Z4268 u86 86),(R Z6979 u92 92),(R u15 Z741 15)⟩,⟨(R u108 (R u100 Z1864 100) 108),(R (R Z5023 u38 38) u102 102),(R u108 (R u100 Z1864 100) 108),(R u108 (R u100 Z1864 100) 108)⟩,⟨(R u49 Z2607 49),Z5661,(R u49 Z2607 49),(R u49 Z2607 49)⟩⟩,⟨⟨Z152,Z3585,Z6426,Z152⟩,⟨Z950,(R (R Z4608 u38 38) u102 102),(R Z7275 u104 104),Z950⟩,⟨Z2130,Z5168,Z2130,Z2130⟩,⟨(R (R Z2805 u86 86) u102 102),Z5820,(R (R Z2805 u86 86) u102 102),(R (R Z2805 u86 86) u102 102)⟩⟩,⟨⟨Z354,Z3762,Z6588,Z354⟩,⟨(R u24 Z1196 24),(R Z4777 u20 20),Z7786,(R u24 Z1196 24)⟩,⟨(R u108 (R u100 Z2285 100) 108),(R (R (R Z5318 u38 38) u86 86) u102 102),(R u108 (R u100 Z2285 100) 108),(R u108 (R u100 Z2285 100) 108)⟩,⟨(R Z2987 u26 26),Z5980,(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨Z565,Z4008,Z6710,Z565⟩,⟨Z1499,Z4881,Z1499,Z1499⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z5417 u86 86),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3185,Z6100,Z3185,Z3185⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3413,Z6258,(R u65 Z27 65)⟩,⟨Z758,(R Z4301 u86 86),Z7036,Z758⟩,⟨(R Z1920 u102 102),Z5047,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R (R Z2671 u20 20) u36 36),Z5725,(R (R Z2671 u20 20) u36 36),(R (R Z2671 u20 20) u36 36)⟩⟩,⟨⟨(R u1 Z200 1),Z3637,(R Z6464 u92 92),(R u1 Z200 1)⟩,⟨(R Z1019 u88 88),Z4660,Z7451,(R Z1019 u88 88)⟩,⟨(R Z2159 u44 44),(R (R Z5204 u20 20) u86 86),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u127 Z2852 127),Z5842,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u1 Z411 1),Z3811,Z6618,(R u1 Z411 1)⟩,⟨(R u90 Z1265 90),(R Z4797 u86 86),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨Z2321,(R Z5349 u86 86),Z2321,Z2321⟩,⟨(R u63 Z3019 63),Z6008,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u15 Z619 15),(R Z4058 u86 86),Z6762,(R u15 Z619 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z4905 u86 86),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2514 49),Z5462,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3224,Z6135,Z3224,Z3224⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3463,Z6292,(R u1 Z44 1)⟩,⟨(R u79 Z790 79),Z4360,Z7133,(R u79 Z790 79)⟩,⟨Z2022,(R (R (R Z5079 u38 38) u86 86) u102 102),Z2022,Z2022⟩,⟨(R u49 Z2706 49),Z5751,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨Z244,Z3684,Z6536,Z244⟩,⟨(R u24 Z1077 24),Z4738,(R Z7643 u92 92),(R u24 Z1077 24)⟩,⟨(R u108 Z2178 108),(R Z5244 u20 20),(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨(R Z2906 u104 104),Z5864,(R Z2906 u104 104),(R Z2906 u104 104)⟩⟩,⟨⟨Z463,Z3863,(R Z6646 u104 104),Z463⟩,⟨(R u94 (R u90 Z1333 90) 94),Z4835,(R u94 (R u90 Z1333 90) 94),(R u94 (R u90 Z1333 90) 94)⟩,⟨Z2354,(R Z5370 u86 86),Z2354,Z2354⟩,⟨Z3071,Z6034,Z3071,Z3071⟩⟩,⟨⟨Z678,Z4132,Z6885,Z678⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z4939 u86 86),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2536 113),Z5507,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u127 Z3258 127),Z6162,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3536,Z6340,(R u1 Z92 1)⟩,⟨(R (R Z886 u20 20) u26 26),(R (R Z4520 u38 38) u102 102),Z7199,(R (R Z886 u20 20) u26 26)⟩,⟨Z2086,(R (R Z5118 u38 38) u102 102),Z2086,Z2086⟩,⟨Z2753,(R (R Z5804 u38 38) u102 102),Z2753,Z2753⟩⟩,⟨⟨(R u15 Z305 15),Z3718,Z6562,(R u15 Z305 15)⟩,⟨Z1148,(R (R Z4759 u38 38) u102 102),Z7740,Z1148⟩,⟨(R u108 Z2223 108),(R (R (R Z5281 u20 20) u38 38) u102 102),(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R u113 Z2940 113),Z5942,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z512,Z3902,Z6671,Z512⟩,⟨Z1401,Z4856,Z1401,Z1401⟩,⟨Z2387,(R Z5397 u86 86),Z2387,Z2387⟩,⟨(R u63 Z3125 63),Z6068,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨Z710,(R (R Z4190 u20 20) u86 86),(R Z6920 u92 92),Z710⟩,⟨(R Z1787 u36 36),Z4962,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u113 Z2569 113),(R (R Z5622 u38 38) u102 102),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨(R u127 Z3291 127),Z6196,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3328,Z6228,(R u1 Z7 1)⟩,⟨(R u79 Z745 79),(R (R (R Z4278 u38 38) u86 86) u102 102),Z6999,(R u79 Z745 79)⟩,⟨Z1886,(R (R Z5027 u38 38) u102 102),Z1886,Z1886⟩,⟨(R u113 Z2624 113),Z5683,(R u113 Z2624 113),(R u113 Z2624 113)⟩⟩,⟨⟨(R (R Z165 u20 20) u36 36),Z3595,Z6438,(R (R Z165 u20 20) u36 36)⟩,⟨Z961,(R (R Z4616 u38 38) u102 102),Z7290,Z961⟩,⟨Z2135,Z5178,Z2135,Z2135⟩,⟨(R u63 Z2820 63),Z5824,(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨Z366,Z3767,Z6594,Z366⟩,⟨(R u24 (R Z1203 u20 20) 24),(R Z4783 u20 20),Z7804,(R u24 (R Z1203 u20 20) 24)⟩,⟨Z2295,(R Z5323 u86 86),Z2295,Z2295⟩,⟨(R u90 Z2995 90),Z5991,(R u90 Z2995 90),(R u90 Z2995 90)⟩⟩,⟨⟨Z586,Z4034,Z6714,Z586⟩,⟨(R u94 (R u90 Z1532 90) 94),Z4887,(R u94 (R u90 Z1532 90) 94),(R u94 (R u90 Z1532 90) 94)⟩,⟨Z2469,Z5439,Z2469,Z2469⟩,⟨Z3198,Z6106,Z3198,Z3198⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3432,(R Z6266 u104 104),(R u65 Z31 65)⟩,⟨(R u15 Z762 15),(R Z4305 u86 86),(R Z7070 u92 92),(R u15 Z762 15)⟩,⟨Z1978,Z5053,Z1978,Z1978⟩,⟨Z2684,Z5734,Z2684,Z2684⟩⟩,⟨⟨(R u1 Z211 1),Z3644,(R Z6472 u92 92),(R u1 Z211 1)⟩,⟨Z1023,Z4696,Z7486,Z1023⟩,⟨(R u108 Z2166 108),(R Z5209 u20 20),(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨Z2862,Z5847,Z2862,Z2862⟩⟩,⟨⟨(R u1 Z426 1),Z3829,Z6623,(R u1 Z426 1)⟩,⟨Z1273,Z4802,Z1273,Z1273⟩,⟨Z2331,(R (R (R Z5354 u38 38) u86 86) u102 102),Z2331,Z2331⟩,⟨(R u63 Z3036 63),Z6018,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u15 Z633 15),Z4078,(R Z6819 u92 92),(R u15 Z633 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z4916,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2524 49),(R (R Z5476 u38 38) u102 102),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u63 Z3242 63),Z6140,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3488,Z6310,(R u65 Z64 65)⟩,⟨(R u79 Z794 79),(R (R Z4436 u38 38) u102 102),Z7146,(R u79 Z794 79)⟩,⟨(R Z2028 u104 104),(R Z5083 u86 86),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u49 Z2717 49),(R (R Z5791 u38 38) u102 102),(R u49 Z2717 49),(R u49 Z2717 49)⟩⟩,⟨⟨(R Z269 u38 38),Z3690,Z6540,(R Z269 u38 38)⟩,⟨Z1083,Z4743,(R Z7649 u92 92),Z1083⟩,⟨Z2182,(R (R (R Z5259 u20 20) u38 38) u102 102),Z2182,Z2182⟩,⟨(R (R Z2910 u88 88) u104 104),Z5870,(R (R Z2910 u88 88) u104 104),(R (R Z2910 u88 88) u104 104)⟩⟩,⟨⟨(R Z480 u26 26),Z3873,(R Z6652 u104 104),(R Z480 u26 26)⟩,⟨Z1343,(R (R Z4840 u38 38) u102 102),Z1343,Z1343⟩,⟨Z2361,(R (R (R Z5383 u38 38) u86 86) u102 102),Z2361,Z2361⟩,⟨Z3082,Z6040,Z3082,Z3082⟩⟩,⟨⟨Z686,Z4147,Z6898,Z686⟩,⟨(R (R Z1734 u36 36) u38 38),(R Z4944 u86 86),(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨Z2541,(R (R Z5599 u38 38) u102 102),Z2541,Z2541⟩,⟨(R u127 Z3263 127),Z6167,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3547,Z6346,(R u1 Z104 1)⟩,⟨(R u90 Z904 90),Z4546,(R Z7228 u92 92),(R u90 Z904 90)⟩,⟨Z2104,Z5144,Z2104,Z2104⟩,⟨Z2775,(R (R Z5808 u38 38) u102 102),Z2775,Z2775⟩⟩,⟨⟨(R u15 Z318 15),Z3733,Z6567,(R u15 Z318 15)⟩,⟨Z1171,Z4763,(R Z7752 u104 104),Z1171⟩,⟨(R u108 Z2269 108),(R Z5289 u20 20),(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R u113 Z2952 113),Z5955,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u15 Z525 15),Z3978,Z6692,(R u15 Z525 15)⟩,⟨(R (R Z1418 u20 20) u26 26),(R (R Z4869 u38 38) u102 102),(R (R Z1418 u20 20) u26 26),(R (R Z1418 u20 20) u26 26)⟩,⟨(R Z2396 u102 102),(R Z5401 u86 86),(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨(R u63 Z3138 63),Z6079,(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨(R u94 Z716 94),(R Z4212 u20 20),(R Z6939 u104 104),(R u94 Z716 94)⟩,⟨(R u100 Z1797 100),Z4984,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u113 Z2573 113),Z5628,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨(R u127 Z3295 127),Z6202,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3353,Z6234,(R u65 Z19 65)⟩,⟨(R u79 Z749 79),(R Z4284 u86 86),(R Z7018 u104 104),(R u79 Z749 79)⟩,⟨(R Z1893 u38 38),Z5031,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u113 Z2635 113),(R (R Z5717 u38 38) u102 102),(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨(R u100 Z182 100),Z3615,Z6446,(R u100 Z182 100)⟩,⟨Z967,Z4628,(R Z7341 u92 92),Z967⟩,⟨Z2143,Z5192,Z2143,Z2143⟩,⟨(R u127 Z2834 127),Z5830,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨Z390,Z3774,Z6599,Z390⟩,⟨Z1235,(R Z4788 u86 86),(R Z7828 u104 104),Z1235⟩,⟨Z2303,(R Z5340 u86 86),Z2303,Z2303⟩,⟨(R u90 Z3004 90),Z5996,(R u90 Z3004 90),(R u90 Z3004 90)⟩⟩,⟨⟨(R Z590 u44 44),Z4039,Z6731,(R Z590 u44 44)⟩,⟨(R u94 (R u90 Z1539 90) 94),Z4895,(R u94 (R u90 Z1539 90) 94),(R u94 (R u90 Z1539 90) 94)⟩,⟨Z2478,(R (R Z5445 u38 38) u102 102),Z2478,Z2478⟩,⟨(R Z3203 u30 30),Z6118,(R Z3203 u30 30),(R Z3203 u30 30)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3439,Z6278,(R u1 Z36 1)⟩,⟨(R u15 Z766 15),(R Z4310 u86 86),Z7081,(R u15 Z766 15)⟩,⟨Z1989,(R Z5058 u20 20),Z1989,Z1989⟩,⟨Z2688,Z5740,Z2688,Z2688⟩⟩,⟨⟨(R u65 Z225 65),Z3651,(R Z6484 u92 92),(R u65 Z225 65)⟩,⟨Z1063,Z4710,Z7596,Z1063⟩,⟨Z2170,(R Z5214 u20 20),Z2170,Z2170⟩,⟨(R u24 Z2872 24),Z5851,(R u24 Z2872 24),(R u24 Z2872 24)⟩⟩,⟨⟨(R u65 Z441 65),Z3847,Z6628,(R u65 Z441 65)⟩,⟨(R u94 (R u90 Z1319 90) 94),Z4810,(R u94 (R u90 Z1319 90) 94),(R u94 (R u90 Z1319 90) 94)⟩,⟨Z2343,(R Z5361 u86 86),Z2343,Z2343⟩,⟨(R u127 Z3050 127),Z6023,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u79 Z647 79),Z4092,Z6842,(R u79 Z647 79)⟩,⟨(R (R Z1657 u88 88) u92 92),(R (R Z4921 u20 20) u86 86),(R (R Z1657 u88 88) u92 92),(R (R Z1657 u88 88) u92 92)⟩,⟨(R u113 Z2528 113),Z5484,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 Z3250 127),Z6147,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3495,Z6316,(R u65 Z68 65)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4460,Z7159,(R u49 (R u1 Z830 1) 49)⟩,⟨Z2040,(R Z5087 u86 86),Z2040,Z2040⟩,⟨(R u113 Z2731 113),(R (R Z5795 u38 38) u102 102),(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨Z284,Z3696,Z6547,Z284⟩,⟨(R u24 Z1092 24),Z4749,(R Z7665 u92 92),(R u24 Z1092 24)⟩,⟨Z2204,(R Z5263 u20 20),Z2204,Z2204⟩,⟨(R u49 Z2917 49),Z5890,(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R u90 Z488 90),Z3880,Z6662,(R u90 Z488 90)⟩,⟨Z1366,Z4847,Z1366,Z1366⟩,⟨(R Z2370 u38 38),(R (R (R Z5387 u38 38) u86 86) u102 102),(R Z2370 u38 38),(R Z2370 u38 38)⟩,⟨(R Z3094 u44 44),Z6052,(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R Z694 u30 30),Z4164,Z6902,(R Z694 u30 30)⟩,⟨(R u100 Z1752 100),(R Z4948 u86 86),(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R u49 Z2545 49),Z5603,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨(R u63 Z3267 63),Z6174,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3559,Z6411,(R u65 Z117 65)⟩,⟨Z934,(R (R Z4593 u38 38) u102 102),(R Z7234 u92 92),Z934⟩,⟨Z2109,(R (R Z5158 u38 38) u102 102),Z2109,Z2109⟩,⟨(R Z2779 u38 38),(R (R Z5812 u38 38) u102 102),(R Z2779 u38 38),(R Z2779 u38 38)⟩⟩,⟨⟨(R u79 Z334 79),Z3741,Z6572,(R u79 Z334 79)⟩,⟨(R Z1180 u88 88),Z4767,Z7764,(R Z1180 u88 88)⟩,⟨(R u108 Z2274 108),(R Z5300 u20 20),(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R u113 Z2958 113),Z5960,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u79 Z544 79),(R Z3987 u86 86),Z6698,(R u79 Z544 79)⟩,⟨Z1465,(R (R Z4873 u38 38) u102 102),Z1465,Z1465⟩,⟨(R Z2400 u102 102),(R Z5406 u86 86),(R Z2400 u102 102),(R Z2400 u102 102)⟩,⟨(R u127 Z3153 127),Z6088,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u15 Z727 15),(R Z4248 u20 20),Z6945,(R u15 Z727 15)⟩,⟨(R u100 Z1847 100),Z4999,(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨(R u113 Z2577 113),Z5638,(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨(R u127 Z3299 127),(R Z6208 u104 104),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3375,(R Z6246 u92 92),(R u65 Z23 65)⟩,⟨(R u79 Z753 79),(R Z4297 u86 86),Z7023,(R u79 Z753 79)⟩,⟨Z1911,Z5039,Z1911,Z1911⟩,⟨Z2658,(R (R Z5721 u38 38) u102 102),Z2658,Z2658⟩⟩,⟨⟨(R u100 Z186 100),Z3620,(R Z6456 u92 92),(R u100 Z186 100)⟩,⟨Z1006,Z4638,Z7422,Z1006⟩,⟨Z2153,(R (R Z5197 u20 20) u86 86),Z2153,Z2153⟩,⟨(R u127 Z2846 127),Z5835,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R (R Z403 u88 88) u104 104),Z3797,Z6607,(R (R Z403 u88 88) u104 104)⟩,⟨(R Z1259 u26 26),(R Z4793 u86 86),Z7852,(R Z1259 u26 26)⟩,⟨Z2313,(R Z5345 u86 86),Z2313,Z2313⟩,⟨(R u90 Z3010 90),(R Z6002 u104 104),(R u90 Z3010 90),(R u90 Z3010 90)⟩⟩,⟨⟨(R u108 Z604 108),Z4048,Z6749,(R u108 Z604 108)⟩,⟨Z1553,Z4900,Z1553,Z1553⟩,⟨(R Z2504 u104 104),(R (R Z5455 u38 38) u102 102),(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨Z3220,Z6130,Z3220,Z3220⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3456,Z6286,(R u1 Z40 1)⟩,⟨(R u79 Z786 79),(R (R Z4334 u38 38) u102 102),(R Z7114 u92 92),(R u79 Z786 79)⟩,⟨Z2002,(R Z5073 u86 86),Z2002,Z2002⟩,⟨(R u100 Z2692 100),Z5747,(R u100 Z2692 100),(R u100 Z2692 100)⟩⟩,⟨⟨(R u65 Z233 65),Z3666,(R Z6491 u92 92),(R u65 Z233 65)⟩,⟨(R Z1071 u86 86),Z4733,Z7629,(R Z1071 u86 86)⟩,⟨(R u108 Z2174 108),(R Z5220 u20 20),(R u108 Z2174 108),(R u108 Z2174 108)⟩,⟨(R u24 Z2878 24),Z5855,(R u24 Z2878 24),(R u24 Z2878 24)⟩⟩,⟨⟨(R u65 Z452 65),Z3858,(R Z6640 u104 104),(R u65 Z452 65)⟩,⟨(R u90 Z1323 90),Z4827,(R u90 Z1323 90),(R u90 Z1323 90)⟩,⟨Z2348,(R Z5366 u86 86),Z2348,Z2348⟩,⟨(R u127 Z3061 127),Z6028,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u79 Z659 79),Z4116,Z6870,(R u79 Z659 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R (R Z4928 u20 20) u38 38) u102 102),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2532 113),Z5499,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u127 Z3254 127),Z6156,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨Z88,Z3503,Z6334,Z88⟩,⟨(R u113 (R u65 Z856 65) 113),Z4484,(R Z7176 u92 92),(R u113 (R u65 Z856 65) 113)⟩,⟨(R (R Z2053 u36 36) u38 38),Z5094,(R (R Z2053 u36 36) u38 38),(R (R Z2053 u36 36) u38 38)⟩,⟨(R u113 Z2739 113),(R (R Z5799 u38 38) u102 102),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R (R Z297 u86 86) u102 102),Z3703,Z6556,(R (R Z297 u86 86) u102 102)⟩,⟨(R u24 Z1132 24),Z4753,(R Z7683 u92 92),(R u24 Z1132 24)⟩,⟨(R Z2214 u44 44),(R Z5267 u20 20),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u49 Z2927 49),(R Z5926 u104 104),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u90 Z501 90),Z3884,Z6667,(R u90 Z501 90)⟩,⟨(R Z1390 u92 92),Z4852,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2380,(R Z5393 u86 86),Z2380,Z2380⟩,⟨(R u108 Z3111 108),Z6063,(R u108 Z3111 108),(R u108 Z3111 108)⟩⟩,⟨⟨(R u94 Z703 94),Z4180,Z6913,(R u94 Z703 94)⟩,⟨Z1782,Z4953,Z1782,Z1782⟩,⟨(R u49 Z2549 49),(R (R Z5617 u38 38) u102 102),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨(R u63 Z3271 63),(R Z6186 u92 92),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3575,Z6418,(R u65 Z128 65)⟩,⟨(R Z940 u20 20),(R (R Z4600 u38 38) u102 102),Z7254,(R Z940 u20 20)⟩,⟨Z2115,(R (R Z5162 u38 38) u102 102),Z2115,Z2115⟩,⟨(R Z2801 u86 86),(R (R Z5816 u38 38) u102 102),(R Z2801 u86 86),(R Z2801 u86 86)⟩⟩,⟨⟨(R u79 Z343 79),Z3758,Z6579,(R u79 Z343 79)⟩,⟨(R u24 Z1186 24),(R Z4772 u20 20),(R Z7779 u104 104),(R u24 Z1186 24)⟩,⟨(R u108 (R u100 Z2279 100) 108),(R Z5311 u20 20),(R u108 (R u100 Z2279 100) 108),(R u108 (R u100 Z2279 100) 108)⟩,⟨Z2968,Z5966,Z2968,Z2968⟩⟩,⟨⟨(R u79 Z555 79),Z4001,Z6704,(R u79 Z555 79)⟩,⟨(R Z1471 u30 30),Z4877,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z5413 u86 86),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3165 127),Z6095,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u15 Z734 15),(R Z4262 u86 86),(R Z6973 u92 92),(R u15 Z734 15)⟩,⟨(R u100 Z1854 100),Z5008,(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R u49 Z2596 49),Z5651,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3318,Z6218,Z3318,Z3318⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3325,Z6224,(R u1 Z4 1)⟩,⟨(R u79 Z742 79),(R Z4270 u86 86),(R Z6980 u92 92),(R u79 Z742 79)⟩,⟨(R (R u100 Z1867 100) u104 104),(R (R Z5024 u38 38) u102 102),(R (R u100 Z1867 100) u104 104),(R (R u100 Z1867 100) u104 104)⟩,⟨(R u49 Z2610 49),(R (R Z5672 u38 38) u102 102),(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨(R Z162 u20 20),Z3587,Z6428,(R Z162 u20 20)⟩,⟨Z951,(R (R Z4610 u38 38) u102 102),(R Z7276 u104 104),Z951⟩,⟨Z2131,Z5173,Z2131,Z2131⟩,⟨Z2806,Z5821,Z2806,Z2806⟩⟩,⟨⟨(R u24 Z356 24),Z3763,Z6590,(R u24 Z356 24)⟩,⟨(R u24 Z1197 24),(R Z4780 u20 20),Z7793,(R u24 Z1197 24)⟩,⟨(R u108 (R u100 Z2286 100) 108),(R Z5319 u86 86),(R u108 (R u100 Z2286 100) 108),(R u108 (R u100 Z2286 100) 108)⟩,⟨(R Z2989 u26 26),(R Z5982 u92 92),(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨Z576,(R (R Z4014 u38 38) u102 102),Z6711,Z576⟩,⟨(R u94 (R u90 Z1527 90) 94),Z4882,(R u94 (R u90 Z1527 90) 94),(R u94 (R u90 Z1527 90) 94)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z5431,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3189,Z6102,Z3189,Z3189⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3417,Z6260,(R u65 Z28 65)⟩,⟨(R u15 Z759 15),(R Z4302 u86 86),Z7038,(R u15 Z759 15)⟩,⟨(R Z1922 u102 102),Z5048,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R (R Z2673 u20 20) u36 36),Z5727,(R (R Z2673 u20 20) u36 36),(R (R Z2673 u20 20) u36 36)⟩⟩,⟨⟨(R u1 Z201 1),Z3639,(R (R Z6466 u92 92) u104 104),(R u1 Z201 1)⟩,⟨(R Z1020 u92 92),Z4664,Z7459,(R Z1020 u92 92)⟩,⟨(R u108 Z2163 108),(R (R Z5205 u20 20) u86 86),(R u108 Z2163 108),(R u108 Z2163 108)⟩,⟨Z2855,Z5843,Z2855,Z2855⟩⟩,⟨⟨(R u1 Z414 1),Z3813,Z6619,(R u1 Z414 1)⟩,⟨(R u90 Z1267 90),(R Z4798 u86 86),(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨Z2326,(R Z5350 u86 86),Z2326,Z2326⟩,⟨(R u63 Z3024 63),Z6014,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4059 u86 86),(R Z6767 u92 92),(R u15 Z621 15)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z4906,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2515 49),(R (R Z5473 u38 38) u102 102),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u63 Z3235 63),Z6136,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3464,Z6298,(R u1 Z45 1)⟩,⟨(R u79 Z791 79),Z4426,Z7136,(R u79 Z791 79)⟩,⟨(R Z2024 u104 104),(R Z5080 u86 86),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u49 Z2707 49),Z5752,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨Z247,Z3686,Z6537,Z247⟩,⟨(R u24 Z1079 24),Z4739,(R (R Z7645 u92 92) u104 104),(R u24 Z1079 24)⟩,⟨Z2179,(R Z5245 u20 20),Z2179,Z2179⟩,⟨(R Z2907 u88 88),Z5865,(R Z2907 u88 88),(R Z2907 u88 88)⟩⟩,⟨⟨Z470,Z3864,(R Z6647 u104 104),Z470⟩,⟨(R u90 Z1334 90),Z4836,(R u90 Z1334 90),(R u90 Z1334 90)⟩,⟨Z2355,(R Z5371 u86 86),Z2355,Z2355⟩,⟨Z3073,Z6035,Z3073,Z3073⟩⟩,⟨⟨Z680,Z4140,Z6886,Z680⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z4940 u86 86),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2537 113),Z5587,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u127 Z3259 127),Z6163,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3538,Z6342,(R u1 Z100 1)⟩,⟨(R Z887 u20 20),Z4538,Z7200,(R Z887 u20 20)⟩,⟨Z2089,Z5124,Z2089,Z2089⟩,⟨Z2757,(R (R Z5805 u38 38) u102 102),Z2757,Z2757⟩⟩,⟨⟨(R u15 Z308 15),Z3719,Z6563,(R u15 Z308 15)⟩,⟨Z1155,Z4760,Z7744,Z1155⟩,⟨(R u108 Z2224 108),(R (R (R Z5282 u20 20) u38 38) u102 102),(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R u113 Z2943 113),Z5943,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u15 Z518 15),(R Z3910 u86 86),Z6672,(R u15 Z518 15)⟩,⟨Z1404,Z4857,Z1404,Z1404⟩,⟨Z2390,(R Z5398 u86 86),Z2390,Z2390⟩,⟨(R u63 Z3126 63),Z6070,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u94 Z711 94),(R (R Z4191 u20 20) u86 86),Z6923,(R u94 Z711 94)⟩,⟨(R Z1788 u36 36),Z4963,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u113 Z2570 113),(R (R Z5623 u38 38) u102 102),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨(R u127 Z3292 127),Z6198,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3345,Z6230,(R u1 Z8 1)⟩,⟨(R u79 Z746 79),(R (R (R Z4279 u38 38) u86 86) u102 102),Z7005,(R u79 Z746 79)⟩,⟨Z1887,(R (R Z5028 u38 38) u102 102),Z1887,Z1887⟩,⟨(R u113 Z2632 113),Z5684,(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨(R (R Z167 u20 20) u36 36),Z3596,Z6440,(R (R Z167 u20 20) u36 36)⟩,⟨Z964,(R (R Z4617 u38 38) u102 102),Z7292,Z964⟩,⟨Z2136,Z5187,Z2136,Z2136⟩,⟨(R u63 Z2821 63),Z5827,(R u63 Z2821 63),(R u63 Z2821 63)⟩⟩,⟨⟨(R u24 Z369 24),Z3769,Z6595,(R u24 Z369 24)⟩,⟨(R u24 (R Z1205 u20 20) 24),(R Z4784 u86 86),Z7807,(R u24 (R Z1205 u20 20) 24)⟩,⟨Z2300,(R Z5324 u86 86),Z2300,Z2300⟩,⟨(R u90 Z2998 90),Z5992,(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨(R Z587 u44 44),Z4036,Z6716,(R Z587 u44 44)⟩,⟨(R u94 (R u90 Z1533 90) 94),Z4888,(R u94 (R u90 Z1533 90) 94),(R u94 (R u90 Z1533 90) 94)⟩,⟨(R Z2475 u44 44),Z5440,(R Z2475 u44 44),(R Z2475 u44 44)⟩,⟨(R Z3199 u30 30),Z6108,(R Z3199 u30 30),(R Z3199 u30 30)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3433,(R Z6268 u104 104),(R u65 Z32 65)⟩,⟨(R u15 Z763 15),(R Z4306 u86 86),Z7078,(R u15 Z763 15)⟩,⟨Z1980,Z5054,Z1980,Z1980⟩,⟨(R u100 Z2685 100),Z5735,(R u100 Z2685 100),(R u100 Z2685 100)⟩⟩,⟨⟨(R u1 Z212 1),Z3645,(R Z6478 u92 92),(R u1 Z212 1)⟩,⟨Z1025,Z4700,Z7488,Z1025⟩,⟨Z2167,(R Z5210 u20 20),Z2167,Z2167⟩,⟨(R u24 Z2863 24),Z5848,(R u24 Z2863 24),(R u24 Z2863 24)⟩⟩,⟨⟨(R u65 Z434 65),Z3830,Z6624,(R u65 Z434 65)⟩,⟨Z1274,(R (R Z4804 u38 38) u102 102),Z1274,Z1274⟩,⟨Z2338,(R Z5356 u86 86),Z2338,Z2338⟩,⟨(R u63 Z3037 63),Z6019,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u15 Z634 15),Z4080,(R (R Z6822 u92 92) u104 104),(R u15 Z634 15)⟩,⟨Z1606,Z4917,Z1606,Z1606⟩,⟨(R u113 Z2525 113),(R (R Z5477 u38 38) u102 102),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u63 Z3247 63),(R Z6142 u104 104),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3489,Z6311,(R u65 Z65 65)⟩,⟨Z810,Z4440,(R Z7152 u104 104),Z810⟩,⟨Z2029,(R Z5084 u86 86),Z2029,Z2029⟩,⟨(R u49 Z2718 49),(R (R Z5792 u38 38) u102 102),(R u49 Z2718 49),(R u49 Z2718 49)⟩⟩,⟨⟨(R Z270 u38 38),Z3691,(R Z6542 u104 104),(R Z270 u38 38)⟩,⟨Z1086,Z4744,(R Z7650 u92 92),Z1086⟩,⟨Z2187,(R Z5260 u20 20),Z2187,Z2187⟩,⟨(R (R Z2911 u88 88) u104 104),Z5872,(R (R Z2911 u88 88) u104 104),(R (R Z2911 u88 88) u104 104)⟩⟩,⟨⟨Z481,Z3874,Z6658,Z481⟩,⟨Z1344,Z4841,Z1344,Z1344⟩,⟨Z2364,(R (R (R Z5384 u38 38) u86 86) u102 102),Z2364,Z2364⟩,⟨Z3084,Z6042,Z3084,Z3084⟩⟩,⟨⟨Z689,(R (R Z4154 u38 38) u102 102),Z6899,Z689⟩,⟨(R (R Z1735 u36 36) u38 38),(R Z4945 u86 86),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u49 Z2542 49),Z5600,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3264,Z6168,Z3264,Z3264⟩⟩⟩,⟨⟨⟨Z113,Z3551,Z6348,Z113⟩,⟨(R u90 Z905 90),Z4548,(R Z7229 u92 92),(R u90 Z905 90)⟩,⟨Z2105,Z5145,Z2105,Z2105⟩,⟨(R Z2776 u38 38),(R (R Z5809 u38 38) u102 102),(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨(R u15 Z320 15),Z3735,Z6568,(R u15 Z320 15)⟩,⟨(R Z1176 u88 88),Z4764,(R Z7753 u104 104),(R Z1176 u88 88)⟩,⟨(R u108 (R u100 Z2270 100) 108),(R Z5294 u20 20),(R u108 (R u100 Z2270 100) 108),(R u108 (R u100 Z2270 100) 108)⟩,⟨(R u113 Z2953 113),Z5956,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u15 Z531 15),Z3980,Z6694,(R u15 Z531 15)⟩,⟨(R (R Z1420 u20 20) u26 26),(R (R Z4870 u38 38) u102 102),(R (R Z1420 u20 20) u26 26),(R (R Z1420 u20 20) u26 26)⟩,⟨Z2397,(R Z5402 u86 86),Z2397,Z2397⟩,⟨(R u63 Z3140 63),Z6080,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u94 Z717 94),(R (R (R Z4220 u20 20) u38 38) u102 102),Z6942,(R u94 Z717 94)⟩,⟨Z1808,Z4988,Z1808,Z1808⟩,⟨(R u113 Z2574 113),Z5629,(R u113 Z2574 113),(R u113 Z2574 113)⟩,⟨(R u127 Z3296 127),Z6203,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3355,Z6236,(R u65 Z20 65)⟩,⟨(R u79 Z750 79),(R Z4286 u86 86),(R Z7019 u104 104),(R u79 Z750 79)⟩,⟨(R Z1894 u38 38),Z5032,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u113 Z2636 113),(R (R Z5718 u38 38) u102 102),(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R u100 Z183 100),Z3616,Z6447,(R u100 Z183 100)⟩,⟨Z969,Z4632,(R Z7380 u104 104),Z969⟩,⟨Z2144,(R (R Z5193 u20 20) u86 86),Z2144,Z2144⟩,⟨(R u127 Z2837 127),Z5832,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R Z400 u88 88),Z3793,Z6600,(R Z400 u88 88)⟩,⟨Z1251,(R (R (R Z4790 u38 38) u86 86) u102 102),(R Z7830 u104 104),Z1251⟩,⟨Z2304,(R Z5341 u86 86),Z2304,Z2304⟩,⟨(R u90 Z3006 90),Z5998,(R u90 Z3006 90),(R u90 Z3006 90)⟩⟩,⟨⟨Z593,Z4040,Z6738,Z593⟩,⟨(R u94 Z1542 94),Z4897,(R u94 Z1542 94),(R u94 Z1542 94)⟩,⟨(R Z2479 u44 44),Z5446,(R Z2479 u44 44),(R Z2479 u44 44)⟩,⟨(R u94 Z3212 94),Z6120,(R u94 Z3212 94),(R u94 Z3212 94)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3451,Z6280,(R u1 Z37 1)⟩,⟨(R u15 Z767 15),(R Z4312 u86 86),Z7106,(R u15 Z767 15)⟩,⟨Z1990,(R Z5062 u20 20),Z1990,Z1990⟩,⟨(R u100 Z2689 100),Z5742,(R u100 Z2689 100),(R u100 Z2689 100)⟩⟩,⟨⟨(R u65 Z226 65),Z3661,(R Z6486 u92 92),(R u65 Z226 65)⟩,⟨Z1064,Z4712,Z7604,Z1064⟩,⟨Z2171,(R Z5215 u20 20),Z2171,Z2171⟩,⟨Z2873,Z5852,Z2873,Z2873⟩⟩,⟨⟨(R u65 Z447 65),Z3848,(R Z6630 u104 104),(R u65 Z447 65)⟩,⟨(R u94 (R u90 Z1320 90) 94),Z4811,(R u94 (R u90 Z1320 90) 94),(R u94 (R u90 Z1320 90) 94)⟩,⟨Z2344,(R Z5362 u86 86),Z2344,Z2344⟩,⟨(R u127 Z3051 127),Z6024,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u79 Z648 79),Z4104,Z6847,(R u79 Z648 79)⟩,⟨Z1659,(R Z4922 u20 20),Z1659,Z1659⟩,⟨(R u113 Z2529 113),Z5487,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u127 Z3251 127),Z6148,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3496,Z6318,(R u65 Z69 65)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4464,Z7162,(R u49 (R u1 Z831 1) 49)⟩,⟨Z2050,Z5089,Z2050,Z2050⟩,⟨(R u113 Z2732 113),(R (R Z5796 u38 38) u102 102),(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R Z294 u86 86),Z3697,Z6548,(R Z294 u86 86)⟩,⟨Z1095,Z4750,(R (R Z7670 u92 92) u104 104),Z1095⟩,⟨(R Z2210 u44 44),(R Z5264 u20 20),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u49 Z2920 49),Z5914,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u90 Z491 90),Z3881,Z6663,(R u90 Z491 90)⟩,⟨Z1381,Z4848,Z1381,Z1381⟩,⟨Z2375,(R (R (R Z5388 u38 38) u86 86) u102 102),Z2375,Z2375⟩,⟨(R Z3096 u44 44),(R Z6054 u92 92),(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R Z695 u30 30),Z4168,(R Z6905 u92 92),(R Z695 u30 30)⟩,⟨(R u100 Z1753 100),(R Z4949 u86 86),(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R u49 Z2546 49),Z5604,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u63 Z3268 63),Z6176,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3560,Z6412,(R u65 Z118 65)⟩,⟨Z935,(R (R Z4594 u38 38) u102 102),(R Z7235 u92 92),Z935⟩,⟨Z2110,(R (R Z5159 u38 38) u102 102),Z2110,Z2110⟩,⟨Z2781,(R (R Z5813 u38 38) u102 102),Z2781,Z2781⟩⟩,⟨⟨(R u79 Z335 79),Z3745,(R Z6574 u104 104),(R u79 Z335 79)⟩,⟨Z1181,(R (R Z4768 u20 20) u86 86),Z7765,Z1181⟩,⟨(R u108 Z2275 108),(R Z5304 u20 20),(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨Z2961,Z5962,Z2961,Z2961⟩⟩,⟨⟨(R u79 Z545 79),(R Z3988 u86 86),Z6700,(R u79 Z545 79)⟩,⟨Z1466,(R (R Z4874 u38 38) u102 102),Z1466,Z1466⟩,⟨Z2401,(R Z5408 u86 86),Z2401,Z2401⟩,⟨(R u127 Z3162 127),Z6090,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u15 Z730 15),(R Z4254 u86 86),Z6968,(R u15 Z730 15)⟩,⟨(R u100 Z1848 100),Z5000,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨Z2593,Z5643,Z2593,Z2593⟩,⟨(R u127 Z3300 127),Z6210,(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3378,(R Z6248 u92 92),(R u65 Z24 65)⟩,⟨(R u79 Z754 79),(R Z4298 u86 86),Z7031,(R u79 Z754 79)⟩,⟨Z1912,Z5042,Z1912,Z1912⟩,⟨(R Z2668 u36 36),(R (R Z5722 u38 38) u102 102),(R Z2668 u36 36),(R Z2668 u36 36)⟩⟩,⟨⟨(R u100 Z187 100),Z3632,(R Z6458 u92 92),(R u100 Z187 100)⟩,⟨Z1012,Z4648,(R Z7431 u92 92),Z1012⟩,⟨Z2154,(R (R (R (R Z5199 u20 20) u38 38) u86 86) u102 102),Z2154,Z2154⟩,⟨(R u127 Z2847 127),Z5836,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R (R Z404 u88 88) u104 104),Z3799,Z6608,(R (R Z404 u88 88) u104 104)⟩,⟨(R Z1260 u26 26),(R Z4794 u86 86),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2315,(R Z5346 u86 86),Z2315,Z2315⟩,⟨(R u90 Z3011 90),(R Z6004 u104 104),(R u90 Z3011 90),(R u90 Z3011 90)⟩⟩,⟨⟨(R u108 Z606 108),Z4052,(R Z6752 u92 92),(R u108 Z606 108)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z4901,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2509 49),Z5458,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u94 Z3221 94),Z6131,(R u94 Z3221 94),(R u94 Z3221 94)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3458,Z6288,(R u1 Z41 1)⟩,⟨(R u79 Z787 79),(R (R Z4336 u38 38) u102 102),(R Z7116 u92 92),(R u79 Z787 79)⟩,⟨Z2015,(R Z5075 u86 86),Z2015,Z2015⟩,⟨(R u100 Z2693 100),Z5748,(R u100 Z2693 100),(R u100 Z2693 100)⟩⟩,⟨⟨(R u65 Z237 65),Z3668,(R Z6492 u92 92),(R u65 Z237 65)⟩,⟨(R Z1072 u86 86),(R Z4734 u20 20),Z7630,(R Z1072 u86 86)⟩,⟨(R u108 Z2175 108),(R Z5221 u20 20),(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨Z2880,Z5856,Z2880,Z2880⟩⟩,⟨⟨Z455,Z3859,(R Z6642 u104 104),Z455⟩,⟨(R u90 Z1324 90),(R (R Z4829 u38 38) u102 102),(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨Z2349,(R Z5367 u86 86),Z2349,Z2349⟩,⟨(R u127 Z3062 127),Z6030,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 Z660 79),(R Z4126 u86 86),Z6873,(R u79 Z660 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z4934 u20 20),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2533 113),Z5503,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u127 Z3255 127),Z6158,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3505,Z6336,(R u1 Z89 1)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4496,Z7186,(R u113 (R u65 Z857 65) 113)⟩,⟨(R Z2055 u36 36),Z5098,(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨(R u113 Z2744 113),(R (R Z5801 u38 38) u102 102),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),Z3704,Z6558,(R (R Z298 u86 86) u102 102)⟩,⟨(R u24 Z1135 24),Z4755,(R Z7684 u92 92),(R u24 Z1135 24)⟩,⟨(R u108 Z2217 108),(R (R (R Z5277 u20 20) u38 38) u102 102),(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u49 Z2929 49),Z5930,(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u90 Z502 90),Z3885,Z6668,(R u90 Z502 90)⟩,⟨(R Z1392 u92 92),Z4853,(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨Z2381,(R Z5394 u86 86),Z2381,Z2381⟩,⟨(R u108 Z3114 108),Z6064,(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨(R u94 Z705 94),Z4184,Z6914,(R u94 Z705 94)⟩,⟨Z1783,Z4954,Z1783,Z1783⟩,⟨(R u49 Z2550 49),(R (R Z5619 u38 38) u102 102),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨(R u63 Z3272 63),(R Z6188 u92 92),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3578,Z6420,(R u65 Z129 65)⟩,⟨(R Z941 u20 20),(R (R Z4602 u38 38) u102 102),Z7255,(R Z941 u20 20)⟩,⟨Z2116,(R (R Z5163 u38 38) u102 102),Z2116,Z2116⟩,⟨(R (R Z2802 u86 86) u102 102),Z5817,(R (R Z2802 u86 86) u102 102),(R (R Z2802 u86 86) u102 102)⟩⟩,⟨⟨(R u79 Z344 79),Z3759,Z6580,(R u79 Z344 79)⟩,⟨(R u24 Z1190 24),(R Z4773 u20 20),(R Z7780 u104 104),(R u24 Z1190 24)⟩,⟨(R u108 (R u100 Z2282 100) 108),(R Z5314 u86 86),(R u108 (R u100 Z2282 100) 108),(R u108 (R u100 Z2282 100) 108)⟩,⟨Z2976,Z5968,Z2976,Z2976⟩⟩,⟨⟨(R u79 Z556 79),Z4003,Z6706,(R u79 Z556 79)⟩,⟨(R u94 Z1478 94),Z4878,(R u94 Z1478 94),(R u94 Z1478 94)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z5414 u86 86),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3166 127),Z6096,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u15 Z735 15),(R Z4263 u86 86),(R Z6974 u92 92),(R u15 Z735 15)⟩,⟨(R u108 (R u100 Z1858 100) 108),Z5009,(R u108 (R u100 Z1858 100) 108),(R u108 (R u100 Z1858 100) 108)⟩,⟨(R u49 Z2597 49),(R (R Z5654 u38 38) u102 102),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3319,Z6219,Z3319,Z3319⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3326,Z6226,(R u1 Z5 1)⟩,⟨(R u79 Z743 79),(R Z4272 u86 86),(R Z6981 u92 92),(R u79 Z743 79)⟩,⟨Z1871,(R (R Z5025 u38 38) u102 102),Z1871,Z1871⟩,⟨(R u113 Z2621 113),(R (R Z5674 u38 38) u102 102),(R u113 Z2621 113),(R u113 Z2621 113)⟩⟩,⟨⟨(R Z163 u36 36),Z3589,Z6434,(R Z163 u36 36)⟩,⟨Z952,(R (R Z4612 u38 38) u102 102),Z7279,Z952⟩,⟨Z2133,Z5175,Z2133,Z2133⟩,⟨(R u63 Z2814 63),Z5822,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨Z364,Z3764,Z6591,Z364⟩,⟨(R u24 Z1198 24),(R Z4781 u20 20),Z7796,(R u24 Z1198 24)⟩,⟨(R u108 (R u100 Z2288 100) 108),(R Z5320 u86 86),(R u108 (R u100 Z2288 100) 108),(R u108 (R u100 Z2288 100) 108)⟩,⟨(R Z2990 u26 26),(R Z5984 u92 92),(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨Z577,(R (R Z4016 u38 38) u102 102),Z6712,Z577⟩,⟨(R u94 Z1529 94),Z4885,(R u94 Z1529 94),(R u94 Z1529 94)⟩,⟨Z2454,Z5432,Z2454,Z2454⟩,⟨Z3191,Z6103,Z3191,Z3191⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3418,Z6262,(R u65 Z29 65)⟩,⟨(R u15 Z760 15),(R Z4303 u86 86),Z7051,(R u15 Z760 15)⟩,⟨Z1923,Z5050,Z1923,Z1923⟩,⟨Z2678,Z5728,Z2678,Z2678⟩⟩,⟨⟨(R u1 Z206 1),Z3641,(R (R Z6468 u92 92) u104 104),(R u1 Z206 1)⟩,⟨(R (R Z1021 u88 88) u92 92),Z4676,(R Z7471 u104 104),(R (R Z1021 u88 88) u92 92)⟩,⟨(R u108 Z2164 108),(R (R Z5206 u20 20) u86 86),(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨Z2859,Z5844,Z2859,Z2859⟩⟩,⟨⟨(R u1 Z415 1),Z3817,Z6620,(R u1 Z415 1)⟩,⟨(R u90 Z1268 90),Z4800,(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨Z2328,(R Z5351 u86 86),Z2328,Z2328⟩,⟨(R u63 Z3025 63),Z6015,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4060 u86 86),Z6791,(R u15 Z622 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z4910,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2518 49),(R (R Z5474 u38 38) u102 102),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u63 Z3237 63),Z6138,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3465,(R Z6302 u92 92),(R u65 Z62 65)⟩,⟨(R u79 Z792 79),Z4428,Z7139,(R u79 Z792 79)⟩,⟨(R Z2025 u104 104),(R Z5081 u86 86),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u49 Z2712 49),(R (R Z5789 u38 38) u102 102),(R u49 Z2712 49),(R u49 Z2712 49)⟩⟩,⟨⟨Z261,Z3688,Z6538,Z261⟩,⟨(R u24 Z1080 24),Z4740,(R Z7646 u92 92),(R u24 Z1080 24)⟩,⟨Z2180,(R Z5247 u20 20),Z2180,Z2180⟩,⟨(R (R Z2908 u88 88) u104 104),Z5866,(R (R Z2908 u88 88) u104 104),(R (R Z2908 u88 88) u104 104)⟩⟩,⟨⟨Z472,Z3866,(R Z6648 u104 104),Z472⟩,⟨(R (R u90 Z1338 90) u92 92),Z4837,(R (R u90 Z1338 90) u92 92),(R (R u90 Z1338 90) u92 92)⟩,⟨Z2358,(R Z5372 u86 86),Z2358,Z2358⟩,⟨Z3075,Z6036,Z3075,Z3075⟩⟩,⟨⟨Z682,Z4144,(R Z6889 u92 92),Z682⟩,⟨Z1712,(R Z4941 u86 86),Z1712,Z1712⟩,⟨(R u113 Z2538 113),(R (R Z5589 u38 38) u102 102),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u127 Z3260 127),Z6164,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3545,Z6343,(R u1 Z101 1)⟩,⟨(R (R Z888 u20 20) u26 26),Z4542,Z7201,(R (R Z888 u20 20) u26 26)⟩,⟨Z2095,(R (R Z5139 u38 38) u102 102),Z2095,Z2095⟩,⟨Z2768,(R (R Z5806 u38 38) u102 102),Z2768,Z2768⟩⟩,⟨⟨(R u15 Z309 15),Z3722,Z6564,(R u15 Z309 15)⟩,⟨Z1167,Z4761,Z7747,Z1167⟩,⟨Z2229,(R (R (R Z5283 u20 20) u38 38) u102 102),Z2229,Z2229⟩,⟨(R u113 Z2946 113),Z5947,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u15 Z519 15),(R (R Z3938 u38 38) u102 102),Z6690,(R u15 Z519 15)⟩,⟨Z1413,Z4858,Z1413,Z1413⟩,⟨Z2393,(R Z5399 u86 86),Z2393,Z2393⟩,⟨(R u63 Z3127 63),Z6071,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u94 Z714 94),(R (R Z4192 u20 20) u86 86),(R Z6934 u92 92),(R u94 Z714 94)⟩,⟨(R Z1789 u36 36),Z4964,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u113 Z2571 113),(R (R Z5624 u38 38) u102 102),(R u113 Z2571 113),(R u113 Z2571 113)⟩,⟨(R u127 Z3293 127),Z6199,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3351,Z6231,(R u1 Z9 1)⟩,⟨(R u79 Z747 79),(R (R (R Z4280 u38 38) u86 86) u102 102),Z7007,(R u79 Z747 79)⟩,⟨Z1891,Z5029,Z1891,Z1891⟩,⟨(R u113 Z2633 113),Z5702,(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨(R u100 Z177 100),Z3613,Z6442,(R u100 Z177 100)⟩,⟨Z965,(R (R Z4620 u38 38) u102 102),Z7331,Z965⟩,⟨Z2141,Z5188,Z2141,Z2141⟩,⟨(R u63 Z2824 63),Z5828,(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R u24 Z372 24),Z3771,Z6596,(R u24 Z372 24)⟩,⟨(R u24 (R Z1207 u20 20) 24),(R Z4786 u86 86),Z7814,(R u24 (R Z1207 u20 20) 24)⟩,⟨Z2301,(R Z5325 u86 86),Z2301,Z2301⟩,⟨(R u90 Z3001 90),Z5994,(R u90 Z3001 90),(R u90 Z3001 90)⟩⟩,⟨⟨(R Z588 u44 44),Z4037,(R Z6719 u92 92),(R Z588 u44 44)⟩,⟨(R u94 Z1536 94),Z4891,(R u94 Z1536 94),(R u94 Z1536 94)⟩,⟨(R Z2476 u44 44),Z5441,(R Z2476 u44 44),(R Z2476 u44 44)⟩,⟨(R Z3200 u30 30),Z6110,(R Z3200 u30 30),(R Z3200 u30 30)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3434,Z6270,(R u65 Z34 65)⟩,⟨(R u15 Z764 15),(R Z4307 u86 86),Z7079,(R u15 Z764 15)⟩,⟨Z1983,Z5055,Z1983,Z1983⟩,⟨Z2686,Z5737,Z2686,Z2686⟩⟩,⟨⟨(R u1 Z213 1),Z3647,(R Z6480 u92 92),(R u1 Z213 1)⟩,⟨Z1046,Z4704,(R Z7574 u92 92),Z1046⟩,⟨Z2168,(R Z5211 u20 20),Z2168,Z2168⟩,⟨(R u24 Z2866 24),Z5849,(R u24 Z2866 24),(R u24 Z2866 24)⟩⟩,⟨⟨(R u65 Z437 65),Z3842,Z6626,(R u65 Z437 65)⟩,⟨Z1280,Z4807,Z1280,Z1280⟩,⟨Z2339,(R Z5359 u86 86),Z2339,Z2339⟩,⟨(R u127 Z3045 127),Z6020,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u79 Z645 79),(R (R Z4086 u38 38) u102 102),(R Z6826 u92 92),(R u79 Z645 79)⟩,⟨(R Z1629 u30 30),Z4918,(R Z1629 u30 30),(R Z1629 u30 30)⟩,⟨(R u113 Z2526 113),(R (R Z5478 u38 38) u102 102),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3248 127),(R Z6144 u104 104),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3491,Z6312,(R u65 Z66 65)⟩,⟨(R u49 (R u1 Z821 1) 49),Z4448,(R Z7155 u104 104),(R u49 (R u1 Z821 1) 49)⟩,⟨Z2038,(R Z5085 u86 86),Z2038,Z2038⟩,⟨(R u49 Z2719 49),(R (R Z5793 u38 38) u102 102),(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R Z272 u38 38),Z3692,(R Z6544 u104 104),(R Z272 u38 38)⟩,⟨(R u24 Z1088 24),Z4747,(R Z7651 u92 92),(R u24 Z1088 24)⟩,⟨Z2189,(R Z5261 u20 20),Z2189,Z2189⟩,⟨Z2912,Z5882,Z2912,Z2912⟩⟩,⟨⟨(R Z483 u26 26),Z3875,Z6659,(R Z483 u26 26)⟩,⟨Z1349,Z4845,Z1349,Z1349⟩,⟨Z2367,(R (R (R Z5385 u38 38) u86 86) u102 102),Z2367,Z2367⟩,⟨Z3086,Z6044,Z3086,Z3086⟩⟩,⟨⟨(R Z692 u30 30),(R (R Z4156 u38 38) u102 102),Z6900,(R Z692 u30 30)⟩,⟨(R Z1736 u36 36),(R Z4946 u86 86),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u49 Z2543 49),Z5601,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u63 Z3265 63),Z6170,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3553,(R Z6402 u92 92),(R u65 Z115 65)⟩,⟨(R Z913 u86 86),(R (R Z4590 u38 38) u102 102),(R Z7230 u92 92),(R Z913 u86 86)⟩,⟨Z2107,Z5147,Z2107,Z2107⟩,⟨(R Z2777 u38 38),(R (R Z5810 u38 38) u102 102),(R Z2777 u38 38),(R Z2777 u38 38)⟩⟩,⟨⟨(R u79 Z328 79),Z3737,Z6570,(R u79 Z328 79)⟩,⟨(R Z1177 u88 88),Z4765,Z7755,(R Z1177 u88 88)⟩,⟨(R u108 Z2271 108),(R Z5295 u20 20),(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨(R u113 Z2955 113),Z5958,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u79 Z539 79),(R Z3984 u20 20),Z6695,(R u79 Z539 79)⟩,⟨Z1447,(R (R Z4871 u38 38) u102 102),Z1447,Z1447⟩,⟨(R Z2398 u102 102),(R Z5403 u86 86),(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨(R u127 Z3151 127),Z6086,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z719,(R Z4242 u20 20),Z6943,Z719⟩,⟨Z1817,Z4989,Z1817,Z1817⟩,⟨(R u113 Z2575 113),Z5634,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨(R u127 Z3297 127),Z6204,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3357,Z6242,(R u65 Z21 65)⟩,⟨(R u79 Z751 79),(R Z4288 u86 86),(R Z7020 u104 104),(R u79 Z751 79)⟩,⟨(R Z1896 u38 38),Z5033,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨Z2647,(R (R Z5719 u38 38) u102 102),Z2647,Z2647⟩⟩,⟨⟨Z184,Z3618,Z6448,Z184⟩,⟨Z999,Z4634,Z7397,Z999⟩,⟨Z2145,(R (R Z5195 u20 20) u86 86),Z2145,Z2145⟩,⟨(R u127 Z2840 127),Z5833,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R Z401 u104 104),Z3794,(R Z6602 u104 104),(R Z401 u104 104)⟩,⟨Z1254,(R Z4791 u86 86),(R Z7832 u104 104),Z1254⟩,⟨Z2305,(R (R (R Z5343 u38 38) u86 86) u102 102),Z2305,Z2305⟩,⟨(R u90 Z3007 90),Z5999,(R u90 Z3007 90),(R u90 Z3007 90)⟩⟩,⟨⟨(R u108 Z595 108),Z4044,Z6742,(R u108 Z595 108)⟩,⟨(R u94 (R u90 Z1545 90) 94),Z4898,(R u94 (R u90 Z1545 90) 94),(R u94 (R u90 Z1545 90) 94)⟩,⟨(R u108 Z2492 108),Z5450,(R u108 Z2492 108),(R u108 Z2492 108)⟩,⟨Z3214,(R Z6122 u92 92),Z3214,Z3214⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3452,Z6282,(R u1 Z38 1)⟩,⟨(R u15 Z768 15),Z4324,(R Z7108 u92 92),(R u15 Z768 15)⟩,⟨Z1998,(R (R (R Z5064 u20 20) u38 38) u102 102),Z1998,Z1998⟩,⟨(R u100 Z2690 100),Z5743,(R u100 Z2690 100),(R u100 Z2690 100)⟩⟩,⟨⟨(R u65 Z227 65),Z3663,(R Z6487 u92 92),(R u65 Z227 65)⟩,⟨Z1065,Z4720,Z7611,Z1065⟩,⟨Z2172,(R Z5218 u20 20),Z2172,Z2172⟩,⟨(R u24 Z2875 24),Z5853,(R u24 Z2875 24),(R u24 Z2875 24)⟩⟩,⟨⟨(R u65 Z449 65),Z3849,(R Z6632 u104 104),(R u65 Z449 65)⟩,⟨(R u94 (R u90 Z1321 90) 94),Z4812,(R u94 (R u90 Z1321 90) 94),(R u94 (R u90 Z1321 90) 94)⟩,⟨Z2345,(R (R (R Z5364 u38 38) u86 86) u102 102),Z2345,Z2345⟩,⟨(R u127 Z3056 127),Z6026,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u79 Z656 79),Z4110,(R Z6866 u104 104),(R u79 Z656 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z4924 u20 20),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2530 113),Z5490,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3252 127),Z6154,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3498,(R Z6322 u104 104),(R u65 Z70 65)⟩,⟨(R u113 (R u65 Z847 65) 113),(R (R Z4478 u38 38) u102 102),Z7169,(R u113 (R u65 Z847 65) 113)⟩,⟨(R (R Z2051 u36 36) u38 38),Z5091,(R (R Z2051 u36 36) u38 38),(R (R Z2051 u36 36) u38 38)⟩,⟨(R u113 Z2733 113),(R (R Z5797 u38 38) u102 102),(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R Z295 u102 102),Z3699,Z6554,(R Z295 u102 102)⟩,⟨Z1129,(R Z4751 u20 20),(R (R Z7671 u92 92) u104 104),Z1129⟩,⟨(R Z2211 u44 44),(R Z5265 u20 20),(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R u49 Z2921 49),Z5915,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u90 Z497 90),Z3882,Z6664,(R u90 Z497 90)⟩,⟨(R Z1388 u92 92),(R (R Z4850 u38 38) u102 102),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2377,(R (R (R Z5389 u38 38) u86 86) u102 102),Z2377,Z2377⟩,⟨(R u108 Z3105 108),(R Z6056 u92 92),(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨(R Z697 u30 30),Z4172,Z6907,(R Z697 u30 30)⟩,⟨(R Z1763 u102 102),(R Z4950 u86 86),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u49 Z2547 49),Z5605,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨(R u63 Z3269 63),Z6182,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3561,Z6414,(R u65 Z126 65)⟩,⟨(R Z938 u20 20),(R (R Z4596 u38 38) u102 102),(R Z7236 u92 92),(R Z938 u20 20)⟩,⟨Z2112,(R (R Z5160 u38 38) u102 102),Z2112,Z2112⟩,⟨Z2790,(R (R Z5814 u38 38) u102 102),Z2790,Z2790⟩⟩,⟨⟨(R u79 Z340 79),Z3746,(R Z6576 u104 104),(R u79 Z340 79)⟩,⟨(R u24 Z1184 24),(R Z4769 u20 20),Z7766,(R u24 Z1184 24)⟩,⟨(R u108 (R u100 Z2276 100) 108),(R Z5307 u20 20),(R u108 (R u100 Z2276 100) 108),(R u108 (R u100 Z2276 100) 108)⟩,⟨Z2965,Z5963,Z2965,Z2965⟩⟩,⟨⟨(R u79 Z550 79),Z3992,Z6702,(R u79 Z550 79)⟩,⟨(R Z1468 u30 30),(R (R Z4875 u38 38) u102 102),(R Z1468 u30 30),(R Z1468 u30 30)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z5410 u86 86),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3163 127),Z6091,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u15 Z731 15),(R Z4256 u86 86),Z6970,(R u15 Z731 15)⟩,⟨(R u108 (R u100 Z1852 100) 108),(R (R Z5003 u38 38) u102 102),(R u108 (R u100 Z1852 100) 108),(R u108 (R u100 Z1852 100) 108)⟩,⟨Z2594,Z5647,Z2594,Z2594⟩,⟨Z3316,Z6211,Z3316,Z3316⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3380,Z6254,(R u65 Z25 65)⟩,⟨(R u79 Z755 79),(R Z4299 u86 86),Z7032,(R u79 Z755 79)⟩,⟨(R Z1918 u102 102),Z5043,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R Z2669 u20 20),(R (R Z5723 u38 38) u102 102),(R Z2669 u20 20),(R Z2669 u20 20)⟩⟩,⟨⟨Z188,Z3633,(R Z6460 u92 92),Z188⟩,⟨(R (R Z1017 u88 88) u92 92),Z4657,(R Z7432 u92 92),(R (R Z1017 u88 88) u92 92)⟩,⟨Z2155,(R (R Z5200 u20 20) u86 86),Z2155,Z2155⟩,⟨(R u127 Z2849 127),Z5838,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R (R Z405 u88 88) u104 104),Z3800,Z6615,(R (R Z405 u88 88) u104 104)⟩,⟨(R u90 Z1262 90),(R Z4795 u86 86),(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨Z2318,(R Z5347 u86 86),Z2318,Z2318⟩,⟨Z3012,Z6006,Z3012,Z3012⟩⟩,⟨⟨(R Z612 u92 92),(R Z4056 u20 20),(R Z6757 u104 104),(R Z612 u92 92)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z4902,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2510 49),Z5460,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u94 Z3222 94),Z6132,(R u94 Z3222 94),(R u94 Z3222 94)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3460,Z6290,(R u1 Z42 1)⟩,⟨(R u79 Z788 79),Z4352,(R Z7117 u92 92),(R u79 Z788 79)⟩,⟨Z2016,(R Z5076 u86 86),Z2016,Z2016⟩,⟨Z2695,Z5749,Z2695,Z2695⟩⟩,⟨⟨(R u65 Z238 65),Z3680,Z6534,(R u65 Z238 65)⟩,⟨(R Z1074 u86 86),(R Z4735 u86 86),Z7631,(R Z1074 u86 86)⟩,⟨(R u108 Z2176 108),(R Z5236 u20 20),(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨Z2886,Z5857,Z2886,Z2886⟩⟩,⟨⟨Z459,Z3860,(R Z6644 u104 104),Z459⟩,⟨(R u94 (R u90 Z1331 90) 94),Z4830,(R u94 (R u90 Z1331 90) 94),(R u94 (R u90 Z1331 90) 94)⟩,⟨Z2351,(R Z5368 u86 86),Z2351,Z2351⟩,⟨(R u127 Z3063 127),Z6031,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z671,(R Z4128 u86 86),Z6881,Z671⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z4935 u20 20),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2534 113),Z5505,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u127 Z3256 127),Z6159,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3517,Z6338,(R u1 Z90 1)⟩,⟨Z864,Z4512,(R Z7190 u92 92),Z864⟩,⟨Z2083,Z5099,Z2083,Z2083⟩,⟨(R u113 Z2745 113),(R (R Z5802 u38 38) u102 102),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R (R Z299 u86 86) u102 102),Z3708,Z6559,(R (R Z299 u86 86) u102 102)⟩,⟨(R u24 Z1139 24),Z4756,(R Z7685 u92 92),(R u24 Z1139 24)⟩,⟨(R u108 Z2218 108),(R (R (R Z5278 u20 20) u38 38) u102 102),(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨(R u49 Z2930 49),Z5938,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u90 Z504 90),Z3886,Z6669,(R u90 Z504 90)⟩,⟨Z1393,Z4854,Z1393,Z1393⟩,⟨Z2384,(R Z5395 u86 86),Z2384,Z2384⟩,⟨(R Z3119 u92 92),Z6066,(R Z3119 u92 92),(R Z3119 u92 92)⟩⟩,⟨⟨Z708,Z4188,Z6915,Z708⟩,⟨Z1785,Z4955,Z1785,Z1785⟩,⟨(R u49 Z2551 49),(R (R Z5620 u38 38) u102 102),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨(R u63 Z3273 63),Z6194,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3579,(R Z6422 u104 104),(R u65 Z130 65)⟩,⟨Z948,(R (R Z4604 u38 38) u102 102),Z7263,Z948⟩,⟨Z2121,(R (R Z5164 u38 38) u102 102),Z2121,Z2121⟩,⟨(R (R Z2803 u86 86) u102 102),Z5818,(R (R Z2803 u86 86) u102 102),(R (R Z2803 u86 86) u102 102)⟩⟩,⟨⟨(R u79 Z346 79),Z3760,Z6586,(R u79 Z346 79)⟩,⟨(R u24 Z1191 24),(R (R (R Z4775 u20 20) u38 38) u102 102),(R Z7781 u104 104),(R u24 Z1191 24)⟩,⟨(R u108 (R u100 Z2283 100) 108),(R Z5315 u86 86),(R u108 (R u100 Z2283 100) 108),(R u108 (R u100 Z2283 100) 108)⟩,⟨Z2977,Z5970,Z2977,Z2977⟩⟩,⟨⟨(R u79 Z557 79),Z4004,Z6707,(R u79 Z557 79)⟩,⟨(R u94 Z1481 94),Z4879,(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z5415 u86 86),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3177,Z6098,Z3177,Z3177⟩⟩,⟨⟨(R u15 Z736 15),(R Z4264 u86 86),(R (R Z6975 u92 92) u104 104),(R u15 Z736 15)⟩,⟨(R u108 (R u100 Z1859 100) 108),Z5011,(R u108 (R u100 Z1859 100) 108),(R u108 (R u100 Z1859 100) 108)⟩,⟨(R u49 Z2598 49),Z5659,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3320,Z6220,Z3320,Z3320⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3327,Z6227,(R u1 Z6 1)⟩,⟨(R u79 Z744 79),(R (R (R Z4277 u38 38) u86 86) u102 102),Z6998,(R u79 Z744 79)⟩,⟨Z1885,(R (R Z5026 u38 38) u102 102),Z1885,Z1885⟩,⟨(R u113 Z2622 113),(R (R Z5676 u38 38) u102 102),(R u113 Z2622 113),(R u113 Z2622 113)⟩⟩,⟨⟨(R (R Z164 u20 20) u36 36),Z3591,Z6436,(R (R Z164 u20 20) u36 36)⟩,⟨Z960,(R (R Z4614 u38 38) u102 102),Z7288,Z960⟩,⟨Z2134,Z5176,Z2134,Z2134⟩,⟨(R u63 Z2815 63),Z5823,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u24 Z365 24),Z3765,Z6592,(R u24 Z365 24)⟩,⟨(R u24 Z1202 24),(R Z4782 u20 20),(R Z7802 u104 104),(R u24 Z1202 24)⟩,⟨(R u108 Z2291 108),(R Z5321 u86 86),(R u108 Z2291 108),(R u108 Z2291 108)⟩,⟨Z2992,Z5990,Z2992,Z2992⟩⟩,⟨⟨Z579,Z4018,Z6713,Z579⟩,⟨(R u94 Z1530 94),Z4886,(R u94 Z1530 94),(R u94 Z1530 94)⟩,⟨Z2468,Z5436,Z2468,Z2468⟩,⟨Z3194,Z6104,Z3194,Z3194⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3420,Z6264,(R u65 Z30 65)⟩,⟨(R u15 Z761 15),(R Z4304 u86 86),Z7066,(R u15 Z761 15)⟩,⟨Z1977,Z5051,Z1977,Z1977⟩,⟨(R u100 Z2679 100),Z5729,(R u100 Z2679 100),(R u100 Z2679 100)⟩⟩,⟨⟨(R u1 Z207 1),Z3642,(R Z6470 u92 92),(R u1 Z207 1)⟩,⟨(R (R Z1022 u88 88) u92 92),Z4684,(R Z7472 u104 104),(R (R Z1022 u88 88) u92 92)⟩,⟨(R u108 Z2165 108),(R (R Z5207 u20 20) u86 86),(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨Z2860,Z5846,Z2860,Z2860⟩⟩,⟨⟨(R u1 Z420 1),Z3823,Z6622,(R u1 Z420 1)⟩,⟨(R u90 Z1271 90),Z4801,(R u90 Z1271 90),(R u90 Z1271 90)⟩,⟨Z2330,(R Z5352 u86 86),Z2330,Z2330⟩,⟨(R u63 Z3035 63),Z6016,(R u63 Z3035 63),(R u63 Z3035 63)⟩⟩,⟨⟨(R u15 Z632 15),Z4072,Z6817,(R u15 Z632 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z4912 u38 38) u102 102),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2520 49),(R (R Z5475 u38 38) u102 102),(R u49 Z2520 49),(R u49 Z2520 49)⟩,⟨(R u63 Z3239 63),Z6139,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3467,(R Z6304 u92 92),(R u65 Z63 65)⟩,⟨(R u79 Z793 79),(R (R Z4434 u38 38) u102 102),Z7143,(R u79 Z793 79)⟩,⟨(R Z2027 u104 104),(R Z5082 u86 86),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u49 Z2713 49),(R (R Z5790 u38 38) u102 102),(R u49 Z2713 49),(R u49 Z2713 49)⟩⟩,⟨⟨Z268,Z3689,Z6539,Z268⟩,⟨Z1082,(R (R Z4742 u38 38) u102 102),(R Z7648 u92 92),Z1082⟩,⟨Z2181,(R Z5255 u20 20),Z2181,Z2181⟩,⟨(R (R Z2909 u88 88) u104 104),Z5869,(R (R Z2909 u88 88) u104 104),(R (R Z2909 u88 88) u104 104)⟩⟩,⟨⟨Z474,Z3868,(R Z6649 u104 104),Z474⟩,⟨Z1341,Z4838,Z1341,Z1341⟩,⟨Z2360,(R (R (R Z5382 u38 38) u86 86) u102 102),Z2360,Z2360⟩,⟨Z3080,Z6038,Z3080,Z3080⟩⟩,⟨⟨Z684,Z4145,Z6897,Z684⟩,⟨(R (R Z1733 u36 36) u38 38),(R (R (R Z4943 u38 38) u86 86) u102 102),(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨(R u113 Z2540 113),Z5595,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u127 Z3261 127),Z6166,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3546,Z6344,(R u1 Z103 1)⟩,⟨(R Z889 u26 26),Z4544,Z7226,(R Z889 u26 26)⟩,⟨Z2096,Z5140,Z2096,Z2096⟩,⟨(R Z2774 u38 38),(R (R Z5807 u38 38) u102 102),(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨(R u15 Z315 15),Z3724,Z6566,(R u15 Z315 15)⟩,⟨Z1168,Z4762,(R Z7751 u104 104),Z1168⟩,⟨Z2241,(R (R (R Z5284 u20 20) u38 38) u102 102),Z2241,Z2241⟩,⟨(R u113 Z2947 113),Z5954,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u15 Z524 15),Z3976,Z6691,(R u15 Z524 15)⟩,⟨(R (R Z1415 u20 20) u26 26),(R (R Z4868 u38 38) u102 102),(R (R Z1415 u20 20) u26 26),(R (R Z1415 u20 20) u26 26)⟩,⟨(R Z2395 u102 102),(R Z5400 u86 86),(R Z2395 u102 102),(R Z2395 u102 102)⟩,⟨(R u63 Z3128 63),Z6072,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z715,(R Z4210 u20 20),Z6937,Z715⟩,⟨(R u100 Z1796 100),Z4965,(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u113 Z2572 113),Z5625,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨(R u127 Z3294 127),Z6200,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3352,Z6232,(R u1 Z18 1)⟩,⟨(R u79 Z748 79),(R Z4282 u86 86),Z7012,(R u79 Z748 79)⟩,⟨(R Z1892 u38 38),Z5030,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u113 Z2634 113),Z5705,(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨(R u100 Z180 100),Z3614,Z6444,(R u100 Z180 100)⟩,⟨Z966,Z4621,(R (R Z7336 u92 92) u104 104),Z966⟩,⟨Z2142,Z5190,Z2142,Z2142⟩,⟨(R u63 Z2826 63),Z5829,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨Z380,Z3773,Z6598,Z380⟩,⟨(R u24 (R Z1208 u20 20) 24),(R Z4787 u86 86),(R Z7822 u104 104),(R u24 (R Z1208 u20 20) 24)⟩,⟨Z2302,(R Z5326 u86 86),Z2302,Z2302⟩,⟨Z3002,Z5995,Z3002,Z3002⟩⟩,⟨⟨(R Z589 u44 44),Z4038,Z6729,(R Z589 u44 44)⟩,⟨(R u94 (R u90 Z1538 90) 94),Z4894,(R u94 (R u90 Z1538 90) 94),(R u94 (R u90 Z1538 90) 94)⟩,⟨(R Z2477 u44 44),Z5442,(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨(R Z3201 u30 30),Z6112,(R Z3201 u30 30),(R Z3201 u30 30)⟩⟩⟩,⟨⟨⟨Z35,Z3437,Z6272,Z35⟩,⟨(R u15 Z765 15),(R Z4308 u86 86),Z7080,(R u15 Z765 15)⟩,⟨Z1984,(R (R Z5057 u20 20) u86 86),Z1984,Z1984⟩,⟨(R u100 Z2687 100),Z5738,(R u100 Z2687 100),(R u100 Z2687 100)⟩⟩,⟨⟨(R u65 Z221 65),Z3649,(R Z6482 u92 92),(R u65 Z221 65)⟩,⟨Z1048,Z4708,(R Z7577 u92 92),Z1048⟩,⟨Z2169,(R (R (R Z5213 u20 20) u38 38) u102 102),Z2169,Z2169⟩,⟨Z2871,Z5850,Z2871,Z2871⟩⟩,⟨⟨(R u65 Z440 65),Z3843,Z6627,(R u65 Z440 65)⟩,⟨Z1287,Z4809,Z1287,Z1287⟩,⟨Z2342,(R Z5360 u86 86),Z2342,Z2342⟩,⟨(R u127 Z3049 127),Z6022,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u79 Z646 79),(R (R Z4088 u38 38) u102 102),(R Z6827 u92 92),(R u79 Z646 79)⟩,⟨(R u94 Z1648 94),Z4920,(R u94 Z1648 94),(R u94 Z1648 94)⟩,⟨(R u113 Z2527 113),(R (R Z5479 u38 38) u102 102),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3249 127),Z6146,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3493,Z6314,(R u65 Z67 65)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4458,(R Z7156 u104 104),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2039,(R Z5086 u86 86),Z2039,Z2039⟩,⟨(R u113 Z2727 113),(R (R Z5794 u38 38) u102 102),(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨Z275,Z3694,Z6546,Z275⟩,⟨(R u24 Z1089 24),Z4748,(R Z7658 u92 92),(R u24 Z1089 24)⟩,⟨Z2203,(R Z5262 u20 20),Z2203,Z2203⟩,⟨(R u49 Z2914 49),Z5887,(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨(R Z484 u26 26),Z3879,Z6660,(R Z484 u26 26)⟩,⟨Z1364,Z4846,Z1364,Z1364⟩,⟨(R Z2369 u38 38),(R (R (R Z5386 u38 38) u86 86) u102 102),(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨(R Z3092 u44 44),Z6050,(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨Z693,Z4160,Z6901,Z693⟩,⟨(R Z1737 u38 38),(R Z4947 u86 86),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u49 Z2544 49),Z5602,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u63 Z3266 63),Z6172,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3555,Z6410,(R u65 Z116 65)⟩,⟨Z917,(R (R Z4592 u38 38) u102 102),(R (R Z7231 u92 92) u104 104),Z917⟩,⟨Z2108,(R (R Z5157 u38 38) u102 102),Z2108,Z2108⟩,⟨(R Z2778 u38 38),(R (R Z5811 u38 38) u102 102),(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨(R u79 Z331 79),Z3739,Z6571,(R u79 Z331 79)⟩,⟨(R Z1179 u88 88),Z4766,Z7758,(R Z1179 u88 88)⟩,⟨(R u108 (R u100 Z2273 100) 108),(R Z5296 u20 20),(R u108 (R u100 Z2273 100) 108),(R u108 (R u100 Z2273 100) 108)⟩,⟨(R u113 Z2956 113),Z5959,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u79 Z543 79),(R Z3986 u86 86),Z6696,(R u79 Z543 79)⟩,⟨Z1464,(R (R Z4872 u38 38) u102 102),Z1464,Z1464⟩,⟨(R Z2399 u102 102),(R Z5404 u86 86),(R Z2399 u102 102),(R Z2399 u102 102)⟩,⟨(R u127 Z3152 127),Z6087,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u15 Z726 15),(R Z4244 u20 20),Z6944,(R u15 Z726 15)⟩,⟨(R u108 (R u100 Z1846 100) 108),Z4991,(R u108 (R u100 Z1846 100) 108),(R u108 (R u100 Z1846 100) 108)⟩,⟨(R u113 Z2576 113),Z5636,(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨(R u127 Z3298 127),(R Z6206 u104 104),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3359,Z6244,(R u65 Z22 65)⟩,⟨(R u79 Z752 79),(R Z4292 u86 86),(R Z7021 u104 104),(R u79 Z752 79)⟩,⟨Z1897,Z5038,Z1897,Z1897⟩,⟨Z2652,(R (R Z5720 u38 38) u102 102),Z2652,Z2652⟩⟩,⟨⟨(R u100 Z185 100),Z3619,(R Z6454 u92 92),(R u100 Z185 100)⟩,⟨Z1000,Z4636,(R Z7416 u104 104),Z1000⟩,⟨Z2146,(R (R Z5196 u20 20) u86 86),Z2146,Z2146⟩,⟨(R u127 Z2841 127),Z5834,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),Z3795,(R Z6604 u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨(R Z1257 u26 26),(R Z4792 u86 86),Z7839,(R Z1257 u26 26)⟩,⟨Z2312,(R Z5344 u86 86),Z2312,Z2312⟩,⟨(R u90 Z3009 90),Z6000,(R u90 Z3009 90),(R u90 Z3009 90)⟩⟩,⟨⟨Z602,Z4046,Z6747,Z602⟩,⟨(R u94 (R Z1550 u86 86) 94),Z4899,(R u94 (R Z1550 u86 86) 94),(R u94 (R Z1550 u86 86) 94)⟩,⟨(R u108 Z2499 108),Z5451,(R u108 Z2499 108),(R u108 Z2499 108)⟩,⟨(R u94 Z3218 94),(R Z6124 u92 92),(R u94 Z3218 94),(R u94 Z3218 94)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3454,Z6284,(R u1 Z39 1)⟩,⟨(R u79 Z785 79),Z4328,(R Z7112 u92 92),(R u79 Z785 79)⟩,⟨Z2001,(R Z5070 u20 20),Z2001,Z2001⟩,⟨Z2691,Z5744,Z2691,Z2691⟩⟩,⟨⟨(R u65 Z232 65),Z3665,(R Z6490 u92 92),(R u65 Z232 65)⟩,⟨(R Z1070 u86 86),Z4724,(R Z7617 u104 104),(R Z1070 u86 86)⟩,⟨(R u108 Z2173 108),(R Z5219 u20 20),(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨(R u24 Z2877 24),Z5854,(R u24 Z2877 24),(R u24 Z2877 24)⟩⟩,⟨⟨(R u65 Z450 65),Z3854,(R Z6638 u104 104),(R u65 Z450 65)⟩,⟨(R u90 Z1322 90),Z4826,(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨Z2347,(R Z5365 u86 86),Z2347,Z2347⟩,⟨(R u127 Z3057 127),Z6027,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u79 Z657 79),Z4112,(R Z6867 u104 104),(R u79 Z657 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z4926 u20 20),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2531 113),Z5496,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 Z3253 127),Z6155,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3500,Z6328,(R u65 Z71 65)⟩,⟨(R u113 (R u65 Z853 65) 113),(R (R Z4480 u38 38) u102 102),Z7170,(R u113 (R u65 Z853 65) 113)⟩,⟨(R (R Z2052 u36 36) u38 38),(R (R Z5093 u38 38) u102 102),(R (R Z2052 u36 36) u38 38),(R (R Z2052 u36 36) u38 38)⟩,⟨(R u113 Z2738 113),(R (R Z5798 u38 38) u102 102),(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),Z3701,Z6555,(R (R Z296 u86 86) u102 102)⟩,⟨(R u24 Z1130 24),(R Z4752 u86 86),(R Z7677 u92 92),(R u24 Z1130 24)⟩,⟨(R Z2212 u44 44),(R Z5266 u20 20),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u49 Z2926 49),Z5918,(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R u90 Z499 90),Z3883,Z6666,(R u90 Z499 90)⟩,⟨(R Z1389 u92 92),Z4851,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2378,(R Z5390 u86 86),Z2378,Z2378⟩,⟨(R u108 Z3109 108),Z6062,(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩,⟨⟨Z702,Z4176,(R Z6910 u104 104),Z702⟩,⟨Z1765,(R Z4951 u86 86),Z1765,Z1765⟩,⟨(R u49 Z2548 49),Z5607,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨(R u63 Z3270 63),Z6184,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3572,Z6416,(R u65 Z127 65)⟩,⟨(R Z939 u20 20),(R (R Z4598 u38 38) u102 102),(R Z7237 u92 92),(R Z939 u20 20)⟩,⟨Z2113,(R (R Z5161 u38 38) u102 102),Z2113,Z2113⟩,⟨(R Z2800 u102 102),(R (R Z5815 u38 38) u102 102),(R Z2800 u102 102),(R Z2800 u102 102)⟩⟩,⟨⟨(R u79 Z341 79),Z3756,Z6578,(R u79 Z341 79)⟩,⟨(R u24 Z1185 24),(R Z4771 u20 20),Z7768,(R u24 Z1185 24)⟩,⟨(R u108 (R u100 Z2277 100) 108),(R Z5310 u20 20),(R u108 (R u100 Z2277 100) 108),(R u108 (R u100 Z2277 100) 108)⟩,⟨Z2966,Z5964,Z2966,Z2966⟩⟩,⟨⟨(R u79 Z551 79),Z4000,Z6703,(R u79 Z551 79)⟩,⟨(R Z1470 u30 30),Z4876,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z5412 u86 86),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3164 127),Z6092,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u15 Z733 15),(R Z4261 u86 86),(R Z6972 u92 92),(R u15 Z733 15)⟩,⟨(R u108 (R u100 Z1853 100) 108),Z5005,(R u108 (R u100 Z1853 100) 108),(R u108 (R u100 Z1853 100) 108)⟩,⟨(R u49 Z2595 49),Z5650,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3317,Z6212,Z3317,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3412,Z6256,(R u65 Z26 65)⟩,⟨(R u79 Z757 79),(R Z4300 u86 86),Z7034,(R u79 Z757 79)⟩,⟨(R Z1919 u102 102),Z5044,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R (R Z2670 u20 20) u36 36),(R (R Z5724 u38 38) u102 102),(R (R Z2670 u20 20) u36 36),(R (R Z2670 u20 20) u36 36)⟩⟩,⟨⟨Z194,Z3635,(R Z6462 u92 92),Z194⟩,⟨(R (R Z1018 u88 88) u92 92),Z4658,(R Z7433 u92 92),(R (R Z1018 u88 88) u92 92)⟩,⟨Z2156,(R (R Z5201 u20 20) u86 86),Z2156,Z2156⟩,⟨(R u127 Z2850 127),Z5839,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨Z406,Z3810,Z6616,Z406⟩,⟨(R u90 Z1264 90),(R Z4796 u86 86),(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨Z2319,(R Z5348 u86 86),Z2319,Z2319⟩,⟨Z3018,Z6007,Z3018,Z3018⟩⟩,⟨⟨Z618,(R Z4057 u86 86),Z6761,Z618⟩,⟨(R u63 (R u15 Z1572 15) 63),Z4903,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2511 49),Z5461,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u94 Z3223 94),Z6134,(R u94 Z3223 94),(R u94 Z3223 94)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3462,Z6291,(R u1 Z43 1)⟩,⟨(R u79 Z789 79),Z4356,Z7131,(R u79 Z789 79)⟩,⟨Z2019,(R Z5077 u86 86),Z2019,Z2019⟩,⟨Z2700,Z5750,Z2700,Z2700⟩⟩,⟨⟨(R u65 Z239 65),Z3683,Z6535,(R u65 Z239 65)⟩,⟨Z1075,Z4736,Z7632,Z1075⟩,⟨(R u108 Z2177 108),(R (R (R Z5238 u20 20) u38 38) u102 102),(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨Z2896,Z5863,Z2896,Z2896⟩⟩,⟨⟨Z460,Z3861,(R Z6645 u104 104),Z460⟩,⟨(R u94 (R u90 Z1332 90) 94),Z4834,(R u94 (R u90 Z1332 90) 94),(R u94 (R u90 Z1332 90) 94)⟩,⟨Z2352,(R Z5369 u86 86),Z2352,Z2352⟩,⟨Z3068,Z6032,Z3068,Z3068⟩⟩,⟨⟨Z676,Z4130,Z6884,Z676⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z4937 u86 86),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2535 113),Z5506,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u127 Z3257 127),Z6160,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3519,Z6339,(R u1 Z91 1)⟩,⟨(R (R Z885 u20 20) u26 26),(R (R Z4518 u38 38) u102 102),(R Z7195 u104 104),(R (R Z885 u20 20) u26 26)⟩,⟨Z2084,Z5116,Z2084,Z2084⟩,⟨Z2750,(R (R Z5803 u38 38) u102 102),Z2750,Z2750⟩⟩,⟨⟨Z300,Z3716,Z6560,Z300⟩,⟨Z1141,Z4757,(R Z7687 u92 92),Z1141⟩,⟨(R u108 Z2219 108),(R (R (R Z5280 u20 20) u38 38) u102 102),(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R u49 Z2932 49),Z5939,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z507,Z3894,Z6670,Z507⟩,⟨Z1400,Z4855,Z1400,Z1400⟩,⟨Z2386,(R Z5396 u86 86),Z2386,Z2386⟩,⟨Z3124,Z6067,Z3124,Z3124⟩⟩,⟨⟨(R u94 Z709 94),(R (R Z4189 u20 20) u86 86),Z6916,(R u94 Z709 94)⟩,⟨(R Z1786 u36 36),(R (R Z4957 u38 38) u102 102),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u113 Z2568 113),(R (R Z5621 u38 38) u102 102),(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨(R u63 Z3274 63),Z6195,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩,⟨⟨⟨Z141,Z3582,(R Z6424 u104 104),Z141⟩,⟨Z949,(R (R Z4606 u38 38) u102 102),(R Z7274 u104 104),Z949⟩,⟨Z2122,Z5166,Z2122,Z2122⟩,⟨(R (R Z2804 u86 86) u102 102),Z5819,(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩⟩,⟨⟨Z353,Z3761,Z6587,Z353⟩,⟨(R u24 Z1192 24),(R Z4776 u20 20),Z7783,(R u24 Z1192 24)⟩,⟨(R u108 Z2284 108),(R Z5316 u86 86),(R u108 Z2284 108),(R u108 Z2284 108)⟩,⟨Z2986,Z5978,Z2986,Z2986⟩⟩,⟨⟨Z562,Z4006,Z6708,Z562⟩,⟨(R u94 Z1482 94),Z4880,(R u94 Z1482 94),(R u94 Z1482 94)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z5416 u86 86),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3183,Z6099,Z3183,Z3183⟩⟩,⟨⟨(R u15 Z737 15),(R Z4266 u86 86),(R Z6978 u92 92),(R u15 Z737 15)⟩,⟨(R u100 Z1860 100),(R (R Z5021 u38 38) u102 102),(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨(R u49 Z2606 49),Z5660,(R u49 Z2606 49),(R u49 Z2606 49)⟩,⟨Z3321,Z6222,Z3321,Z3321⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37831 ok37831)
