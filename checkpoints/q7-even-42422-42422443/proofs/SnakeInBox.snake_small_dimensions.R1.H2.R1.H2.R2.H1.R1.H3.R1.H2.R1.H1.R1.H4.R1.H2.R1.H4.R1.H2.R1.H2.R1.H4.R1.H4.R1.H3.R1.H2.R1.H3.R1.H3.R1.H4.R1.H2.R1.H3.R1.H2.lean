import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H4_R1_H2_R1_H3_R1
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
private def s37576 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3227941) (lf 1062964968028782600) (lf 57349)) (node (lf 2214797329) (lf 117660831105108) (lf 8560136024794692288562) (lf 2214797329)) (node (lf 99740291233317385788735498) (lf 138546787516462) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 15638241477) (lf 122606686879780) (lf 15638241477) (lf 15638241477))) (node (node (lf 5033271307) (lf 3408215) (lf 7969840193544191967244) (lf 5033271307)) (node (lf 91277957943849737030778894) (lf 900819985864507408) (lf 8707854098070271393852) (lf 91277957943849737030778894)) (node (lf 63227757748243) (lf 1008926169741606976) (lf 63227757748243) (lf 63227757748243)) (node (lf 7584211047) (lf 891817741525762098) (lf 7584211047) (lf 7584211047))) (node (node (lf 10268876947) (lf 3539327) (lf 7969876226739257507860) (lf 10268876947)) (node (lf 16711622809) (lf 8264843990133075312664) (lf 16711622809) (lf 16711622809)) (node (lf 48933972287513) (lf 1135030259721961556) (lf 48933972287513) (lf 48933972287513)) (node (lf 141303956185305) (lf 1044943972181205062) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 8043618171440365453450) (lf 1116999920441557020) (lf 1044943972181000228) (lf 8043618171440365453450)) (node (lf 6778691653) (lf 1134992876326207516) (lf 6778691653) (lf 6778691653)) (node (lf 8389369885) (lf 860268902083624972) (lf 8389369885) (lf 8389369885)) (node (lf 2056383) (lf 909808493555515400) (lf 2056383) (lf 2056383)))) (node (node (node (lf 1597575) (lf 3522863) (lf 8117234002149041668108) (lf 1597575)) (node (lf 1400995) (lf 1135024766928781398) (lf 8560136028093227171896) (lf 1400995)) (node (lf 5033730061) (lf 1008906378532257846) (lf 5033730061) (lf 5033730061)) (node (lf 16577781959) (lf 122609103093796) (lf 16577781959) (lf 16577781959))) (node (node (lf 15944059559947) (lf 3375457) (lf 8117477196528920117260) (lf 15944059559947)) (node (lf 12416606357) (lf 117653516058640) (lf 8117540277710028996676) (lf 12416606357)) (node (lf 5973385299) (lf 963880277192114248) (lf 5973385299) (lf 5973385299)) (node (lf 1007731) (lf 945860937456959544) (lf 1007731) (lf 1007731))) (node (node (lf 12282175639) (lf 107214866432016) (lf 8707836061681529323540) (lf 12282175639)) (node (lf 9224227824150620029098) (lf 7379535382582227583000) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 123709622395033) (lf 9298276025712291807322) (lf 123709622395033) (lf 123709622395033)) (node (lf 8255135803) (lf 1062960569982378058) (lf 8255135803) (lf 8255135803))) (node (node (lf 86322065875085) (lf 927848737836482614) (lf 7305676356389798494246) (lf 86322065875085)) (node (lf 118211393167559) (lf 1134992876326354972) (lf 118211393167559) (lf 118211393167559)) (node (lf 1843423) (lf 891789698409218060) (lf 1843423) (lf 1843423)) (node (lf 8657969217) (lf 882796790993436680) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 4630683653) (lf 3506491) (lf 6567788564747913576460) (lf 4630683653)) (node (lf 1515687) (lf 819738698689216528) (lf 8707773031077955321912) (lf 1515687)) (node (lf 5302214727) (lf 9150485882748046737466) (lf 5302214727) (lf 5302214727)) (node (lf 136904835899593) (lf 1004400584578973734) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 13892706439) (lf 3178861) (lf 882786895388770324) (lf 13892706439)) (node (lf 65424633159703) (lf 981897974504865808) (lf 8707908146763358076998) (lf 65424633159703)) (node (lf 48934106587207) (lf 9150593976835685220424) (lf 48934106587207) (lf 48934106587207)) (node (lf 1675407239156744276) (lf 891820491177246788) (lf 1675407239156744276) (lf 1675407239156744276))) (node (node (lf 48932092846089) (lf 136350381572112) (lf 990885382684229668) (lf 48932092846089)) (node (lf 12685107357) (lf 8043681219631762702360) (lf 12685107357) (lf 12685107357)) (node (lf 121510733439179) (lf 105013292728328) (lf 121510733439179) (lf 121510733439179)) (node (lf 8658067517) (lf 1044957723592818776) (lf 8658067517) (lf 8658067517))) (node (node (lf 8117414157133615890572) (lf 963872585778118714) (lf 8117450189224807006246) (lf 8117414157133615890572)) (node (lf 57729259987013) (lf 1008892084881096732) (lf 57729259987013) (lf 57729259987013)) (node (lf 942181) (lf 1044957718492545036) (lf 942181) (lf 942181)) (node (lf 3350935) (lf 846777889042399240) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13355901063) (lf 3162439) (lf 7231925394598193938444) (lf 13355901063)) (node (lf 1941675) (lf 927827290380009488) (lf 8560172059089269456956) (lf 1941675)) (node (lf 6510206993) (lf 1117002666804314176) (lf 6510206993) (lf 6510206993)) (node (lf 16040943819) (lf 1044940128051331110) (lf 16040943819) (lf 16040943819))) (node (node (lf 12013707411) (lf 3506553) (lf 8707664924895688933396) (lf 12013707411)) (node (lf 35737953558553) (lf 1008926169741606928) (lf 8560280160873489334360) (lf 35737953558553)) (node (lf 9076798001593970114710) (lf 9298140911126400680014) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16577880247) (lf 1044942878508122180) (lf 16577880247) (lf 16577880247))) (node (node (lf 972878685320454292) (lf 1116982327987077144) (lf 891816085010481188) (lf 972878685320454292)) (node (lf 96718788228421268288241696) (lf 8043744270026546003992) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 53332555816989) (lf 108858027065352) (lf 53332555816989) (lf 53332555816989)) (node (lf 1056863) (lf 828739301008310280) (lf 1056863) (lf 1056863))) (node (node (lf 1826977) (lf 963880284506996808) (lf 8117414162626811232298) (lf 1826977)) (node (lf 7047028745) (lf 1135007169977434158) (lf 7047028745) (lf 7047028745)) (node (lf 1925283) (lf 909832138022010900) (lf 1925283) (lf 1925283)) (node (lf 3408153) (lf 891820483057057800) (lf 3408153) (lf 3408153))))) (node (node (node (node (lf 90119) (lf 3162407) (lf 1062970465587003400) (lf 90119)) (node (lf 6509830161) (lf 7516880931) (lf 8707755013380910923826) (lf 6509830161)) (node (lf 129207314768011) (lf 9150422830154240180278) (lf 129207314768011) (lf 129207314768011)) (node (lf 7449944167) (lf 105015708942372) (lf 7449944167) (lf 7449944167))) (node (node (lf 5033517067) (lf 3178841) (lf 7453367388276404027404) (lf 5033517067)) (node (lf 11289920813158002606098) (lf 1116992771199516688) (lf 7969885260326791331908) (lf 11289920813158002606098)) (node (lf 102158438020456222074355730) (lf 1117015860944044096) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 7449731119) (lf 1004418177570586674) (lf 7449731119) (lf 7449731119))) (node (node (lf 10268876933) (lf 109964249595939) (lf 7453376399873705295892) (lf 10268876933)) (node (lf 67624059232307) (lf 83568521232408) (lf 67624059232307) (lf 67624059232307)) (node (lf 66526963769369) (lf 8265123247394833252438) (lf 66526963769369) (lf 66526963769369)) (node (lf 1153058410315186360) (lf 1062972120894373958) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 18143888187405) (lf 109964249595950) (lf 1044946171204288548) (lf 18143888187405)) (node (lf 125357748953282) (lf 9150404801462079504412) (lf 125357748953282) (lf 125357748953282)) (node (lf 139103322218653) (lf 76972189581324) (lf 139103322218653) (lf 139103322218653)) (node (lf 1958111) (lf 1062930883167813640) (lf 1958111) (lf 1958111)))) (node (node (node (lf 1335443) (lf 3277107) (lf 765688905285795852) (lf 1335443)) (node (lf 1315106069256880132) (lf 1117012567442522202) (lf 7748515317645549535288) (lf 1315106069256880132)) (node (lf 761925) (lf 9150593966940080570422) (lf 761925) (lf 761925)) (node (lf 1908841) (lf 118760074313764) (lf 1908841) (lf 1908841))) (node (node (lf 1946296333) (lf 3514795) (lf 8117513225325939146764) (lf 1946296333)) (node (lf 12617973938) (lf 136347495432208) (lf 8707854102468317904964) (lf 12617973938)) (node (lf 46734814781461) (lf 1117002666804412488) (lf 46734814781461) (lf 46734814781461)) (node (lf 7718199347) (lf 1044940129259290680) (lf 7718199347) (lf 7718199347))) (node (node (lf 12282159239) (lf 109964249595920) (lf 882796790993436708) (lf 12282159239)) (node (lf 1548349) (lf 9150422813661565763608) (lf 1548349) (lf 1548349)) (node (lf 1008925627905540248) (lf 1135043453861691504) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 16980598971) (lf 1004421478253002834) (lf 16980598971) (lf 16980598971))) (node (node (lf 121506840682645) (lf 981891933365026870) (lf 6936804525309719674918) (lf 121506840682645)) (node (lf 118210990497927) (lf 8043681221830785957916) (lf 118210990497927) (lf 118210990497927)) (node (lf 1843297) (lf 1004413776973873164) (lf 1843297) (lf 1843297)) (node (lf 17249018081) (lf 846770192460890120) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 13221666949) (lf 3375425) (lf 7305658327697637818380) (lf 13221666949)) (node (lf 1400875) (lf 927825091356721168) (lf 8707809059874974351416) (lf 1400875)) (node (lf 131405532684431) (lf 102262098264122) (lf 131405532684431) (lf 131405532684431)) (node (lf 1117020816129425608) (lf 882810541465698342) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 10035172900632860393480) (lf 3457393) (lf 990873288056274964) (lf 10035172900632860393480)) (node (lf 101717107957927) (lf 1135020364117164048) (lf 8707809069770579001418) (lf 101717107957927)) (node (lf 103367511432038939215052822) (lf 963883575726997582) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 2023543) (lf 909834883244310596) (lf 2023543) (lf 2023543))) (node (node (lf 101715094462613) (lf 819744752580083736) (lf 1044932977064558628) (lf 101715094462613)) (node (lf 2072765) (lf 9298059816646293913624) (lf 2072765) (lf 2072765)) (node (lf 121510733373595) (lf 6375637000) (lf 121510733373595) (lf 121510733373595)) (node (lf 114852675792889672121417788) (lf 1044956072647655516) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 221207) (lf 1008913531397734458) (lf 7969885243834116915238) (lf 221207)) (node (lf 4899528713) (lf 8043744272225569259548) (lf 4899528713) (lf 4899528713)) (node (lf 106994141370981130044981282) (lf 105013292859412) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3326217) (lf 945857082320945160) (lf 3326217) (lf 3326217)))) (node (node (node (lf 40133852209159) (lf 3342663) (lf 8707664920497642422284) (lf 40133852209159)) (node (lf 1941693) (lf 85769423388688) (lf 7748542341442337062972) (lf 1941693)) (node (lf 598033) (lf 981897974504865856) (lf 598033) (lf 598033)) (node (lf 15772246187) (lf 882810541734133802) (lf 15772246187) (lf 15772246187))) (node (node (lf 12013756563) (lf 3375485) (lf 8117396136133673811988) (lf 12013756563)) (node (lf 1405158271937331224) (lf 1117015860944044048) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 66526426882133) (lf 1117005965339525198) (lf 66526426882133) (lf 66526426882133)) (node (lf 9150697582724241866934) (lf 1062957271447494724) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 3959644179) (lf 878301993364799516) (lf 990895278289027108) (lf 3959644179)) (node (lf 565315) (lf 9298122867041077215256) (lf 565315) (lf 565315)) (node (lf 8389369947) (lf 115461539381256) (lf 8389369947) (lf 8389369947)) (node (lf 974959) (lf 909804095508938760) (lf 974959) (lf 974959))) (node (node (lf 1826971) (lf 109964249923656) (lf 7748524317148222898218) (lf 1826971)) (node (lf 128107668906183) (lf 7516717102) (lf 128107668906183) (lf 128107668906183)) (node (lf 1876069) (lf 972882532805312532) (lf 1876069) (lf 1876069)) (node (lf 3391773) (lf 990899676335603720) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 1106053) (lf 3309863) (lf 6567707499954620760076) (lf 1106053)) (node (lf 15100813465) (lf 138551552344148) (lf 8707836078174203740210) (lf 15100813465)) (node (lf 1053962173196812426) (lf 100063074844726) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 7986798631) (lf 107764957872164) (lf 7986798631) (lf 7986798631))) (node (node (lf 13624254603) (lf 3342681) (lf 8560172032700990390284) (lf 13624254603)) (node (lf 12282388627) (lf 102260219002896) (lf 7969903274725300846660) (lf 12282388627)) (node (lf 133605361344659) (lf 1135043453861691456) (lf 133605361344659) (lf 133605361344659)) (node (lf 131407344877774) (lf 1062954527366152242) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 1677910023) (lf 107212584452112) (lf 8560199058696801173524) (lf 1677910023)) (node (lf 67623924949035) (lf 1134990677302951960) (lf 67623924949035) (lf 67623924949035)) (node (lf 103972048137830297584074776) (lf 1008923971792142422) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 1153058409375531192) (lf 972888576562495562) (lf 1153058409375531192) (lf 1153058409375531192))) (node (node (lf 51131384569877) (lf 123158389325870) (lf 1062964968028782628) (lf 51131384569877)) (node (lf 125357547602052) (lf 8264979100320919928860) (lf 125357547602052) (lf 125357547602052)) (node (lf 1135030266232520860) (lf 860280996711710732) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 8658067577) (lf 107756703219720) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 872488965) (lf 3424567) (lf 882782497342259212) (lf 872488965)) (node (lf 30239724199943) (lf 1117015863829921888) (lf 8707746009480191049784) (lf 30239724199943)) (node (lf 761869) (lf 102260219052090) (lf 761869) (lf 761869)) (node (lf 13282196226605860044900) (lf 127556167467044) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 85771370446980) (lf 3309923) (lf 8560262104693537964044) (lf 85771370446980)) (node (lf 1499191) (lf 963880277192015888) (lf 8560199086184591867974) (lf 1499191)) (node (lf 5973385285) (lf 963880278936961096) (lf 5973385285) (lf 5973385285)) (node (lf 16846315699) (lf 882808887433527356) (lf 16846315699) (lf 16846315699))) (node (node (lf 1253401) (lf 13086916624) (lf 990883183660941348) (lf 1253401)) (node (lf 68723839311901) (lf 963853888912883736) (lf 68723839311901) (lf 68723839311901)) (node (lf 1117015867454455960) (lf 107764958093380) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 16846250171) (lf 1044957723190165586) (lf 16846250171) (lf 16846250171))) (node (node (lf 121506572181645) (lf 107214598438966) (lf 7305757421183091310630) (lf 121506572181645)) (node (lf 8486466157489772093634) (lf 9298059818845317169180) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 141302345474209) (lf 972882532268441612) (lf 141302345474209) (lf 141302345474209)) (node (lf 3195139) (lf 1044928579017981960) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1543577607) (lf 3506497) (lf 8117315066942334484492) (lf 1543577607)) (node (lf 10994736874783047434250) (lf 1008889885857349648) (lf 8560280143281303289912) (lf 10994736874783047434250)) (node (lf 1071978770998018190) (lf 9298167921729048674362) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 7315742763) (lf 1004411579695415334) (lf 7315742763) (lf 7315742763))) (node (node (lf 3422724115) (lf 3195253) (lf 7231871355800711905300) (lf 3422724115)) (node (lf 135801968418983) (lf 7516880912) (lf 8560280153176907939914) (lf 135801968418983)) (node (lf 135804250415303) (lf 1135020364117213262) (lf 135804250415303) (lf 135804250415303)) (node (lf 7986896951) (lf 1004418178778546244) (lf 7986896951) (lf 7986896951))) (node (node (lf 119307817394325) (lf 927848735823216664) (lf 891813885987192868) (lf 119307817394325)) (node (lf 532543) (lf 927825093638864920) (lf 532543) (lf 532543)) (node (lf 8191345281055680184474) (lf 105014769303560) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 1153060609606910172) (lf 1062970465587028060) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 778263) (lf 1135009369000796218) (lf 7969939287029645459494) (lf 778263)) (node (lf 5973286981) (lf 8265123215508996046876) (lf 5973286981) (lf 5973286981)) (node (lf 1876163) (lf 1004403881905946644) (lf 1876163) (lf 1876163)) (node (lf 3490065) (lf 1062950674377408520) (lf 3490065) (lf 3490065)))) (node (node (node (lf 9739988966106397196292) (lf 3293521) (lf 7453313345080875483148) (lf 9739988966106397196292)) (node (lf 25841409253391) (lf 4295344144) (lf 7969939299124273365052) (lf 25841409253391)) (node (lf 7584096329) (lf 123151745450048) (lf 7584096329) (lf 7584096329)) (node (lf 8389501035) (lf 972882534281707562) (lf 8389501035) (lf 8389501035))) (node (node (lf 1220629) (lf 3506557) (lf 7453331363877431509012) (lf 1220629)) (node (lf 1515703) (lf 1135043453861691408) (lf 1515703) (lf 1515703)) (node (lf 53332287348761) (lf 117655261069396) (lf 53332287348761) (lf 53332287348761)) (node (lf 8658034793) (lf 1004413780866187334) (lf 8658034793) (lf 8658034793))) (node (node (lf 10537361547) (lf 927848736091652124) (lf 909834881834975268) (lf 10537361547)) (node (lf 1614019) (lf 1008889886931681304) (lf 1614019) (lf 1614019)) (node (lf 68725987057749) (lf 118753631862792) (lf 68725987057749) (lf 68725987057749)) (node (lf 2105595) (lf 1044912086343319560) (lf 2105595) (lf 2105595))) (node (node (lf 1564815) (lf 963883583041880142) (lf 8707809052178392956970) (lf 1564815)) (node (lf 127556839325892) (lf 123151745450030) (lf 127556839325892) (lf 127556839325892)) (node (lf 7047258149) (lf 1004423673115541524) (lf 7047258149) (lf 7047258149)) (node (lf 3522845) (lf 972886377069330440) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 1597573) (lf 3359023) (lf 7305577262904345001996) (lf 1597573)) (node (lf 319523) (lf 117658683834454) (lf 7453331383668640809016) (lf 319523)) (node (lf 893003) (lf 9150485880549023481910) (lf 893003) (lf 893003)) (node (lf 15638257863) (lf 108858027065380) (lf 15638257863) (lf 15638257863))) (node (node (lf 13624369291) (lf 3473755) (lf 8560181039900245147660) (lf 13624369291)) (node (lf 16308920467) (lf 1135009369000722448) (lf 7969939303522319876164) (lf 16308920467)) (node (lf 1089990970752647314) (lf 8265069196502723313736) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 8657969257) (lf 1004410481391730744) (lf 8657969257) (lf 8657969257))) (node (node (lf 3691175943) (lf 13086605328) (lf 8560235087493820203028) (lf 3691175943)) (node (lf 138001394393259) (lf 8264961083723387158552) (lf 138001394393259) (lf 138001394393259)) (node (lf 136903762043081) (lf 9298276023513268551766) (lf 136903762043081) (lf 136903762043081)) (node (lf 8389615707) (lf 1044946177043005514) (lf 8389615707) (lf 8389615707))) (node (node (lf 85837127663781805736280084) (lf 107214598045750) (lf 1044956066809085988) (lf 85837127663781805736280084)) (node (lf 98531217821735768226848834) (lf 85767544635420) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 794719) (lf 882810539720867852) (lf 794719) (lf 794719)) (node (lf 8658034801) (lf 118753161674760) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 1409392645) (lf 3277113) (lf 972854491231846412) (lf 1409392645)) (node (lf 12282290311) (lf 138549404860528) (lf 8707755016679445807160) (lf 12282290311)) (node (lf 7315431437) (lf 1135009369000771642) (lf 7315431437) (lf 7315431437)) (node (lf 13282196226605860028488) (lf 129749620613156) (lf 13282196226605860028488) (lf 13282196226605860028488))) (node (node (lf 5301723147) (lf 3228009) (lf 8707908114877520871436) (lf 5301723147)) (node (lf 65424767508519) (lf 1117002666804314128) (lf 8707809067571555745862) (lf 65424767508519)) (node (lf 6241820693) (lf 981894677446475848) (lf 6241820693) (lf 6241820693)) (node (lf 8121114709) (lf 972880879981101116) (lf 8121114709) (lf 8121114709))) (node (node (lf 31337759285257) (lf 123156241842192) (lf 882798990016725028) (lf 31337759285257)) (node (lf 1423205656265465884) (lf 1116976278525181976) (lf 1423205656265465884) (lf 1423205656265465884)) (node (lf 104576584825608357357961290) (lf 129755190755423) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 8389615725) (lf 990910678095855704) (lf 8389615725) (lf 8389615725))) (node (node (lf 8117288054694580748428) (lf 900822190994817082) (lf 7305793449980110340134) (lf 8117288054694580748428)) (node (lf 8486466157489704943750) (lf 8265069172313467502620) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1153045214564941984) (lf 990868890211549196) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3285391) (lf 909824986230177800) (lf 3285391) (lf 3285391)))) (node (node (node (lf 4765048839) (lf 3195205) (lf 8560054939110678544396) (lf 4765048839)) (node (lf 15771984011) (lf 819740897712504848) (lf 7453367414664683094076) (lf 15771984011)) (node (lf 925775) (lf 109956800512064) (lf 925775) (lf 925775)) (node (lf 16040960235) (lf 1004418176765280294) (lf 16040960235) (lf 16040960235))) (node (node (lf 5570453523) (lf 3252619) (lf 6936741465019331723284) (lf 5570453523)) (node (lf 9076653869361651925142) (lf 1008923970718318608) (lf 8707836095766389784658) (lf 9076653869361651925142)) (node (lf 9076798002144061571270) (lf 9150548944137946316878) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16712130791) (lf 1004421477313478724) (lf 16712130791) (lf 16712130791))) (node (node (lf 972865490711134356) (lf 1008895936929988632) (lf 990893079265738788) (lf 972865490711134356)) (node (lf 1564859) (lf 1008889885857841176) (lf 1564859) (lf 1564859)) (node (lf 1810525) (lf 107764957872136) (lf 1810525) (lf 1810525)) (node (lf 1139548160517701820) (lf 1062977070374420584) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 1319067) (lf 13087146048) (lf 7231952432688632627242) (lf 1319067)) (node (lf 48933166948361) (lf 1116978477548830748) (lf 48933166948361) (lf 48933166948361)) (node (lf 1892547) (lf 1004410478975811604) (lf 1892547) (lf 1892547)) (node (lf 3277077) (lf 972880879511109640) (lf 3277077) (lf 3277077)))) (node (node (node (lf 9740205143287027277828) (lf 3293523) (lf 8560117989505461846028) (lf 9740205143287027277828)) (node (lf 11142112669538808283150) (lf 7516569616) (lf 8117540273311982485564) (lf 11142112669538808283150)) (node (lf 12396716473472877395984) (lf 981902372551442496) (lf 12396716473472877395984) (lf 12396716473472877395984)) (node (lf 16980484325) (lf 846774592856358962) (lf 16980484325) (lf 16980484325))) (node (node (lf 10182981044251920580612) (lf 3408255) (lf 8707709960891962720276) (lf 10182981044251920580612)) (node (lf 16711622839) (lf 7379400274593406222360) (lf 16711622839) (lf 16711622839)) (node (lf 53332287332425) (lf 119854284357716) (lf 53332287332425) (lf 53332287332425)) (node (lf 66527500640313) (lf 1004421477447696454) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 14698111123) (lf 1008895937198424092) (lf 1044942872669356068) (lf 14698111123)) (node (lf 1613893) (lf 1134990677303492632) (lf 1613893) (lf 1613893)) (node (lf 68725987057693) (lf 127558314950664) (lf 68725987057693) (lf 68725987057693)) (node (lf 2105535) (lf 801722100888010760) (lf 2105535) (lf 2105535))) (node (node (lf 2214830105) (lf 1008919579315667022) (lf 6936804531906789441586) (lf 2214830105)) (node (lf 1663051) (lf 1135024762163740718) (lf 1663051) (lf 1663051)) (node (lf 827461) (lf 1062954525352886292) (lf 827461) (lf 827461)) (node (lf 3490079) (lf 1044946171204288520) (lf 3490079) (lf 3490079)))))) (node (node (node (node (node (lf 90117) (lf 3260709) (lf 990910671452045320) (lf 90117)) (node (lf 4362346521) (lf 119859854393428) (lf 8707709977384637136946) (lf 4362346521)) (node (lf 129207314800843) (lf 1135043453861691438) (lf 129207314800843) (lf 129207314800843)) (node (lf 15906676933) (lf 105014769303588) (lf 15906676933) (lf 15906676933))) (node (node (lf 2885804043) (lf 3424599) (lf 8560136003903971360780) (lf 2885804043)) (node (lf 1466419) (lf 100061195714576) (lf 8707908141265799938108) (lf 1466419)) (node (lf 102158438020456222141603906) (lf 119854284357696) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 7584211023) (lf 1004411580500721714) (lf 7584211023) (lf 7584211023))) (node (node (lf 10537312403) (lf 13086515216) (lf 8117450179329202356244) (lf 10537312403)) (node (lf 16711622809) (lf 702645112269930520) (lf 16711622809) (lf 16711622809)) (node (lf 66526426865689) (lf 136347495825492) (lf 66526426865689) (lf 66526426865689)) (node (lf 141303956054201) (lf 1044957722384859206) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 1286173) (lf 1135014318951071772) (lf 1062958370958917668) (lf 1286173)) (node (lf 5704818693) (lf 819740898383806492) (lf 5704818693) (lf 5704818693)) (node (lf 139103322218715) (lf 666609717040283660) (lf 139103322218715) (lf 139103322218715)) (node (lf 2023663) (lf 945837291111350280) (lf 2023663) (lf 2023663)))) (node (node (node (lf 1204363) (lf 3162419) (lf 8559955859918876213260) (lf 1204363)) (node (lf 1466531) (lf 1008926176385433690) (lf 8707709980683172020280) (lf 1466531)) (node (lf 7315628107) (lf 100063075008566) (lf 7315628107) (lf 7315628107)) (node (lf 16577781927) (lf 115461539381284) (lf 16577781927) (lf 16577781927))) (node (node (lf 1140957195) (lf 3408225) (lf 8560199054298754662412) (lf 1140957195)) (node (lf 12685041813) (lf 119852807749648) (lf 8560262135479863541828) (lf 12685041813)) (node (lf 48933972369429) (lf 981894675970031688) (lf 48933972369429) (lf 48933972369429)) (node (lf 942163) (lf 1004418177973239864) (lf 942163) (lf 942163))) (node (node (lf 14429659287) (lf 10939269136) (lf 8707854076080038838292) (lf 14429659287)) (node (lf 9224227824150620029082) (lf 7600896311467144855576) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 136904298930329) (lf 1117015860944175200) (lf 136904298930329) (lf 136904298930329)) (node (lf 16980599027) (lf 1062972121162809418) (lf 16980599027) (lf 16980599027))) (node (node (lf 121506572230805) (lf 107214598209590) (lf 6936777503711955402790) (lf 121506572230805)) (node (lf 127007486189767) (lf 7600959364060951412764) (lf 127007486189767) (lf 127007486189767)) (node (lf 1827035) (lf 1004411577950584844) (lf 1827035) (lf 1827035)) (node (lf 8657838145) (lf 891803990382395400) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 4630814725) (lf 3277117) (lf 6789149493632830849036) (lf 4630814725)) (node (lf 1908903) (lf 837753097467133968) (lf 7969939296925250109496) (lf 1908903)) (node (lf 131405532717255) (lf 9298059835337991585850) (lf 131405532717255) (lf 131405532717255)) (node (lf 16712016101) (lf 860288695038050342) (lf 16712016101) (lf 16712016101))) (node (node (lf 113259295359110) (lf 3244397) (lf 909808493555646484) (lf 113259295359110)) (node (lf 93696104730989123407855638) (lf 1008919572671741968) (lf 7969939306820854759498) (lf 93696104730989123407855638)) (node (lf 65426915254343) (lf 9298167929425630068808) (lf 65426915254343) (lf 65426915254343)) (node (lf 1675405039730720852) (lf 891820484734795844) (lf 1675405039730720852) (lf 1675405039730720852))) (node (node (lf 84628054144109948558278664) (lf 136352529055760) (lf 1062942977795899428) (lf 84628054144109948558278664)) (node (lf 16980091067) (lf 8265042148516679974936) (lf 16980091067) (lf 16980091067)) (node (lf 138003542139091) (lf 81370235961352) (lf 138003542139091) (lf 138003542139091)) (node (lf 8389501021) (lf 1062968272133914712) (lf 8389501021) (lf 8389501021))) (node (node (lf 270363) (lf 963877535123947578) (lf 8560172046994641551398) (lf 270363)) (node (lf 40136939708425) (lf 85769423847452) (lf 40136939708425) (lf 40136939708425)) (node (lf 876647) (lf 1062954524816015372) (lf 876647) (lf 876647)) (node (lf 3178761) (lf 882806686598234120) (lf 3178761) (lf 3178761)))) (node (node (node (lf 13356032135) (lf 3211591) (lf 7969795157547918180364) (lf 13356032135)) (node (lf 15906349227) (lf 85767544340496) (lf 8707746011679214305340) (lf 15906349227)) (node (lf 7583948817) (lf 1135017065582231616) (lf 7583948817) (lf 7583948817)) (node (lf 16040943787) (lf 1062954526560845862) (lf 16040943787) (lf 16040943787))) (node (node (lf 14161191059) (lf 3539321) (lf 7231952420594004721684) (lf 14161191059)) (node (lf 66524816023607) (lf 119854284357648) (lf 8707854113463434182744) (lf 66524816023607)) (node (lf 1777753) (lf 1008919573745631310) (lf 1777753) (lf 1777753)) (node (lf 16577781975) (lf 1044942872669577284) (lf 16577781975) (lf 16577781975))) (node (node (lf 1269787) (lf 1116999920173121560) (lf 909830483788398628) (lf 1269787)) (node (lf 11806492703664705601568) (lf 8265105198911463276568) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 6241869909) (lf 122608834625544) (lf 6241869909) (lf 6241869909)) (node (lf 1007735) (lf 846753699786227720) (lf 1007735) (lf 1007735))) (node (node (lf 1269911) (lf 981894683016511560) (lf 7305793452179133595690) (lf 1269911)) (node (lf 57730333745161) (lf 102262098051118) (lf 57730333745161) (lf 57730333745161)) (node (lf 1990851) (lf 909808494965243924) (lf 1990851) (lf 1990851)) (node (lf 3424537) (lf 909834881834975240) (lf 3424537) (lf 3424537))))) (node (node (node (node (lf 155655) (lf 3211559) (lf 1062977062656868360) (lf 155655)) (node (lf 6510092321) (lf 7516880963) (lf 8117477217419641045042) (lf 6510092321)) (node (lf 1053962173398212802) (lf 900819985864589366) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 7986815079) (lf 122607894986788) (lf 7986815079) (lf 7986815079))) (node (node (lf 9597722763) (lf 3211609) (lf 7748515293456293724172) (lf 9597722763)) (node (lf 11289920815357025861650) (lf 1135007169977434128) (lf 8560181070686570725444) (lf 11289920815357025861650)) (node (lf 133605361377491) (lf 1135030259721961536) (lf 133605361377491) (lf 133605361377491)) (node (lf 110620845065368920025317422) (lf 972882534818578482) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 10537312389) (lf 123156241842243) (lf 7748524305053594992660) (lf 10537312389)) (node (lf 33539064422427) (lf 1008889885857529880) (lf 33539064422427) (lf 33539064422427)) (node (lf 66526426767385) (lf 981902374027870294) (lf 66526426767385) (lf 66526426767385)) (node (lf 1153058410315055288) (lf 945866985240674378) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 33537319477261) (lf 113262784528430) (lf 1062960569982205988) (lf 33537319477261)) (node (lf 109964384813188) (lf 9297978754052024352796) (lf 109964384813188) (lf 109964384813188)) (node (lf 138553499295962) (lf 122604942032908) (lf 138553499295962) (lf 138553499295962)) (node (lf 1958079) (lf 91262015537160) (lf 1958079) (lf 1958079)))) (node (node (node (lf 1597587) (lf 3309875) (lf 801717702841630732) (lf 1597587)) (node (lf 1315106069256880132) (lf 1135026965952036954) (lf 7969876246530466807864) (lf 1315106069256880132)) (node (lf 892997) (lf 1116992771199991862) (lf 892997) (lf 892997)) (node (lf 66527500755017) (lf 122610042732580) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 9887580933094851559428) (lf 3162467) (lf 8560235083095773691916) (lf 9887580933094851559428)) (node (lf 12349489300) (lf 138546787123216) (lf 8707908145663846449220) (lf 12349489300)) (node (lf 5704933397) (lf 1135017065582329928) (lf 5704933397) (lf 5704933397)) (node (lf 16577880275) (lf 1062954527768805432) (lf 16577880275) (lf 16577880275))) (node (node (lf 14429642887) (lf 113260637044752) (lf 891803990382395428) (lf 14429642887)) (node (lf 35738222026781) (lf 9297996766251510611992) (lf 35738222026781) (lf 35738222026781)) (node (lf 1117015867454570648) (lf 12818571272) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 16846315739) (lf 990907373118521426) (lf 16846315739) (lf 16846315739))) (node (node (lf 121506840682637) (lf 1008906383028650038) (lf 7231952430489609371686) (lf 121506840682637)) (node (lf 127008023109831) (lf 8265042150715703230492) (lf 127008023109831) (lf 127008023109831)) (node (lf 106390194929471084095537184) (lf 945860934504169484) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 141304157634784) (lf 882798990016725000) (lf 141304157634784) (lf 141304157634784)))) (node (node (node (lf 107762072780933) (lf 3408193) (lf 7453232280287582666764) (lf 107762072780933)) (node (lf 32438747488267) (lf 83568521052176) (lf 8117540271112959230008) (lf 32438747488267)) (node (lf 1071978770998051014) (lf 1116994970223018042) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 1925227) (lf 882796792805621798) (lf 1925227) (lf 1925227))) (node (node (lf 1204243) (lf 3482023) (lf 1044916484390027284) (lf 1204243)) (node (lf 101717107957911) (lf 117653516222480) (lf 8117540281008563880010) (lf 101717107957911)) (node (lf 119311441748167) (lf 981897974504915022) (lf 119311441748167) (lf 119311441748167)) (node (lf 8121147479) (lf 1004413780731969604) (lf 8121147479) (lf 8121147479))) (node (node (lf 119307280507029) (lf 878301993096364056) (lf 1062947375842476068) (lf 119307280507029)) (node (lf 16980091037) (lf 7896134288639582126104) (lf 16980091037) (lf 16980091037)) (node (lf 138003407855819) (lf 14965571592) (lf 138003407855819) (lf 138003407855819)) (node (lf 139105067180253) (lf 1044956066809110620) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 221199) (lf 102265521045562) (lf 8117459196424061763622) (lf 221199)) (node (lf 57730333745223) (lf 963856089681149980) (lf 57730333745223) (lf 57730333745223)) (node (lf 1892581) (lf 81370236092436) (lf 1892581) (lf 1892581)) (node (lf 3244301) (lf 972878680487821320) (lf 3244301) (lf 3244301)))) (node (node (node (lf 13745036271621) (lf 3162443) (lf 6936804511016068513804) (lf 13745036271621)) (node (lf 1941645) (lf 1116978477548142608) (lf 8117477222917199183932) (lf 1941645)) (node (lf 925793) (lf 1008919572671742016) (lf 925793) (lf 925793)) (node (lf 9224444023324234301610) (lf 882798991828877354) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 14161240211) (lf 3391869) (lf 8707691946493453205524) (lf 14161240211)) (node (lf 1405189058732695606) (lf 1135030259721961488) (lf 1405189058732695606) (lf 1405189058732695606)) (node (lf 48934106603545) (lf 1135020364117442638) (lf 48934106603545) (lf 48934106603545)) (node (lf 2039929) (lf 1062972120760156228) (lf 2039929) (lf 2039929))) (node (node (lf 3959644171) (lf 837759151358033948) (lf 1044938474622779428) (lf 3959644171)) (node (lf 581699) (lf 8265123213309972791320) (lf 581699) (lf 581699)) (node (lf 6241869853) (lf 115455096930312) (lf 6241869853) (lf 6241869853)) (node (lf 974943) (lf 945832893064773640) (lf 974943) (lf 974943))) (node (node (lf 1237135) (lf 1117002671837872200) (lf 7748542331546732412970) (lf 1237135)) (node (lf 128107668906181) (lf 138546787123246) (lf 128107668906181) (lf 128107668906181)) (node (lf 7315726437) (lf 972858889748545556) (lf 7315726437) (lf 7315726437)) (node (lf 3440925) (lf 1044942872669356040) (lf 3440925) (lf 3440925))))) (node (node (node (node (lf 1138821) (lf 3326247) (lf 6789068428839538032652) (lf 1138821)) (node (lf 123156108116120) (lf 981902379597906006) (lf 8707908135768241799218) (lf 123156108116120)) (node (lf 8634058124478159274122) (lf 1135007169977516086) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 6912794663) (lf 107758515421220) (lf 6912794663) (lf 6912794663))) (node (node (lf 11476787339) (lf 3359067) (lf 8707745985290935238668) (lf 11476787339)) (node (lf 16308953267) (lf 1008908577555300368) (lf 8117477227315245695044) (lf 16308953267)) (node (lf 1089990970954113218) (lf 927851480038883400) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 62129856946281) (lf 1062972119552196658) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 3691192343) (lf 89620666875920) (lf 8707773011286746021908) (lf 3691192343)) (node (lf 94905178124558541550665754) (lf 6863008534118911098904) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 123709622509769) (lf 9150593984532266614870) (lf 123709622509769) (lf 123709622509769)) (node (lf 2056315) (lf 1004421477716131914) (lf 2056315) (lf 2056315))) (node (node (lf 51131384569869) (lf 10939662382) (lf 990910671452045348) (lf 51131384569869)) (node (lf 1630279) (lf 837755300114546716) (lf 1630279) (lf 1630279)) (node (lf 138553297944732) (lf 860285394758287372) (lf 138553297944732) (lf 138553297944732)) (node (lf 8658067569) (lf 108856349065224) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 1409359877) (lf 3473719) (lf 891789696731217932) (lf 1409359877)) (node (lf 56628540203047) (lf 1117015865977405536) (lf 7748524324844804292664) (lf 56628540203047)) (node (lf 892941) (lf 1008908577555349562) (lf 892941) (lf 892941)) (node (lf 13282160193960349040712) (lf 127550328922148) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 1171471) (lf 3342691) (lf 8707836057283482812428) (lf 1171471)) (node (lf 31339772796967) (lf 981894675969933328) (lf 8707773038774536716358) (lf 31339772796967)) (node (lf 48933972254741) (lf 9150548940839411433544) (lf 48933972254741) (lf 48933972254741)) (node (lf 16309182643) (lf 945860937725395004) (lf 16309182643) (lf 16309182643))) (node (node (lf 13745439023113) (lf 117658683621392) (lf 1062940778772611108) (lf 13745439023113)) (node (lf 1423172670715281436) (lf 981868287690801176) (lf 1423172670715281436) (lf 1423172670715281436)) (node (lf 1794139) (lf 111063492976714) (lf 1794139) (lf 1794139)) (node (lf 16846119099) (lf 1062964973599031378) (lf 16846119099) (lf 16846119099))) (node (node (lf 121508719730837) (lf 1116992774085738550) (lf 7969840207837843128358) (lf 121508719730837)) (node (lf 7896134315035445444742) (lf 927827290783072284) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1153045214564942040) (lf 972854491702034444) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3219847) (lf 1062942977795899400) (lf 3219847) (lf 3219847)))) (node (node (node (lf 2617319431) (lf 3522881) (lf 8560036924712169029644) (lf 2617319431)) (node (lf 10994736881380117200906) (lf 83570400100368) (lf 8707854095871248138296) (lf 10994736881380117200906)) (node (lf 8781650092016033906830) (lf 1116994970223247418) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7449960491) (lf 909832139229970470) (lf 7449960491) (lf 7449960491))) (node (node (lf 5570207763) (lf 3277173) (lf 7748380189865518874644) (lf 5570207763)) (node (lf 135801968418967) (lf 136347495596048) (lf 8707854105766852788298) (lf 135801968418967)) (node (lf 119311441649815) (lf 8043744299713359953998) (lf 119311441649815) (lf 119311441649815)) (node (lf 7986798679) (lf 972885277557686335) (lf 7986798679) (lf 7986798679))) (node (node (lf 119309428007061) (lf 107212584943640) (lf 909828284765110308) (lf 119309428007061)) (node (lf 516155) (lf 9298086838244058185752) (lf 516155) (lf 516155)) (node (lf 9224371956933029675162) (lf 105015306240008) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1153060609606910140) (lf 1062972122370768988) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 516111) (lf 1135014320964337722) (lf 8707836071577133973542) (lf 516111)) (node (lf 7047028805) (lf 9298140883638609985564) (lf 7047028805) (lf 7047028805)) (node (lf 1876131) (lf 846758100181942292) (lf 1876131) (lf 1876131)) (node (lf 3391763) (lf 882808885621522440) (lf 3391763) (lf 3391763)))) (node (node (node (lf 9740205138888510980100) (lf 3162451) (lf 7748461250260765179916) (lf 9740205138888510980100)) (node (lf 61026049810471) (lf 109955994992656) (lf 8117513251714218213436) (lf 61026049810471)) (node (lf 6510157841) (lf 7516880960) (lf 6510157841) (lf 6510157841)) (node (lf 8389533805) (lf 1044940128319766570) (lf 8389533805) (lf 8389533805))) (node (node (lf 46731190542357) (lf 3539325) (lf 7969840197942238478356) (lf 46731190542357)) (node (lf 12416639129) (lf 6715317487938654404632) (lf 12416639129) (lf 12416639129)) (node (lf 66526426882121) (lf 1117010363385823316) (lf 66526426882121) (lf 66526426882121)) (node (lf 8121032793) (lf 945864786217418822) (lf 8121032793) (lf 8121032793))) (node (node (lf 12550643867) (lf 107212853379100) (lf 945863679390810148) (lf 12550643867)) (node (lf 1630403) (lf 9150593950447406153752) (lf 1630403) (lf 1630403)) (node (lf 53332555767837) (lf 122610042732552) (lf 53332555767837) (lf 53332555767837)) (node (lf 2105591) (lf 1062926485121237000) (lf 2105591) (lf 2105591))) (node (node (lf 1826959) (lf 981897979403911246) (lf 8117540263416377835562) (lf 1826959)) (node (lf 1044953874296258756) (lf 7516880942) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 893029) (lf 1044940126843371540) (lf 893029) (lf 893029)) (node (lf 3359007) (lf 1044943972181000200) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 1138823) (lf 3440943) (lf 7453151215494289850380) (lf 1138823)) (node (lf 352291) (lf 117660831318102) (lf 7748479288848530505784) (lf 352291)) (node (lf 614413) (lf 7896134305132256542774) (lf 614413) (lf 614413)) (node (lf 15638257831) (lf 122608834625572) (lf 15638257831) (lf 15638257831))) (node (node (lf 13624500363) (lf 3490139) (lf 8707754992490189996044) (lf 13624500363)) (node (lf 133603213598867) (lf 109955995140112) (lf 8117513256112264724548) (lf 133603213598867)) (node (lf 8929206034056095482002) (lf 927851481917931592) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 13577380161132323242088) (lf 891817741928415288) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 5838921751) (lf 100066497314832) (lf 8707809040083765051412) (lf 5838921751)) (node (lf 102816351084699) (lf 819738702581776408) (lf 102816351084699) (lf 102816351084699)) (node (lf 119311441666201) (lf 1008926170815397978) (lf 119311441666201) (lf 119311441666201)) (node (lf 8389615675) (lf 1044946171204460618) (lf 8389615675) (lf 8389615675))) (node (node (lf 85837127663781805736280076) (lf 900819991971561526) (lf 1062970465587003428) (lf 85837127663781805736280076)) (node (lf 98530627489893313900199942) (lf 1008892084880932892) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 778331) (lf 882782499154460684) (lf 778331) (lf 778331)) (node (lf 8658034785) (lf 120952453365768) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 2483134469) (lf 3359035) (lf 990868890009763852) (lf 2483134469)) (node (lf 15503646887) (lf 138551552344176) (lf 7969903268128231079992) (lf 15503646887)) (node (lf 7315628045) (lf 900822185693216826) (lf 7315628045) (lf 7315628045)) (node (lf 136904835915977) (lf 129757338239012) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 5301723143) (lf 3260777) (lf 747678904554389524) (lf 5301723143)) (node (lf 30239992635415) (lf 1135017065582231568) (lf 8560262136579375169606) (lf 30239992635415)) (node (lf 5704818709) (lf 9150566955237920948296) (lf 5704818709) (lf 5704818709)) (node (lf 8389550165) (lf 990895278490615868) (lf 8389550165) (lf 8389550165))) (node (node (lf 48929945329673) (lf 123158389325840) (lf 891806189405683748) (lf 48929945329673)) (node (lf 1548475) (lf 1134990677303099416) (lf 1548475) (lf 1548475)) (node (lf 104575551798932480008470554) (lf 105012755791880) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 8389615677) (lf 990910671653404760) (lf 8389615677) (lf 8389615677))) (node (node (lf 8117414157133615939732) (lf 900827140340645946) (lf 7453367402570055188518) (lf 8117414157133615939732)) (node (lf 1646665) (lf 927827292662120476) (lf 1646665) (lf 1646665)) (node (lf 1153045214564909216) (lf 1004423672578670604) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 3293443) (lf 945853783786012680) (lf 3293443) (lf 3293443)))) (node (node (node (lf 11208351879) (lf 3260741) (lf 8707628891700623392780) (lf 11208351879)) (node (lf 1053944578863022218) (lf 837755296490422288) (lf 7748515319844572790844) (lf 1053944578863022218)) (node (lf 647185) (lf 963880277192015936) (lf 647185) (lf 647185)) (node (lf 16846266603) (lf 972882534013272102) (lf 16846266603) (lf 16846266603))) (node (node (lf 82814444134824463330082835) (lf 3375481) (lf 7969759133148945661972) (lf 82814444134824463330082835)) (node (lf 9076653869361651826838) (lf 117655261069328) (lf 8560280157574954451026) (lf 9076653869361651826838)) (node (lf 8191327264458147414166) (lf 9298122896727891165262) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16712130775) (lf 990899682979577924) (lf 16712130775) (lf 16712130775))) (node (node (lf 7969822190145161576596) (lf 1008913529116033048) (lf 1044936275599491108) (lf 7969822190145161576596)) (node (lf 1564855) (lf 83570400591896) (lf 1564855) (lf 1564855)) (node (lf 53332555817045) (lf 107758515421192) (lf 53332555817045) (lf 53332555817045)) (node (lf 1153060608667254972) (lf 666609712007053320) (lf 1153060608667254972) (lf 1153060608667254972))) (node (node (lf 1319063) (lf 136352529055808) (lf 7969822195638356869162) (lf 1319063)) (node (lf 57729259970569) (lf 1134992876326748188) (lf 57729259970569) (lf 57729259970569)) (node (lf 1892515) (lf 891817739512496148) (lf 1892515) (lf 1892515)) (node (lf 3293461) (lf 990895278289027080) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1138699) (lf 3342675) (lf 8707691942095406694412) (lf 1138699)) (node (lf 11142328850567594852390) (lf 136347495284752) (lf 8560262131081817030716) (lf 11142328850567594852390)) (node (lf 1728595) (lf 1008923970718318656) (lf 1728595) (lf 1728595)) (node (lf 138554371817700) (lf 882810542271004722) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 10182981046450943836164) (lf 3441023) (lf 7305793440084505690132) (lf 10182981046450943836164)) (node (lf 136901614297241) (lf 7600761203478323494936) (lf 136901614297241) (lf 136901614297241)) (node (lf 66526963769429) (lf 1135026961187029076) (lf 66526963769429) (lf 66526963769429)) (node (lf 113643749955258445145505848) (lf 990900782491205702) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 12550627467) (lf 1008913529384468508) (lf 1062957271447273508) (lf 12550627467)) (node (lf 5704851525) (lf 9298275989428408090648) (lf 5704851525) (lf 5704851525)) (node (lf 8389369941) (lf 129755190755336) (lf 8389369941) (lf 8389369941)) (node (lf 2056439) (lf 828743699054886920) (lf 2056439) (lf 2056439))) (node (node (lf 2214830097) (lf 113262784806990) (lf 7969822200036403380274) (lf 2214830097)) (node (lf 6107553867) (lf 123152819290158) (lf 6107553867) (lf 6107553867)) (node (lf 827429) (lf 1062930883168428052) (lf 827429) (lf 827429)) (node (lf 3522847) (lf 1062960569982205960) (lf 3522847) (lf 3522847)))))) (node (node (node (node (node (lf 155653) (lf 3309861) (lf 1044953867785797640) (lf 155653)) (node (lf 6509830169) (lf 123156241842260) (lf 7305793456577180106802) (lf 6509830169)) (node (lf 120410416439435) (lf 837769590544482358) (lf 120410416439435) (lf 120410416439435)) (node (lf 129757943210180) (lf 105015306240036) (lf 129757943210180) (lf 129757943210180))) (node (node (lf 5033287691) (lf 3490135) (lf 8707709956493916209164) (lf 5033287691)) (node (lf 11289668611578869858322) (lf 963870381587218448) (lf 7453376426261984362564) (lf 11289668611578869858322)) (node (lf 102158438002440724053245970) (lf 1135026961187029056) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 7584210991) (lf 909832140035276850) (lf 7584210991) (lf 7584210991))) (node (node (lf 86321931657349) (lf 10939293712) (lf 8560172037099036901396) (lf 86321931657349)) (node (lf 1531963) (lf 9150287705672744402968) (lf 1531963) (lf 1531963)) (node (lf 66526963769417) (lf 138546787516500) (lf 66526963769417) (lf 66526963769417)) (node (lf 136904835801273) (lf 1062958376529264710) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 15944730714125) (lf 107214597963822) (lf 972888576092618788) (lf 15944730714125)) (node (lf 97926681115941660810297348) (lf 7379517370382741323804) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 123709890977949) (lf 1004384090159480844) (lf 123709890977949) (lf 123709890977949)) (node (lf 2023647) (lf 972858889278226440) (lf 2023647) (lf 2023647)))) (node (node (node (lf 1335435) (lf 3195187) (lf 8707529812508821061644) (lf 1335435)) (node (lf 160531180961796) (lf 119857707090010) (lf 7305793459875714990136) (lf 160531180961796)) (node (lf 6241738765) (lf 963870383332311094) (lf 6241738765) (lf 6241738765)) (node (lf 15503777959) (lf 115455096930340) (lf 15503777959) (lf 15503777959))) (node (node (lf 1946263563) (lf 3440993) (lf 8707773006888699510796) (lf 1946263563)) (node (lf 12685090965) (lf 123151745286160) (lf 8707836088069808390212) (lf 12685090965)) (node (lf 6241820755) (lf 1008916274136907848) (lf 6241820755) (lf 6241820755)) (node (lf 942131) (lf 972882535221231672) (lf 942131) (lf 942131))) (node (node (lf 12282159251) (lf 13086752784) (lf 8707908119275567382548) (lf 12282159251)) (node (lf 9224227824150619963546) (lf 837753099212242968) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 136903761928345) (lf 1135030259722092640) (lf 136903761928345) (lf 136903761928345)) (node (lf 16980599019) (lf 972892981051457618) (lf 16980599019) (lf 16980599019))) (node (node (lf 121506572230797) (lf 963870386754863158) (lf 7231925408891845099558) (lf 121506572230797)) (node (lf 113812943986823) (lf 900805693018800156) (lf 113812943986823) (lf 113812943986823)) (node (lf 1827031) (lf 909832137485139980) (lf 1827031) (lf 1827031)) (node (lf 17249050873) (lf 945847186716147720) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 10000375941) (lf 3326269) (lf 6936723446222775697420) (lf 10000375941)) (node (lf 1908921) (lf 83567178874896) (lf 8117513249515194957880) (lf 1908921)) (node (lf 113813078204559) (lf 8265069188806141919290) (lf 113813078204559) (lf 113813078204559)) (node (lf 15638241481) (lf 1004403883113906214) (lf 15638241481) (lf 15638241481))) (node (node (lf 1140973577) (lf 3211631) (lf 945837291111481364) (lf 1140973577)) (node (lf 93696104730989123407757334) (lf 113257214492688) (lf 8117513259410799607882) (lf 93696104730989123407757334)) (node (lf 103366625961301253300994070) (lf 1117002666804641864) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 1675407238753976404) (lf 1004411581708681284) (lf 1675407238753976404) (lf 1675407238753976404))) (node (node (lf 84628054252200188107210772) (lf 138549404860432) (lf 846774590507466788) (lf 84628054252200188107210772)) (node (lf 139100906021021) (lf 900803495874592792) (lf 139100906021021) (lf 139100906021021)) (node (lf 121510733439131) (lf 122605478772744) (lf 121510733439131) (lf 121510733439131)) (node (lf 8389500989) (lf 1062968266563772504) (lf 8389500989) (lf 8389500989))) (node (node (lf 270359) (lf 981891933633462330) (lf 8707745999584586399782) (lf 270359)) (node (lf 5973286983) (lf 1116978477548601372) (lf 5973286983) (lf 5973286983)) (node (lf 942183) (lf 1062926485121916940) (lf 942183) (lf 942183)) (node (lf 3211529) (lf 891813885987192840) (lf 3211529) (lf 3211529)))) (node (node (node (lf 891803995751956615) (lf 3260743) (lf 8117369110137863028748) (lf 891803995751956615)) (node (lf 15906201741) (lf 963856087935844368) (lf 8560181066288524214332) (lf 15906201741)) (node (lf 794697) (lf 113255335444544) (lf 794697) (lf 794697)) (node (lf 16846250187) (lf 1062972118746890278) (lf 16846250187) (lf 16846250187))) (node (node (lf 12013723795) (lf 3187075) (lf 7453313349478921994260) (lf 12013723795)) (node (lf 66524279136281) (lf 1135026961187029008) (lf 8707908156658962727000) (lf 66524279136281)) (node (lf 53332287348821) (lf 9150593980134220103758) (lf 53332287348821) (lf 53332287348821)) (node (lf 16577781943) (lf 1044957722250641476) (lf 16577781943) (lf 16577781943))) (node (node (lf 3959660571) (lf 1135014318682636312) (lf 945859281344233508) (lf 3959660571)) (node (lf 11806492703664705568800) (lf 963853890657894424) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 68725718605909) (lf 111063492804616) (lf 68725718605909) (lf 68725718605909)) (node (lf 1007727) (lf 882782497342062600) (lf 1007727) (lf 1007727))) (node (node (lf 1269903) (lf 1008916278633300040) (lf 8560172049193664806954) (lf 1269903)) (node (lf 119310502125765) (lf 1116994970222805038) (lf 119310502125765) (lf 119310502125765)) (node (lf 1990819) (lf 1004413777510744084) (lf 1990819) (lf 1990819)) (node (lf 3490073) (lf 945863679390810120) (lf 3490073) (lf 3490073))))) (node (node (node (node (lf 155659) (lf 3227943) (lf 666609713080860684) (lf 155659)) (node (lf 10805813401) (lf 13087146068) (lf 8560199075189475590194) (lf 10805813401)) (node (lf 981897982089117834) (lf 100061195796534) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 7047274567) (lf 105015977410596) (lf 7047274567) (lf 7047274567))) (node (node (lf 10403029131) (lf 3277145) (lf 7969876222341210996748) (lf 10403029131)) (node (lf 92487031319406406267060242) (lf 102258876825616) (lf 8707755023276515573828) (lf 92487031319406406267060242)) (node (lf 120410953375891) (lf 136347495825472) (lf 120410953375891) (lf 120410953375891)) (node (lf 16040943823) (lf 1044940128856637490) (lf 16040943823) (lf 16040943823))) (node (node (lf 702645114753925252) (lf 10939662403) (lf 8707754996888236507156) (lf 702645114753925252)) (node (lf 67624059232299) (lf 83570400280600) (lf 67624059232299) (lf 67624059232299)) (node (lf 103972048137830297584173128) (lf 9150566962934502342742) (lf 103972048137830297584173128) (lf 103972048137830297584173128)) (node (lf 1121531562716496056) (lf 945866978798223434) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 33537050976269) (lf 13086916654) (lf 972892974139195428) (lf 33537050976269)) (node (lf 1026930679425286276) (lf 7379535384781250838556) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 123160135155868) (lf 860278797688422412) (lf 123160135155868) (lf 123160135155868)) (node (lf 9445859000902036996286) (lf 101158828146696) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 7158066364012550996100) (lf 3326259) (lf 828739301008506892) (lf 7158066364012550996100)) (node (lf 1315106069256880132) (lf 123156241973344) (lf 8117450199120411656248) (lf 1315106069256880132)) (node (lf 565261) (lf 9298276005921082507318) (lf 565261) (lf 565261)) (node (lf 66528037642313) (lf 120959097602084) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 10537246859) (lf 3195235) (lf 8707809035685718540300) (lf 10537246859)) (node (lf 12617924756) (lf 927851479636181008) (lf 7748542346939895201862) (lf 12617924756)) (node (lf 51133264076869) (lf 8043744296414825070664) (lf 51133264076869) (lf 51133264076869)) (node (lf 16577880243) (lf 1062972119954849848) (lf 16577880243) (lf 16577880243))) (node (node (lf 14429905047) (lf 113262784528400) (lf 909818389160312868) (lf 14429905047)) (node (lf 68723839311931) (lf 900803493190172696) (lf 68723839311931) (lf 68723839311931)) (node (lf 1117012018962432152) (lf 105012756471820) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 16846315707) (lf 1044950575089516626) (lf 16846315707) (lf 16846315707))) (node (node (lf 121508719763613) (lf 1008913531129298998) (lf 7969822193439333613606) (lf 121508719763613)) (node (lf 118211393151111) (lf 900805694897848348) (lf 118211393151111) (lf 118211393151111)) (node (lf 141302345474265) (lf 945832893937762316) (lf 141302345474265) (lf 141302345474265)) (node (lf 3162371) (lf 909820588183601160) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1105927) (lf 3440961) (lf 7748380185467472363532) (lf 1105927)) (node (lf 58827831894059) (lf 963853888912556048) (lf 8560262128882793775160) (lf 58827831894059)) (node (lf 999912930287337614) (lf 1135009369000935482) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 7449976939) (lf 1004410480183771174) (lf 7449976939) (lf 7449976939))) (node (node (lf 1543675923) (lf 3539313) (lf 1062930883167944724) (lf 1543675923)) (node (lf 135802102669491) (lf 119852807913488) (lf 8560262138778398425162) (lf 135802102669491)) (node (lf 135804250415315) (lf 1008919572671791182) (lf 135804250415315) (lf 135804250415315)) (node (lf 8121147447) (lf 945863686705791044) (lf 8121147447) (lf 8121147447))) (node (node (lf 119309428007063) (lf 107212584779800) (lf 846777889042399268) (lf 119309428007063)) (node (lf 16980091037) (lf 8043708241229526974488) (lf 16980091037) (lf 16980091037)) (node (lf 120410684874907) (lf 105014500835336) (lf 120410684874907) (lf 120410684874907)) (node (lf 141304224653533) (lf 1044957723861254236) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 778267) (lf 107214866874426) (lf 8707755006783841157158) (lf 778267)) (node (lf 48933166964745) (lf 9150548916650155622428) (lf 48933166964745) (lf 48933166964745)) (node (lf 1925349) (lf 122605478903828) (lf 1925349) (lf 1925349)) (node (lf 3293453) (lf 990893079265738760) (lf 3293453) (lf 3293453)))) (node (node (node (lf 40133852209157) (lf 3440973) (lf 7231952416195958210572) (lf 40133852209157)) (node (lf 15906349197) (lf 1134992876326060048) (lf 8560199080687033729084) (lf 15906349197)) (node (lf 794641) (lf 113257214492736) (lf 794641) (lf 794641)) (node (lf 1941613) (lf 1004411579963850794) (lf 1941613) (lf 1941613))) (node (node (lf 14161436819) (lf 3416479) (lf 7231970434992514236436) (lf 14161436819)) (node (lf 1405189058262908952) (lf 136347495825424) (lf 1405189058262908952) (lf 1405189058262908952)) (node (lf 53332287348809) (lf 981902372551442516) (lf 53332287348809) (lf 53332287348809)) (node (lf 8121147497) (lf 909835989198389318) (lf 8121147497) (lf 8121147497))) (node (node (lf 6107389979) (lf 89620667170844) (lf 1062952873400696868) (lf 6107389979)) (node (lf 614467) (lf 981868289167409176) (lf 614467) (lf 614467)) (node (lf 68725718605853) (lf 122609640030216) (lf 68725718605853) (lf 68725718605853)) (node (lf 909407) (lf 972854491231649800) (lf 909407) (lf 909407))) (node (node (lf 1564823) (lf 1135017070347386952) (lf 7969939289228668715050) (lf 1564823)) (node (lf 1044953874296258756) (lf 109956800512046) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 860261) (lf 1004421474092253204) (lf 860261) (lf 860261)) (node (lf 3473693) (lf 1062957271447273480) (lf 3473693) (lf 3473693))))) (node (node (node (node (lf 1204357) (lf 3162411) (lf 6936642381429482881036) (lf 1204357)) (node (lf 1335331) (lf 1008923975214694486) (lf 7231970454783723536440) (lf 1335331)) (node (lf 614469) (lf 900819986669961270) (lf 614469) (lf 614469)) (node (lf 16040927463) (lf 122608700391460) (lf 16040927463) (lf 16040927463))) (node (node (lf 13624270987) (lf 3391835) (lf 7453376395475658784780) (lf 13624270987)) (node (lf 12550824083) (lf 102262098051088) (lf 8560199085085080240196) (lf 12550824083)) (node (lf 981902380672499858) (lf 7896134315027861192776) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 70926084186217) (lf 882810542673657912) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 5838675991) (lf 107212852920336) (lf 7969939277134040809492) (lf 5838675991)) (node (lf 94905178124558541550600218) (lf 819738699360550936) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 136904298930391) (lf 1117010363386036310) (lf 136904298930391) (lf 136904298930391)) (node (lf 8389615731) (lf 990902975072010314) (lf 8389615731) (lf 8389615731))) (node (node (lf 85835946946058649289785356) (lf 138551552344110) (lf 1044953867785797668) (lf 85835946946058649289785356)) (node (lf 47834058006599) (lf 9150422815860589019164) (lf 47834058006599) (lf 47834058006599)) (node (lf 138553499295900) (lf 860288693293219852) (lf 138553499295900) (lf 138553499295900)) (node (lf 8658067553) (lf 111055640756232) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 2483101701) (lf 3506487) (lf 909804095509135372) (lf 2483101701)) (node (lf 10847144907794593103878) (lf 1135030264486920288) (lf 7969885253729721565240) (lf 10847144907794593103878)) (node (lf 7315628101) (lf 102262098100282) (lf 7315628101) (lf 7315628101)) (node (lf 13282196222757368004680) (lf 129749620351012) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 3154255887) (lf 3178857) (lf 8560280119092047478796) (lf 3154255887)) (node (lf 31339772796951) (lf 1008916274136809488) (lf 8117513257211776352326) (lf 31339772796951)) (node (lf 5973385237) (lf 9298122893429356281928) (lf 5973385237) (lf 5973385237)) (node (lf 1126035163082014898) (lf 945859282216828988) (lf 1126035163082014898) (lf 1126035163082014898))) (node (node (lf 31337759301641) (lf 117660831105040) (lf 828755793682972708) (lf 31337759301641)) (node (lf 1423205656265465914) (lf 1008889885857677336) (lf 1423205656265465914) (lf 1423205656265465914)) (node (lf 51133398278219) (lf 115461539487826) (lf 51133398278219) (lf 51133398278219)) (node (lf 9298289549712696230074) (lf 1062964968028889170) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 121508719730829) (lf 1116999922186387510) (lf 8560136018197622521894) (lf 121508719730829)) (node (lf 8486430125394151096454) (lf 7896134290838605381660) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1013431976714764448) (lf 1004421473555382284) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3252619) (lf 846774590507466760) (lf 3252619) (lf 3252619)))) (node (node (node (lf 4764803079) (lf 3547567) (lf 8707610877302113878028) (lf 4764803079)) (node (lf 12550758539) (lf 1116976278524854288) (lf 8707908139066776682552) (lf 12550758539)) (node (lf 647241) (lf 1135009369001164858) (lf 647241) (lf 647241)) (node (lf 8255266859) (lf 1004413778718703654) (lf 8255266859) (lf 8255266859))) (node (node (lf 3422773267) (lf 3309941) (lf 7969741118750436147220) (lf 3422773267)) (node (lf 7010591510958326464662) (lf 138546787287056) (lf 8707908148962381332554) (lf 7010591510958326464662)) (node (lf 135804116164807) (lf 8265105228598277226574) (lf 135804116164807) (lf 135804116164807)) (node (lf 7986667575) (lf 972885284470063172) (lf 7986667575) (lf 7986667575))) (node (node (lf 119309428072601) (lf 963859940656201752) (lf 945857082320945188) (lf 119309428072601)) (node (lf 516151) (lf 963853888913047576) (lf 516151) (lf 516151)) (node (lf 9224371956933029609626) (lf 105015708942344) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 1153060609606779068) (lf 1062977068226936936) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 778255) (lf 123156241842240) (lf 8707908129171172032550) (lf 778255)) (node (lf 4899512329) (lf 1008892085954936860) (lf 4899512329) (lf 4899512329)) (node (lf 1925351) (lf 882810540257738772) (lf 1925351) (lf 1925351)) (node (lf 3178773) (lf 909830483788398600) (lf 3178773) (lf 3178773)))) (node (node (node (lf 9740205143286557491204) (lf 3195219) (lf 7969822179145682452492) (lf 9740205143286557491204)) (node (lf 61026049810447) (lf 5637521424) (lf 8560235109484052758588) (lf 61026049810447)) (node (lf 7583899665) (lf 136347495596096) (lf 7583899665) (lf 7583899665)) (node (lf 13429788193594314408036) (lf 1062954526829281322) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 10182728842672787832836) (lf 3359103) (lf 8117414150532183326740) (lf 10182728842672787832836)) (node (lf 16711622839) (lf 6862891440528599253016) (lf 16711622839) (lf 16711622839)) (node (lf 48934106505241) (lf 1135024762163740756) (lf 48934106505241) (lf 48934106505241)) (node (lf 8121032761) (lf 945864779774967878) (lf 8121032761) (lf 8121032761))) (node (node (lf 14698127515) (lf 963877533110681628) (lf 972885277557686308) (lf 14698127515)) (node (lf 1663171) (lf 9298167903037351002136) (lf 1663171) (lf 1663171)) (node (lf 8389402717) (lf 127556167467016) (lf 8389402717) (lf 8389402717)) (node (lf 2105583) (lf 81366276538376) (lf 2105583) (lf 2105583))) (node (node (lf 8191210140627507527822) (lf 981897981551394894) (lf 8707836073776157229098) (lf 8191210140627507527822)) (node (lf 127557845983430) (lf 136347495596078) (lf 127557845983430) (lf 127557845983430)) (node (lf 7315693637) (lf 1044916484390510612) (lf 7315693637) (lf 7315693637)) (node (lf 3408159) (lf 1062958370958917640) (lf 3408159) (lf 3408159))))) (node (node (node (node (lf 1204359) (lf 3457327) (lf 7748299120674179547148) (lf 1204359)) (node (lf 417827) (lf 1117010366271782998) (lf 7969840217733447778360) (lf 417827)) (node (lf 6241738821) (lf 8043708257722201391158) (lf 6241738821) (lf 6241738821)) (node (lf 16040911047) (lf 111063492804644) (lf 16040911047) (lf 16040911047))) (node (node (lf 7453250302387237781643) (lf 3539291) (lf 7748542315054057996300) (lf 7453250302387237781643)) (node (lf 8929061901273685835922) (lf 113254932676624) (lf 8560235113882099269700) (lf 8929061901273685835922)) (node (lf 51133264076883) (lf 9150512912042392404040) (lf 51133264076883) (lf 51133264076883)) (node (lf 1990771) (lf 1004411580903374904) (lf 1990771) (lf 1990771))) (node (node (lf 10268893331) (lf 107214597963792) (lf 8117540251321749930004) (lf 10268893331)) (node (lf 138001260109995) (lf 9297978751853001097240) (lf 138001260109995) (lf 138001260109995)) (node (lf 136903762043033) (lf 9150593986731289870426) (lf 136903762043033) (lf 136903762043033)) (node (lf 8255332411) (lf 1044957722653294666) (lf 8255332411) (lf 8255332411))) (node (node (lf 85837127663780156267462668) (lf 900827140072210486) (lf 1062977062656868388) (lf 85837127663780156267462668)) (node (lf 98531217785703672605851654) (lf 85769423683612) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 778327) (lf 1004410478438940684) (lf 778327) (lf 778327)) (node (lf 8658034753) (lf 127550328438792) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 4630618117) (lf 3391803) (lf 1044912086343516172) (lf 4630618117)) (node (lf 15503515783) (lf 702645106632753168) (lf 8117477220718175928376) (lf 15503515783)) (node (lf 12249124504285399777292) (lf 8265042167208377647162) (lf 12249124504285399777292) (lf 12249124504285399777292)) (node (lf 16712016103) (lf 860280998456541222) (lf 16712016103) (lf 16712016103))) (node (node (lf 5301985295) (lf 3309929) (lf 828743699055018004) (lf 5301985295)) (node (lf 65424633258023) (lf 113255335444496) (lf 8707836089169320017990) (lf 65424633258023)) (node (lf 102762089264516544363790356) (lf 9298140907827865796680) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 8389599317) (lf 1044940129527726140) (lf 8389599317) (lf 8389599317))) (node (node (lf 48932092846101) (lf 10939662352) (lf 945849385739436068) (lf 48932092846101)) (node (lf 12685107357) (lf 900803493995544600) (lf 12685107357) (lf 12685107357)) (node (lf 104576584825608357357961242) (lf 76972189384712) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 68727732019261) (lf 1044953873624399960) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 8117414157133615939724) (lf 927843788759089210) (lf 7748515307749944885286) (lf 8117414157133615939724)) (node (lf 4899528773) (lf 963856087936303132) (lf 4899528773) (lf 4899528773)) (node (lf 843877) (lf 1044940126306500620) (lf 843877) (lf 843877)) (node (lf 3318163) (lf 1044932977064558600) (lf 3318163) (lf 3318163)))) (node (node (node (lf 13355835527) (lf 3293509) (lf 6789203536828359393292) (lf 13355835527)) (node (lf 1548459) (lf 85766202163216) (lf 7969876248729490063420) (lf 1548459)) (node (lf 5302198289) (lf 1008916274136809536) (lf 5302198289) (lf 5302198289)) (node (lf 15906726091) (lf 1004421475300212774) (lf 15906726091) (lf 15906726091))) (node (node (lf 10134659219) (lf 3424633) (lf 8117333085738890510356) (lf 10134659219)) (node (lf 9076653868811560468630) (lf 1117010363385823248) (lf 8707854110164899299410) (lf 9076653868811560468630)) (node (lf 9076798002144061571222) (lf 8265123242996786741326) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16712130743) (lf 990899676537126980) (lf 16712130743) (lf 16712130743))) (node (node (lf 972878684850667668) (lf 89620399128600) (lf 1062950674377408548) (lf 972878684850667668)) (node (lf 70922862567481) (lf 1116976278525345816) (lf 70922862567481) (lf 70922862567481)) (node (lf 6510321755) (lf 122608700391432) (lf 6510321755) (lf 6510321755)) (node (lf 1056891) (lf 76968229961736) (lf 1056891) (lf 1056891))) (node (node (lf 1319055) (lf 109956800512035) (lf 7231970447087142141994) (lf 1319055)) (node (lf 7047159881) (lf 9298275991627431346204) (lf 7047159881) (lf 7047159881)) (node (lf 1990891) (lf 891794096455729172) (lf 1990891) (lf 1990891)) (node (lf 3326229) (lf 1044938474622779400) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1812045835) (lf 3424597) (lf 7231970430594467725324) (lf 1812045835)) (node (lf 11142328850567594852366) (lf 138546786975760) (lf 8707836083671761879100) (lf 11142328850567594852366)) (node (lf 50033618231379) (lf 117655261069376) (lf 50033618231379) (lf 50033618231379)) (node (lf 1957999) (lf 882803389875388466) (lf 1957999) (lf 1957999))) (node (node (lf 10182981046451145187332) (lf 3473791) (lf 7453367392674450538516) (lf 10182981046451145187332)) (node (lf 1515673) (lf 7895909108658213191704) (lf 1515673) (lf 1515673)) (node (lf 53332287332377) (lf 123152819290196) (lf 53332287332377) (lf 53332287332377)) (node (lf 136905775456473) (lf 990900776048754758) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 14698111115) (lf 89620667564060) (lf 972886377069330468) (lf 14698111115)) (node (lf 55531042054213) (lf 85769423536156) (lf 55531042054213) (lf 55531042054213)) (node (lf 6241820701) (lf 129749620613128) (lf 6241820701) (lf 6241820701)) (node (lf 2056431) (lf 846758097832804360) (lf 2056431) (lf 2056431))) (node (node (lf 4362346525) (lf 1117005970372755534) (lf 8707691962986127622194) (lf 4362346525)) (node (lf 7181295691) (lf 1117015860944044078) (lf 7181295691) (lf 7181295691)) (node (lf 6778560549) (lf 1062972117538930708) (lf 6778560549) (lf 6778560549)) (node (lf 3178789) (lf 990907372917112840) (lf 3178789) (lf 3178789)))))) (node (node (node (node (node (lf 548869) (lf 3326245) (lf 1062968266563715080) (lf 548869)) (node (lf 4362346513) (lf 123158389325908) (lf 8707746006181656166450) (lf 4362346513)) (node (lf 129206509461643) (lf 7896044233139708969014) (lf 129206509461643) (lf 129206509461643)) (node (lf 1892455) (lf 122607492284452) (lf 1892455) (lf 1892455))) (node (node (lf 2885902347) (lf 3539287) (lf 7305793435686459179020) (lf 2885902347)) (node (lf 11289920815357227327522) (lf 1008906378532012048) (lf 7748524331441874059332) (lf 11289920815357227327522)) (node (lf 102158438020455122562727954) (lf 123152819290176) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 7449960527) (lf 945860937054306354) (lf 7449960527) (lf 7449960527))) (node (node (lf 10537345173) (lf 89620667195420) (lf 8707745989688981749780) (lf 10537345173)) (node (lf 33539064487979) (lf 9297861658262689251352) (lf 33539064487979) (lf 33539064487979)) (node (lf 53332287234073) (lf 1135043453861691476) (lf 53332287234073) (lf 53332287234073)) (node (lf 1153058410315186392) (lf 1062958370959122502) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 33537051025429) (lf 107214866432046) (lf 990902974870536228) (lf 33537051025429)) (node (lf 125907571875973) (lf 7896026204447548293148) (lf 125907571875973) (lf 125907571875973)) (node (lf 139103053766813) (lf 105012755988492) (lf 139103053766813) (lf 139103053766813)) (node (lf 2023615) (lf 990873288056143880) (lf 2023615) (lf 2023615)))) (node (node (node (lf 1597579) (lf 3227955) (lf 747674506507878412) (lf 1597579)) (node (lf 160535408844834) (lf 119859854573658) (lf 7453367412465659838520) (lf 160535408844834)) (node (lf 7315480589) (lf 1008906379606097974) (lf 7315480589) (lf 7315480589)) (node (lf 9076870068535266164902) (lf 122609640030244) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 15944059559941) (lf 3490145) (lf 7969939272735994298380) (lf 15944059559941)) (node (lf 103366442500244) (lf 7516717072) (lf 8560280149878373056580) (lf 103366442500244)) (node (lf 5704933445) (lf 109958679658568) (lf 5704933445) (lf 5704933445)) (node (lf 7986896947) (lf 1004421476508172344) (lf 7986896947) (lf 7986896947))) (node (node (lf 14429642899) (lf 109962102112272) (lf 846767993437601828) (lf 14429642899)) (node (lf 9224227823600260169882) (lf 837753101091291160) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1117015867454570696) (lf 9298276029010826690656) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 16980599003) (lf 972892974609006674) (lf 16980599003) (lf 16980599003))) (node (node (lf 88521223348365) (lf 963877534855512118) (lf 8707664934791293583398) (lf 88521223348365)) (node (lf 127008023060679) (lf 7896107269240841109532) (lf 127008023060679) (lf 127008023060679)) (node (lf 1827023) (lf 909804096918732812) (lf 1827023) (lf 1827023)) (node (lf 17249050849) (lf 1062940778772611080) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 13221601413) (lf 3350935) (lf 7231871351402665394188) (lf 13221601413)) (node (lf 15570763942) (lf 900803493189845008) (lf 8560235107285029503032) (lf 15570763942)) (node (lf 131405532717199) (lf 1008908577555513402) (lf 131405532717199) (lf 131405532717199)) (node (lf 16712016073) (lf 860290894061338662) (lf 16712016073) (lf 16712016073))) (node (node (lf 1140957193) (lf 3285391) (lf 972858889278357524) (lf 1140957193)) (node (lf 93696104730988573316399126) (lf 1117005965339246608) (lf 8560235117180634153034) (lf 93696104730988573316399126)) (node (lf 103367511432038939215151126) (lf 1135017065582559304) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1675407239156629588) (lf 909834889686761540) (lf 1675407239156629588) (lf 1675407239156629588))) (node (node (lf 84628054252200188107210760) (lf 138551552344080) (lf 882803388063301668) (lf 84628054252200188107210760)) (node (lf 1548445) (lf 9150485864056349065240) (lf 1548445) (lf 1548445)) (node (lf 138003542139083) (lf 12818087944) (lf 138003542139083) (lf 138003542139083)) (node (lf 8389369917) (lf 1062972122102333528) (lf 8389369917) (lf 8389369917))) (node (node (lf 778273) (lf 1008908582051905594) (lf 7748524314949199642662) (lf 778273)) (node (lf 7047028807) (lf 1134992876326518812) (lf 7047028807) (lf 7047028807)) (node (lf 942187) (lf 1062972117002059788) (lf 942187) (lf 942187)) (node (lf 3293449) (lf 909828284765110280) (lf 3293449) (lf 3293449)))) (node (node (node (lf 13745036271623) (lf 3293511) (lf 8560090967907697573900) (lf 13745036271623)) (node (lf 1548429) (lf 1008892084880637968) (lf 8707755018878469062716) (lf 1548429)) (node (lf 925769) (lf 963883575726948416) (lf 925769) (lf 925769)) (node (lf 16846250155) (lf 860285396771553322) (lf 16846250155) (lf 16846250155))) (node (node (lf 14161207443) (lf 3219847) (lf 7969822183543728963604) (lf 14161207443)) (node (lf 66524816023577) (lf 123152819290128) (lf 8707908158857985982556) (lf 66524816023577)) (node (lf 48934106603593) (lf 9298167932724164952142) (lf 48934106603593) (lf 48934106603593)) (node (lf 16577650871) (lf 1062957277017636932) (lf 16577650871) (lf 16577650871))) (node (node (lf 6107144219) (lf 819744752848519196) (lf 972880879511109668) (lf 6107144219)) (node (lf 1597507) (lf 9150548914451132366872) (lf 1597507) (lf 1597507)) (node (lf 51133398294557) (lf 122609103093768) (lf 51133398294557) (lf 51133398294557)) (node (lf 1007711) (lf 891789696731021320) (lf 1007711) (lf 1007711))) (node (node (lf 1564827) (lf 1008916280780783688) (lf 8707746001783609655338) (lf 1564827)) (node (lf 128106595147973) (lf 5637668910) (lf 128106595147973) (lf 128106595147973)) (node (lf 8929278100447367282850) (lf 945837291984273428) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3375389) (lf 972885277557686280) (lf 3375389) (lf 3375389))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3260711) (lf 6124985642184786214924) (lf 77978150488493595035746308)) (node (lf 15100813469) (lf 136352529055828) (lf 8117540267814424346674) (lf 15100813469)) (node (lf 1053955576127045770) (lf 1008906378532094006) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 7047274535) (lf 103360468844580) (lf 7047274535) (lf 7047274535))) (node (node (lf 11476770955) (lf 3293529) (lf 8117450174931155845132) (lf 11476770955)) (node (lf 12550856883) (lf 900822184887795728) (lf 7748542345840383574084) (lf 12550856883)) (node (lf 133605092909203) (lf 138546787516480) (lf 133605092909203) (lf 133605092909203)) (node (lf 16040911055) (lf 1044957721042681906) (lf 16040911055) (lf 16040911055))) (node (node (lf 1237015) (lf 89620398407696) (lf 7969903248337021779988) (lf 1237015)) (node (lf 32439015923739) (lf 1116976278525034520) (lf 32439015923739) (lf 32439015923739)) (node (lf 103971162662587912732344344) (lf 9298140915524447191126) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 9445854497302006923448) (lf 972888583004946506) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 51129237020685) (lf 119859854393390) (lf 990907372917112868) (lf 51129237020685)) (node (lf 1026930679425286276) (lf 837755298235498524) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1135030266232520860) (lf 1004393985764278284) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 2105473) (lf 103358119837704) (lf 2105473) (lf 2105473)))) (node (node (node (lf 1089541) (lf 3359031) (lf 846753699786424332) (lf 1089541)) (node (lf 1368103) (lf 123158389456992) (lf 8560172056890246201400) (lf 1368103)) (node (lf 893021) (lf 900822184887844922) (lf 893021) (lf 893021)) (node (lf 108807751488355205487820872) (lf 120952655151140) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 10537246853) (lf 3260771) (lf 8117540246923703418892) (lf 10537246853)) (node (lf 12617973908) (lf 109956800512016) (lf 7969903275824812474438) (lf 12617973908)) (node (lf 6241853525) (lf 8265105225299742343240) (lf 6241853525) (lf 6241853525)) (node (lf 16846315731) (lf 882810542942093372) (lf 16846315731) (lf 16846315731))) (node (node (lf 7896026202252887867526) (lf 10939432976) (lf 972868784883023908) (lf 7896026202252887867526)) (node (lf 68723570860061) (lf 83568521379864) (lf 68723570860061) (lf 68723570860061)) (node (lf 9150593986187843141784) (lf 105014501302310) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 16846250203) (lf 1044950569250971730) (lf 16846250203) (lf 16846250203))) (node (node (lf 103914386137229) (lf 100066497790006) (lf 7231970444888118886438) (lf 103914386137229)) (node (lf 127008023044231) (lf 9150485866255372320796) (lf 127008023044231) (lf 127008023044231)) (node (lf 123709890961569) (lf 1004418175020449804) (lf 123709890961569) (lf 123709890961569)) (node (lf 3187075) (lf 945849385739436040) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1006706695) (lf 3473729) (lf 7969741114352389636108) (lf 1006706695)) (node (lf 10994520702000933650442) (lf 981868287690473488) (lf 8707836081472738623544) (lf 10994520702000933650442)) (node (lf 1071978770998050958) (lf 1008908578629353530) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 7315742795) (lf 891817740720455718) (lf 7315742795) (lf 7315742795))) (node (node (lf 1812111379) (lf 3178869) (lf 6936723450620822208532) (lf 1812111379)) (node (lf 100617327796375) (lf 123151745450000) (lf 8707836091368343273546) (lf 100617327796375)) (node (lf 119311441748119) (lf 113257214541902) (lf 119311441748119) (lf 119311441748119)) (node (lf 7986896983) (lf 945863680263340100) (lf 7986896983) (lf 7986896983))) (node (node (lf 101715631349909) (lf 900827138058944536) (lf 882806686598234148) (lf 101715631349909)) (node (lf 1564735) (lf 8265069170114444247064) (lf 1564735) (lf 1564735)) (node (lf 9224371956933029675210) (lf 122606686879752) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 139104127525053) (lf 1062970471157170268) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 188431) (lf 1116994973108994106) (lf 8707773021182350671910) (lf 188431)) (node (lf 57729259986953) (lf 9298122869240100470812) (lf 57729259986953) (lf 57729259986953)) (node (lf 1990885) (lf 860278798225293332) (lf 1990885) (lf 1990885)) (node (lf 3457297) (lf 1044936275599491080) (lf 3457297) (lf 3457297)))) (node (node (node (lf 40133852274697) (lf 3539277) (lf 7305739392490930634764) (lf 40133852274697)) (node (lf 129754989936780) (lf 102258474074128) (lf 8707773033276978577468) (lf 129754989936780)) (node (lf 925713) (lf 117653516222528) (lf 925713) (lf 925713)) (node (lf 7584194667) (lf 909832139498405930) (lf 7584194667) (lf 7584194667))) (node (node (lf 7748434236364146507923) (lf 3441021) (lf 7305757411287486660628) (lf 7748434236364146507923)) (node (lf 1405189058732695576) (lf 138546787516432) (lf 1405189058732695576) (lf 1405189058732695576)) (node (lf 66526963769431) (lf 1008923970718318676) (lf 66526963769431) (lf 66526963769431)) (node (lf 8121147481) (lf 909835982755938374) (lf 8121147481) (lf 8121147481))) (node (node (lf 10537361555) (lf 900827138327379996) (lf 891820483057057828) (lf 10537361555)) (node (lf 680003) (lf 9298140881439586730008) (lf 680003) (lf 680003)) (node (lf 6510321749) (lf 118760074313736) (lf 6510321749) (lf 6510321749)) (node (lf 115457138689183988937637950) (lf 990868890009567240) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 1826967) (lf 113262784577614) (lf 8117513241818613563434) (lf 1826967)) (node (lf 118760746303684) (lf 1135017065582231598) (lf 118760746303684) (lf 118760746303684)) (node (lf 7047258181) (lf 990873288258060308) (lf 7047258181) (lf 7047258181)) (node (lf 3490077) (lf 945864778902454280) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 1335429) (lf 3244331) (lf 7231790286609372577804) (lf 1335429)) (node (lf 303139) (lf 1008923977362178134) (lf 7305757431078695960632) (lf 303139)) (node (lf 761931) (lf 900819988549009462) (lf 761931) (lf 761931)) (node (lf 16577798375) (lf 108864469516324) (lf 16577798375) (lf 16577798375))) (node (node (lf 11476885643) (lf 3440987) (lf 7748524300655548481548) (lf 11476885643)) (node (lf 16308986035) (lf 1116994970222805008) (lf 8707773037675025088580) (lf 16308986035)) (node (lf 1089988771729391762) (lf 8043708267617806041160) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 7584194665) (lf 882806688410271800) (lf 7584194665) (lf 7584194665))) (node (node (lf 3691175955) (lf 10939121680) (lf 8117513229723985657876) (lf 3691175955)) (node (lf 138001394393267) (lf 7379517368183718068248) (lf 138001394393267) (lf 138001394393267)) (node (lf 123709622509721) (lf 1135024762163953750) (lf 123709622509721) (lf 123709622509721)) (node (lf 8389615723) (lf 1004423676739420234) (lf 8389615723) (lf 8389615723))) (node (node (lf 85837127537679366701088780) (lf 837769597188259894) (lf 1062968266563715108) (lf 85837127537679366701088780)) (node (lf 56630687899719) (lf 900805692213428252) (lf 56630687899719) (lf 56630687899719)) (node (lf 1826911) (lf 1004403881369075724) (lf 1826911) (lf 1826911)) (node (lf 8658067521) (lf 115454224138248) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 4630585349) (lf 3211577) (lf 945832893064970252) (lf 4630585349)) (node (lf 10847144912192639614982) (lf 136352529055856) (lf 8560181064089500958776) (lf 10847144912192639614982)) (node (lf 6241689613) (lf 1116994970222854202) (lf 6241689613) (lf 6241689613)) (node (lf 13282196226605860044872) (lf 129755190755364) (lf 13282196226605860044872) (lf 13282196226605860044872))) (node (node (lf 5301739535) (lf 3211625) (lf 8707854071681992327180) (lf 5301739535)) (node (lf 31339772698647) (lf 109958679560208) (lf 8560235114981610897478) (lf 31339772698647)) (node (lf 6241820741) (lf 8265123239698251857992) (lf 6241820741) (lf 6241820741)) (node (lf 8389599347) (lf 972882535489667132) (lf 8389599347) (lf 8389599347))) (node (node (lf 18143619751945) (lf 119859854393360) (lf 846770192460890148) (lf 18143619751945)) (node (lf 1423205656064114716) (lf 83570400428056) (lf 1423205656064114716) (lf 1423205656064114716)) (node (lf 67626072694811) (lf 127556167467103) (lf 67626072694811) (lf 67626072694811)) (node (lf 2072701) (lf 1062972121699680338) (lf 2072701) (lf 2072701))) (node (node (lf 6936696433977169445004) (lf 1135014320695902262) (lf 8707709970787567370278) (lf 6936696433977169445004)) (node (lf 8486466154191170060422) (lf 8043708243428550230044) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 9445746397716005191840) (lf 990896930777956364) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3260675) (lf 882803388063301640) (lf 3260675) (lf 3260675)))) (node (node (node (lf 2617368583) (lf 3178821) (lf 7969759128750899150860) (lf 2617368583)) (node (lf 15772115115) (lf 1134990677302771728) (lf 7305793462074738245692) (lf 15772115115)) (node (lf 794703) (lf 9298276008120105762874) (lf 794703) (lf 794703)) (node (lf 7181262891) (lf 945860936248999974) (lf 7181262891) (lf 7181262891))) (node (node (lf 5570256915) (lf 3342709) (lf 8707610881700160389140) (lf 5570256915)) (node (lf 9076653869361651925158) (lf 981902372551442448) (lf 8117540285406610391122) (lf 9076653869361651925158)) (node (lf 118211661586583) (lf 963883577471844430) (lf 118211661586583) (lf 118211661586583)) (node (lf 16712130803) (lf 972885278027612228) (lf 16712130803) (lf 16712130803))) (node (node (lf 828750302635278484) (lf 963877532842246168) (lf 972878680487821348) (lf 828750302635278484)) (node (lf 516143) (lf 981868287690965016) (lf 516143) (lf 516143)) (node (lf 9224371956382669815962) (lf 122607894986760) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 9445872513899808129212) (lf 1062977062656868447) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 86441664369572614215221262) (lf 10939662400) (lf 6936777505910978658346) (lf 86441664369572614215221262)) (node (lf 57730333745221) (lf 9298167905236374257692) (lf 57730333745221) (lf 57730333745221)) (node (lf 1990887) (lf 882786897200971796) (lf 1990887) (lf 1990887)) (node (lf 3195157) (lf 945859281344233480) (lf 3195157) (lf 3195157)))) (node (node (node (lf 9740205143287027277830) (lf 3277139) (lf 8117396131735627300876) (lf 9740205143287027277830)) (node (lf 61026049777679) (lf 123151745138704) (lf 8707809062073997606972) (lf 61026049777679)) (node (lf 7584096273) (lf 138546787287104) (lf 7584096273) (lf 7584096273)) (node (lf 16980484331) (lf 1004403883919212594) (lf 16980484331) (lf 16980484331))) (node (node (lf 10182981046451145187346) (lf 3383707) (lf 8560136008302017871892) (lf 10182981046451145187346)) (node (lf 12416639129) (lf 702645109048705048) (lf 12416639129) (lf 12416639129)) (node (lf 66526426882073) (lf 1008926169741606996) (lf 66526426882073) (lf 66526426882073)) (node (lf 8120901689) (lf 1004418178912763974) (lf 8120901689) (lf 8120901689))) (node (node (lf 12550627475) (lf 981891931620196380) (lf 990899676335603748) (lf 12550627475)) (node (lf 1728707) (lf 1116976278525575192) (lf 1728707) (lf 1728707)) (node (lf 6510321693) (lf 127550328922120) (lf 6510321693) (lf 6510321693)) (node (lf 2105567) (lf 765693303332175880) (lf 2105567) (lf 2105567))) (node (node (lf 1318945) (lf 1008919577168183374) (lf 8707854088174666743850) (lf 1318945)) (node (lf 127557845983428) (lf 117655261069358) (lf 127557845983428) (lf 127557845983428)) (node (lf 7315693605) (lf 1044957719029415956) (lf 7315693605) (lf 7315693605)) (node (lf 3440927) (lf 972888576092618760) (lf 3440927) (lf 3440927))))) (node (node (node (node (lf 1335431) (lf 3506479) (lf 7969660049559096819724) (lf 1335431)) (node (lf 1368227) (lf 1117010368419266646) (lf 8117414170323392626744) (lf 1368227)) (node (lf 7315480645) (lf 8265069186607118663734) (lf 7315480645) (lf 7315480645)) (node (lf 16040911015) (lf 111057050353700) (lf 16040911015) (lf 16040911015))) (node (node (lf 1155085) (lf 3318163) (lf 7969903243938975268876) (lf 1155085)) (node (lf 12685090995) (lf 5637668880) (lf 8707809066472044118084) (lf 12685090995)) (node (lf 48933972369477) (lf 9298086864632337252424) (lf 48933972369477) (lf 48933972369477)) (node (lf 974963) (lf 1004413779926663224) (lf 974963) (lf 974963))) (node (node (lf 10268893319) (lf 102265520603152) (lf 8560262109091584475156) (lf 10268893319)) (node (lf 7010609527555859234970) (lf 837753097870065688) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 136904298930377) (lf 9298167939321234718810) (lf 136904298930377) (lf 136904298930377)) (node (lf 8255266875) (lf 1062960575552520266) (lf 8255266875) (lf 8255266875))) (node (node (lf 85837127663781805736230924) (lf 927841589735833654) (lf 7231889380094826070054) (lf 85837127663781805736230924)) (node (lf 98531217821732469624815622) (lf 1116978477548437532) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 778319) (lf 891817738975625228) (lf 778319) (lf 778319)) (node (lf 8657969249) (lf 129749620129800) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 2483200005) (lf 3440955) (lf 1062926485121433612) (lf 2483200005)) (node (lf 1035927981061849222) (lf 83565970915344) (lf 8560199078488010473528) (lf 1035927981061849222)) (node (lf 1695823) (lf 900822187572265018) (lf 1695823) (lf 1695823)) (node (lf 15638257865) (lf 860285396503117862) (lf 15638257865) (lf 15638257865))) (node (node (lf 13892706443) (lf 3342697) (lf 846758097832935444) (lf 13892706443)) (node (lf 65424633258007) (lf 963883575726948368) (lf 8707854103567829532742) (lf 65424633258007)) (node (lf 1761367) (lf 1008916275210747976) (lf 1761367) (lf 1761367)) (node (lf 1675407239156744292) (lf 1044938474623066172) (lf 1675407239156744292) (lf 1675407239156744292))) (node (node (lf 31338296188937) (lf 13087146000) (lf 972870983906312228) (lf 31338296188937)) (node (lf 16980091067) (lf 7896107267041817853976) (lf 16980091067) (lf 16980091067)) (node (lf 104576584825608357357895706) (lf 122604941836296) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 8658067565) (lf 1044953867785855064) (lf 8658067565) (lf 8658067565))) (node (node (lf 8117414155484147122316) (lf 927848738104918074) (lf 7969876236634862157862) (lf 8117414155484147122316)) (node (lf 48933166964805) (lf 981870486714220572) (lf 48933166964805) (lf 48933166964805)) (node (lf 876645) (lf 1044912086343999500) (lf 876645) (lf 876645)) (node (lf 3326211) (lf 1062947375842476040) (lf 3326211) (lf 3326211)))) (node (node (node (lf 11208417415) (lf 3342661) (lf 6936777489418304241676) (lf 11208417415)) (node (lf 1400973) (lf 900805692213133328) (lf 8117450201319434911804) (lf 1400973)) (node (lf 7584096335) (lf 109958679560256) (lf 7584096335) (lf 7584096335)) (node (lf 15906726059) (lf 990896932522786854) (lf 15906726059) (lf 15906726059))) (node (node (lf 10403094675) (lf 3449251) (lf 6936777493816350752788) (lf 10403094675)) (node (lf 1515577) (lf 1135024762163740688) (lf 8707908153360427843666) (lf 1515577)) (node (lf 9076798002144061472918) (lf 9150566958536455831630) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16577880279) (lf 1004423676336767044) (lf 16577880279) (lf 16577880279))) (node (node (lf 972878685320454294) (lf 107212585173016) (lf 882808885621522468) (lf 972878685320454294)) (node (lf 11806208975238779568160) (lf 1134990677303263256) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 68725987057755) (lf 108864469516296) (lf 68725987057755) (lf 68725987057755)) (node (lf 1056887) (lf 801717702841434120) (lf 1056887) (lf 1056887))) (node (node (lf 1564833) (lf 109964249694280) (lf 7969840210036866383914) (lf 1564833)) (node (lf 5973286921) (lf 100063074762798) (lf 5973286921) (lf 5973286921)) (node (lf 1925315) (lf 1004411578487455764) (lf 1925315) (lf 1925315)) (node (lf 3375385) (lf 1062952873400696840) (lf 3375385) (lf 3375385)))) (node (node (node (lf 2885787659) (lf 3359063) (lf 7453331359479384997900) (lf 2885787659)) (node (lf 11142328850567594819598) (lf 100059853537296) (lf 8560280145480326545468) (lf 11142328850567594819598)) (node (lf 47834460741651) (lf 1117010363385823296) (lf 47834460741651) (lf 47834460741651)) (node (lf 7584211051) (lf 1004410480989077554) (lf 7584211051) (lf 7584211051))) (node (node (lf 86321931657363) (lf 3506559) (lf 7748515297854340235284) (lf 86321931657363)) (node (lf 2039993) (lf 8043483061248158040088) (lf 2039993) (lf 2039993)) (node (lf 66526426865737) (lf 1117015860944044116) (lf 66526426865737) (lf 66526426865737)) (node (lf 136905775325369) (lf 1044943978019749958) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 14698373275) (lf 107212853608476) (lf 990900775847247908) (lf 14698373275)) (node (lf 46734143692805) (lf 1116978477548290076) (lf 46734143692805) (lf 46734143692805)) (node (lf 68725718556701) (lf 129757338238984) (lf 68725718556701) (lf 68725718556701)) (node (lf 2056415) (lf 882786895388639240) (lf 2056415) (lf 2056415))) (node (node (lf 6509830173) (lf 1135020368882270286) (lf 7305757427780161077298) (lf 6509830173)) (node (lf 6107521035) (lf 136347495825454) (lf 6107521035) (lf 6107521035)) (node (lf 15906709733) (lf 105014500835364) (lf 15906709733) (lf 15906709733)) (node (lf 3195173) (lf 1044950569250865160) (lf 3195173) (lf 3195173)))))))
set_option maxRecDepth 524288 in
private def p37576 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4f8e0b880ad036d4f862d286e3074e137a24bc0ed092d4f7e0548a54a7bb16643d185ab11860d8a9edc3750cd2179a9ecc5a10a4208443d385b686470d6419153d783b2078c0ab53d58a4208442db53d383c207bc0ab53d181c612629e7c5a50b4214aa9e6c5a30b4a124a9e5c6230c3e1e32144c21d0511312e1068156978b2f14625832b18e94f261bb80e3092d4f1e3948322a78b0ddc24b53c38c1a015431a93c180ea4efe45e87c7913e1f1a9dec0b504fd1a9e30886a7057a172411b881311650c961ac8324a7770d643948324a77305cc0de53b78bde18d29dac21b00fe094a9d9d3b325460f3c94453b387b60f0c95d53b18a1632ba9d7c4f709e213d466053aba756050409d9012a75741d409c901e88474eac211908f083e42da211d3ab0846107484953ad87b617bc1c2442388464eae85290a1086a42229d4c431085a106c94953a7824613729d2c42508424aa29d1c21b0112094a42ec89f10b94e860ec81e302bd4e7e069803f09564d2c9a280f88fb7227c3ed539d90be1f7642387dca7373ff42538fe8a73310d421b8f72a72f12e42558ffca72b13ec2d553938d0a0d5c05a827ca7231e5c1b0475b815a1d6c02d802ca71f00d4114538da6f21e943c6538b86e6169c2d283b8a713050409d90e2a70f04ec25a80f89047239441141618bf617cc8bd415d82ba076c0b0538581da126a161c35505854e0e3d98858916f0d4445b5381812210329bfc17502e210329bec849103323dc40c47e991da1fa29bdc12302bd4de639287230bcd4dde048840ea6eb1994207840b004a1cac2f3535b812210429a9c58723f70d343ac48c390a2229e45488a6916f082c1b2438d8b460d64399878c838301241c641bf837e07640e048618976034407d422b8be208aa3e2c61300b20e7a3e0c2290f7b01cc3dac7ff0f67239c3e247118e224934300922b0bfe1ebe215924e8e2318a41238fcb0f821ecc91d87110c06493c2f49157045220043da88c30c9e1ebc7e587c10e22180c92787b324761d1490e842704ce41d23d7c6970ce91c467e591570f8217a411487111f9648ac1ed86290c0a1f043d9923b06da17a440287bd10ba0e14210841d0976129c3d790752496439c9218063008a06c48fd84d7021a057c10886790b291c4631485d10b961c443d7cfcb22ae1f042f493550f5e3f2c91a805524560f6c3e087b324760db4430844126491c4603183f7076d1c3638887730e191f0601a91568f674d4c2e885cd0f660da41b7922b2486180c92784110a8210bc92547b38bd24d6c915860322ae493c2199075008e08a440387c110f61a5c7e583e10ba217349a984110a6617a42e987ff10021ecc3da88b7118618cc31c85c30b8a18343079235235a018c01680cb085e492c2a09243090e4dc635e8674a6b74d4c7e583db26e24d6a9b9c14526df21fc47b87dea6bf01140d880b0a6b717a42e885cd070a12dc253935b08214d4e7e585e90046024483a803126de48ac1b483db26e60e149af935324954dce7e5809120ea00c49b8c5e910ba1ef4402822922ad4dbe04890750c064db6219924ea6a317442e79350a6bf10dc20e935ea6d709ac83a53538ba2173c2539352a6d31d0c25c86c4844f085c113422d842e00ec11651fb819620143de885d0ffa1ebc43983690bd2038407191fb24861a942538485070a12fc2e885cb07760f041db9234a6cf236446153658e8a1b129b1c6970c654d8642e87bd100a08a29afd23b012241d29aec42b24554d6e925854124851ee63dc88d30d894d662f48228a6af1b9c09682d8a6ab1ff41145353a4864d462a0849890d721ac47287fca69f178c2e78390a69b12ac06980faa69717ec11653498dce04b426e534783fe075c2d587f311ee22829a2c8030fb3231c3ec53438e6e19dc35f869d0bcd4d06023838ca67f04543658147267b1bec99dc7e51152238246dc35502261b3416286fb105e23dc46d53398e4e154a2ddc5a10b754cde37e93358e021e32999c3750cd2026c20748d18bda1f143e387b30f7a234445e86c30b8a18d21c7c37107d60e3a995c5c30c654bc606f80dd03e92026995880887170dc41c5475b8342069c05681f501ba4bc23acc7590ee21d6a978c21f016200b40d081a725e14cc609082f302ad113e2d3844e90271f044094867913e219a997c37107214cb63d78860a657239445a532984d6465a40ac8e510294c9e186833490ef1ee443b4007800e0004992c60d07394c8e3d988b690531ee441448638f66218a990c371071d202e40588e710494c7e473880aa63b43048a782a522bd4c6e818860120794c664728808904f209c40bc8d9102d4c5e30786348f9f232c3e75315824e04ac0165313825204940165311823e0474016530f8e4e05d42a941d383a6072c38d83150e924c3641d88f711d10d8e1a88362a617024c12d530989fa13ec2728b66a60f076c0f181bca60b04840af530382e205d42085301a602490421c9226a603109c2109230a5ff10e492c52fd83ba07940de52fb87820f6c1eb8ff08453085c11452f98ef21dc412a8324a5ef32fc2368ab6a5eb1194234845515854bce02d92f180be07d2977c047072112b624f84ad222d4bb697692ef006200d480652efa5da3dd401d8f5aa5db00cc01c803f1eb94bae97590b3086e4b8a975c439086a42ba974c20b06c1) (ReplayFast.packedGroup 6 0x1dec3ab546984b609baa33c6df0f195196396832328c71ab43c654618c6a517e99187fea8bb199c12d545b8e620c92a2cc7270b061d5aa2bc1650656066aa19c3312865515638d8314820b0d8c3a488d3109503fe08280ff0059514e28b937aa8631e9ca185451808e0e2aa27c80710bd51360f58156a8971c841fd853ea89308442db5447a6260b6aa22c7330aad510e2ca8554a883048416c543f808a02c2479c7490fe31fc4479543d82da14faa1dc1dd03d60562a1cc12105b550de3018388a86b04540a354338f2e0d8aa18c20f0b1216e23f0c7e1028550be0ba8554a85b18941db542b82ce15b438c853ea85305fc3998554a8370e8422653f781e606629e1c1fd277b1e841b153ad8f460d8a466c85311994e9610885210b751f863f487e0a73f1f944285395829607d29c8c1670e3211f429e53878d1209fa9bac87710b54da638c853c9147234c45147f790ba1fda9a5c7bb0fed4d1e0eb88b0a68717e4a0d533f87ce137a992c3a109bd4ba633c93428eb701143ad49018bf24d5247fc599268d071636581c48d4f086435348fd879e4f0a3e0c0350f8123ee27b933e91f300cc9c348f78f364e5246dc2e511b523d62f9936891db17ec9b248eb8b364fda473c4272749239601b93ac87230dd41c848df86ae4ef246cc3512721232e10b939e91530dac992489f807e4d2a115c2170455226e1ba937490c301044304285843a0a12112c21704490d961a8836484fb0d5c13e42538436094a128c21b04a110061b6840087330dac1cc439f86d60e7a162c355058908de10c8236846b086411a427f86ae09fa13cc35704f10b1e1aa82c685030d5c140427b86ae09ea127c21b049d0a3610e828c851708741454287843a0a1a42ac35125d10d861a8836086bf0d441af448586de12121cdc36b07350e761b5839c89070dbc241448986de122229dc59b0a7514fe2cd853e8a73166c29c47f390aa1fca429c85510a5208642a882083af22a40eb47ef91521fba423c8a911351f4645487d08fcb22a43f2400f908e003a422c8471089201e42388068f93211c3e4482d908e20b23ddc89f0f75223e44f888e90e3227c43847cd913e1f3243cc89f10f1232646588c8903b232c40e487d91be21f2441c8df1105036e47680da91a723b4475489591da225241ec8ed107922b647b88ac8f7f23dc3df489391ee224a43fc8f710fd20ee47b883a905f23dc41748c7918e234a446c8c71119210e46388429073231c41c47cb91b21f2a345c8e70d15222e473888a906f239c41b47fb91ca1fea3d6c8e50f5921ce47288728edf23f43b748c592021dba459c8f90edd22c647f876e915f23ec3b748ad91ea1dba345c8c50d15172645785c8915722b42e447fb915617223fcc8b30b911fde45885c883af1fe40eb47f38ff6075a3e9c7f703ad1efe3f981d681b71f4c06d400f8f7e003a3ddc7bb001d1ede3db800e8f631ec400747ad8f5a003a2d5c049265d0c4e1a98312862b0d4c18a453d8b3614f2263c59d098d13162ce84c489931674264448786de121a259c5990b5512b625984aca8230dc4a08540f8b46503aa03c20b280d4fd61ac93f4a673168c99c53d58b424f52977c37125dd4e9e2d293a6a7b708849ed53c786b24f1a9e8c37727a122de3d188b6a747195c9d1537f86ea4dfa9c0c37527014e163599384a6b70dd49ad54278bee08b29bbc37526ed1f161b587c4a84b011c9a741c186e207029a0c37126810e3e300838ea61f161c98744538b4e114aa11c37525dd153e2d1854e87130dc41c4441386ea104a206c3750819102e1ba840a889b169c226444b8b4e112a228c5a708a10b5e1ad82d685b70d6c16d42dd86b60b72249c37709250c9e1ac832686430d64190431f86b20c7a11fc21f047d4c2e110930a89370ddc24d449586ee12521dbc373076d13862d284e089bf169426f44dd8b4a137216ac35b05a90b661ad82d8853b088c14e425b8442096a1dcc37307710ed61b983b487630dcc1d843b386e60eca207c375081d10461ba841089330ddc24c44d98b4a136226dc5a509b516de2d085b68aaf168c2ab45538b46154a2a8c5a30aa115562d18554a6070dd498145b58b4216d22d9c5a10b6516e62d085b8a81b0dcca06540985f650229e6c37727994d262d29348a6af0d6c9ab5421828a22943f1c8df0fc51fd63fa81d6a83f01041c2541da73a0e12442c8a9110920c646f8830a8371b0ca0cc385282f217446a541581a24f92a09c7db11a9188e311861b0e1150463018390a81f05f499c540d80c618941dc540b84461ca4391829c870b0da41c2540986b61b7409082d8a80f16643d185aaa5f305ec97c5403a806501625084b5096243faa01d4030956129c8805403a22a12ec94c449786ee125aa00d401237e12ec86a5401896a12c486850d3a802434c25d91bca80312ac25390d0a7ff07f419593fd82ca06629fdc4ab25354fe625d84ab253907163cd859d27ee11f4449889511ee23b44508881272a071426347f190aa1fc29eec20b27b94fde0b6872108fa14f29fac72906414fce2d285a10a4d4fc628184fb09d22d8a9f7c35b02420b529f6c8a511bb237c46e53eb8b3207fc2b985aaa7d331cc63e847d19054f9e9f393e90322064c7ad53e99f0e06347b753e79efa3d8c0c78fdaa7cb0da402080f9273a0e1224bc6b3092d)) (q (ReplayFast.packedGroup 6 0x396c6ff803f25de36346a6838907760f947278e3d80aa34be063807298730f941c44309aaae37fc01f8beb0ffa201440188230fb6231c07d80f918720c240fe95430d8a1b0c198879705ce391c1b08e43109a0a7c4188e3f29c20a22626c32b0662313261ccdff007e555c5f588050fb603e42f485fd0be2392473083891a9a0fac09d8e5a97d7543c6ff430986122facaac4309aa8234bc72486031b1a37fca8f8e610be20c2401f8229100a1f1caab8217187238f41c4807f1a9a54e409d8e5b07ca393c1b580550f75550673184331b1954de37984b50d8534be6c68d2f0872398a697cbeb2a6d30e61ac865f2822004c12d4beb865237fca8f8e610be20c2401f82291006231c40287db01e2550c15695551cae4d34255818d11da20866c6826b1cc50c266ff951f1cc217c46e7956105be0a941508e471c7e0bf41138803108655943798821060e0c2471e482186b20d6c6028b1f0666538408981f9106a1f940a243099b9e5584a8f8e612aca1bc43768dff0be2089c4009367054238fc1528e471a5e1e043bc834f049209847318753187255043a28beb0612208433a55659bfe547c73085f1044e200c4638dcf2ac20bfcaa182a11c7e0a947238359186e1afc183832f0e8a38f45cf8e630cbe0994085941104b63634724809b0842394aab1c803118e1afaab0c2472a3f37fc2fd951eaab70fac1c4555984ce391aaa1c6a52a8638faaabc0d301a2395caaa8e3eaa3f37fca8f803f0452200c46388050fb61ff441195572ab238fc06886a505125584aad86c4aac312d425d8e5b1c92557e1f5955d8c020e22aadcdff007e18a436180f90f22236c09d8d4caab337fca8f803f0452200c46388050fb61ff4439862906b20d6c14f95432aaa391c72b934d0956232c06986c50d8612143a0832f09ee236c60255579bfe547c0788e430556555472b88cb02723532aaac35906b6554e07686b30539554632e867aaa9f099c157554d8c020fac9a0554b8c024bbaaa1c35906b61a74351829d01da395aa8fcdcf2a3e550c1338d8caa87373caa595431cc5552e134951f9bfe0d641ad8e472a9638fc15080e11c860a742fd869d2a9a547c1148803118e553caa886c2aa3f547c6ff554d86b20d6c070829d0d66395c25384a12a9955461ac835b0d7a30c4606832f05ca2e640838b2eaa9f0d641ad80e1053a1acc72b869d1bfe17ec1508e430d7e1b1437b84a72a9b396c724838f80920e3aaa0c6512a8238f261cce631c8e1e041ac87790ea61d1461c4827a6ce19d2001c003000a094c413828aaa8710e472486012a85552e1419549848a0aa2aa3cc8d05ca3042410c68504f62084462554581f2504c3615543887216ac724554186b2192c327825b0136394aa9fc3070ca24ed23e5c7cb100154f622783b8aa771a5c31c55398776031c03c553784d2391aa9ac0f9268a08aaa99c3cf0c1a01541cf5531807e54be07c952da68a08a2a95c3c10c1a4edaa94c4cb2791549e26583e92a4b18641db55238d520364242552183da077c0af551f806a3532a8ec2290d86546e4638802a9df13dca77551986a61c6c456482f905e2122a8bd3bd10a62312a8ac48f09c1544e23e83fb0ac64b12a31c6b128c5544638d8748aa1f00fc112550d815207ec0cd550b83ba113aa84c12302b1541e36581150991541601a85fb2a0701d4a80c7b5045153fe0bf87330aa553f63d4870aa9f71ea4a7a54f982ca1c6c18954f786864eeaa7ac20f0b6d53ce36a811b058953c62bc819aa9df045436584c6a9db20c441f54eb8b0223caa74c8070ff1539e14182ac91e70cbc47954e5a62600b414882d8a9c70a5419154e185ca537e08986cd0589535e37986f724a94ec627b850319dd4ebe9d78b73168613cc5b153afa75e4ec468954cfa99e2d7427c8b46a9ab5354a6b54dd8322064c80f54d58a0e5352a6dc12d09c153662af8b06a9af535c6598509167d535e27784f1168d535628284ed16cd03ae21188e7252610e496940e781d6039c0fa54d3a59e42cc21092a4a5d74bac95054d18a0e13f465454cf8a0a13ec59e54cd8aea15dc2b78bc6a99705cc19e81b6a9931e5c38c85690209531e1ac817303e953162c285b8a98705cc19254c180de51b2a44d489200552fea5f8d2315da118467454bfa97e11dc2318ce4a97f2ba422f8ac6a933046ca4c54bd88ee3302a5dc83d109551ae1a2946aa75b082c9d654b98e4250f2a5bc45708da119455654b3a9662ba42358aeca96b05cc9e354b388da11bc69154b1841e4ee2a57c20727261e8440c884906c952b608d86d503ae20d416154ab80a608daa54c06f028d529e38c8748a92b52540cc54a58ef61b8437393c90aa5528e09282d4a94304b426f549f8246137aa4ec37706ea1542a4dc1730375526636a82c2a92f1dc43ba855503ca113aa4ac7ef108123ce0b2871b11e6066aa49c0530c1e4d2aa48c35310761efc189810f05060b62a47c1670a7952360f28554a9174c8c4555489818e42baa43c4fd280d52160239410a9071cc412b8324a8cb0d64a325481a1e612ec92e547f8fc621341b2547d874a1132a3dc1750b0a06f2a3cc5130925065e0798196a8ef211c29f54758b9a4d6aa39c363033651c63f78850a89f513c1c2545582ca5152a37c16f02e200b2a2ac32f28a951b60898146a8d705cc9dd47578ee6) (q (ReplayFast.packedGroup 6 0x55ee14e9579802a008c0585573844e35646cc957304d63b9aab9c0070c1e0f843ff932326c55056403822aa7071ff440287ff265a1f1c9918e6f87c239ba748c0551d214d861e78de0a677183434b933a9a5f20143e38d2ea6770f1c3194e7380e64efc3194d658ca2193c7398d651e313d2618380029df736446b28da49d3718343194e6f80aa18347374d418f6a543a184c03f2ace3502003c3090486001a702c0431c09397e60582e518c11fde2ee825a8ce301fc0408e691aca3b1a1cfc037070a4e0c0394007873e001c33885f10bde3842338cee10bfa38c2003c39f061219c400387f71dc23a6c72f4ef390621f4a74dc2410611397e0218e5f1dfe08a4402885d1aea0f0c1c284a71e5a5554716c2690551376e17f87089aa7175433d47f786120e7c00387f706d2010c11487fd100a1ffc996885d2646354c47284bb096e129c12083db1cbe0d6c71686070c1a08fc6ed8efb1de60044026801d2a0a555409882a903660432716c3db276e18cc37a8e9b00aa38b26a9cd53000d3bb61a4867a9aa7397c6af8d53048235523fbc39f0fee3a3411447f78ffe4c8c1848e5f073e3b0430687f72ae618d2754c2af1c460aa23fbc7f706113a46220839c9d1b00d46ac4e2d88b20e72711c35906b6385e070829c9c13118c1ce48bda6760512003c6711c2238c40038e5f1c2e22f41208e089b931d1c36248bd8dea54aa003ce5f1c2e38c41e088b5117a4cb442e8dc91c5a12dc1c2803d000e10746c3843f1c3a19749bb4e05806e351a6e4ce5f1c2e38c41e088bd10ba3a346e488b51cbe385c1e0860d06d238144728d469c0b4cb41b484a71c465554702821d0d4a1fec72f8e1706b63a4411f85d727924f4425f854107320ff470e4e918c96013400d839d087e0ff42078e1c9d1b010425d83849d031de43c387089ccf12eca0a4d538086354c1144de180aa01d26aac6f51aa9373e01f81392a0519c672f86711d823b84708860d1ab20f3c01a82290ffe4c8c31a87f78dea090474a46719cbe19c47768ea9085638dc3fb8d7a9aa71ffc991952a8fef010c1e0860d0d4a08741b480551bc2399c99687fb070a0e7425b84a7087e0ff47a78f331e3e15046e746719cbe19c477f8e311d1a010caaa8f2d094e3d22338c3691cbe1fdc70b8e811e0a085c02195551de61a8c25382290ffa2014401885d118e239436293610ce21fea3fbc3c11d2255543fb8e371e66010c2538dfe8fef55541e0860d06d20d641ad95791c461a8c2538d53047e17542eb829d0046038412d8dc91c06010410d86510fee0e126a9c3c106d20d641ad804d0036007414e8d470bba239412d88571c06086c6a955798086085c1e0860d06d208a448088050ffe217499183852a5618cc35c866f8cde1feaabbc055027201d2abace371e6637e4021822b0952513a748ce7b08563a42ab9c3cf1ab13d26114880510ba0ef41c24ea99c623d546ba8ea9087236f2754cea9083e3c62754ce5f1dfe0f0c02a804306b63aa411480110ffa08fc99695729d53024472f8eff07860154021824104523aa440287c700ea04e421a80b11be606c47a455738baa181c9bb843f073955be72987f8a6c3397c3068d5e9ddb10ac7824e6f915201cc23186329ccf00d49b04de1806a1ff41154d6586b23546334809b04b50e7e1848e5f06b20d6c6b285cb0bd217342e786010c0608fc026801b003a096c14e8d512ade0eec1ac835b053a096c7378e811c0a3a347338e9106d6183410b80350ca208a43fe932d0ff60e7c3518de09ceb08a474284849cdf1e2c0f88eed1cde3d54228840f08323c62737c36b0d4a08741dd835904b61834ab9932d0ff6354c4548e75087e193c2078e6eaae70eec3fe88b50c6655c434b8e36aae300d41154d538c1a0dac6a94eed8f1607c47828451081e1064776556f861235941ad85cb047e00441c54d53a65a1fec45486570ca210fc2078f1e9aa335ec6af8d751a8e35446a9865106d6183410b86a50ff61ff4113548ba91618d2ab6d45f0c6555ae32887faaad300449905567806a00cc6e4556580224cba6b2cd65061155860688e872ab3504c47c4e878bda3a1aaabc87710c951862f894610455550e3dc8802aa8317b437988fcaa73167c05e81d6aa6b218c3d8551f94820b8c52254b781a254d2743c6a52a6d02963fe88050f5a1f6c05280fa9d0b21e44024de1897e4f147434d659cbe0d643c581f106b6114499783890022004c00a802f0092011c11f85d50bae18fc12d840f053a52dc20d8de11dda39bc6b28e1d1d0a0dac10d807f00aa0344731950ea96f36f46c08d9f1b26369469d8d871b220dac10e80d100aa02241158e638f762012730d4b725ea326422d8ab49cbf0d6c72dc62500c608fa724c03f027254d26e7c35b081610342ea8d8d803608fa410c65d26b50c261848dcf1b1a397c4108e49009210bca088e629caf006c0584e53900e08a26c6cd8d1c922086216842b104136361848dcf0f1607c43bc8787009216aca088e3f0b9a0e2c7318e610d2e10cc20c8d8d1ca64ddc9ad84510a820f9472b8e5b0e0e12843798d029c9f201c1134e47a8e20662721c14100e938fe30085aa9bff513c1144beb8c1a0e62184c309097639245f586031cc6173425c8e5f0956395c21984191b1a394c6a6c54126b52fae18484bb1c922fac40287c7096a) (ReplayFast.packedGroup 6 0x23bc478883103ae074c02b86f505893a4635180d310ce21e42428487097e14cc1db84112306462c416c60d079e3a42415c6a301a620ac41187db10f2233c47c86c30dd61f5a409cedb031a23543ed934c814b172c2f480a50d46034c41688cf11aa21cc3ed8485269a03e425f818d102604e41db83cf22a20a7c8b0482d8b9617a405286a30b9a54dc36186eb0fae21ec3ee934d07c2204e0548aae8faf1a8c0698485090e12fc29983b70822204c296813101f21f5c3d9843326c2460a409d197084e4612052c0d306de085c05242c98d46034c41682c904521ff4402880310e61f6c4638485090e23e49a680f90d8a1b0c25f8533030604c439b856d0dd6164c29690ae859340fc16486a311ae1b0c76d86f5205e0a7c81642c9a07e1a8c06987dd102623e49a680f92072060c0988139205a0b2414e829f205e3b6c0c888cf207621cc2428487097e14cc29485930b5a1ca43a942c985620b2481393638c1e52aa98dc8130ff120b635180d3105a03e43ea87d70fb221cc3d98803090a08ac25f83b726c240ca416c6a3027620b4859903920c656f411495a5100a200c29987db118e4d3436288f503061cdc2c990ae905b04dc09c813302620f8435180d305560ab417f82f1065214b46548c59182a12fc37886ed06c21214426885110f621cc41887ef0fba20b440388cf05864d34145822b0d8a515c3a1903e9ceb18341e7863493bb0f849b140a5814a08a21ffc673194d029640287db01f202940338069155d003e2e685cb005e004c0088e8513ba034c2f4802f0d46003c9729195042e56f444f8487100a200c29987db118e4d3436288f503061cdc2c992e0801f17342f485cb005e004c00883ff233a402c85c95bd0d46034c01780130022121424384bf0a660edc20892c125aa0154040800e87ff1a8c06985cd0bd2172c219931b1ee239d400795bd090e14cc20883ff214539d6069805521320edc25f8e74ab7b394c43d400f842e1a8c069836f0f5a003c3ea88cf10f656de07c86c3090a04c4adb55bb8d46034c10b88cb113e04c43fe880310e6231c24286c32b6f12fc375852c9d0b4494219902293bb27741db84bf01a656dc09d8e84ab6f034c351848510f61f7407c49dd93ba46047f9813b1195277606984c113ba0f34742cf9d0d46085c2428e85113d277626084e308f6277465084db02462cf409d900b1f3a3dc421395b7100a227aadbc4c109b2136c3c181eb024656dc2078b3d222256e609d8ff8ab6f21e4433843f08a60e6c1cc8411001617142998488ab6b1dec3b98752a9b71b9ca6d55a1807600d47b24d9184aa05ec18f482981b20a2c6c882288007000c2e082270ffa205441195a080070a1c001882910060892ad9c229046e56c698f87feab5b15049e855a1850e0a142e3800d04a52f9e463828b10c20cbc3624263ab42098c5f355ab8bf61a9411482891b23208c3fe4be784ce3662131d5a111f6099c6c080851b262f9c6c88efb04c6568a5f3c0d10bfa010c1b48329000e086425d86a52b56183ca5b82290ffa201440188230ff61f6c463828b01f61b1412681f90b0256b45f355afa8661efc424547383fa51caad6c28905160acc187819b28e22362ad5c5fd0086001c11486a501a21ff4402880310461f6c42e88c705120a2c43080f9070a1b1436182b3057a0c3c0fc850b0b021e440cd86fb11ba1faaa96d52d01f5569606c95a4ab5317f4ad3c043045156963548486ab47107c6e155a1810a0ab2acfc2b305d9567609d8074ab370034145559987b601d2acbc85311c55656145882d0ff1564e3ce836480af08640418057001d564613382a8ab17032c14453659026217a750c4cb076d30c61978c30810b021447dcd8711f638426aac7ad0fa923ee215826b1c6d02162fd88fb1d423554ac58d812aaa36ac25480d31a5a010c3518229010a201440187db118e4d92ac5d5552b16564479684a901a634dc0218229010a20143ed80f9027235d2ac8c2452a9d563e1a382aeab1b175c2e78648ab1709ac2158df8a6cb03e4361835b05ca0b9c60648fb9d4236649b28dd4810b08a435184ab01a60dbc0038219069e1ff4402880310e61f6c4638485090e4d3407c86c30d8a13dc36581150e3215b40b381f90f221bec47d88e100a6211c0eb87ad010a14faac3c053027201c29b2c26b1dce4d941338eaea6cb00fcaaa8ecd0452200c4638edb89561a8c9b24ea19aaa555471180e10bae1a742e782a31d423b846cc8ecd044e200c4638eaf008a1e043bc826b1dce1d4c4768745094a128435f8edb1daa1bac0d88649021a14842ca557d865a1afaab9c6510ce93a860218ea11d67394c46b4ea18086388c2e7869d0bae55547508dbd1b56129c36182290dd6201442e958707093a861518e230d3a555475086c3094e1afc75987452af93a86375804306b60a8471185cf0bae55540038229100a1f1c42e95892b0e0e14750957300a601cc03a82e505ce11bc6085589ab02001aac3c3bb0c9155d60298074aae7129c6b44ea1854255542538ea09aab5554003860f2ae6010caba8e230d3a0a84115880510061ffc3e388c72646355402983db2b0b01ccac1c46f0c6535566b48d55094e1b0aabfc6f50d8555d6ab995552afe36041e9842b04d655d2ac0c22f048d55feab980430456201442e84bb07a60e12abec26b1e65)))) (q (q (ReplayFast.packedGroup 6 0x388411483911ace1ffc9918f311e6f17ac4ee4e93807600c46a540819e4602041b695bf1e6e0e44ab482a11c763a4c10b803b1bee03643fe95c50f5957362d285a700aa014cae4cf09281a3992ae2c2411afe014c73255699d5a56fc79b83910eee16843c285a30e1217b435186f51c7637dc40188c70d7e1b0c39b84a10b1e3d1c08393cea9b3183c31954159d1e5794216841b1d95504e01d9414a7e7183c3068e019c02503470d4f5984161e8c1b288c3280d3d362d081e103d2168caf143b3aad20eca747cdf11bca07840f4809f2bae06dca6c84271bf937c67478df09dcb1ddc2d085a50f0a4fcc77285289d1f10c47474f4182a64f3a798c5a50b4e183c3068e55281a3bc278ec5a50b4e183c3068e4d281a3b1272ec5a50b4e3974a068ef89d1f3c5c78e95e51d1d3c762138f529dcb054c3844e8f88423b7a6f8cdf1084a37926fbc5f1045935e66fb85a10b4a35e46794df78b4216949d84dc180b2184c1ce43918b4216942d183911dca57142fc95cd1e3a3d6420e84211e9a3704ae9858d0b16060c0d887371bee01043bf8f3106ee4e149e68e8f0d3a504a3bfc6a32b924d321c8c3912bbe37021c8cf031e9a0e443bf87770b42169ca428f590ea21d0c6808cd108be3412781c047282257a26bcc4f119fd14d62d285a3092a4f3400e85d727150e462d285a30a6a37dc2558f31279a1254af085cf284a00547ac83911b82109c78e45358a6a04c42d085a52b7e3cc425284a11e9a3d04af285292bd20f946e08f031af2031caf584412ba23c72af5c5a50b46169c55f847d15814fb6102879b09664fb437d53b18a124ec2ae9c4bb094e574c6fb55e98efe1ddc2d085a30b1616340da8752abb311845684535abb23c7420c8534abcf00d4a808de08f731ee442d4535abbe37047ac85a50b4614d47988377270a56fc24a93cd1d1e37dc00a869d0b9e504c7a695d91e3a4cbc20e8ee4a82716842d194852bc2162c2c68ee50e6e060c2fc86c52826218229ad5df1b823d642d085a30d4614d47a694850b1616347728737030606c42fc84a71bee0104ae480fc8a6b576478e8535094a16842d185a719ee332c2308accabcb180c2d555e38b1a53640db55e18b4a168c25d84ab1dca3cc4a0880150929577eaec841b1e3957762d285a30b4e103420580230bba126aaecc5a30b4e57649c08dc0abb7026c3348412abb35764a9b8f58abb310e4ae88ee4abaf16842d1858cabab031c2208a48aba756fc79855d18b46169c206840b0026573e2e6932eab9b571420f8f1c817711ac5a840b9817202ec3d655a58b4a168cad255cb8b4a168c2d383b10766175400d8412ab93504c3624b7585b20b6c1498b6f8476179a57fcaff16ea2dac2bc8b6e96eb15842b68b74ab8f1dfc3bb85ab0366180c3a9488b91162162ae2c5a30b4e4e04a9b8dc108723d62ae1d50100f157067a083e11ae556fe2d285a32b77038c24a4be78d4a03441c2885710be216c41187dd17cd56961bb93849b1f368ca068d8eaa6f168c2d394f58cba102aa6cc5a10b461d3c2c5542d8f4e1624a7a53c78e6605fc192535986620cbc58f41058f2e1c64082501980c650b2801c33f278d2bfe57f94d916013dee17b82da9ef317b4a9b48798fb621e407c84f70909227e10b889e9d231bcc2864e85831a4d3271ac7270a9d360637185e691eb1974207489f900e227a06bc6690821015e2f5933b28be08a2007c047009200bc009801106f2180c1c38601001e12ac02b40a585fe14c202bc0571d0901f61b780d700fa1eb202bc0571f1210cc7ad40578b9a17a42e58057083610cc05248ef8b1605d42ca48d58b161654415c1750aad0ff629886db0a51029686691130d4608a4208840f0ffa2014299843f265a21cc3e381d3221a0edc25f848907c2031c005807280af17342f485cb204a40342509359094a407c3fe88050ffe408499687c72646015c737901880af21cc3518d851b020ed41db84bf09a6106480d84110a92111429981f5091216bc1f08697001618e403a86eb026214c2007c5cd0b9600bc0098011001e015c05283fd204a403435193590ffa4cb4439882b0832406a415c411081e14cc21f848303a612fc1db90188faf183c029823487fb17342f485cb06de10cc86686a3042e1f5c88693550c1a4cb43fd81d307fa10fc20791128faf1a8c1db84bf0452106c3fe911310e610442998482814b17342f48f891eea3d6c35194270ffa200c43988c70d8623b437a8f7d1ef60a7c7bc95a50a6610442138f8080af17342f485cb005e0054009801100ae02942e4cf5d059310cc7cf40a58d46034c1b78217014a3dcc1648485090e12fc29983b708223d9c7b4860d0c9e14d42e48f6f118e1f64362934d0ddb1cdc0c18592814b0294164d41510f5029605286a301a6121c299841108363fea052c6a301a656eca1387fd100a200c43987db118e121c9a686c52a6e23d429981830e6e164c80140578d46034c2e785cd0bd2172c16480a500ae08a43fe8805100621cc3ed88c7090a121c47c934d01f21b1436184bf0a66060c0c781310e6e1bac29684110b264b8c21392ca80af17342f485cb0866015a0e9c60d079e01541ce40578d46034c1b78e391c6a452c415828905163a4446a86c52a6e1b0c3c8871b0dd61bb43eb887b0fba4d3407c818d031206140c781330e92) (ReplayFast.packedGroup 6 0xf548ba560fac1e2ddc68184fd1a45586659c8c8909fa31d2193c17f064d4cf6366933d29812026404863295cf2b1422b8ae6ac2f31b42308c86ac2b080cb09c3612c23565c37d560fac1e2dc427d8b5aac1f14242818cfca5f7401497d8fe6ac1b018426983b6a99f5344a67560b8d9a044c9a35609a29e58247c6543589ee50d2b04c3c322a1581e0198f90a6e74dcc26448c3879e0f6c9464855a80e230c42a5605a77e01cab01c6cd0df5580683f841f20f957feaff9171084e40c2affc439083e40d2afec42b086640c2afdc42121095736ae68072abf31a94068828aabef0344732475b843e1d6a038c03500e14e163cb93848eff12ac3bf48298d5220a2a56c59d295957be36f95eeaaff17b4abf55f58076015aaebc5ef2bad204e2f98812a9e307fca7854c1840253020e2c4ef038955b625895f4a7e31854ab65309a7e24c22742c0391d094cee2f5933aaa730d5ca9c54d18a125342a25c16d28954e462b3939091ef166447b552f825254ba7bdc1211ef5568602195a0aa2b1b7ca8a54f9865e53e2a62c20f298950ce0fe9432a8f7083ca3d54538422514a472c36911c921563d18854a61f168c9874e6d895639b2afac5f907b20e12af9c541082157be2f285e3262a00b41d484dea90f156ca4354a18dce5282af4c6150c2e1e32aefc6012681576636682c2aba705d42a952b7841e16d27ffcfff07c20f1c7f74fffa56e0f247ff5577aaee0f541e49288aaef3fc41de8fe6aadb19642ff85e6aad701740fa553b88ca11a42338ae6aa5f08e416d4ff3aa0254bc7f983c71fd554bea97950187aa5402a97cff31fc154b61e49180aa030f841e4928a9fe70f4c1de8ff2a9930a8414f81ba80e354040384957840605124aac95512ae179a518c1fd040e080c51e4a1d943a13c45185309a6122dcc98484eb1a2552de334809b0b0e1042a53c68d0bcd51de2dc81d903ba15543be844ea8af02642a48410a7171e9438353858ad21c64a5394c911e2070ca3b4f0983fa515a778c2e305c22dca736c03f0efd399635282889cab54dc2198f529ca34e047894e4d994213c46524e49807e54b271dcccf2bb233f2700c5a50b464f3424a85cf002a4c824eec9dd1c7511062208d8faae2074c6bcc8671009353e01995768a5f1ddc2d085a50f0a14ba4eec0c708821a5c562452fa7a6574a24dc49b0b4a169c700449b8c52126c6f2852f2b7e3962297c629093602046c78d4f006a17c410b862b06de1a8c297956f0c9655ac7368ef08a5f126c31480811b1e16942d3940d04d61a8c1b78629093602046c785f1042e18ac73289dd0ff622d429749dd8c96193cab58e548a5f353c2f8862b13ba399224dcd4f006a14bc24d84ab1cb1126e24d85a50b460ddc9c28495279a35e400e85d72b564e2c158823f1ca114be24d94b71cba353c724852f0482391224dc0d301a2126c72c86b31af114be72883731a9e00d42f882290ffe4c8c40188c7100a21742d085a52a5e04c472683bb0a5e1bac78486c29c9b18ac2d085a5070a18d472686eb07ca14baa5bcd4f006a17c409d84b5296e35e4ad28e5901a654baa0ad56d0451126e2d285a30196034c24d8e589e1316942d186a30d4a39649c28d789cdb195c3278e6d04ca3c2278ec03f0451390625586c29af316942d38e408c57183430786071af239743158f1d27e639441209414a7e716942d383e5076118ae31584bb0c5601042de83d3070a217c403822927e53a0e020838510ae208c068828929c24f92315c60d0c1e16f43148de527e656fc0218e59094e37fc2de85c50c5654726bccd790de6138c3c286290eee1c1c741941505fa2d726bcc78509c618a43bb87071af23a0e306860f0c52128425a8e831cb15056306860f282a3974a9d8e590942183c3068e450c52505472e86f90f0a1ddc38795deabc706c42c655df83de07846bc815f16b9575e02183d71bfd54ee314953b1d0756fc6f24e419d065034720553b83de0784a0a80f102b618343078e5d1c8a04f43c286290eee1c3c37c85a116e616945b384e516b939662d285a71cb2503477b54158c1e18347228d4f2bc656942de86070c521bd4af780811bca363c9f995d7006a04c477282292a76201440194150f8e231ca4295df2bd23c74af8c4a71ded57be3bb87850c521c24af6c5a10b4a03c49e9852aabd716842d28528abd316f42e2957eabc707bc3c282d90c1e18342de860727e6575c0988d4f006a08a440287c72bbe39441f080752bc3013411f55df8b4a169c1d8938b0776013403a4d4f8b4a169c6b1940d1a9d54ee1dd85bd04521ffc991953aabaf18a43bb85a10b4a1e14ae9c7090a5539162d285a71d3a50347225595842e56543fd800526a9363e2d285a71b1d573698c87c2ab97010c6ff53f38b4a169c9f955c98f9221a2ae2c4151e2d37f601a80532a0537960408d852b8a37f46f294851bb137962d18821082a3792ae2c0811b0a168c2d3841927023792ab5c5a30b4e024420955698b46169c9c04d2f843617acab54081810254dc6974e9394ce298422f8a689a5f10cc69748fd806223f2697ce3b01020e4474984331a5d50562d285a70c1e1834ae44d2fa82a00ec6bf95cd1a5e08aaa0ac3bb2b960f1c7844f3180a61f02749d53701013a3e2208dc09be3208c14340819be23a3ca0a8081084e3a4c1c880810bd6)) (q (ReplayFast.packedGroup 6 0x2cd24a5c94b05ce2532ba0c0e1021947961ea91e4ad9313ec59755d798be1194643469b8f421a6a5aeccf309e22d72a83c60f28c12f363d0869b119a4ef25c4d6c916b12dd6178962f16e92dbe178962f025a590cb468b6e970f12c4aeb4afd971252645e64af390622e1c5798afd023657625c3c83111065974a838b86a4d749ac214841724b149ae935841524bd5cfe1b9837107e531461b9837107dd2c06b75820303fa2c025c8cc51065a0cc45c84c5198a20cac5eb573d8e3605943f8c7f10e915cee5c482e1160959be14e82ac98af2f641958c5298533bc46144c0996520b8460449b5936a258a5cacc57065a0cc45ca4c5797ba0cac62b5649acde0aba616cb7b05c230b2473c61d2c911e26b988aaa88471e2c3c4866304b65bfc04981f481d7108c07588e7087610dc94b573980b208da9fbc57f27ed5cc6b988a5d065e2a32a2ac6732a214c369869454ae6f0e842705219a42a488c20f9218ae6b207441957338b0215ac2be8cfaae630cb41988a5aae5f116c671572d8a2e056ab95c20303f22972b94c6590cf55c9e19d83248503092414057258cf2179ab91c0ed09315c862c18750ae3f041c625571d81e20aaab37c33b2cdd5c6e1a39719820e0abab8bc77d0f060cecb63c28f2d8e0c8ab1cd6390b75547e36682e32c252a26544951f05ce0b9453f4a89955229541708a88ae2b07642dc5713875a0192b88c20f0b755c3e3398a56ae1b1b2c54254d18262533ca68850b0a063292b85c017004a02c2b84c3a500c9395e0088e56ae0f076c16d5705868e040c0db567f8efa1e0cb3f56d383f20d54b694b1395ee0b8c57949db963e0b8c589494b929a0b8c4a549b593b60b844da570386760a3c6c8570185260aa2b7fc0972dc15bf62988710adf71e741b04c8b973630cc1978c8aadf3038c0864b8d865a2e32b14d6292df65be45b856fb8a1213dc68856f989de2d92b7bc4cb07e15bd61d0852aade7108488356f18f361e7464356138f3a584ab34c0550f81585658d82e3166d551eb349546a5771e74b0a47bd806a1ef411251c980aa014c8e44ff1a5760f841e38ff0a57740141e492baaddf317c66282e716895bb636586cd18495bae10581ff040a2bdab74d52f29c95ab62ce96acadcf5b9c1eb83e31fa55b9e93083d91fb95b9693d925d07b63f62b71c50309ee3282b10cb3d167e13a45a34b6796ce13d4285850119e52d9eb108b5d09ce2d9ab70c66304b55b7e30e83b0adab172cb6a56dd991e2e741978c34a9ab2d0c1738cc0a75f53549d756db966a07e45cd56d98f3a1e8466256d78bfe5a92b6ac5cd0d215b2e3c5877d0f121dd4b6556d382ca52b2b68c08d011607d2b67c0110026030ab66c3f107ee146c1dc549f8a36527ab65d3cb047d21562b98854ad6f4c44b5b802cad9313bc5aa5003851e400cb63c1e305b15346a688cff0a023302b62c3db1ed95b0e011810cad8314242818c70ad7f0b9c284857710a95af617396bca61b4c34a8856bd8a06236247fc56102ce23fab5dc37729fe28aa4ccc88510a122f645e86fa929b25341728998906b576441a88a70fca23dc25c8144ad730bf40ae56b78202055ab44c2f32d115ad624586b4ad674f1c2c656b18bae177434856a78b3e512c39096a6a72307e49c8836091b303cc10183310afe23649c8c84d10a21f8c3f79390ad5f076c26e562dac5a1f4ab56c6cb2a315aae0b9833d2d530a3c191562f843e088c16b5391ac5e051238cc59d27221c64b53c89511655256a7c832f02ca5252b52c6150c915a8e01a87bd2ae1529e34794a6ad430a5c19155fba4de57ec931569f8f161e24978810cad3b0bfca7e569b8c5a5a2ab4cc0450219376e3ba87831bb55a5e26e84d902560ed2b4ac37706e61362b49c22306ee1acc2f356918c8e1c3ab47c04f00e55a3614982d8ad170b8cb0156878daa046c3be8783110620c4b43568985265102a10c4fd040a03cca1093eaad0f131ca4c847b05061ad2b42c0c303e95a0e0ff8a5cad0310ec846566389be598c26c567f8aae078c27047f18fe20662b3ec0d31c9159ee079819cacf3161ca175677851e4d5ab3ac12d05b959ce08d84c6accf1dd43c19666ace30154a9995c9ab9201cab37c29d055559b63ca8571096559aeb358cc50a02340ab35c50b0a06329ab34c2e705c230aab33c51f0e0d599617882aeacc7049c24c5661851e400ab2fc1e305b9597608995d8acb701cc3d8c7b30f6159662aa854f02f24f12b2bc6cb099159560898144aca7160c2aa53b3a81a0fc297dd3b325f55946095823eac9f1834a30560580aa581474d564da5e204bab25c6cd05ca1beaae1c0352b8559261d08690a6034c0483d906d083e41c2b23c17f02ee1262b22c0352ae20f3c02a87bcac8704b416d56418a2a1c3ab1fc03500763dcab1ed0b91ee60f3c84d563ba0164aac1e192c0904f209c400563983b6137ab1bc1db0b7558d696a90b908424aaab19c1fd06622362b18c8951095070e0e190071fea0efc7f641c383864a341e692a483870f0c1ec92bc833f47141e191cc833b06740e1819eac5f07240cc562d90625762b15c0d111f158a66918b7709e23452b13cc5f182e0b845a256259a0631cc1718c22ac4701bc319562189e613fc5aa561fa2f640fc210918aabfb57f4b0ed17b085a40fab0dd61b07be0f447c8561b9f32) (q (ReplayFast.packedGroup 6 0x17a4ae59375006e3522ae5d3951b1217347128d4d082a387a445c88b0a194e56bfa86292ff2181421685e900864dd42e795a92b961ff425884bb265a2fac13598029a6701142cb80b12af20244045808d021a34cc9ca57f5aff2602c2ff97f4b00736b46c18da12a5236cabfad7f5085617a401b93753005602e6bb980b08523d2ac05c5e92ff200dc9ba8f2f0b9e601c9e88df5301312ecc0258078a82105478d58058b3e166c2ce85991946332c6768cf70742144c1f658038852600a9bac4a726e9600e216841530054dd61c293750905600e2e697ff0bfe36fc7a58f1b1a9a3cbabffcf511b8a3c846a68f348907166c2ce86a309055fe6bfc97ff07aa0f4c6bb57ffaff23b8c1f08d5aaff317fcbfc8ee9086610bc20c8d9b1dba5ffc7645801836206d46eb8edb1d615ffe04885cd1a9a3b3cbfd887b100e384c2f497fda71e356abfdc6a30b36167424480d326be375abfcc5ff07aa5fd2bfbc1a92df15fd62158d7cafd3031cbf4488990e62222bf9c65d2be55fc60458091089d2fae2cf859d17d55fbe2d685152f655fb601a8229100a1f1c029807508ea01c2bf5c6a905111be637c83e30c715fa60188072ac5b14742484df18e8a17cc33a40038566089400187fd0b8e37c2066c0cf019a0344b1657e79aa2113abf2c35b0dba1e3299ec50b2679035e04d80d6afbf018cbef57e3842216d2bf0c6db0e114bce979823eaa87550c11457df8c4a0ed2beec6e309bd54762fd951c8d571abc355878cafb71b7c3c686af09c15f662529172afaf129c8c75387a6b61cc433483249d4f02f49c34ea59d4e3a940fa57d584221e9c9ab8517269216dc2c19722afa717fc324536f81e613ac0a2936f098d5f460cc87e910960d7abe7c6d90dae179aa60c20705c251fca6057cd8ea65c9633b9724af97490c253922aaf931b7417d94fcaf8f1b2c27b86faaf8b0beca1c57c387424c94be0c1eb08a15efe08a879d06ca21343f1888312ae12aca775657822a13dcb2b57bd8a2652a61d083f4a73f0804a544641a73e5b2231dc63b0c824de229bc68906ae166c42688511092220ca9c88ad0a6e131abddc0250821124636d84de80f312442ab407780f2000403b57b9867a530abdbc6012641104e32e8412adbf0ec4b6f97b58c421e32bd9d5e90c915ec629085b4af5f081c1b153458242055a93ad25b24ea0f6c7eb40f5807e08a49a280f4af5b5e9c22557ab8c321922bd4c4e7141d5e9e1db805d089d5846b088364ab670b84ad957a580920e2abd1c66508155e8617b9440af3f50c42358ae0af3b0d243ac579b8422148c07ec7a90b7503de07e800501ed5e6610b80531cc7398c11252cb86e64b2aa71c09b1aa2538c0164c8b865a2f6a5c8cb9119155e2625d944eac43588491783bd246d39b62fd8e6cab0f00ccac34edb8be63b6a409c039102507162ad81c4aec70954bc4461f8cc6187a2fac5fd0be95cae0d89762ade30804b95568d8f325bc2b29c7272ca55a26370968cacbb0b94b2e556d806e55b2b3cc6e12d11590e3939678aa2b1b9cb2154b5824e54521a2c345296921e60698878aeb75e64bad8cc109ca32ca9d8c74f055d4c26219841920e14b2e30e85e6a14b42942158433083242225aecb5d171310ac219906c96bb48c4216907a943b10649134a15a54242bc21092ca92c34c245c48b5d19fd25664ac8a1d12c125669d8895909ee28529d8c50909de25525c4d3b117115d6ebcc84fb2eb55e666528ca909de3282bcbca1b144e11f450652978cc2102a852d0a5083610b494b50a5a12610548525795812e0c6c07481808c2b185434854a187425282bc9c46719f9546e113951b0d8d5e462b5857719ed5e3e2539036af1b12ac845578b882a40d2bc4c17b2e4d5e1e25384bb21895e1627f84f319e15e0e1958b26919b2334b645781939a0cac4bf4c4597720cac622461f8c3e1a429c8c0f327215b9e2198419213d5b96b7396e4919b233434d5117896a12bc2509116aeff0c1c414577da272129c89e577ba81e23d2bbcc4b72685355603f821b1aa9573602995ccaeef463c25590c8aeeb1ed4112544fab5217f4021944eaee7183c79b53e581a612a49f25771855e5d04154576f894e4d0a2fac5f50bde4672bb6c5f10bee17f4955576b806e4d0abb4c4bb095648a27ddc6a30d4a3eeabb3d7671efe129c7c15767897612ac7f257658d4a1b12bb1c0452df15d8635186c4aebf45cc25590c0aebb13cc27f8a00aeb713a465757598a62149c09184e0aeaf32bc2758b42adb70cacb6d446588ca119c51651e5a3ca3eac1e98fb0a3cb0f848f25755aeaa3f741e98fd2aeab0f841ea9260aea3014cba857538bee17ac8ca57518bee1f02ba7d0c70272455aba6d101027248aaba5d31102bd5d26ba492a509424a7aba4c4b1094e4b62ba3c05500a64122ba2c05500a64732ba1c04109764d0ab91c6b32e455cee01f8f7eadd717dc1144ef1916a4cea58ccb6716312c065808ef0abaf575c235846718b94dee28d937aadc733141718c16adb70594a3956c1a0f6106c920562187a60f1c9124b1396265ceab0cc20305ce5b224a6d6192d822532778d6eb2db530a6073849496270b9c5894b19ac425b8c65484eb196526d67788c2905ce2c624a5c94b1369533e88b84a722052dcea6794d116862d6427f8b72ad931e841b2494dad92) (ReplayFast.packedGroup 6 0x10cc9778db28ceb166c2ce8cec8a2317b423c86750a22222c43a8891265e5214af2802f1b1236cc6c18d3d0de612d409d88d100ea002ca9848918a22222caf288909a87196c32e854e94cb3cec7958df71113222424148918cea144444588751bba10c423c932f286e299470f80c71ae2350c6a48df72a1e201c4484e1f8b3a387c1d08aca9c3f167c55e4a658836004c70f80c714ca23d478884b51bc529966f7859d0b320e8456c859b0b3a2a8456b859d0b0a160c5328adf0ece07340e387610b3a1af456e979b0662293407987f09c3f35c425a8d429bdf37bc25a8f3a9c1f12bc25c8dea9bbb21d4314847907ea0e2243ac47910ea4cbca1b94852bca00bc1f28e191bba12ac25c8e0e9c3334f46d093951b11383ea1b83e508f24cbc00995e5290a383a6eec59d1a86377406396709c1f383c70c841b17d621a4403950f1bde379cbf98de290eb11e471c932f002600bc0238049286e0f9443a84831c1e2fac43487c9100e3864a878d831c7a350a70ccd891c4a38bc20d97f31c3d383e77e8da11dea106cbf98eee90eb21ec43a880710c62fac70795711c3138e623c932f008e10c46c48d3d2ae21ff4a1b932d07ca2fac6d04e0f87120f946b0488b8a2219d423c859d0b3216ac6fd888b1e8a1bcc25a850d1122201c997802f045638e2445c38925de38e47488ebf1b891446288842d0cea144444585ed1c1e392e9ba80371af9383e70784151e41383e21483f91e6a18a47a897ff0a8217749e898091bf5222e216842904d61054445865d0bda36e47078dad26ea010cc014e0f8c521504af980130046025404c8e0f1b6612c4c024e0f9a5a165cc0284950976133c6c181f502a25fda445c26b085a369a288c6751dd214441358d9b11163b0c5f58869100e384c6e5c03b0449222e135862907ee366c6ad8031018e166c2ce8e132ae2222c20d84311d9e3b2476e84cb0a822b5a200c59f0b36022432b84009203167c2cd859d0b3234241d08cdc8a233ba433a8e131ab655c470980350bda1ff440287ff265a1f1c9918beb1d86144476b888b1d9e132c80c8e4b0c1e014cac2488b900a1f1c3fe88730b3616743518489001601cc06389008a231ffc9918805111e17b42ce85990de6144431a81410c1e3a5c1208e4a8ceb11e41dd83d307c20e246ad4479911611e430086751b963cfc1ef8d769b9719d41dd86010b9e372c797800f0715372e1dd838b002a35dc9e283c909963c0233ac3dd07c20f1c1dd85cb0cea0e2c0088d611ae23a846b54675801e0eec1c54479911617342f485991d6211e47298ef108323aec33a8e1f26b6353471282671c1e1d149c781b10b0a161c6e584ab1a014e3e20c8e1f1d6b0244400c047016119d62f484791ca63aecab88e530d2e106423c80470bd21ff440087ff265a21cc9b3932317d618e431986f30b8619d477793511e2119d62e685e90122353405881b50cea37c435e84831d693aee34b842f1c5e55c440087ff26ce4c8c31985c304ce37c475d4ef191163ac47788eb10de6138c4458e530d2e11e430085cb0b3e16742cc938f197e3444a548ce2a71f011ca2883f5271e599c07e87a903ba083c38380b11cae1b6c048953ca71f167c2ce8ce92f7a3452778c4791de2394a9a8c3e507153bc69a88beb265a3bc29a8cd711ac20f94a284e538c0638e423c85e926a2394c7a25351a6a22244403938f1af9394ea2886031c7217a41f28d7d1e0e00d45f58e5310d14ed600e810ca72b504cab853518de616742cc8df70a2212bc25084b502623d4479a972b1bf53a462ce83e51afa3c1c01a96709bef16742cc8e9088f311e434b93b508f21a5c3018dc51c7237dc9ca8f069bef180c23c86971b8a38e42ce859907ca35f47a280c70de610c420d8f511e4237dc40287c7111e01dc286813b094237ec79a80e326a111e630185e92fea11e42198871ab96362223cc59f0b3238e46e28df7100a21c475f8478afeb4ed42e68433085e10646dc8da70716004c00795f31b594ed63018dc50862106c7a88f21276a0e2aae5cd3d006a5bac3fe87ff265a4c8c5f586391b421bcc1f28db2a76b180c2e68013001e57cc79a4ebf818e35f2758c88b0c023ac46df86010c0610cc7ab4eb19116180471986031eae17347588183085e10647a58f1b1a9a06c40da8f2f1bea3afc3a28e6c9d63222c02386010c063d5c058809108323c6a445c5cd11165fd47588ee9086610646cd8ec90122353476797fb10f621cc40388cf3002384ca87943f1bad3ac6bfc85cf0bfe3b8c709826b1b36106c76482691bee1ff4402932d111e2facc078ec31dae572c767980d0b3a1a8c70985ff1dc63ac46fb87fd10e6166c24488050fb600342418803118e1f3440a97f9007617a4c0986bd01560cbc1308e6b276a170ca3058138b36167435184891d0a1afc06c8dd70dea39f41508e96b017600424180b10956602ac08c6f72a39603e2ce85990de6143425a84a11bae56b4767580d818e356ac05c0451bad5fd64458edd085e3ba42188900a82735e45f5539597d6504c4344dff84d63ba2480c26b1b35222ebfa93952ff217a42148e2f008624044458dff1e75222e2ce859909621bcc44583849bff17a402193751e56173ca948def097637fa480c0431dfa2fac9968900b00709ac6c45395885a4e52ae5c5410996124a9cad3952ff2))))) (q (q (q (ReplayFast.packedGroup 6 0x32be1dd83e507d235dc7718f2f194300dc2fc93748817102c43ac59b0b3a342c2378ad68c43102c2cd859d10ea188423248758b3a166443a46218816167c2ce8621192a1f962338cd68c43102c310854108f20e243f285470b5a160c2c285af0b3a100c65084472d4a19ecbcd8891195e10ac2198ecf1b3612ac6eb80452d3d32be77484a71e6932862cb859d08a207c43c686fd11222fc42348cb50d7a32ca5f8cadf0d7a2b72448cca108d22b2a3f2c5110b3a3cbc7808ee3094e0ef46504621881616742cc87e50c4221d665784671a2118862a485470a82102c28884790b2e16bc2d6838910ea111422186212c1a07d46988891006e34aa310c5970c32188469b878c90eb165c1d896df0c3234da3f2c40b0c97166c2ce8465995a119c685440b8a2211e42cd85970b32192c2328bf11a7a102c2088013012a21d49908ee31a62352422887e50b5e23426a4c59b0b2e16643ba877d2f66145446848758b36166428988749a7b11943258d349a5b5a94324861908a12fc6232864b1a5a2fc469ac099082134b6232859b0b3216bc43ac8751a352fc6232864b08162fc42658d2d03e21e2c2284d2d97e2133c325859703ea0254af94cbb994632f435e8cba97e31194325859b0b2e16649ad840b1a7a129c67b8513085a328c69683bd1b421f96269844503e9119632585110a82151c2a484650bf22fc42028d490a2616bc2d685170a2a16143f28f2f1b1214447978d3706ea11e42cb8beb1a6a4c540fa8445088e1384bed8d809a6b17e4288802f1af91f961ba84790b2e37743f2802f2f6622462fc8d351a560f549ba47e597d6224498a810d09c2038430c87e49bbb0de423c8597085a098cbd94d899bea01046bed37507aa35da6a4cbf1080a11942a08d390976129c6f3935f1a7b10b46d64d398b32338e67e846f159d2fc623c864b08ca15042cf859926ee10ac2168dc51b5a129c33d858319991f9635a85e688cb151c2a0851108f2165c3f288e11dc634c423285132fdd2fae00b80290219236e00996c288cb218c23c85110a821f944708ecf0956375c6988ee30a8e192c1ba85970b32101446d846517d62fc2232c46513c92fc61ba8891262a138430c8443266a19225f5cd310a223b8c23c8597002e00bc0228d9b1c2610cc2fd8ee90cf61d34bd995e90dd63acc97448e18b56556c79784ab1be9236e1d083bb0a2211e42cf859b0b3a3b8c7678ec30d4612ac6ad8dd700aa0e6c43488650f9221dc24480d91cfa088c44884e1262a0114bf48d9a90c7167c2cc8ce308de2b0a3f2c54110c61f92448c6170dbe179a3f2c5990fca146444847e58b3e166466684e30a2211e40e381d10ec233fc45d83bb0a360e845ac94db18422fc446d964b05ca08c447087e5028e2fac977955b1c6636fc699c5fb1933031c3e04beb8b3a3b3c76184832aae1f1245dc59911235e4c65248638a8e144423c85970a2616b428a83891dc634c4bd9464b8a2211e42ea865d0c9615042018863085622ec448859f0b32333245dc863086610ac2ac851108f2167c2cc88bb17d6146461cd2f519312fae271859f039a071c0e8859919ca1af4673930f1772398428d8b4f01e6065c3f587e3028a29961738c6a91771754448c5130a2a0e243248ee290c7144423c8f571e6a556c77485f91c960f546be464b8cc21974332864b08f214447ab955b1dd234e42cd859710c6144c2d6878d099a134479a8f071afa129c1e18ca290c7166c2cc8cf70b1a10b425d8dc5036237ea325c5d50a2211e4431864b25de556c2198dbe911b337c35e8ce08c97144423c888d0a261454324864a911b166c43ac58b0b1a11bcbcf48638b36166468d88630baa11e428985150c91218e33086650a2211e42cd85971a6e218c28985ad0f1a33e426688719e5e0e242538ee290c7166c2cc8d1a8c9710ac77145118b36165c2cc85110d2e10ac438864b10c621d4698841908663b246cd888d09a2224433286610f1a16b445d83a10806234665b846915c122ee2cf859919c522462698d310b2e16649bb935b088a0e842a481f50b5e356c1f08cbe911b3b24048888b1d9e22349ad859d0b3234442ce85af0b0a34cc6eb84ab19e122362cf859d0b3217544468403077233542c28e56911b166c2ce8d0a9117132c2a095f30bba124a43ac64b10e211e461c48638c9621c4288847910c60f942178433268236e2431c51108563b7421785108c971444215864b10c610bc76e48638a22192c23c842f08664cbc0238db88c97192c1e383e11ac1192e288842b08f2192c761843310e9192e2888697083210ac2f6847906d618345f58865265a218c4638877116a18bc219864b10ea22267678ec91b360244c05464b8bda18a443a8ec91b3615046a69723300a192c73e86b9043a22aa43ad2ef1c3121c6288842b10e22224445842f10e922262ce85991dae3b3c1ee86f309422224286488b90e2222c1f083dd1ae1222e28884790832222c7938f110b5637ac255848310e6233c76d84331d7236cc0da8eb4911711e444584b5094216ac6f3488b8de6144434b85ed111637da43acf3b1e560f742508a6490e3144434b887507ba1064379842b0bda10bc21988711d923b746cd8d4d0bba603c445c88d117618e2438c51108661a5c43a83dd0bda11e444588710711222e23c92ee90eb144421584791dae) (ReplayFast.packedGroup 6 0x1dcc2d997110736164a310d47106c112f6bdd85e687370e640cb85110b3650c43d385bb03b6084443a934910ee137436d839b074221aa1cdc59f0b3631a46658bb7169a307466f80f305c2140c31041978b3616741cd8865032e12f468794310f4e33b424a8bc9274a005401180e315ae2d8405880f30152360a25ec399073616742cd819710ca07543d48d0d08f71af467641d58b3a166c63c971117920cc40ea87e9109650ca0eac59b0b3a4e945b081cd038e4fdc676419787320e6c43285110b3e166c0e681c710ee0e8426a8c691996065c4488ce101fa1ea4bcd94fd041e16cc5a682df176e156407983312fa1065e2cd859f10ca11e428883990736236443b83a1199627cc63484d508f60ddc2cb81cd038e07543b094310f4e4de45db85b30b76156456081df04221e345a680a9252e03cc0cb8d0b0fd61fb43f4887d0f9e212c25e80c902820d9243bc59f0b3623840ed81dd0422083c26f84910f0611446658c6919be2d345db80f30a0621da470c0fd0b761dcc3ba87a709be5f0444848d98bae23642dd877309260e9cb3148d98b3e166c2ce81db03ba4f8466983a30d1e114245dc3990a2222ea468c331117b02a4a39486b917a21ac65c48bd88d2119c57148bb9e7e0f4477148918b3e166c2448cca90cb166c432846710d711bc55948658b3632e42348ae2890712c4771439b8b32166c68d846f15c10e66288859b0b3a1664271839b073234245708d1b08ea32dc28d851916d6120c68e467592022342205c44b089a1e0c200c1eb09c10e661cc8511081619d42008caf0fe3112c226877d0ed707942ab440188160e64200844b08160ddc1cd84790b321dac24594a7145a11bc49c476b8b3a16643b58d10880319d4200851107d20f9477184b7300e3d2a3b5c59d0b3211bc56c47678e4e155a33ac39b0b3219d43a8ccbf08de2ad233ac39b2a75192e225844d0efa5232205c59f0b320e6c2ce8cd50802102c67386bd19ca1464730446582fe5112205c59f0b320e6c2ce8cd508020e6428884792c861c9c205855711c205e4232851b1cc111962cc859f17722d3c68580f31d92375c20d810d008a366a205c59f0b320e6c23c85110732100420596431772167466a84650a3632545a78d0b01e63b246eb841b2e56366a232c59f0b3230e2205c5990b3e590c5dc87270b3a3354271876b038e50a42a7855503ce102c28d851d10ca33946358c452a3e584c60f82df2a2a08ec324440b8b3a16642cf8cd509c62d3c079840b0a3233945328620881716742cc859f19aa122c266872713f227dc2cb88650a621c043a893f10f19100623c83990736100445d859f0b3616646668a0519ee281c1d0886b2cfe122ca534401873616742cc8cee87370e642ce84010736147c232864b08162242325ccb50b3a22f2205c39b0f521194a62851f2f3610041cc84e30a2211e42cf859d0c9607640ed81dd0b5e15542a8840b0ef61df424b8705089e0b645a58bb518ce306c17088d88c970e6c28f979b080216743258b3f08ce2d92325c4010736147c3d48465298a16e4325859d174e119c5e5464b88f20e6c28f83890ab25e6c20083990b3a192c1988c5b08d22a82325c0f30ece07340e387610fe2342c20c8ec888cb0e6c28f84010c950e6e20084e30a22166c2ce84650a420e6c686867516c21af46879431179203cc31082e718f132d63d38d3c873711941cc839b192a32d476484291e2932d620a84171db9328678d84151dc532561cc851108f20fac997804719410e6e232852108020e6428884790736160c4468d0b192a4bbcaad8ca19b7e106c78d4c958732144423c8ee31d920fa420c844b2e523ba2446c59d0fcb2b2c2378cf088cb10042ce84650c96160c448888d0d7a1f92446c59d19411f962ce8cb508d22fc2232c4010b36167423283990fca525ca3b47e58802167c2ce87e5192912262cf859b1119100624485170a2611e41c484009a7b160cb8a965288030e6468584009a6f10647744d0b8852129c216841509763c546d38de32e563c32200c3991d92106420d8ee90802366a435c44b089e132c1d581e519b2155a200c2651c2639ac2fd840110d65ff264ecc9d0d7a327a66cc72b0e5e179a244c51109c6144c28b8515199212246544cc988ce11a456844898ed6071c3b08b3d091231621ccc3990a2233647a58cc908523b8a664ccd90a2211e466483990a2233642188f4a99b33364214842f0862342caa68dfe9a5717ec25287472ec1342e6cd8dc507d650da66cc4792ab60e6476e842b085a3d441358db89993508c6df4cb388de3442650ccb308ce345245eccb508ce345a444cadd08de34523f2c59d0b3e1f9243bc2e70c4121962cf859908163332310c76b038e07443b088bc89130b9cb08448399021dac0e3876105ce1becacb96c888173d2c25b84b91dc607046fa439b8b3e16742cc8cd50a3e160c6648cd90d7a336a1ccc62108f2144420585411a16556c65783bb0b3e16741cc8ecf1ad63bd401b8055073621a440382251c490e6628886210816150465784791a16556c1dd859b0b3a1a8c650839910d221943e488c710ee120c24484a7000a002c6ad807307f2031c6cd88891bfd32867618ca11ac10e662cf859d07320e6c2de800100aa4dd46ad4d0b9e5e32bc78083bb0b3e16741f88d7711c2015424195570735)) (q (ReplayFast.packedGroup 6 0x942002c0070b86093411a80531ab1000e708835906b6000c73d9553010a3b3401d800d054200146ea88050fb63a12006c35b06b2000c73d95531d9a3844042803b0ce2001c10c8d31069e3a5411287fd100a200c40a87cd1086093c129827304e2170c32a800d04620ae415b807d050a062c0eb88b106ba1d0419a4285866e02ac1998741040e4d1a006ce11010a00ec00382250ffa4c64a558d588007000c7088e8d000b089470840039c22001c3fe88230006003474a40038566000c0028284801b1ff400685bf050d0036411881504a60034145c6a505150a1e3fe8823102a001c2e185c70ca61954328828b050e003408b80d5057a093c1388ee704d636643ff93231006210c7088d31000e0d641a7824505fa0bfc7708d5911c223641998335186e2c7c0c587412c15238654a9623164d23663d088b103ae080cbf648d1902a1ff4a1348bb86b20d6caa98e231d9a1a742509810912b10b421490b69123080c1038a508513183c1598635116a4c64411823700160a22446c21b00fe1eb2444c46f1e61220644088891ea655a420c8f169113222476f94851101222644085a30b4e4e04ae248819b76395420d8f1690fb17ec9aa48758bf63accbb0487181a612ac435c6a3090d218e30195508fe317c4ab8945f1ce91fb60ba820f0b0a06ea3f5c06f02851fa62b3948e8a7b1d7c3ae847d098e14f43f2c89511010ec630c83b08fc3161495b47cf8f4e160c2d9476182fa1faa33ac40303a1167e298852b0742165a0e8c44b03a2113a2cbc40108a1144612f93c688f705fc232849708f5120e0bf847b8e660c8a23cc85306c50ffe36d851926490e6e662846f15710e660d1810c838f173c1c4419788f214441cc81970736071c2d985bb0b0607742cf847b0fda1f94227972907fd11ee2cf839b0732071c2dd81df03ba076c0cb847b08f2165c33a8931125e120c3b08783294e122c26e476199b21e3422786df0806179a33ac39b0732071c0cb85b30b061564b88846f178631cc68281cd0ec223422cfc39b032e0e640e385b30b061564b88859f039a1d8433a8c6519a22ecc4688abc8ceb0e6c1cc81c70b76077c0ed81970b66160c23d84790b3e165c43186db09221c1c3f485430f1a5ca41ff83e707110ffe23c8399032e0e6c0e385b307fe16ec10887f087ff15043e785ab10d5071e23d839b032e0e6428884790b3e1dcc3b8969507fe19d40e397e3256e16d40ec81db0aaa154c9f084df075221c43e787e107ce2fac43e4871999e21962378abc838f065c1cd83ff0f4e14443b6859f038e16144388c6519a2333c5d9867310c921c62cf839b0f521e9c1ff886390e211bc431487199d61af4674486586622f32431cac90d7a2b1a33ac39907360ffc3d387a90b3e218c4328675193921966498ccf08ea2af2431c47907110ffe23d839908f212241c4839908f60ffc244c7750ee65f0a1ffc4790732065c23d87732d2a120c1cd87a90c920ffa241c5d70bb60eac24443ff88f20e6c0cb87a710c65544288839908f61dd43d4848311763d5c1ff8caa90c711e4288847b0eea0e6c3d4844b07420eac1c486491941120e3f6844b07420eac1c48649090511ee1cd859d08f6218c3d4888890c7167c2ce8863157e11bc66b48638736065c1cc85b30b061564b8881cd0ec216744318acb177a33d44688c6e90c70e6c1cc85bb042207740cb85b30b06144423c87e50f9e113c346867b0fe3342c69b8ec88fcb16ac1c4887110fa0f9c226447b8736065c1cc84790b3e16743f2888d0d7a11ec2d985bb0b06077466d87ed089d11ee446839b0b3a1e9c23d47ed90e21f3a3f2c39b032e0e642ce87750b66160c3f2847b8dd61af45f8846f1a2d0e6e0cb839908f216742cc847b10c61fb41bb839b07423444237887487370e641cd83ef08f51fb61cc8197073634e43e788630fe2218c23d859d0b320e843f6439b90c611ec0cb839908f216742cc8865073622441b8859d0b3233bc2458a0509110e6e2ce85990732218c23d886511b20f9c1cd8cee91b316742cc83f511230e84677486590ca11e41cc819710c621c41b8847b0a2216ac43e83e7089611343c1887503d64c942ce8599196521f679f84b51be921de3ba844a90eb16742cc893915b20e84245848890cb11e41cc886308f614442ce859925de219443b84a11e5e21d46b5487790c611ec1cc85110b3a166479f8d7110eb0f9c063839b15b121c699780491c1e37bc2a0886b90d612d42558f2690d737ac2508de690cb36b42508db28fdb32cc56c47eb82f200b23f0c48d091615042f38409005a01247078dee8f9f1f3c25884af09423b742a08ece8f9f3b5c25384b71e4e150479d448389063cfa23dc59908f61d42244d4a70896114420181eb2fba179a23dc479071211ec1cc84888ceb11ec244ced707aa35c223dc3df07a2356a0e8c1e5088a155a0cbc3990b3e166c2ce8599032e07446848cdd0cea0e6e26d84d903d61e0c22841d585ca4cf20e8c3990b3607340e381d10b3a0e6c2448c791a1e11ec68680fd0f525e6c10781d516c22b5c5e48cad19da1404079806f06621f849fb447b8b3a166c1cd848908f6343a244c39b032e0e6428884790f9e21dc3f4848907420eac32488708fd303f436d96ae8f9f0e6c1cc81970f9e137426c81db01fa166c4488cf90742119c65d47cf8732) (q (ReplayFast.packedGroup 6 0x85c2fb864f2add285643c929108364232435d4d310d64a44213908c883b285420e9291084a423247fc79511fd37a60138019016121ae20f886a883b107421b909e90d710e484f453786e20dccabb8c5106e60dd429b8df71bd221ac20a92ae90d717f402a886b0f812b5e14782d705aa1dec56b4df786ea10547fb486b88de27a23dec23f048d14de1b88fe706e64a2402a837725323b4c76b8c510f7a48ac17882ff05fa09141209175133a27ac492894f254646fc01a81130d9a1e74101964504560d943fe884d265a4c6443987e3115254cc3eb8957016e14dcbdf80cd10d51ef6492837122ea0b7c1b88fe706e64a2402a8c51006a1ef411289e9100a1f1c6f082e105ce26744f586dd08ee53f44f34df58f5251226f7c4a7289d37ae3bd87710e1537a61b8837522ea4614210841f265240e26f3c6132e71378e4db94db1441375620084528ecf0dd41bb876693b3048c6ea492593b211bc4924ddd8b0637121fec52907fa13826ebc6472e7d37561b983770a2e136a6e4c37506ee26ec23289e2926b2474a6d893492d325a4a6d89749b8b0dd41bb8e349b7f11b422d89f89b7736ec2bf8579140d36ee4b9857112f536e609184da833702a40cd4db38a3236c636d96949b5b0a3c1544da78b0a35f26d0c37306ee048c28d84da9b371b6c28a96949b330cbca884d8983c6076c0dd4d83a5ae129c9504c6986ee13e428084ff09ce256c5198c69142d360610885b89afb05d4a4e4d778af6158c5154d71926211bc5064d6f8a1213c46b78a0f0db628026b7c4e309e25a545004d6b841a041c0dd407d851e01f26b0c16f020606ea6adc20d298d3566aff961e8a971e342a58c1a9a9b1d343a5878c9a930cbc9864d3d865a544269cc55d0aee15bc5df4d378872108478f4d319a6240d401e91709a6300ec02190888cb3196432d878c9a3b10a4218908c99175b44b424c55868e06fa5c9d6dd19162e4c1988c5499170cac6454d1b83624ada688c1031a1f0d1c1564c5798ae3232686cd0316b613dc6784d0b8f525c42684cd510676538a67ac093012a19aa203c0bf080d17d6bb685f522f617ac8bc4ced8dea4652672c6f525c93386a4084b5096243b2093c12709b9337e250922899bb12bc8814cdb897612c48904cd58962129c8534cd3a6465362668c433208d1d063a08cd1217132ee2158cba99a31d042159090999750643624cbb88324a5265bc4b5220932be10885ba891f0dcc1d3812709ba123c2f34cad885a41e2650c42d20593276379915a90f3105443c4c95815a236a649d4d9236521e6216909e830f061c06780fa8947128c43c4c79860e566c1294407880e113a007c38b001e0e22634c1230db6147426e42898d4a0a22633d41d01ed3196373967498b71504b914c458282378261cc0531c85307e312824126ae08fa60ec6650a8e104260dc6ab09312fc62a397a2979302a407b4bbd8a8212625dbc4bb24bd2ed6108812105ee057a5d9c6dd2f892e9e0898ef32cb9274619593c283370594197819a90270b84a3647819c9e235a0f3c7811d16555479281ed03e2077c0f388131d6e0a8c14f8e291bd23a942fd84ab01a654c409c8d6e90271e0474595551e4a2e9c00188131e861d145d98de91c521a8c25589d09027204c5d394850005204e3c08e8b2aaa3c945d380031b62204c7a195e51bd200e474287d91006089471448138f023a2caaa8f25174e000c4098de91767388c2e785aa93a317ec01f95428f0338a45d98283176a0ab475b8e71060e2e9c0018371000e1e041ac87792bca3d0c13792ef284a17dc32885cb0ba61804be68f3d0d4a1d1430789d12b292ed65da803b04be36c25dac3591aa23c3c1308f430c9e0db45d98283174e000c00382190bee08a440382ad0d4a1fe43078e3f1e792ece1348f4304ce10cc6d84ba7885a38a42158f431b622e9c1368eb6974f10ac7a182651ce22ecc74586a5008617f411283070ffa200c4148815118e3c949d18f0f0cba20846a68ba71b923ce25d9c379085a0212468c8d12a7d2e9e25384b71e4a150479c4b6b8b4a519a5b4d46305392d862e7867a969f1a8c0699544969b551c5bb4b4b86aa044c3f940bb81762b8e5b88459169d02ee22b80ba95af078c1914ac18f2e059c2b69472957b1cb4b504a658f265152502d72329b527ce9ab852c9203080ca3f48e186e208cc85248d9886210bc84948bb81b25faa44ac5f1044d1f2e20d842d22e11d062168433255519c637a90b88ca7129c82645c78cba10422e1c63d0c86179a2dfc77b06450d76b2681f4869f1dec2704333866641b420a9070866710b420d9226857310ac44a4287ae460aa2142c03b04521f2c0554251886610ac846424fadce42cc20d92ce846b08d4274850316d108d667a84f716bd08ce2ef85d10cf5062e2ea85cd0c9101f636e82d8801b0a4416a40058a420572001c0031d5e099c1348d9908663b9a001c359000639a46a8826104be3b1c77384271b31000e194824900060c1c73d8085013e09bc708803b06b60d64aa98ecd000e17ec11286a30ffa201440193190fb6231c41c8e851baa0a847118e950bae22ec76a8005001a1bac37a8ee12fa60fa46ac8ec10c2652aa006d57d05d500167088003060e39ec042835b06b2554c766803b044a001c3fe9319102a1a8c2fd836f0ce2086400287fb0466) (ReplayFast.packedGroup 6 0x260c3908943098628441a9879b0ab6071451088f712ee228247bc8f7040a26844b28da113d91c861ba83770e261c844158a2a92ef22b44ca89758d0a28ea4aac799147525460ec89318ee216e245ec83b29f20a0c15547e98b0215f450847b18f620d8447047b1830637a23b3c7b100e90d861b0876703ca37741b98375089a36fc49d845712591a0e1a482ae83ab1e6431681d4895b080cb64436192ee28a43d3837306ea50c425685b903ba0844226836112e2116c48a436186c224c422d89ee86c32494195856b128612742f185d10bbe17641b0868312aa283c4a846838f3a0b9c9c844ad895a28a4a18897f095a15644bb8683128511e63ce88eb08f222721b0c925065607f44a1879d02da0dcc1bb94db13b2252c1b088510fde211c0cc944b01e62542341c92506561e740b68925117a24fa256ce3912861e642ac8a29286225dc390859b06a60dcc1ba83770fd212b434188b12d4e211c4b888eb081625d2341c37306ea19f4341844b12e11fa6492855912ee07f419587e910a24ef23f4c7210fde211c9ff84ab0fd135be34196a692ef28a44a18a03144e1e64a1889770afa05944928937065622f21a7c34f0a55337e23e9672946f1a1448c4a2992860dcc1ba8377146e28a466f8a0d145e289c0e2840b1435337e2358e3c98a311ac5114a3788b2115c5174a2993f211ac4fd4a1fa11e129c8544a1386e20dcc25390fa928728dc2378942941f0dd41bb951294032674037891c93fb0dcc1ba83770ef61df46ea49f187864a524f5c92908ee27a24c3c35306ae261a261c37306ee1b2c26149a188e228ea4c8c33b051e0a9a4c0c2fd2e3525a619e949a92a716742cd8a12926b0cbc9fe487786e60ddc4d094db13e11c661b98377126913c61b98377022a044c6f144c38d9a378a256c37306ee1b2c3668968893b138c4fe84e310ee12744a98df509e212b451a84c3145d12b627884e310ee12744a98df5140e12b44bd8e4b06e20ddc6e28a2308fa159c258929a8987138c43b849d12a637d42788c51140e12b41ba83771b761e4c18084c3144637ac2a744c389e2138c43b849d12a637d44c884ad12f6392c1b9837708fa1c6426192b492c71ea42db4953893a21dc27197e309e238cc72544f19c9613942778a0f1c9613b427284e309e112b627184ad10ee53ec4b184e310ee53ec4a984e309ca139c6eb89e692a7138c43b94fb140e13b4278cdd713bd12b624e887709c612b4745810709e25f8c50344f186e20ddca0244ad943e127443b84e306e20ddc73e8a012eba285c4f093d91c86288224ec87709c6178c2e885df0bb213c47128955142e1274a7d8cde893b38944ba85df0bb217442f1895510ee00ac1b8801906ee280408680f3095a440c24e90fe90ef387c4a989811cd621dc729895390ee387c4c084e312a6375c719495389c6375c70f8e8b130121de70f89811ade27ac5148d6f1c3e26044a984e3004e0dc400c837306ea0ddc05881b1285a39541199405141a28443398e3507f621dc4f74a299ade387c4c08953004e00640588da7145213a450149eb9b6227ac27489de9b6313ccbd44d6f9c3e39ec4c04ac186622b024fec37306ee136c0ed96950ee60dc42dd83ef1c9e138c6dc8db113fa253a66fca1f0a0628024c0c98112a6138c01380191c8e50b40584c698962337a4c0c4e31c5e287c4b1cdd718d1254e4c084e31cd23a2c73e8db912a613f44b149539ade254a745c4e509de283a73eca0109f6287a734c9810b52138c6d88e691cd631a65008c6913c113c62d485e30ba2177c2ec84f1140213f44aa4a338cfa112a4c0c981146539eebcd8e249467138c5038e7b142e36c46dc8a330a06256a73dca0709d228cc6348e6913cd39c61ee928a9c6738cc5194e539ca6279a4c8c357132139ae27684e513bd394e6348a0698a31a144c8498189c631444c04e29842238a24c0c9811c4a394c27384f32f36283a729c9df09d25e6c4f548e186ea2382712ce251ca6253c27389529ca713ac27a89de9c4b394c7128e6989c6375a72ace251ca713a427b895293fb279c28489ea9303392c4fe8e5309c60dcc1bb84db03c60dd4b4a877b0aae36e46d8898093fb138c4fe8e4a9303162c4c0895b12c713ec4b14e5389c636e44a98e530a12281a729c4e31b62283a727c4e31b62393c283850b1465393e2718db91b62256c28289629c97280427185e30ba2177c2ec8e4f12aa140c2808e4a9c9f393c50b8a0109c631444f084ff2f36287a43bc8772749393e50084e309f613e4725ca1f1bae2782723ca011442138c1b883771c87286c11986732e9113c67218a0709e2254a721c4e509d6256a71ec46f127538e623789309c6b0dcc1ba8377259213049594e3389d2281a717ca1709f62802714c7a70b7538964b184eb141d388e72397ae9c3f387c2718db106e60ddc26d96951b72258c0ed87731c4616ec5194e2389fa35ba70fc4e31b72387c28484fb12a5387e70f84e31b72256c2818a069c3f138c4fed6950ee60dcc1bb963709b526061b984e306ee136c0f583752d2a1e0c22981e30ef6155c6dc8db10056006428184fd145227f4519942d021a26044a180f301520fec80d4e19938611945094db986e60ddc6dc4e13a97653e2708ccd52119383e36e82d6904b0acc45d8825263e379a6ffc173063d37ee19689249bef)))) (q (q (ReplayFast.packedGroup 6 0x369c0b689e280d300840e282df016e383c1418135027e04e415880270bbe096c4c3836706e20ddc4908719120624a448c806d00d2249449f837d0502093420583c3072e46f489482250d4617eca74440b838a1bac1b8837306ee471c895833d23710df62ce849d06fa092c13883c901b60e56a5586d30992221c42987f306164ef206dc59d038a1bac1b3837106e6204440793190f76231c3fe8169044a1fd406d916f090211fc2fc86c286fb0dc41be8de707864c6443e913886fb0714375837106e60ddc8f491e322760cf635184a72a390a061b88373050102de05b89248503467c1e191a0816f0b8448e899d08ea26c2010c92505c202dc140891d130a00844d685e306ee0dd423289a9060a071424e86471346521c2ad88a51142220c40c88932e7e14644d3811508fa131c26287630ed214e446f827d1bce203440b93a28043071424e833d124a0b8414081c51b36269c1ca837706ea11944d480210bb208fc1b88373133a268c23e8fa51fde3f9402c861306fe0df4ad98f96872b071424e8a01067b147c29b428188ba07141ba82df06e601f40f582812e2e114c496428188ba0b7c0e286dd200601f449280b705020dcc1bb94db0f2a0cf416f87b112290cf6087837706ea11944a9820306a20cf40b387d31106102c24e8a21142227b423e83950989102e101810f04f50cf601581310032060c086837706ea119418283730816280c6e480f3072a284c885428186ee0dd42328937038a0a3c707822f00fa078c08786dd20060d44182849d128e246449d855f0d12115ca03891511420cf440c8281063d117638b837706e6536c0e286dd016e249416f872108c2285c3ca845d13c11c86101872108c2071436e900300fa043c1bb837508ca0dcca6d8953144628d413d897b0f630cf46d64721838a1b741bb837508ca0dcc390898f131a11f43ca898900de0e547f747958f52147cb484721838a0a3c707822f00fa043c101849d1d4e206c3f185371322147c078814300de118c4f44717816e249416f81c506e60dd403e81eb0e420714147807d021e1b74801837706ea11941b994db12a6080c4fa89ff04f625c419e82a884f70d440b395ae816f249410182e105be071438b86dd016e400c13d40b781660dcc1ba80b5016e1c844c5427b928e1c5c05982df06e60dd448c893f146e09ec390d71708a509ee3cb81c503960ddc1ba8465017a27d443b807d051e078c70789ef045e159423e93691132227440e885304f60d8c1248329063d1c5e4c280b51239115e24e894711fe115a38ac6dd05b5178e23989ea8ba31e54259453b840a044c41a44f1922211dc4af445786ea0ddc49b84651241102e1ba83771c310e0638b8715115508ce24e8536838b08cc29d8a2f06ee0dd41b981c51436102c22b89fa838b250c6b88233038a27341bb837508ca289c2b183810a7628bc365837706ea1194513849d0d7a28ec39496ab1362337c43f88a109e114ee1c082331ae2250ca1886bd14750e066b8823306ee0dd40e289cd08ca289c2b18943093a0dcc4bf8167070228bc2e889fb07f614dc2f19797143614ec9568395112e27a4441852129de257a2f1c51308aa27a22e8c23306ee0dd40e289cd08ca25fc013837100320dd41bb80b1127e02a42e897972116105484e45d186e60dd41bb840a870308cc236893e846708cc1c081c506e20dd4852826104d21164237837306ea17449dd81e5089a24b22e8c46f124108ce0e282330702009c00c80b104be1624a3589c908ee24821c0cd7112861af411981c506e60dd41bb89d308ca164c47081b508b227fc225877d04be530a119cd7112860dc41ba8381046603ac35e825f04ce0dcc1bb8d710ba2178c0e289d32d7611f451094db06ea1c840b994c3063e1dec4fe84e113fe35ac0ed83fb1296532491e472186ea0dc46f480ea8ba31fa42bd88f713050e066b883810e4209a413588850ac61ec42e848858e5237143aa87a718a11ec61c0872104d209849dd81d903ca078c6b8847d0f621e9c2dc47b186e60dd41bb846b142e13843c1845308b227e2390c38106e20dd407580270032097ca3580b0870337140e2837106ea27141c080eb04ce1d622f1c37106ea0ddc962929b083e4b721c0cd710ac607142f1802b06e60ddc13585d108fa0e044e194db053917461b8837506ee4b1494d842121510e066b88563038a0dc41ba847d138617449059293230e34c41c088288ba30dcc1ba837707f6102c4df44c3a4be129c93943618ef61d520e2c1c509861c840e284c30f6222144a1879106c225cc2e885df11460d1c33d83711bf6498a451c9731b4e280c2b4871b082a50f444988e91a7a2492442c1c512861e442618a070aea1c84503849d124a34f445194068e4319cc50644f1a80e2492261c1c50d7a250a0e2c36106e60ddc0e294db144216743d889830e42250c2618a1106a60dd447b84f1145623ac4238a3b0f3222144588a3313fd13c61b087b109e2260a47bc5591afa35da442c3530f3235ba0e2c3610f62260c0e284f19b4e28d4278845713fd13c61b087b113060dd41bb882b0efa0dcc22541c586c226dc3d889831422250c0e28a35145625542cd872109860d4c4ca8975115a1f7c2cd872109860d4c24e88b1110a337c510853713b2144c4b289ed09e20b949cf8946838b0d84515859b0f62) (q (ReplayFast.packedGroup 6 0x3562ef82fd0bb21e5c2ef82df06ca212412283ed01aa05a414682c10d0a0fb405a82df06ca21441ab82bd032e11d423182f903ae25244cd899f021e04541ff89a485830bc44d742bd87da02d4424885106ae088c10f819708ea118c23b88ad03ae1b2408782dd1366266c4cf89ab0d965ef44d2428d87da088c10f893d12361a1463285370ab624cc48f96ad128105a62ec87970bbe0b7c1b280d5109a2374428824507da05a40e6893d121e044ca9c892b05fe25041b9837f124e13dc28489332f7a24e20e6c36510920fb41ab8197058222b20b5c19703ad05a61f683570eda1a1449e895d016a044c0eb40d5909a20c42ec85df05be0fb411182210392058c18f80d50ed21a144e5890d065a05a40b582f1135e0b1413991370abe3ea206ac2230442058c18f81cd0396212440c85d90f2e177c12283ed06ae09fc13e88ad0c220af42f086d50d961b3c14680d50c260c3c7da94ab2b62178a309c9970ab6273a06ac2231f1e4514a55880b01a90a3619682f1132d035618780d50519178e01a82248bc3212440c81cb07da09f4111822102c60c7c49989c10bc6286215ec8491032072c1f6827d010e09fc111822102c60c7c15e8905123e0cb40b4830f228a157c7da42bd8446087c63288491032072c1f6827f06ae1e5c0e688ad0c2208840b1831f0bc226bc4e5895d0d9a0af419691451f6a480401a806f28c11786424881903960fb413e82230442058c18f847508c611dc2f085e313725ef44de45e3865a0c3c7da9201018e1a5c82f826b24051786111821f18ca08840b1831f13ca27dc4e389ab07420cb418786cd23fe45147da87f12401177e11182a88583212440c885106ae02d410388df0582075a2edc7972f5e50cc48945d9924613c623789d686270c4c27883148b3b1ea42dc455f806a5e622adc223043e0be470744bd803217942e985e10bb612f229cc6a91e9220a229bc223043e0884190831f0ef6597a285c09f04dd13c612686a689935c2c13744c78446087c63285e50ba617842ed93ef1c1e2562262c1232c59127618782bb86220aec15e9346890313ecb36447f92f20cac4e3447d9246247c195891288bb081cb644457865a5eba205c7e511d50fb64c9846f122d0e5eb2e94ed29f10e561118221067e4fd21bfc1130fc620c41bec1452cba03c4a734377878600dc02982b31bce204443387c71b82116c0394375899640621b9c50b2d350dc60d88367812250fa1afc60f0be218d217dd57707a20bea19ed43f2a110bee1ef83c51fc10a0625884a1253508de2b3857f0ae6347a0e2c1ff03fa07ec552414383fa07ec49140b78aae1544393859480db28c41af406988de116452440278bfe19ea00cc06902862494034849d0a6e009c00c81c506e20ddc6cd852305020bfc036894f13c2277c10181152ed208da036c019038a1bac1b88373016e1a8c1e4922522a200dc036951c8503071417f8019038a1bac1b883771f863f247c68043067908de3208956846717e41c241438466009c2388142846727ac4f3407d8f425302013c233004e24fc037807c8467009c11981c512be24fc2918473145d009e01389e880db129c05b4027893a14dc0e2851f145e0714292806d004e006424e83751362286c506895f023624943d18f59284215c42ad897f1476590c513407d893a14dc00c81c506e20dcc7f98705046d009e0e282f9127e0dcc0e2837100fa28bc239802713d101f603e895f04660dcc00c81c506e2147c4f4806f046f3f0c1de8fc480fb01f449240db8a465f2203ec121038a0bec00c849d0a6e148c5178a0d2e3e01f442a897e816f00641b8837306ee48cc91483c31f9101f609081c505f601f4b8f97808033071424e80b70a6e006429180db145e11cc49f40db816e11c406d414388ea24ea09ac6d519bd036e24e8537038a0064291893b08ea02da00cc01912be02dc23a8910816f006405b894f12520714119852301b502de0e280b70a4a375a05bc019016e256c00c84f0816f0714323837106e6147c1f6406d9b66071200cc01900d30dcc1b881c5004f191c1f840218f4a1c2200cc49d026214dc010837306ee261c05b94db0032009c4dd8929131227840348201016a167408a87bf0fbe01b40a140db8bc6279a036c0f106e20ddcbb389de804f00641b98377016e0ac401380210bbe096c1b3837106ea01b412180db1f423f947f08fe31f563e4410c80590c2608dc35186570bf64c6a06dc1c50dd60dcc1bb85f901b604d436185c50d463e947f78f9700b208dcad895a8826b17e41b98377094e0dfc7d28fef1f2e016430995b31249036e46788d72632201cad38f8b1bce3e4a036c37306e23fca015c8370ffd006600c891900de262200cc01900560dc41b982432a0101ae3be8754805700641178135027e0dcc1bb80b729b600844c389bb125227842ce802b13d101a60b6816513c625bc6d38528805702d4342827f103e075c23b816d02ca279c4f18da712dd006609a813f0272071405b837306ee536c15880270042177c12d8987093a04c416f8e0f050601a4037806700d626ec4c4890913c202d42ce802b13d21a1423b89e713be0064036824b01b60e54492406d86e20dcc1bb91e9094e478a015c0b513d21a1423b89e70032379c309881110ce382200cc9df00560dc400c837704fe434c40f810d03ae) (ReplayFast.packedGroup 6 0x22669d78d7285670acc6f3487f856622ea260c4c110fe555ca91483783e607bc0f081e9106d0efe1df8d7307863b6244bc3c5079235ca1dfc3cd077e357229cc3070a7122462d285a70761221e76c83e31ab922160208c6690ff13043e2487d877a0f246ae48778b4a169c1f483b090cf17ecbb248558d461a9471395a51c0d1eee3dd8bb0906f3a946b981391bd920d609d813d1aad20a65e08bc308ee298a40bc03f28c113ce2798cee90231a7435186a5279a3a22407c70b12c1203612182da9017118c66647e981e202023f2c7e5082e1fa23fac7c70c391f96a9b87e48fd31fa42148eca8fd31fa421894851b51126e029805509351fce35186a51da2569473f47e9885e105c79147e58b46169c9c095d10fca3bac21d8d9c8fcb10d421b8dc68fbf13ec9f547d387160e2400885cb07691f463c187750e151eee5c68b968f634d6457a832d15ed1e8e3d18b090a122fd23d1c4fb09fa2c3a254c139169d121606984a909091e7e2fe8043094e332a3c0c29d053e4f1a2edc0250bb61e041a489448f03176c012834908de28e22edc02506521e0449e879312460d1c19d89130bb6247c42588d30ce616046cc4781804a11bc1a3833b12fa275c4e580a90b021e5cb6d476d8db61c2a0cdc1fb0b02066a3b4c0a915811d86030956a8eb705fc399833b2d511c860bf873329fe125c191471d841a4f5c0db4719818200b238bc33f0d9e56d2389c0af015a11fa36bc601008e0f9c99046d38bf61e04abf40018002002c07c46d18e4e1d4a31cc7830eea1c2231bc2171cc516f631c85bd0c6d1876019959c88171874bda4135881604d200cc0191a111b3e00c97248b8700642e146a980325f32353c01919b11a2600c87608c830064a37463b803218ea31ac0192f9d184e00c94468c230064ba545e780322dd22f0c01916dd177e00c96e88bb30064b5b45998032529a2afc01927e114de00c94e481ff006407f44f180321d6a264c0192719131e00c9378897b0064989449d80324c4223fc019262900b600c802c88fb00642f3445784225ec2203c6a52a390ffe213843923750fb6a968f9c86e7088c10f82f327dd0c4e103836486231e5c22b4281895e0a02185c7971a790b760318c1e858b14845da42c18be23c7215fc20b11210036092800c80f305e403c42bd8d1a101a146c3552c1509d6197973c849b07e49fb424b85ce4aea118c3cf2ce108561aa94ac839b15f4bc8416f82de5c120a1c0c12e11035636b969c81931e74b454029a78a4c3a012c025127a00a42358938804b009406a846f286211b45164029804a50c406a402584465524012891307da02d40a180c90446088406a93f5004a25ac1ab802912da25f44b382070d0a1e849de8849032e20649c9849d11bd050e0648025120e088c11080d527ea25ac1f68357042a087c73c91d7228a468c900824d0be209cc30782270ffa00a43fd896d12fa244c4b3871d0da2081c3d095168193088c11080d527ea00944b5891312da25f401489670f420fb43428207043e091c16f94af061a0c2c0e6402587da032449e8685004a088c11080d527ea247c0b2847d1246050c3d089d110a221243f7823101e2065421881988463088c11080d527ea247c0b28905054e0bf4118890f01e624ba118c83b07da0d5c111821f044243646e990df219e42fc87b8f7d062217c402983131159009611883ed019224f4342862904460094110892302862f34122866d054e50fc13742318192088c11080d527ea11f2087c5592a19032606a80c90f4e043c2378a2503ff1c9c2c18754821f0dcc299810f002e504425e970b015241f420a907e82d31e9ca2c410f82d20cac2784029844600a410f801705e2043a0b4c223044203549fa846f1395032606481ff13a903260ff89d70192088c11080d527ea05a20ffc0c90446088406a93f508fe07fc0b4897c83ff088c11080d527ea0324195847f139605a623b847c81930af40648169135e11dc48d4169819205a4111822101aa4fd44e58223044203549fa8477123d05a606481ff0b3205a41f683570446087c11891a3061e092c342827513ae4eb442881d702260ad48d482fd12b9092e111821f0462468c0b48311061e0fb406481ff0b320d5c146827f0496207c40e81d7057e1dba146c0c9051a0fb215bd3ad26fa09fa118c16907da03240ff827105ba0b1416093ad10a2088c8a283ed046207fc2cc835703ae044c15b91f9048a48047da85f108da01c21b9c22109910b761f6827104e616641ab830f04960aea0ffc20b03fe25b2125c7a30f3e275a064c2bd135605a41f68223044203549fa89c7049625e416e816512160fb41ab821513aa24e40e28a2d13a202d4428819708ea1fbc3e881d7032a03240898119022e00cc3b342dd815224e215ec2bd12720af42378a2c858311b4160816512250b06111822101aa4fd448f42bd857a0b142ad8223043e31949ee846b098e0bdcb1442bd8aee0b020b4c169057a27544bc83ed127228b49c9937d13a10af60b482bd058b248c23b89d6857b0af4160c91308ee25f215ec3ed065605949d68849103220ec18a876504fa0a3605a846b127905a6111822101aa4fd44e3891f08ee272a087c2a727de043206ac0d5147211bc4a240d58bbe176406a820704060bf448740d58446088406a87130e360c844e5846f123d))) (q (ReplayFast.packedGroup 6 0x196604086588a9702042a547e98102306a3f2c0811ab51e7e0408d4c86bb02041ae478d81024cda3c2c08116d11dde0408c288e0b0204bed46bf81025eca355c0812da118ae04086aa8c43020497945a581025f922d1c0812bd1168604094628a6b0204a6340e78102039a297c08128c913c604093ca8993020427843b3810213221c8c08125e107d6040878c83e702040fa41ef83fa0cac31093fe830b02043b083b4819f033c0c280fa83d3063414241e189da33ca040c391010207cc6b94081872207a46ae80811a7e55a420a8d6681030e440f48d5d03c20204a27842111ae57746b341e983de0e440f482df0fca22042d085a51e06149c9e78d3f07d61fa49e941ef83de1bac0f0839103d20b7c3bb87850e120fac6ae83b32b7e56946a288112e850ece1c881e11ada235c35188ba83df16842d285290dd607841c8808103d20b7c9e995bf1ada07bc1c78d5d11ae1a8c45841ef83d20b7c3bb87850e1107861dd839103d20b7c0f787770b4216940f087850766057c385889887670eec0f482df0eee16842d287850a5e0ecc70097590a521c241c793d28a5f0e441dd85351dca21dc2974535877607a416f81ef0b4216940f081570a5114be43e8d6287230e441dd862b03d2020401a82df0eee16842d287850a4e14a4375870927a621dcadf838f0bf608a440188c70a5e1b0c29a887d1d8914d61e195f08a5f1fcc35183c31ded0e4631581e905be1f9444085a10b46162c2c683912abe571c2974391872207a4040944f0b4616843f288810b161cdc31582df0eee1e142d384bb0a6a04c49e788eb0e1114d6ad488050f8e17f401a8dfd1bc23964adf85351bbd0e462d185a10fca22042c587370c5607a404080350b4a1fcc2fd8229100a200c3e388c70d7e1bac37a852b072204c443b8de11d8918ae3c281e905be1ddc38581ef03c2057c04087e5110216842d285a312c2162c2c68891030617ec31588371bda541400580f48c571cdc3f288812b7e571c7948ed90b4f1a8c3cf449b965e2d7c1968b248103020471581f383d20b7c0f781e102be203a040cd4b03d20b7c3f2888103de07842d381f3010203c409c815709360ecc78195d11c36362caea8e2089371bac70a889d072221dc70d83c310aa5d0a040c1f30dd6352c6e6883501020e4443b838f1c36385442a84a707865daa0f9c49b072218ac6e6838f1c2a10b40f9462b83d20b7caf6449b83d20b7c0f785a10b4a078404081570a55020631480f1010207ce4818d8a83d3169c0f98897093607a46a58d8b0c56385445683b32ba20e440408e1b1c4203c448689dc8c57126c0f4842d1b1507a60f4842d03d2241c24d88970c560f6c1e1839110ee368a315c49b03e6225c48381e90c565e246c2462b8b421694adf8153279e36bc29486eb094e1a8c1dd976a83d3241c01a889703e607a438283911bca18ac0a993cf12123b92382c705115a3d046ec41e9893603c43f288810b4207840f485a30b1616341a681b6920f126c48380f112163574ae88d67121a10646bf490d8fca3d34440490b8936242c69f4907893634fc44b81f31a8a02040a989069217108421c8d672a6e35fa484c3bb0dd65182481c7e5110216842d195e2913b38542f783db27ca389cad288f71c0d126eab487e511023c0c4818d671d9638841ea85fd113a0e44315849b2ae224243e049038fca2204781889d0722240c20a8e14920710542f8862b1aba240c1f0957112131ffc9919582920f1c149e749039aba385424d83e10f81227612281f2912f227444b89031db21f9444089071e0636d2483c5a30b4e10cc20d8f4729ea3c4a481c8911ae638ac1bc85fd07de0e4c72e8f31018e240c6da49058ffe4c8c74d49038b46169c20a8e50912f16842d38e60912357041dd8891112e3be245dcd4b1aba22c602188b0913b07cc17f85a10b4a0bf44b048359c4e56fc6e644e5806a518224fd757077f139427e8b3e83e707cc0f787770b4216940f081e90f0a355c1df80f102ae127c1dd95eb1d4a4ebc1e6870f11223a7224fc1e103de0efc0788157093e57ac44e449f83c207bc1df80f102ae355c70581f30b4a07a42d1849f106a3a944818e99279e1bac45d49038fca22041f583b31e060e4474e8d9711ff031cb22449f83e607bc0f081e9093e3a6447f87b30ffe55c41c883eb1d4a203e3bb85a10b4a1e1440748ff806a22846f08e44893f17f49f28ea32b4a23dc73b43bf9c16355c0f981ef0b4216940f081e91ba20efc752849f0a4e240c47f8e98920737443f28881071e3c0c0408d9691ff56fc75183bb1bdd127e6e895bf1d4600d4375849f10ee0e3c74e8e990d460f0cbb7449f806a1f944408391010218ac6cb94611e060f6c74c43bfab7e3a8c70581ef0eee16842d281e10f0a138c0af89610e1e23fc74c849f077e513a47fd5d12bca3a7c20c8eac91ef17e4733489d83e607bc3bb85a10b4a07840f487850e16227241bc141106d23ae3bb85a10b4a1e14467870a91c318fc23e48d79ada129c6ae48cf8c8e14a245dd7430d3a1a8c2498ea2910f1a8c69743bf877622441df88871df122c69a18d5c915b16842d2870507d6149a1d9c5a50b4e4fcc1f285cb076522ae3238960910f0eec44383911122358c1ec8ec4910f0f5c44348a5893e228e1ec944e914300d4aba44c1879a130244ed3af1d49) (q (ReplayFast.packedGroup 6 0x2d862ee8b60983f43cc25c927898270a3c1904c1183b606da5afc3cd188912a625584a88a770b9429d427b83fa09ea5a0c203182525ee0fc8c108aef15dc5a04855896a25ea3efc04110a9033e01c80ce8bc31b9c2f0479b8e5a2d7a397c68d0e5d1cae3cd87de80f31cac03c4c1b8a82173420880230b9e126260cc5db005913c611784f08b3707ec711427b8b3609ea5d3c355174d304e27497be819b0d540664c11822a4dba29bd62f0a6d302e8dd841b208d205e307881697eb25840f34bb58af62f5a5c6d4cd16822f025c2ccad245d094612892a5085a42ca490c42b082a49020bbc02d02ee24825b7cb6f096a33725b7d2a1097244025b5cb6f16d513e6aa982572d250efe27c83be96eb0b64b1784bc937b10c4214907c882f105c4de4b6f885210bc9184b4d9942453a58ed3c90aad184eb17861293d727ac5a6843120d926d617382e3163925964da896492430094490832496d7494c215922c96d303a40f94b5f852e0c82279c4f319fd2d3e91581c121cd2d364f5922c968315f42c08d00967f2eac6608c5d187a2c5e3ce81ee961f51c40ce4b099a02311c1968c7095eb3474524d0af085a4a82368c7590da2163251dc263139d28e6b70801b2d95248612b8921064528de2ee866713aa07d251acd51157a4f6a519c47f09b928be1958c42945b28b47b4841f1ee528b621c84211ff5269604b825a8a0b26949fd883683c313e428281e0945711fc265806494272e141988c0a937b284c9d489bc934326840fa409981321032514c103021600b2513c8191d4d1d7e08a8205284203cc3af9372944b3f641f0927a944712ec255925a94430424080802c94370f248b74827904e08a21e2c3d1078a4892278c00709e1286620589b0942f0db46fb491d8bda2472509d3a9211d28463448550941f078c04e84bc941b19041ae4a07855a125ca014a038e0607ca500d02f086245a24f6c5470e691f2e3e589ed206127fe15694cb053927f62bc8ba4882f10c420b842921110e461c8810c93f70a3cbd049f98f3a5b6a4fbc01b077127d697d83d1078a39c24f7c6e30c4d267e371899e93db1f2cbc549eb885210b483b48098c1e20249b149e993d20f841ea922e93d33f0c1e98fce93cf106485149e587c23e4a1e3c3c707923e724f1c9e325820f847fa49e3878e0f2480544a9806612a2284c50927d9278602a80532361130625084c093bf40fc20d918a93bb4c24b6049d9ac02109c97f49d78b1a1b442ca49d58c2e1ba24e9c7b1160d274603286409397272c5a38b1705c62cb24e7c5a10559273635882a89397397c17082e7183127265a48b2d15f22b045a049c78dc251024c9c2fd055526264c98988891f57bc24794b4938b3efc90483c3240d270e08485d893831b9c2ef49bf8e5a1cc42e149b98ef626e231ac6350e0d26f620a90a09377188c38486dd047d26e633586e0864f1ccc193470380361c0a4dbc62b278926ce37a90b0936302041db49af8dc207d24d6c2f50e1126ae80392a507b64b924d4c6dd05ea00824d3c0550c1a4d2a4d2c4bb106d268e54f8a4b05c22a0a4d0cb6b0dc611f24a2c9451921267e1d38626933b2a7c56982e31505259660789651911266e6058c6129be2cb24cbc205148925064a08f89027a401a4cad4d719c9264e9d58f5b027a3db24c7c6a72d69263629487a52fc1039e07393c49317405c253901c93134eac7b04987a0ea1bcc83c4985ade6444a4c1d017204a107c80d41ad835a25fe2d7821292fb31cc5ad82e1184525ee25d84b9254125e65698509159d1b8637286e108f925de344855492e711ac4b949758cca07d24b9c46d15cd25c666d92a492df07cc5b5812e92db12ec25c92a892d7129c84b49678cbe11f2381c023025d1bfe37f870303e925961728b3492ab009426389389187255437a86f724f50f06b1d88c31fda0f047fa495fa4420f847e0495d8c6a1c224adc14b02a207ca4acd0b12d8a42324aad2210de648724a9cc83186a304409a8c7c85131bd42f68288929f189c263494b87e2134c1fb494992721dec01049478dba1c224a2cc1305ca2cea4a1c6f5210525060a08139224124fe267893d816e163249dc22f000e07cc25e862092731e943a949379f3e0f848ce493383ca24be0ee81ba925b1dec3b88708925724ac7c883e122f124ae1e983d51f3924a60d581a503e5249e1e79604924b0a54016450d8b521432491c4ab10e9248614d847c876718d41d9491fa2d60f6c7c7491d80a6183c739491b8dea40f248cc0e10059245e48b903f0bd640f248bc5f10bee42e248aca8115720b8c54d4913813207ca488c6890aa5243e04e802c921b1a9c2a7490baa8e58545a649098e2a0b6c30b8648920f53fc6a8490388fe136a385c7870ef21c2a475c6db2d2d05ee0bd81770059235e2ff955091770774a2648b186b604840f948ad84224c123b5d3c72e451cbe201872f0ed6114a44ec7730b6d226610881232e59225e02f805b03e522460f2937f26061a3422844858d46121243ec055079e21f2440c5ed262d21f609c803300e921dea8a849690c317e4a0f4855897621849ce8232906f533c25284b721fd20d604b81f28bbf0bc42ef4811881e10343328552901f203c4088141027642f2408cf8d027a3dd2407d74f1f311d862fb8226810302043b0440b8102102a3f9c0811915) (ReplayFast.packedGroup 6 0x2614156829d00460a624c2c8db0533104420b41cd8cf20bf417882ff09c609141208269004a098413582df0a5614c41dd82990a9e1d543ba899f0d9e34f41568e3d105207344c28c43289e02a481d4d3d8eaa1dcc15096f70d69153e3be8d3c853319e401287270eaa1dcc3ba899f0d9e263c24582a10532153ca079339009623d40f181430059391e72384b72fb116de190831f0ee207642db4e519bbe32ac5d2856d1945393e063902e8c5718ac9e44e2b9fb6497c1ed927e93332664b2b4ddf9bbe45a2140ce2b05012f4e2bd857d0ac62f4a726c7bb0afe28be5178c629c9715ec2be8bb09c8f5f5c8bb4e45a54e129c96d4e43896e12947f24e2b895e12dc7154c6f9a7231ba6c1c4af096e49725ebcc7117820cc46804bd1a6922582451d2791fb645a4451925e976f3e6c063903a966742bc8f991931eb2483c6e583071006210c19a4b1fa78e5c8c58f42818502360a598d2790962497a58fc321063e1abcb234ae1976e43d256ccb15163e2ccc09a8b3095272a4c5438ae1026a2b622b2c5630afa2f4211bcb91278e08dc5eb856517a138f6150876b0a0913ce279975a9c774f1c2c94e399006210c19c4bb997aa299c2318bb89c6b1dec3c18787134134d632e8d3489e707842794e33994e38be5578477194938ae25292989c4f513c81c843723251dae3b595529c4b171c2c684169c47219471d4e2181360c7412d4e0b952e0cac5354d21851e27ec3bd832098271cc46094c4b8aea157464282e71a4103fe07f8c4a8fe706ac0d287f29b5f4e647f6843b1ec91c766d7871c9ba74fe488c84a722093716353855699ff3a6c319860f1f45262e4c584bb2f191dfe019877e943307940f88a189843014c3078dd2943731c461082e319fd14be2978dc51435381e7058e069c3f554c39997229c3708449a24e19898e1d4a0c2c08103e6061405f802c9c2f02040f980930059381e1a38e069c2b12740324e0b820e36ba704c6e12871381e083871c9b5f02bc056849d189520d60498834943714bc6d743bd877a286c7c843bd877a0f547c94c058db65902254c6f50bda12a24d8c2e5180906061db89b1003606024acc9591c0e3dc41eb8f649c0f0f641f1909093ef0af44fb4acd94c62b342b68ad48e6b0c7439a4e018906162a6f6c12b1bd927364e68dbe9bf710e47f44df789763e126fac4bb203d35f66be8aa49bdf1b342844ded81825c4a6f4d4d518b92e0e55c82e7148d2c4e5898b8315ee0b945cf4de599522cf41738c589bc702542084a019402377ea27925e941f07ac5074ddd812a07ca6eccdd9086e10e49294dd9a0f610d483b4dd7a9864f1cbd14925aec624941904dd5aec60c8414a8325005a078c0f280649ba74f043194127853a554c0934613815e02b43094dd18d5602c26e6c0f3292931a663497ca9b93497425392709b8f095cb934dc584ae11f26dfc2a91c2e0aba679c1030991313e00883b6965702d410a449f893e33ca1d8d7a7076111e61958478943b097451a49d38e8a1dfa490c921143a48c23d8c7b113a62cec1958b2a972b2e5462742ef8de648fa015c2ef005608a239ac6670e6936ee1d480649b7307d42d186909b6b1a5c2de4db39b6640141e98fe69b670f841ea92a29b633e641e7917c9b5f516c23e4da983b2516a6d3c1f508161ba26d1c0112769368643b95529b3b2da414e431b86360602693c0492f6d1b1e68085031a4d1b062738b588b831b1c2e086c08a9b25d4207854d088e07ca6cdc599089526166a9925f130a063c83e4d998f0a0a742e797289b2f40fc0c690cc9aaf5b241b2968d1a45313e6ab8c37065e3242618c4b116dd2e3e1968c4e96af2d5c5c78c3118ed0c9e193825d0905362e62c8cab06622e926c2d27d0d2e49ea46cc2b911b13136237972e96af31345c74b25964a52e45ab4d7f9596292c27b8ad29afb2bac1968a9291b323649548433211d35debc3975e99cf17c4307941490cb116443248378b5a20dc2c94c818cb2009a63fcb91172611dcb98446188c231fc575846319cd31fe22f8477159131ee2758d1498df07345e04c33986631bc27484f7165d31be59c84eb18e930ce63f8b310a0631ba607cc0f190231ec09a8c329ae7463425590c69ae314642484d6fa65a37026b6d015083643c26b5c69722f1359e250908a9ac745d425091729abb12c4250925a9ab7496420d907c9aa7354c8478191202d355e5ca8b9e9aa7064c0c691029a9b0a4c1564d4b8f561962608c1e3182135162358b9097d700940d78bea8e0f1e1c3bc870693731e0c4dc4d3f940a14aa230caef1a4a11846754b6981ca2da269ec99f098d20de35381f48a0b141425c8836930b42fca2790ec9307260c4c28427087243f25ded5f30bba2ef2698c975082134262368cfc92eb19844ba4cf39c9a2cf224ac5410929108e226844b03ba07ac2114ce586b61b7432c4cdf8b96354a66ec4330832428266ccd9508723aaa4aec67912b933368208433234d332e3d28754935f0d6c4d74cc1a15e063488e4cad983a07d2650c31b0fef1fdc14e4c8b86922522641c6dd0a6d319e95184bb223d31962b985711761314606b84831aa1311e3c1877d0d6a1662617c331185d311611080ed2aa609540164b8f971e2f1c1968b98901738ec62184771015310e54f8f59159d2f565dd8a6908c22f52614c59908a1)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xe6a185c66d0615194e27f85010b6f2ce45bd833116090c2e2ac8593278e0c2cb7283211b650eb62ac83ad285a2dcc6d995d71eb21d421d6d3f5070603c446d83ad12b216dc6d943ad8ab2194c1d6839b0a062cb458b8af88ca7156432985830b8e1f2c43c85fb18163f9c6a9908c8ca72cfc7ac95d68b6f13fc28093df16090e0e156876b280506164a5807d04d20094130826b05be091412082f105fa14c429685af097e1ad415085b717b6068c081810b28f62d8466f93d10706134c61d818487070984134826b1fe62cc4aa885c70bd201ec1c18a4922de5df48b99129228e40c47c8836b00b21f1410d80d9006254d21c1c383085a25ac32987c510d2201c114978e96633fcc5984bdb84d609a413085310d6a16b429688db1b462f6c26884cb04c209a41358cdf0b260ed49e38bed2eaa35362338b9297db2cc460e8443187607d25edc6b50a5a12fc7f980f116c2164c9e38bed2aa256b42f48bdb14924c747318d42949356841148a490ffa4cb43e29205250e495cbbf91e297b72f6c2168d43205e310c19887ba97b70e0c11487fd265a10b44b587c50ca516de29885ad0e96160c2db46b5855a2f6c3b58b328b6f009433c852d0cee38d42989431097e0a8446d85c717da132c35a86cf0b6e102a5f6cff30f9656842fd82290ffa4cb45f68c0b0f8a34f6843841b25092fb65f687c5085a105484a4bed885a10548254b33aece0f846e9494b92961ec2566c6f32a0d252e1dd807d04c209a41358b3317da090412282f105fa2f6c15081a90346040c085894b0a5651ecadd83f11a7a0e9400d8081081a16da4a5c3bb04d20094130826b0a265bdc4a583f107520e9c016858b159a025461d81f2959b00946e285e9159a1f2a5f6c24505fa2ccc03e85870e9a1d2c2c486770cf20eec130826904d614ac24582ad17da09045ed4bed804a26bc69f8d4d2595122e13480250e960a8424583f096670eec03e826904c209ac120824505e20bf45ed82a11b462ccc1f885950a2616bc5f68d3c9aa7031c7984d3d84c209a41358cdf07722cc432e9457088a0d7461dc003085a129c6d54c15a8ae11141ae4bed87e22d84a944bdb855a1dacbb3898b1aee434c5c5c0531a652cce03e874b077609a4012826104d60a8446d83f1091614ac2c195bb0b8e2cc63e585fb159b253c4a84a49a34a46bc8de977f233d2546ad082250ffe4c8c6ad8c0b12a2183c319846f1e623edc7f2977f1f55254694a841b2121253e20a842d094e42722dbc003082a129c785448b89a2132c1d386b50d9d0e5e33c848b099a1b3c2cc862680fb01f4122826b05fe0bf41cb83f7256e2dcc57a43ad9882140c590439785fa0bc417f807d048a098413482df129e0eb471e876b082616d42d981d90ee21e9c192855316ae5b941cb43ad84c209a413582ad075a104c2db85b30f4e2d5c4de88a288272dcc6d98e32875b03c4130826904d60a041d68b1f12a216cc3d384131b663934524495184d209841408b1f075a09ac5b98db3159a31fc7268950959b098413587371a3a25465998b3e929f01f43d8c24507ed104e19083ad9b062cc2190c7b10a062e5218fc0250cf2131c3aa41cd804a19e40e6407d84d209ac03e81bf02a64bf49838241004a0bfc085831f0a6214b4107947b037a05c43208065075a104a18fc07d04d209ac0df810b05fe054c983824504820094190831f041e51ec0de81710c82050c209c413082d0c7e18f852b129e0fc41d08e22929f0eec72385fb07e20e8469e857b08c10c7e0df831f0a2651ecadd432184d209ac03e81bf05420bfc0a98245048250c429596f70cf200942a787550ee61dd435a899f0d9d0c7eb7b852a8533138c29583a1101507363aa877d129d01f6122824104c209a4135866d05fe0bc417e81cd00fa0a64190831f072e5d544a893e707aa354a4a8cbc308ea298a1cbcd8b1ca10c7e298826104d20a8418f8b572eaa3942190c52d0a620b7c71e831f1cb2391c5e98e2b17150a6603e81cd05fa0bc4122824104c209a413583bb05320c841569723072e2b34237973317850e5e6ef92ed072e43248988f9b207645048bb918f01a63a1402983691aa90e5ea2785fb2206354cb3e929a86430eec130826904d60a8446d8e251caa0c7e1908951063d0a661dd8e3d055a0a6472385fb17a634f214cd6f72b7501f60e682fd05e20bfc122826104d24f1c03e82ad050638f45ab82992eaa32ac60a8c3b167a32a41cb8ba4853309a413093c716ae09ac1dd8e5280fb09a413093c7039a0bf417882ff048a090413582df053214b403e8b57032e5d546558c59182a329c61d8bed167a2abc6548ba514621e5c0b2871b016a1a14146407da78e138c72f8e4700fa392c5c5ce450be234f203ece2b0afa15ec5d08bdb14da2c1c03e8b8a9c5738ac7228b930c5a2e52731c6bd1729397e9e3866d1cb3132c72c4e5d9576331c2318c9e9cb33fcc725830b8616350e55d846f198d0c2e1858c438d7a3182185ca310f2e0d9442588d306161af462042998532144c1dd93c716c24f246a1867b0bd2310c72acb571ca726f46ef4c438a260eec7238d3d0afa15ec6214d3da736287c063842d1e624702621cba117ba2c1c5a08bce85330a64295498596ae2e346ef429991b6105c47a83a107e1073617e82f104d209ac33b81cd0f4e1d5439187290e4e) (ReplayFast.packedGroup 6 0x21345a0837f15e60cac603487995ca22847fb841b1ed91d7e178940a8cb31e745a0836510f2309231acb6516362c345958a528a9f4fa463e897b17390e5e87992711246459a166c1dd143108de1ee83df1fb902fe03e860307120bfc05f41cd846e2f5a0b8c171013902fe734807d0c0602fc33d865b16c25ca43d5886304d20ab40e689731caa113c1d081f11b4d07361ad82cd0cb102fe13485db00fa180c33b8241048a153c1b080bf0f4a18d41f281cc817f09a42a7806b06c2091412086770bb601f43af95e507ca07343b8897308a2112c0f280bf0822154c1cb8497132614aa3afc2690a9e0914135807d05be0bc417e897307ea0e841c995e5037e25843af454f85fe1d3403e95e50ab219dc130826904d6180c2a783e5139d27fea6196b2939f138c2ed82df05e20bf4156852b0ed638d42708c11121f243c4ff454f848a0fd41c9807d2bca090433b826104d2176c30182df05e20bf4156854f2596239c3cd896129661564487875f0b0e303c15f89ce8ebf1d7c4ffc9ff160252cc4e7cd57150e21322a7c74d0cee176c03e8603139e153c0f695550891273e3a5874d139e01f2607cc0f18e1273eaf2941112c200540f389cf0f0a1e04a61858c9cd3579403e4e67889e113434783b699d324cc0584cd78e3216642274ac7958e11bc22d8ce8958f2bb422c8ac6957f2afc237845b19ad2afe56d8459157d398e25a8d6c9a97352c33d4ab5aa762ad2572d0d51196474256fd11d09564b5a545ca9915be2a2c09a8ae49c17382c5544e5f948629141958a3c9cb3038c4814e558bb62d84aa88d9b12e52fb625c8bec958b17ec2fc85ed22f11156233845508d22b124f7c9ef08d611b45774e518e3211426adc94f1ab539363448dc49c97310c62c4a3391b65be4519445f88be2a9a70bc0971c2d06de10781b69c8b1a9471ed563044d38ae0ee85ba9c4f0a045ab4e25808a385617e810c9bdf07742dc486590ca2b4422d8cce9017202c2378bc318920cac6394db39b6629142818aa89b67382c2818a3d0656290a6c1cd1318f7140c63d4d139a262c0a6bec4e9149935562c8856505022d5c4514d53a5fa4c1c0324ae389f6140c5714d459aa2108a22fc45f154927565b089d5190134e6049892f80ba030a348c4430d2105de0128d51013605da448c451112224ba692c44f12e5345670a802c9a275e0c59b4bc1978211dc5e14acf99e6344c54f8acf10165afc5694d1394d6299c6f78a5899e729442358a52956b4bdc237846b156928360858a0c8ebf11b42358ad114d22b6c3af8a528a9f153c4d04ca399e6328c2b58ba499e7158c2be8ba8995b0a842414c87841e06f49dc89a498df459ca27925c98d716b46564c4daaf25a6261dc03700823dd2118c2311f351c1611780070bae59443824c2f8916368a052c2fd014930ae05680af0059309e117800719e5305680c93491cb5159669c856518dd08c68bf823123312b0e265849692e725cc5614bed896e43b25edd36526c52e3e0f281dd036d2cfe2ca8b8d10d128be0548af1065e2a5a3ddc7bb145e30bc182832f0f752cc662f8cc706622eb258bd16b0de6459a22fc45f08ee2a72573c46318d52a1e543846f16e20dfc6134a8794a20dfc5434ac3989a2b0c22c8ae695d727bc6be846f171e321a524cd45172527fe643846f154927be575846f1a49243e236846b1eb22a9a43cc37f109905be0b789fe875b0eb40fa4719817e1c62035c77500d521a671392a086c31dcc1b04751831a432a36ad6ed18561b5468a44ffaef653d2273c4ff09ce344a1d5c3ab13dd185e12283d187a236ca224ce3509b9104e253918c80f31964134802504c209ac33c879f0826163422484430b320e9403c8689121d0f461ef83d107ba3faa245c1a9034607ca209c74b0f3e102c34843ad89e21a4214cd4f5053223d21aec6170f3d0a66a3d88da830b068c08583ad03e501f614c818500fa0984134826b10d2091417f82fd06ba5b944ac84130916060c3a84413adca1d34209942d0b7607649dd8469101521a614c87b090172a7c531832b15210a6614c818519920d72245c8690b250d76653846f155d0a6624582990776061403e826104d209ac16f8b610482091417f82f105fa0fc440585130b5e16140b7849913fe0a840d1887929ea11141d2835d0006513c4a8c42d11f5122e14c83bb030a01f4135874b0e9a16242c3824505fe0bf4295848b25da0fc41d094f512a128ee54f8ad50662298a405c4e32dea156440542998776061403e826104d209ac12282ff05e20bf414c85950b262d8466f83f10a2616bc2d693c70dd22d5c51d865914920ab46cc801d16d20ee4222894a949328ec6d183b9182a252a51dc003289e38324a5c7cb289e356a14cc2fd05e2091412083bb030a01f4134802504c209ac33b874b0e9a0a6428985af0b060fc44a592ed12a2515ca7a8443088a171c1d283a300461b3c4b78a3b12d710b400149518e6e09a4012826b0f96513c2fd82290006200c20588c70d9e1a74362494b8542236cadd85c710f31f2ca2785fb12a10a6617e82ff048a061403e855905be0a641f84869a78e2d5a0c2c2ff03090eb604e847e861717ecab18228830b01f4134826104d60b7c4a581850482091417882fd07060a841d6830b03061ad44ac8751a3ca24ac03f85fb08d20a1235acd430d7a)) (q (ReplayFast.packedGroup 6 0xb4c97e826116c20abc08585db2606126c9e38dbf294a151e2d385de89370aa45b095e507760a1ca7a85471b7e1b849a4828112c231bc43487111612312c24d4547ae4e1dec3be84510b3e0e844b08af485a709ac1308b611d520abc03c85db0346162c9e38dbf05a62d8466f95511a961a9c3738b1c85a72d842c593c71b7e3aa415487ab0206042c2ed82d31146122a169c2d3059e151c25e44c9845e001c26448a38e3225ca431c7731c691b8629583a11a7d165e38c81708b2308e4094814283a31b8423e85990c7e08ec1d1862682fb0824b4140bf84860fda03cc1d1017e165c2c88b6100f20abcaf2817d0a56545412188632a520fc2431d4db0c570e844b9417d817e0aa41478b611d520abc2ca8cdf2bca03841dd85db0212052c0a8851b1ba2125c3158985048e08e44e196cd0e3222c40be856509864e6c50f80c70a9d165e0e880bf0b2201e41578b611d52337c2cb8da3047e091c315c64507d239522cbc7ab2bca146c4ea86d48b2301e40e885db0cee19e42c886e10bc2179c090852a8b23098433c81d1017e0abc03c95e505521dac2c8852b10c618ac1b0806b0daa0fa42cb89728c57138c2ac890e8b230aa4af280e10bb6042431587750b22091c1f48e5112e51f3e721939a8c5705440a582a90ed60384a0595e50eaa16344ff8dbf0bae164412383e90c56006c0a1806511ea079405b462b8212176c4e18e4d0b4f10144b9459184861b5203cc1d1017e0abcaf281d100f202fc15785a70b21151e16d8a0f0a8e1014b6a81f48b4f0aa41478b611d521eac66f85db0b2a0fdc32282430abe5544a8a862b121a35522c8c1d100f209ac13080bf16c20abc15480e107760a749e385a70b220aa43b585650502228c5eb8b3f147611dcb0745a7a742516c01383f680f3074405f82af2bca01e227fd1572456169c921407984d6098403c873703a202fc15782a901c20eec3e7940b0ed6218c634887907ee1dac33c85db0c5218fc36782970d5a248c2ac8565121a154c27f81e3264a258468e4923959e02a45e04879a05a41b42d3907280f319e433b81d1017e0abc15480e10bb6042403c880b8242197e37085e680f3074405f93a104c24eec135952105520eec6df940b0ed61ab49d380790502154c2b288a3178a21a432f922d289e456232fca1b133a13bc23b8cf080f31d3403c83ee83a30744289806d10f2202c5b082af2ee20aa475495e511b64f24022865f051e252c12382d119be0eec4bd85cd1246203472989bd0985248e1dd83f1101a248c3488c6a92f70b4466f85db2e52554441b841692970eec3229551101a248e6ad894a901b153c2378b928cbf202c03682af10f25dc4022826111b657945b08dbf278e171c2c9841683a301b415781d12bca0fda177c2ef247514be92586f324a107de54480a9162507460e8852f0ee601b44058b61004e197c0fb85b503b620320fbc1f71b7d074629787750ee21dcc036880b16c2337caf283f707de009c46b865f124654bc4a993c9077207442c9495384865452491ce3b1b7d14beaf283f72bca01b415480e110162d84754887919be176c3228c810abe235c2dd81d903ba14bc1f7844f1b321b9c6d183b890f3202c5b085db00da1484108815f023e05741628dbf13864be412a8e3b27a9202e405886300da0aa415780e104d61e9c3e795e511b6502c3aa85830b8e0cca431c7cf0f35202e3d393a48f9f01b42ed97010d9e18fc11d82468f372a243c4c46f12151b561f88e5b048d196680f84ab214d162628f8d0a80db02fc036820f04d209ac03e95e5037e16245b082f102dd18d66a687ba8a9f1e24b988a99065629b211bc237144901b6036943700f912b65bc8b0306622cda0fbcda90b6904d6225844d0eea37ba036c0bf03ee1484289851f00fa0f94271806d10c60984134860305be5ca433d8b612bca112c1568283095a4f1c609945b02c604d443244ada65e0bc41c9439788de116c6754393802a0124b3741f784d201f4301806d0cf602fc13081f7278e516c2c981d90b6907de03e8603265e005413485ab055a01b45b082f1053901b605f826104d209ac2ed807d0c060b7c33b87a70b564cbc1568013002a00bc14181f709c60f9428f85130a420bc4a0587550ab2160c208806d10ca11346cd80b30f360e4c2378c7318922f0c05489f91a050e4e5488a631596292cb698a8280db19dc20882ad092e0a0c2ed806d29ee1e6c0b18d9b026b2b1c1c986d5026a5bc432c854e826b2cdc518863480db156415682830e6e0a7434e839700da35b418584ab22c901b63e7806d095a18d45b6816d164d01b63e7813515b201b4426806908de112c520968714990e5e2ac87cf072e382c2378c568f9f5bc45188ad8872f0e5c68984ad8cb2254a1cbc397026b11bc2568aa1151a29fc09a8aa2895b5b245a0884d06fe2a121cbc46f1cbd0e4e0348abf08b211bc5a08a9c83ef01f4301932f005e005400982690b560ab405f87a70cee1cdc130826b0bb61f3c2d985bb195e5c8c208855903ee07640ed93bb08920ab41dd82df0482091417882ff07ea0a741c9869d072e12b46bf846f1a1912b67318db308de360a1cbc2ad2e460e5c40582ad2e460e5c6b98225100a200c3e38843095a2b6419c80f3203e106c88744ad9ae60ab41418879095a196418544ad895a11bc70544ad895a) (q (ReplayFast.packedGroup 6 0x147c14c44898a260e842448e2b08a1312e1d087750f06144cb1c4c31997e3d6462f4c258fa21142609ccd12389303e4ba8db88c7718ec49c4c0b8ca2094a603c74520f93016709943297eb34dcad18da497af17ec71e44e789ce4baa279d525143d139e27396812549139e21b843521650786279975b03c2139a5eac0352a0521de43b876a978b0a946564bb18ad22ec20eacc75181a31cc54f81d5165d2f0654284d31c2d2c261e58b091f392efe21091c4975301cc9df8e748ad316042b48ba897732be41988b2c96cb19cc3a392e296832d04a6e8cc0968343cc840818f24f12cfe2b49733177d2cae8af91af1e623f4a58ec74319550ed61da851307712c6e7ce813b21952c261e69180960304ec866473580662472073c4cf01cd16862d0873503e92bd61b580552cb52bce7af84331f7d2bae12c826e95cf0d147004a2d8eea1df43a94413945a104c6b14ae583ca5bfcbf34ae3a32a1a5c8cb4ad9a2c610648b64acf8e522b2e3d38752954b33546b34aa398a209ba516c4b11ac5102e20583b6939f28b44e74aa18b96070254cc48d016d2a4624b82aa940b28149ab41618bf20582543d21b094e4852542c21f00c600b2541c69724c529fea8a8bb30a4d29b63939658949b00942638cca90c7218c2704a37a77e01da17dc3d12a4a0bea518c24720323fca515c549013127664ec95fa8f7317e43dc435b86b6424485c843521690d6e1ad92ab086e4b9a1adc43b08724a9a04bc35b11622da404b4a258bae173c32487bc943f40641234a1bae8a1f0250cc5ed0be6467229cc0312a810c6e3288538812f025c18d43cb9b620f8c1e58f92940744b48998427204d0afe0f98b691231082615f820893ff0afc4ff820115492806366970c81df07ac077871893ff0afc1048b3493ab10ac7b949d1a3ce01fc84949cf9fda3f8c2138f6488bf117cb0b847715cd265e1018207149508261048996902334042b48cf68aa320442a849c3820e16524d6c011134b00742cb499b94622bda4cac4610d7a388a4c9c269039926160f5968892f7160413a496f89e208fa0a7c3e5089905260a780450292041c6e84967a6ae271c295495d84b626940498a02929f32549af494ba4e212ac879493f8cee0eca0e6c06d0399171e3e3800b00e9151e99c85c6839b073401482998c8e1c320e6c5470052191c28f892d199607341f282988aeb0abc02497708533180c72a41cd8532151c13580290c8e24b4665851f0a32098436a86dd0aea53340e689bc8aeb1b541dd82a92d8e125c4c28a4909850a662a3826b037e579401485470a32147c3238ac5125a0aa424b95d304d606fc08582612986060c66583bb0bb61b5436e85df00f60a644de88ef0aba2c2214cc29914022bac236846b15a10a6672387cf0532287a2aec55d0aea33ea477c56f0ac615ec68f45478bb600a432380a3125a147c28c826113fe162c2ca88ef0a8e155c49dc4970551151e2ed864701462d841578dbf02161b742a340a38cee1d344ae40678146019c31b492389c630c21ccd3331bad037e06f83989233025c650490f885e337229dc2f5190513ee27d853a921b0b9c5a048f5818251f21d5c68f075519a63348e2090f31ea460248698e62371a111c22312310d4e2ac88d8844308844b342bb86a60aea1bfc2e506fd1f2e0088a2a8e2f272c4cd448f8b9e123a370c1e3127d006611080188d5b198c51b46a98dba26b2348c21f12750e561ca87168d030094354467f85be2652320c67f0d021fea2f3d4bf15c6388a2d3c2471cb60fd2190c32116ad165e1d28e508b231dd4a8544ff848a0fc224dcbd5177211dc7494449a04212ac8544299818e0a12143c6410379037606e84e083ff1c6422741858f4e07fa03ccd351bba171a014c06d00f2176c703802880d74bf498389d1037900a603c8029286201e40148261041e337c5b08ea900d636fc0b9945b0c42009c123406b84d601ac5b08079055e00a4a3d828704c25794081810b041e176c507829919ae06142dd93490ee60b4c16d41858562144c169818507d211242fd87ca889311243e58c0b044e1ff498c8de71a7911264a7886485a7090c9d9429984c209ac0358079055e042c01495e5020617fc1fb81858bb60aa4289824707e20b44a0685970bbd01ae5b08ea900f20abc014947b0206042c10785db2aa20a6432e93030b8e17fc38c801b03e601ac6df8a0d25f2144cb88406b85520b3c123402985520b4c03c826128d609ac15795e50216176c0148449052625ccb2182870e6e040c08583bb0e3205c401683a508a61e2c03581a9030a126a224c6790cee1b3c6df86e5141e179a014c07905a60aa4130946b04d619e433b8737055e579408183bb0bb600a414986ad0d664c3ca7a8449260e5cdc24dc52b12c2074427f44498552176c03c82af02060b4c33b867904c251ac01482930d664c3c2e3801b29ea1ab4391826b0e6e57940d4874d0bb6126c3c581ed0b3e11245fa449b8bae08fc2ed810b02061c6498183bb12de1a440e88879085a2d348d58fc3244a17ec02c8c9883a325942368a88805336fc0e885e1005253d2169c07904d60b4c97e826116c20abc081810b0bb6126c33d95510cb605c4a61802d1b7e16444b9449b80f209ac16992fd04c20abcaf281030216176c2ff849b02e200b412382390da9126e2e6826b00f2) (ReplayFast.packedGroup 6 0x32ec3e5842f25a21fa4287808f222214240c1926d0e8a50948c48e6d258e03dc96689ef02931fb4a3c40f781ee1f2a047c025008e3c640d894250b2a164cabc8e5701620434344808f011608440a488b102fe36fa287c2670f95143646d80b08a131f2c28480f72599142665d87cb085e4b443f48047071650942ca85932312144c2998407258e55e49e2440790e2227c43d40f78832462401f8419197610bc96884b50fd217cc11488050fb6223c25192c728a2509420386eb0dee1bbc2868183036a03ec07b926d019614243a284990b0a1b1a286c3bb2af216549e285a9097e56e42874407a8a20eec2f982291006231c402888f0b82101c3a2920d24da5c8c24b81b50a8a150ca2184bf0a19128e40188c7100a00fc35184a31a3d1fa620c8cbb0cda1fa41338a2c8fd303d40238f192af202c4bf88973196a1e9c3f4886528a24b1c9d284ab021a44423e5c43313cd1c9e19d89248e43006c3e5448f8bba123a2adc55b0e411a3e0128d368b2f198c30a456f806e33aa1b9c3731015007e00f85968abb15bc2ae45e58bca1a3a2b8c7a70e4d08162b8820492330b7c315420993fe16a410440e981d224620bec20b02f920de41b8594941b041c506454d804a3752187c7830a990aee18782ba98ff22dc6ab4beb8e6e31fa492c02512491f2e00f87ca891f179424746e18a261b822cbc0110b2d0a1e0128286974317ec72247059cb61c1218fc31f0eb11a3e2eb868e876318641d84733804a38620bfc17f0e665c9a5a1c46f08b6326a393c7272e41264617f83491a391c8636e85de8ba30bc44c843418b0a0d043904205840a13f42e849e5885610a420a92d291c3191447043ed83f207ec0fe8a44878f0fb41e389e48893112425284b9203928ce2528f8293af5ddc25284b92189263e5a18a4708ee2d1249cc4b515bd118e01a82291e621ff42318d6e8fc31f84a3a932e923b25cc3f0938091ab0f842f8803500a65a8c11587ff08de334a248c0c707be1f02229c51509211006b3f882b08a61dec200435d8bfe5b5c324835d19bd218e063891c8fcb01fc57a470b871e4d7c02281b11a163252347c6df131d11fe23f88628c234aa480483c3257d04a609482d489c3138492284a72459138625b84a5245112760d88758871f127417e838f04ce027c04282a8893b12743bc81df09c114460d885b8893b099c24e81b10ef209ac4eb449d871e09ac001842b08523d3a1c7c77903be0e3c2888153093a13864a785b8893b0e3c24e851102a62fac003822f03da07c43c380450a6214ac1f2806509c2038c30896f88a230e3c17e81df0ef216ec28881e7093a07b43c3804517d6258426e8a3309be038c1d48611815a00b2288c0450715127617f838f893a1c2c1c78e80893b001c117824703da1de40ef8787071e079c2dd815f1a4e4cfc4b043998e8a3d52166cd651ea909961a483471741083611d8e0882b7083408382650606056c10685db0682532c9f180af09390a6e2ed861084cb041c28e852302e608341a094cb03762b9c24b829b073211942c5872928d6099449c429b8bb608341a093e3299602bc24e87e50a3a05cc0dd852315ce125c292871905361a3c16685110b150b360b987a50b0e1ca49c382cc8d1f1dd43be868f088e1a0446a4d3fa53e12ac88342cd859a112a69ec69722b5244e10f8b69059e244c0164d3782f64eea69ac58114c91c0e38188349a3f1a8c720463b932618ec4a44d1d99aa2522368c7a50da1344e2e1892c9a1b03cc5874d0b82a2052c6e84861897621823dac2dd20310b0616081390f6a01da67dce9b08c6074a67bd775114133ae1ec8c38920b17c4ab883cf120933762f883cf2bcd334636e80209997309cb4c464f8ca2193c8f54cb38c264c1c16d4b35804a1c4c6084a93984e091a315c1ff039a322c07a9431152614c4295862b07e12a4e1fb8ab4934b264c55a40f581ea0d164c9943681eb0d3454985ab0b9a012407a826f03fe2694049930b068a088c02d82a1048d26961a68a2d0eb203d44d2826e9617294459a8b0b295e2dc2549c34d145a03d41378b8f0eb22696a5b8cca81eb0d349a98a2d286232b4a2885cd26b603d41f2877f889625ca07accd1069a1d640d895b526a607fc0129431271603d44b0871309ba5c8c15640f5869a56d40ff938b26a632b42e6935b0bd21d64a1294510362069405680af0ab228b401294310e6e060c07a8713264a25ca07ac025092625cca5989a5089e03bc01680cb052a0a4407a91210832443a07ac2af05be03d47cc877f231903d666e8e4901ea3d644868cb31525337672482271c72252a668c34d26a632b42e6935b28a21d640d88a2d19a2112c22783e5287507fe1a681cd0eb207fc0d88cd7848a0aba0ffc34d039a1d645168025286209bca5b8245055e040c08581ff12e5335601287a50c7a190c70c4cd1a86225ca665d4311a49108e4b983a1084533060168239053932262378b7096b32d6c525847716b131c66388477153d2ff66918c8915d252bc5fe41cd869a50c40e68ab4912322449bb463b804a18ea656c0af265d32868a9841f22b932765b996fc904f17dc4134c4f87120e2c2e58c4e9933039c0f9406b804a01aa552caa51c21320e37b8c9c98fb4f141404c4b8216012a443c36f110d1226625848898eb0924117827898df045427a939e98af)))) (q (q (ReplayFast.packedGroup 6 0xeec87782290f8213de3fe932d09bf116c6e0422ba02a0e3c21990f880af0e3c87c80570866405202bc38f21f21a5c7be83e1217e00d424a90ed008e08ac02b87ff21de4c8c2de86f326a243ca24ac38f085643e2231c3c32cd10e66a99936109ee39d21c7c38f04d640521c7c345085a43b21bdc0250f4a26a466a8ce50b8509d6a88827511d203c445e43598d4612ac06995b68687157c31c430986862b3a15dcc770ce631ca144cad50ce62b42003cc8319da455a001c007045e0a24001824683e3200c4638d1e83cf07042e7952883bf24044ab4159832e0aea001c15903e20e2c001415982b20bf40f3800303e2003ca1b877903be0bfc29685b906120c6c26583590512000c023837b13c6150a1acc2890006011c326837a8613000c023802f0512001c7998f2d1ad236ac0f6c6970dd9079e3bc81df0b7505660ac81f10149022632b808882b3000c024828903e207b40ef81e702b21c1c5b942cd8bf61422144c0032aba07c61ac8245059a07c46a380071c62183c1cc8e370d2e3cdc133825f1172383470193670ca237c20f8c1df000607c4166838f03da0fac0ac81e70f0e0f9c26f8289115507c61cc82cd071e0eec0038309044a1ffc99181f10c1e17c431984630d2e35ea231c3990776001c0f8860f059a0e3c18482250ffe4c8c2f88633100a1f1c001805308c61a5c7828df907ca18740f341f187760e64166838f0512000c003878b03e23d546f98d75092a04ec0f383e508a225ca1ccc2cd290a000a166c99307320b340038dc30a1636f43078f37117e201cab88d868a170e6416683bb0006001c1f581e7048a36540a08d87092b17dc6fe4399859a001c02983bb0062264c1ac8245018e01cc3e487b3117e1ffc1cc8f55284e38c21ccc00700a6183cb518f371c6d0d66144800303da1e1cac483e707d6191c26f81e72a422582166cd3b13261252144c993051207c43c580030ef2077c2dd83e508a20fac1dd8359071e4bbc2f485cd26ee0e64ab38007059a3d5471b8f0508c624121cccd471aea35ec6af830900ad0b36003850b059a3bfc7188ebd0732118c413435985121de400181df0b760fac1f283bb06b209bc6a8837b0a861936285808e8a87001c0298dc31a6638da285c0070c1e17ac79b88bf100e089c20c8e1c86f7351c6ba8d7b1abe57d469d42898ef2000c0ef85bb07d6001c1178289048d0db6307888685131de40ef85bb054a000c1f283eb04ce4bb4144836d06f612562198d7a86f70eec5c5800686db370c6de80571b3d0a2671b84331b0d098e2758d18810b0fb4b78899a800725ac0018263071e34ea001c00306f60db4003896b010a098c1c78dbd1b260f6c14482a51b290dee001837b092a01f4135842d1b29125616f836d2b110dee1bd836d010a000c00388fb04c638141c78dbd1b26370c137860f0d4a092450b8efa86f7000c1ac809f0a1635445fa436d86da25ac042954886db000c24a85fd00860dec12282291006231c402885d0ffa208c326836d0d1610e41518003000e34ec6c98d952ada1a9443f837703ce150c6d58d9f1b6e549c0d98da28d1704c40018439000617f40038d3b07aa37f2326c00306da09a42168dc2892b2544001437b86f6098c0018269087238da1bdc269000617f4131822d100a1f1c3ed836d048a17f40038cd9087235ec6fc80530272373cac3837b179101c609c807086db027c1c78262862b1bd473a428d8e3211320c7c18f21f240940c9912284ef014c14686f304ed0a361f1861c84ef4efc4404233897617e45f3421d87b60872041c4cb0105013e2f986a5006608cc43097430e7e1ce442b885f10b21f74027408986da0224a49421d808212ec11941d78a82035a05cc38510b24c8c42d88c70d8617149db4083892a008c445404f8fbe23dc0fc88232bf20594afb86a501a2087425d804106d223e405c83150ca21fec02787cb0c120a32027c04f01061eb205cc6cd06aa044c068821d00820da441f8841107a20c446e81d711663a0cb2580b90c121a4c32682770d1506460b2951111e63524478888d009e075a0c7c18f0322063485b418fa10a063c940480ba4fe1d1497347e99fb21d1480347cb9696238cb2547b9897224e23a1c1fd2b251bbe25a8c1e84671ee411946ed87c2218a363c3cf00aa2ea22e0c5ed0b8117be2f786a50b831d1c25b85c08b8f205441186a518f11706362941711c9150e2f984b70e861b12299c1632775121e342827e85eb0bd438a440785fe1c321a0c43301b340f4047842f216a0364855831b98364cbc00980151779036606c9023007e10bc85a85f7080e12ac299950f100a200c3ed88c7269a1bb4bb040d9885e42d404780492f4a16ac1dd85cb183642ac1a0906701b20c6c0d9848721320a947b89079006a0154a8295ab104a04c415890531b4608fa243c42f216a023cbd280490b56306c8558341063606cc83380d90d4617341f28f71216200d42508543090e14cc2c684110b2638a446d45438bee56f218dd06721060c6c6289058863717dc18d43418ba6023c33680e10546420c3a285430b82026c06b802d003e1dd451696e113de12241a093a52e81170633682a304dd150e999826e8a1f025438c840e8a1300fca8795310b8e2012038d531001601c2047c419011d0cf606995591db503de09186ab0679023e65d87cb28a2) (q (ReplayFast.packedGroup 6 0x3060c1935b018203b44e984ab2cfa2b62076d34d0faa4cb4076918b233a3e7c416918281db12acb3e40c1818203b48c880ff1af20892076c08f0d2e34143a2841924d1030612f80ed2592464495c92df200247c432b82172c8a089423780c081db03bc45a88c1011e193c34b80ed0c1a4dc431740ffa5924ae496f882d200103be047864f0d2e03b41b5860d01de34bc3fd8217227903be35d86b91a5103b620c92ac81831ffc991880706d6183431786b90ff102de07a858a805b00b405b81b50b0a06c497785d3008e0edc060897308960a343be882b01da0ab2060c047005a123404580b7036a161c0d2858503624bbc2e985cd0ab20de41fc8c1d081e143c18d8447018203bc14180ff013e0abc51982df0dfe52cc21e86898d7a27ba21ecb590ad210f4436886f1062214c104965d2b2630322b4c9ef051219cc68440ff811607ac17e80fe891b123401680b70b0a51442a8c14f12e50b2e15782ad0f160b2c14e448d805a509405b87cb036a011c12f93c7035606c497785d3012212f444582ac816f00b497785d3284a011ca2885f91cae02c475a957904ce1a24045848d107a1b5c37080b70a4204bcaa782cb055912362d780b7278a146c109402d808e00b42fc802d0b56174c2e79451008e05d40d380ad091a4f2407186d70a26228a246c1752ba615443be89ad145100b6133802528a2011c1db802d091a395c05895790d1228444bb808b0ef61abc9e286d7293e144c109448d876e00b432582670fda25ca016c25f04ce4f1c02383b701223ad449994230b9a173c448877d2ba600b424b82ac805b0094016848d0e42330415644d189a215ac5d844d18ad232f2044c21b01110ede1f2945107ca2c3c53a8b4b071600440098389001e1f4ca1b85cb076e13445a890ad08364b24221881296a30f9455a4b4b87ca50dc5878a7516962d4421890ac96a30f940074b4b961e29d41f2800f25b92c3e1f284cb189d2b7e3ba844e94eb0f94a2883890716003cbd2955f25da172c00883b709962b7c53a8433206d29d65878a750d2e10ccab887ff19ce4c8c82685bd0dea09048394b0f886642aa56fc3e5001e557c1c580110712172c1db84cb28a20d041f08a7588663daa530d0011f1215b480449fda5be0f8480044d588ca13541c649b1936227f22f9c5fb0be6466a519d5790522344250bcabd28b62382034c06916a2116c5294a0d9fee106480349ed88de116453049cb9512242c23a89ca937f26fc39c4317862e27b23fad531100a002c3fa46038c06553c8094603941a438c21990eb0c06106c21890e521d24ec4aa84a0d885643ac135842d202508362ed85cb0baa08324ffc581161e50ca4edc6a52e8526c64ed82e7136127f66048c36825308e4094418d822606340ef49e7932609ba4dbc5ed0a112686379803f2a1e518440185c5118e3de24b7c5a50dfe25bc12343d793420f641eb900a93434aac1f18fec933707d4353878c824f4d2409349759942453a43ac0352e7515b601f856c90e314b46c085268adb543c40287db0ffa21cc43a88710ada4d32492c05b124925ae0228239025a4d5c355822292bb011407084c92e81256e2718bd0832f138ca508b72809f065c0274191832e06424a8c197174d03360cb80cc9297065ca8c4949832e5242457c197115d1efe0cb87be8edf065c3b748c5832e231249fc22316e924e617f8948893b06bc24e4929a4a61a5c9284923a86214c242ac92316de215425b911c911f223c6618bab0afe3292447cc6513fa32aa0dcc58502ea083c0dc45f990f614320f3c3e503cd02e62fc80b8894717ec251476d8a2a1ea43b64507911e304a276c50709da2d521b0c0a306c20082492c05f04720afa489cfd108663d82480d02d0866457247dd14f0872457247cc057096a252a377c6ef00ad23ce7f9800f1ffd23c612283f491d321ac213843909424a3a45ed74500e922ce08396b891631494181829891572fcc2378a74914b59e41ca89fa805b00b42468910913f1e4ca7541d383a60154ae447b9a22e1ee244bd39714663e1a3dcc7b915be129488a488f885a10ac82a47518dd207d207bd03d0ea245aa001c00301ed222e0018d9c8723000c1c8470380061c0a443c00312250d76001835c90f7000c6854835800620d242dc003181d102e001840a90b3000c5e040e78006039a2d0c0030b410afe00182be9083000c49f4079800601e241fc00312b920f60018dd0906f000c5064825800630ba1d6c0030759204e0018c6a8917000c2454181800606023f9c0030fe51f2e0018928861f000c18747b3800632023d6c003136d1e7e00188368f1b000c698478b80062da23c3c00312e91ab600186ac8f0b000c4d047798006256a37fc0030dfd0ece00183b28eef000c44b4081800602022a5c0030a951cfe001879e8e73000c3c6470780061e12360c0030eed1afe00186be8d57000c3554621800618822d1c0030b4507d600181f483e7000c0f944f5893e1b0428084f519dd1b063608b628daf000c64c46938006068451481a701011a2e1fa93408c9b485490e914d1f82229490d45bb800620d412d454f8406204a0fcc1f92ca9150e8b6944f24c5142e141965c892b0844998438f85fe0cec6d6422b88de153a02bc05721ee090c02b90f7092a43b4115838f21f242fc2fb90cf1efa00d402995df0dae) (ReplayFast.packedGroup 6 0x53143d9878d04de399c2cb85a08b0f1b7416f85870e11166e12e8c868b0f01243d487a5008a005c00980111452165455a899311b115de2bb8bb5171915c616f829905be37ac3e8804900222ad4bcd87a901fa1db42d2840b03ba0bec612962708832d0c220441791b2554420b456f82ca166a2b1c7a9128d1586b8086ce895f00a452644638bfa118a146c97119b612d4883421daba6368c4884191895e2c720c4c5db051904ce85288d917e2216a01ec6a5007a0da421b80d1043a21843ef89db11ee215c0c487910266208c0c895f889ef3e7ca278fec89df14c40f4448d99aa24e2163c3e310d507c63c9867312f501460f8950e8057420c2f6906b128640bc15482831ec605041f185e3006a1394a828dfd100a200c3ff802b0c1601443e38839264601dc17686f9040e0b1c41793bc86870d0cab64453827612d41f189b684ef0f8c13b444d87c6220215bc4cb2b761514a9485d7056e549c02e877910490d0e42f87c90add0c2e30c82b681472f6c472402f83b607ac983839080531a0c0ff80290e9e009401780a3139500beaf2834303fe246433c86770e9e00943a6874b0e6e1afc2e186eb0d3a368cbb8802f061654943b68ab4868707fc014962708de291c54d82e1150100a63a7874d0e960d0c014835d048e5c04278868086871d3c012874d0e961694b80834286170c2c1de443d8c8e3342208ce5b07e10ec6a5e8cc483ff0ec43a780250146264c21e81ff0a62264c0ff943704d60ccc21e83b10e9e009405186790cee1d343a581850b5e14b420894f500f21e1400d8599025a28920ffc43d0c56264c0ff83b10e9e0094051826104d607a42ac9437089a1bcc5c2444d957233146308baf19521e8405496db18d22c7c620444188b22ab221ec993087a38a455a443d84d6264ca1b8333156a1d3c0c2821100f2052c15743c58a622dcc0f443b382fa07145cd43b1932650dc3a6874b0b4617fc32486eb0e9e009439b83b10e720d0c34e826b17ae2d321d8c74d0e96168c2ff86490e9e00943e8884083ff1d343a583bb03fe0ec42ff86be87630eec21e41ff877610f40ff876d2a7507fe1d881ff07761f441d995250d06368c291953a87671d3c01283b106860eec34e94370dd61cdc5eb960887630eeca1b874d0e96168c2ff874f004a1cfc39c83b30db607a432e83b1078910f6a1b89e883d307a47e5440faf3639820f4c40f03d2493421e95df081e4d74135924e887b10f422087af2455110621e924f03d249348ab85f7077600d41f38243246a472411487c109ee46b221ec26b081f103c4c9840f20ea10b4a1b922a881f4db483a41e983d2493c314843d07ee1c4421990750832103a21ec1e9249e1c44219907508564d0491541e9a6d6264c38880c704c209a48ab91db243a17c4216807f03d22d3a0f6c03103d9103ea11923a856f0fa4b0641499a0631cc16f962505ce2d6c106814919fa0b14be9824327de0a3c62482831ef626045e18495054630142074149ac4a340c63982e716b6048416f8ad1040e1e740a48cf12cee1b9ca8a8c49115608bc05a82b6881f56d46824149ac4a340c63982e716b6048416f8ad1040e1e7445580b5029227eca1c8c49045e0adeb8f8bc306560594bd782b710921d944a4414995a20524110c473194d05263b98d0309de12fc2d48c7305ce2d6cb12967902420b7c2ed88e12e3e2f0c110814906524f742ac85790ac2388c6828cf9080629b2110c7830ef616a4147849718920cac9ee85611c4619d467c414998e6340c1738b5b05be0a9c32285db02920b144e3812914420af4711414998e6191c681879d15a218a461196250292138c06488e310a60c4a0a4c6471a0658940788c730f3a18fc32293a1029231240838bc303de1564a248cfd0af2103c68241498bb60524191872d0e6223820a4cc730c8e340c2ed863f0c8a103c6828107157a0a3c50b8bc311c20884b1283310d5a488ca298148881f264c399440d808630ea01fc041007e581a04cc89b0132103494b8cf503e50fee38086fd13350d3e6018a7b16fe066c5f242898f3a1e5c694414d807e350403a41498d1215a207fd55f01df0edc1dd838b11e60e24a1b80150b9e278c9e28499099e54ec229857101da03bc35e846908ce2bb2077c469051103b6234846715dd02de05b8aad15662aec52f8ac107f60cc42199384816f116c5d18c970ed2327a058c08f25cd00b61db80b101da099c01680b701de3624af285ab0b9a4d6c0f5844d04be36241508dff093a053427182ff05e20524012871281df099c07680b1008e0edca28802d016e4bbca4285cd0b9e0bfc17882fd26b61d6412f802509c603bc24c828d01fe37fc4b98513029301a44328149069e1af4563434f872e2a2a0a4cabf0ac615ec563890d190903fe150829d12d2530c107834e81df040c6b080c1041e11344b940ed84ce02c4aa68a93055d02c6023954d076e3ad4abc80b104d6022ca28814f12e6144c290851f2d3203b40348865157e2b1c079890d13da2e72060c08b19d102de01680b70b1a16bc2c980470bf25094a428267008e2b2c39480b1107a022c16540b7805a02dc0da81b1005a4bbc2e6935b0bd25094a429451077655341db851f029250c407680c1007e00cc7cf84191f2903b6076808f0d2e10648618f81120a4422076d113219a44947c484412219))) (q (ReplayFast.packedGroup 6 0x27c3ab85591e111836ac08ea68ba33014624402180421b6c2e8402185be0484b8f80211785174616f897d16b60b9c68186dd02da0e3c5e18c4902ca0cac1888d0506925c041bd4311840e1c6c188894910910ad6a19884903fa0d446028165056a1efa010c38f0dba2ecca048c4904860a0c60280211a0905b6639816d130225f20b6c34715a222ac05a85d11892081c2ed82df09fe2d6c48c82e71a0a340c30683110e361b74424952f1032252429d816d19f251ec67e84730266329a2e8c3470ba118361948331065a2f0c62485d18c1a041c0ad85d12c49183616f8dad12f908861108cfc87031e5c1a897c72cae1b2c2f68e9b0c1a1adc45a9323265a1fec1c088a90d0e231216bd02f05ae420a39fd12f1f32218c8ca444d8de6113239acb2d180a2c82399c60107ce5eaa398c7250e46344a396c3a102f705ec1fa472185060aa238ec2110a2e54221d8c3b115711c46083815c8a5317dc09d87f52dd50d764c9835c85b7545437f943905b614a429681db0b391bfe3b986dd10e114ee05780ad0a751bb61d093328dcb059420e46e184062664ac9453f82ce02a4a8694730fce1d74449853e8dbf2b4c52582e7153d1b6e05a88aa8d7f267423796248c33173c2eb87a50692255418f861900511aee6308331175d1ae635c847308ea2dc235cca5308e22942357cd5d1b911ab62d08b9c895f5ccc257469b92c207a2346ccc505ce317a344c51b092d036606c90b88a9f27547b240c985ce044c064854f29c21cd44ab42e5848a254a0fcc2e503f11a0e3a981ff0ea91a066e98d772a0e434a2bbd4cd0aed16fe37a900b0272449229bd4332c6250aa27fc1070e3905ee01683f082530cec14785d12e0604a4022817b0b7e14da24ec5d513ed0fbe48380d6875336bc340407d8de62f5a012c07d035e00941f7849d0d260ea224ec10719290fbe68d8ab487530fbcaa583f480fb041c64a802d05fe01f408381af004a1a4c27f852c80fb01f40168103035e009461583a909fd01f6613824500fa145455a407d820600b403e85db034e0684615849d010237b47f98ac71cba1af443246819ede37ec804467f84ba0aba33dc0231cb119de306860f239519d62ed8e511cc1195e9d086208c9f535c33f81e8805700ac84045e5818e249a2b6c6f52131151e2a389fa887b0be421e44a5894a15b2095c12b1b75047e08f8156862b17b418a448f88d22d0a144c6df091d07ae3d082888087010c43a40e783d6039a00fc01d003d0bde2e785e4841b0bdc106442388462ad22a6c33b0a9918ee02387e0843f087c42c417982f22a62187c775061d18be01886ec8c330d2431d45e989c62c22076c0ed1a85178e2588df48ba7011443d40e783b6039a2d7c9bf139a1ce216ac28f05a9165e69e915c8ae315c4133826b250515c68418269217115be88d86972231151e37288a4895f2f4c59f8bc6883b50cc198947104990e561a4970120061b941ca43918276180a1a9c04907210d3e379923685af339c822422b8ce6227a099c64713ce31d41234017809201146258133002e004c0088a210f360b5c149822a85af0b7c1a982430022005c0098a21095e04cc024804501e20b5c372834f07f609842a3434f810a18a41948349069e05242cb85a1083a34a457680a913fd10762d082e7051215f4529856f164d0d3e1a48329010a0d3c20e82e70ae211bc51f45718d0a2f34237970e883b0ca41a4834f010a15c413286bd17310d3e042834f0ae22e7a1a7c5a910a2213c3f788c9069e1a1434d846f0ce62bc2115c01505be0d4c1219515278a004400b8013144212bc0998049008a0a8c11582db03c6012402280130b5e264c58c841c8b5f012402285a584de151e6a890a4883b264c1ae85ff031614b433d8547083908ae3b9877b0dca1a041fd82611aa2169411589d88b4b2e4c4ec44af867612ba17dc3bb05f512be1a982430266042416f8ad70f350fee13789e72fa50d4e084835305be091c1fd823b0092011400b84af0ac2181413782df2e02161e9ed90a480f301e406b826e895f04cc022804905be091c11783fb06a6312c16f8dad101a26f404280f10b0e165c257846f14b912be2578c91155602a44a14597991e12bc5ce45878b52214442487ef1032161c2d0819d27fe02a454a45878b0e165c58382e717b9161e0ce819927fe02a40e5848714dd0d4e1fd82df048e08bc0998049008a03c400b801300220ca41348349144228a419d82a3010a4d5c1a985870b4a16a442888490fde20640ce819927fe02a40e58a6f090e2a522d4c363277a0a222d2c5a10b2e2f1c5838bdd0b4724345e745978f2e0d8c42588d30b2d16865ec82e71605165e532846f14b5161e042857114ba11bc5ce4571895e323c2378aaa895f12bc63986bd191912be0f8846f15190fee0088133002e004c510879a82670b7c00885870266091c11f86d907f61ea438443fb80920b7c2c381330daa2ad2099c647156a191c2b885230dfa1c04321863d0b0e0b7c0248045002e005400984af0f6604cc1fd90a4895f26441a484ae82670b7c3d98597054604cc623868d11b257cc8524597855209bc3fb8597052e16622c3c57105be011400b801300221b742c382430c7a190c3238701121254545d98e0f03b607acb0685290b720a8c2d082930b860dec6148ce50f3e165c13745a19232) (q (ReplayFast.packedGroup 6 0xb7cbea8d811572297c55885590b062abc0fe8ab3072a11e454746b9a8621e9c35b86b91b02156423796d905be2eb405496db072a30fa35cc46f2ddd1ade48a86b708de5b8a35bcc5f08de24520fdc1fb040e2e5a34dca7f0d7d00eead48225112a00ec84846878d7e17a231bc6b9131d18c6295869a8c3701b412342ddaf5a0b74225460d80da09ac815842d228e579415540518bf60142305c02119c611c4719440f8606182c323840e8c17103c292870c881f103c386840f0c0207040ae440faaba103cbd288bb0c720edc228460991b624fa2f4c1e10a4e07a22ecd2b9095644322e8ca2300ad13363b984cd0f5917162e28f7f096a3f9a2e3cc67096232da2e2c4b11bed1586a8a849729464f122a9c0370709136e65f84fd1861136631e870c83c7305426c934909b61b8c0f186208a8f0b94296450b8dba53f227fc08f2c69139655288e92e910f2e1e585e92329131658c81e8891b26ec12344898296054441a89250bb1037608696f901ba14aa21ec5eb2656209a1dfc5ab0362172c2ca800383620dc49af894f1cae022c657800315be0ee21c0c77911b50df66d68b9486c30ac472d43518c02186c32443338ca2171a18cc31d06320aa2193cc5b11b10c4e101811306f90c4618884330862494a188d07b085e41da15ad1872336109c81d41ff96ba27ac0ff85ff056909ee135906d229e00ec13091d900fe09a44c98fc31b9620143e6827b0622031c0554311a42a060c0c9922d03fe164c4f493c70f7509ee135906d04d2485413091d9229e372c40287cd007601fc2ff827b0156064c91681ff056b5544199427b84d641b40638fc2844317c427285c50d8506566be8a5482db23ec816416b8e6a2d220b1c90f031d057e4c484331281056e275850315b90526490809116b904ce2d985b50ee65c1a091c34704dd046e2378a4682330efc27a4117806a33da088c1e503ba24c42a9403f807e4302087cac700d2116423782e7153903e663e828101c62152001c2110a2e000a050c46f004331cc050814902be02840a48ad1004225f2053c6430e19028656881190db603e4681816d109a20c4428811119e2029c1a88ad102c62f0c0fd80a12f0a329c1628c23023652640b5828302ca059c624832719f1028607c8d030f3a05b442688dd022233c436586fb0c5220c4053816317860bf4050815b1a0a52641a4872081f3057c053c0a71a060bfc0538d030bb603e43d283490e621a0a07cc163014e340c5ad811119e22f0c5688d052c6621343f18c6f0266329a053cb5b06a2058c5e1816d109a214441880a7021e03e4682411186a2058c5e1812316b6045c681816d109a21444188111014e03e2088c1171a0605b4426883110a2048c5ad83511a0a043c053cad102c62f0c0fd80a705e20442087cb5b15a2058c5e181fb014e0d2408781119846044c088816a822f0bfc08b876d19f9057e08b979b19f9048e09182110231048e08c851702460bf40af416d82c61d0c5e141338c8e04ca0b1cad11a12058c682898116b605b41dd85891a0606546788c7305ce1e5c56882071412282c189884d10a61f8c44188dd0dc250d402a8380832b1224432416d95a211a46534163a862046667e811788da2b42087cc7311560d5c2ed8ad1040e02d40878b5b02c6340c173959310a218ac5e18119022e05aa0b1c7a5091a10f439880290ea9043e1068c7315a2081c17985db0a8e158462489911a0605243ce959310a21fbc27f88ab17861a1c08c832b048650e408787568233058c0b296611891045e68182e70406073c0e4811519e25454b3b86e7045e22ac624832b2df6212440c89490eca09fa088c6db15a10286568963301f22d6c36d80a081f32134418885106622b441038351014e03e461186db02d6045467896770dce0c4462440f99092081c1a881130db61efa053c16502ce312467c833b0eb6120c2858c22814358cc42688310f3a056c05081c902ca059caec8c4919f20a0c19340a18f3a056cb1988510fde0cc4568820706a205ac0888117023633c4050819529e203c444c8cfc814304c45048a0b014e02843db86370fb203e40cc8579000e145c67e4111822204645ad815b8ba2308a099cad10bb61bac15a8c731a0a081c0b681330f2e31241b2832d10a221243f7815b068e066c5e1415ba442453444a85f10ffe4c8c318860b0c12252a099c16d0bb60ad468286eb067604cc5e1833104f504ce1c78c23067605b456882070bb60ad4682879706ca212440c884d10621f8c45580b502b62d6c1108ca70c1a333c0998cf12b0253ca099c3a11ae21c4c0994221877631bc110887919e109ee910914d112a1ffc991895f0b7905b656888ab016a081c2ed82df02da05245e182b51a0a0cc413d943312fa212436e838f18921c6c0b28948856b322c1a4836084f72b4445580b505be052435b8c23056a31241239433109220644558c23045e396c13c84c5049233c40bf811b04f633e235bcad1176626a435b88aa829305b45e182df1a060524b1282e70f3a2d6c2e8c12115a222ac3438d050d6e4fbc16a82830ba11ade68294331092206442887ef016a08bc13c82490e960cec35b474b9a0a50cc42887ef1a421ade0cd8c488d0f02d4b3c820d040e176c1a485470d9e312419581652f5e214442487ef1032091c117827904fe09243b2826f1292) (ReplayFast.packedGroup 6 0x80e9288603248e12948ad414792f2292a064c0c90a9e10cc7f64145a8ae13d43bc41138a8256b4add85dd099e515caf98de309160e02064c42d0a9d01ce418965d0fc6044c101879d11c61b341aa8145028e580c06480d100a600cc30785ed0d4a01cc3e188230c821fec145871f118908d648b92ed046a40fa2d7c43125cd08d684d90b91ee64e0c11a440d8b2606dc2c54043840e299a01fc40d008600fa2cccab50e5a25ca2c1c08f25c915fe2ed89668913176c24445738bb61cc22b3c5db0cf5157e2ed85ae8abb176c68a41298bb604a210ec5db043914f62ed8a168a77176c61545378bb628a2287c5db0d2513d62ed850e89df176c470447f8bb611fa276c5db144113ae2ed89c089b7176c32f44d18bb63942264c5db0e31131e2ed8836897b176c6e2449f8bb6366a247c5db185112062ed890288fb176c4d744798bb626e2214c5db141d106e2ed86ce87c7176c2e143cd8bb61a9a1dac5db0bbd0dee2ed859886c7176c2af434d8bb6131a1a5c5db09790cae2ed847c8613243468b96bd17950c0634b834085830114bb842778ee21aa2131cafb16a630145914235ac7e08a2116d40d2fbe0e9c1da4195846a2dec1318d0682b735fc0ad819484173db42199006832b06545254205a24610cc81041fd91de157440841bd818e0b020ddcf8f03763f4c10581bb1fa606f40fe8429082a3f6c7ea88d71042160c4d241fd83763f4c2168f62837708140dd954b037b07f47e981bd041710ac7ef41bd80da3f042168429082a3d8c7ed8fd506e206f20fec1fd040b0d147ef41fd824a10bc21984191fb63d8c7ea831b005a3f5c7ec86a309421b4c7e0812500da3f7c2158fd3085e10640168fdb1faa3f6411b809113424d7c02b417b82f651420fdc66918a107be21983450776027c7ef80c703de59144019267118e0f94218841b04ee4a04937831b24ee1bcc250822083df17c4ab8822d1ec506f616f82ae837710cc7b14175868e083c0ba8585030252940dd4181868e06f40dd8d61099232ca0b4c20103f62604596416783de2d1462f83cd03de2d140b48ab518be059c66383630f2e06043d480210bb61db465884eb022a07f4b1386dd0e125994a9787b32aba14ec514826f013642920fec1df01e20aba0b3c1ef168a2ad40c08169004250c45d680f318be1db4658811509d60d2430c81851972328c0b3853d03be0decb1341ef83025e6c55a41818302331462f879d03fa2eb40b48021168a5bbcb3580f3121a077c3018cb10226305cb3b9357187e5d04151832b03de012425b9214830307f45d6818118bd07f64c08cc5004205a45a2966b03fa2464a1884ee82d3008416f8169061232fc62f88b70416214445383e3175a08146628481069a331a102c3e3175a0b7c1848cbf18be22dc42888a702d20084180834b168a081466343e385be0c2465f8c5f116e214445380210ae61cac26d8cc506062d12184cc5f06121ea41f18b450a4632ba1f1c169079b0d1c5d6802106920cec66386e5187d0c260b48349198a00840fec6bd198d05a662f82fd168a0bfc0fe8cc725ee50c45d6806d02d232e4010856701e60b7cb6c81ef061230fa0fec02105fe1af4662410583fa2b0429b8331084e04121b1c2030f2e1cdc598836310a21fbc5d683cd004215fcb3d43cd975a02a455b425b84b6008c46d966e8737236c12d433f931a14c216ed07b0d2e41e20b5c16b15f10b6eae6936284ef4204219927c8323297c23b8bac80070b740c891650006003a0c8c00303225e9402b419185b6459c0018191096a3e3c09d80f107be09dc59e840f0e6506468b0833f22d20b6c8b38f8f079a000c336875903210cfe18d916300065144213902e8007000c19f81250bd60eec16d91671f1e393c34b839b229a050451b86f887370cfc0928003205e3e3c0f6839a80070cfc3368003085e45a2001c2db07ea2c5c13b85ab03620efc2e580030da252ca13bc12505b6459c7c78057055e09dc1cdc241224d0cfeaa58433205d0b6e16d802d205d0b6e16d82dd868a45b216dd55f1f1e027c72782db22c20f9416e42db813e557c0928f8f0d2e17ac72782da85bb049434b8f8f07c22ada16dc031124d0b660128366824b45ac0929283068a4984baa82d90852105493f926d06e25e2402b42d9824a4a0c1a29261085a420a092c2d9068204941238fdd236a014c16c916b0bee00d411488050f8e023c75a802d004a49ec11b861d00ad04968b585f71fba00d411488050f8e0b7416c808f048248840238fdd01223ad416d802d24f62d7c9328e5b150a111421781250f9649fa16ec43321050b6e75a802d12390b66215926085ab04ec02b411989ea0464276849e809f12ec027419d87c604ec6104181956a331405b8ab701520bf4010857d13f21af461f8cc70e520cfc3d3868282430b540c0411b972e15fc6314111956a02de05b811105ce2d1405b811105ce046a088cab9016e2d1c237868c816f0e6c35b84790f3a260405b8abb14be0cc4a1981fd0b02212c4698ab70ce61d243b286f5179902de4c082df033a02dc4c081210ab213446c097e305b61dcc3ba848f0a2e406416c8451092e04420cec46f175902de106898105be067419487bb15ae34843ad828f2e2e035c16e80b6833b081c3ce82df06c621443f780a9033a03c470d44798d6e1ae45c194310f4e))))) (q (q (q (ReplayFast.packedGroup 6 0x543c3fe932d07760f9418d82651fea3e9c7478ffa84cb543c3ff9323100a1f1c45e80f304ca0d7c3f891cc84cb1af42d18264811317b48bd83cf1f3e450c899831b0d4a0344044918a807312e44b6802d216e00e41f283eb20124afc97380c72c8a466a01cc4b912da00b485b8039077203c42f9919b07ae111454882ab055e494c28a84cb257e543c402833b0f8e36841a892e710fa4022222c2ff045214b43fe84bf09964cb495f90092a66091497343d78a2e0bf454843b9897212ac96e43938c922b221c0c02106121af45bc431f818e17fa0fdc1fb08de0e02179d60f129a52bc3d1404f854a0a7c865804f22910b0e1eb89aa853711c4691847315d9073e81f909b2c7e593a0ccd29f1fda4aac2549106812b111404a410599e600a452b8199149e0bcc51e81051489066614d8a5705e628f452294331096234c424881910a21fbc4268831066202145298793147e1a1418f8a4302fe0cec3ad848304922904141827d0396073c339858103321d240788763055e0b7c161431f8536295c1798a3d148a50cc42588d3066234d4529429b94a600a414d42f394a60a6c0148a5714960bcc35e8a5485e7294c2338589148d0a6e2358a50835f00940d782a884b74c0427286be83bb0a6c27641dbae464d5c36089850925028e0519132830b31ec5bb4097931610b42198d3e80531e9c04b806d132600a46c080270c1900a604b89930052025c4c987a70b7207742208679132619941a4806d1a5a186c18f82af05521d5411d80e12815025e1a4979d030a1e9ca188acf2b6a1d4c51687230db61b6404b802d1cae55e497788010b6a552c24c85cb01165fc40ed84dd077205ea04bc6db0db250c41a487a70ea61c8c3928acf030a09bc985809705e60bc412d42f3a74a0bcc1c9838a812f15d46df82a90422025a36dc3490f4e1d4c392818501ae4d6c13746d986921e9c3a9979d28624294abc86d90b6b253c17e85b48db30ab43af82ae830b0d240c246d195da294c56d890d154d0de6554846f19190dc64a289b5185902860508ad282db0de40b68975086a0dc48ac46cf9506049222dcd6b22f5043e0348ac705ce043c0fdcc6d08b62a9a00cc1fb00311b2e2538d8a896b12d401046c3890e237cb4746b990161d1c09246b1842e086c8a146a9932a52fa353c03100a64f0422646938dea36d22e1c5c308bd19aea7c893505065c7214dc01100360a6a330c2f12a2906e60dc82670fd919261cb845915dd11c623a847115d106460c88baa8bff3e7434b8f9e8b6b4e9401345b3866e0c14aa945918e8a049227fc5b50b2216ca261c0b50402254223dc0f510010d361a6866b0655106e107949a80a33e1c7cd80511ff90036006810c882b12dc80440418d2e0f8421e403d808200f2204c4f50e8a45ea1ffc47b0b250bee1ff8bbf239d09b68259055083e411a106cf5d084e3e520dac577285e07f20c5c9f1256105f69179255087241e20a4c3f313ea059a0a2ce9b116a22fc99688072a661f141148f8a8243010c3888208812b025449740b181623f0c1a28fd1085e10644898fcd1f8e0c6c75a83711f92060c0da860303761d147368f8c816302c47e88121085a10547b08fc704da0dc4157412181623f441bc826b13d502c61bc842b1f85023e04780d90162109496a411b85fa009a061c17d09fd009ea2982111302042408081490a46052c01385ad0236062c0a285d50b9a17743c386e9024228ac04c87790812030c02d82468243175433084d108064064090418b82360404084844128a6287c0c4411b8202052429180270ba65e941ae81090316051485240278292148c08d818b05f617fcbe980272b1a3bb43d38755041a1ca46df42fb82925e942e988d8823705242e981090d4e046c154826f0912091a08dc6930292148c17d86a70d6e59e432497a513021adc6d6861b0476106c3dd86a90986044408d46a999562e942c08dde8d4f052429182fb0d26514c15186b70dfe5e82349d7a51fe6514c50f46498292148cbd294530d264f242eb85cf0c9228c2349c14928a6148c24b8101099a5e8435b82fb8292174cbd289ea82935f8c108810905365e6c4c08669115a5e94a298e2905f61adc0a4835d19be1ef2346c4c908811a0e1fa97a48cf718f436c870e8cdb14043f5427f8cfa09fa334c0110036368c108829a87b30f641284665869215ce17f87a51a3a15cc4d289930eaa5e6c01446639776116c534465f8cc620fa32ec02108d6338a027c041009d186648f84f48ad71c0430c44a586761292082c56b0209196e0578c4a82ab05544bf431780da09ba094c2f1025108ce3588316808301041194641804a3892306c06d276105a61038168845b018c11644cd8f0613322b3c0150acd174e08385d2839b07348fd43cf8c1a452a197c3cf19f509d619782748c77225c53042cb8e7225ba033c03500cd026632e809883b7076c165459b84be166a30ec3bb11e50c5e3328316876725aca8a4197832e25820e9c3cf03a50b1e31d8eb4838b12ec442417d858e273a021c1c502fa010c1d94455892e35da220c4550882059a014c06d0051186637e87b28bbf2fb4570436396c2337c01383fb06c6196c39c45db930e1bdc4d9452f8a5e1bd437b92e08b8752fc17380ba8a9f084cbca81f289eb000c8af44a5957a21a4195438188b22a721aac6f50c05) (ReplayFast.packedGroup 6 0x3241ec828d289d06f601d815d027a025c0de8104827b00fc0b08229100a1f6c0ae80b11eca3dfc2e28fe7027a2f2408241bd80e20f7c063908c812f4e24ba6407186920e4201dc269007606f413488d904d201c4134803b02c2025c5ae80c90272142201dc03b07aa032201dc8d9007601c680b8433220d00ee01d80c902c207fc04b846900e1062e216898a807709a40c5803b037b513c15c8097a14a316c04b403b831600ec40287c7158a06f47f5922f220a373c09c8d4f00a6232c94591c306ea4a720dec18b02ce1a5c9189107212606f47f6418b83160f4c3a0418b85ba4aac8488feb245e441421d8139254e232c94e972315221504265842703150b761f080c8851b178c21c828c84db441c95588172389093617d826c8457143464a85368177388c24d845f297e02ecb5e846083ef02140fb8371162626c4115890a840f11e4a9741f98c721ea42b1870683b309249c9806e82bf02c406382dc829b0fd44b083a10bcd01be0378a7108de2fa206dc3032742029c26c84a480df036c0ec88ab0d7a00a4076802900de2c4410882fd0a420b149bd8be117f20b8c27481e880df0534037820701b600a453e8c0305ce586423a884d17de1f8c1268b811156140c48680f317f207e40af424d868e22ac10380db005229f4037814d1806586442688310fc611d45f782e70a0624341898bf902bf2f84289824c81b7057c06d8a76840f01bc237814d088229ea0ecc14d00de11bc53d41c985fe1ea433d80a701fb12940ec80fc829b036c037814d08ce29ca0a6c64702be036c53b851f080d036e237806f80de300401481c880df05345be8347115601bc35e8bfe80df0bfc45581c901b62c3453c820717be0e3c36e83eb0f2a0cb40b3806f0375081e06d8b0d0f2e29e410381670a025302103cc570393057c5fd414d81b62c340a68bdf05c229e424988aa829b29e40a6846d17f50536a1988510fde21343f1833114f2081c0a68bff05f21b743ca81c902cd053606d83e71619036e235847317be29e406d8bfb11620532239c473116211cc0af8bff17f60b8c29082fd115607a4a2984e917ed11ce23581672f3629e42398bfa892715ec19880a91a1a58ca235cbff08831af4455424d85e207a20e4c029180229e4bcd8b0d115603cc12681c90cd90fae5f1846f14dd0f9eb5e88aa8303004c00d82550d1d057e236846b14f10536239816682671dcc3b881812f7236fa034c6dd28821822006d55d048a0fac0068e3f02b9003612286012aba0f9c1f584410c8e099c1218347001a0aac141834906760ca44c983bb029a1e6c330829309de1264034813312c2170c0af849f08062bfca44406993260eec0a684990ab2124c0af8069049e11bc20183f9166e2db429f8b028933057c08244938776264c0a686f702be122e59c8b0516f63014594414d83d202c43018277020a031cba3814d2059003602482a3001a1e6c0f480b1021a5be42b3815b018e41748399043098241ba006c0490019110630082450b560aba200c0e9094a1fda1cbc9ed0cc50e461558283055e563c19d816a85ef19cc07642d38ce6250213bc1410721087e276815c83bf2a6c23b8c5c80c3191c12182e50e2a018427941a9804234040c4c47715a904b606b8531025a15d436a412d81ae04b446d825f04c259dc2758d510aea005c980412d81ae091c46d893b0a5a04b42ba86d505a61d6c572945d1aa2155a096c115025a035c123810902a71224154412d8a5600a42c9411581ae1c2c0d481a3022a279c12387770a6e024c41a812d0a260622096c0d7022a091c38589e7034606a43bb8537012620d40ef8255020e18ac0a9861f0a561eac09687051b7d077e0d181a90eee14640c4c4c702f30b3c154415383521c2c08a89e70346035c12387770a6e20d4049809b020e18ac08581030b16054c49d852b098e09dc4154153843e133c200411581ae091c22081a303521ddc29b810b02061c2c264811502e22ad4014826f19be0aa4443823e822b132404d8189043e399a06bc0d7088201b406b81792f4a181417f81530a5a068c085810304821c2c1d584c9094a122c13784d31a89035e0bc81a905fe0bc40a9806d05be1c2c27180f105ee00a42c2851304de1c0c06b853711ea01a408a81fb03d6077a08ac115157d0e4e1cb839285ef05e417f82a102a61c2c2958ae700da09bc628842282f3124c01480a504820bfc0a9852b00da28b44cf88db05421c2c2c68bc505ee05e424c85cd28d112669ed831682f3054c24980290b1a0bfc295806d0e1605e470a80492149124e0a988db05fe0bc4036870b0b2a164c2d68bc50932124cbd290a48927144c137849328d11266150806d0e162a8a184c02116f2323c1848d2889275b84a2e85d50bba1d42241c7450669028e8bd80a3233911c6a3d80d72149102e05887cf0d7d017629185150a3e1ea417f840b1b46018402e820f104a1672205d525125a102a222c3bb156a11141dd811a888b335c1eb871d07760bf451843d786be0bf415743b9891209ba1afc3bb2f490996255852d0d6a278c26589fc8073144c01c8029011312ac25d80f1011234fc8c89001005a0f941f590ad0bb223fc96f4089877603c424b82ad05560ca41208245011215c48ce900b17164752044c0f1055a099c976825d1a1e12ec04482651fda0d4646a91c484cb)) (q (ReplayFast.packedGroup 6 0xbc13781b103a22daa017c0e9080228d4252809304b2506c30a87068037009c083862b02160004123811512ba396c01792fd01be083ca3d93b9050e0afcb918dbf0036279c2ee85cf08fe14b206fc0e1134a1eac302826f01d2037c18c84f10949037e51c870680eb041c000829300ea0b9429680c31326083c06f81b104be0684075c1330b71037e000847113cd01d608581070002091c08a895d04720a1c10780ea80d7009c15c81070c56000407c807504861c0437e863d0c86157c096876d00ba083c288820f0216041c03580df094a1ecc32f826e825b01d43238ab480eb009c15c80f90216041c0708001048e04544ae802f00ea52c40fc407580022694302826f00ea006c11e840080eb396c622807481f3042c149855b0dba02b407c82430e020f8c17a878704b210a207cc10b0002091c2b180eb934a00ae30282d10055036e6a8842280eb10441fe402b859e0ed426d80ad15d5009e03a812d057200ac00081492742036c07c80290422514c33481dd092e03ac12f8091004e18fc322853d097a164c713926a81d708440ee810901d64be465740eb805227346df85d70b9e56341fd8177132612f42c980ea81f30ae4015812d00ea052406d80012742072412f876b043e0a5c9e3832529ee14f43bd858f274e03e4343421f934a00049d08367127a1d64524926a8393269415c802b025a01d40a480db00024e84121826f03920a5ca41825509de087c7308ded0bd2111435b41c9934a554c6a8825a81b7038432387d101b61c1c3d48ab482930ae400082c10392052409682b90056000414682970596095c27789cb03fd0b2e01483fb19be09ba146c0011b7e175c2ee839b07f5072615c8001058226940a4812d057200ac000826f05ba0a5c12b84ef032f07441e2414980ea0ae401580e10fa205243d481c90e0d052615c8001058200ac4d2812d0c7a00042b98075014e09bc0748a1d094a29244ec40758572052403a89a51326009a03ac2b90292052c084802b00020544098812d048603840b08227100a1f1c146825f0e161aac3b584ed009a065c2058035088a01d20cbc0010abe1df40cb854d0aba36fc26496b0851b052c084800102a203841378835057e1fdc264829704ae13bc0138e60829304b40008149134a00a4189414985720004160812d0056000413780e9029218fc32284a50b490526015814913962d7213dca1d2149052609680010ae615ac00082b9058205220cbc30b1079052609686430c7a0ae401580e1000209bc07484a5059504b6123802b158a089c40287c71cb608bc037812d0e1a27d41f981490d6e1a1405881e9006a1b0c40d8819106221240cb81312b86378422e834f18c1065e35b80852d921c5a096c02b057204b44d28993004e09acad08993134a091c72d8197051a1adc0b380b104f611bc22c842d170a074c837412d8572000409685d3058104b612382b9000209bc0968109091104b6015800104de03a415c82470c0a04b401482dd094a0c6427885ad082d0b7607082cb91b61fda0cbc92d0c721ea46d182ca825b00ac000826f01d20ae412382130c4224942eb8dbf063209542788223032e04b43ac87aa832f15cc2bb80170b2a3764916402b80560ae40008293032e36b417080290a160b74193c99319be5f4a16ec8ad05ba0bee014880c85c3065c6d682430c520ac403789a500860584113880310720b840988f7b2b6a1584524864d0d5e0ba401086850ad22f32170c2c1134a36b41378d51134a42920cbc19705f6065c0148dad05c20c4e135830384c20d8a170c2c10b49065e6d682e5048626940b0819702623dec5d995b50a4e29241dd83e9037627845ea419785ca030e467852a80570b8415c80c3115a091c000829312ba36b4014870d048e065c4c9863503765b94461802b05f3031c55c4197847618142c3826e81870b844d280c30262181412382cf047208ec15880011b5a0a4c26d821f04b209bc0488197101a28b41a64197958a089c401883911860bb490c40c384262694302804305c21c3412382d1059e08e411782b900de00046d684db05c6088c022826f04923544b70866701d607d42ac878f01860be40598279103e0c0cb6788a707e6065c2598de907890c0e497819714290be610981f30a9e15149a480170c610b8615c8293048e0b3c00082e105f20bee290802685f300046d6802905825dc417c82fb07e218d217dd5a1158a089c3ff9323100a1f1c3fe932d0376049400b8e6f242d0be60008dad158a089c402885d2ee200a45618017101a06ec0928a8711ca4852170c247047208ec4d2860506560b84276815105c71aac57542e1934a36b41708a490cca5e7419f812d0582279a170c9a505bb0b041378d5113b10ae600082ae851b0eec4e59620837b3ff46f092b483331a5c21e418b80422d5ca2786ce80030a8c1338000827b0b441da40979586374a01dcac32ecd000614f803b1326000401d85fd077600fc114944f100a217404b83270315025e4308982800309a401d83bb007e058411488050fb61f1c0cc813d012e228403a80bf28020004868419982c200fc11488050f8e00ec1dd821703320fa40648b5d0cfe06f421980c72fd22744946800b15e906660b0803f04521ffc991803b07760fc446c90a516ba1d040418693033106f680b8d4f210d00ee134803b037a) (q (ReplayFast.packedGroup 6 0xd2419d832909160de42d488491032028403583090d5a3014629406b8d0a121c46f81cb15e2107453540658b520b9c4248a2704c501460768de50d7a02dc630403b853e099c1a4834700761654188403b853e0a8c133833b06920d1c148801b005e14ac000853107ca536c50287ab0426003412382cf05a200ec2e1864b0a961014187403b86920d1c2ca402f800200342fd82270ffe4c8c14186eb0ac600bc301803b0a32125c2ca82030aee24a42de403b82d6059c0c880f31c5d00be000800d0ac61bac15885fb044e200c41c828305da0bac0138519092e16542bb802b80a204e4102402781da009c6028190804f059c61e8477151d006e07f800180360a8403682df00de000414182fd04820bc41228605004e196c01583d1005e500c5038383166a13e462283af2fb900ae00d80270cb601b4150803f048a08943fe9319102a0bc412082fd02c20b7c037835700020a0c015802f00761744bb390d30d02374c6739363022e3cc43cc86cd0d0a59742618833106220744579393061a1954043825280771dac359849701ce132c12f8c45171e0192017c183007e089440188c7100a1f6c3fe931902c2513c017806b0412265c03c8029057500be01f81bb00ae049459591af059a03ec11080b5040203349b1402b803609141508cc91fe6025c1f0803a804f006c03682a1007e091411287fd26320bc412082fd02c20b7c037800105060214013802f005601ac2e394010b8a0e0c673950726c6045c798965d2e6a0762035c03f044a200c42188c7100a1f6c3fe931902c20d5c010868500f21d14476951b0d421a7c3cc88c510a60d9419a8339153e30345978165098500ae670802a805f009c30b801a8057513c01f81bb00ae49742948542804f006c03682a1007e091411288050f8e0bc412082ff05be01bc141802b005201ac017824904be012c01382fb060a0a5412a8c19009a024c06784970a26059c0768c43066252bc52f40cfaece5fa44c54093807e08944018843100a1f6c3fe931902c2008451d94af090601e2013c01b0542012c036803f044a200c46388050fb61ff498c816100de00041418093052a095460c804d004e17442ef8c5b2149024e014801b00da0a8400095530ba2062a017c029003601b4150803f044a201442e87fd05e200043b5802f01265d9c86988d51ba5024e010807588de28ea017c161037617442a9802e80d700ac014801b00da0a8401f8245044a200c46388050fb61ff443982f105fa0bfc0b08001077614b403a809304be1dac0358b330187008423a8a3a80d70eec0354093852a006c03682a1048a1814178800100960c5c0748255094a30641d78ff280eb0eecaa9863500d7015c1ac92748057138c00d82fd010a01b4150803f048a08943fe931905e209040b0806f00020a0c015825f014a1dac1dd806b060a4f1c03a976721a614143408dd326c6045c798858f0a66130a03ac03f044a200c46388050fb61ff498c8161289e01d403c87452ec216342b2929a80d7006c03682a1007e089440188430ffa4c640b082df00de0d5c000828300d61744bb390d30d02374c6739363022e3cc4b4686850d9a13ec1bf8b9110362134457873727260d949934079a89e00fc88392ab04da13dc8e28187136e4d8c2618f3080eb513c01f82251006231c3fe9319102a05840dd8057024a150c8ee8b2b235e08841668c0b016a4d8c043895080d7513c00d806d054200fc1128803118e1ff40b080012aa600bc035869d2af501ae5f586c4805f04942a191dd235e0db492d402b80360bf4109824505e20bfc000831701d20294295802f04aa00aa017c0010036036c18b402b80360a840258295183202041f84027a89e06ec02b812520fa2cac8d7822117aa033c26193628037009c15c801b005e346c01382b9003600ac017807500d6083c085810701c20004a3d972300f2024c6df85d72b1a0a241fd89930136096a049c027041e0004165817304aa088c040848080f301e431f864513ce1c0c20040799632272c0f44075841e038405384d90fa2258c3d481a3094a1c1a035c027041e041c00082470e1a257472d947b13ea0fccb9186b703c61312017c02b0036009c15c8001005e06c412f876b05021972017c2b9003600ac03589a5004e041c31580e1000209bc03a87ab00f2065c31f8645005d01e60e8863080eb2694000826f01d2009c07080a709b21f4414c840109f228d40498075089e23aa03ac9a5020e0464435406b804e041c3158001048e1c344ae80de8057006c01382b9020e00046d6806b0a1605d410781db269200ac12180750362227430940758c560c9cad08225100a1f1c1378d5100ea2d9c980824d1872273a015c20f02ea042c08380e10002091c015895d059e04f41fb826100f21a340b8406b8526000415c8dad0036009c083862b021603844d2806b0056090c172856112c201d40d8861303420a04a5281fd004206a433992e280eb09bc6a8886a8057042c000802b048d01ae20387d100c213444b9401b804e0ae4083810b01c2000403580750036030c10780f90362097c1358c950a7606843b581610a1e013420580eb07761f042dc877509a221943c484e081d7083cac680ea81f3009c31580010606009c000847104dd030e15c806b004e01d400d81070c56038400089a501861eac298863f0c8a) (ReplayFast.packedGroup 6 0x641c393da809b008403a8d84801f0a8403682df00360134206800f03722ad2026c0291569003e00d800104920034007831b00be093c026816708de0144082400f80020034124805f11f2003c0068079009a03b435e86ba80f3196421992d880af0004006802116ae06ec092805708a63612035c06d009a2d0419b86b907c21fa202fc02100be52bc5578ad3147618b4092405f83aa3162028c5031571013611b8653018500ee0f5836480570b540dd4015803a0bc400d831701d2000417e82ff04820a8400a8297052a09540158b8f036e029429583e5025630641c3848f12e500ae00d801d062e000403685fb044e1ff4996801505e20bf417f8241054200acbce803b28525c8c02683bb07ca12bc006808f02c60e5c4878677087e18ecba2839d257d013600685fb044e1ff4996852d097e0edc257800f1ffa4b6ca9992b4807701b4bce824900020034150806f07de4ccc24b8ded0756311427c838700da0b7c00680ff02ce03b435c8e4b295e1a5c0c78a5e8057006c00e8317000201b400a831d052a0a5c17880e904920bf417f82df00de055401583b701fe00ec0268029145a1dfa026c5950a260ffa01dc0850a6200a42d685930aae133436b838d016619f413e88191092059c07696c91c9500ae000801d05fa006c18b806d001a005412a8295052e0bc417f824105420c6c1db93330c3a00ac01d80292b6a28b42cf403b800200341db861d00d600ec1c3804d183100ee2ca8513076e138c976800d0bf6089c3ff9323100a1f1c01d805100be5fa418482d70e8a08d201dc021007611bc5008ad280d7000400683b70c3a10041bd86070c4e1b242ca8513076e138c00685fb044e1ffc991803b00a2017c3688633018e036202fc00d060211bc50d405180a202247c44051801a0c0467f834080770034010830108de08d40828a9f15a628ec0f7824a80570034298800f02ce00a42b780ed08de19cc011c265155d005617880150026008c9a7829c802b0c5c178806d0fee51a400a95ce803f1d140c7401d80020d14000800d048e0074058803b003e17ec0288e5b00562574345813106be172caf08bd480570004006824700a200ec00f85fb01c2012400e80b1003609bc074802b04aa520c60c804d00be04c41af8bd480bf0034123805f00b6101c0f48575104a166c0a6819680a300ec000800d003e012400e824700360a3c11c82d1059e24fc0288c27011a024464a88ad00d61d6449e8599127501ae52485770b2a487a028c00d080e17ec0588247045e01bc137806b0492354412c812109b60144098835f2b8602d413c8819109231fc1bc864f0bb6109c177405183d200340a68c9c8077000400e801b005a09bc00f8001001a091c02484890aea04540168310803b000400d801d00a20abc01d800d06be169c35b403b8002003400d801d00a20abc0708049048e0a3c11c82d1059e24fc01d88ad199601ae456826f106a083c2ba403b809200341238239127e0ac42fd8227100620e401d8c2701161aac048821302620bb44618a49145a349201dc049001a091c11c893f04de354441a803b13022ad400680648077003415885fb044e200c41c8213026200ec1764065829a093a028c01d00020034123801b005a09bc00f804909125dc408a92fd260e01444858a89057e11dc107896480a30004006802d048e09bc02484892ee2045414782391aa20a1c10784230a55007e00d82ae803b0004006870d003600040068247005a09bc6ed82af009203842079771022a4bf4983801d1b5a095429a8e5b0a6e083c028801f12e501460248674803b0004016826f1aa20072015cdbf0fee175c6c6401d80020034070802d03f2103c0249771022a4bf42a88ab4803709a4000800d053e091c151826706760d241a3801b0e1a057400e802b1cb60fd44e5401d82ba0004006870d05060072015c26700360004006829f05460574386806f0056014424b94a1021d014619d8001001a0a7c12382d10526049c151815d0e1a08bc14180790077193c21985da80570a7c151801b02ba0d1c1a4833b050600ac0b5816705a603b2015c26700360a7c151815d08d2126200ec0b103d209dc082848b018e176a00dc01b00020a7c151800d048e00acb248015003a08fc2e5932e8057003412385d70b9e559411f402783f21ea400e89ba80370d1c1a4833b04ce0a8c141801b0056125401d8167004e077a01dc2a3092a04c400092ed068e0d242fd8227100a1f1c34483e50b2a15dc0de88cb040900ae00d8001001a0a7c1238267068e0d2401d802b13ba0c44017c2cf05a206b42d68593046615243c381f503e6111c1d6402b86520a7c151833b06920d1c148802f010a0004006824704760a4c158806f25da17ec1138803107220143e3822f050601441f28513092e024c015806b05d216a4032808710a204d4257884707f206f459284ab040901ae17385bf057610cc224402b868e02141a4833b0002003414f82470bf6089c4018839045e0a8c194828309160bac2d48849103200ac050857d00d61ab2049c497068e0214000800d053e091c11d829305220ac40378349067617ec1138803107208bc1518329050615642c98079010e0ba42df82bb01260c243568dcd1869024e0068300810f01bc2d482e700ca2124082872f103202d4195827f070e134203cc347010a)))) (q (q (ReplayFast.packedGroup 6 0xb0ca278041054a5d2407186412ada01b443584e703ae0c5a02bd56d04a10146122801b001e010415280d700da236416c89e480830904122800f00da000415682670a0e23543a0401b80da003c0098fed048a09041a892aa8027015c020801b054a004c0dd87610ffa097c20f82d900a1010600d82a5002606ec3b087fd001e00047db83331f56097c00d82a5002606ec00780011f6e1a943a2806d048a3fac1d4807d01ae3f9a009c01b05fa00040098045035e1432009c2450482010401a96eb0ffe4c8c402885d0ffa006c152800f00da10e403280d712b2513c552801308720004ab6886b20c6075c19990568027004c0924065886a10e41b480350bee000410b835b20ca41441ed860f0d4a19bc67340418036000402081af002b011400a4041848a006c152800f006a5bac3ff932300da10cc3a08c070081016600082670559006e00d826708560164007806d01910166219800f007e5bac12282410ffe4c8c8489773208d015e02b8245001e01b43a0405780ae003c21584331ec9015e120800f00da2354283405180023ee41998fac803b253c156400f801e016400081af008e005617e850c801f0054006801d00da402c00781bb1ee200047de88d11f62109c6288ff8803b01b400780150482003400088951006210c00e963f1f4e3dcc7df805900a2035c80383dd159901460dd9009032610943a38ffb066e0c141838d511f650076219801d001e00540dd80011eda019c7af401d8866003c006800100ae00542178f6e802b003c120800d00da000400a801d21724754029805125ca17ec2484051801a014402bc0d705590146036800d0b5e42e200ec00d068200560078241001a01b4ab888050ffe1f1c991801500b2019402880572f4a007403695710ffe4c8c02887fd104617c417e82ff0002124406388d5029a00240058ccd00520a1414586f3060a28ba032c059002a55c43ff9323001e0904bd2843300c9019e3a286a500f901961dd8013006a1d140cc4059801e006e00082ac802b55c43ff93231006231c40287c70ffa4cb40078241001a01b400083b7055a035c02c97450036005202cc43311aa10bc8284057a36e113493e401d803a474a028d0b3089a415200ec05300370f84bf440158be200d484290b71cde34ac84d81e72159004e822844d2101003e133806d001a0a9497682251006231c007801300360d04006801b0866005200dc00120163e247df8e87200d00560008f5b1ebe3a1c7b64013801e00340368013201610cc7b84013801e01b415292ed044a1ffc99187fd0482000457983b700263e9c7b98f891fea03441b58059111a09747d94013876e10cc99d8f66801f003403682a525da08943ff9323100a1f6c000801500260074152824100da003c2298050802700341a08015054a4bb411287ff264610cc152801b0482004cab09773209d0056006806d054a4bb411288050f8e09041db801501b20134ba292c107925fa2026c00d068100561db800d00da0a9497682250bf60904026801500ae235486b91cd01a20dac66e80672c89015e3ff93230ffa4c6403682df000243848d3920926c61f5c1b58cdd1b1e591473a8201017a0334033401580da000400a9068809b09041db82a525da08943ff9323100a1f1c3fe932d0bf623542198e6f2091007697292132c56449200dc0012022114c831401580da0a9497682250ffe4c8c3fe8823263217ecb1e82a5048201b481290552bee57e440b87d7022e536479886f104021a1405a815904ba416a009d00f089a407a007d0d7089a4482000c01b0002003400e806d0542090417f82fd05e2003c023825f005a1dac0098cad28a2173c00a80c1009a053420d820f11150136000802d0f720084a2883bb01ea00342fd82270ffe4c8c2fd92b7009a2d944f740158002514407a876b005a011c006801507ea007e0d581a5015a020460c829501ca1fcc1d0815b032a30cc237802118f623e41968b26802b02b43b581ab034a060c000802d008e00342fd817b01023064065878b012a005400f84190b062834028c8d523a5007e88784ab258500567248583141a235486a4013801e097c00d801d05e21dac000802d00da00342fd82271006231c3fe881505423ad497788012af2173c03d829d0f020c140c08593095e004c00a91ef003e478486e833d23ed01360928d851925007e7bb84a31f5d005660593a322263fec22992d48027004c8f691f521b63b6c8ef401398164e8c967400f803601bc00e82a105fe0bf4178831701d20054007806d2f3a315400988f1003e5c8c24b8e1f0dda155200fc001001a0fbc3dc806509fe2192009c317049201b4000800d0bf6089c401884305be0e241c5805f0b9a004c3779469060a01ac0b380ed003e11bc52f400f802a0074178801b062e03a4000800d05fa0bfc037800f009a00a407a821307ea03a40408051092e31141d3838709f101462c6893d00a23542026c001003601bc00e806d05fe0bf418b801505e203a400782a1009a06dc3d5840d11e2015caa984970636095c47384d480af000400680511aa20192026c595003a0bc400d831701d20a84206806f05fe0bf40368001002a003c4788075009a014402b832111f101d6aa984970636095c1d088e709ae135469c85b1057d0136000800d009a23e44068051852e119499983a50746) (q (ReplayFast.packedGroup 6 0x15a020c001008204ec806406380020d5c082804f0b6e12b407b8d970d2a1a14a57939316762c5440e873d0d9a1dba004c2fd05e2002410980631cae55e41fb80470b3204bc41e4065820a11b464440638002002417e82ff0482015e0a6912f232a465c7cc81ed20710156082846d1615013e0828af7295e2c0a004c00100120bf4037824105be00a4027825f1cae0fdc001804710022034393877d2fe207ec1cb833107250146082846f095900ae000802b22cd013e000802925da279c12483f7000600d481c900d1eba245c81e903f204e1a5c0ce4035800200d4164804d80020104897919503da465a020c001163604ec02790cc806b041425680a9295e2bda007c001041a3e7a004c001053e099c00492ed07760bf417f8241008200d40268b1b001e3dd42ff84b4801f000409d800f009f07b485d404d8002041418f8b76806b000401a8105018e1bcc7ce404180022b8c39f4009800200247ae403580021bcc58d401b800246740279178802700042e48001001210cc8ce800f8002465c1e7956121990026000900d205640f4ab090388003003c045801b0012000400680c88017042408084c90ab90006007800b009a003c12380510bf6089c3fe882300020aa40248035002618940318009047e0d1c1a487b50562010402b8055021a032c73240578e1a015ca5989c30aee14ba02bc14d0415004e00782470002004a01ac009019200d4341805080ab22b4108932f0b96195a01ac035009b002406440358002003c15482ab2f4a01042fd82270ffa208c024800901620d1c19d8349006a147c29081f72df204341588fbb2b150106004800115e500d600485950aee3dbc21990088013002400dc00f001700047164009801e00041548267006a00240b08229100a21740058057001e002c004801b008200d40b08229100620e4000824300e901060078009001600040208247017e1ed2020c0410036002c00481c3006a003c0008161045220143e3885d009a015412188bd0282484495e837723a501569468b5f25490136918956d03d1010601a801b001601ec00485f5045220143e3807d0ffe4c8c42e800f0c9e0154a95956d2579002e004800f0002002c020804d04860fa4154816102ce099c4448506809b0104028800f048e018c02680450ba608aa026c0350012003c020800b00a2006c000804d289e2d7421690690ce21a94bbc84a7216e42b404190a4809b1814000800f0552091c31280632462481c95586a50dea1b4c5eb87370af64aa40d985930b2a0f34852822d0b5a100c221847d047d010600580090036003c000804104865d1415481610f82099c0638080808301440078247009a00d400485f504521ffc991800b0036010402a842d00ca42e202ad2ab062a4a32020c035001217d411487ff26461ff4996800f003605f491880412471002e004801b006a003c000800b04860aa40b08267045207fc3fe882300aa429446c808307aa022202ac0350012014400d800b02c208a43fe88232632003c00082a904ce07fc1218087010227140cf8421086e0f0c43f92b30c22044c95c400b8776003c00082470f6a0f02004c01b006a003c000800d0552089404688050ffe1f1c3e693230016193c386806700aa52cc01480790862031cbf4807715da2bc4004813f06761e4c0558275152d01e600680d9216616f40a0846f00ed0156033801b001e0144006800b0c9e00d41128803118e0004154804924aa47f40f48ba104421cdc2bd84a124a64cbc92481b30b2a173c9e494532df1002e01a800d00a208943ff9323100a1f343e387fd10464cb4007808d0002006c07883b713c601e406397e900ee00240058055026202ac91c920925820fb437a8ba1051607c42de408d801e022e000959080eb48c490391c500ea4a92044d207238a21fc94f4087a462481c94682b32389020682a909320d241ec1bb909a80fb4b945af92c080f700d400782250ffe4c8c40287c70ffa4cb400d92550be2495491c839903d101e685c909b122e39ba032c671039d006e007800100360aa2026c045184e17e200dc267086601941a4801b00d6013405f8065009a00d4b7588031072201442e800f00ae01e2032c01b04ce0194121804d006a5bac3ff9323001e1d043498b8880cb10cc032406b85ee059a032c00f048e013401a96eb0ffa208c99680510002141c46c842b2ea2137c032401b84ce006c026806a80f30004823906d20c2423403ac6f70282567a035c43307aa0f7c846401b8036099c028804d11b2090c01a96eb0ffa208c007800107aa0f242198065a08e41b4830908710fe0adc845401b8776013400780010036091a026c001001e013403282a9001e003412380352dd6099c2198803107220143e390792162176c5af814121320d84176406580ca0134007800d006a5bac3ff9323000210cc6da82a904ce176a032c04d001a003c1dd824700020f7c3da8ff0809b0194016804c80cf0d7c0284065805a003401a96eb0ffe4c8c028800f2f4a0edc1dd8433267636d42b6906e80a3003c00082aa808317f4197846280371ed47f9401387ca1ed2007c06d0026006cad48803118e010400782a50376014402c9007170e09148054059848a035a028c0011f7e402420a874710cd003e020806d001e01640644041803656a4402885d0026003c036824500a2) (ReplayFast.packedGroup 6 0x31c317845903a5006600c803b003f0004afe40198002286401692ed06820064032826e803b000417f800f05e2004c0c18009003e46747cf916d233600748bd802d086240fa00fc2ff001e07340098241003e18140118025082d008e01d81be803f000417f800f039a004c1208009005a0f9400181bf1aa61d140858287041e27ba00ec001096e17043a388e50d4a1a8c42f83cf232221142d9401385fe0d1c007c2fd010a003c009801580020024016892b0029006e8b687472335004e133800f8002003c1208013125600740b3801b0d2e007a009c001001e0bf4178800909c60b7c00980030046467481f8f9f126e031c0b3810514be2a6c54086990319008e0008013001e00240528029006a059c07686970055004e000800f05fa00241528349002640fc7cf8937219a031c01140138002004c01ac3b7078d004e01a8166801f0bf41dd800f00260004004802d010a00561208039007a46748b68f9f002a00de000913300a600dc8b685f5055a433414188610976217c051839f01721f743e480c5030e2544acc403d80120904016803b885600e600085f522f63e4489491790812183c22d8f371172097c9b39573227100561508059002a0f3a009c001002657f200fc001085a40f200ec0012c3900562f7919a8027000400483e5001e000c00982fd0482005415092ed003a467481f8f9f1b2e460c063849b087e074a00ec00125da28641a0801980020f941dd86970a5612fc0a28f93225607b4819401580120f9400782fd0026084c156804906a614ac6d180dd03ca09bc3bd80190646108a007c26700020a9414f8013001257f412e800f069200844f786bd2965004e17e82410012004c00a825f189a0004016803f0bea01bc1dd82f1010a0b7c15682830ed635dc01085ff08b60e1442b885f10e61f74215916d219a44cc8a191910146061c1388215090900560098009002a0a8402c800104de314448789de802b0004009800905fa0bc416f80152bf9006e0008f91225245e40f69030802b09bc1248001000601bc289802909c60ab41418015207e3e7c8668d97018e00e453140158002000c03180150602007a00ac08500762134418801515fa0e041bf94af14b10056000833101ee1a5c184401380020024037835700520eec14f82a504ba099c009801f001e17fc00d86970029003e00092ed07760f942ff8035207e43343589143079e460c00e800e806b000434b84332079007e6468c8f0d7a0082009c0010012099c12e82fd0482004cafe4015800240fc86683cf007a45ea009c00100520a949768a19053e144c1dd84e307ca004c000903d207e409c815902920661a5c10c860f0d4a19441b583812915004e000802905be021401d8853109a10cc8ce8f9f219a44cc3589143079e460cba280c701a201fc1b582db0d8e01cc3b3400f81a21f92004c009001e005400091971f32465481c824103da44ba007c009003e003c0988013004a3132009c06f05fe04c415282df04de0924b07894d295e051c28184fd17f9003e00482a5006a007c17882ff05420b7c014800f0082004a01ac0010c3200d2009c26f00aa004c085800118a20e2c6ac401384de0924014806f0262004c280805e802709bc12480290262004a007c0290012090415282a10776003c01a8041804a50fc6c8880c806b000409284f503762c5c01b84b10171003e000826f18a200d40078a0313be10640f69034806b000481e919d084e462200fc01f006a0bf431b4035803e0a94014804104be009417f82fd006a0132020c01f054a0a84020404d8002186458b8b46808300041378c512f4a356200fc01f002b009400a401f803e0a9416f826f04920bfc17e80670209007e1528029003e0104000802505b2014456c404180520fd422b83bf07ed007e01482a505be09bc124824100de0bf400f800100823e7c3a281ba8083000401583bb008240fc353913280831d1402a402b800216448ce401f820a2de4a578b3a803b000418f400980120d1c12082ff05e201bc00f804d04be02b400e8041156a00047cc90c7026e44fc8978273232e5d4c8ca802b06ae0eec57194b30b320fdc40496ed2d1a0dfc23d88af0e7a27ba020c0011f3246540278001232e10641fb82c72309007600f8041001222cc17f814d0012007c02680af04be22cc17882ff068e00a400e404d800222cc17882410246019402682ff00ae5342026cf99009a40e200fc0091166041400f846f08d2059a00fc001001209041dd801f225e46548cb8f99218e5d4c0198ae31841007e16f824105fe0bc403a801f01ea1ec200fc2ff11660534057825f05e20bfc1a388b3003b23c495b801d0ed6007a03ac1231166019431b80011166048c124806516164bb408283bb00ea44bc8ca91971f325d4c23b8c2080eb048c12488b3020a0194033c2f3161501961a38c11171e083c15f82ac80ab000427a916d087240ba027cae307c2059a01ac105013e18d4256817f08ea2722009c0ed0d76140c02f400980120bf40098267006a000455a8029008246548cb8f9907c201aa020c00116360f740b38697160217fa01ac00100ca00a402884f5085645b2009c00100120bf403782f105fe090416f801304de0924027802b156a00a401a903900823d72027c00100de041402a804f005202a4031902e80270a7c00940578002))) (q (ReplayFast.packedGroup 6 0x22b43108aa10029002e002800b055d008e0018ab4802b091c72d8ff30d6e01ac017400b800a000c00a800a8013013c0044015881e0574291851d004a182a005c2690016003400a400b800a0aac45d93d72d720d2400587ab06760d1c133825d04d20ca400182470046012c302804305a204f41b987870139010e72d8ff3005b1adc5ae402389c603bc004c1670012077a009c1670d6e0142005c0050422047c001849502ae289408e96488013010c0b380ed111e06449de93dd10a2212461e87ef107619aa002c06d048a0022001c02d0026000c0058023000a0aa402c829309de019412f80450006191431f800513260b0464a894f045606840d38613069652940a18099040d019600280030046264c00680591b5a169202fca490031016600280030c8e008c0168993001a014c154801300b2097c02f870b10ee012435f405f80b2097c00280030c8e008c4c9800d00a6017c1544059800a000c0118993001a191431f82a904de03a413d402d8486000a009c023000a0aba005c003000a008c157810100b2191c4c982a90c7e1914121801307d205440a585210d1200b41b98f7b05c656d400586a8805b000c322863f000a0aa4323800d13261afc024870b04de20d420040138046001415480592e32000c323800d13264e842528da1009a1afc7bd95b516ae06ec0098019068600b202fc6bf0ed6013202cc003000a00344c98053807200060178001055d008e001800d13260056133801e800b0914001c02313260024123800500b2000c02f8015184e04541378ddb11b2045497e810b0a3224ec28f857307ca1144496821d2bb606d4029401580b2264c0048005000615cc02f85190a3e138c00a85751276018e2ca804880bf264c004870d0005008e4c98022802b00540108ce308ee28ea02cc8b10007264c0014001800205b202bc00107950156000840880a7000415a40518002165a003c001000d013e00083c6809b000420940498002391a023c001101d0106000892a807f0004b0d403d80020ef201dc001263900e6000914e806f00048ac4035800240b2019c001229900c60009154805f00048ae402d8002449a015c00121950076000902e803300048b34013800213d2001c013000a00241238019000600741578115184e236400e8247055e309c4f3811502160f943cd82390a6e0a1c12a820f00550076000801d04be15d4afe401d803a279a015cd450b85000e0048013000a00ac0018001048e0abc085810307ea169c542825501360964016814d232e10648c2402d841e05e42dd4003801200ac009800507ee000412f85a7055e01240018029072a5be46a8895b232e46142139038800700040018001000e0df2015c3f7000a279c00c8009048e004c023802b184e02b4153813d0f3500ae00289e70012004c00ec2c1055d00660008005001202c400e802b04be40b400c80010062456c8ae85eb07ca45442cb85e48057279c0168018803b002400280130056097c00e402b848e279c0158c27015e02b4153813d0b4d00ae00089e7229a00040f485a70b2e053409480291725004e0048013048e0014011814b02a20424080802b00661aac0174033820204240a8814b048e279c41a802f950a0fc2015c109005a054c4f340238012001415740138012004c0008007296500161a48004801f0004058915b03d240b429c9150800b0014007851f0a4a002412383470426008c15188db00561b5400c80170ab500ae2928da306a601240f280690c42172c2d5402380120014011800e804b000422a82aa80470d1c28c851f09c60ca400082ab092e00542ca89d6802b338c414802118e24f742bc8188801f00140048298800b0d1c000800f0012099c00280152bf90066000915d0856453a00ac01500de0cec123822f06520f9402488db003a1e6c1da8783010a043c21f8451016600641bc85a910a221243f78819090e16846948c5303362bb200cc0011236006c0188433018e46740e99182802b0a8c12385210a36042408080150c0a1b541f8857f093a2a1200ac0010a4204c450c83e500290016133800f0012001400c852b0046012c3028b5d0f3613ac2f082bd0175008e29584bf07ca000497685950aee2edc118401b80021bd47ce40198012003c133825d000a091c00095fd0556144c24b8019010a01bc117832907ca006c017802306f216a44248819003a043c0a7844b016609fa011c001003a246c21989de803b0004480401b8002275c010859708de1b7a00cc00125da286472d879b0162456c8ae9135205a180c8aa91510436194403f836f01a61a8c4d340058556001434480010b2a15dc4eb85692335005600085950aee46648ac86f50029003e1a380010012001c19d800f054600642d393570002099c00d9197086640e200dc15b08de06140504019802652ca00ac0011f3640ec8cc88fd22fd004e16285a6801f0574000880f05560a0c24540098002006400982ff001e002417e89230036016400e892b01da102400f801502d210ac0828f9f026e433200ec05905e200b4052820f038e05ba00dc00105fe003c17e80190012004c491801d1256059c076802b0d2e006a00ec02d2f4a06fa00cc0010776004c17f800f030609040048a1905fa0bc400e8059003246747cf9133219a00cc011917b006e04dc0e24023800200b41f2903f2306) (q (ReplayFast.packedGroup 5 0x1c55c801102bd003e006870c8013000400197a5000a0abc000800d004600240028003068e003c0e082a31b46172c123823f0ac627ca007c26900020034001800b02ce001402880030016003c000800d001200140388011003604e41aa802a801f0cec000800d004600141558027048d000603780030016059c3428023005203b400480050002003c0098017007200cc0f4816709621d146548c590de6265c46640178026000400580230012001400186b7002e083c0ba8de503b6013200bc0030016004c0078001004600a400286b701da0aa46d682830f76006437b8c61188230145d74013800a0004011850b0f5219ec05380d5001e03f46df401182223182000c06f0006002c0b38685004600a40768357001200140088021001e004c01c8033002e00cc0008747006e0d7408a401789c6059c0768793010a1eec35d8bb91b5a284c1bf86cd0e7622ba009c00f0042004400580230012001400186b70552004c0ba852d1bca5c8c17281150091004e001800b0d6e001400480230052151c16086b71b5a1eec0dd8125003a1bd417c40118016008c014800500061db4010800f1276004400b80128023004437e802300421ea4107801f0e16167200fc0290f66007a00bc0050012005cbb84011800a00240118021001e091c3d482a9125a123431180272ec6004402d8da302e6083c3484021800a0abc007c26704d2007a005c00b000a000c0078015af4a0aba007c003000a008c0058015001a002419d8347001e0a8c021400f801e00340148043008e0a0c003848a801f0034285800e802b03fc005c03f0016002400280030082090c296866113960052005c0050016005605883d50071002e011800b00ba00f2005c003000a008c3b68a3100120094010800b08ea268a007c2471cb6015a005c06100790026004979b004500260048445001e090c001800d0012002c002811b134a0054ada8f7b0d6e014a00ac003000a002c004800f0486046c4d2800d020e03b402a80010d6e198456b8a7f03c2017a009c03300721b2c018400f8012002c08480050006091c00a800f02a201144d2852700264d5c1d983b8802b0f5c020400f800a002c001800f1569004e4d28012801f091c098802928a622b400a90190d6e09ac00740098016041c002800304d2099c1a482a300120034121958d27de00b4017804b006a1a6c01e952900c500d6006832901e200d4216803a8097000c08d402f801a00fa004c00b05460d2419d8329020e0014001802f09c6091c3da8009008b000c08d800a805f00140018007005e0a6c1d84043848e1ed402b402f801600141a482690006005610893a1048e) (ReplayFast.packedGroup 0 0x3000a000400a8003000a0004004800f001a002c0b3826704d2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37576 : (runProg 6 (evenMask 217) (s37576,get4 s37576 0) p37576).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H4_R1_H2_R1_H3_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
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
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z738 := (m.upC 14 0 [6, 30] (by decide))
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
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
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
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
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
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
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
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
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
  have Z1924 := (m.sepC 37 (by decide))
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
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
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
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2148 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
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
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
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
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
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
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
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
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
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
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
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
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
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
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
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
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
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
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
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
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3894 := (m.poolC true [7] [16, 32] 0 1 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3903 := (m.poolC true [13] [16, 32] 1 0 (by decide))
  have Z3934 := (m.poolC true [35] [16, 32] 0 1 (by decide))
  have Z3959 := (m.poolC true [47] [16, 32] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [28, 61] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4561 := (m.poolC true [35, 41] [16] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4661 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4663 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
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
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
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
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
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
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [30, 46] 1 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5891 := (m.poolC false [18] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5923 := (m.poolC false [36] [30, 46] 1 0 (by decide))
  have Z5931 := (m.poolC false [40] [30, 46] 1 0 (by decide))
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
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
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
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6191 := (m.poolC false [17, 29] [46] 0 0 (by decide))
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
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6225 := (m.poolC false [17, 53] [30] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6407 := (m.poolC false [24, 29] [46] 0 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6511 := (m.poolC false [29, 40] [46] 0 0 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6549 := (m.poolC false [33, 43] [30] 0 0 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 40] [30] 1 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [18, 34, 45] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [18, 40, 43] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [20, 40, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [20, 40, 45] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [24, 29, 34] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [24, 36, 45] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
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
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [27, 34, 40] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 40, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  intro h38 h40 h58 h68 h84 h86 h88 h90 h104 h106 h122
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u82 := (R u90 (R u86 (R u84 Z901 84) 86) 90)
  have u20 := (R u84 Z970 84)
  have u22 := (R u86 Z1076 86)
  have u24 := (R u88 Z1182 88)
  have u87 := (R u88 (R u86 (R u84 Z1209 84) 86) 88)
  have u96 := (R u88 (R u86 (R u84 Z1219 84) 86) 88)
  have u72 := (R u88 (R u86 (R u84 Z1220 84) 86) 88)
  have u120 := (R u88 (R u86 (R u84 Z1221 84) 86) 88)
  have u26 := (R u90 Z1288 90)
  have u102 := (R u38 Z1924 38)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s37576 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3491,(R Z6872 u68 68),(R u1 Z3 1)⟩,⟨(R u15 Z763 15),(R Z4652 u106 106),Z7585,(R u15 Z763 15)⟩,⟨Z1897,(R (R Z5507 u87 87) u120 120),Z1897,Z1897⟩,⟨(R u113 Z2570 113),(R Z6172 u82 82),(R u113 Z2570 113),(R u113 Z2570 113)⟩⟩,⟨⟨(R u1 Z201 1),Z3718,Z6987,(R u1 Z201 1)⟩,⟨Z1155,(R Z4828 u72 72),Z7728,Z1155⟩,⟨Z2099,(R Z5743 u96 96),Z2099,Z2099⟩,⟨(R u63 Z2811 63),Z6414,(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R u90 Z488 90),Z3886,Z7132,(R u90 Z488 90)⟩,⟨(R u90 Z1436 90),Z4917,(R u90 Z1436 90),(R u90 Z1436 90)⟩,⟨Z2257,(R Z5849 u106 106),Z2257,Z2257⟩,⟨Z3114,Z6591,Z3114,Z3114⟩⟩,⟨⟨Z669,Z4184,(R Z7262 u82 82),Z669⟩,⟨(R u38 Z1729 38),(R Z5101 u87 87),(R u38 Z1729 38),(R u38 Z1729 38)⟩,⟨(R u38 Z2368 38),Z6030,(R u38 Z2368 38),(R u38 Z2368 38)⟩,⟨(R u127 Z3256 127),(R Z6740 u68 68),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3543,Z6897,(R u65 Z27 65)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4692,Z7640,(R u113 (R u65 Z856 65) 113)⟩,⟨(R u38 Z1931 38),(R Z5634 u106 106),(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R u113 Z2634 113),(R Z6204 u82 82),(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨Z249,Z3758,Z7012,Z249⟩,⟨(R u90 Z1317 90),(R (R Z4853 u72 72) u96 96),Z7759,(R u90 Z1317 90)⟩,⟨(R u58 Z2139 58),(R Z5768 u106 106),(R u58 Z2139 58),(R u58 Z2139 58)⟩,⟨(R u58 (R u49 Z2917 49) 58),Z6470,(R u58 (R u49 Z2917 49) 58),(R u58 (R u49 Z2917 49) 58)⟩⟩,⟨⟨(R u79 Z544 79),(R Z4004 u72 72),Z7165,(R u79 Z544 79)⟩,⟨Z1495,Z4992,Z1495,Z1495⟩,⟨Z2286,Z5868,Z2286,Z2286⟩,⟨(R u63 Z3140 63),Z6623,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z702,Z4440,Z7298,Z702⟩,⟨Z1796,(R Z5147 u96 96),Z1796,Z1796⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6067,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u63 Z3273 63),(R Z6769 u68 68),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3595,Z6919,(R u1 Z44 1)⟩,⟨(R u88 (R u84 Z1001 84) 88),(R Z4738 u72 72),Z7665,(R u88 (R u84 Z1001 84) 88)⟩,⟨(R u40 Z1978 40),Z5670,(R u40 Z1978 40),(R u40 Z1978 40)⟩,⟨Z2687,Z6244,Z2687,Z2687⟩⟩,⟨⟨(R u79 Z344 79),Z3810,(R Z7043 u82 82),(R u79 Z344 79)⟩,⟨Z1361,(R Z4878 u72 72),Z7794,Z1361⟩,⟨Z2191,Z5784,Z2191,Z2191⟩,⟨(R u58 (R Z2988 u26 26) 58),Z6534,(R u58 (R Z2988 u26 26) 58),(R u58 (R Z2988 u26 26) 58)⟩⟩,⟨⟨Z585,(R Z4042 u72 72),(R Z7198 u82 82),Z585⟩,⟨(R u86 Z1534 86),Z5016,(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨Z2326,(R Z5958 u68 68),Z2326,Z2326⟩,⟨(R u58 Z3190 58),Z6680,(R u58 Z3190 58),(R u58 Z3190 58)⟩⟩,⟨⟨Z723,Z4490,Z7358,Z723⟩,⟨Z1821,(R Z5174 u106 106),Z1821,Z1821⟩,⟨(R u49 Z2511 49),Z6092,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3328,(R Z6818 u68 68),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3642,Z6961,(R u65 Z129 65)⟩,⟨(R u88 (R u86 Z1106 86) 88),(R Z4760 u72 72),Z7694,(R u88 (R u86 Z1106 86) 88)⟩,⟨(R u40 Z2039 40),(R Z5715 u96 96),(R u40 Z2039 40),(R u40 Z2039 40)⟩,⟨(R u113 Z2738 113),Z6282,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u65 Z440 65),Z3863,Z7105,(R u65 Z440 65)⟩,⟨Z1400,(R Z4894 u72 72),Z7843,Z1400⟩,⟨Z2241,Z5831,Z2241,Z2241⟩,⟨(R u127 Z3057 127),Z6558,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R Z617 u68 68),Z4114,(R Z7239 u82 82),(R Z617 u68 68)⟩,⟨Z1629,Z5042,Z1629,Z1629⟩,⟨Z2352,(R Z5995 u68 68),Z2352,Z2352⟩,⟨(R u63 Z3235 63),(R Z6719 u68 68),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u79 Z746 79),Z4568,Z7440,(R u79 Z746 79)⟩,⟨(R u40 Z1837 40),(R Z5442 u87 87),(R u40 Z1837 40),(R u40 Z1837 40)⟩,⟨(R u113 Z2536 113),Z6138,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3433,(R Z6839 u68 68),Z3433,Z3433⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3498,(R Z6879 u68 68),(R u1 Z8 1)⟩,⟨(R u15 Z767 15),(R (R Z4661 u106 106) u120 120),Z7603,(R u15 Z767 15)⟩,⟨Z1917,Z5596,Z1917,Z1917⟩,⟨(R u49 Z2595 49),(R Z6186 u82 82),(R u49 Z2595 49),(R u49 Z2595 49)⟩⟩,⟨⟨(R u1 Z213 1),Z3725,Z6993,(R u1 Z213 1)⟩,⟨(R Z1259 u26 26),(R Z4836 u72 72),Z7736,(R Z1259 u26 26)⟩,⟨Z2109,(R Z5748 u96 96),Z2109,Z2109⟩,⟨(R u63 Z2826 63),Z6428,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u90 Z499 90),Z3934,Z7137,(R u90 Z499 90)⟩,⟨Z1454,(R (R Z4959 u87 87) u106 106),Z1454,Z1454⟩,⟨Z2261,Z5853,Z2261,Z2261⟩,⟨(R Z3119 u122 122),Z6596,(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩,⟨⟨Z682,(R Z4332 u87 87),(R Z7269 u82 82),Z682⟩,⟨(R (R Z1759 u102 102) u106 106),Z5125,(R (R Z1759 u102 102) u106 106),(R (R Z1759 u102 102) u106 106)⟩,⟨Z2390,(R Z6035 u82 82),Z2390,Z2390⟩,⟨(R u127 Z3260 127),(R Z6746 u68 68),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3559,(R Z6902 u82 82),(R u65 Z31 65)⟩,⟨(R (R Z887 u20 20) u22 22),Z4704,Z7646,(R (R Z887 u20 20) u22 22)⟩,⟨(R u40 (R u38 Z1935 38) 40),Z5648,(R u40 (R u38 Z1935 38) 40),(R u40 (R u38 Z1935 38) 40)⟩,⟨Z2647,(R Z6214 u82 82),Z2647,Z2647⟩⟩,⟨⟨(R u38 Z262 38),Z3763,Z7023,(R u38 Z262 38)⟩,⟨(R (R u90 (R Z1336 u82 82) 90) u122 122),(R (R Z4857 u72 72) u96 96),Z7764,(R (R u90 (R Z1336 u82 82) 90) u122 122)⟩,⟨Z2145,(R Z5772 u106 106),Z2145,Z2145⟩,⟨(R u49 Z2932 49),Z6482,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4012 u72 72),(R Z7178 u82 82),(R u79 Z555 79)⟩,⟨Z1500,Z5000,Z1500,Z1500⟩,⟨(R Z2290 u106 106),(R Z5872 u120 120),(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R u127 Z3154 127),Z6656,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z710,Z4452,Z7332,Z710⟩,⟨Z1800,Z5152,Z1800,Z1800⟩,⟨Z2454,Z6072,Z2454,Z2454⟩,⟨(R u127 Z3296 127),(R Z6782 u68 68),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3614,Z6923,(R u65 Z70 65)⟩,⟨Z1023,(R Z4743 u72 72),Z7676,Z1023⟩,⟨Z2022,(R (R Z5690 u106 106) u120 120),Z2022,Z2022⟩,⟨(R Z2694 u120 120),Z6254,(R Z2694 u120 120),(R Z2694 u120 120)⟩⟩,⟨⟨(R Z374 u24 24),Z3829,(R Z7049 u82 82),(R Z374 u24 24)⟩,⟨Z1369,(R Z4882 u72 72),Z7806,Z1369⟩,⟨Z2214,(R Z5817 u106 106),Z2214,Z2214⟩,⟨Z3018,Z6539,Z3018,Z3018⟩⟩,⟨⟨Z594,Z4070,(R Z7224 u82 82),Z594⟩,⟨(R u90 (R u86 Z1544 86) 90),Z5020,(R u90 (R u86 Z1544 86) 90),(R u90 (R u86 Z1544 86) 90)⟩,⟨Z2330,(R (R Z5963 u68 68) u82 82),Z2330,Z2330⟩,⟨Z3201,Z6690,Z3201,Z3201⟩⟩,⟨⟨(R u15 Z731 15),Z4500,Z7365,(R u15 Z731 15)⟩,⟨(R u40 Z1825 40),Z5178,(R u40 Z1825 40),(R u40 Z1825 40)⟩,⟨(R u49 Z2524 49),(R Z6102 u82 82),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3359,(R Z6823 u68 68),Z3359,Z3359⟩⟩⟩,⟨⟨⟨Z150,Z3651,Z6969,Z150⟩,⟨(R u88 (R u86 Z1117 86) 88),(R (R Z4765 u72 72) u120 120),Z7706,(R u88 (R u86 Z1117 86) 88)⟩,⟨(R u40 (R u38 Z2043 38) 40),(R Z5727 u96 96),(R u40 (R u38 Z2043 38) 40),(R u40 (R u38 Z2043 38) 40)⟩,⟨(R u113 Z2745 113),Z6310,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u65 Z449 65),Z3873,Z7114,(R u65 Z449 65)⟩,⟨(R (R Z1415 u20 20) u26 26),(R Z4899 u72 72),(R (R Z1415 u20 20) u26 26),(R (R Z1415 u20 20) u26 26)⟩,⟨Z2245,(R Z5835 u120 120),Z2245,Z2245⟩,⟨Z3068,Z6563,Z3068,Z3068⟩⟩,⟨⟨(R u15 Z630 15),Z4140,(R Z7244 u82 82),(R u15 Z630 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5046,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u38 Z2356 38),(R Z6006 u68 68),(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨(R u63 Z3241 63),(R Z6723 u68 68),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u79 Z750 79),(R Z4580 u120 120),Z7455,(R u79 Z750 79)⟩,⟨Z1852,(R (R (R Z5461 u87 87) u96 96) u120 120),Z1852,Z1852⟩,⟨Z2541,Z6150,Z2541,Z2541⟩,⟨Z3452,(R Z6844 u68 68),Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3505,Z6888,(R u65 Z19 65)⟩,⟨(R u79 Z791 79),(R Z4672 u106 106),Z7625,(R u79 Z791 79)⟩,⟨(R Z1922 u102 102),(R (R Z5605 u96 96) u120 120),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u49 Z2609 49),(R Z6194 u82 82),(R u49 Z2609 49),(R u49 Z2609 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3732,Z6998,(R u65 Z227 65)⟩,⟨(R u90 Z1264 90),(R (R Z4842 u72 72) u106 106),Z7743,(R u90 Z1264 90)⟩,⟨Z2128,(R Z5752 u96 96),Z2128,Z2128⟩,⟨(R (R Z2855 u87 87) u120 120),Z6442,(R (R Z2855 u87 87) u120 120),(R (R Z2855 u87 87) u120 120)⟩⟩,⟨⟨(R u15 Z517 15),(R Z3976 u72 72),Z7149,(R u15 Z517 15)⟩,⟨Z1465,(R Z4965 u87 87),Z1465,Z1465⟩,⟨Z2267,(R Z5857 u120 120),Z2267,Z2267⟩,⟨(R Z3123 u122 122),Z6611,(R Z3123 u122 122),(R Z3123 u122 122)⟩⟩,⟨⟨Z690,(R Z4356 u87 87),(R Z7281 u82 82),Z690⟩,⟨(R (R Z1763 u102 102) u106 106),Z5134,(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨(R Z2398 u102 102),Z6042,(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨(R u63 Z3265 63),(R (R Z6754 u68 68) u82 82),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3575,(R Z6907 u82 82),(R u1 Z36 1)⟩,⟨Z934,Z4714,Z7650,Z934⟩,⟨(R u40 (R u38 Z1939 38) 40),(R (R Z5656 u96 96) u106 106),(R u40 (R u38 Z1939 38) 40),(R u40 (R u38 Z1939 38) 40)⟩,⟨(R Z2669 u20 20),(R Z6222 u82 82),(R Z2669 u20 20),(R Z2669 u20 20)⟩⟩,⟨⟨(R (R Z295 u72 72) u102 102),Z3773,Z7028,(R (R Z295 u72 72) u102 102)⟩,⟨Z1341,(R Z4862 u72 72),Z7773,Z1341⟩,⟨(R u58 Z2150 58),(R Z5776 u120 120),(R u58 Z2150 58),(R u58 Z2150 58)⟩,⟨(R u113 Z2956 113),Z6495,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z565,(R (R Z4024 u72 72) u106 106),(R Z7184 u82 82),Z565⟩,⟨Z1516,(R Z5006 u96 96),Z1516,Z1516⟩,⟨(R Z2294 u106 106),Z5915,(R Z2294 u106 106),(R Z2294 u106 106)⟩,⟨(R u127 Z3165 127),Z6664,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z715,(R Z4460 u120 120),Z7344,Z715⟩,⟨Z1812,Z5156,Z1812,Z1812⟩,⟨Z2496,Z6082,Z2496,Z2496⟩,⟨Z3319,(R Z6790 u68 68),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3618,Z6928,(R u1 Z90 1)⟩,⟨(R Z1046 u22 22),(R Z4747 u72 72),Z7682,(R Z1046 u22 22)⟩,⟨(R Z2028 u104 104),Z5704,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u49 Z2707 49),Z6260,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u1 Z414 1),Z3843,Z7058,(R u1 Z414 1)⟩,⟨Z1382,(R (R (R Z4886 u72 72) u106 106) u120 120),Z7812,Z1382⟩,⟨Z2223,(R Z5822 u106 106),Z2223,Z2223⟩,⟨(R u63 Z3031 63),Z6548,(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨Z604,Z4092,(R Z7229 u82 82),Z604⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5033 u120 120),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2343,(R Z5970 u68 68),Z2343,Z2343⟩,⟨(R Z3224 u122 122),Z6695,(R Z3224 u122 122),(R Z3224 u122 122)⟩⟩,⟨⟨(R u15 Z737 15),Z4511,Z7383,(R u15 Z737 15)⟩,⟨(R u40 Z1829 40),Z5183,(R u40 Z1829 40),(R u40 Z1829 40)⟩,⟨(R u113 Z2528 113),Z6124,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3397,(R Z6827 u68 68),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3694,Z6974,(R Z162 u20 20)⟩,⟨Z1141,(R (R (R Z4802 u72 72) u87 87) u96 96),Z7718,Z1141⟩,⟨(R u40 Z2047 40),(R (R Z5734 u96 96) u106 106),(R u40 Z2047 40),(R u40 Z2047 40)⟩,⟨(R u38 Z2761 38),Z6330,(R u38 Z2761 38),(R u38 Z2761 38)⟩⟩,⟨⟨Z459,Z3878,Z7120,Z459⟩,⟨(R u90 (R u84 Z1422 84) 90),(R Z4903 u72 72),(R u90 (R u84 Z1422 84) 90),(R u90 (R u84 Z1422 84) 90)⟩,⟨Z2249,(R (R Z5840 u106 106) u120 120),Z2249,Z2249⟩,⟨(R u58 Z3082 58),Z6572,(R u58 Z3082 58),(R u58 Z3082 58)⟩⟩,⟨⟨(R u79 Z646 79),Z4160,(R Z7249 u82 82),(R u79 Z646 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5051 u120 120),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2360,(R Z6011 u68 68),Z2360,Z2360⟩,⟨(R u127 Z3248 127),(R Z6728 u68 68),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z754 79),Z4628,Z7477,(R u79 Z754 79)⟩,⟨(R (R Z1867 u68 68) u104 104),(R (R Z5490 u87 87) u106 106),(R (R Z1867 u68 68) u104 104),(R (R Z1867 u68 68) u104 104)⟩,⟨(R u49 Z2545 49),Z6156,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3458,(R Z6851 u68 68),Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3536,Z6892,(R u65 Z23 65)⟩,⟨(R u49 (R u1 Z827 1) 49),(R Z4682 u120 120),Z7635,(R u49 (R u1 Z827 1) 49)⟩,⟨(R u40 (R u38 Z1927 38) 40),Z5615,(R u40 (R u38 Z1927 38) 40),(R u40 (R u38 Z1927 38) 40)⟩,⟨(R u113 Z2623 113),(R Z6199 u82 82),(R u113 Z2623 113),(R u113 Z2623 113)⟩⟩,⟨⟨(R u65 Z238 65),Z3738,Z7006,(R u65 Z238 65)⟩,⟨(R u90 Z1271 90),(R Z4848 u72 72),Z7754,(R u90 Z1271 90)⟩,⟨(R Z2134 u106 106),Z5764,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u40 Z2876 40),Z6456,(R u40 Z2876 40),(R u40 Z2876 40)⟩⟩,⟨⟨(R u15 Z529 15),(R (R Z3992 u72 72) u87 87),Z7160,(R u15 Z529 15)⟩,⟨Z1482,Z4987,Z1482,Z1482⟩,⟨Z2276,Z5862,Z2276,Z2276⟩,⟨(R u63 Z3127 63),Z6618,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z694,(R Z4428 u96 96),(R Z7287 u82 82),Z694⟩,⟨Z1786,(R (R Z5141 u96 96) u106 106),Z1786,Z1786⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6062,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3269 63),(R (R Z6759 u68 68) u82 82),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3585,(R Z6912 u82 82),(R u1 Z40 1)⟩,⟨(R u84 Z951 84),(R Z4726 u120 120),Z7658,(R u84 Z951 84)⟩,⟨(R u38 Z1943 38),(R Z5662 u96 96),(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨(R Z2673 u20 20),(R Z6227 u82 82),(R Z2673 u20 20),(R Z2673 u20 20)⟩⟩,⟨⟨(R u15 Z315 15),Z3795,Z7034,(R u15 Z315 15)⟩,⟨Z1350,(R Z4866 u72 72),Z7785,Z1350⟩,⟨(R u58 Z2155 58),(R Z5780 u120 120),(R u58 Z2155 58),(R u58 Z2155 58)⟩,⟨(R u58 Z2968 58),Z6515,(R u58 Z2968 58),(R u58 Z2968 58)⟩⟩,⟨⟨Z579,(R Z4034 u72 72),(R Z7192 u82 82),Z579⟩,⟨(R (R Z1526 u22 22) u26 26),(R Z5010 u96 96),(R (R Z1526 u22 22) u26 26),(R (R Z1526 u22 22) u26 26)⟩,⟨Z2316,Z5947,Z2316,Z2316⟩,⟨(R u58 Z3182 58),Z6674,(R u58 Z3182 58),(R u58 Z3182 58)⟩⟩,⟨⟨Z719,Z4474,Z7353,Z719⟩,⟨Z1817,Z5168,Z1817,Z1817⟩,⟨(R Z2504 u104 104),Z6087,(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨Z3324,(R Z6810 u68 68),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3633,Z6943,(R u1 Z104 1)⟩,⟨(R u86 Z1059 86),(R Z4755 u72 72),Z7689,(R u86 Z1059 86)⟩,⟨(R u40 (R u38 Z2033 38) 40),(R (R Z5710 u96 96) u106 106),(R u40 (R u38 Z2033 38) 40),(R u40 (R u38 Z2033 38) 40)⟩,⟨(R u113 Z2727 113),Z6272,(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R u1 Z426 1),Z3854,Z7071,(R u1 Z426 1)⟩,⟨Z1390,(R Z4890 u72 72),Z7835,Z1390⟩,⟨Z2236,Z5826,Z2236,Z2236⟩,⟨(R u127 Z3049 127),Z6552,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R Z613 u68 68),Z4106,(R Z7234 u82 82),(R Z613 u68 68)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5038 u106 106),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2348,(R Z5990 u68 68),Z2348,Z2348⟩,⟨(R Z3228 u122 122),Z6704,(R Z3228 u122 122),(R Z3228 u122 122)⟩⟩,⟨⟨(R u79 Z742 79),(R (R Z4544 u96 96) u120 120),Z7424,(R u79 Z742 79)⟩,⟨Z1833,(R Z5190 u120 120),Z1833,Z1833⟩,⟨(R u113 Z2532 113),Z6132,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3417,(R Z6834 u68 68),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R Z167 u20 20),Z3704,Z6979,(R Z167 u20 20)⟩,⟨(R Z1150 u24 24),(R (R (R Z4810 u72 72) u87 87) u120 120),Z7723,(R Z1150 u24 24)⟩,⟨(R u40 Z2055 40),(R Z5738 u96 96),(R u40 Z2055 40),(R u40 Z2055 40)⟩,⟨(R u86 Z2797 86),Z6407,(R u86 Z2797 86),(R u86 Z2797 86)⟩⟩,⟨⟨(R Z483 u26 26),Z3882,Z7126,(R Z483 u26 26)⟩,⟨(R u84 Z1429 84),Z4911,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2253,(R (R Z5844 u106 106) u120 120),Z2253,Z2253⟩,⟨Z3091,Z6584,Z3091,Z3091⟩⟩,⟨⟨(R u79 Z657 79),Z4174,(R Z7254 u82 82),(R u79 Z657 79)⟩,⟨Z1712,(R Z5055 u120 120),Z1712,Z1712⟩,⟨Z2364,(R Z6020 u68 68),Z2364,Z2364⟩,⟨(R u127 Z3252 127),(R Z6735 u68 68),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u15 Z759 15),Z4636,Z7567,(R u15 Z759 15)⟩,⟨Z1871,(R Z5498 u87 87),Z1871,Z1871⟩,⟨(R u58 (R u49 Z2549 49) 58),Z6162,(R u58 (R u49 Z2549 49) 58),(R u58 (R u49 Z2549 49) 58)⟩,⟨Z3465,(R Z6860 u68 68),Z3465,Z3465⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3493,(R Z6874 u68 68),(R u1 Z4 1)⟩,⟨(R u15 Z764 15),(R Z4656 u106 106),Z7586,(R u15 Z764 15)⟩,⟨Z1911,(R Z5508 u87 87),Z1911,Z1911⟩,⟨(R u113 Z2573 113),(R Z6174 u82 82),(R u113 Z2573 113),(R u113 Z2573 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3719,Z6989,(R u1 Z206 1)⟩,⟨Z1235,(R (R Z4831 u72 72) u106 106),Z7730,Z1235⟩,⟨Z2104,(R (R Z5744 u96 96) u120 120),Z2104,Z2104⟩,⟨(R u63 Z2814 63),Z6416,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u90 Z491 90),(R Z3894 u72 72),Z7133,(R u90 Z491 90)⟩,⟨(R u84 Z1440 84),(R Z4918 u120 120),(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨Z2258,(R (R Z5850 u106 106) u120 120),Z2258,Z2258⟩,⟨Z3116,Z6592,Z3116,Z3116⟩⟩,⟨⟨Z671,Z4188,(R Z7263 u82 82),Z671⟩,⟨(R u38 Z1730 38),(R Z5116 u96 96),(R u38 Z1730 38),(R u38 Z1730 38)⟩,⟨Z2377,Z6031,Z2377,Z2377⟩,⟨(R u127 Z3257 127),(R Z6742 u68 68),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3553,Z6898,(R u65 Z28 65)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4696,Z7641,(R u113 (R u65 Z857 65) 113)⟩,⟨(R u38 Z1932 38),(R (R Z5635 u106 106) u120 120),(R u38 Z1932 38),(R u38 Z1932 38)⟩,⟨(R u113 Z2635 113),(R Z6210 u82 82),(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨(R u38 Z251 38),Z3759,Z7013,(R u38 Z251 38)⟩,⟨(R u90 Z1320 90),(R (R Z4854 u72 72) u96 96),Z7760,(R u90 Z1320 90)⟩,⟨Z2140,(R Z5769 u106 106),Z2140,Z2140⟩,⟨(R u58 (R u49 Z2920 49) 58),Z6472,(R u58 (R u49 Z2920 49) 58),(R u58 (R u49 Z2920 49) 58)⟩⟩,⟨⟨(R u79 Z545 79),(R (R Z4006 u72 72) u96 96),Z7168,(R u79 Z545 79)⟩,⟨Z1496,Z4994,Z1496,Z1496⟩,⟨Z2287,(R Z5869 u120 120),Z2287,Z2287⟩,⟨(R u127 Z3151 127),Z6624,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z704,(R Z4444 u106 106),Z7321,Z704⟩,⟨Z1797,Z5149,Z1797,Z1797⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6068,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3274 63),(R Z6770 u68 68),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3602,Z6920,(R u1 Z45 1)⟩,⟨(R u88 (R u84 Z1003 84) 88),(R Z4739 u72 72),Z7673,(R u88 (R u84 Z1003 84) 88)⟩,⟨Z2015,Z5671,Z2015,Z2015⟩,⟨(R u84 Z2688 84),Z6246,(R u84 Z2688 84),(R u84 Z2688 84)⟩⟩,⟨⟨(R (R Z349 u72 72) u87 87),Z3813,(R Z7045 u82 82),(R (R Z349 u72 72) u87 87)⟩,⟨Z1364,(R Z4879 u72 72),Z7803,Z1364⟩,⟨Z2197,Z5785,Z2197,Z2197⟩,⟨(R u58 (R Z2989 u26 26) 58),Z6535,(R u58 (R Z2989 u26 26) 58),(R u58 (R Z2989 u26 26) 58)⟩⟩,⟨⟨Z587,(R Z4044 u72 72),(R Z7200 u82 82),Z587⟩,⟨(R u86 Z1535 86),Z5017,(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨Z2327,(R Z5959 u68 68),Z2327,Z2327⟩,⟨(R u58 Z3194 58),Z6682,(R u58 Z3194 58),(R u58 Z3194 58)⟩⟩,⟨⟨(R u15 Z726 15),Z4492,Z7359,(R u15 Z726 15)⟩,⟨Z1822,(R (R Z5175 u106 106) u120 120),Z1822,Z1822⟩,⟨(R u49 Z2514 49),Z6094,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3351,(R Z6819 u68 68),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3644,Z6966,(R u65 Z130 65)⟩,⟨(R u86 Z1111 86),(R (R Z4761 u72 72) u106 106),Z7695,(R u86 Z1111 86)⟩,⟨(R u40 Z2040 40),(R Z5716 u96 96),(R u40 Z2040 40),(R u40 Z2040 40)⟩,⟨(R u113 Z2739 113),Z6286,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u65 Z441 65),Z3864,Z7108,(R u65 Z441 65)⟩,⟨Z1401,(R (R Z4895 u72 72) u120 120),Z7844,Z1401⟩,⟨Z2242,(R Z5832 u120 120),Z2242,Z2242⟩,⟨(R u127 Z3061 127),Z6559,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z618,Z4116,(R Z7240 u82 82),Z618⟩,⟨(R Z1630 u24 24),Z5043,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u38 Z2353 38),(R Z5996 u68 68),(R u38 Z2353 38),(R u38 Z2353 38)⟩,⟨(R u63 Z3237 63),(R Z6720 u68 68),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u79 Z747 79),Z4572,Z7444,(R u79 Z747 79)⟩,⟨Z1838,(R (R Z5451 u87 87) u120 120),Z1838,Z1838⟩,⟨(R u113 Z2537 113),Z6139,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3434,(R Z6840 u68 68),Z3434,Z3434⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3500,(R Z6881 u68 68),(R u1 Z9 1)⟩,⟨(R u15 Z768 15),(R (R Z4663 u106 106) u120 120),Z7608,(R u15 Z768 15)⟩,⟨(R Z1918 u102 102),(R Z5598 u96 96),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u49 Z2596 49),(R Z6188 u82 82),(R u49 Z2596 49),(R u49 Z2596 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3726,Z6995,(R u65 Z221 65)⟩,⟨(R Z1260 u26 26),(R Z4837 u72 72),Z7738,(R Z1260 u26 26)⟩,⟨Z2121,(R Z5749 u96 96),Z2121,Z2121⟩,⟨Z2829,Z6430,Z2829,Z2829⟩⟩,⟨⟨(R u90 Z502 90),Z3959,Z7139,(R u90 Z502 90)⟩,⟨Z1455,(R Z4962 u87 87),Z1455,Z1455⟩,⟨Z2262,(R Z5854 u120 120),Z2262,Z2262⟩,⟨(R Z3120 u122 122),Z6606,(R Z3120 u122 122),(R Z3120 u122 122)⟩⟩,⟨⟨Z685,(R Z4340 u87 87),(R Z7270 u82 82),Z685⟩,⟨(R (R Z1760 u102 102) u106 106),Z5126,(R (R Z1760 u102 102) u106 106),(R (R Z1760 u102 102) u106 106)⟩,⟨(R (R Z2395 u102 102) u106 106),(R Z6036 u82 82),(R (R Z2395 u102 102) u106 106),(R (R Z2395 u102 102) u106 106)⟩,⟨(R u127 Z3261 127),(R (R Z6748 u68 68) u82 82),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3560,(R Z6904 u82 82),(R u65 Z32 65)⟩,⟨(R (R Z888 u20 20) u26 26),Z4708,Z7647,(R (R Z888 u20 20) u26 26)⟩,⟨(R u40 (R u38 Z1936 38) 40),(R Z5650 u120 120),(R u40 (R u38 Z1936 38) 40),(R u40 (R u38 Z1936 38) 40)⟩,⟨Z2655,(R Z6216 u82 82),Z2655,Z2655⟩⟩,⟨⟨(R Z268 u22 22),Z3765,Z7024,(R Z268 u22 22)⟩,⟨(R (R u90 (R Z1338 u82 82) 90) u122 122),(R (R Z4858 u72 72) u96 96),Z7766,(R (R u90 (R Z1338 u82 82) 90) u122 122)⟩,⟨(R u58 Z2146 58),(R Z5773 u106 106),(R u58 Z2146 58),(R u58 Z2146 58)⟩,⟨(R u113 Z2952 113),Z6486,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4018 u72 72),(R Z7179 u82 82),(R u79 Z556 79)⟩,⟨Z1503,Z5001,Z1503,Z1503⟩,⟨(R Z2291 u106 106),(R Z5875 u68 68),(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨(R u127 Z3162 127),Z6659,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z712,Z4454,Z7333,Z712⟩,⟨Z1808,Z5153,Z1808,Z1808⟩,⟨Z2477,Z6078,Z2477,Z2477⟩,⟨(R (R Z3316 u96 96) u120 120),(R Z6783 u68 68),(R (R Z3316 u96 96) u120 120),(R (R Z3316 u96 96) u120 120)⟩⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u82 82),Z3615,Z6924,(R (R Z87 u68 68) u82 82)⟩,⟨Z1037,(R (R Z4744 u72 72) u106 106),Z7678,Z1037⟩,⟨(R Z2024 u104 104),(R Z5691 u106 106),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨Z2700,Z6255,Z2700,Z2700⟩⟩,⟨⟨Z406,Z3830,(R Z7050 u82 82),Z406⟩,⟨Z1370,(R (R Z4883 u72 72) u106 106),Z7808,Z1370⟩,⟨Z2217,(R Z5818 u106 106),Z2217,Z2217⟩,⟨(R u63 Z3024 63),Z6540,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z595,Z4072,(R Z7225 u82 82),Z595⟩,⟨(R u90 Z1545 90),Z5030,(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨Z2338,(R (R Z5964 u68 68) u82 82),Z2338,Z2338⟩,⟨Z3211,Z6691,Z3211,Z3211⟩⟩,⟨⟨(R u15 Z732 15),(R Z4502 u120 120),Z7366,(R u15 Z732 15)⟩,⟨Z1826,(R Z5180 u120 120),Z1826,Z1826⟩,⟨(R u113 Z2525 113),(R Z6103 u82 82),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3375,(R Z6824 u68 68),Z3375,Z3375⟩⟩⟩,⟨⟨⟨Z152,Z3661,Z6971,Z152⟩,⟨(R u88 (R u86 Z1118 86) 88),(R Z4766 u72 72),Z7708,(R u88 (R u86 Z1118 86) 88)⟩,⟨(R u40 (R u38 Z2044 38) 40),(R Z5728 u96 96),(R u40 (R u38 Z2044 38) 40),(R u40 (R u38 Z2044 38) 40)⟩,⟨Z2750,Z6311,Z2750,Z2750⟩⟩,⟨⟨(R u65 Z450 65),Z3874,Z7116,(R u65 Z450 65)⟩,⟨(R (R Z1416 u20 20) u26 26),(R Z4900 u72 72),(R (R Z1416 u20 20) u26 26),(R (R Z1416 u20 20) u26 26)⟩,⟨Z2246,(R Z5836 u120 120),Z2246,Z2246⟩,⟨Z3071,Z6564,Z3071,Z3071⟩⟩,⟨⟨(R u15 Z632 15),Z4142,(R Z7245 u82 82),(R u15 Z632 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5047,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u38 Z2357 38),(R Z6007 u68 68),(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨(R u63 Z3242 63),(R Z6725 u68 68),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u79 Z751 79),Z4584,Z7462,(R u79 Z751 79)⟩,⟨Z1858,(R (R Z5463 u87 87) u96 96),Z1858,Z1858⟩,⟨(R u49 Z2542 49),Z6151,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3454,(R Z6845 u68 68),Z3454,Z3454⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3506,Z6889,(R u65 Z20 65)⟩,⟨(R (R Z810 u72 72) u96 96),Z4676,Z7630,(R (R Z810 u72 72) u96 96)⟩,⟨Z1923,(R Z5607 u96 96),Z1923,Z1923⟩,⟨(R u49 Z2610 49),(R Z6195 u82 82),(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3733,Z6999,(R u65 Z232 65)⟩,⟨(R u90 Z1265 90),(R Z4845 u72 72),Z7744,(R u90 Z1265 90)⟩,⟨(R Z2130 u106 106),(R Z5761 u106 106),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨Z2860,Z6444,Z2860,Z2860⟩⟩,⟨⟨(R u15 Z518 15),(R Z3978 u72 72),Z7150,(R u15 Z518 15)⟩,⟨Z1470,Z4979,Z1470,Z1470⟩,⟨Z2273,Z5858,Z2273,Z2273⟩,⟨Z3124,Z6612,Z3124,Z3124⟩⟩,⟨⟨Z691,(R (R Z4358 u87 87) u120 120),(R Z7283 u82 82),Z691⟩,⟨Z1765,(R Z5135 u120 120),Z1765,Z1765⟩,⟨(R (R Z2399 u102 102) u106 106),Z6050,(R (R Z2399 u102 102) u106 106),(R (R Z2399 u102 102) u106 106)⟩,⟨(R u63 Z3266 63),(R (R Z6755 u68 68) u82 82),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3577,(R Z6908 u82 82),(R u1 Z37 1)⟩,⟨Z935,Z4716,Z7654,Z935⟩,⟨(R u40 (R u38 Z1940 38) 40),(R Z5659 u96 96),(R u40 (R u38 Z1940 38) 40),(R u40 (R u38 Z1940 38) 40)⟩,⟨(R Z2670 u20 20),(R Z6223 u82 82),(R Z2670 u20 20),(R Z2670 u20 20)⟩⟩,⟨⟨Z300,Z3774,Z7029,Z300⟩,⟨Z1343,(R Z4863 u72 72),Z7774,Z1343⟩,⟨Z2151,Z5777,Z2151,Z2151⟩,⟨(R u113 Z2958 113),Z6510,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z567,(R Z4026 u72 72),(R Z7186 u82 82),Z567⟩,⟨(R (R Z1521 u22 22) u26 26),(R Z5007 u96 96),(R (R Z1521 u22 22) u26 26),(R (R Z1521 u22 22) u26 26)⟩,⟨Z2295,Z5923,Z2295,Z2295⟩,⟨(R u127 Z3166 127),Z6666,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z716,Z4462,Z7348,Z716⟩,⟨Z1813,(R Z5165 u106 106),Z1813,Z1813⟩,⟨(R Z2501 u104 104),Z6083,(R Z2501 u104 104),(R Z2501 u104 104)⟩,⟨Z3320,(R Z6791 u68 68),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3619,Z6929,(R u1 Z91 1)⟩,⟨(R Z1048 u22 22),(R (R Z4748 u72 72) u120 120),Z7683,(R Z1048 u22 22)⟩,⟨Z2029,(R Z5705 u120 120),Z2029,Z2029⟩,⟨(R u49 Z2713 49),Z6262,(R u49 Z2713 49),(R u49 Z2713 49)⟩⟩,⟨⟨(R u1 Z415 1),Z3847,Z7062,(R u1 Z415 1)⟩,⟨Z1383,(R (R Z4887 u72 72) u106 106),Z7813,Z1383⟩,⟨Z2224,Z5823,Z2224,Z2224⟩,⟨(R u63 Z3035 63),Z6549,(R u63 Z3035 63),(R u63 Z3035 63)⟩⟩,⟨⟨Z607,(R Z4096 u106 106),(R Z7230 u82 82),Z607⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5035,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2344,(R Z5978 u68 68),Z2344,Z2344⟩,⟨(R Z3225 u122 122),Z6696,(R Z3225 u122 122),(R Z3225 u122 122)⟩⟩,⟨⟨(R u15 Z738 15),Z4512,Z7390,(R u15 Z738 15)⟩,⟨(R u40 Z1830 40),Z5186,(R u40 Z1830 40),(R u40 Z1830 40)⟩,⟨(R u113 Z2529 113),Z6127,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3403,(R Z6829 u68 68),Z3403,Z3403⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3697,Z6976,(R Z164 u20 20)⟩,⟨Z1142,(R (R Z4803 u72 72) u87 87),Z7719,Z1142⟩,⟨(R u40 Z2048 40),(R (R (R Z5735 u96 96) u106 106) u120 120),(R u40 Z2048 40),(R u40 Z2048 40)⟩,⟨(R u38 Z2767 38),Z6338,(R u38 Z2767 38),(R u38 Z2767 38)⟩⟩,⟨⟨Z472,Z3879,Z7123,Z472⟩,⟨(R u90 Z1423 90),Z4908,(R u90 Z1423 90),(R u90 Z1423 90)⟩,⟨Z2250,(R Z5841 u106 106),Z2250,Z2250⟩,⟨(R u58 Z3085 58),Z6578,(R u58 Z3085 58),(R u58 Z3085 58)⟩⟩,⟨⟨(R u79 Z647 79),(R Z4164 u106 106),(R Z7251 u82 82),(R u79 Z647 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5052,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2361,(R Z6012 u68 68),Z2361,Z2361⟩,⟨(R u127 Z3249 127),(R Z6729 u68 68),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z755 79),Z4630,Z7479,(R u79 Z755 79)⟩,⟨(R Z1868 u68 68),(R (R (R Z5491 u87 87) u106 106) u120 120),(R Z1868 u68 68),(R Z1868 u68 68)⟩,⟨(R u58 (R u49 Z2546 49) 58),Z6158,(R u58 (R u49 Z2546 49) 58),(R u58 (R u49 Z2546 49) 58)⟩,⟨Z3460,(R Z6853 u68 68),Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3539,Z6893,(R u65 Z24 65)⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z4684 u120 120),Z7637,(R u49 (R u1 Z830 1) 49)⟩,⟨(R u40 (R u38 Z1928 38) 40),Z5626,(R u40 (R u38 Z1928 38) 40),(R u40 (R u38 Z1928 38) 40)⟩,⟨(R u113 Z2624 113),(R Z6200 u82 82),(R u113 Z2624 113),(R u113 Z2624 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3739,Z7007,(R u65 Z239 65)⟩,⟨Z1280,(R (R Z4849 u72 72) u96 96),Z7755,Z1280⟩,⟨Z2135,(R Z5765 u120 120),Z2135,Z2135⟩,⟨(R Z2881 u24 24),Z6458,(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R u15 Z531 15),(R Z3998 u72 72),Z7161,(R u15 Z531 15)⟩,⟨Z1490,(R Z4988 u120 120),Z1490,Z1490⟩,⟨Z2277,(R Z5863 u120 120),Z2277,Z2277⟩,⟨(R u63 Z3128 63),Z6619,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z695,Z4430,(R Z7288 u82 82),Z695⟩,⟨Z1787,(R Z5144 u96 96),Z1787,Z1787⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6063,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3270 63),(R (R Z6760 u68 68) u82 82),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3589,(R Z6913 u82 82),(R u1 Z41 1)⟩,⟨(R u84 Z952 84),(R Z4728 u120 120),Z7662,(R u84 Z952 84)⟩,⟨(R u38 Z1944 38),(R Z5665 u106 106),(R u38 Z1944 38),(R u38 Z1944 38)⟩,⟨Z2681,(R Z6228 u82 82),Z2681,Z2681⟩⟩,⟨⟨(R u15 Z318 15),Z3797,(R Z7037 u82 82),(R u15 Z318 15)⟩,⟨Z1355,(R Z4867 u72 72),Z7788,Z1355⟩,⟨(R u58 Z2156 58),Z5781,(R u58 Z2156 58),(R u58 Z2156 58)⟩,⟨(R u58 Z2971 58),Z6519,(R u58 Z2971 58),(R u58 Z2971 58)⟩⟩,⟨⟨Z580,(R Z4036 u72 72),(R Z7193 u82 82),Z580⟩,⟨(R u90 (R u86 Z1531 86) 90),(R Z5011 u96 96),(R u90 (R u86 Z1531 86) 90),(R u90 (R u86 Z1531 86) 90)⟩,⟨Z2317,(R Z5954 u68 68),Z2317,Z2317⟩,⟨(R u58 Z3184 58),Z6675,(R u58 Z3184 58),(R u58 Z3184 58)⟩⟩,⟨⟨Z720,Z4476,Z7354,Z720⟩,⟨Z1818,(R Z5169 u120 120),Z1818,Z1818⟩,⟨(R Z2505 u104 104),Z6088,(R Z2505 u104 104),(R Z2505 u104 104)⟩,⟨Z3325,(R Z6812 u68 68),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3637,Z6944,(R u65 Z126 65)⟩,⟨(R Z1075 u87 87),(R Z4756 u72 72),Z7691,(R Z1075 u87 87)⟩,⟨(R u40 (R u38 Z2034 38) 40),(R Z5711 u96 96),(R u40 (R u38 Z2034 38) 40),(R u40 (R u38 Z2034 38) 40)⟩,⟨(R u113 Z2731 113),Z6274,(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨Z429,Z3858,Z7077,Z429⟩,⟨Z1392,(R (R Z4891 u72 72) u120 120),Z7837,Z1392⟩,⟨Z2237,Z5827,Z2237,Z2237⟩,⟨(R u127 Z3050 127),Z6554,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z614,Z4108,(R Z7235 u82 82),Z614⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z5039 u106 106) u120 120),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2349,(R Z5991 u68 68),Z2349,Z2349⟩,⟨(R Z3229 u122 122),(R Z6713 u68 68),(R Z3229 u122 122),(R Z3229 u122 122)⟩⟩,⟨⟨(R u79 Z743 79),(R Z4548 u96 96),Z7429,(R u79 Z743 79)⟩,⟨Z1834,(R Z5191 u120 120),Z1834,Z1834⟩,⟨(R u113 Z2533 113),Z6134,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3418,(R Z6835 u68 68),Z3418,Z3418⟩⟩⟩,⟨⟨⟨Z194,Z3706,Z6980,Z194⟩,⟨(R Z1151 u24 24),(R (R Z4811 u72 72) u87 87),Z7724,(R Z1151 u24 24)⟩,⟨Z2083,(R Z5739 u96 96),Z2083,Z2083⟩,⟨(R (R Z2800 u102 102) u120 120),Z6410,(R (R Z2800 u102 102) u120 120),(R (R Z2800 u102 102) u120 120)⟩⟩,⟨⟨(R Z484 u26 26),Z3883,Z7128,(R Z484 u26 26)⟩,⟨Z1430,Z4913,Z1430,Z1430⟩,⟨Z2254,(R Z5846 u106 106),Z2254,Z2254⟩,⟨Z3096,Z6586,Z3096,Z3096⟩⟩,⟨⟨(R u79 Z658 79),Z4176,(R Z7255 u82 82),(R u79 Z658 79)⟩,⟨(R u38 Z1723 38),Z5056,(R u38 Z1723 38),(R u38 Z1723 38)⟩,⟨(R u38 Z2365 38),(R Z6022 u68 68),(R u38 Z2365 38),(R u38 Z2365 38)⟩,⟨(R u127 Z3253 127),(R Z6736 u68 68),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u15 Z760 15),(R Z4640 u120 120),Z7573,(R u15 Z760 15)⟩,⟨(R u38 Z1873 38),(R (R Z5503 u87 87) u120 120),(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R u58 (R u49 Z2550 49) 58),Z6163,(R u58 (R u49 Z2550 49) 58),(R u58 (R u49 Z2550 49) 58)⟩,⟨Z3467,(R Z6861 u68 68),Z3467,Z3467⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3495,(R Z6875 u68 68),(R u1 Z5 1)⟩,⟨(R u15 Z765 15),(R Z4658 u106 106),Z7588,(R u15 Z765 15)⟩,⟨Z1912,(R Z5587 u96 96),Z1912,Z1912⟩,⟨(R (R Z2593 u82 82) u122 122),(R Z6182 u82 82),(R (R Z2593 u82 82) u122 122),(R (R Z2593 u82 82) u122 122)⟩⟩,⟨⟨(R u1 Z207 1),Z3722,Z6990,(R u1 Z207 1)⟩,⟨(R Z1256 u26 26),(R Z4832 u72 72),Z7733,(R Z1256 u26 26)⟩,⟨Z2107,(R Z5746 u96 96),Z2107,Z2107⟩,⟨(R u63 Z2815 63),Z6418,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨Z496,(R Z3895 u72 72),Z7134,Z496⟩,⟨Z1447,Z4919,Z1447,Z1447⟩,⟨Z2259,(R (R Z5851 u106 106) u120 120),Z2259,Z2259⟩,⟨Z3117,Z6594,Z3117,Z3117⟩⟩,⟨⟨Z676,(R Z4320 u87 87),(R Z7267 u82 82),Z676⟩,⟨Z1736,Z5117,Z1736,Z1736⟩,⟨Z2378,Z6032,Z2378,Z2378⟩,⟨(R u127 Z3258 127),(R Z6743 u68 68),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3555,Z6899,(R u65 Z29 65)⟩,⟨(R (R (R Z885 u20 20) u22 22) u26 26),(R Z4698 u120 120),Z7643,(R (R (R Z885 u20 20) u22 22) u26 26)⟩,⟨(R u38 Z1933 38),(R Z5640 u120 120),(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨(R u113 Z2636 113),(R Z6211 u82 82),(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R u38 Z256 38),Z3760,Z7014,(R u38 Z256 38)⟩,⟨(R u90 Z1326 90),(R (R Z4855 u72 72) u96 96),Z7761,(R u90 Z1326 90)⟩,⟨(R u58 Z2142 58),(R Z5770 u106 106),(R u58 Z2142 58),(R u58 Z2142 58)⟩,⟨(R u58 (R u49 Z2921 49) 58),Z6474,(R u58 (R u49 Z2921 49) 58),(R u58 (R u49 Z2921 49) 58)⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z4008 u72 72) u96 96),Z7170,(R u79 Z550 79)⟩,⟨Z1497,(R Z4995 u106 106),Z1497,Z1497⟩,⟨Z2288,(R Z5870 u120 120),Z2288,Z2288⟩,⟨(R u127 Z3152 127),Z6654,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z706,Z4446,Z7322,Z706⟩,⟨Z1798,(R Z5150 u106 106),Z1798,Z1798⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6070,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3291 127),(R Z6773 u68 68),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3604,Z6921,(R u65 Z66 65)⟩,⟨(R u88 (R u84 Z1014 84) 88),(R (R Z4740 u72 72) u96 96),Z7674,(R u88 (R u84 Z1014 84) 88)⟩,⟨Z2016,Z5683,Z2016,Z2016⟩,⟨(R u84 Z2689 84),Z6248,(R u84 Z2689 84),(R u84 Z2689 84)⟩⟩,⟨⟨(R u40 Z360 40),Z3820,(R Z7047 u82 82),(R u40 Z360 40)⟩,⟨Z1366,(R (R Z4880 u72 72) u120 120),Z7804,Z1366⟩,⟨Z2211,(R Z5786 u120 120),Z2211,Z2211⟩,⟨(R u58 (R Z2990 u26 26) 58),Z6536,(R u58 (R Z2990 u26 26) 58),(R u58 (R Z2990 u26 26) 58)⟩⟩,⟨⟨Z588,(R Z4046 u72 72),(R Z7216 u82 82),Z588⟩,⟨Z1536,(R Z5018 u120 120),Z1536,Z1536⟩,⟨Z2328,(R Z5960 u68 68),Z2328,Z2328⟩,⟨(R u58 Z3195 58),Z6683,(R u58 Z3195 58),(R u58 Z3195 58)⟩⟩,⟨⟨(R u15 Z727 15),Z4496,Z7360,(R u15 Z727 15)⟩,⟨(R u40 Z1823 40),(R Z5176 u106 106),(R u40 Z1823 40),(R u40 Z1823 40)⟩,⟨(R u49 Z2515 49),Z6095,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3352,(R Z6820 u68 68),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R Z139 u68 68),Z3647,Z6967,(R Z139 u68 68)⟩,⟨(R u86 Z1112 86),(R Z4762 u72 72),Z7702,(R u86 Z1112 86)⟩,⟨(R u40 (R u38 Z2041 38) 40),(R (R Z5725 u96 96) u106 106),(R u40 (R u38 Z2041 38) 40),(R u40 (R u38 Z2041 38) 40)⟩,⟨(R u113 Z2743 113),Z6288,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u65 Z446 65),Z3866,Z7110,(R u65 Z446 65)⟩,⟨Z1404,(R Z4897 u72 72),Z7846,Z1404⟩,⟨Z2243,Z5833,Z2243,Z2243⟩,⟨(R u127 Z3062 127),Z6560,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u15 Z621 15),Z4120,(R Z7242 u82 82),(R u15 Z621 15)⟩,⟨(R Z1631 u24 24),(R Z5044 u120 120),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨Z2354,(R Z5998 u68 68),Z2354,Z2354⟩,⟨(R u63 Z3238 63),(R Z6721 u68 68),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u79 Z748 79),Z4574,Z7450,(R u79 Z748 79)⟩,⟨Z1846,(R Z5452 u87 87),Z1846,Z1846⟩,⟨(R u113 Z2538 113),Z6140,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3437,(R Z6842 u68 68),Z3437,Z3437⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3501,(R Z6884 u82 82),(R u1 Z12 1)⟩,⟨(R u79 Z785 79),(R (R Z4664 u106 106) u120 120),Z7609,(R u79 Z785 79)⟩,⟨(R Z1919 u102 102),(R (R Z5601 u96 96) u106 106),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u49 Z2597 49),(R Z6190 u82 82),(R u49 Z2597 49),(R u49 Z2597 49)⟩⟩,⟨⟨(R u65 Z225 65),Z3729,Z6996,(R u65 Z225 65)⟩,⟨Z1261,(R (R Z4838 u72 72) u96 96),Z7739,Z1261⟩,⟨Z2122,(R (R Z5750 u96 96) u120 120),Z2122,Z2122⟩,⟨(R u127 Z2846 127),Z6438,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R Z507 u106 106),(R Z3963 u120 120),Z7143,(R Z507 u106 106)⟩,⟨Z1456,(R (R Z4963 u87 87) u120 120),Z1456,Z1456⟩,⟨Z2263,Z5855,Z2263,Z2263⟩,⟨(R Z3121 u122 122),Z6607,(R Z3121 u122 122),(R Z3121 u122 122)⟩⟩,⟨⟨Z688,(R (R Z4344 u87 87) u106 106),(R Z7278 u82 82),Z688⟩,⟨(R Z1761 u102 102),Z5128,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R (R Z2396 u102 102) u106 106),Z6038,(R (R Z2396 u102 102) u106 106),(R (R Z2396 u102 102) u106 106)⟩,⟨(R u127 Z3263 127),(R (R Z6752 u68 68) u82 82),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3561,(R Z6905 u82 82),(R u65 Z34 65)⟩,⟨(R (R Z889 u22 22) u26 26),(R Z4710 u120 120),Z7648,(R (R Z889 u22 22) u26 26)⟩,⟨(R u40 (R u38 Z1937 38) 40),Z5652,(R u40 (R u38 Z1937 38) 40),(R u40 (R u38 Z1937 38) 40)⟩,⟨Z2664,(R Z6218 u82 82),Z2664,Z2664⟩⟩,⟨⟨(R u86 Z281 86),Z3767,Z7025,(R u86 Z281 86)⟩,⟨(R (R u90 (R Z1339 u82 82) 90) u122 122),(R Z4860 u72 72),Z7770,(R (R u90 (R Z1339 u82 82) 90) u122 122)⟩,⟨Z2147,Z5774,Z2147,Z2147⟩,⟨(R u113 Z2953 113),Z6488,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4020 u72 72),(R Z7180 u82 82),(R u79 Z557 79)⟩,⟨Z1504,(R Z5002 u96 96),Z1504,Z1504⟩,⟨(R Z2292 u106 106),Z5879,(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨(R u127 Z3163 127),Z6662,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z713,Z4456,Z7338,Z713⟩,⟨Z1809,(R Z5154 u120 120),Z1809,Z1809⟩,⟨Z2492,Z6079,Z2492,Z2492⟩,⟨Z3317,(R Z6785 u68 68),Z3317,Z3317⟩⟩⟩,⟨⟨⟨Z88,Z3616,Z6926,Z88⟩,⟨Z1038,(R Z4745 u72 72),Z7679,Z1038⟩,⟨(R Z2025 u104 104),(R Z5692 u106 106),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u49 Z2701 49),Z6256,(R u49 Z2701 49),(R u49 Z2701 49)⟩⟩,⟨⟨(R u1 Z408 1),Z3832,(R Z7051 u82 82),(R u1 Z408 1)⟩,⟨Z1371,(R (R Z4884 u72 72) u106 106),Z7809,Z1371⟩,⟨Z2218,(R Z5819 u106 106),Z2218,Z2218⟩,⟨(R u63 Z3025 63),Z6546,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z601,(R Z4080 u96 96),(R Z7227 u82 82),Z601⟩,⟨(R u86 Z1546 86),Z5031,(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨Z2339,(R Z5966 u68 68),Z2339,Z2339⟩,⟨Z3217,Z6692,Z3217,Z3217⟩⟩,⟨⟨(R u15 Z734 15),(R Z4504 u120 120),Z7368,(R u15 Z734 15)⟩,⟨Z1827,Z5181,Z1827,Z1827⟩,⟨(R u113 Z2526 113),(R Z6104 u82 82),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3378,(R Z6825 u68 68),Z3378,Z3378⟩⟩⟩,⟨⟨⟨Z156,Z3674,Z6972,Z156⟩,⟨(R u86 Z1122 86),(R Z4767 u72 72),Z7709,(R u86 Z1122 86)⟩,⟨(R u40 (R u38 Z2045 38) 40),(R (R Z5729 u96 96) u120 120),(R u40 (R u38 Z2045 38) 40),(R u40 (R u38 Z2045 38) 40)⟩,⟨Z2753,Z6316,Z2753,Z2753⟩⟩,⟨⟨(R u65 Z452 65),Z3875,Z7118,(R u65 Z452 65)⟩,⟨(R (R Z1418 u20 20) u26 26),(R (R Z4901 u72 72) u120 120),(R (R Z1418 u20 20) u26 26),(R (R Z1418 u20 20) u26 26)⟩,⟨Z2247,(R Z5838 u106 106),Z2247,Z2247⟩,⟨(R u58 Z3073 58),Z6570,(R u58 Z3073 58),(R u58 Z3073 58)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4146 u96 96),(R Z7246 u82 82),(R u15 Z634 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5048 u120 120),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2358,(R Z6008 u68 68),Z2358,Z2358⟩,⟨(R u63 Z3244 63),(R Z6726 u68 68),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u79 Z752 79),Z4588,Z7474,(R u79 Z752 79)⟩,⟨(R Z1865 u104 104),(R (R Z5466 u87 87) u106 106),(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨(R u58 (R u49 Z2543 49) 58),Z6152,(R u58 (R u49 Z2543 49) 58),(R u58 (R u49 Z2543 49) 58)⟩,⟨Z3455,(R Z6846 u68 68),Z3455,Z3455⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3517,Z6890,(R u65 Z21 65)⟩,⟨Z811,Z4678,Z7633,Z811⟩,⟨(R u40 (R u38 Z1925 38) 40),(R Z5610 u106 106),(R u40 (R u38 Z1925 38) 40),(R u40 (R u38 Z1925 38) 40)⟩,⟨(R u113 Z2621 113),(R Z6196 u82 82),(R u113 Z2621 113),(R u113 Z2621 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3735,Z7001,(R u65 Z233 65)⟩,⟨(R u90 Z1267 90),(R (R Z4846 u72 72) u120 120),Z7745,(R u90 Z1267 90)⟩,⟨(R Z2131 u106 106),Z5762,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z2870,Z6454,Z2870,Z2870⟩⟩,⟨⟨(R u15 Z519 15),(R Z3980 u72 72),Z7158,(R u15 Z519 15)⟩,⟨Z1471,(R Z4980 u96 96),Z1471,Z1471⟩,⟨Z2274,(R Z5860 u120 120),Z2274,Z2274⟩,⟨(R u63 Z3125 63),Z6615,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨Z692,(R Z4368 u87 87),(R Z7284 u82 82),Z692⟩,⟨Z1770,Z5136,Z1770,Z1770⟩,⟨(R (R Z2400 u102 102) u106 106),Z6054,(R (R Z2400 u102 102) u106 106),(R (R Z2400 u102 102) u106 106)⟩,⟨(R u63 Z3267 63),(R (R Z6756 u68 68) u82 82),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3578,(R Z6909 u82 82),(R u1 Z38 1)⟩,⟨(R Z940 u20 20),Z4720,Z7655,(R Z940 u20 20)⟩,⟨(R u38 Z1941 38),(R (R Z5660 u96 96) u120 120),(R u38 Z1941 38),(R u38 Z1941 38)⟩,⟨(R Z2671 u20 20),(R Z6225 u82 82),(R Z2671 u20 20),(R Z2671 u20 20)⟩⟩,⟨⟨(R u15 Z308 15),Z3793,Z7031,(R u15 Z308 15)⟩,⟨Z1344,(R Z4864 u72 72),Z7783,Z1344⟩,⟨(R u58 Z2152 58),Z5778,(R u58 Z2152 58),(R u58 Z2152 58)⟩,⟨(R Z2961 u122 122),Z6511,(R Z2961 u122 122),(R Z2961 u122 122)⟩⟩,⟨⟨Z573,(R Z4028 u72 72),(R Z7190 u82 82),Z573⟩,⟨(R (R Z1522 u22 22) u26 26),(R Z5008 u96 96),(R (R Z1522 u22 22) u26 26),(R (R Z1522 u22 22) u26 26)⟩,⟨Z2300,Z5931,Z2300,Z2300⟩,⟨Z3175,Z6667,Z3175,Z3175⟩⟩,⟨⟨Z717,Z4464,Z7350,Z717⟩,⟨Z1814,Z5166,Z1814,Z1814⟩,⟨(R Z2502 u104 104),Z6084,(R Z2502 u104 104),(R Z2502 u104 104)⟩,⟨Z3322,(R Z6807 u68 68),Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3620,Z6930,(R u1 Z92 1)⟩,⟨(R u86 Z1057 86),(R Z4749 u72 72),Z7685,(R u86 Z1057 86)⟩,⟨(R u40 (R u38 Z2031 38) 40),(R Z5706 u120 120),(R u40 (R u38 Z2031 38) 40),(R u40 (R u38 Z2031 38) 40)⟩,⟨(R u49 Z2718 49),Z6264,(R u49 Z2718 49),(R u49 Z2718 49)⟩⟩,⟨⟨(R u1 Z423 1),Z3848,Z7063,(R u1 Z423 1)⟩,⟨Z1388,(R (R Z4888 u72 72) u106 106),Z7815,Z1388⟩,⟨Z2229,Z5824,Z2229,Z2229⟩,⟨(R u63 Z3037 63),Z6550,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z610,Z4098,(R Z7232 u82 82),Z610⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5036 u106 106),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2345,(R Z5982 u68 68),Z2345,Z2345⟩,⟨(R Z3226 u122 122),Z6702,(R Z3226 u122 122),(R Z3226 u122 122)⟩⟩,⟨⟨(R u15 Z739 15),(R Z4538 u96 96),Z7395,(R u15 Z739 15)⟩,⟨(R u40 Z1831 40),(R Z5187 u120 120),(R u40 Z1831 40),(R u40 Z1831 40)⟩,⟨(R u113 Z2530 113),Z6130,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3412,(R Z6831 u68 68),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3699,Z6977,(R Z165 u20 20)⟩,⟨Z1145,(R (R (R Z4806 u72 72) u87 87) u106 106),Z7720,Z1145⟩,⟨(R u40 Z2049 40),(R (R Z5736 u96 96) u106 106),(R u40 Z2049 40),(R u40 Z2049 40)⟩,⟨(R Z2775 u22 22),Z6342,(R Z2775 u22 22),(R Z2775 u22 22)⟩⟩,⟨⟨(R Z480 u26 26),Z3880,Z7124,(R Z480 u26 26)⟩,⟨(R u90 Z1424 90),Z4909,(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨Z2251,(R Z5842 u106 106),Z2251,Z2251⟩,⟨(R u58 Z3086 58),Z6579,(R u58 Z3086 58),(R u58 Z3086 58)⟩⟩,⟨⟨(R u79 Z648 79),Z4168,(R Z7252 u82 82),(R u79 Z648 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5053,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u38 Z2362 38),(R Z6018 u68 68),(R u38 Z2362 38),(R u38 Z2362 38)⟩,⟨(R u127 Z3250 127),(R (R Z6731 u68 68) u82 82),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z757 79),Z4632,Z7481,(R u79 Z757 79)⟩,⟨(R (R Z1869 u68 68) u104 104),(R (R Z5492 u87 87) u106 106),(R (R Z1869 u68 68) u104 104),(R (R Z1869 u68 68) u104 104)⟩,⟨(R u49 Z2547 49),Z6159,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3462,(R Z6854 u68 68),Z3462,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3540,Z6895,(R u65 Z25 65)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4686,Z7638,(R u49 (R u1 Z831 1) 49)⟩,⟨(R u38 Z1929 38),Z5627,(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨(R u113 Z2632 113),(R Z6202 u82 82),(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨Z244,Z3741,Z7010,Z244⟩,⟨Z1287,(R (R Z4851 u72 72) u96 96),Z7756,Z1287⟩,⟨Z2137,Z5766,Z2137,Z2137⟩,⟨Z2912,Z6460,Z2912,Z2912⟩⟩,⟨⟨(R u79 Z539 79),(R Z4000 u72 72),Z7163,(R u79 Z539 79)⟩,⟨Z1491,Z4990,Z1491,Z1491⟩,⟨Z2278,Z5864,Z2278,Z2278⟩,⟨(R u63 Z3137 63),Z6620,(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨Z696,Z4432,(R Z7290 u82 82),Z696⟩,⟨Z1788,(R (R Z5145 u96 96) u120 120),Z1788,Z1788⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6064,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3271 63),(R (R Z6761 u68 68) u82 82),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3591,(R Z6914 u82 82),(R u1 Z42 1)⟩,⟨(R u84 Z953 84),(R Z4733 u72 72),Z7663,(R u84 Z953 84)⟩,⟨(R u38 Z1949 38),Z5668,(R u38 Z1949 38),(R u38 Z1949 38)⟩,⟨(R u84 Z2682 84),Z6234,(R u84 Z2682 84),(R u84 Z2682 84)⟩⟩,⟨⟨(R u15 Z320 15),Z3799,(R Z7041 u82 82),(R u15 Z320 15)⟩,⟨Z1356,(R (R Z4876 u72 72) u106 106),Z7789,Z1356⟩,⟨Z2158,Z5782,Z2158,Z2158⟩,⟨(R u58 Z2977 58),Z6522,(R u58 Z2977 58),(R u58 Z2977 58)⟩⟩,⟨⟨Z581,(R (R Z4038 u72 72) u120 120),(R Z7196 u82 82),Z581⟩,⟨(R u90 Z1532 90),(R Z5014 u106 106),(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨Z2318,(R Z5955 u68 68),Z2318,Z2318⟩,⟨Z3186,Z6678,Z3186,Z3186⟩⟩,⟨⟨Z721,Z4482,Z7356,Z721⟩,⟨(R u40 Z1819 40),(R Z5172 u106 106),(R u40 Z1819 40),(R u40 Z1819 40)⟩,⟨(R u49 Z2509 49),Z6090,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3326,(R Z6815 u68 68),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3639,Z6959,(R u65 Z127 65)⟩,⟨(R u88 (R u86 Z1104 86) 88),(R (R Z4757 u72 72) u96 96),Z7692,(R u88 (R u86 Z1104 86) 88)⟩,⟨(R u40 Z2037 40),(R Z5713 u96 96),(R u40 Z2037 40),(R u40 Z2037 40)⟩,⟨(R u113 Z2732 113),Z6276,(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R u65 Z434 65),Z3860,Z7078,(R u65 Z434 65)⟩,⟨Z1393,(R Z4892 u72 72),Z7838,Z1393⟩,⟨Z2238,Z5828,Z2238,Z2238⟩,⟨(R u127 Z3051 127),Z6555,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R Z615 u68 68),(R Z4110 u120 120),(R Z7236 u82 82),(R Z615 u68 68)⟩,⟨Z1619,(R Z5040 u106 106),Z1619,Z1619⟩,⟨(R u38 Z2350 38),(R Z5992 u68 68),(R u38 Z2350 38),(R u38 Z2350 38)⟩,⟨(R u63 Z3232 63),(R (R Z6714 u68 68) u82 82),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u79 Z744 79),(R Z4561 u106 106),Z7434,(R u79 Z744 79)⟩,⟨(R u40 Z1835 40),Z5192,(R u40 Z1835 40),(R u40 Z1835 40)⟩,⟨(R u113 Z2534 113),Z6135,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3420,(R Z6836 u68 68),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3710,Z6982,(R u1 Z199 1)⟩,⟨(R Z1153 u24 24),(R (R Z4812 u72 72) u87 87),Z7725,(R Z1153 u24 24)⟩,⟨Z2084,(R (R Z5740 u96 96) u120 120),Z2084,Z2084⟩,⟨Z2806,Z6411,Z2806,Z2806⟩⟩,⟨⟨(R Z485 u26 26),Z3884,Z7129,(R Z485 u26 26)⟩,⟨(R u90 (R u84 Z1434 84) 90),Z4915,(R u90 (R u84 Z1434 84) 90),(R u90 (R u84 Z1434 84) 90)⟩,⟨Z2255,(R (R Z5847 u106 106) u120 120),Z2255,Z2255⟩,⟨Z3105,Z6587,Z3105,Z3105⟩⟩,⟨⟨(R u79 Z659 79),(R Z4178 u120 120),(R Z7260 u82 82),(R u79 Z659 79)⟩,⟨Z1726,(R (R Z5099 u87 87) u120 120),Z1726,Z1726⟩,⟨(R u38 Z2366 38),(R Z6023 u68 68),(R u38 Z2366 38),(R u38 Z2366 38)⟩,⟨(R u127 Z3254 127),(R Z6737 u68 68),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u15 Z761 15),Z4644,Z7576,(R u15 Z761 15)⟩,⟨(R u38 Z1874 38),(R Z5504 u87 87),(R u38 Z1874 38),(R u38 Z1874 38)⟩,⟨(R u49 Z2551 49),Z6164,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3488,(R Z6870 u68 68),Z3488,Z3488⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3496,(R Z6876 u68 68),(R u1 Z7 1)⟩,⟨(R u15 Z766 15),(R Z4660 u106 106),Z7595,(R u15 Z766 15)⟩,⟨Z1913,Z5592,Z1913,Z1913⟩,⟨Z2594,(R Z6184 u82 82),Z2594,Z2594⟩⟩,⟨⟨(R u1 Z211 1),Z3724,Z6992,(R u1 Z211 1)⟩,⟨(R Z1257 u26 26),(R Z4834 u72 72),Z7735,(R Z1257 u26 26)⟩,⟨Z2108,(R (R Z5747 u96 96) u120 120),Z2108,Z2108⟩,⟨(R u63 Z2820 63),Z6426,(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨(R u90 Z497 90),Z3903,Z7135,(R u90 Z497 90)⟩,⟨Z1452,Z4920,Z1452,Z1452⟩,⟨Z2260,(R Z5852 u106 106),Z2260,Z2260⟩,⟨(R Z3118 u122 122),Z6595,(R Z3118 u122 122),(R Z3118 u122 122)⟩⟩,⟨⟨Z677,(R Z4324 u87 87),(R Z7268 u82 82),Z677⟩,⟨Z1754,Z5121,Z1754,Z1754⟩,⟨Z2384,(R Z6034 u82 82),Z2384,Z2384⟩,⟨(R u127 Z3259 127),(R Z6744 u68 68),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3557,(R Z6901 u82 82),(R u65 Z30 65)⟩,⟨(R (R (R Z886 u20 20) u22 22) u26 26),(R Z4700 u120 120),Z7644,(R (R (R Z886 u20 20) u22 22) u26 26)⟩,⟨(R u38 Z1934 38),(R Z5647 u120 120),(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨Z2645,(R Z6212 u82 82),Z2645,Z2645⟩⟩,⟨⟨Z258,Z3762,Z7022,Z258⟩,⟨(R u90 (R Z1335 u82 82) 90),(R (R (R Z4856 u72 72) u96 96) u120 120),Z7763,(R u90 (R Z1335 u82 82) 90)⟩,⟨(R u58 Z2144 58),(R (R Z5771 u106 106) u120 120),(R u58 Z2144 58),(R u58 Z2144 58)⟩,⟨(R u49 Z2927 49),Z6476,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4010 u72 72),(R Z7177 u82 82),(R u79 Z551 79)⟩,⟨Z1499,(R Z4999 u120 120),Z1499,Z1499⟩,⟨(R Z2289 u106 106),Z5871,(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨(R u127 Z3153 127),Z6655,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z708,Z4448,Z7330,Z708⟩,⟨Z1799,Z5151,Z1799,Z1799⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6071,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3293 127),(R Z6777 u68 68),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3613,Z6922,(R u65 Z68 65)⟩,⟨(R u84 (R (R Z1020 u68 68) u82 82) 84),(R Z4741 u72 72),Z7675,(R u84 (R (R Z1020 u68 68) u82 82) 84)⟩,⟨Z2019,(R Z5689 u106 106),Z2019,Z2019⟩,⟨(R u84 Z2693 84),Z6250,(R u84 Z2693 84),(R u84 Z2693 84)⟩⟩,⟨⟨(R u40 Z366 40),Z3823,(R Z7048 u82 82),(R u40 Z366 40)⟩,⟨Z1367,(R Z4881 u72 72),Z7805,Z1367⟩,⟨Z2212,(R Z5787 u120 120),Z2212,Z2212⟩,⟨(R u58 (R Z2991 u26 26) 58),Z6538,(R u58 (R Z2991 u26 26) 58),(R u58 (R Z2991 u26 26) 58)⟩⟩,⟨⟨Z590,(R Z4048 u72 72),(R Z7217 u82 82),Z590⟩,⟨(R u90 (R u86 Z1543 86) 90),Z5019,(R u90 (R u86 Z1543 86) 90),(R u90 (R u86 Z1543 86) 90)⟩,⟨Z2329,(R (R Z5962 u68 68) u82 82),Z2329,Z2329⟩,⟨(R u58 Z3196 58),Z6684,(R u58 Z3196 58),(R u58 Z3196 58)⟩⟩,⟨⟨(R u15 Z730 15),Z4498,Z7364,(R u15 Z730 15)⟩,⟨(R u40 Z1824 40),(R Z5177 u106 106),(R u40 Z1824 40),(R u40 Z1824 40)⟩,⟨(R u49 Z2518 49),Z6096,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3357,(R Z6821 u68 68),Z3357,Z3357⟩⟩⟩,⟨⟨⟨Z146,Z3649,Z6968,Z146⟩,⟨(R u88 (R u86 Z1116 86) 88),(R Z4764 u72 72),Z7703,(R u88 (R u86 Z1116 86) 88)⟩,⟨(R u40 (R u38 Z2042 38) 40),(R Z5726 u96 96),(R u40 (R u38 Z2042 38) 40),(R u40 (R u38 Z2042 38) 40)⟩,⟨(R u113 Z2744 113),Z6298,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u65 Z447 65),Z3868,Z7113,(R u65 Z447 65)⟩,⟨Z1413,(R (R Z4898 u72 72) u120 120),Z7849,Z1413⟩,⟨Z2244,Z5834,Z2244,Z2244⟩,⟨(R u127 Z3063 127),Z6562,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u15 Z622 15),Z4138,(R Z7243 u82 82),(R u15 Z622 15)⟩,⟨Z1659,Z5045,Z1659,Z1659⟩,⟨Z2355,(R Z6000 u68 68),Z2355,Z2355⟩,⟨(R u63 Z3239 63),(R Z6722 u68 68),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u79 Z749 79),Z4576,Z7451,(R u79 Z749 79)⟩,⟨Z1847,(R (R (R Z5457 u87 87) u96 96) u106 106),Z1847,Z1847⟩,⟨(R u113 Z2540 113),Z6147,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3451,(R Z6843 u68 68),Z3451,Z3451⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3503,Z6885,(R u1 Z18 1)⟩,⟨(R u79 Z788 79),(R Z4668 u106 106),Z7623,(R u79 Z788 79)⟩,⟨(R Z1920 u102 102),(R Z5604 u96 96),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u49 Z2598 49),(R Z6191 u82 82),(R u49 Z2598 49),(R u49 Z2598 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3730,Z6997,(R u65 Z226 65)⟩,⟨(R u90 Z1262 90),(R Z4839 u72 72),Z7742,(R u90 Z1262 90)⟩,⟨Z2125,(R (R Z5751 u96 96) u120 120),Z2125,Z2125⟩,⟨(R u127 Z2849 127),Z6440,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨Z512,(R Z3974 u72 72),Z7147,Z512⟩,⟨Z1464,(R Z4964 u87 87),Z1464,Z1464⟩,⟨Z2264,Z5856,Z2264,Z2264⟩,⟨Z3122,Z6610,Z3122,Z3122⟩⟩,⟨⟨Z689,(R Z4352 u87 87),(R Z7279 u82 82),Z689⟩,⟨(R Z1762 u106 106),(R Z5131 u106 106),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R Z2397 u106 106),Z6040,(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨Z3264,(R (R Z6753 u68 68) u82 82),Z3264,Z3264⟩⟩⟩,⟨⟨⟨Z35,Z3572,(R Z6906 u82 82),Z35⟩,⟨Z917,(R Z4712 u120 120),Z7649,Z917⟩,⟨(R u40 (R u38 Z1938 38) 40),(R Z5653 u96 96),(R u40 (R u38 Z1938 38) 40),(R u40 (R u38 Z1938 38) 40)⟩,⟨Z2668,(R Z6219 u82 82),Z2668,Z2668⟩⟩,⟨⟨(R u86 Z290 86),Z3771,Z7027,(R u86 Z290 86)⟩,⟨(R (R u90 (R Z1340 u82 82) 90) u122 122),(R (R Z4861 u72 72) u106 106),Z7771,(R (R u90 (R Z1340 u82 82) 90) u122 122)⟩,⟨(R u58 Z2148 58),Z5775,(R u58 Z2148 58),(R u58 Z2148 58)⟩,⟨(R u113 Z2955 113),Z6494,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z562,(R (R Z4022 u72 72) u106 106),(R Z7183 u82 82),Z562⟩,⟨Z1510,(R (R Z5005 u96 96) u106 106),Z1510,Z1510⟩,⟨Z2293,Z5891,Z2293,Z2293⟩,⟨(R u127 Z3164 127),Z6663,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z714,(R Z4458 u120 120),Z7343,Z714⟩,⟨Z1811,Z5155,Z1811,Z1811⟩,⟨Z2493,Z6080,Z2493,Z2493⟩,⟨Z3318,(R Z6787 u68 68),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3617,Z6927,(R u1 Z89 1)⟩,⟨(R Z1044 u22 22),(R Z4746 u72 72),Z7680,(R Z1044 u22 22)⟩,⟨(R Z2027 u104 104),(R Z5702 u120 120),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u49 Z2706 49),Z6258,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u1 Z411 1),Z3842,Z7057,(R u1 Z411 1)⟩,⟨Z1381,(R (R Z4885 u72 72) u106 106),Z7810,Z1381⟩,⟨Z2219,(R (R Z5820 u106 106) u120 120),Z2219,Z2219⟩,⟨(R u63 Z3030 63),Z6547,(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨Z603,Z4084,(R Z7228 u82 82),Z603⟩,⟨Z1553,Z5032,Z1553,Z1553⟩,⟨Z2342,(R Z5968 u68 68),Z2342,Z2342⟩,⟨Z3223,Z6694,Z3223,Z3223⟩⟩,⟨⟨(R u15 Z735 15),Z4506,Z7375,(R u15 Z735 15)⟩,⟨Z1828,Z5182,Z1828,Z1828⟩,⟨(R u113 Z2527 113),Z6106,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3395,(R Z6826 u68 68),Z3395,Z3395⟩⟩⟩,⟨⟨⟨Z159,Z3679,Z6973,Z159⟩,⟨(R u86 (R Z1127 u82 82) 86),(R (R Z4801 u72 72) u87 87),Z7710,(R u86 (R Z1127 u82 82) 86)⟩,⟨(R u40 (R u38 Z2046 38) 40),(R (R Z5732 u96 96) u106 106),(R u40 (R u38 Z2046 38) 40),(R u40 (R u38 Z2046 38) 40)⟩,⟨(R u38 Z2756 38),Z6318,(R u38 Z2756 38),(R u38 Z2756 38)⟩⟩,⟨⟨Z455,Z3876,Z7119,Z455⟩,⟨(R (R Z1420 u20 20) u26 26),(R (R Z4902 u72 72) u120 120),(R (R Z1420 u20 20) u26 26),(R (R Z1420 u20 20) u26 26)⟩,⟨Z2248,(R Z5839 u106 106),Z2248,Z2248⟩,⟨(R u58 Z3074 58),Z6571,(R u58 Z3074 58),(R u58 Z3074 58)⟩⟩,⟨⟨(R u79 Z645 79),Z4152,(R Z7248 u82 82),(R u79 Z645 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5050,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u38 Z2359 38),(R Z6010 u68 68),(R u38 Z2359 38),(R u38 Z2359 38)⟩,⟨(R u63 Z3247 63),(R Z6727 u68 68),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u79 Z753 79),(R Z4624 u106 106),Z7475,(R u79 Z753 79)⟩,⟨(R (R Z1866 u68 68) u104 104),(R Z5472 u87 87),(R (R Z1866 u68 68) u104 104),(R (R Z1866 u68 68) u104 104)⟩,⟨(R u49 Z2544 49),Z6155,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3456,(R Z6850 u68 68),Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3521,Z6891,(R u65 Z22 65)⟩,⟨(R u49 (R u1 Z821 1) 49),Z4680,Z7634,(R u49 (R u1 Z821 1) 49)⟩,⟨(R u40 (R u38 Z1926 38) 40),(R Z5614 u120 120),(R u40 (R u38 Z1926 38) 40),(R u40 (R u38 Z1926 38) 40)⟩,⟨(R u113 Z2622 113),(R Z6198 u82 82),(R u113 Z2622 113),(R u113 Z2622 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3737,Z7003,(R u65 Z237 65)⟩,⟨(R u90 Z1268 90),(R Z4847 u72 72),Z7746,(R u90 Z1268 90)⟩,⟨(R Z2133 u106 106),Z5763,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u40 Z2871 40),Z6455,(R u40 Z2871 40),(R u40 Z2871 40)⟩⟩,⟨⟨(R u15 Z524 15),(R (R Z3990 u72 72) u87 87),Z7159,(R u15 Z524 15)⟩,⟨Z1480,Z4981,Z1480,Z1480⟩,⟨Z2275,(R Z5861 u120 120),Z2275,Z2275⟩,⟨(R u63 Z3126 63),Z6616,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨Z693,Z4422,(R Z7285 u82 82),Z693⟩,⟨Z1773,(R Z5138 u96 96),Z1773,Z1773⟩,⟨Z2401,Z6056,Z2401,Z2401⟩,⟨(R u63 Z3268 63),(R (R Z6758 u68 68) u82 82),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3582,(R Z6911 u82 82),(R u1 Z39 1)⟩,⟨(R Z941 u20 20),(R Z4724 u120 120),Z7657,(R Z941 u20 20)⟩,⟨(R u38 Z1942 38),(R Z5661 u96 96),(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨(R Z2672 u20 20),(R Z6226 u82 82),(R Z2672 u20 20),(R Z2672 u20 20)⟩⟩,⟨⟨(R u15 Z309 15),Z3794,Z7032,(R u15 Z309 15)⟩,⟨Z1349,(R (R Z4865 u72 72) u120 120),Z7784,Z1349⟩,⟨(R u58 Z2153 58),Z5779,(R u58 Z2153 58),(R u58 Z2153 58)⟩,⟨(R u58 Z2966 58),Z6514,(R u58 Z2966 58),(R u58 Z2966 58)⟩⟩,⟨⟨Z576,(R Z4032 u72 72),(R Z7191 u82 82),Z576⟩,⟨(R (R Z1525 u22 22) u26 26),(R (R Z5009 u96 96) u120 120),(R (R Z1525 u22 22) u26 26),(R (R Z1525 u22 22) u26 26)⟩,⟨Z2314,Z5943,Z2314,Z2314⟩,⟨Z3177,Z6668,Z3177,Z3177⟩⟩,⟨⟨Z718,Z4468,Z7351,Z718⟩,⟨Z1815,Z5167,Z1815,Z1815⟩,⟨Z2503,Z6086,Z2503,Z2503⟩,⟨Z3323,(R Z6808 u68 68),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3632,Z6941,(R u1 Z100 1)⟩,⟨(R u86 Z1058 86),(R Z4750 u72 72),Z7688,(R u86 Z1058 86)⟩,⟨(R u40 (R u38 Z2032 38) 40),Z5707,(R u40 (R u38 Z2032 38) 40),(R u40 (R u38 Z2032 38) 40)⟩,⟨(R u49 Z2719 49),Z6270,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u1 Z424 1),Z3849,Z7066,(R u1 Z424 1)⟩,⟨Z1389,(R Z4889 u72 72),Z7833,Z1389⟩,⟨Z2230,(R Z5825 u120 120),Z2230,Z2230⟩,⟨(R u127 Z3045 127),Z6551,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R Z612 u68 68),Z4100,(R Z7233 u82 82),(R Z612 u68 68)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5037 u106 106),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2347,(R Z5984 u68 68),Z2347,Z2347⟩,⟨Z3227,Z6703,Z3227,Z3227⟩⟩,⟨⟨(R u15 Z741 15),(R (R Z4542 u96 96) u120 120),Z7412,(R u15 Z741 15)⟩,⟨Z1832,Z5189,Z1832,Z1832⟩,⟨(R u113 Z2531 113),Z6131,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3413,(R Z6833 u68 68),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),Z3703,Z6978,(R Z166 u20 20)⟩,⟨Z1148,(R (R Z4809 u72 72) u87 87),Z7721,Z1148⟩,⟨(R u40 Z2050 40),(R (R Z5737 u96 96) u106 106),(R u40 Z2050 40),(R u40 Z2050 40)⟩,⟨(R u86 Z2788 86),Z6404,(R u86 Z2788 86),(R u86 Z2788 86)⟩⟩,⟨⟨(R Z482 u26 26),Z3881,Z7125,(R Z482 u26 26)⟩,⟨(R u84 Z1428 84),(R Z4910 u96 96),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨Z2252,(R Z5843 u106 106),Z2252,Z2252⟩,⟨(R u58 Z3087 58),Z6580,(R u58 Z3087 58),(R u58 Z3087 58)⟩⟩,⟨⟨(R u79 Z656 79),Z4172,(R Z7253 u82 82),(R u79 Z656 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5054 u120 120),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u38 Z2363 38),(R Z6019 u68 68),(R u38 Z2363 38),(R u38 Z2363 38)⟩,⟨(R u127 Z3251 127),(R Z6733 u68 68),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z758,Z4634,Z7484,Z758⟩,⟨(R (R Z1870 u68 68) u104 104),(R (R Z5496 u87 87) u120 120),(R (R Z1870 u68 68) u104 104),(R (R Z1870 u68 68) u104 104)⟩,⟨(R u49 Z2548 49),Z6160,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3463,(R Z6858 u68 68),Z3463,Z3463⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3542,Z6896,(R u65 Z26 65)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4688,Z7639,(R u113 (R u65 Z853 65) 113)⟩,⟨(R u38 Z1930 38),Z5628,(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨(R u113 Z2633 113),(R Z6203 u82 82),(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨Z247,Z3756,Z7011,Z247⟩,⟨(R u90 Z1315 90),(R (R (R Z4852 u72 72) u96 96) u106 106),Z7757,(R u90 Z1315 90)⟩,⟨Z2138,Z5767,Z2138,Z2138⟩,⟨(R u58 (R u49 Z2914 49) 58),Z6464,(R u58 (R u49 Z2914 49) 58),(R u58 (R u49 Z2914 49) 58)⟩⟩,⟨⟨(R u79 Z543 79),(R Z4002 u72 72),Z7164,(R u79 Z543 79)⟩,⟨Z1494,(R Z4991 u96 96),Z1494,Z1494⟩,⟨Z2285,Z5865,Z2285,Z2285⟩,⟨(R u63 Z3139 63),Z6622,(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨Z697,Z4438,Z7297,Z697⟩,⟨Z1789,(R Z5146 u96 96),Z1789,Z1789⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6066,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3272 63),(R (R Z6762 u68 68) u82 82),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3593,(R Z6915 u82 82),(R u1 Z43 1)⟩,⟨(R Z969 u87 87),(R (R Z4736 u72 72) u87 87),Z7664,(R Z969 u87 87)⟩,⟨Z1977,(R Z5669 u120 120),Z1977,Z1977⟩,⟨(R u84 Z2683 84),Z6242,(R u84 Z2683 84),(R u84 Z2683 84)⟩⟩,⟨⟨(R u79 Z341 79),Z3800,(R Z7042 u82 82),(R u79 Z341 79)⟩,⟨Z1357,(R Z4877 u72 72),Z7792,Z1357⟩,⟨Z2189,(R Z5783 u120 120),Z2189,Z2189⟩,⟨(R u58 (R Z2987 u26 26) 58),Z6523,(R u58 (R Z2987 u26 26) 58),(R u58 (R Z2987 u26 26) 58)⟩⟩,⟨⟨Z582,(R (R Z4040 u72 72) u120 120),(R Z7197 u82 82),Z582⟩,⟨(R u90 Z1533 90),Z5015,(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨Z2319,(R Z5956 u68 68),Z2319,Z2319⟩,⟨(R u58 Z3188 58),Z6679,(R u58 Z3188 58),(R u58 Z3188 58)⟩⟩,⟨⟨Z722,Z4484,Z7357,Z722⟩,⟨Z1820,(R Z5173 u106 106),Z1820,Z1820⟩,⟨(R u49 Z2510 49),Z6091,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3327,(R Z6816 u68 68),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3641,Z6960,(R u65 Z128 65)⟩,⟨(R u88 (R u86 Z1105 86) 88),(R Z4758 u72 72),Z7693,(R u88 (R u86 Z1105 86) 88)⟩,⟨(R u40 Z2038 40),(R (R Z5714 u96 96) u120 120),(R u40 Z2038 40),(R u40 Z2038 40)⟩,⟨(R u113 Z2733 113),Z6278,(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R u65 Z437 65),Z3861,Z7096,(R u65 Z437 65)⟩,⟨Z1394,(R Z4893 u72 72),Z7840,Z1394⟩,⟨Z2240,Z5830,Z2240,Z2240⟩,⟨(R u127 Z3056 127),Z6556,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R Z616 u68 68),(R Z4112 u120 120),(R Z7238 u82 82),(R Z616 u68 68)⟩,⟨(R Z1627 u24 24),(R Z5041 u106 106),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨Z2351,(R Z5994 u68 68),Z2351,Z2351⟩,⟨(R u63 Z3233 63),(R Z6718 u68 68),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u79 Z745 79),(R Z4564 u106 106),Z7439,(R u79 Z745 79)⟩,⟨(R u40 Z1836 40),(R (R Z5440 u87 87) u120 120),(R u40 Z1836 40),(R u40 Z1836 40)⟩,⟨(R u113 Z2535 113),Z6136,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3432,(R Z6837 u68 68),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3716,Z6984,(R u1 Z200 1)⟩,⟨(R Z1154 u24 24),(R (R Z4827 u72 72) u96 96),Z7727,(R Z1154 u24 24)⟩,⟨Z2087,(R Z5741 u96 96),Z2087,Z2087⟩,⟨(R u63 Z2808 63),Z6412,(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨Z486,Z3885,Z7131,Z486⟩,⟨(R u90 (R u84 Z1435 84) 90),Z4916,(R u90 (R u84 Z1435 84) 90),(R u90 (R u84 Z1435 84) 90)⟩,⟨Z2256,(R Z5848 u106 106),Z2256,Z2256⟩,⟨Z3107,Z6590,Z3107,Z3107⟩⟩,⟨⟨(R u79 Z660 79),(R Z4180 u120 120),(R Z7261 u82 82),(R u79 Z660 79)⟩,⟨Z1727,(R Z5100 u87 87),Z1727,Z1727⟩,⟨Z2367,(R Z6024 u68 68),Z2367,Z2367⟩,⟨(R u127 Z3255 127),(R Z6738 u68 68),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u15 Z762 15),Z4648,Z7579,(R u15 Z762 15)⟩,⟨(R u38 Z1880 38),(R (R Z5506 u87 87) u120 120),(R u38 Z1880 38),(R u38 Z1880 38)⟩,⟨(R u113 Z2568 113),(R Z6170 u82 82),(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3489,(R Z6871 u68 68),Z3489,Z3489⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37576 ok37576)
