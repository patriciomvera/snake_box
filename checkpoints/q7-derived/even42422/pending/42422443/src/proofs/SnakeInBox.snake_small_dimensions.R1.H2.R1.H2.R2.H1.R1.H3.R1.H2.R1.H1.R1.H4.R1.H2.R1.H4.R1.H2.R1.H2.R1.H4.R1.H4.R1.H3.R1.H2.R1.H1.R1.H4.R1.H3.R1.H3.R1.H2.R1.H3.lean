import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H2_R1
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
private def s33881 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3260747) (lf 909820588183601188) (lf 57349)) (node (lf 1826959) (lf 819734300642705424) (lf 1826959) (lf 1826959)) (node (lf 12175328513094792527882) (lf 100067235512366) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 62129856913489) (lf 882810541734133802) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 9731907719) (lf 3539321) (lf 891806189405732906) (lf 9731907719)) (node (lf 26941055082509) (lf 864770299735310352) (lf 26941055082509) (lf 26941055082509)) (node (lf 1613973) (lf 8855364999165921312826) (lf 1613973) (lf 1613973)) (node (lf 70926621122665) (lf 1062957277017636932) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 44532435656717) (lf 131952334995480) (lf 990906273405468720) (lf 44532435656717)) (node (lf 1499191) (lf 105559559241752) (lf 1499191) (lf 1499191)) (node (lf 942187) (lf 122608700391487) (lf 942187) (lf 942187)) (node (lf 1958111) (lf 990866690986508296) (lf 1958111) (lf 1958111))) (node (node (lf 10330428896601853558792) (lf 1135014320695902262) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 1564859) (lf 8855419025868775440412) (lf 1564859) (lf 1564859)) (node (lf 16175145191) (lf 105013292957716) (lf 16175145191) (lf 16175145191)) (node (lf 3178789) (lf 9002812825677532119052) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1204359) (lf 3424599) (lf 129749620228132) (lf 1204359)) (node (lf 105563922071696) (lf 85771570872336) (lf 105563922071696) (lf 105563922071696)) (node (lf 100949364644900102929432590) (lf 8855301942174068244526) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 141303419347153) (lf 122609103093808) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 11476770955) (lf 89619861889040) (lf 9002839863767970807850) (lf 11476770955)) (node (lf 131403384971407) (lf 8855419019271705673744) (lf 131403384971407) (lf 131403384971407)) (node (lf 67626072694859) (lf 8855419045659984740416) (lf 67626072694859) (lf 67626072694859)) (node (lf 16980599027) (lf 1004418179181199434) (lf 16980599027) (lf 16980599027))) (node (node (lf 936836693155233932) (lf 927831143905607708) (lf 9003056040948131495986) (lf 936836693155233932)) (node (lf 9076653869361651925142) (lf 1080983764853276696) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1990851) (lf 1004400582565707784) (lf 1990851) (lf 1990851)) (node (lf 17248952513) (lf 1062924286098276360) (lf 17248952513) (lf 17248952513))) (node (node (lf 12550627475) (lf 107215269314624) (lf 12550627475) (lf 12550627475)) (node (lf 680003) (lf 95665565057068) (lf 680003) (lf 680003)) (node (lf 15906726091) (lf 1098983322371915796) (lf 15906726091) (lf 15906726091)) (node (lf 3457325) (lf 81367081975828) (lf 3457325) (lf 3457325)))) (node (node (node (lf 4630683653) (lf 3539297) (lf 936856480001851428) (lf 4630683653)) (node (lf 12282290311) (lf 1080943082922672144) (lf 12282290311) (lf 12282290311)) (node (lf 62128917192721) (lf 8855419035764380090414) (lf 62128917192721) (lf 62128917192721)) (node (lf 16846332147) (lf 1004413779524010034) (lf 16846332147) (lf 16846332147))) (node (node (lf 702640716170477700) (lf 864780748316999696) (lf 1044932977064558640) (lf 702640716170477700)) (node (lf 62126769446929) (lf 981870486713761816) (lf 62126769446929) (lf 62126769446929)) (node (lf 68725987057693) (lf 14630518874) (lf 68725987057693) (lf 68725987057693)) (node (lf 14020102025499227619436) (lf 1044957723190165586) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 14161207443) (lf 113260637044780) (lf 9002947964452679057476) (lf 14161207443)) (node (lf 1531963) (lf 1134992876326191132) (lf 1531963) (lf 1531963)) (node (lf 15638241477) (lf 1099000913752653832) (lf 15638241477) (lf 15638241477)) (node (lf 3293449) (lf 765688905285795852) (lf 3293449) (lf 3293449))) (node (node (lf 10478164980977407000588) (lf 16107462768) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 56630687883271) (lf 102262634922028) (lf 56630687883271) (lf 56630687883271)) (node (lf 13429734148749317144620) (lf 122608834625572) (lf 13429734148749317144620) (lf 13429734148749317144620)) (node (lf 3424567) (lf 828743699055116308) (lf 3424567) (lf 3424567)))) (node (node (node (lf 4765048839) (lf 3342701) (lf 1099005860212703268) (lf 4765048839)) (node (lf 58827026554891) (lf 819734302790434832) (lf 58827026554891) (lf 58827026554891)) (node (lf 16309248211) (lf 131953610063926) (lf 16309248211) (lf 16309248211)) (node (lf 13724936103172250681444) (lf 1004418177973239864) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 13892722831) (lf 85766403489816) (lf 1044942872669356080) (lf 13892722831)) (node (lf 1089971177395601554) (lf 837765192095219736) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 1827023) (lf 1080977168320561230) (lf 1827023) (lf 1827023)) (node (lf 1056891) (lf 8559919828922833928200) (lf 1056891) (lf 1056891))) (node (node (lf 1677910035) (lf 878301994572759086) (lf 1677910035) (lf 1677910035)) (node (lf 12953542813) (lf 105563585773596) (lf 12953542813) (lf 12953542813)) (node (lf 15638257831) (lf 1004411577950584844) (lf 15638257831) (lf 15638257831)) (node (lf 3424537) (lf 6567806579146423091212) (lf 3424537) (lf 3424537))) (node (node (lf 516129) (lf 1135026963804553306) (lf 516129) (lf 516129)) (node (lf 1712325) (lf 113257751363628) (lf 1712325) (lf 1712325)) (node (lf 7584210991) (lf 860288695038050342) (lf 7584210991) (lf 7584210991)) (node (lf 3547567) (lf 7674728321559367811092) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 90119) (lf 3440975) (lf 1044928579017981988) (lf 90119)) (node (lf 2214830097) (lf 927820693310210064) (lf 2214830097) (lf 2214830097)) (node (lf 1053962173398212802) (lf 8855256906177794457646) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 70926084186193) (lf 1004418177033715754) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 1187977) (lf 3375485) (lf 1044928579018031146) (lf 1187977)) (node (lf 11068262641749675245580) (lf 9664380944) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 1098999269451923604) (lf 1080966173204283450) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 13872496543863466164280) (lf 1004413780866187334) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 82209907356971112272592904) (lf 138549404860440) (lf 1044950569250865200) (lf 82209907356971112272592904)) (node (lf 93696104730989123407855638) (lf 704536) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1892581) (lf 122609640030271) (lf 1892581) (lf 1892581)) (node (lf 8658067577) (lf 765686706665242632) (lf 8658067577) (lf 8658067577))) (node (node (lf 1946378259) (lf 102265520832570) (lf 1946378259) (lf 1946378259)) (node (lf 11806208975238511067168) (lf 1134992876326617116) (lf 11806208975238511067168) (lf 11806208975238511067168)) (node (lf 1908965) (lf 1004403881905946644) (lf 1908965) (lf 1908965)) (node (lf 3326245) (lf 8560117989505461846028) (lf 3326245) (lf 3326245)))) (node (node (node (lf 1597579) (lf 3391835) (lf 936846584397053988) (lf 1597579)) (node (lf 352291) (lf 8855139796094808195088) (lf 352291) (lf 352291)) (node (lf 131405666967695) (lf 119858445107246) (lf 131405666967695) (lf 131405666967695)) (node (lf 1153054011731837136) (lf 122610311200816) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 11476885643) (lf 107212047581200) (lf 9002920928561263624234) (lf 11476885643)) (node (lf 1071961176664260750) (lf 79172891050000) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 104576584825608357357895706) (lf 9298239982621621616704) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16846315739) (lf 1062972121162809418) (lf 16846315739) (lf 16846315739))) (node (node (lf 1812111379) (lf 107212853477404) (lf 8707746009480191049784) (lf 1812111379)) (node (lf 4362543159) (lf 1135039055815114776) (lf 4362543159) (lf 4362543159)) (node (lf 7315726437) (lf 891817738707189768) (lf 7315726437) (lf 7315726437)) (node (lf 3195139) (lf 7674755336560062316552) (lf 3195139) (lf 3195139))) (node (node (lf 14698373275) (lf 1080971125838446656) (lf 14698373275) (lf 14698373275)) (node (lf 1728707) (lf 927841584031383596) (lf 1728707) (lf 1728707)) (node (lf 16846250187) (lf 105014769303588) (lf 16846250187) (lf 16846250187)) (node (lf 3457327) (lf 936830091722522644) (lf 3457327) (lf 3457327)))) (node (node (node (lf 10000375941) (lf 3260771) (lf 1062957271447273508) (lf 10000375941)) (node (lf 15637880999) (lf 6862972500923845558288) (lf 15637880999) (lf 15637880999)) (node (lf 1513271053890756624) (lf 9298239972726016966702) (lf 1513271053890756624) (lf 1513271053890756624)) (node (lf 16577880243) (lf 1044957721042681906) (lf 16577880243) (lf 16577880243))) (node (node (lf 85771370446980) (lf 13087408144) (lf 891813885987192880) (lf 85771370446980)) (node (lf 1466419) (lf 95660598984728) (lf 1466419) (lf 1466419)) (node (lf 1567320846489067548) (lf 16107044960) (lf 1567320846489067548) (lf 1567320846489067548)) (node (lf 139105067245805) (lf 1062972122370768988) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 7748434236364146507923) (lf 119857706909740) (lf 8560226107782356140102) (lf 7748434236364146507923)) (node (lf 11585104751532957909034) (lf 7600842270470639566876) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 1099008067021611204) (lf 122604942032908) (lf 1099008067021611204) (lf 1099008067021611204)) (node (lf 3244301) (lf 882782497342259212) (lf 3244301) (lf 3244301))) (node (node (lf 14832345243) (lf 16912769148) (lf 14832345243) (lf 14832345243)) (node (lf 15503843527) (lf 105559559241772) (lf 15503843527) (lf 15503843527)) (node (lf 139104396091627) (lf 122609640030244) (lf 139104396091627) (lf 139104396091627)) (node (lf 3359035) (lf 990873288056373268) (lf 3359035) (lf 3359035)))) (node (node (node (lf 13355786375) (lf 3457393) (lf 936839987327270950) (lf 13355786375)) (node (lf 129205167055019) (lf 819734305072136208) (lf 129205167055019) (lf 129205167055019)) (node (lf 1810643) (lf 8855364996966898057270) (lf 1810643) (lf 1810643)) (node (lf 2023543) (lf 1098983324787834936) (lf 2023543) (lf 2023543))) (node (node (lf 13892706439) (lf 100066497314840) (lf 945864778902454320) (lf 13892706439)) (node (lf 3825623061) (lf 95663954444312) (lf 3825623061) (lf 3825623061)) (node (lf 12987084341976450695248) (lf 1080983764853325914) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 115457138689183988937637950) (lf 6567707497755597504520) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 3691175955) (lf 981891932828155950) (lf 3691175955) (lf 3691175955)) (node (lf 12886425756) (lf 113260167282716) (lf 12886425756) (lf 12886425756)) (node (lf 16577781927) (lf 1004423672578670604) (lf 16577781927) (lf 16577781927)) (node (lf 3244315) (lf 8707628891700623392780) (lf 3244315) (lf 3244315))) (node (node (lf 86441664369572614215221262) (lf 131948912312387) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1613961) (lf 131948912230444) (lf 1613961) (lf 1613961)) (node (lf 16175194343) (lf 1004413778718703654) (lf 16175194343) (lf 16175194343)) (node (lf 3260741) (lf 9002947938064399990804) (lf 3260741) (lf 3260741))))) (node (node (node (node (lf 286739) (lf 3211601) (lf 101158828245028) (lf 286739)) (node (lf 4362346521) (lf 1080943082922508304) (lf 4362346521) (lf 4362346521)) (node (lf 8634058124478159274122) (lf 837765194645454894) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 111225898279995991999184976) (lf 1099000916034355242) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 5033271307) (lf 3539325) (lf 7674647268860702900266) (lf 5033271307)) (node (lf 26941189349415) (lf 9664659472) (lf 26941189349415) (lf 26941189349415)) (node (lf 12618104422856248672278) (lf 12885688384) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 8389615731) (lf 1004423676470984774) (lf 8389615731) (lf 8389615731))) (node (node (lf 114908697059469) (lf 783715955829489692) (lf 1098999263142838320) (lf 114908697059469)) (node (lf 135802102669491) (lf 983064) (lf 135802102669491) (lf 135802102669491)) (node (lf 1876131) (lf 1004379691844468744) (lf 1876131) (lf 1876131)) (node (lf 8658034801) (lf 801715503818473480) (lf 8658034801) (lf 8658034801))) (node (node (lf 3959644171) (lf 1135014320964337722) (lf 3959644171) (lf 3959644171)) (node (lf 96718788228421268019740704) (lf 819750793317302316) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 7315742763) (lf 1004411578487455764) (lf 7315742763) (lf 7315742763)) (node (lf 3309863) (lf 8560181039900245147660) (lf 3309863) (lf 3309863)))) (node (node (node (lf 872488965) (lf 3342685) (lf 882806686598234148) (lf 872488965)) (node (lf 1466531) (lf 819734300642869264) (lf 1466531) (lf 1466531)) (node (lf 8191291231262545068174) (lf 138550143057966) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 7852679251) (lf 129755190755376) (lf 7852679251) (lf 7852679251))) (node (node (lf 1155085) (lf 107212047745040) (lf 9003001993354556440618) (lf 1155085)) (node (lf 26941189365777) (lf 1134986279257047056) (lf 26941189365777) (lf 26941189365777)) (node (lf 8191345281055680184474) (lf 131955220676686) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 16846119099) (lf 990906280049344592) (lf 16846119099) (lf 16846119099))) (node (node (lf 3422773267) (lf 107214597963820) (lf 8707800052675719594040) (lf 3422773267)) (node (lf 66524816023607) (lf 864776894657429532) (lf 66524816023607) (lf 66524816023607)) (node (lf 7852630117) (lf 945860934235734024) (lf 7852630117) (lf 7852630117)) (node (lf 3285391) (lf 8707908112678497615880) (lf 3285391) (lf 3285391))) (node (node (lf 51129237069837) (lf 13825761358) (lf 51129237069837) (lf 51129237069837)) (node (lf 1459221259480481796) (lf 1080963973643681836) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 1941613) (lf 14965669924) (lf 1941613) (lf 1941613)) (node (lf 3244337) (lf 747678905225494548) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1105927) (lf 3211625) (lf 1044946171204288548) (lf 1105927)) (node (lf 15570763942) (lf 783705506442493968) (lf 15570763942) (lf 15570763942)) (node (lf 131955422773392) (lf 105565330604086) (lf 131955422773392) (lf 131955422773392)) (node (lf 9224480056519836713138) (lf 1099000916571226162) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 3154255887) (lf 89619862126608) (lf 990893079265738800) (lf 3154255887)) (node (lf 63225878470707) (lf 360472) (lf 63225878470707) (lf 63225878470707)) (node (lf 16980353181) (lf 138554572243056) (lf 16980353181) (lf 16980353181)) (node (lf 141304224719085) (lf 1099005865245966440) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 1946361877) (lf 6442999852) (lf 8707908152260916215888) (lf 1946361877)) (node (lf 12550824091) (lf 100066027552796) (lf 12550824091) (lf 12550824091)) (node (lf 7047274567) (lf 122604942131212) (lf 7047274567) (lf 7047274567)) (node (lf 3408145) (lf 1044912086343516172) (lf 3408145) (lf 3408145))) (node (node (lf 14832378013) (lf 1080977173353726030) (lf 14832378013) (lf 14832378013)) (node (lf 1630405) (lf 704556) (lf 1630405) (lf 1630405)) (node (lf 131957302051044) (lf 129755190755364) (lf 131957302051044) (lf 131957302051044)) (node (lf 3522875) (lf 7231925398996240449556) (lf 3522875) (lf 3522875)))) (node (node (node (lf 13356032135) (lf 3277173) (lf 7674647266661679644710) (lf 13356032135)) (node (lf 1053944578863022218) (lf 8043618164838932889616) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 14832787605) (lf 1080963974181027894) (lf 14832787605) (lf 14832787605)) (node (lf 8121147447) (lf 909834889686761540) (lf 8121147447) (lf 8121147447))) (node (node (lf 9346855575561) (lf 286744) (lf 1098987168514752560) (lf 9346855575561)) (node (lf 7852154901) (lf 12214255640) (lf 7852154901) (lf 7852154901)) (node (lf 12987084341976450596896) (lf 1135039055815114848) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 2105567) (lf 765686706262540296) (lf 2105567) (lf 2105567))) (node (node (lf 12282159239) (lf 864791194952532022) (lf 12282159239) (lf 12282159239)) (node (lf 16912957596) (lf 131951865233436) (lf 16912957596) (lf 16912957596)) (node (lf 66528037642343) (lf 1099000914021089292) (lf 66528037642343) (lf 66528037642343)) (node (lf 3473693) (lf 882782497342357516) (lf 3473693) (lf 3473693))) (node (node (lf 1564833) (lf 138551552344160) (lf 1564833) (lf 1564833)) (node (lf 1908873) (lf 1135026961187029036) (lf 1908873) (lf 1908873)) (node (lf 16040943791) (lf 1044957720237375526) (lf 16040943791) (lf 16040943791)) (node (lf 3211591) (lf 801731996492808228) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 1204357) (lf 3227987) (lf 114354578391076) (lf 1204357)) (node (lf 6510092321) (lf 6420169578360718196752) (lf 6510092321) (lf 6510092321)) (node (lf 61028331806791) (lf 7600923345159537033262) (lf 61028331806791) (lf 61028331806791)) (node (lf 132507192107241) (lf 107764957872176) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 5033385995) (lf 3441023) (lf 9002812842170206535722) (lf 5033385995)) (node (lf 91277957943850287122169870) (lf 927820694518611984) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 51133398278171) (lf 8043708263219759530048) (lf 51133398278171) (lf 51133398278171)) (node (lf 8255266907) (lf 1098987173548294214) (lf 8255266907) (lf 8255266907))) (node (node (lf 114909770817673) (lf 10469269532) (lf 7674674294856513683506) (lf 114909770817673)) (node (lf 100617327796375) (lf 1080977167783411736) (lf 100617327796375) (lf 100617327796375)) (node (lf 1892515) (lf 1004393985495842824) (lf 1892515) (lf 1892515)) (node (lf 8657969217) (lf 936823494652854280) (lf 8657969217) (lf 8657969217))) (node (node (lf 10537361555) (lf 13087801408) (lf 10537361555) (lf 10537361555)) (node (lf 1597507) (lf 927837185984806956) (lf 1597507) (lf 1597507)) (node (lf 7181262891) (lf 1004423673115541524) (lf 7181262891) (lf 7181262891)) (node (lf 3309867) (lf 8707800028486463782924) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1409392645) (lf 3440993) (lf 1062950674377408548) (lf 1409392645)) (node (lf 10847144912192639614982) (lf 927820693310373904) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1712209) (lf 9298086850338686091310) (lf 1712209) (lf 1712209)) (node (lf 8255332435) (lf 882810542271004722) (lf 8255332435) (lf 8255332435))) (node (node (lf 9887652990688889487364) (lf 878301992559493136) (lf 909824986230177840) (lf 9887652990688889487364)) (node (lf 62125695688721) (lf 837755296490422296) (lf 62125695688721) (lf 62125695688721)) (node (lf 1810525) (lf 786518) (lf 1810525) (lf 1810525)) (node (lf 68727732019293) (lf 1062963868517261392) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 10403094675) (lf 105564055535660) (lf 8560181070686570725444) (lf 10403094675)) (node (lf 8120639513) (lf 981870486713892892) (lf 8120639513) (lf 8120639513)) (node (lf 7852564517) (lf 1044957718224109576) (lf 7852564517) (lf 7852564517)) (node (lf 3350935) (lf 7231790286609372577804) (lf 3350935) (lf 3350935))) (node (node (lf 10477894764999764770828) (lf 786467) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 1613957) (lf 12482723884) (lf 1613957) (lf 1613957)) (node (lf 68727060930661) (lf 122607894986788) (lf 68727060930661) (lf 68727060930661)) (node (lf 3391797) (lf 7231889370199221420052) (lf 3391797) (lf 3391797)))) (node (node (node (lf 4764803079) (lf 3391851) (lf 1062963868517138468) (lf 4764803079)) (node (lf 15570763912) (lf 6863008529720864587792) (lf 15570763912) (lf 15570763912)) (node (lf 12470512453668972421186) (lf 113261912113206) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 8389566579) (lf 1004411580903374904) (lf 8389566579) (lf 8389566579))) (node (node (lf 5301985295) (lf 107212048367632) (lf 891820483057057840) (lf 5301985295)) (node (lf 133602945163411) (lf 6442811416) (lf 133602945163411) (lf 133602945163411)) (node (lf 778331) (lf 8855419053356566134862) (lf 778331) (lf 778331)) (node (lf 16980549869) (lf 630578717038575624) (lf 16980549869) (lf 16980549869))) (node (node (lf 10537312403) (lf 13087211564) (lf 10537312403) (lf 10537312403)) (node (lf 16845856923) (lf 102265050841116) (lf 16845856923) (lf 16845856923)) (node (lf 6912794663) (lf 1004403881369075724) (lf 6912794663) (lf 6912794663)) (node (lf 3277077) (lf 7305658327697637818380) (lf 3277077) (lf 3277077))) (node (node (lf 8117288054694580748428) (lf 138551552344150) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 15638077639) (lf 983084) (lf 15638077639) (lf 15638077639)) (node (lf 1957999) (lf 1004396186532397094) (lf 1957999) (lf 1957999)) (node (lf 3440961) (lf 8707664924895688933396) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1188959098322862084) (lf 3424633) (lf 8707800042780114944038) (lf 1188959098322862084)) (node (lf 59926672416811) (lf 9297996761853464100880) (lf 59926672416811) (lf 59926672416811)) (node (lf 1810629) (lf 119859250413626) (lf 1810629) (lf 1810629)) (node (lf 16577781943) (lf 1004418178778546244) (lf 16577781943) (lf 16577781943))) (node (node (lf 44533509398543) (lf 10939449368) (lf 1044946171204288560) (lf 44533509398543)) (node (lf 7852040213) (lf 12482723864) (lf 7852040213) (lf 7852040213)) (node (lf 876647) (lf 122605479125012) (lf 876647) (lf 876647)) (node (lf 2056415) (lf 882780298319003656) (lf 2056415) (lf 2056415))) (node (node (lf 31337759285257) (lf 100066497658934) (lf 31337759285257) (lf 31337759285257)) (node (lf 516155) (lf 927827291588378652) (lf 516155) (lf 516155)) (node (lf 1621357445551800420) (lf 1004393986301149204) (lf 1621357445551800420) (lf 1621357445551800420)) (node (lf 3408159) (lf 990868890009862156) (lf 3408159) (lf 3408159))) (node (node (lf 1564827) (lf 138551552344184) (lf 1564827) (lf 1564827)) (node (lf 50033081278475) (lf 131949449314348) (lf 50033081278475) (lf 50033081278475)) (node (lf 8855513644349823500462) (lf 105014769352746) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3342663) (lf 801734195516096548) (lf 3342663) (lf 3342663)))))) (node (node (node (node (node (lf 155653) (lf 3293515) (lf 936842186350477348) (lf 155653)) (node (lf 8191210140627507527822) (lf 837748699420622864) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 12175328519691862294538) (lf 7600878309163263246382) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 70926084186217) (lf 1004410480452206634) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 1122439) (lf 3187075) (lf 936842186350526506) (lf 1122439)) (node (lf 59926672416805) (lf 8855301925681393827856) (lf 59926672416805) (lf 59926672416805)) (node (lf 2007189) (lf 102262635151418) (lf 2007189) (lf 2007189)) (node (lf 66528306077753) (lf 1062972120760156228) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 44533509398541) (lf 131954482479128) (lf 1044949469739221040) (lf 44533509398541)) (node (lf 65424633159703) (lf 1080969471201902616) (lf 65424633159703) (lf 65424633159703)) (node (lf 876579) (lf 107764958093380) (lf 876579) (lf 876579)) (node (lf 1958079) (lf 1044909887320260616) (lf 1958079) (lf 1958079))) (node (node (lf 10330428900450345598984) (lf 864793393975787578) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 1564855) (lf 981870488727535644) (lf 1564855) (lf 1564855)) (node (lf 1908967) (lf 122605479002132) (lf 1908967) (lf 1908967)) (node (lf 3195173) (lf 7231952416195958210572) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1597575) (lf 3490135) (lf 134148203610148) (lf 1597575)) (node (lf 1335331) (lf 7600761199080276983824) (lf 1335331) (lf 1335331)) (node (lf 100949364644899552838074382) (lf 864786794020339758) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 9445818464107210014928) (lf 122609505796144) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 13624254603) (lf 10939293740) (lf 8707746001783609655338) (lf 13624254603)) (node (lf 131403384938639) (lf 981863891657768976) (lf 131403384938639) (lf 131403384938639)) (node (lf 50033349713947) (lf 1080969471202164800) (lf 50033349713947) (lf 50033349713947)) (node (lf 16980599019) (lf 1004423676739420234) (lf 16980599019) (lf 16980599019))) (node (node (lf 936836693155233928) (lf 927848736091652124) (lf 9003074055346641010738) (lf 936836693155233928)) (node (lf 9076653869361651826838) (lf 119854821228568) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1990819) (lf 860288693024784392) (lf 1990819) (lf 1990819)) (node (lf 141304157569216) (lf 1098953083654111240) (lf 141304157569216) (lf 141304157569216))) (node (node (lf 14698111123) (lf 981890282822516800) (lf 14698111123) (lf 14698111123)) (node (lf 1614019) (lf 837769590141796396) (lf 1614019) (lf 1614019)) (node (lf 15906726059) (lf 1099000914557960212) (lf 15906726059) (lf 15906726059)) (node (lf 3359023) (lf 828743699055018004) (lf 3359023) (lf 3359023)))) (node (node (node (lf 4630814725) (lf 3162467) (lf 945863679390810148) (lf 4630814725)) (node (lf 15503646887) (lf 79172890624016) (lf 15503646887) (lf 15503646887)) (node (lf 1513271053890756686) (lf 1080959575597514798) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 16443662547) (lf 1004417078058942514) (lf 16443662547) (lf 16443662547))) (node (node (lf 702640716170477700) (lf 864770297789153296) (lf 1062947375842476080) (lf 702640716170477700)) (node (lf 11215908654132681342992) (lf 85768349646872) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 1567320846489067610) (lf 131956025983066) (lf 1567320846489067610) (lf 1567320846489067610)) (node (lf 14020102025499227619420) (lf 1062972121699680338) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 12013756563) (lf 113262784528428) (lf 8707908145663846449220) (lf 12013756563)) (node (lf 67623924949019) (lf 6715398554930970476572) (lf 67623924949019) (lf 67623924949019)) (node (lf 16443613413) (lf 860268902083624972) (lf 16443613413) (lf 16443613413)) (node (lf 3326217) (lf 76969035464716) (lf 3326217) (lf 3326217))) (node (node (lf 10478164982626875768844) (lf 16107724912) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 12027736550504854511682) (lf 12885426220) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 13429788193594314407980) (lf 111063492804644) (lf 13429788193594314407980) (lf 13429788193594314407980)) (node (lf 3473719) (lf 882786895388868628) (lf 3473719) (lf 3473719)))) (node (node (node (lf 9597689991) (lf 3285391) (lf 1099008059235991588) (lf 9597689991)) (node (lf 90068884478223274941366282) (lf 8043600150440423374864) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14698569875) (lf 12214796342) (lf 14698569875) (lf 14698569875)) (node (lf 16980549875) (lf 1044957721445335096) (lf 16980549875) (lf 16980549875))) (node (node (lf 11745222795) (lf 107212852920344) (lf 1062957271447273520) (lf 11745222795)) (node (lf 1089973376418857106) (lf 864786790262095896) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 70925010313297) (lf 9298239990318203011150) (lf 70925010313297) (lf 70925010313297)) (node (lf 1056887) (lf 8707493781512778776584) (lf 1056887) (lf 1056887))) (node (node (lf 1677910023) (lf 837765199141748782) (lf 1677910023) (lf 1677910023)) (node (lf 16980123835) (lf 7600923335263932383260) (lf 16980123835) (lf 16980123835)) (node (lf 16040911047) (lf 1004413776973873164) (lf 16040911047) (lf 16040911047)) (node (lf 3473689) (lf 6789167508031340363788) (lf 3473689) (lf 3473689))) (node (node (lf 221207) (lf 1135026965952036954) (lf 221207) (lf 221207)) (node (lf 15638077637) (lf 1135020364117164076) (lf 15638077637) (lf 15638077637)) (node (lf 7449960527) (lf 1004403883113906214) (lf 7449960527) (lf 7449960527)) (node (lf 3178821) (lf 9002893894868871446548) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 155655) (lf 3457359) (lf 1062942977795899428) (lf 155655)) (node (lf 4362346525) (lf 79170608758800) (lf 4362346525) (lf 4362346525)) (node (lf 981897982089117834) (lf 819750797746552878) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 62129722499121) (lf 1004423674591936554) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 1138699) (lf 3391869) (lf 1062942977795948586) (lf 1138699)) (node (lf 11068532857727317475340) (lf 119856431841296) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 65426781003847) (lf 113262583201856) (lf 65426781003847) (lf 65426781003847)) (node (lf 13872528070710259417144) (lf 945864786217418822) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 82209907429036952849072140) (lf 138551552344088) (lf 1098993765584617520) (lf 82209907429036952849072140)) (node (lf 93696104730989123407757334) (lf 14630469656) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1925349) (lf 122610311200831) (lf 1925349) (lf 1925349)) (node (lf 8658067569) (lf 8117333079141820743688) (lf 8658067569) (lf 8658067569))) (node (node (lf 3959660571) (lf 981886984287633466) (lf 3959660571) (lf 3959660571)) (node (lf 11806492703664705568816) (lf 1080949680529866780) (lf 11806492703664705568816) (lf 11806492703664705568816)) (node (lf 1974505) (lf 882810540257738772) (lf 1974505) (lf 1974505)) (node (lf 3162407) (lf 8707691942095406694412) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1597587) (lf 3178845) (lf 1044932977064558628) (lf 1597587)) (node (lf 417827) (lf 702640714760290320) (lf 417827) (lf 417827)) (node (lf 131405532717255) (lf 11677728814) (lf 131405532717255) (lf 131405532717255)) (node (lf 1153054011731804368) (lf 127556167467056) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 13624369291) (lf 734172510832263184) (lf 8560226092389193351210) (lf 13624369291)) (node (lf 1071961176664227982) (lf 1134986279256850448) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 138003542139083) (lf 13825130574) (lf 138003542139083) (lf 138003542139083)) (node (lf 16846315707) (lf 1099000918181838922) (lf 16846315707) (lf 16846315707))) (node (node (lf 3422724115) (lf 107212853674012) (lf 8707755016679445807160) (lf 3422724115)) (node (lf 3825655833) (lf 783712100156801052) (lf 3825655833) (lf 3825655833)) (node (lf 7852597349) (lf 1004411577682149384) (lf 7852597349) (lf 7852597349)) (node (lf 3219847) (lf 8560226073697495678984) (lf 3219847) (lf 3219847))) (node (node (lf 8043618171440365453450) (lf 105564055994432) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1613893) (lf 100061329932332) (lf 1613893) (lf 1613893)) (node (lf 16846250155) (lf 122606955348004) (lf 16846250155) (lf 16846250155)) (node (lf 3506479) (lf 1044916484390027284) (lf 3506479) (lf 3506479)))) (node (node (node (lf 13221601413) (lf 3309923) (lf 1098986069003108388) (lf 13221601413)) (node (lf 15637733513) (lf 7084333429808762830864) (lf 15637733513) (lf 15637733513)) (node (lf 16174948559) (lf 1135002771931463726) (lf 16174948559) (lf 16174948559)) (node (lf 16846315731) (lf 1062954527366152242) (lf 16846315731) (lf 16846315731))) (node (node (lf 85771571798148) (lf 927831143100301328) (lf 909828284765110320) (lf 85771571798148)) (node (lf 3959873587) (lf 100059182366744) (lf 3959873587) (lf 3959873587)) (node (lf 16980353243) (lf 983136) (lf 16980353243) (lf 16980353243)) (node (lf 16980599029) (lf 1099000919389798492) (lf 16980599029) (lf 16980599029))) (node (node (lf 1220629) (lf 119859854393388) (lf 8707800060372300988486) (lf 1220629)) (node (lf 11585104751532957909018) (lf 783712103512260636) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1892455) (lf 1004393985764278284) (lf 1892455) (lf 1892455)) (node (lf 3293453) (lf 891789696731217932) (lf 3293453) (lf 3293453))) (node (node (lf 88521223348365) (lf 16913031292) (lf 88521223348365) (lf 88521223348365)) (node (lf 13893165191) (lf 1080969471201902636) (lf 13893165191) (lf 13893165191)) (node (lf 139104396091621) (lf 122610311200804) (lf 139104396091621) (lf 139104396091621)) (node (lf 3391803) (lf 1044916484390125588) (lf 3391803) (lf 3391803)))) (node (node (node (lf 11208351879) (lf 3482023) (lf 1044926379994775590) (lf 11208351879)) (node (lf 837765199679471754) (lf 9297978747454954586128) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 1728709) (lf 1080963973643943990) (lf 1728709) (lf 1728709)) (node (lf 8121147507) (lf 1099000916973879352) (lf 8121147507) (lf 8121147507))) (node (node (lf 13892968591) (lf 102265520603160) (lf 990900775847247920) (lf 13892968591)) (node (lf 7852204083) (lf 1080959575597105176) (lf 7852204083) (lf 7852204083)) (node (lf 12986944728738600452128) (lf 119854821277786) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 2105595) (lf 7231790284410349322248) (lf 2105595) (lf 2105595))) (node (node (lf 5838659603) (lf 95668451147822) (lf 5838659603) (lf 5838659603)) (node (lf 16913006778) (lf 10469687324) (lf 16913006778) (lf 16913006778)) (node (lf 15503777959) (lf 1044957718492545036) (lf 15503777959) (lf 15503777959)) (node (lf 3375389) (lf 9002776796880513089548) (lf 3375389) (lf 3375389))) (node (node (lf 1319067) (lf 10939727968) (lf 1319067) (lf 1319067)) (node (lf 15637979273) (lf 8053768236) (lf 15637979273) (lf 15637979273)) (node (lf 16175194319) (lf 1004417077253636134) (lf 16175194319) (lf 16175194319)) (node (lf 3293509) (lf 9003056024455457079316) (lf 3293509) (lf 3293509))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3244369) (lf 107756703318052) (lf 77978150488493595035746308)) (node (lf 6509830169) (lf 79172890460176) (lf 6509830169) (lf 6509830169)) (node (lf 1695823) (lf 8855274920576303972398) (lf 1695823) (lf 1695823)) (node (lf 111225898279995991999184944) (lf 105015306240048) (lf 111225898279995991999184944) (lf 111225898279995991999184944))) (node (node (lf 2885804043) (lf 3359103) (lf 7748434245155675324458) (lf 2885804043)) (node (lf 26941189316623) (lf 138548129792016) (lf 26941189316623) (lf 26941189316623)) (node (lf 12618104422856248573974) (lf 131954281152576) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 8389615707) (lf 1044957722384859206) (lf 8389615707) (lf 8389615707))) (node (node (lf 114908697059465) (lf 878297595318222876) (lf 1062977062656868400) (lf 114908697059465)) (node (lf 101717107859607) (lf 16912449560) (lf 101717107859607) (lf 101717107859607)) (node (lf 1925351) (lf 1004384089891045384) (lf 1925351) (lf 1925351)) (node (lf 8658034785) (lf 828737101985349640) (lf 8658034785) (lf 8658034785))) (node (node (lf 6107127819) (lf 12885426211) (lf 6107127819) (lf 6107127819)) (node (lf 12953526433) (lf 837765192095219756) (lf 12953526433) (lf 12953526433)) (node (lf 7449960523) (lf 1004413777510744084) (lf 7449960523) (lf 7449960523)) (node (lf 3326247) (lf 8707754992490189996044) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1409359877) (lf 3318163) (lf 891813885987192868) (lf 1409359877)) (node (lf 10773348923200854310916) (lf 837748699420786704) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 8781650092566125297806) (lf 8043708253324154880046) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 7852679219) (lf 129757338239024) (lf 7852679219) (lf 7852679219))) (node (node (lf 24740152582155) (lf 783715955024183312) (lf 8707908131370195288106) (lf 24740152582155)) (node (lf 62125695688749) (lf 85764859985944) (lf 62125695688749) (lf 62125695688749)) (node (lf 9224371956933029675162) (lf 13825409102) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 9298289549712696230074) (lf 1004423677142073424) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 5570256915) (lf 102265520603180) (lf 9002947957855609290808) (lf 5570256915)) (node (lf 66524279136281) (lf 10469343260) (lf 66524279136281) (lf 66524279136281)) (node (lf 7315693637) (lf 1004418174752014344) (lf 7315693637) (lf 7315693637)) (node (lf 3293443) (lf 666609713080860684) (lf 3293443) (lf 3293443))) (node (node (lf 51129505521685) (lf 1335382) (lf 51129505521685) (lf 51129505521685)) (node (lf 1459221259480481796) (lf 100063611633708) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 68727060930667) (lf 105015306240036) (lf 68727060930667) (lf 68727060930667)) (node (lf 3309873) (lf 765693303735009300) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1006706695) (lf 3228009) (lf 1062960569982205988) (lf 1006706695)) (node (lf 15570616456) (lf 8855220860888101011472) (lf 15570616456) (lf 15570616456)) (node (lf 1728595) (lf 7600923349557583544374) (lf 1728595) (lf 1728595)) (node (lf 2007157) (lf 882810542673657912) (lf 2007157) (lf 2007157))) (node (node (lf 5301739535) (lf 1080953530431176720) (lf 1044936275599491120) (lf 5301739535)) (node (lf 92487031319406406267060242) (lf 113254932512792) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 138553297944732) (lf 16912449656) (lf 138553297944732) (lf 138553297944732)) (node (lf 17249050869) (lf 1099005867393450088) (lf 17249050869) (lf 17249050869))) (node (node (lf 1677893637) (lf 13087014956) (lf 9003074071839315427408) (lf 1677893637)) (node (lf 16845856947) (lf 819740900531290140) (lf 16845856947) (lf 16845856947)) (node (lf 7047274535) (lf 860285394758287372) (lf 7047274535) (lf 7047274535)) (node (lf 3457297) (lf 1062926485121433612) (lf 3457297) (lf 3457297))) (node (node (lf 10537312397) (lf 113260637388878) (lf 10537312397) (lf 10537312397)) (node (lf 15637995717) (lf 14630469676) (lf 15637995717) (lf 15637995717)) (node (lf 138554573168874) (lf 129757338239012) (lf 138554573168874) (lf 138554573168874)) (node (lf 3350935) (lf 7305712375291212873748) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1122313) (lf 3252619) (lf 8560172046994641551398) (lf 1122313)) (node (lf 8633913991695749628042) (lf 837748701971038224) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 16443400389) (lf 9298239977124063477814) (lf 16443400389) (lf 16443400389)) (node (lf 7986798679) (lf 1004413780731969604) (lf 7986798679) (lf 7986798679))) (node (node (lf 26939175854093) (lf 1335320) (lf 936859778536783920) (lf 26939175854093)) (node (lf 3825508373) (lf 100062001020952) (lf 3825508373) (lf 3825508373)) (node (lf 843877) (lf 138546787582048) (lf 843877) (lf 843877)) (node (lf 2105535) (lf 74770012209160) (lf 2105535) (lf 2105535))) (node (node (lf 100065692762246) (lf 878307492667850806) (lf 100065692762246) (lf 100065692762246)) (node (lf 16913006748) (lf 10469965852) (lf 16913006748) (lf 16913006748)) (node (lf 66528037642341) (lf 105013292859412) (lf 66528037642341) (lf 66528037642341)) (node (lf 3490077) (lf 891789696731316236) (lf 3490077) (lf 3490077))) (node (node (lf 1826977) (lf 131952335061104) (lf 1826977) (lf 1826977)) (node (lf 1044949476048404616) (lf 131948912312364) (lf 1044949476048404616) (lf 1044949476048404616)) (node (lf 16040911055) (lf 1062972118746890278) (lf 16040911055) (lf 16040911055)) (node (lf 3227975) (lf 891803990382395428) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 1335429) (lf 3277139) (lf 115454224236580) (lf 1335429)) (node (lf 10805813393) (lf 6715317483540607893520) (lf 10805813393) (lf 10805813393)) (node (lf 61028197556295) (lf 864786791738638382) (lf 61028197556295) (lf 61028197556295)) (node (lf 132507192107217) (lf 122608700391472) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 5033517067) (lf 3473791) (lf 7674674290458467172394) (lf 5033517067)) (node (lf 91277957943850287122137102) (lf 8855364976076177129488) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 67626206978123) (lf 927847082797678656) (lf 67626206978123) (lf 67626206978123)) (node (lf 8255266875) (lf 1099000917913403462) (lf 8255266875) (lf 8255266875))) (node (node (lf 720655664502898824) (lf 10940022812) (lf 9002893911361545863218) (lf 720655664502898824)) (node (lf 135801968418983) (lf 6443155480) (lf 135801968418983) (lf 135801968418983)) (node (lf 1990891) (lf 860280996443275272) (lf 1990891) (lf 1990891)) (node (lf 8657838145) (lf 945830694041813000) (lf 8657838145) (lf 8657838145))) (node (node (lf 10537361547) (lf 927847087293972544) (lf 10537361547) (lf 10537361547)) (node (lf 565315) (lf 95663283355692) (lf 565315) (lf 565315)) (node (lf 109412288176133265261412394) (lf 1044957719029415956) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (node (lf 3326251) (lf 8707908114877520871436) (lf 3326251) (lf 3326251)))) (node (node (node (lf 2483134469) (lf 3473761) (lf 1098979471933243428) (lf 2483134469)) (node (lf 12282355879) (lf 79170608922640) (lf 12282355879) (lf 12282355879)) (node (lf 62128917192783) (lf 1080959575597432878) (lf 62128917192783) (lf 62128917192783)) (node (lf 8255332403) (lf 1004410480989077554) (lf 8255332403) (lf 8255332403))) (node (node (lf 9887652997285959254020) (lf 837759150552727568) (lf 936846584397054000) (lf 9887652997285959254020)) (node (lf 35737416605713) (lf 864776894657298456) (lf 35737416605713) (lf 35737416605713)) (node (lf 68725987057755) (lf 16107044950) (lf 68725987057755) (lf 68725987057755)) (node (lf 70926889558109) (lf 1062972121565462608) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 12013707411) (lf 105557613084716) (lf 8117504248913009967172) (lf 12013707411)) (node (lf 66524816023577) (lf 85768349777948) (lf 66524816023577) (lf 66524816023577)) (node (lf 6778560549) (lf 1062954524547579912) (lf 6778560549) (lf 6778560549)) (node (lf 3178761) (lf 8707529812508821061644) (lf 3178761) (lf 3178761))) (node (node (lf 85837127537679366701088780) (lf 1335392) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 1630279) (lf 102260353220652) (lf 1630279) (lf 1630279)) (node (lf 68727060930605) (lf 107764957872164) (lf 68727060930605) (lf 68727060930605)) (node (lf 3424565) (lf 8707628896098669903892) (lf 3424565) (lf 3424565)))) (node (node (node (lf 2617368583) (lf 3178861) (lf 1098992666072973348) (lf 2617368583)) (node (lf 1400875) (lf 7084369458605781860368) (lf 1400875) (lf 1400875)) (node (lf 12470404365078690807826) (lf 12214517814) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 8389599349) (lf 1004413779926663224) (lf 8389599349) (lf 8389599349))) (node (node (lf 9731956875) (lf 1134996725959720976) (lf 909834881834975280) (lf 9731956875)) (node (lf 133603213598867) (lf 131948911886360) (lf 133603213598867) (lf 133603213598867)) (node (lf 778327) (lf 981897976518230094) (lf 778327) (lf 778327)) (node (lf 16980549853) (lf 630578717843881992) (lf 16980549853) (lf 16980549853))) (node (node (lf 10537312389) (lf 138549404860460) (lf 10537312389) (lf 10537312389)) (node (lf 102816351084699) (lf 837755299040804892) (lf 102816351084699) (lf 102816351084699)) (node (lf 16040927463) (lf 882810539720867852) (lf 16040927463) (lf 16040927463)) (node (lf 3326229) (lf 8560036924712169029644) (lf 3326229) (lf 3326229))) (node (node (lf 270363) (lf 119857706958938) (lf 270363) (lf 270363)) (node (lf 14027382921) (lf 16912449580) (lf 14027382921) (lf 14027382921)) (node (lf 7584211051) (lf 122606686961702) (lf 7584211051) (lf 7584211051)) (node (lf 3473729) (lf 7674674278363839266836) (lf 3473729) (lf 3473729)))) (node (node (node (lf 1188963496369373188) (lf 3449251) (lf 801734195516145706) (lf 1188963496369373188)) (node (lf 24741897609229) (lf 105562780467216) (lf 24741897609229) (lf 24741897609229)) (node (lf 2007261) (lf 12483035194) (lf 2007261) (lf 2007261)) (node (lf 135805928259766) (lf 1004423676336767044) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 18143082815497) (lf 13086933016) (lf 1062960569982206000) (lf 18143082815497)) (node (lf 1387139474911428628) (lf 102261024309272) (lf 1387139474911428628) (lf 1387139474911428628)) (node (lf 942183) (lf 14965792804) (lf 942183) (lf 942183)) (node (lf 2056383) (lf 909801896485879816) (lf 2056383) (lf 2056383))) (node (node (lf 84626873552489231146975240) (lf 1080963977066709046) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 516151) (lf 8855364982673246896156) (lf 516151) (lf 516151)) (node (lf 1621361843598311524) (lf 860280997248581652) (lf 1621361843598311524) (lf 1621361843598311524)) (node (lf 3440927) (lf 1044912086343614476) (lf 3440927) (lf 3440927))) (node (node (lf 1826971) (lf 702640708586242064) (lf 1826971) (lf 1826971)) (node (lf 58829979607051) (lf 1135039055815114796) (lf 58829979607051) (lf 58829979607051)) (node (lf 1974385) (lf 122606955397162) (lf 1974385) (lf 1974385)) (node (lf 3162443) (lf 828755793682972708) (lf 3162443) (lf 3162443)))))) (node (node (node (node (node (lf 286725) (lf 3342667) (lf 945849385739436068) (lf 286725)) (node (lf 1318945) (lf 864770297587499024) (lf 1318945) (lf 1318945)) (node (lf 129207314800843) (lf 8043600166933097791534) (lf 129207314800843) (lf 129207314800843)) (node (lf 62129722695761) (lf 1004411579963850794) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 9731907717) (lf 3219847) (lf 945849385739485226) (lf 9731907717)) (node (lf 59926672416781) (lf 864770301345923088) (lf 59926672416781) (lf 59926672416781)) (node (lf 16443482309) (lf 1080966172667281466) (lf 16443482309) (lf 16443482309)) (node (lf 13872528070710259515496) (lf 1098986074036666436) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 26940249612297) (lf 10939727896) (lf 1062963868517138480) (lf 26940249612297)) (node (lf 93694038668630720082395158) (lf 105561169854488) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 942115) (lf 122608834625599) (lf 942115) (lf 942115)) (node (lf 9445859000902036996286) (lf 1062924286098178056) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 10330428900450345582600) (lf 12483584058) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 1564847) (lf 1080949679992864796) (lf 1564847) (lf 1564847)) (node (lf 16175145189) (lf 860285395295158292) (lf 16175145189) (lf 16175145189)) (node (lf 3227941) (lf 7305739392490930634764) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1204363) (lf 3539287) (lf 882803388063301668) (lf 1204363)) (node (lf 303139) (lf 8043483056850111528976) (lf 303139) (lf 303139)) (node (lf 131405666967755) (lf 113261375242286) (lf 131405666967755) (lf 131405666967755)) (node (lf 1153054011731837160) (lf 115454224359472) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 11476787339) (lf 10939531331) (lf 9002893906963499352106) (lf 11476787339)) (node (lf 855780147877691534) (lf 9298140877041540218896) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 67626072694811) (lf 1135012667535917120) (lf 67626072694811) (lf 67626072694811)) (node (lf 16980599003) (lf 1044946177043005514) (lf 16980599003) (lf 16980599003))) (node (node (lf 936836693155217544) (lf 981874339434151964) (lf 7674728341350577111096) (lf 936836693155217544)) (node (lf 9076653868811560468630) (lf 131948912312344) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 8929278100447367282850) (lf 882810539452432392) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3162371) (lf 9002812823478508863496) (lf 3162371) (lf 3162371))) (node (node (lf 12550627467) (lf 105564055797824) (lf 12550627467) (lf 12550627467)) (node (lf 1630403) (lf 864791188308672556) (lf 1630403) (lf 1630403)) (node (lf 16040943819) (lf 105014500835364) (lf 16040943819) (lf 16040943819)) (node (lf 3408175) (lf 882786895388770324) (lf 3408175) (lf 3408175)))) (node (node (node (lf 9463472261) (lf 3195235) (lf 990899676335603748) (lf 9463472261)) (node (lf 8486322024707295297670) (lf 1134986279256424464) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1513262256791076880) (lf 1135002771931267118) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 16443662515) (lf 1004418177570586674) (lf 16443662515) (lf 16443662515))) (node (node (lf 79174300680324) (lf 878307490117713936) (lf 1098976173398310960) (lf 79174300680324)) (node (lf 11216124835161333678124) (lf 1080949679992307736) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 1567305453124927516) (lf 14630715482) (lf 1567305453124927516) (lf 1567305453124927516)) (node (lf 14020102025499227553884) (lf 1099000918718709842) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 14161240211) (lf 10939449388) (lf 9003056050843736145988) (lf 14161240211)) (node (lf 67623924883483) (lf 7084333436405832597532) (lf 67623924883483) (lf 67623924883483)) (node (lf 15906676933) (lf 1004384090159480844) (lf 15906676933) (lf 15906676933)) (node (lf 3178765) (lf 801717702841630732) (lf 3178765) (lf 3178765))) (node (node (lf 10537361557) (lf 1335416) (lf 10537361557) (lf 10537361557)) (node (lf 12027736546106338197510) (lf 927847081589604396) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 13429788191944845590572) (lf 122609103093796) (lf 13429788191944845590572) (lf 13429788191944845590572)) (node (lf 3506487) (lf 891794094777827348) (lf 3506487) (lf 3506487)))) (node (node (node (lf 10134560903) (lf 3375473) (lf 882796790993518630) (lf 10134560903)) (node (lf 90068884532266470469812234) (lf 819734303461523472) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 16309182611) (lf 138550679928886) (lf 16309182611) (lf 16309182611)) (node (lf 16980549861) (lf 1062954527768805432) (lf 16980549861) (lf 16980549861))) (node (node (lf 13892706443) (lf 10939105304) (lf 1098986069003108400) (lf 13892706443)) (node (lf 8929061901273685835922) (lf 11677319192) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 53332555735073) (lf 131948912312406) (lf 53332555735073) (lf 53332555735073)) (node (lf 1007735) (lf 666607514057605128) (lf 1007735) (lf 1007735))) (node (node (lf 3691192343) (lf 11678277678) (lf 3691192343) (lf 3691192343)) (node (lf 16980074653) (lf 864776896805077020) (lf 16980074653) (lf 16980074653)) (node (lf 16040911015) (lf 1004417075508805644) (lf 16040911015) (lf 16040911015)) (node (lf 3490073) (lf 7674611223571009454092) (lf 3490073) (lf 3490073))) (node (node (lf 221199) (lf 131948912312355) (lf 221199) (lf 221199)) (node (lf 14027366537) (lf 119852807929900) (lf 14027366537) (lf 14027366537)) (node (lf 7449731119) (lf 1004410480183771174) (lf 7449731119) (lf 7449731119)) (node (lf 3195205) (lf 9002902902068126203924) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 286727) (lf 3490127) (lf 1098971775351734308) (lf 286727)) (node (lf 6509830173) (lf 981863889643962384) (lf 6509830173) (lf 6509830173)) (node (lf 1053955576127045770) (lf 9297978763947629002798) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 70926084153393) (lf 1044957720505810986) (lf 70926084153393) (lf 70926084153393))) (node (node (lf 1812045835) (lf 3416479) (lf 1098971775351783466) (lf 1812045835)) (node (lf 11068532859376786243596) (lf 9664462864) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 47834326425623) (lf 12885606464) (lf 47834326425623) (lf 47834326425623)) (node (lf 13872528070710125199416) (lf 1004418178912763974) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 82209907429036952849072136) (lf 89620667007004) (lf 1044956066809086000) (lf 82209907429036952849072136)) (node (lf 101717107957927) (lf 786456) (lf 101717107957927) (lf 101717107957927)) (node (lf 1990885) (lf 127558314950719) (lf 1990885) (lf 1990885)) (node (lf 8658067553) (lf 8560054936911655288840) (lf 8658067553) (lf 8658067553))) (node (node (lf 6107144219) (lf 102265520914490) (lf 6107144219) (lf 6107144219)) (node (lf 11806492703664705568800) (lf 9298239962830412316700) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 1925227) (lf 1004410478975811604) (lf 1925227) (lf 1925227)) (node (lf 3211559) (lf 8560172032700990390284) (lf 3211559) (lf 3211559)))) (node (node (node (lf 7158066364012550996100) (lf 3244381) (lf 1062947375842476068) (lf 7158066364012550996100)) (node (lf 1368227) (lf 9297861653864642740240) (lf 1368227) (lf 1368227)) (node (lf 131405532717199) (lf 131953073193006) (lf 131405532717199) (lf 131405532717199)) (node (lf 1153054011597586640) (lf 127558314950704) (lf 1153054011597586640) (lf 1153054011597586640))) (node (node (lf 13624500363) (lf 878287698908119056) (lf 8707800044979138199594) (lf 13624500363)) (node (lf 8781505959233624260750) (lf 1080943083460100112) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 138003407855819) (lf 119860592590926) (lf 138003407855819) (lf 138003407855819)) (node (lf 16846250203) (lf 945870283775557712) (lf 16846250203) (lf 16846250203))) (node (node (lf 5570207763) (lf 1134996726765027356) (lf 8707773031077955321912) (lf 5570207763)) (node (lf 8120639543) (lf 819740897712635932) (lf 8120639543) (lf 8120639543)) (node (lf 7047258181) (lf 909832137216704520) (lf 7047258181) (lf 7047258181)) (node (lf 3227907) (lf 8707800026287440527368) (lf 3227907) (lf 3227907))) (node (node (lf 1286173) (lf 107215269593152) (lf 1286173) (lf 1286173)) (node (lf 178127595151426) (lf 981884780365135916) (lf 178127595151426) (lf 178127595151426)) (node (lf 15772246187) (lf 4228251684) (lf 15772246187) (lf 15772246187)) (node (lf 3178801) (lf 1062930883167944724) (lf 3178801) (lf 3178801)))) (node (node (node (lf 13221666949) (lf 3342691) (lf 1062958370958917668) (lf 13221666949)) (node (lf 15637880969) (lf 95667175669776) (lf 15637880969) (lf 15637880969)) (node (lf 14027448465) (lf 102266795671606) (lf 14027448465) (lf 14027448465)) (node (lf 16846315699) (lf 1062972119552196658) (lf 16846315699) (lf 16846315699))) (node (node (lf 1171471) (lf 927848735286345744) (lf 936849882931986480) (lf 1171471)) (node (lf 7717969971) (lf 102258474057752) (lf 7717969971) (lf 7717969971)) (node (lf 14832853149) (lf 16912449632) (lf 14832853149) (lf 14832853149)) (node (lf 16980599021) (lf 1062977068226936936) (lf 16980599021) (lf 16980599021))) (node (node (lf 1677893651) (lf 6442811427) (lf 8560226109981379395658) (lf 1677893651)) (node (lf 11585104751532957843482) (lf 8855220867485170778140) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 7449944167) (lf 1004396184787566604) (lf 7449944167) (lf 7449944167)) (node (lf 3326221) (lf 936825693676011532) (lf 3326221) (lf 3326221))) (node (node (lf 10805813397) (lf 113260637192270) (lf 10805813397) (lf 10805813397)) (node (lf 1035941177349128326) (lf 105561169854508) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1135039063399416036) (lf 127556167467044) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3440955) (lf 1062930883168043028) (lf 3440955) (lf 3440955)))) (node (node (node (lf 13355835527) (lf 3506545) (lf 1062940778772693030) (lf 13355835527)) (node (lf 1053944579064422562) (lf 102264245534736) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 2007251) (lf 1080963973644025910) (lf 2007251) (lf 2007251)) (node (lf 8121147495) (lf 891820491177246788) (lf 8121147495) (lf 8121147495))) (node (node (lf 7600842263877932630150) (lf 105564055535640) (lf 1044943972181000240) (lf 7600842263877932630150)) (node (lf 3422855189) (lf 1135002771930857496) (lf 3422855189) (lf 3422855189)) (node (lf 12987084341976450695200) (lf 1080983765390327898) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 2105591) (lf 7674512142180183867400) (lf 2105591) (lf 2105591))) (node (node (lf 5838921751) (lf 107214061436974) (lf 5838921751) (lf 5838921751)) (node (lf 138551351525532) (lf 119857237147676) (lf 138551351525532) (lf 138551351525532)) (node (lf 9076870068535266164902) (lf 1062972117002059788) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3391773) (lf 801717702841729036) (lf 3391773) (lf 3391773))) (node (node (lf 1319063) (lf 13087211616) (lf 1319063) (lf 1319063)) (node (lf 1908945) (lf 119853210615852) (lf 1908945) (lf 1908945)) (node (lf 16175194287) (lf 1004418176765280294) (lf 16175194287) (lf 16175194287)) (node (lf 3342661) (lf 9003074038853966594068) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 1106053) (lf 3162451) (lf 108856349163556) (lf 1106053)) (node (lf 4362346513) (lf 1134986279256260624) (lf 4362346513) (lf 4362346513)) (node (lf 44535523139655) (lf 837765196256067630) (lf 44535523139655) (lf 44535523139655)) (node (lf 111225898279995991998988336) (lf 105015708942384) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 5033287691) (lf 3383707) (lf 8117369126630537445418) (lf 5033287691)) (node (lf 61026184060943) (lf 927820693847523344) (lf 61026184060943) (lf 61026184060943)) (node (lf 51133398278219) (lf 12885884992) (lf 51133398278219) (lf 51133398278219)) (node (lf 8389615675) (lf 1062958376529264710) (lf 8389615675) (lf 8389615675))) (node (node (lf 114908697043081) (lf 878301993364799516) (lf 1099005860212703280) (lf 114908697043081)) (node (lf 135802102669479) (lf 981897974504865816) (lf 135802102669479) (lf 135802102669479)) (node (lf 1990887) (lf 105012487553032) (lf 1990887) (lf 1990887)) (node (lf 8658034753) (lf 891787497708060680) (lf 8658034753) (lf 8658034753))) (node (node (lf 6107389979) (lf 12886237248) (lf 6107389979) (lf 6107389979)) (node (lf 17248559289) (lf 864786790262095916) (lf 17248559289) (lf 17248559289)) (node (lf 8255266891) (lf 1004417076045676564) (lf 8255266891) (lf 8255266891)) (node (lf 3162411) (lf 8560199054298754662412) (lf 3162411) (lf 3162411)))) (node (node (node (lf 2483101701) (lf 3375457) (lf 936849882931986468) (lf 2483101701)) (node (lf 1368103) (lf 864770297587662864) (lf 1368103) (lf 1368103)) (node (lf 8781650092566125265038) (lf 927837187193028654) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 7986896979) (lf 134153237332016) (lf 7986896979) (lf 7986896979))) (node (node (lf 24740957921293) (lf 878297594512916496) (lf 828760191729549360) (lf 24740957921293)) (node (lf 35737416622097) (lf 783712100156669976) (lf 35737416622097) (lf 35737416622097)) (node (lf 9224371956933029609626) (lf 138552290541646) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 2072701) (lf 1044957723055947856) (lf 2072701) (lf 2072701))) (node (node (lf 5570453523) (lf 107214866432044) (lf 8707854095871248138296) (lf 5570453523)) (node (lf 4362543129) (lf 927827290380140572) (lf 4362543129) (lf 4362543129)) (node (lf 7315693605) (lf 990896930509520904) (lf 7315693605) (lf 7315693605)) (node (lf 3318163) (lf 666609713886167052) (lf 3318163) (lf 3318163))) (node (node (lf 51129505521677) (lf 1597526) (lf 51129505521677) (lf 51129505521677)) (node (lf 1459221259480481796) (lf 1135007169977434156) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 62129722712109) (lf 122607492284452) (lf 62129722712109) (lf 62129722712109)) (node (lf 3326257) (lf 6567806583544469602324) (lf 3326257) (lf 3326257)))) (node (node (node (lf 1543577607) (lf 3309929) (lf 990906273405468708) (lf 1543577607)) (node (lf 127555698213000) (lf 783705508053106704) (lf 127555698213000) (lf 127555698213000)) (node (lf 63228026216531) (lf 8855301946572114755638) (lf 63228026216531) (lf 63228026216531)) (node (lf 68727597867123) (lf 1004410481391730744) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 5301723147) (lf 1080971122617221136) (lf 1062950674377408560) (lf 5301723147)) (node (lf 102816619585683) (lf 5771722776) (lf 102816619585683) (lf 102816619585683)) (node (lf 1826911) (lf 113256140816462) (lf 1826911) (lf 1826911)) (node (lf 17249050861) (lf 1099008066416705644) (lf 17249050861) (lf 17249050861))) (node (node (lf 1946329093) (lf 131954482479148) (lf 1946329093) (lf 1946329093)) (node (lf 12550758555) (lf 8855256896282189807644) (lf 12550758555) (lf 12550758555)) (node (lf 7449927751) (lf 1004400582834143244) (lf 7449927751) (lf 7449927751)) (node (lf 3490065) (lf 1098955282677268492) (lf 3490065) (lf 3490065))) (node (node (lf 14832345237) (lf 10939531350) (lf 14832345237) (lf 14832345237)) (node (lf 13356277897) (lf 786476) (lf 13356277897) (lf 13356277897)) (node (lf 138554371817700) (lf 134153237332004) (lf 138554371817700) (lf 138554371817700)) (node (lf 3375425) (lf 7674647256766074994708) (lf 3375425) (lf 3375425)))) (node (node (node (lf 13745036271623) (lf 3375481) (lf 7674737338654227218470) (lf 13745036271623)) (node (lf 26941055131685) (lf 8855274904083629555728) (lf 26941055131685) (lf 26941055131685)) (node (lf 14161584277) (lf 113262180548666) (lf 14161584277) (lf 14161584277)) (node (lf 7986667575) (lf 936856487451033668) (lf 7986667575) (lf 7986667575))) (node (node (lf 44531361898509) (lf 1597464) (lf 945866977925742640) (lf 44531361898509)) (node (lf 7852204069) (lf 1080963973643681816) (lf 7852204069) (lf 7852204069)) (node (lf 876645) (lf 1135039055815180400) (lf 876645) (lf 876645)) (node (lf 2056439) (lf 801715503818375176) (lf 2056439) (lf 2056439))) (node (node (lf 13745439023113) (lf 927841589735833654) (lf 13745439023113) (lf 13745439023113)) (node (lf 1564735) (lf 138548935098396) (lf 1564735) (lf 1564735)) (node (lf 13282196226605860044900) (lf 122605478903828) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3522845) (lf 909804095509233676) (lf 3522845) (lf 3522845))) (node (node (lf 1269911) (lf 131954482544752) (lf 1269911) (lf 1269911)) (node (lf 1663051) (lf 8053850156) (lf 1663051) (lf 1663051)) (node (lf 16040911023) (lf 1098983323579875366) (lf 16040911023) (lf 16040911023)) (node (lf 3260743) (lf 1062940778772611108) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 1597573) (lf 3342675) (lf 120952453464100) (lf 1597573)) (node (lf 12953329821) (lf 6862891436130552741904) (lf 12953329821) (lf 12953329821)) (node (lf 43435743043599) (lf 8043645202929371578414) (lf 43435743043599) (lf 43435743043599)) (node (lf 141303419347177) (lf 122608834625584) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 9597722763) (lf 3506559) (lf 8560118005998136262698) (lf 9597722763)) (node (lf 96218744414351) (lf 927820696129224720) (lf 96218744414351) (lf 96218744414351)) (node (lf 51133398212635) (lf 8855365002464456196160) (lf 51133398212635) (lf 51133398212635)) (node (lf 8255135803) (lf 936859785985917002) (lf 8255135803) (lf 8255135803))) (node (node (lf 7674566190327676371080) (lf 10469531676) (lf 9002902918560800620594) (lf 7674566190327676371080)) (node (lf 135801968320663) (lf 131948912230424) (lf 135801968320663) (lf 135801968320663)) (node (lf 1925315) (lf 122604673695752) (lf 1925315) (lf 1925315)) (node (lf 17249050865) (lf 990866690986606600) (lf 17249050865) (lf 17249050865))) (node (node (lf 12550643867) (lf 927848738507571264) (lf 12550643867) (lf 12550643867)) (node (lf 581699) (lf 95663954444332) (lf 581699) (lf 581699)) (node (lf 16040960235) (lf 1062954525352886292) (lf 16040960235) (lf 16040960235)) (node (lf 3375405) (lf 9003074034455920082956) (lf 3375405) (lf 3375405)))) (node (node (node (lf 4630618117) (lf 3490145) (lf 891820483057057828) (lf 4630618117)) (node (lf 11745419399) (lf 981863889644126224) (lf 11745419399) (lf 11745419399)) (node (lf 53331750412305) (lf 95665565384750) (lf 53331750412305) (lf 53331750412305)) (node (lf 7718199347) (lf 891817741525762098) (lf 7718199347) (lf 7718199347))) (node (node (lf 86321394720907) (lf 878304191582781456) (lf 945853783786012720) (lf 86321394720907)) (node (lf 62126769446957) (lf 10469212184) (lf 62126769446957) (lf 62126769446957)) (node (lf 53332555816989) (lf 983126) (lf 53332555816989) (lf 53332555816989)) (node (lf 70926889492573) (lf 1099000918584492112) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 14161191059) (lf 1335340) (lf 8560226106682844512324) (lf 14161191059)) (node (lf 12953526455) (lf 1080949679992438812) (lf 12953526455) (lf 12953526455)) (node (lf 15906709733) (lf 1062972116733624328) (lf 15906709733) (lf 15906709733)) (node (lf 3211529) (lf 9002677717688710758412) (lf 3211529) (lf 3211529))) (node (node (lf 10478164982626875818004) (lf 786499) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 56630687948871) (lf 102261024309292) (lf 56630687948871) (lf 56630687948871)) (node (lf 68726792429613) (lf 122608700391460) (lf 68726792429613) (lf 68726792429613)) (node (lf 3359031) (lf 9002776801278559600660) (lf 3359031) (lf 3359031)))) (node (node (node (lf 4764852231) (lf 3244397) (lf 1062970465587003428) (lf 4764852231)) (node (lf 32438747504683) (lf 100065222246416) (lf 32438747504683) (lf 32438747504683)) (node (lf 12470512451469747699730) (lf 119858981978166) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 8121131109) (lf 936853738202202168) (lf 8121131109) (lf 8121131109))) (node (node (lf 9731956871) (lf 1135014318145765392) (lf 936856480001851440) (lf 9731956871)) (node (lf 837769598262853778) (lf 8053424152) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 778319) (lf 1080977167783559246) (lf 778319) (lf 778319)) (node (lf 16980484317) (lf 7453115184498247565320) (lf 16980484317) (lf 16980484317))) (node (node (lf 85771907383428) (lf 138551552344108) (lf 85771907383428) (lf 85771907383428)) (node (lf 138001260044443) (lf 8855274910680699322396) (lf 138001260044443) (lf 138001260044443)) (node (lf 16577798375) (lf 1004410478438940684) (lf 16577798375) (lf 16577798375)) (node (lf 3375385) (lf 8707610877302113878028) (lf 3375385) (lf 3375385))) (node (node (lf 270359) (lf 1080983770423492698) (lf 270359) (lf 270359)) (node (lf 1908935) (lf 113256140750892) (lf 1908935) (lf 1908935)) (node (lf 7584211047) (lf 860285396503117862) (lf 7584211047) (lf 7584211047)) (node (lf 3506497) (lf 8707691946493453205524) (lf 3506497) (lf 3506497)))) (node (node (node (lf 1188963496839159812) (lf 3473785) (lf 828755793683021866) (lf 1188963496839159812)) (node (lf 59926403964965) (lf 7600923328666862616592) (lf 59926403964965) (lf 59926403964965)) (node (lf 1810581) (lf 131953878499386) (lf 1810581) (lf 1810581)) (node (lf 66528440393833) (lf 1044942878508122180) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 26939175837705) (lf 10939531288) (lf 1098989367538040880) (lf 26939175837705)) (node (lf 1387172460663029780) (lf 1080966172666970136) (lf 1387172460663029780) (lf 1387172460663029780)) (node (lf 843843) (lf 12818571300) (lf 843843) (lf 843843)) (node (lf 2023663) (lf 936823494652755976) (lf 2023663) (lf 2023663))) (node (node (lf 10330320810210796666888) (lf 1080971125167358006) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 516143) (lf 1080949679992782876) (lf 516143) (lf 516143)) (node (lf 1621361844068098150) (lf 1004396185324437524) (lf 1621361844068098150) (lf 1621361844068098150)) (node (lf 3490079) (lf 1062926485121531916) (lf 3490079) (lf 3490079))) (node (node (lf 1237135) (lf 79167790186512) (lf 1237135) (lf 1237135)) (node (lf 12175328519692063694914) (lf 138546787581996) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 62129856946281) (lf 860285396771553322) (lf 62129856946281) (lf 62129856946281)) (node (lf 3195211) (lf 882798990016725028) (lf 3195211) (lf 3195211)))))) (node (node (node (node (node (lf 548869) (lf 3359055) (lf 990885382684229668) (lf 548869)) (node (lf 2214830105) (lf 9663873040) (lf 2214830105) (lf 2214830105)) (node (lf 120410416439435) (lf 819750796135940142) (lf 120410416439435) (lf 120410416439435)) (node (lf 62129722695729) (lf 1004413778987139114) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 1122437) (lf 3244411) (lf 990885382684278826) (lf 1122437)) (node (lf 59926403915789) (lf 113259361976336) (lf 59926403915789) (lf 59926403915789)) (node (lf 16443285653) (lf 102262635233338) (lf 16443285653) (lf 16443285653)) (node (lf 13872528070710259515448) (lf 1099000917779185732) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 44533509398537) (lf 13087211544) (lf 1098992666072973360) (lf 44533509398537)) (node (lf 93696104730989123407855654) (lf 13825064984) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 106994141370981130044981282) (lf 122609103093823) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 2105473) (lf 1098953083654012936) (lf 2105473) (lf 2105473))) (node (node (lf 1269787) (lf 927843788759089210) (lf 1269787) (lf 1269787)) (node (lf 1581121) (lf 85769960816668) (lf 1581121) (lf 1581121)) (node (lf 16175145189) (lf 1004400583371014164) (lf 16175145189) (lf 16175145189)) (node (lf 3309861) (lf 7674674273965792755724) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1335435) (lf 3359067) (lf 891810587452260388) (lf 1335435)) (node (lf 319523) (lf 702640713149677584) (lf 319523) (lf 319523)) (node (lf 114912858300559) (lf 11677646894) (lf 114912858300559) (lf 114912858300559)) (node (lf 1085498367919587536) (lf 122609640030256) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 13624270987) (lf 89619861536784) (lf 8707755008982864412714) (lf 13624270987)) (node (lf 1071961176664260774) (lf 1080943082923098128) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 67626072629275) (lf 1080969471739166784) (lf 67626072629275) (lf 67626072629275)) (node (lf 16980598971) (lf 1044957722653294666) (lf 16980598971) (lf 16980598971))) (node (node (lf 1204243) (lf 89620667432988) (lf 8560172056890246201400) (lf 1204243)) (node (lf 1515577) (lf 131949449314328) (lf 1515577) (lf 1515577)) (node (lf 1876069) (lf 1004410478170505224) (lf 1876069) (lf 1876069)) (node (lf 3187075) (lf 8707691939896383438856) (lf 3187075) (lf 3187075))) (node (node (lf 14698111115) (lf 1080969474624847936) (lf 14698111115) (lf 14698111115)) (node (lf 1663171) (lf 12214255660) (lf 1663171) (lf 1663171)) (node (lf 16040943787) (lf 122606686879780) (lf 16040943787) (lf 16040943787)) (node (lf 3440943) (lf 891794094777729044) (lf 3440943) (lf 3440943)))) (node (node (node (lf 10000343173) (lf 3228003) (lf 1044942872669356068) (lf 10000343173)) (node (lf 12416508041) (lf 6715398548333900709904) (lf 12416508041) (lf 12416508041)) (node (lf 1513271052884099088) (lf 1080959576134516782) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 16577880275) (lf 1044940128856637490) (lf 16577880275) (lf 16577880275))) (node (node (lf 85771571798154) (lf 10939924496) (lf 882806686598234160) (lf 85771571798154)) (node (lf 11216124835161333678096) (lf 1134992876326060056) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 1567320846287716380) (lf 138553095848026) (lf 1567320846287716380) (lf 1567320846287716380)) (node (lf 14020102025498824900700) (lf 1044957723861254236) (lf 14020102025498824900700) (lf 14020102025498824900700))) (node (node (lf 14161436819) (lf 13086933036) (lf 9003074065242245660740) (lf 14161436819)) (node (lf 11584834533905444192282) (lf 95667980976156) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 16443547845) (lf 105012755988492) (lf 16443547845) (lf 16443547845)) (node (lf 3195149) (lf 828739301008506892) (lf 3195149) (lf 3195149))) (node (node (lf 10537361549) (lf 1597560) (lf 10537361549) (lf 10537361549)) (node (lf 12027736550504384708614) (lf 105558888153132) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 13429788193594314358828) (lf 122609505796132) (lf 13429788193594314358828) (lf 13429788193594314358828)) (node (lf 3522871) (lf 936830091722620948) (lf 3522871) (lf 3522871)))) (node (node (node (lf 11208302727) (lf 3441009) (lf 891803990382477350) (lf 11208302727)) (node (lf 102816082649227) (lf 8855256889685120040976) (lf 102816082649227) (lf 102816082649227)) (node (lf 1089990970752647314) (lf 927841585239539766) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 138554908754148) (lf 1062972119954849848) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 11745222791) (lf 13086588952) (lf 936857579513495600) (lf 11745222791)) (node (lf 3825623077) (lf 927837185984806936) (lf 3825623077) (lf 3825623077)) (node (lf 70925010313249) (lf 8053850198) (lf 70925010313249) (lf 70925010313249)) (node (lf 1007727) (lf 666607514862911496) (lf 1007727) (lf 1007727))) (node (node (lf 5838675991) (lf 13087653934) (lf 5838675991) (lf 5838675991)) (node (lf 16980123805) (lf 8855301932278463594524) (lf 16980123805) (lf 16980123805)) (node (lf 16577781959) (lf 1004418175020449804) (lf 16577781959) (lf 16577781959)) (node (lf 3522841) (lf 8560054939110678544396) (lf 3522841) (lf 3522841))) (node (node (lf 188431) (lf 131952334995552) (lf 188431) (lf 188431)) (node (lf 1908933) (lf 6443155500) (lf 1908933) (lf 1908933)) (node (lf 16175194347) (lf 1004411579695415334) (lf 16175194347) (lf 16175194347)) (node (lf 3227973) (lf 9002920916466635718676) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 155659) (lf 3539279) (lf 97859890708516) (lf 155659)) (node (lf 2214797329) (lf 79171279847440) (lf 2214797329) (lf 2214797329)) (node (lf 1053962173196812426) (lf 102266258800686) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 62129454063665) (lf 1062972119015325738) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 2885787659) (lf 3441021) (lf 7453286339975785627690) (lf 2885787659)) (node (lf 1433647) (lf 131951059927056) (lf 1433647) (lf 1433647)) (node (lf 12618104422856248672326) (lf 119859653066816) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 2056315) (lf 990900782491205702) (lf 2056315) (lf 2056315))) (node (node (lf 79724190736521) (lf 107212853051420) (lf 1062970465587003440) (lf 79724190736521)) (node (lf 101717107957911) (lf 16107044888) (lf 101717107957911) (lf 101717107957911)) (node (lf 1876163) (lf 129757338239039) (lf 1876163) (lf 1876163)) (node (lf 8658067521) (lf 8707628889501600137224) (lf 8658067521) (lf 8658067521))) (node (node (lf 3959644179) (lf 102265521111098) (lf 3959644179) (lf 3959644179)) (node (lf 11806492703664705503264) (lf 1134992876326813724) (lf 11806492703664705503264) (lf 11806492703664705503264)) (node (lf 7315742795) (lf 891817739512496148) (lf 7315742795) (lf 7315742795)) (node (lf 3227943) (lf 8707745985290935238668) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1089541) (lf 3277149) (lf 1098976173398310948) (lf 1089541)) (node (lf 1400995) (lf 783705503087034384) (lf 1400995) (lf 1400995)) (node (lf 8781650092566125297862) (lf 11677925422) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1990771) (lf 129749620351024) (lf 1990771) (lf 1990771))) (node (node (lf 7453250302387237781643) (lf 89619861700624) (lf 9002956957358282653738) (lf 7453250302387237781643)) (node (lf 35737416622125) (lf 9298239956233342550032) (lf 35737416622125) (lf 35737416622125)) (node (lf 9224371956933029675210) (lf 13825212494) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 16846250171) (lf 1004418179583852624) (lf 16846250171) (lf 16846250171))) (node (node (lf 5570224147) (lf 100066497314860) (lf 8560226100085774745656) (lf 5570224147)) (node (lf 35737953558553) (lf 837755296490553372) (lf 35737953558553) (lf 35737953558553)) (node (lf 7047258149) (lf 1004413776705437704) (lf 7047258149) (lf 7047258149)) (node (lf 3260675) (lf 9002947931467330224136) (lf 3260675) (lf 3260675))) (node (node (lf 51129237069845) (lf 1135012670153392192) (lf 51129237069845) (lf 51129237069845)) (node (lf 178125514752004) (lf 100062001020972) (lf 178125514752004) (lf 178125514752004)) (node (lf 9224444023324234301610) (lf 12818186276) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3211569) (lf 1098959680723779604) (lf 3211569) (lf 3211569)))) (node (node (node (lf 882786900221427845) (lf 3178857) (lf 1098987168514752548) (lf 882786900221427845)) (node (lf 12349390984) (lf 8043564121643404345360) (lf 12349390984) (lf 12349390984)) (node (lf 16174948497) (lf 8855274924974350483510) (lf 16174948497) (lf 16174948497)) (node (lf 16309182643) (lf 1098983324385181746) (lf 16309182643) (lf 16309182643))) (node (node (lf 1140973579) (lf 981874338628845584) (lf 945857082320945200) (lf 1140973579)) (node (lf 7718002739) (lf 105557411594264) (lf 7718002739) (lf 7718002739)) (node (lf 139103053766813) (lf 16107110512) (lf 139103053766813) (lf 139103053766813)) (node (lf 16980599005) (lf 1062977070374420584) (lf 16980599005) (lf 16980599005))) (node (node (lf 1946329107) (lf 10939531308) (lf 8707800062571324244042) (lf 1946329107)) (node (lf 12550824107) (lf 783712105122873372) (lf 12550824107) (lf 12550824107)) (node (lf 7986815079) (lf 105012756086796) (lf 7986815079) (lf 7986815079)) (node (lf 3375377) (lf 990868890009763852) (lf 3375377) (lf 3375377))) (node (node (lf 10805813389) (lf 1080977171206242382) (lf 10805813389) (lf 10805813389)) (node (lf 14027382981) (lf 13825065004) (lf 14027382981) (lf 14027382981)) (node (lf 1135039063399416036) (lf 127558314950692) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3506491) (lf 1098959680723877908) (lf 3506491) (lf 3506491)))) (node (node (node (lf 11208417415) (lf 3539313) (lf 1098969576328527910) (lf 11208417415)) (node (lf 1053937981793255562) (lf 7600896307069098344464) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 1728661) (lf 100063611977782) (lf 1728661) (lf 1728661)) (node (lf 8121147479) (lf 1004411581708681284) (lf 8121147479) (lf 8121147479))) (node (node (lf 1187857) (lf 107215269134360) (lf 1062958370958917680) (lf 1187857)) (node (lf 7852154917) (lf 864791188308672536) (lf 7852154917) (lf 7852154917)) (node (lf 106390194929471084095471648) (lf 131949449314400) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 2105583) (lf 9002677715489687502856) (lf 2105583) (lf 2105583))) (node (node (lf 12282159251) (lf 1135014320159031342) (lf 12282159251) (lf 12282159251)) (node (lf 138551351525532) (lf 10469769244) (lf 138551351525532) (lf 138551351525532)) (node (lf 1908841) (lf 1098983321835044876) (lf 1908841) (lf 1908841)) (node (lf 3440925) (lf 828739301008605196) (lf 3440925) (lf 3440925))) (node (node (lf 1319055) (lf 138549404860512) (lf 1319055) (lf 1319055)) (node (lf 1712265) (lf 119854821228588) (lf 1712265) (lf 1712265)) (node (lf 16040943823) (lf 1004423674323501094) (lf 16040943823) (lf 16040943823)) (node (lf 3162439) (lf 91262686642212) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 1138821) (lf 3195219) (lf 111055640854564) (lf 1138821)) (node (lf 6509830161) (lf 702640709660016656) (lf 6509830161) (lf 6509830161)) (node (lf 61028331806795) (lf 105564793733166) (lf 61028331806795) (lf 61028331806795)) (node (lf 111225898279995991730552880) (lf 122607894986800) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 2885902347) (lf 3408255) (lf 8707664936990316838954) (lf 2885902347)) (node (lf 91276186993368266130636814) (lf 8043708236831480463376) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 67626206978131) (lf 138551351017536) (lf 67626206978131) (lf 67626206978131)) (node (lf 8255332411) (lf 1062972120894373958) (lf 8255332411) (lf 8255332411))) (node (node (lf 114909770817677) (lf 837759151358033948) (lf 1099008059235991600) (lf 114909770817677)) (node (lf 135802102669463) (lf 113256140750872) (lf 135802102669463) (lf 135802102669463)) (node (lf 1892547) (lf 122604673597448) (lf 1892547) (lf 1892547)) (node (lf 8657969249) (lf 909801896485978120) (lf 8657969249) (lf 8657969249))) (node (node (lf 85232590957988797898440714) (lf 12885450816) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 1153027620231119008) (lf 11677319212) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 8255266859) (lf 1004418175557320724) (lf 8255266859) (lf 8255266859)) (node (lf 3195179) (lf 8560226075896518934540) (lf 3195179) (lf 3195179)))) (node (node (node (lf 4630585349) (lf 3408225) (lf 1044936275599491108) (lf 4630585349)) (node (lf 10847144907794593103878) (lf 9664036880) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 8781650092016033906830) (lf 927837188803641390) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7986896947) (lf 134155384815664) (lf 7986896947) (lf 7986896947))) (node (node (lf 9887580933094851559428) (lf 819744752043212816) (lf 882803388063301680) (lf 9887580933094851559428)) (node (lf 62126769446959) (lf 819740897712504856) (lf 62126769446959) (lf 62126769446959)) (node (lf 9224371956382669815962) (lf 14630469718) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 68727732084829) (lf 1062963868517138495) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 10134659219) (lf 105557411594275) (lf 8707908139066776682552) (lf 10134659219)) (node (lf 8120705081) (lf 85767678689308) (lf 8120705081) (lf 8120705081)) (node (lf 7852564549) (lf 1004423672310235144) (lf 7852564549) (lf 7852564549)) (node (lf 3326211) (lf 6567707499954620760076) (lf 3326211) (lf 3326211))) (node (node (lf 51129237020685) (lf 14630469667) (lf 51129237020685) (lf 51129237020685)) (node (lf 1876165) (lf 864793387331960876) (lf 1876165) (lf 1876165)) (node (lf 68726792478765) (lf 105015708942372) (lf 68726792478765) (lf 68726792478765)) (node (lf 3277107) (lf 6789167512429386874900) (lf 3277107) (lf 3277107)))) (node (node (node (lf 2617319431) (lf 3342697) (lf 1044949469739221028) (lf 2617319431)) (node (lf 127555698213000) (lf 9297942718657935556624) (lf 127555698213000) (lf 127555698213000)) (node (lf 50033618214931) (lf 864791192066850870) (lf 50033618214931) (lf 50033618214931)) (node (lf 8121131123) (lf 891817741928415288) (lf 8121131123) (lf 8121131123))) (node (node (lf 5301723143) (lf 89619862323216) (lf 1098979471933243440) (lf 5301723143)) (node (lf 133603213631667) (lf 119852807585816) (lf 133603213631667) (lf 133603213631667)) (node (lf 794719) (lf 981897974907617358) (lf 794719) (lf 794719)) (node (lf 17249050845) (lf 5460866824533992112136) (lf 17249050845) (lf 17249050845))) (node (node (lf 10182728842672787832836) (lf 10939727916) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 16845856939) (lf 819740902141902876) (lf 16845856939) (lf 16845856939)) (node (lf 7986798663) (lf 860288693293219852) (lf 7986798663) (lf 7986798663)) (node (lf 3522833) (lf 747674507178983436) (lf 3522833) (lf 3522833))) (node (node (lf 14832345229) (lf 131954482479190) (lf 14832345229) (lf 14832345229)) (node (lf 1712327) (lf 16107044908) (lf 1712327) (lf 1712327)) (node (lf 138554573168868) (lf 134155384815652) (lf 138554573168868) (lf 138554573168868)) (node (lf 3408193) (lf 8560090972305744085012) (lf 3408193) (lf 3408193)))) (node (node (node (lf 13745036271621) (lf 3408249) (lf 8560226090190170095654) (lf 13745036271621)) (node (lf 26941055131661) (lf 837748703581650960) (lf 26941055131661) (lf 26941055131661)) (node (lf 16443400341) (lf 12482953274) (lf 16443400341) (lf 16443400341)) (node (lf 16577880247) (lf 1004417079266902084) (lf 16577880247) (lf 16577880247))) (node (node (lf 26939175854089) (lf 113260637044760) (lf 990902974870536240) (lf 26939175854089)) (node (lf 7852204053) (lf 100063611633688) (lf 7852204053) (lf 7852204053)) (node (lf 942181) (lf 122604942254092) (lf 942181) (lf 942181)) (node (lf 2056431) (lf 828737101985251336) (lf 2056431) (lf 2056431))) (node (node (lf 18143619751945) (lf 100066497577014) (lf 18143619751945) (lf 18143619751945)) (node (lf 532543) (lf 927827290917290012) (lf 532543) (lf 532543)) (node (lf 13282196226605860044900) (lf 860278798225293332) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3359007) (lf 936825693676109836) (lf 3359007) (lf 3359007))) (node (node (lf 1269903) (lf 1135039060579942512) (lf 1269903) (lf 1269903)) (node (lf 58829979639883) (lf 138546787385388) (lf 58829979639883) (lf 58829979639883)) (node (lf 16040714415) (lf 1099000915765919782) (lf 16040714415) (lf 16040714415)) (node (lf 3293511) (lf 93461709930532) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 1138823) (lf 3359063) (lf 127550328537124) (lf 1138823)) (node (lf 12953329809) (lf 7084252365015470014480) (lf 12953329809) (lf 12953329809)) (node (lf 100949364644900102929465358) (lf 864786792409727022) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 132507057856721) (lf 111063492804656) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 10403029131) (lf 3539327) (lf 8707691958588081111082) (lf 10403029131)) (node (lf 131403384971431) (lf 1080943082923016208) (lf 131403384971431) (lf 131403384971431)) (node (lf 67626206978075) (lf 1080969471202082880) (lf 67626206978075) (lf 67626206978075)) (node (lf 114248065300118170422165562) (lf 1004417079669555274) (lf 114248065300118170422165562) (lf 114248065300118170422165562))) (node (node (lf 936828446616682632) (lf 13087506460) (lf 9002947954557074407474) (lf 936828446616682632)) (node (lf 9076653869361651925158) (lf 119853210615832) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1925283) (lf 860285394489851912) (lf 1925283) (lf 1925283)) (node (lf 17249050817) (lf 1044909887320358920) (lf 17249050817) (lf 17249050817))) (node (node (lf 14698127515) (lf 105564055715904) (lf 14698127515) (lf 14698127515)) (node (lf 614467) (lf 1080959575597105196) (lf 614467) (lf 614467)) (node (lf 16846266603) (lf 1062972117538930708) (lf 16846266603) (lf 16846266603)) (node (lf 3440941) (lf 765693303332306964) (lf 3440941) (lf 3440941)))) (node (node (node (lf 2483200005) (lf 3514795) (lf 909834881834975268) (lf 2483200005)) (node (lf 15503581351) (lf 79171280011280) (lf 15503581351) (lf 15503581351)) (node (lf 62127843434513) (lf 981880382721572910) (lf 62127843434513) (lf 62127843434513)) (node (lf 16577896691) (lf 1004411580500721714) (lf 16577896691) (lf 16577896691))) (node (node (lf 86321394720901) (lf 864770297587589136) (lf 990889780730806320) (lf 86321394720901)) (node (lf 62125695672337) (lf 927827290380009496) (lf 62125695672337) (lf 62125695672337)) (node (lf 68725718605853) (lf 16912449622) (lf 68725718605853) (lf 68725718605853)) (node (lf 68727329366109) (lf 1004423677276291154) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 12013723795) (lf 1597484) (lf 8707800059272789360708) (lf 12013723795)) (node (lf 12886417590) (lf 85769960390684) (lf 12886417590) (lf 12886417590)) (node (lf 16443580645) (lf 1098983321566609416) (lf 16443580645) (lf 16443580645)) (node (lf 3227913) (lf 747674506507878412) (lf 3227913) (lf 3227913))) (node (node (lf 10478164982626875817996) (lf 1597536) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 47834057990151) (lf 1080966172666970156) (lf 47834057990151) (lf 47834057990151)) (node (lf 13429788193594314408036) (lf 108864469516324) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3408183) (lf 801722100888240148) (lf 3408183) (lf 3408183)))) (node (node (node (lf 4764917767) (lf 3309933) (lf 1062977062656868388) (lf 4764917767)) (node (lf 25841543503883) (lf 7600878292670588829712) (lf 25841543503883) (lf 25841543503883)) (node (lf 12470512453668770955282) (lf 12214599734) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 8389566565) (lf 1004417078461595704) (lf 8389566565) (lf 8389566565))) (node (node (lf 11745239183) (lf 85764256006168) (lf 990899676335603760) (lf 11745239183)) (node (lf 1089973376620322978) (lf 138546786959384) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 1827035) (lf 113257751511118) (lf 1827035) (lf 1827035)) (node (lf 9445872513900345131228) (lf 8117197971152999383048) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 1237015) (lf 819750800632234030) (lf 1237015) (lf 1237015)) (node (lf 9224227823600260169882) (lf 837755300651417628) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 15638257863) (lf 891817738975625228) (lf 15638257863) (lf 15638257863)) (node (lf 3408153) (lf 765688905688498188) (lf 3408153) (lf 3408153))) (node (node (lf 270351) (lf 119859854639194) (lf 270351) (lf 270351)) (node (lf 1630345) (lf 1080977167783411756) (lf 1630345) (lf 1630345)) (node (lf 7584211023) (lf 1004400584578973734) (lf 7584211023) (lf 7584211023)) (node (lf 3522881) (lf 9002839851673342902292) (lf 3522881) (lf 3522881)))) (node (node (node (lf 9731907719) (lf 3506553) (lf 882798990016774186) (lf 9731907719)) (node (lf 59926403964941) (lf 864770299064221712) (lf 59926403964941) (lf 59926403964941)) (node (lf 2007237) (lf 12483231802) (lf 2007237) (lf 2007237)) (node (lf 66528440295481) (lf 1044957722250641476) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 44531361882121) (lf 13087014936) (lf 945870276460675120) (lf 44531361882121)) (node (lf 1387172460662915092) (lf 12885426200) (lf 1387172460662915092) (lf 1387172460662915092)) (node (lf 843811) (lf 122606687084582) (lf 843811) (lf 843811)) (node (lf 2023615) (lf 945830694041714696) (lf 2023615) (lf 2023615))) (node (node (lf 10330428900450345598996) (lf 100066497855542) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 1581247) (lf 981870487116922908) (lf 1581247) (lf 1581247)) (node (lf 1621361844068098148) (lf 81368088707092) (lf 1621361844068098148) (lf 1621361844068098148)) (node (lf 3522847) (lf 1098955282677366796) (lf 3522847) (lf 3522847))) (node (node (lf 1564815) (lf 783705503086870544) (lf 1564815) (lf 1564815)) (node (lf 12175256455500754599946) (lf 7084369475098456277038) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 62129856946257) (lf 860288695306485802) (lf 62129856946257) (lf 62129856946257)) (node (lf 3244363) (lf 891806189405683748) (lf 3244363) (lf 3244363)))))))
set_option maxRecDepth 524288 in
private def p33881 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1df40f447778efe07a23b4c77b03d11cde3bb81e8832f1da40cb40138e6e004a399c73300251cbe39780128e5b1cb400947298e52004a392c72500250d1e1bc834686970de41a5434d86f20d32247c4db091d124626d84908927136c249442389ba108a210c4dd08410ffe1cf83fe88070e7c20143fd873e0ff222fc3a108bd490e26b84ec89d3135c27444eb89ae13aa917c4df245d489e10c9226a2fb137c8be5215845e48528f6c21723d9470e38d91c28f2b16643ca51f3843e47ca8edc3a723b547761d391dca3c7193c8f151cd874e47328c8c39b2321463e118918ea3830de48e051cf874e473a8dac39d2369472e26f91caa3030e148c042a7870a0a9a156c385055910de270843684d708bc135426f845e09ba136c22f04d912be26f84ae88230e9c208440b874e102a204c3a708112bde1188af688631384218442f89c210ba21ac4e108690c7e1c1831e86470e0c191432587060c921afc38106bd0916116824484e308bc13842dd84620b72170c23105c1119e1d4846686430e0c19042e584620b9216fc23105bd0b8e11882e284e708bc13943cd874a0f32206c3a70819103e1d3840e896f137c25b44b389be12ca258c4df096112d626f84b4a4570e94915520d845e48328dec2312379490629f8666a47f02c408d523d82fe48ee41c876190f61d823bcc77903d148e602083b2a3f747ec1d952378a2a199a91ac7c5104720fc41147c190f61f02919c5ed0c4948c62e485cb0a4948be0d3917ca45b1c141518202a45701c42b583cca453039c071802c87670e6c1d9522789ae1c6c2765225870a037c8c05223841a21040de87758fc21dd290bc219242d13c626b84f0a44317a42f38524a43f0664016521d907221e643d8878a4371bb437a86dea4331c748df92130a49485e26b871b09da47141c75215874e16b4292479b8fa61e6a909c5690aca1c128dfc71d237d484642a874190661d02907c0d1053548362d680ad04e1482e384865b0d850aae1c282aaa41314b42bd52078bea17c429243af87360eba902c229011e09921dac27f0769480e1968b10a40314b41d9480384fe023c40151ff9986334425d8cc890070e7c2cc88030f290ec601e83b08f2b08a404d8264876b14cc2c8839b0452023c01e82650f2a0ed23f5c8330fd547f62a186d90ccd47ee3f6875b8fa61d6a8fcc5130a2a1aca8fbc53d0ac21a828fac5e106fa0ae40688298a3e7037c09051f18bc216ec30a51ef8e1e0e328f6c4d70e2e110427751eb87360ec629983b0a3d303fc54651e7874a13841e651e58136098a092cbd50b76333208fc12503de047a8a3d1e50a7214d48a351e5a09214c48255153a3ca44fc29b9152a3cb14c42999140a3c7051c233430986f60c228f0c73d0fc9470e1bb91c2a3bf00dc1d8406d874a01b407583cc85b300b40b782d906414776051840aa3b7067c0cd840aa3b3110421d8a86a3af1f543d1c8950f45475641b876d911a1db2350c6a30d4214928e9cb33097a2f4a8e8c21f01be048a065c5a50bf1031e06380170195473e051840c872f0dfc1cb443389c203ac21951cd8146103a8e5c6a908c212ca8e4c53d0b4217428e3c4d70432470c27791c58fba20f641f883ca38708641c851c18d3a06541a551bf8bce1c128dec64f028e0b828ddc0df2373087c08d51b7892a32da8cec507233a17128dac55900c20f1a8d9c233236301e48d7c7830e7b221439e46298bda18a28d6c6a70e0946ae38e86dea35321743c251a7903e22543ae51a58d7e17128d1c6dd0ba5468613a8232a33f141c8cec85b1106210a8cdc3b1233317148cbc7e710bb21cc42e5195838e080a3cac79511061f8a8c9c1b701751fee3fd88830f01464629b80410769187630e86190e09463e32686b105c5463610681e909da1ddc44a88348eb3218c3ac518b82ce19bc0c191898d16461e3b2883f10fd46162f58628a30707bc0f682ab0dfa0c8a8c0c5ed055545fe1bd81650ce20c2c34587bd112a21d28bec6a5096545ee8bd828305023b8a8bdced9050a3c128bbc0a10181171e1d391768b87171c27a85c28c5b45b40ae46278c4e1bbc31651798b1e17128bbc5ad015a10328bac4f90af145b609c813704051e2e8b6878a886717dc21942a9870a0aa28b9c4e10bee10da8afc23122bd1e4e27084328e731ce43c951718f221fde41987f68fdf220c3fd47278e4e1fba002c0050002154c11b516f8fde45b6441884e9037220c3ca47f18fe21ff2398c7311035001e003800110a315441e2472b8e5621423dbc7310f6d1fc639587f09007100439a87988f1b22143c642a5870a0a9239ac73510051e5e3c688850f2d45ae441878aa2d3154c2bd47539076175e43587528ba7175c28585d282df05c40b7802ca2cf137c07080dd005a118c25984b10b52103262bc6290a7a18aa582c7c9112a22221c7c377071d2bde09d82e080ff01fc042802c95df2bdc5828339065a2bba582caf718ae0cac5824af7866e0ca419a8af6a1173da47af828721153da6141828104ea3da28b2cf43204209fc7fb5163a0c6408c1428f54a2c30a1c1418f7ea26f183c3059136a2bf04ec32282e0a2bb14ac3418660a2b70c3419f4233844a08ca8acc335066e241a8abc06b00de080a76bd1571dae00c401a8f329daf455c772803b1dad455e0198039007e3b628aac2190719) (ReplayFast.packedGroup 6 0x1cdc07b817aa6174c2c0d182dca337466c667931519294c9e2a18666a64b015c11c52ef8bee4bba991c2a5264307f4192530ba37a4c2c16f531586c24c5298fc5ab04e14c5663f86b51996110498a85d317b216ec4329105185e4c76228931ba49603ac2fb920d07ae10da8cdd19b15214c660de81e302f54c5e0a882070379466e66786b5018e174c8cd9315857e2f62989c6930d89466e5b9919b17b14c4615c8614a61f060c3b287c4a61b0bbc791530b8c9a12ca984c2a504ce05ba983c2d524514c1620f880b901620ea981c2cb23814bf60b692fca60304ec16e52ffa45a1b0a97ec4db06f219d416592fb86124be63e38858a5ef034c0688c36a4f31c3493c52f5847a0aaa979d22905554bc61d483a709614bbe07582aaa5db19148fe52eb8cea0c22219c433241a492a974c02102b9496e92d81b8901f1ddc40752e7867a0e5c922c6ed0dde4b8a3bac18b0d2a1dd40df51ed8ec21da28c1c5bb057e110438691ed248a20ec3739182a5cb0de43e487370696057c1648320a5c308ec15382a50dfa4b82971c23b05564b860fe8322a49703ac92552df8e9a1fb23ccc26500ae1ccc3cc52dd8af64b6e39587e4a5b301cc11a856f04ad4b5e0448122a5ab48b492152d383ee048a968c7610fb20e42967c3cb0861497e10c925ea59b208441c52cb879610d2414c829106d4b263b987dca58f034c085475781a61d5a962c81f106a13c20ccc199033600b2961c4f12476061295cc5e101a220d441d87a30bae21a48fa92b902154b062e288618e9a218295fc58b0c494af62f2841e8c93192438252bb8bca0a6295cc27f0c294ade3958782a56b0fbc12b52b38b1648ca958c4c10e1a13ba957c18b0d2a0d32956c5a304d94a9e2f680df0c564a9c0914f6585023d92955c7210c554aa643887d6a54f092c8c052a584ba0d32951c8491042124a939c0cd03ca49ca950c0130ff20f1a94fc4f12476060a922c717248a47b294ec073253708d41295299854a0aac2f88270a52f01cc09152958f121fb2949c75309e11d3e3d1874ea5230e3492a8182a51f036421052538982494a946c6b1096d4a2e2c5862aa4ff022493f528981124742929c20d08820afc05a91ed24a620ec0f285d7021549762ef925ca50f3d347b282751eed4a1615a80d1071e1d5408542db8d560b6a448c0dd02450b6e0d082db06bd1dd636287751121471e2c591c6a507022408f52818b16189a93fc0e1024549f61438f64a4f7065434e834ca4f349142775277833e12d2932c1f70239495e8d485c4a4a708349324893a4ae1852432c6951126178412e88650f461f249298298a4eb06a435884b4a4e70d3412d82a8a4e3082c934526fa4ce49b63ee926b907a13c2934c719071d1d563aa87dc8f43037c154428d871e0a343d087daa4cf1c6c1c75265a3da498e8ea81bea4c3037c926525f8e360e3c8e284eea4bb034c20f486f8fbe21ba92dc76d0ebd49660a581d8a4af493c27852558eca1f72929c1e5069949462ea9232a49f20f4436524d8bda0aa2925c5f7055149262f2829a8ee3175c3b852478e621fa2922c6c5245b21c441b52198fba20f4913520f8fd61dea3cdc79b0ef94806423883480cb1cdc41a406380c6019410151f78e661dea8f8c1e910951d5e08586150eae21ba8f7c5eb086947962f58622a3bf034c08651c78bd618aa8dfc70d2367130492151a59db63c8413f8f08a3433dec889827f2111466e2dd80b51ef946362278626a30721a430a517f8bda0a9a8b3c1470c9e0b8a8aac4390162047a44fc22d2431227606d916691370e1491642d987060b6244cc4d72319225e1cd919a912b00d48d944ed8e2613b2449c70b23e1223629891a491170ddc8e34887866645fa442c03724011a8e35191be91070df4907487b845a47da439c37723dd21ae1cd91de90a316648f2483f83e2460a419c39d10a1203629791a087230ddc1c8429986fa0a62132c22904c9098e114826289df135c27743c3873a0f0a1e3c39d078d0c2e1bd830a8473089c11c4237844e08da14dc37d05350a5e1be829688030e7c200430786f60c1a182c37b06090d261bc834885a708ac16947e186ee45521c6c37707190e2e1bb838a87130ddc1c443ad87360eb222ec3a108b90f161ce83c488b30e8422c445b8742116a254c4d90951107e26e841e8eef1f843bb47df8fc21f7a3e8c7e10fa11f1e3f087c68ecf1f843b347578fc21d5a0f4c83f03d11dce41f87728fa720fc4064755907e1d523b2c83f0ec9004e3e980128f6b1f4c3da47898fa61e223a6c7d30e991d0e3e987428e6720cc399474b90661d2a434c86b10d1202e435880a8f5321ac3d447a190d61e823ddc87b0f75208643d88208b3722342cd4871911a222a414c88d10511f2e44687ca8f7322343dc4847912a211a39bc8950e6d209e44a8826903f225440f4807912a201a3e4c8950f911ef644a87bc90c7218c438482f90c620ba34fc8730d3d065e4398196905b21cc416481390e6204a3ffc8730ffd1ec643987b08e9321cc3a44811910a20423d7c8850f5d1dfe441877e8e4b220c392481591062052374c89b0dd1216644f86e8909b225c374484b913a1ba2424c8990dd1211e44986e88d3f221c34f459b90b2166a283c8490a0d2116423850690872114283477f9086141a3bec84d0a0d1dee425850683d3)) (q (ReplayFast.packedGroup 6 0x10c6948d311c3d346e3f183b29a073a940218d031a3609f494a4d0380860e0c1c28067048a144c6819294989b31343c342cf80860e6c694822b0b1e0b3c626877a9a534eec1c183850a96154412280671a5134c637d83810e060e0c1c28d030a2616bc122801f04d531363f583b2859f0e041c182cf059a3132681c381070a0a0c13e826d1bf1214e9dd87030de60e141bf8dbf1ba215443128daf0c0e15e4429885d1a06370c2c78c93185a0abc2e04d039d4a36a42c882790b8118de9dd838106fe18dc7368dbf1d2a010c1d987ed0f1208cc17682871b1e37846af463786ea340c6dd8cfd1ba234b431b8dc29a5b00dc2a88059073a08ac2c783b30fc61fb43f287270efe1d0c6964637806e33f42a88059073a08ac1ba8ea51b52164469888550ef615e42bd863d0c7618dc38885fd1096208c1d987e30fda1c9c3a183c726e201ea73ac7871a631fac4354d038aa201641ce93bb0e0607fc1ba80351d5a340c7408eb11a621e043c387831c021c9c3a0872b1d4a20cc03c8579086e03bc2fd843f08a239d2758c38106fe08cc1768d8b06d20a1c0e98d5a9d5b21ac01a855100b20e0c1bf87ed0fca1d0c3c4872b00f208cc2bc82e7057e0cfc70a4ea587020e1474ec5ad015a09ca70fc2330f06387c3958e8f8c0e15e269ac86b07060dfc3f687e50e861cac03d857b06720cfc7344d318aa20164115859104fa08cc3c087870f061c9c3bf87411a5b1cac41983c70c7a18ec31b807b0af215ec2ef93710e223176411884a852b16443bf41f998ba35dc9dd83e91a520f840ff8703086a11ac23c81f91a6234d49dc8d2d052a46da745c599080131d69e28c6298bb35dc9dd870303fe0f8421a8c5d03f24ee262ed3c307c20f9c6bb93bb070611ac23c81f918ea0a547478e8b092a2c2c6628c5d02ce4d8c3379394852b35dc9dd81ff0e0610d41c1837f052a323c5858cc1198a32b462e871504224d8c20a8c59a4d61f1214acd77277607fc381843518b20a5263ace9d1d4a01cc38181ff0de607c431581231c3e041c3078a8e98b31054756429589b60e041ba8383070a0dfc6458caf18ea31646128cb3160e084c38981950d3a19d40b6833126c61f143de87c103d21f54424829507213ab675884951d594f16197833319294f0e58483831aee4eec62d816506fe3234108838118ee07e465b8195070a309c38181ff06ea0f8421a8cbd19564f0c9b147f58e621fd28d7d1af04654f0e3e293c189ba03640f453bf84d637f29dec26d1bf907e637d81f908d611e425953bb87060e142b5c56b00e209129dcc383070a102420593b78a264ed600f8244a76716848e653b183a6030a9d7c0910f0e1d2c05d53ad8136166420153ab8f8a1d940bf53a987020e0c0a3864f05c94e9e1c0838527394e961c0838525594e8e29493a18c0e17026f0c1d306d1369632282de9aef35dc6d24ddd811e02ea44bc533112d35de6bb8ddd05ce37849cfc38306fe0cfa9cec0a104d50b46168877ea737154402c83c69beb15449044d7787020e0c16f93010c8a35dc17c8df4a7331b641b553978cea05b49ba9395a46a124a988c5e126214e4e1bc8695108d4e463de87d4a71f010c94ac3ad252a08ca9c6c22f045a0a9a324c64d0c910c1e33882cb065a0c1a362c6950d894e2e7ed9389a2660be481a53878cc6199490352bd81b24af29c2c7310a0d4e0e37686fd0c494e06337816709254bfe25d86930e1a083497f92b0a60b085c069930509e14dfe02b803700f647841d7537d8cde059c389821302fe1d743b08765103e20e443f849309e21a2c1dd84390ade0fca9bdc1a90d6212ca9bcc0db01ba00b23aac75507214dde33c8324a58f085c21e92c6a6eb19d40b6830aa6e70d8494c52af84ba4aba9b8c1670cde12429b7c7c10f994db63e5884ca6d712ec6624775898216ec3ba536989e24d8c9b3c7c710814d961f68258a4c708340c684bd24c6490a9a5c33326954d8e19981650ce20c2a9b0d361050e0a1480f53619ef60a0c7a8535fa6be3dbc1418f46a6bf0a1c1429010a6bb3e2c1409038a6b7417c88982811f3504960928cc8a6b319bc9a7887f107a208c27881dd09214d5e25d84c116714d562dd86c6a6a71a4c93c53518426060a9a7c66f0d0d4d360b2816717554d2e0b29344828b05140a08202a0bb0a1482e53499626130455e51f3a3760fbc8f9534782ca059c62d53458e264a7e109929ea687005400f80c8a6830844387833507194b2e07485eb25954cce38b85bb0d2612ec3624ce1a666332c67091c7887632ca670d1c7199d2a7654e8cef155a10f46704a9d953a110421f8cde953b2aa421d8a9ca67f17dc0758434a67b09ec6d743d387aa0f4c12952eb82da4baa93dc25d24f54cee1ea83d304b14ce60e6916ca66f05cc101526784ba1a740ca9267069a1f2c3eb533581424a9a96ed2dd07654cce8e38439265a4cbe10d927ea54f168c13751c788721c748e3932f06ce086c38e8439254e0d9463f8ccb196630bc64a8bd90432179406c825d055e499c8eb8298a6630864933532f8e3a10e46658a91087a471c659532d9522332c2208ccea657034c104843d0ea74ac43a9810aa65305b433a81e90f8a0c22949c2172526043298ac0450181019626b816700ca13c207bc18b06f2082407b81b901e603f43b4876102f503de3b7876b0ec2) (ReplayFast.packedGroup 6 0x185a9b6c69d26da4c0a9f9c83d0f7a0c2c0ee84f08d874aa436151afa35e01f23abc7ed0e861d5c69253f1827a119a9f6c2ed1aa935866b08d6a9beb0ea48f14d61a7da14b41d987e3102a35846a28df51ae20be46a44dd18af2374403c4df589be13848fe847b0a36190c3228d691ace35549d484950812358a6b0d3ed0a5a0ecc3f2872b1bea1fb42418d710d021e2427085b11a9208cc9f893f31a221d5c6b0922b07ae352c6b285530af2183c6a847578fca1cac3f687430fc61c9c2a88ea5276e01642bc80790bbe0afc1078756a7e314b41d987e50e561fb43a193f11a224fce1ef83ef1ac235946df8d50a7e31384692937f27df35849158d4aa7db010c6a453eb89be13848b4c5a1081137d629684e11bea358491591691a954fa65ea84bb17a54f9e38686c6a7cb08b412853e3889610d29f0d21d0d0d46b638e91aca7bf4b6c2bc526583d649929eec061046d4bee33892fa9d5b02447564ee99dd20bbc1788ee49dd33ba417c8ef4a7b7140422f53d98b464f329ebc30d05554f561a7920ca7a70d3c9e8c30d05b9467e22e800b078d17068cf85c0a79f1e0411953cd869e09c29e5c5a30ba94f262d185d0a78f14bc11953c58b4210329e1c5ad081d4efe2948e95256e08ca046c08d0e49170630285c0a77b154c02b8236a7770d3c17153b98122163c20053b78aa201641e24d158aa234523fac45f0fea20ca923c59104fe4812727c553264937f62a8857a8f1b350c11947298f1a1ca26c5c30d05c11e3e3d8878e9b0b00940644d539aa60b9c9cf8d569af7491c1d94d438f1a1e0a42fc85f1a06350c42f8d8b1a0635ec4298d849b4335cc3434d9d90ea1a2a6c2cda11b0935ee9d38d9d0a76010c1d987ed0f1237f46bd827d277137f617693b71bf9362e42f8d031c720bb46c54e4b804a03126a1cd5305da350a6c2cd8505f2393a6d0c2ef05da36826cecd9d05da392a9d4c13527514ee629d804304654ede13e93b18a764e3a9d4c63d08bd3b469d38e009bab16842ea4dd1857208da6d9c7150d0e36a61c88d738fbe220242fcd031b6636ec6a3838106fe0dac1b481d303ae35cc42f8dd10db236a242fc0410df61bcc2d885330dbe0ecc3f5885e9b530bc46ea485f90be0e041bf93a706d636a435a86d91ba214cc2c885c504f236ba02dc2270126016c0094e69892a117a6f0c38106fe37826b7c7390fd9340e6818d4727520e041c1930105be19141c0837f06d2075c2444d29a2d608da681c2c91a0614ec29c8d289a0745e47688d031cd246a46b74e699da245e468182f91a85340e681939f05f239a29ccc01f01894e5600c9295804a030a734c38107060bcc7344d0387020e0c16f8d810a36340c6bd926b808609d494a4e699b4a39a2933c0571a4546a61c083831b4945e61c083832601340e1c083851a053b46164838107064c046948ecd85f2362a758c287046522362c8888c9d5b12542014ea58aa201642bc8079087e0f1274cd1a90b81345602c8d149d2b154430285789cdb02ec25f91789b7f15446bbc60f0af1345620a83c498430abc9334a9b85620aec61047f18aa215e23cdc62b0242183c0818a9a859f1fc420041f99aee07e4167879b1a2a36fc73684831ba939b61738d3b0906393a70ac1d3019136fe3cd8dbf05e60b9c69d8d849b7f35cc1748d3b1b6534563cd824b2776385474a853705ea36fc68a8d73006e05e47368d249c2b1e6c70a8e9585ea36ea70ac383070a1584122801f00a2005412585371c2a348c07793b105ea36bc07e8d469c2b0bd468a4d23806e0ecc8f080788f3709247298383070a092470a824b1a4636dc0218561048a014429d8e9504661e6c3c34e9584ea391c6ff479b8e8201e408383ed1cb91e562cc879b0f2939d601b87ed0fca1d0c395807b06664822736c7430fda0eca732c5130ba9391e1c08383070a38f613693b704d50b3e0fc82cf1c7a14bc2968dba9c7b39f429d8dcc859f07e41678d769c3f1f043b44dc38e061bcc1ba45cd8a2617322bbc72b0aed363e28d85cc9abf059c9a78d3fa30e05fa69ac5fb0af134b62d091ce86eb0fbc31542cf86ea0b3a692c05900f5347e2e68c4d8a36199a1bac38106fe34ec1ba8d1f27323a121bacd3b07060dfc1ba8db3189a0cfc6db4c4d87020dfc17593991ba90dd61c0837f06ea3134173939900864eec74c8ed11cd215441238d3f00b234d2626cd3b1c9e214e1c0837f27310dd60218d3b05de391c7098c4d101a4e946fe42cf859e34ec68f83751b9a0bbc72343759a764eec6928dbf1ba236cc319885306ea3452692cd3b27760bbc0218e3d1c96357c11982831c25347e6dd8cfd85de38e21bac03719fa1544115839b06ea34b46e18ea51b5216443bf87e323d5214e38186f3070a0dfc12386251b5e36dc3038683188e329c04482b515590b3e167885327760e041c28d251a5234ec6d98e4b0086347c2898d5f046609f49de4d5f8aa21e0c39585790c0e384a68fc04307020e0c1c28245003e019c68f8e75046609f49df4d3b87020e0c1c28d3185be0b7428a8021048934a61c083831d0a369471c4d2587020e0c71e8da51d31214e1c083831da2369472342cf859e39f44298dcc9a070284139485380863b347158283252918de04780b8859f18dc42982cf1a4a091c1738e52859f0b3c69d824705ce3992167c2cf1a06))) (q (q (ReplayFast.packedGroup 6 0x366c020847b1d8e0ebc3f188150fde11b4760812d00b606bc7538495082a117c28083fc835f466473f80030906366c020847b1d8e0ebc02d87e510221f8c40a87ed03662c7c0b3846d1d8204b41cd8d0d09aa502c7068229082e06bc27d83c1077a117c009849901261ddc109820f088906be20b91991cfe137c9d98ecf0a66502c706859104521c0421c86f10c46000c2368ec1163e120c6cd804108f63b1c1d7805b09161fa441787e30366059c096839b0ca6343426a84e1248e1dfc31c84190aaa131466b8207035e035c3bb455589aa137c27084e3108e21d43428ced0876336a20cc4df09c210642ff4417a33239fc26f93b31d9e14cca058e0d0b2208a438084390de2188c001846d1d822c7c2418d9b008211ec76383af00b6122c3f288110fd220bc3f18815025a0e6c68684d509c2105c923877f0c7215542718ed310b217fe2ff8cd88aab135426f84c319d21af42ff8858882f122c27d8555077a117c24b885909c61824221405b8fda1f8c0d98b1f02ce000c23d8ec708da3b042708e93245637c41138417092a491c753867300b62094249441789c23a4c9158df1044e1fa441787e3102a1fbc3f681b3163e059c8cc8e7f0006120c6cd804108f63b1c2368ec1025a0e6c68684d508be140431c863509262094411805b1d4e0ff420180d7082e0264425877709c6081c262405b89c248ac6f8822703662c7c0b391991cfe000c2418d9b008211b4760812d0736343426a940b1c1a0f7c02d8d3902ee015c3bb80970025491e58f800308f63b1c2368ec1233239fc1cd84df092a1154753940b2766383476785910a661dfa58fc4df09c2491c58f54158d0a504e43c8848a48f000c23d8ec708da3b0426f91b6a33311fc001473f8e7e01e2769c41909c621626e7c7170e1a16fa591c0610ab20f12001c0031cfe373c23c8ec708d63b041f08eb509be13848ee8ea7092a137c2708b231959373e0018e7f07d2000c73f8d3908f23b1c6b5820103e607ec2408d9b03b206dc1f08eb5023a03fc510472f8e621cba591c41507a23a4a413c11d01fe2a1a07ac7ff2771000e76980f50082366c2378ec10c6200f46b580030a6e137c270847d1d8e0eb43f188151646117a07aced301ea0be46e740958426490c41c88350ec2209c39b81830952025407880b699d7084c3899243157f487434540f599d6366c7698abf01ea196c23e8ec7092a46647534ceb9da62afc31880f50a6e0ecc3f488630cc233ac24a86bf248e3a9a55fced309be2afa07aced309be03d455fcec10752478c724846f157d4fe6410876881eb3b4c29b83b30fc62054318845f025a366c07a847d1d8d33ae763847d1b3503d60d98ed30a6e0ecc3f486310fc6205422c845f025a366c0998127001e059c41787ed0e9a343426a8ceb00e6011c9fc815d030206b43ae84c7098a1aec109929f0e6e074c6b580f5016d33ae29b83b30fc62054318845f025a366c099800f036611640b387e90fda1d3468684d509be13849fc94130cb633ac66d8213098205fc5c1875d03a61cdc6b580d3016d504e41788630a6e0eac261937d0cc101a603491e6a82310546564e658a12399254bc0ff082a2a5a716ce2d1b9d223613f888ca81f137c270840b0812009428d8466a81b1d2c3c38232a817137c27080ad0b5a1042a00c64505c5491e9f58ecea3f71b6c2694e63891a122c20e841b23e12afe1788d9a8367137c0d98abf0d6a134c0d6847d08f211a423d8d9b1cfe3b0476980410a6e04b48fd8156957f2c340d98b1309a22af410684df1616063455f8e631d9e12e436d8ed308fa11e42758d9b1cfe20d441b804123d61f243b682f10fc606fc72491c110362be4923834f1c19398e38086f10872188c7318b0d27ff10ec5874e6389c22c1a06bc0d501ae1c9258ac8790d152afe58986dd036706cca004759869e0daa0d9cdcf27fe366c01f81b3035a0d9455f86d91d9e0bb429a8e490c8a0b8c09381570eb21fa458a4b23892a2c7e8ee8ea6962b11fc1d98e7e957f4ffc55f8d9a83674ffc6cd81b3157f0be476941b3a7fe366c01f82251cc60c9c7638b091a1a135426f84e10ca61b6476782ed0a6a392458b8ec1074204b4a068e93091a11fc73f83b30fc61fb43ad8157036606bc55f8b1f162a2c8c1df87130d1a1c9443f80d503d12afe9ff8d9b05da392458b8ec11d8e2afca054b1789be37d255fcec7157e4ffc6cd82ed1c921b647678535007e089458484df074e478c760812d08aa2c5c749940d88fe13849158df11cfe0f7c9bf8d38962f0e8426f84e1077e0ef423f8e7f07661f8c3bf87250b1a022c2084abf89c22afc25e8b16a7ff120c9ff540b892a3a9a9ffd3ff1b9e3b4ca058d6b0092057409d82ef1c91502e9ff8dcf1d8e502ca0684bd1c5a2b62a06c4df1c5a2b5aa05ce2d156550261a78368a80f12f45855405864a0cfa9ffcdcf27fe392417784831da54ffe0e98d6b06ca04ec17186451b9e3b4c29c84811cfe4e3c716c2811c59398e9ff8ed327f2398aa00cec728022c34a01c4bb1625500626f8b0aa7ff398c6e782f327fb120c6cd519989be13848ee84090b8e102c9f58d6b0b1a144c706801f1d9e479c13f8e93073a14cc8cc83b0a577036495d53fb89be32dc25d8cbea7f30bd46e753f79512138465c843d19551d2621d8caa8e7f1d2439f53f5a49e) (ReplayFast.packedGroup 6 0x60a097c46f07be3a343938ea11066040620a83ef1d5d004e237801301fa389a06ac57b00f619f43408c5d26e1004e007803d0a5a0ecc3f6874d08461f943958d0909aa02dc0d892091a4619f4340805523e1003e29680530b35002e28084f919b6105c261803d000614b426a84e107661f8c3f688150e9a1adc6838eab078634bc00993a908b2117c007800b025e04cc0d785e301aa37a49158101084611242cdc0f11a451126407841e884700f40da80fb016d040621c83f281ab1f8c8b5803d1c9e08dc6e78e7501b24ca2009cd07007a14b41d987e50e561f8c8b5872709f2135427086990932004c9db8e89245637a402b8e4f046e4dfc2bd8d230af219c42f081650d0203c407d91f08027126434c8d07007a14b41d987e510221f8c3f685030736135406a84231972115c00980d7011e0402009c4e108ae335c0098e8900ae48ac6f441018bc6341c26a8ccb0cfa1a04425884d0fa607a42cd841f020218142244423902a1404097845d02ce2c3206ac5e309321a6401e852d07661fa443187ed0e9a1f8c40a87270a0212ec330867d0d02211c42588350fa603542118801091a340206ac1df01aa1cd427848018fa607a4272841e8787105c35b8eab1a0e336c261803d000614b41d987e910c61f8c40a87270a06140427c839b09aa01cc400869909320f7c74483c30bc6340422b848b091a035c70184bb0cc21a0442583ef03d2139474f4e0389aa2c3466586830d0206043b3c76710b1340628084f9233d335e22b83bf0e491cd601e84bd0e690f0e1ef8e8900e6341c26a84e107860f14246805d07de3a7c6578b0709ca47b40be4801807a14b41d987ed0e9a1f8c40a84df09c2117c0078127195a011c26f83ef1d3e057466081ad0e6b10f405b46b799b6105c261803d000614b41d987e3102a1fbc28084f9012212541ff845908be002c35b87351a820f7c1f78e9b082a3af239ac7e50e561fb43a1803d0a5a48242bc8dcf00f61c4435dc3391abd1ade280841719b6130c01e80030a5a0ecc3f18815092a117c22c816b024e1fbc04883ff0fca1cac3f4882f10c61fb43a684f90d6e1aec90486830e63137c660937d16151aee04884df00e6011c35d867d0d0633045859345030210543ae881f09251aee33086bb02ba06b405d80b7098a0a04374c43d01a64a4a35bc41719b6130c01e80030a5a0ecc3f184950fde02441ff86b707be0fbc6e084151b8d1ade20b8cdb098600f4001852d07661f8c40a87e50e5613e42bd80030d0219f42808cfb19ae345a261c46f000639cc7438e790a5618c424a86b70dd2207400884c31b79004624a839f1d5a200439a87310ef6004422f481d89c2154c2a888179bca48ac73746e99ce6137c27083df07de39bca088e76898713546808593000619f434085950dd221a42c784f900761254318852b0122349c66b881d102e20643c4872b0ffe20b4119857907fe196c14084c30876185266bc59309aa16544258823107a125404884df09c2116422f800b02d604cc24983bb07e610e46e784f11cc6335a6e7c1b501f61cfc05b46b79d0e11bc73c80031a0213546e78e3b027636f411286b70b1a1664701870104020bd472a834f05ba4f5c13646b7892a18c4295839f1d5a200439a88630e621dec330845908be15342a785510d6e1aec0b592a29b9f0bbc6de472f873e17fc09a872e9b37127424d91f09a1b13846fb922b1d35342e26f93f099b7336c2378ebe99b7105c75180031d96336c2408e7b0a560ecc3f2872b0fc61c9c5f88d0b09aa137c2708d0d0d06366c1f783df1d663a4420a8b07195632b465783c502ce084c0bf84a300ba47b26cdc41700063b2c66d8481016239ec29583b30fca1cac5f8820103e6138469b85791b360f5c759811d23b247a26cdc003082e3b2c2958bf11cf60ecc3f2872b1a6e3a441f980591ad7138469185791a7303bc68dc5fb08a134360018bf10a5615ea674c45107e5336e01e84811cf52fc627085530aa22c7e6f7922b1d211af63f78d1a8d0b168c2e74609a49e1852282cdc70502388a20bc0b1000607cc0fd84831b32364c0ec84171b3e182434284731b1a14b401e83b30a0a1f8a342cd99016207cc0fd81d91b2e125426f8bed26ae1b645f846098906182231acd7d04ee360a304cd750502360a2ffc4952751141636c88150fde0dc42368d97092a3ab49d485991b0e0d3c6be44178122000c294858f0a0a365c2398d8d007a0ecc3f187ed0fce1fbc3a6885d0806155420b45058b1e000c75687ef10b614142aac2871ae914162c7852909ef4e846c144458c8a106609d82e2882f0244736405b8a861b649e5400380b635ac716800308f61064222841700b607cc0fd84df03b22ce2222c4830005106600193fd00b635ac00181b708f63b1a20bd1991cfe016c6b5803d000611b423d84831d823b1c6cd8495036e3a9ca0593eb1c1a3b3c0d9c27f1bba4b7c8f5405b800611ec763846d1d820ff4753849500b63ad41fe8ea703660f5c74943fd89be13848ee41b3800611b476091991cfe120c6cd804108f63b1c1d787e3102a04b422f850507361fb458f81af077e004c045863909ee14049d48e490366343426a809b013238341fe93d91d9d0ff63f3885d0fd220bc1e084c50986081c35e8e628783084c6e78e62835f137c2708cac80b7466473f80030906)) (q (ReplayFast.packedGroup 6 0x1cea2f1c4230276178c273c04909cd178e211800b1ac212046ae459b8a3614342ea459381424f3206ac4e101a9140e09d84e783a60572261c0a104dd11662418422888b1d0c3fc4423800635d42228d9f08b2108a246c30d05bd1166297847f1b1a010c1d987e50e561fb43c4854309ce35f44068d828847368c21184df001635142228d9f2766364c1cf80031aea14bc1128101091a363402184c30a160ecc3f184590efd130e6ba80431b46108c29783b309be4ecc6c9839f0a5e089408087e30fca1dfc395859909ce35f2246c3e11b46108c26f800b1a8a11146cf93b31b260e7c0018d750a5e08940808d95091a36342a284c310861cac6c184f78a5e35da273c52f0202168c69a85d0898711146cf87010de2163431585d0891b108c26f93b31b260e7c29782250202010c1d987e30efe163422cc5991afa028413882ef069e361a222c00b1a8a137c270848d1aea089426184591b46108c00181010a5e0e7c3bd87eb088a36541f08d8d098b010c1d94445898604046d18423073e211442e86050b7e111435f8d8d08f23662261c58f0b22364ca058d7c88b335d4001845908fe3632246d1dd1b251166297804307661fb43c4823308af0a0c6c144458ef61fac1d6442389be18c43198d971bea361a20bc6071aa110066a6940b1ac50a56114852905290f0e170835e876b0cd41d8c17f24aa0e320dacb171c4d02ee75484951d85002e00593eb0016502c00183c30a5202ec0808d7d045216440da846908f611e46cb8da31b1a0e8421141b58176002ca058d7d0786000c6cc859104fe040429481b51b4611b423f8d971b1a0e841d887e710ba13da0dac59104fe08a420086bf1b1a11ac6cb83a1082d02ee1e181b50016000ca058dab08fa372c05d84811b7902ee2c8827f011e14a41cd803d0802375c2378dc907620ed43f187ed0fce0d0440a874d10ba111405d85c51b6a12fc9d44455a5b64822224ce0524563762211c631241e0ec220bc631233910061cd888d232e0ec21e1cdd3036b002c00183c3080206d46cf841d082e503c761441d89c2154c2a8812e882f1074a0583c50a5e089426f84e1082e1634204441da8160f1401d852f279d106e012815c882f0e8440d877f240a18f431883411c9a111476a41b588021644047800b28160f0c1e281b50076000c297822509be1384a07840b0812389c00f851323ce38742a883a109be13845e98bcf17a2115c1df845523ed1006005940b036a37ea1e2c28704f6383a1e1d3eb001506d600593eb000605ac3c1872b0a5e002c0da81011d1e367a0dac00302d61e1442e82810a5e137c270940f0816102400f858d0a26479c9d087870fd61e2401d852f044a3b0c74b83b307421544741877d090e18c476a41af827605720b5c03b0a5e0a04119400f882a2c8a005c00b08fa003a0b4c4e100b2015c097ce97245637ca08ec5a304e103562a98551012b369c9158dc080bf086438d92190721003e0058d93001e017c6ca84151b2a02c4001870104021bc40f984e10f36360a02fc05f1b1a00f4001852d07661f9439587e910c61fb43a68091020212e426f84e108f611a46d18d970c6202542ba86610bf61ad422884d301de06b405b40959b1a00f429683b30fda1d343f1872701220e7c0808cf909aa1a0c34083ef1a2601649db83c7083a12343988cd7094612844dc88f11132025202fc3e11b2a10546ca805f07d2344a02fc0b1040207cc2708073104d003e6c8800f07a23632007c0031b2200f429684e1245635e408083b30fca1cac1ef8d1300ae348c6b580ff1b29002e058800303e607ec26a84e1082e002c6cc8d9319f207646d1839f012214ac0078d8d007a0ecc3f187ed0fca45ac3f787430e9a1cac080805f0806140c2c9859501aa364491583df1af2344c02b84230e4a482403d823902d219f434186810ece05fa06acda31b323634295803d07661f8c3f78091016207cc0fd81d900be100c2ca85930a060ffc0808727073e105420e8d95023a03541e3805907de344a06ac52b007a0ecc3f183bf01aa1c9208ec453091103560b581010a5600f41d987e50e561fa44178cf909aa137c6cb83a923c6361c09880d50cde482206ac491104a20843bb8849036a139c262405f820214ac01e83b30fd2218c3f18727073e33e426a84df092a126c6cb83a923c6361c115863301aa19f4340877f0b260fdc4258823023a123c248805f078904762708cd5097a2dda080c4e10aa615446bc922b1b2103563198661097612fc5c3405d96e612f4665400f88d6365c24a83e11b2a02c410081f309be13841e883e91b22344c08e8a968017120466d8417000611bc261839b0a5a00f4005800f1d423aac31883b30fc6004c3bf82251b89004e27085530aa237a49158e88801f00f4001852d073611bc26a84e1012201746848ec50026221400787e30fda1f94393916b0fde1d0c3a6872b08061004211849b01aa3a349158ded0aa6015c727823726fe15ec2bc86710bc205943408d9a81ab154402c841b01aa0f1a02ec03d0d7a3ab2009c0030a5a11bc69983df07663a343f187ef02021002005ccdb082e130c01e80030a5a11bc26a84df09c213e4280800b1a123a8476280910b2616541d987e30fd2218c0098d3307be3a34097805d00be0fbc7578415195a32bc583849d0976139439b915d0eba) (q (ReplayFast.packedGroup 6 0x1c2c30a46b7857a49c234cc0d3087e177c2104681814209c2330c6ef0dee1b7a301c18d0a95170654a843b153d15d610681bc8a9708340df4503857a0b0451f45018e264d3a27fc1f303f613440ec44fd9d56502c70844a18e26084c962937089170be41788db488b3137c25e8cb6889304b4734441d89be190c233415790f21a1a067c56f08b211fc06781571d06150c6de86d905da38ec14ac6450ccd055e067847f1b7a055c73b801307de349c20e8e1a82af15bc22c80cf08fe36f4034803f277e0a0c70d40cf8ade11642248295019e14b40098041025a0ecc3f687e50eb61cac179857b09160ce40ab448b89be06b48fd8d49036e372a22dc34f06411126067852d0892010c22d8d5907661fb43c4816b1c2d116e2248043019e14b4006856f0906108c1d987ed0f120bb422d848b1d62091c69092ed1a79122e1238d1088b71124021852d00d215bc241842307661fb43c480130fca1cac2bc82330fc60a540968225019e0e7402c8d230e4a0afc0598d508893033c6a48db900d2004c296856f001600e41d987e50e5615ec2bc87110fda1d0c3f188150e4e0a540968653001a135467d82471a2e01649db8d25078e348c2ef817502ee122c9a780d310ea22043bb8847094a18e422f4295819e14b4236856f1ace002c01c83b30fda1e2414a8dc887834d3c40f8874852b05ac71340cf80d2033c14a80410a5a0ecc3f2872b08da004c1e084491a660fbc6e484f71d5d112629683b30fca1cac3f687430fc61c9c00980591d4a35ac75743c188da389a14ac56f08b1033e2b78459019e010429683b30fca1cac05880130af217ec0808069002614b402083b30fca1cac2bd85790e221fb43c4800d1ba608cc17987571cce091c69e41018a8647f436c8d8e819f15bc2418423008201a429683b30fca1cac3f4882f0162004c23d80cf0af214b43038db11c520ff4710938f092a16ec26340cf8b6215bc38086f10c4a010429683b30fca1cac3f6874302a2040430286071c460fbc06741018026137c2ba8b25164203563899262819f349468e400d8ade003400584231a96369c02484831bee0bbc2818dde801b11246f280cf0a5a0ecc3f2872b0026116c6f7800d1be61b7469a85d2801b04046f6806908923794067852d07661f8c40a80d508b637bc23d8df70c62117c14a8de90942128c22e87e710ba1c9c67f839d0026163c3bf800d1066163c26a89b9078223c214ac069073a004ca0593eb1bb20a546f9445b80d211246f280cf0a5a0ecc3f6874d0fc620543f781011bda035467f84df09c2116c6f4940b08164fac8ee8dd9011637cc6a5827f2325116e26a84df09c2125422d8cc108be32b4280863908062c2c662809904261c4c7314499892a4f6c756444987c204046f6847f1bee18c429584791bde01a41ce801309be13846f584491bd2502c1fe8dd91a9608a420493eb0b1a37cc13f85c08893137c2708415092a32b2080c4df0752478c6ef846d05e237da06ac4df025a04ac6f68df51bbd033e0218da6812b375c1768e5080d301a4049c4e1012901a60498d0d019e01a435b80130ade107406a82ef05f2178c080441d806a14bc7478283025f215c3c493c681ab138409740938ade024c22c40cf89c238749158dda8127024c1768100812701a435b80d50d7a0e84297801309c2191423f80cf110a1f9439591fd012648ac70e8e8f1d2d024e32291fd0a5e004c6ed8df31d1e4adc04940d581aa11b468640d589be0ea48f182ef0201033e27088168127379c03486b7006a14bc9e38eb104fa19846ec80a1069e09c417185130042479a034c3df0ade379c06780691b82024c2118243048e457c34c82e70201024e1ef8de701263702067c3df1b82379c68680690a2a15bc0678dc105f23432067c42305de0bd40808699061a2bda034c0691b82035434c80691bce15bc04982f5083a108a009c56f0a96154c2a880130d6e01a4067842301aa1a643be841d8906343206ac0690e69033e2a9855100261adc6f380d501270bcc1238698802715442a9856f01263434009800b0846198406a804905de140c08040138aa2154c0498d0d0ef6207401b87670a9e13cc27d84d505e20ecc3f187ed102a1d6c3a18101162e1af4009812d0ff1004e2a98551012634341788101162e1af43bd881d006e13cc1d987e3102a13ec0a6845f02ee15442a9877b103a024c686814d019e1d9c0ba84d50a9e13ec01b84f307661f8c40a82f102022c5c35e845d092620943bb88210fca1cac2a684a3094a004c42493eb0d021074301857e8203138439840cf806e13cc1d987e309fa13fc0298725019e348a049c5510aa61dec40e80370ece153c27984fb09fa13fc26a84e10906040423d846d07662fc435e87e3025a205422e845f092a1264009940b0f3605dc0ba8493104a1ddc0298725012611223cdc5530aa211b435e847b17e213ec2418101025a1dec40e803709e60ecc3f1881508be126422e87ed0e861d6c3b3854f09aa1e6c0ab47f988ba117c0ab818d0f3701f403d820900aa014c9fc84928efb0bd406a477b8ef615442a9877d08fe34323bec2f901a91dee2b7848108451d9e2708d05245633fa39ac2471bcd16fe3f3885d0b7d1cc671f922b1bbd1af62708ded24563a3235bc4e11a5648ac68c469989c239649158de28cc313849f7463da2d6) (ReplayFast.packedGroup 6 0x4a404c869302a2054c03a81970e594b0e0d4819f06e14ae650882b115d54ac61a882e2a5474a8c0fe9308a5471c0c38086fd04064c1c1925299a5262d5294acca3055e310a949c21325252a6e1588c4718122bac94a8c4294a72a6c54182af14a54a5610b92938ce2059438984f110724a163b087c110f22a540bf82f10d0d49c639d807898372d147268c1aa4c70b2c54a525597622fe4927c165248e4d445f952478ce21d743b287bd10fe0c241658bbf06c62fec91ec7090cb61a1a90cc4d10dbd4846389821309e146d6122801500de48e4407514f846a2f2c193850b0a121bdc2ec8adb067e456c11d85f9173e218c52080e1229e464e08f8123098607ac10d835f06d1453e21c9192885310a45eb5053908a3fc619c920e885310a42c48ff0a0a3453c5d9832917993fc67118e8d87de09626b0ce1d1d6a08ec44bc32b066a2e92214c8970b1210a2401c2f11fe11e560838a368853388c1f78e2307260e1c285850904a610a40778e0d089a17e46bb828f053e0b0c3d6881b0f2a181c804885120a11e566b090528853094c19e8e2307260c9c286850b0a4e142474691b50bf2091490484130852109400a801f1fae09bc06287950c0e40ac80490511ea20b2c4014795a0be40b480590530ae208ac16682cb0f2946d67318e22a0af071c0604e3f809238fa741c50b0a123a0a781c797046d1fde3c887f723691e3e11b878f0585388e711860b2421388e82f860f20b1225e2c492190a1614240448253247a417c781860b20ae11342fc829f04764024711859107c21ad482f9047006e225a91ed2190112094c28585090c0e183c82c844d0bf23b3e11d833e9c4714341b98e231d9d48e604f81c7019148662c48e1d0bee4864305860708a2415a90cce1d0bee417c307845120b148463039056a41f27f415c8ac8a4132e4415c8a30a40b2b3c15b8ac88a97062c2a551e1a3c22f328fdcbc323e30adc5cb51e9a6c64e441c651e7979a0adc1978ba104762eca8f1c3311595478615b8ba0a35b0f84091519f820e348a8cec0331df146661aa80a92531465e1aa8270962b0e3458a87d8a3272fcc8aec2111ce5453e196833717493f5e381870105c20b7c1a8813f04053f56045840c9fa719c45d54ed581420a92769c1ef039e45dc1524ecf84363832763c21b16753b060a88ebfa47a13c275acacf058227f2758c36305c53ab60bf81e303713a9e10c84391ce53a862a985789d2f08647394e95866e2f0a749c21d018d3a3e381870103a618b2746c8450bee3842706ce0d1d1307f408d4e83a3a2048c07085f89cff037c6f681230d020d3c0f694049cf3489c73ad1c50fc139ce38d926d0fc139be90880789cdb473c8a74e69843e0e5a733c0591a45398e2fb84509cb32f3472ac2c11485388e14f86f70e021bbc37e836b06e606740e78e23113539465cd8b2b1c9b05449be484594860ae45d0469f88a239422cac5950d3e2112708c38714862b745d98be11c9a059426e836706c62cfc7088bc09ca33e6407e8f2c9c9b2ff48cd8a429c9311340914e3f83a64a540ae4e2d858228da711cd7d06bd387670e82b9056e28d270ecb95058228ba70dc1d7018d385e0a284669c23054407b4e0f81c2046a706c50b0a121c0c6c7811b101e037c2fc4dfb9bf628da702c6710d15380e33892f89bf70b045e14df7887a2f7a6f9d1e110d537c690e84f09bdf1844345887910cd37b606f82a49bd720ec43486109bd30cdc19a8b269bcf32a432d8ca69bcb0ad45cf4de39bbe329c1578c469bbf0af41598c229bb70a7c2fc4dd981be086c0914dd1814203126e7c3ef04a51cbe048872e9b6311342fc4d8f83d607dc08d4d5d889a35726bec13f05c135e602280c49aef10948e740058aa615e4427885522d61fac00283b29ad74f7c1d94d61851e0a7c428900a9abb0a3c2fc4d598436046a6a9c8750d0d354602b87e30fda1f948b587430e5637426a6c29f04d922760fb889c8e5f08ac3974795873e1e526a5c4db265134d610992c280cb084c03240e781ce4bd2699c2bf25710b6629082d890c708544314d039a06354a697c4bb26a534ae21e93049a4f4d849ad4d258e164d52690c215250922162ad88848ff308343fc4603897a180a68ec03b1d61346629692389a230e048d64d0d807a0eca684c5291d2934161be93c089db135c2764d018e26221a262c53b09892d8e13f8b6284831c841cb417182e2090267fc035278d33ee2f593e299f308349584851845221423f0c71b0fc1336e22592ca801b00346f84cd7846208bc64cc36b06e631760ce835e97e3006c00e922096ef14b44354b63811e16441314a978ab615743824a958ce20c2247dc0a1013a0aa247cc4ef10161082478c19f0965226637e86f70ca24882445c1f503da0762442c59d0a7a1492120c2410645218e15a838923ae220a421c21b01ba080a417c819208d209e2a98236904b209417682f9223d20967f482ef1fa9207640e82ef05da3f9240ecfd305f2447240cc81922420be47eb481985de0bb47f548178c920b8a407c4e101c2080a400c21102fd1fe625e92428fd323e447d85248f37082c10a821113f51df624a85ff098e20b440c477b841e084c55447678ece12f45b3843b16c51d9e64c843b19411d6e16582fc8e9b18ac12985e904891cd62f785248e631c6c44546bd8b76))))) (q (q (q (ReplayFast.packedGroup 6 0xa042c48f8d1a4d429e0818a369fab08cc3c0916b1faa429c1f79150a14f4be41f790789fab0fbc8a54f959f363e3630783ef1f313b8e1198d1d00863e32694cd290f013b866fd8f6914a60a7c2c482529dab08cc68e80351dc135865b1885104c63f547ca480d806a00ec77147af978a0b0451c42c5800a14342858d61101a0b1402287af050609d476a84c3018e03141b081d3004a0b8c77447af858a01cc37780c7043a0e5c56d8327067a4952162c589070e1434293850904b2094c193833d046a429c122828f053e0a8c162828304ea0e4c71f8fd71dd10b1656d8a4117622fe4162820f26c605943d787c50f061d941198035007e05ea406c0051ac2143c4068083243e203404180450dde1c0c38080c7018a0874012809d072e080c795c33d02e53b563778045018e031410e8ed5048e0e5a406c5890a120964129833d214e09142fb880d050609d42288f2aa14f1c0c3808015003e01ac03780c1043a4652406c28f0bee2032851cac926962e72795c253053e42b430790b29ac300146b0828304ea294c2fb90a31e56011406280a107de44fa795d0a31ac2294c2fb800504ea0a0c2c4852704a60a7c859913f1e561f941eb872b0fe2429a89fd19b2159428e6b082bf1cdb0af453d4d619cda2f5c1f78e1d008a16240628ed5048e35847a94f2da27e183c8a14e6d800a39b45eb4f2b87c213148514e6d8b12387414785f704a6203614f84511cda1e5440690ac8f2b183c3ca8f309cdb142c293860b0c0e3cac855803504661e0440d8851239e4532406c50b1e5a454401a880d0f02206c4288e6ca43f011404f921f26291e36021878ca79f15649ee53cd8fa610829e0c1d70cc14ea65d282c114614ac60a192b0a6ff39d427750978fbe1f8231bc03b281a18da774cfbb05da425a3fdcee91dde0bb47924403a58612d20e1c7fb080507060e081db03854d9e01f8232a63308241bd816502f61d743b187610f7a1cdc2eb88390616042437181b109dd06169b384ee830306140ee8180a45b08242608cf91d2620e441b80fd0ec21db498c51d583c606f2897c8890d8134962608cf9245a3492749c4c119f247540e14429a45601b415240058dde10a4002912f26fe0e5c0f68e93020a4ea49d9c50b0a121bf4033829f1a9a116e22d8244a6534ca415f91369d271bbc74953a98b120942984d309057a0afc9c8832d14b54dfe897808908520014897858907de4dfa9d0ced327230af415f8a84a6ff294c128829f26fe08ec7119136a6ff40e49bec2791ff54d6e8b58826a6ab1c549485353988e0ac45565329a6520ce41968a00a65329a41958a12a6134c2415d832914cd4c26653832d18a93a4e1cb8e691d254c1e50c815113fd44de89b8339065a2bd289bcc7106562c9a897c0050b120962529ca53057a0afc1598a4a9ea744dc8988607225d3d0602492389943328c5b380d5194104167a08f52800b04141f8810501120012948c21125214c1664982af18594be60308826a0af413c7d382f1204d001608283ef00093fd662482b1155d04a60948aac93d3027c82b4005820a091c21485271c4627a469383e9000a0ac454749e9820a27a404382471fea142c28485f907be4be407280c4a5f310c497ac0a301893fd628592f51fea0a9297ac68125970d848bb49e98852041471182470a4e294c14789e92596349a769caad0576329a4f4c10507d204142148e2314a6021c1238ed30a1e152433289e8a5db4bb4824419b833606941b852ed850a3d22826cf4b050a4132965c3e900093fd607180c49e7f0d8498a40059fea0a147a480051e7d3fd682480051fe94b1682c82851e9904162c48104a36b0af41598c16a01716ec64b4a9b898239e2082c1050852142c2848253236a11342fc8253053e03bc1f083d7258a149c8058a9aa36b142c28486f7023e46d42fc8cdd89860384091821b043e07ac66e51b58dee037c14f91d1024607ac10d8cdca01709e47fe8e671ffd33761b4915b06bd2a6e29383e107ae4bb2405d1b51c191d5e0d4835e820b041421441579f56181c7d64105864e337421c875707da094c0828aad20160cf45088a6725262a9a082ccdd07da094c3ab8439064e402c19e8a9b19ba10e43ab83ed07c21524129900b057617dc14f92c5020a0cf432983270bb24b2c0ab8b2515ea1c4c338880a82af19940ab52cb8cca04a2805cecf14a51d5e66e8439064e0af415f82b307c20fb41eb87571496295419e8a5113fe4a4c523475784a6149c14f92c5201602c471f92cb20be41248268fad0c1a00dc3ab8d18a5db4124733904ca017349c3038f53a01609dc7a952cb8c0e09e48044cdd8b123374284833d04a64b2c1228071076e0fca965c5f7076e48ac1f94ed581c63b523c5c78b0af14b167828ef184f23bc27a0c28504f23d02951cee91e0d337666e8a530bee1624129829f233646628f4c715042247a28cdca8f193b0aec64e843d1945466682c8279200533961088b1499bb162471149e9832e0cfc951836a93cb196c4054157841e055c4f289e919ba33946368cf102ce19bc1bd809882af1c4c94984f118d631cc41c866f0cb6055a405d3e109e11cb615d8ca3193a329c10b80d3087a1c4c210880b09e1065e0fb9199054904a68cd8cf48133196c38480d309ba083c343887f10ea1d943e981e92726211c0bf8183083e) (ReplayFast.packedGroup 6 0x1c6c9bf4ec7994e2c0c6518eb78e263932747c1651ca305446ae4e4d84264da26f7c71709e137961098afe9bbf20647d5481d903a415a6aec20724b605fa66ecfbd04ea3eba61dc7111bdd0f2e1e580050a7a03ca60dcbc9159e084c5678bc9174a2f145e6871708764da25f6c2051d8e2fb45fb84bf10e64aa498943cb87962b8e5298e1d14821e366f28bca8797142c28485f901c200142a2853d04b2094c19383cb00a21134091821b0f1a4a5457182af188e2d347268c3a95c7329c64f8e4d16cd1e3615982bd1bbe306c60f43cb889a0c9c070812304360f2c56d8bf3167a2fa47268bf887970c9c3c683f3079609148f08ae3159e0adc6ae4ae395c60adc7284ae3966239345e3405180a20acc15e8ae281e73a3c129405196060abc57540058a2200140288275050603cc28680890b12094c66e80df053e08ec7b48eb7043e3f5c5b18ee89d6f144407980890b12094c66e8e8f84760cfc12c4cdd8a2203cc044858904a6096428585090dee17e42268cdd023d37ee9b980c89bd739bc3f84d61a2da05ca5b1c0491d1d202e28585090bf2087c19e8703048e202a02ac7171bd613c2028c05115b61444079808900a21624129825900aa0e1c044914e80ab1444079808900a22fe42c48259064e2f2c02a833d16c5357611d8ac880a3144407980890b12149c00280ef00a237ec75b8d5d1ac22b621edc687269e3f4a028cd5d04220adc28880f30112162412c832704a608d40288eb71ac22fd45ce823b07b62eba6b0c0890b1209641938e9680a31444002803501e603bc29382330f0e1d0403c805900a6357438c82b70112162412982350bb201445fa8b9d0bee08ec5ee8baf26c6221c3e2860f279901462888005006a03cc077852704661e1c3a0807900b2014c0288d5d04221c64044858904a608d412c85090bb2358412285f71d7210ec5e74eb989e220e441a87c1100e10847968be09ac30e1c044850b0a121bdc6b04d5d8a2203cc04480050b12357456c852701de37ec75b80890b12096475c832704a608d438b8acf043e3a0c56e8acb07c219c42a486530d0e21fc9f988749d730cf45674dfb806a46ba3d8c5270a1200d411987870f0a1d043d880790586014414782449abb144407980890b12015475b8d5d1bf53ade305860f1e6137ee28880f3000a02242c4825304b201546fd8327046a2fd45d7871126c619c43e287bd0eca21d40c082f90d0d357628880f3000a02242c4825304b237ec19380ef0a16149c28487171a6a4a7c01f816504662e943c2821f0f623a0c6ae82c29bf7022428585090dee0cf46b0c23b061a17e4070844d23250156288800501e602242c48259064e094c077850b0a4e142437b803504661e1c3c287410f6201e4161805100a60154147837d0bf20914070844d067a0c3408f81231792130c10281eb0436135c1af8b31176e05440c58d43a3da05fa5b1d24f176121460a18202901b183c8c445978b2e481456e823b23c51e5621d934a8f1b2f2415b8b9c8b2f0cec8f342c5806a33fc02c91b081e7001437782c50b12165c7b4878d01e609449d9829f03da0e5c52940f385060a0407985891a4e3da43c680870a16149c28487030e02091c7ae85530af2213c8b58795051e0ac42fc8a5304da09bc95c839306c203943168a2902a23cea3cac28105064f3c1ef8f928f1b142c284825304b20a7c529826f067a4ed234fc7130306461c343467f909e45ac9e74597800a0b140798bd687b74d8c0b2930e81e7142c6fd80f305063da414082b3057e162469385970c1e0f6c14f8d4d13fe0d841b18a1914ae2944103857b82a23a4a1edc5891b9d03ce3778dfb0b1203cc2fb83db0cfe09441cb81ed276615ec1f786070c16149c7cb90ab1a3a1e0440d8b630c1b0ae451b457b8bee3e541f78527007608cc3c1872b214e3d4c8a88ff10af61544306467f8bee0f6c03984130b12149c123833d2412211434f867f0c16181c83b8f971a3a1e0439387ef16464ee48a4842b22991a7e21c90a3057227f49a58a3e8cff149c2cb803b04661e0439390a7082641e4591860d87be452a2cbcf9b0c1e3e621edc5890a1209641298327067a08d41229209108a0f2c38883b70ce215241f9865308721a1c43f8875107a1ef4185936303ba13c456c40f38b12142c29385090bf20a3c34f80f30c16181c1ed829f0b2e34743c0881b16c61144855459788a23e5a1edc5270b2e00ec68e87810f0e45ac3f5860d07b60f949c79073279e44e2306c52720ee4f3c8a483d5076644f22cbc5271f2e3d6c1ed83e51f223b8c6a193ce81e71a7c28585090bf20a3c2c486ef1bf60e1c29385d90f1a09441cb829f040a3e5401d82330f021e143c1881b0f621cac161810301e611448a88f531d723adc856860d011e214413184f90b2e15ec33f884b107a1f4c278841f17b91e361478589070e149c123878d007608cc3c287b10586040c3ca83db1fa91e5629382330f0e1fac3c0916b051e454483c92f922960f54786478d8a4e3e6c7ae860f1f320f6c1f28f931f1e1e3497c469f8a1614242fc828f0b1237ec1c3852704a60a7c34f86071daa1e043c2881b0f623b847b385911ac11a7e28585090bf20a3c1c38527101a1e5411987850f621a7c1614f2da6c62ea2786c52707663cb2770c28f053e0b0c5b180fd1e1937ee7708dfb0506)) (q (ReplayFast.packedGroup 6 0xe5c193836706c217ac2ec88e197ee1c245ee8bbd175e137446fc6950596059497d480b8d2e2f6234dc7c9060a0a441a44697a5262e9a33ecb3317aa2f642b8c3390e2630ea0bac151041e3a4c07e817482fb00142f68b9682eb054467c84c1107220dc3b0876d02fa078c2ba410988d212da03ec2070e12130496a93e6800b05d458780050a8614f408486ef02ea1514286850b0a4e313c6928e69043e022419e82531c1a3a0c11a880b053e0a8c5b18d770872174c7eb836706c61b745888711057e1bdc2ec88190ff615c433e8ac311c22adc46f8ab909ae0dec338863b060e2b043e084b5109248e434d8697005e1dfc39d807c8cfb337433e8ddf15e62bec244830708a61f1458d88231f2705b42484cdd99ba055403e87430fda0ecc82582752149377e10684f110721f04578830715f1349662782bf02ea281a627c17515a1165632d8d2482eb05d40028ddf0b2a14f46278bd71c232a3c1588c2c989f3d744228f5306564a4c796860f00e64a6c68045958b2a3324002810902ea377c2fb8595070e44dc6278c7102ca3844094c3670251384654e8aad09ae37f65c5815101ee48b4644cc8906c633d2627ca8f0b6238441b08367189e041c21e8c6919c6059483b9350989f1c4c109929309e2313c6398dfd106d38465ef8cb1887a32c25efc713252630ec5aa494d80e6094a2cac5f7129a16524a8c5d906c20d9c5398aab0d2a4e4c32d912e929b25440ba894c8b2b17dc4a88109000a377c0ba85b10bb22fd45d78bdd0e2219c426e859506c20d9c5de8f9117ee1a549c9912e8b2b28fc10785f70b62149c2ca495182121bbc4a88397064e001429e8ddf02ea16c438b8e11057e2f7c3078a9d0876297c796929d110d2f7e002810917be377c0ba800502121bbc2d889511c220afc1cb832704263e4a52cc4511049015610987170bb24a4c02a84f106c20d9c41b8a5914d637f64388dfc9c231c5c1cb83271c220f2c5d1c213252613c4518883710e230ec596836106ce2e8c5da8dfd8cb61a543604c3b842613c441b876d02a23afc69a81e301fa06e24a8c0050212377c0ba85b10a4e081410e8dfd0b2a253615f8a8c8c770dec9b645958bb22fd45d78951129a2f7451f8b3b02a2034c21f84dd0ce205941bd83390e2205fc61d80990eba15c43de88070e6e211c54a841f0686063431d85949bfb042410e8205000a377c0ba85b11bfa0afc99491d91f271c5c2ec805514563e4c5344445a44613ba02ac7172526286c52f84f100aa054441a88371d7e34d4403876d03ce078c0b38421037200c42224dfd82ea37f41e5c441079537f626b8109043a001429e8ddf02ea40a412c825100e637f411a8bb314862cfc5f0832b01a6054498c5029872604227c9c1651d81377e0ba8109000a14f43778ddf067a0964128839703da08749d98f93205242769a98bf8a0530ce45eb80c71fe13f567ea8bf29bfb0ce403985430e260fbc6fe4f93908a3d4c38880730a8a14f42a1852706720fbc6fe860f224e427493590369bfb4e2469a4ddf800a14f4084833d105f08ec12847b1a01a09dc7aa43cb887628e20bac1750dde042410f8e6901de0e1c002853d0a861434293833d0112094c7068e8310160a8c5b1828f1fae0b1c3da885710321fc485541758dde042410f8e6901de0e1c00285450a7a150c2d8850d0bb20cf404482531c1a3a0c405829f05462d8c2e9828f1fae0d9c36e87fb087208d429383d7103a01643d881750796377c6fe88550e8201e401a80371f490f2e02c815302a201e45c3874300aa215c6fe417580b205d466e8d231fa20bbc7d2417580b2054c0a881751a4620bc222866f0912114c250849107962d4a3d8c2c30f621ecc3a08079006e054c7d248199032377c7c99060904b209482d8fa905e240a2855c3d71039111602c939b088a01e23fdc7fb2545429e0b38e50a0f3428c1588c0920f2304a851ca6714ea41e60b29262a0ef196c384875f0eca21c443f90738d821b94343505784ba0b2c32d90989fe33fc47a382751ec53fc614082771ff53f5655382b118853f4e51482b116993e6e5fc8bb1167a059492382071f293e5e13b8f489f2b05440bf4f9385e20be48154f918cb62fda422c8451f1b0acc15f8a549ebb48247adc2b3057e291a7a9cf53057e0ae45ce4f5394a20acc51f4f318fee4f3a796c1650e224d2c9a8860f1bd31d9443f8e0497bf0d9c2e943cba46a4d8a084c10907962f7c0448de91e1b284415d8b029bd32f7c1e5808914a617dc0848ed31e1a37a415d808900e63cb40b38a9e9e5b0aec553871523364a7a786c10919253ad619d832f18e1387610d880e97bf04241e58bcb0112290415a8b9f0112290456d8bf30bee2f7c21e893717f124ee8d38182926f0cec8ae4055842601520e0c76d0381165e5298e1c82130f2c002853d02123c349c882bf057a2a0452985f714fa01cc502843b14a60afc15e934b14b608ec1288327268a059c53f41098796001429e85b11e1a38742fb87af0212140c21d8eb50b2e4572084ceb51c3a17dc3d780730bb22f2472c8a3501a6085c2208717127624dc70e934b00aa37bc69593a90ae220d441d823b100e175c128869902120c9c04893451a6a059c0b0816302a64a82786c0890795165e193859704a13ba60b28a949dc7299c15d8c549dc3315474b8c6c9dab) (q (ReplayFast.packedGroup 6 0x135c1098b9b0cde059c2cb8f5d06f60ccc5f685f51092183c2208839110e3814517924310fe0a4c25c81e9030e127c406d1cb1479165e02986ef0bf6165c9078b9b02ce21143378f5304261c4419e8397043a2cac8298151183620340bf4b9b97360ae451d4a3980a6211438886ef0bf6165c90780051ea628e45f68f5d067a0e5c10e8b2b20a6306e1098c3b02a228ec0b38ebe97db0ccc9494a39887611045f68a388e6b17cc39a4bef85ae0c82595cb2b0572285a5f6c5f30bde22c25e2c9371795014e2f6805317ad2e8e00e802901912e6619a82c28d1b118447842c384220b0a2fac8790d1a194c9a7450380e6462a1d8c16504260cac76042c382a20ec2029c2c315b2001402982c317921c642818bf517ce2f2419d82110112037c2fb85f50be246244a9894f0bda1bdc37e8ba30246047c0f581ed175a2ebc8e78b990c864e1c25b812517d92eb611d83251bda0b5c3404ba397ea2f2419d821101120ddc2fb85f50be246244a9894f0bda17641f685d116622ebc5cc8643270e11ec19f8bf70cfa04949bd93e922692e663468b98966308ec12948978d0e1ebe32986508ceb21d433a42c38586014c3d785f708762b4a3d9c3291d2d1ebe5e18add1d2a3a5a33ac6530d0d0b0e38b80530bee19d444b82c30c1e10ec5e28be1175238143d6d09711010b0e33a8053112e1eb41098def107221e433a8053112e17dc14782c3112e4a4c9d447ad9d2e2f323c7cebf00ae20e4019887900f21a2c9ad873a858703bc8ae871705862e9460d87ad1e5a38148b593bc8ceb08ec029878f0cea022412746759cb23a5433a478f8476014c2f886fd064e19d4044878f087239fc08f478f864e1c5c3c7823b0112037c10d919902451e3e109878f02ce3afc0a88e9716611e3e74b8bc68ceb17dc72c87af08763a5c1098def107221e438b8bc702ce19bc9a2868b00e6193e2b78252894f08c41d4864f0a49077652192931461014e0298bd4837b087c06f91e30e061c046fd8197002a006499b40538bee47848f186ef070e0a3c2ec84d70e2e014c5f58add17c22ecc0b3821306f619d42788839106a20843e088470922124c22983bf077a06f4521878f1cd20c9c9ba41bd89ae1bdc2ec80d31a561cdc1fa84a7030e12dc5f740538e2e17dc8f091e30dde0e1c2f885f5051e00142ec81bd01de39a416183270f5a1ecc8b5874100a62b4c565919515aa0774329865b0d1a2b7c41c83671bde0834559405384264d3494f8ebf006601e4029805900ae3ae20dec7170bee47848f181bd09ae1bdc2ec8ad3159627f456a837b02da19c410b80d309e234ac41c883507ea208442387370922129c0c38453094712dc56b41bd8e2e17dc8f091e30dde084c278883910f22e8c1cb81eb043a46bc10984f1106e1db437b85d917522eac5188b2d094234ac22983f5096e2eb424a84a302a206f25d1d1e3064e4a4c38b821309e220e443c8bab0cde1a2c3038ba2a3c70cf4973883f847620fa8f0c43923c22f7421f9289147d478621c843b08824a2451c51af8666469e726934b25b238128ccc3ed04a537ee6f68089237602846fd519591ca239c292519392ae25642925189929e254c292468d8cea05b437b86fd10421f043465187866e39e26cec81f1b394546117822d1bd9453e10988e1107220843b0866f02ce124c9a2817f077e00cc03c46e387da4742346c49125d6114c16486508d131a343718688a29b12bc0d3840c916322c44578524a29719bc345514994860ad45d0417d82fa28fa625cc4b233144fe0768202a27b0ac41578a7a83bb1c4c338868710fe21d441e87d30f7a13c40ef81dd08424f3c18551398576305a897c7130cb613a4893c839106e21e443886870dca482a405c80b146d42ce96184b6a157029413750a59cd20cf43a6507782a22cfc9498b2ca0af334c9498c6498970a0c82b4c0d988a312c9498c0ca0e7059c9485057a15a09d482c47798f961de2814cae5055e2bfa3a6c089023e1d347b48015003e3f5e10d80c886931a541a44f69824603743a64e8390f221c403ec65b20e5001603e80050bd6113c2c28e830a8a3c3e0448e9387e648ac1294e83889e16143134e0d84ea3c3a082cf6902092e663ec838c80fb2e6403e80050bda28dc69fca7b055e2932692c33522b92e6603e80050bda2e6466ec2bb0562305a5ccc07d000a17b456744cf899e49da567cbc3056a2e5a55bcbc5056a2e62536cac9056a2b3a0becbc9056a2e7203ec0050b0e1434285817d156e10e431385b10a86172c5488a370bda1bbc03e8361043a09b41cb833d05be29345498a6d20ae297203eca8d140e2884549865b00f92ade0be8ab71521313e103815115f734fc3434ab782fa281c0be86ef156e08741cb833d15f52ade19c8ab702fa00142f6850b0dde1bf40638afb067a0e5c0f683211fe22c6e1a7826c95f72a3419c929314b92ade51b817d82fa0ac400285eb0bda2adc579cc2b087a309255bc17d056200142f68ae5156e05f415880050bda30aa560cc070596304255bc17d000a2adc15885ed185d2ade0be82b1000a17b456082b1156d2b062f686ef043a0e5c193833d2526300255bc571168d238638984f082fb00142f5817d17aa202e21e8bce8d371ef434d467d867223820becad102fa0df400286ef0cfa08741cb8327067a202c5fa86ef043a) (ReplayFast.packedGroup 6 0x2cdc46982bb134d2cde15e82bf11812cd64f982bf11ad2cbe59789cf11a625ec89a8900965f0afc46588b7114e2cb621d9292918b17b437e91e315a6481c46289a905762352462c2bd057e231256ac4b909112b4e117822d04624c8a567c7d90fc12ade105838c945f08b412748df8b16096244fc217087a13c23a6cacf146d187628a851b0bf1127e0a88207071a1f643ee87610ee6306a0eec1650ce22bea029cad117b2014c5ea417d8996472a029c1dd02fa3a5424f861d17863a5c02986ef0872162c3a6461d82fa2adc44f849f0bd2179c002861d0cc624f449f85248c3b13442f5821b000a1c0c37b87010dfa198430e861b127a2b4c044811f024602fc1298f0f061a0e8c44c922108ca4de224fc49f17ad227e3898ab703ba05f424f8e95113e0cfc5e188df0e2600143f08e790fb212e443c8ad30ca6198c3438671145d2b4e38186f70e021bf4330861d1593022412c48df967a2b245d8489f83ba3a5455b849f000a2f0c5eb83690fc21f644108e7915a624fc38186f70e021bf4910889f045e08c446f4ad38dee1bf433182d70ca2114c230937117ca12f459b4acd89721a32564c16505852ade0be849f000a2f5c2f38697889e1a5a0eecad103ba2f62536c70d02a2383a522c1fd024507765ea817d093e014c5eb81dd0dde10e42c590a48d2f175494041dd82fa077434b4a2f926224bc91046978dde39a41938696942f07f409048df97760c923c6c6530cc1128e96191ca83bb1bbc2cb817d893e014c0ee817d1162237c251878c92a70cec9a0865b1b41203610988e1243a2032251c05303ba22c402984a311bd1ebe22987ae91bf29b44fe48b1a2922f323c6ca41146a17ac40589368cfb17d479844a380a605f424f878d0bd62adc21e89371785077624f8053000a1bbc37e81dd17422fe44ab895914862b745fa80d10bd6488410b8be1087a19f41cb81ed043a2cfc4588bb315ba0cac25148b197c20df419082c905ae2f040c58beb02ce019468286e10f9e0d2a33ecbf50bb20c9c19e8bb309460d9c1b08bfd17821c3489344a395ba2ecc0b28bf5093e2fe42f58be1087a135c83b8b3f01ee2f041b1922d17f907760ee8a3f15b219f43778397043a2cec0f6849f17e617ac5ee84dd041e0ce40a888b1175e059433884a29163127c5f985eb17ba1374002894f12a6488437e832105ae2ef407b816717cd19f60298b9d06fa127c5f985eb15b2176419e88b106ce0d8433e48b1867a2ebc3388ad902ca0c9c24f8bf30bd62f7426e820f16760544251c0f7177a0d8c5fb8f910e122bea0eec1dd0945203638991a689471bbc1cb81ed03d60814389849f000a1bdc2ec86fd101a2b6c4fe88e511ce179c2f585e924422b4c21e8d2b09e2128c1fa8835065a1f2456583210592129c16b84b7159a470456b44a3893e2b6c2f58ad3087a014c56480d10bd2179c3778397043a2acc0f681eb040a1c4c26b80050dee176437e8d2b09e2237c1fa883515be0d8c566818b1d822b2c19092e5094e1a74251480d8dde0e5c10e81eb0e26127c002833917ae179c2f48a2f142e22c40a8880d1cb128be24f86ef072e08140f5821d17ae17a42f585e7067207b438980050dee176437e88df145e2fec1b18b35165e10f469588e125260fd441a8b2d0f920c8416484a7238212dc59c4a2f96822f8c21e8c3a91bf1c4c37b85d90d6a3ae459a843d1a5644bc1fa84b908064d5a406c4b9097a20320eec1dd06c20d9c19387130bb2237c56f8acd067a1a5456592fd15a9237e1b08367064e1c4c26b80530bb2291432d833d17563e6c2f58ba9145e28c4519837d11bd2ea61098107087a2ea40b286710d3d3e6e24f8a411762041c92741dd95a20c9c24f81dd167a285c2f5833d166a44d459641dd864e1c4c24f833d1f3617ac5fd880b03b92fee4058c3a948b0c9c24f8a4517f60cf42f58bb517c644d621e92929d731c2475c449f893e2b42760c2cb107220d43e087c9060e0a441a34eb9841a2e6a5ddc1f506bd222637b86ef09a21a6e33186de893f3b045ec849f00a617ec5dd86ef06c20d9c3888e69064e165c75c8b9d17ee3e445de8125175e1a5416581650d821a6c4444de984260594388929302a2183c6f4817ea24f1a5497e8bea9d731c44377849f043e0d9c73483271756022475c4bab842613c49498839176a21e432d850117553ae621c843b024603845e74e0f898239625ddc6ef093e087c73483271d72014c5dd8b9d16762ebc103816502a2449c1b18bbd03160b2c54a87c50ee61d9468281b902f62f7405880731c1d449e75c86ef093e39a45dd8b3b02a22ebc3388165040e1c441938f9115f5425e024815ca0a716742e74bbb8dde127c10f8e69064e449c84b86ef093e0d8c10987111cd20c9c0a890530ca6357c5dd818b226a2e9a829c6ef093e39a4193871102a2396425c85fb000a1bdc82951358e223cb41d88e8f00e6455284bd1270e22425c5da8f2d076201cc21c843b024603845f15127965a3cb49498073087210ec09180e11669425e10987111735414e42286de9d733ae47604f5d845a08c418f4f538b4e130a760c05323f53ae624f8e7f8dde165a72cc207248620e441b87610eda306e8ea817e97371304595c65b147b449c9214a39806a46c467f48458b3a17422cbc33d1cd1127e029920f0bb221143888f531472)))) (q (q (ReplayFast.packedGroup 6 0xb2c641430b8426014c37b8b8f0b7634bc5c1846121650c1e109857b20ad050602982bd08422bfc21083fb0e2e01543c785ed0be200143778e69064e02248e891bb087221140a0836706c61a046f6823515e219c41858ab9060e1f143de883d10ea13a434384b90f190c2e38b8dde828302248e891bb016210e43778e69064e1c5c578849b0ce202248e8843923761bbc10f8e69064e037c38186f70e021bf42e081c7037a080c11a823d02be05cc1858141027e1ef433a86508b834d248978ac6893719c438b81ad041a4d242778839106e1f0443c876d037e078c185823504a615bc702442187f61c5c02982bd00aa037c3c785ed0bee084c210849b0872183c21d8c5301120ccc702812310fe07ac10d883d248612e48e58766893710841fd8aef00a60af41fd842109351656266868c89370cfc4068c5080fb20dc438883910f201f207bc6ef06ce084c47088370eda39a419380f6884301541fd86ef1cd202248e880df043e46ec21c83270e2e1e3c29185210e061c0421080bd038e02fc9b98203046a08f4726802d027e04a462d4421a3a210e43778e69064e084c47088370eda1c5c94980f781ee2d421fdc0550f1e17c437e808907632cc41f680f88253084c470883910f21bdc37e84a10f5e4d3a07cc0df0246047c0f68bac81ef084c0a88ebf1a6a078c03981b9016246ea03ec5bb00f901562f685f700a61bbc07c805502523b4c54e839723c608745c58aad016a2c9c6388165042e3b4c26b932902a215ec07b8c888253015407c85ed0bee014c37b86ef0bb21c4c09483b114222bd458c82bb0ce22c0c1cb81eb043a2b1405a889f1a56035441c83f51642208425b84531f262c721d8c12900aa03e42f685f700a60ec47718333233620321dfc33304261c4c1a18ace8763084c094871300aa03e43c785ed00a61bbc1cb821d076228a41deca670666054424d81dc87631bbc1cb821d03d6084c38985ed0bee1bdc99483b1101a10f40818b7b01aa2e6c66c83bd19c50ec6634843d084104a602a878f0bda014c0948a110576478c5814129a3c60ce41df40558f1e17b42fb80530dee0afc02a9391153a478c1d8405580a60afc15e80f90f1e17dc37b86ef0bb204a402a8a05140228241cb843b03d608744fd86710e2e135c2ca8a1506c6280c31d8a0d077b118426584b280ab04a402982bf057a03e42fb805514fa296c21d81df8666203202ac12900a617b4994812900aa014a094c053057e0af409491e3140904a6029878f0bee17648f18339077903e626b85ed0bee014c193862f03be03e47698a9d155a31c459381651bfa0e1c09440f983be18bc193878f0bda17dc02980f91dc60fec38985ed0bee0a3c2ec82bb042e327476388e1107219f439640f983be17b407c8a8e8937299c0b2865b155e0d9c1b18a29214605449d5434382ca19c494240f983be18bc193878f0bda17dc07c8af516321c4c44f88390bea2c7207cc2170e260c9c26b85ed0bee176424d843d020e03e4634837b0ce2059434f93510cb61d7467187bd108e1cdc1b183090686320224dc3270bda4a4c210c21711c220e443c8bdf06ce31cc32d850118d5077e317878f0bda17dc02986f7057e077c9c88a9d0763284c53482130e2e0ec42788a2b106e0d9c1b08871156229dc2dd93330d8a2b3455141df8e2e014c15f82bd0c5e0c9c3c785f7051e17640ef8a0514b622fc53e88c3042605943ca843b11c24da475f8057107220d401987c10bea201c03c8a951e62108439d812b01ad077e38b8053057e18bc193878f0bee0154504843b140219c41bd85f714120c9c26b86f70bb2282c2fa88091072212427884e903be083425c841f13f60fd424d83670806283202ac717057e17b42fb80550c1e10ec2e08a5f02ce38146f4887514461ef41b08a95059629ba02ac2130e2e0afc2fb88e1252620e453088790cde1a2c30380548c5f17b402991e327421e3c8f183270bda17dc02985d9077a3c341dfc5ed00a617dc1df83fb9506466c74b43bf84261c4c2f685f700a6001415d8c9d11c215c441c8b6710f2327c9a78de7108a22221dec7130c5e0af415f8a05117e29f446182130876238441c8835104221e44038a7f0cde059c250914f09264d3c9a28ebf025a1cec1de83bf0cba00cc40a80d70efe1c9422f83fb083d1e3e2f68053000a1bbc45491510112481c3d688d5119a39a43c788d9057a0cc44be48d991de0ccc4b9478f8dde22a446a88cd1cd202243d6800522a2481c07785ed0bee0a3c029878f1385235600288a922a2271c90348cd864e22a404487ad000a45449038029003a037c07785ed0bee0a3c02988cd0f1e26a475381231fae047a3c7c713057a267447789730876084c470867102ca1e543c78e4c919b45449038029074600741d4808901be087c8dd8b6301920d9c0eb866709111eb600288a922a2481c2f680530476478c466824f23c608ec2f685f700a60c9c32787ac919b26b415e89f48f5b1c4c46689a913ae19bc3d6868a919b1c4c15e899d11de268421d8213118b23843378abe915317b42fb8053000a1bbc4628b2f240e235446688a9057e25f41998902915322e419988a8919b014c2f685f7119923564fa82bf11b12336466897d11aa240c89a89d0919b0afc45c88cd165a22a2597c22f045a0a940f78b35166e0e5c1938b2e966f) (ReplayFast.packedGroup 6 0x2e3432d859716aa4a6433881650686077421c86870d3e1e7c41c884910ea01cc92186b90f7a047c9b18ee901620a44176828a8937014c158837d0dde17645148aaf067208741b0839714ea0cf434a90791c06299a0abc14100fa001424d84a3035a1bbc1b88e69064e1c4c10986f702a22e6c72c84b9097a17042fa922102ae331a2fac22f04621d5c4f045c187524dec4f144a38dde39a4193871304262e6c668449b80a60ac403e849b0672014c1588005094513a637786fd067a0b5c1cb81ed0641128e389821302a22e6c72c88db11ba12e425e922109462a9224dc71304262abc19c8b9a82830154615814106ce01545a383390bea015403e814109d2014c00283630e261bdc0a88e59097212f42e0857b2442258c24d895e8beb015403e814109d2084c89b8c0902a205940bf875d0f7a0d8c54a82cb182513a600286ef09d239a41938c2d0e261bdc0a88e59097212f41fdc57b0b820fea2b8c5711f3d17061d483a7095e25a22bdc5eb0bce1bdc61491cb08c245322b8c2791f5913a661683390bd217ac2f380050dde1bf419e839703d607b419084a70e26054472c84b9097a45f45278c33087a15c21fdc9652441050602a807d028230b42f38307800a1a5a0a0c33900fa015400286f70bb205041fd84e90bd60c1c4b5896d188a2d2c61a8c0724421c241b084dd0ce21654608863b187d0c1e2f5857b060e295a2bdc71304261bdc2bd88b511662864523922106860d842ca87cd14924c0c527457b8bd615ec2e081650ce2084c32d9293020e1a7a2e0c5eb0dee257c4b08c03244210f42ca912f097630122bdcb43226a2d22274cc43169a312460484d704261c4c1b0837b0ce2304c34a8421868621221fdc14107f630ac2108eb914ad10862f58eb9060f30e421e8c0c82831bbc21083070282001437786fd12262444910833d072e07b45f7837088430fec0d68053000a1bbc37e833d072e3d740f6837106420d3c16b8bf1244200a40608ff087f7310c75c8c48860f2d340a0c21d067a0e5a03ec05300aa46d403e80550282014c15986ef1cd20d9c1938363060e2d3c60a859703161084605430780fa01540a086ef0b2e39a41938367043e014c159830716962d0c796929300e610e421d812301c22d22183c6ef0b2e0d8c734832700a60acc1838de918010c1e6088c071582062c1fd407d80aa014c159807d185d0c162d3826c80fb015402991b50dde050473483270e22014c159807d188a165c603867102ca196c34388750f7a0c245608361189e2d2a03ec6ef0282087c734832700a60acc61882130e2201f447084390876022409180e1184905060298129857e0acc526405580aa0c1207ccca305762a9a02ac05300aa03e415e8c9081f3015458681410252050402a80f90dde08741cb832706c20d9c2ec8cf3190e478c385869518de4bf467340f98dde13a473483270282014c02a8b8723c631bc2bd814109d201545c38151000a17b4829821f01be014c04483072376094c5b180f88af70d8c24d8c8689d3014c15f814100aa2aa224dc18b08430b2c1fdc15102ca081c0bf8e8f0ebe0a043dc82fa87630a0c1408f3a82830504182c0550bda33220c2cfaf05063fb20abc46126f505063888055000a1bdc38086ef0dfa050406f821f1cd20c9c0ab83671cfe02248dd80bf16c602f40eb81c71bf6226c11a823d18be4d8c3de88750ce2454406f87030dee1c0437e81850a4200b40a2813f112d0616903866707520e8c24441578dde050410f8e6922a2037c38880550bda17c42fb8053000a061404491bb16c621145d19207060a0d8c3408ded0492055c2ec815116b62d4c5bc867109ba198c31d866109962dfa182c005011217b44228125060a0c1e04486e2860b46ec2f891d11aee1c442fb80530dee17641298235053e055c0a88b8916a62de432d837b0ce24d8c26e87bf0f8221c442486c70d2612e42018b7e830b1bbc2cb814180a6478c15f80550bee05041b387111532299455584dd0ce216ec4a841418bda014c8f1932900aa1c4402982bf14ca289c103815102ca19c40bf81dd0eba196c3de8aab06120d8c1658a7281f30a7c0ab40f786660cec62a4055828201542f68b0e80ab050402a80df0f1e17b42f885f70dee1bf407b8185194e022407c8eb5060a048c08f81eb043602c45c587e10fba1dcc3018ced08c2473c25b43058e3639d4109843909e103e6044821301f210e419a8e72830b01540448184837b4d7c9ae418581ee050402a878f0bda17c437e8185087203e419f8259049e15bc11a8d0118c106162f68185226e0cfc4068ee0830b17c437e83b081ef03dc0a081298bda333a07bc055011201543c7814102520d8c38985f123a246ec21c86811bda08d472691e301ed04a604487130dde39a4193821f01be17b4381870123a246ec21c80b123c60c1c94c80bd038e4dcc1018235047a05cc726813f025231aa0a0c1411622014c15e8185028232520c2c055030a10e494441858dde01547348327043e0504109871701be1e3c2f685f100a6001473f808923762d8c42281bd06ce0d8c3408ded046a09240ab815116ae2d7c33181650596198418284b90309055e0ab830b850609d47dd41bd8be201543778e690f1e050473f808923a246ec6bb80b1064e084c38b830718c605941858361037a08d462c9375060a)) (q (ReplayFast.packedGroup 6 0x772346c77b0d1925ce38a89730721282e00d80270191282610c821111f915d60c684bd0ae9280e38c839094033dec3418f7e8c2b1c6430a4893a4da470a304c717112513ae30484ea93eb08644f2c71b24dd184e38c861293af1c64309886f24d118de13d8636891f19bc24749ad8ef608441058ac29353471c667496d92da21ca42cc71313c91f463898df10a011f1e1bc8671065a0b2c42c87c70fa2268654a81e30695267626586de92e735cc344496d9ae648f247cc2dd004a23e204cc3390cde059c04c496b887a2c1a11cc061047125a6900889e92cf1c248d948f985ba008447c48b38e2a22ca3e1c0d301a230d23d4c7a90f85258e12c831304a5258632d8709042a0cdc4398d73269d257e1088207143d254643a923c91c3085c470491386762b9a488c3ef0c4d07060e08836918b1c4c46248f981da2142477d395212d23761f8824e91b319c419887ac91ab110464948cd8e1a23e2461c83d113d22fe10381511d5922f610587ac8587054416181e30c751e5e1318797279d22e63078d00916b12bc0d5469b8dee1bbc34d48b38e123292428c7030e0204fc42848ad8642091c19248a98e2a0e3244bc4bd191d222683188499f5a0bc481648238c8a0b82406c7130e2a328a404c2ef1fb11ebe3378d9d26e11eb638a8b148f3f016444a47958e2a33923c7c3391d711dee10c877a8f1b328c8f48c6c8ef708341098aba8ed31c0c380862c8ecf0094171475f8e2e3962396c1ed1d111b1e03e82528d8b1ee43eb469fa2b226b419c88ee8d2f07b4522468d9602081c5b2467d82ce0b0a33acc93192210ec645465d8a66348a31dc20b156e4b240dc407d8e061bdc38086ef00f918be2d2840c813f027c04e820286a3050c1a882dc87f7383478243078b4e09ba0abc0a9040501f6909824480ab014c03e805502ae2b941598b0e82af015403e81572052014a145c44f2501055e37780550516087c0ab414183d64b4a03ec30700a60fec157807d19260c1c03e8141199d17d69a182448b83179c2ea4307860e014c1fd82af05160154377844f0b16429464a4307860e17041458367043617ac002844f0112162c08f812304a6096478780bf03ee07f4116915b07464de4910815908ca05222e0c28b060e0504002844f0bd61bdc37e80890b16047c12982591e1e2e8c116915b2442198c23586508af711ec23488988a9710e4091449b845e08c44d1875713050fee03e8055185a126c0a08055185e0c1c02a8c2b182e0cec10883fb09ae1c541bb80050bb2259c4b28b47244213442bd8365071a303c3ea869d108e19bc61343fb982e30ac38a833b040e0e343ee883d000a1bdc73c87f909720fea274c6530d110ef60f68a16860f179c183828b8516014c1de82b1140d108626092af0b821f3c14287730a950ef602a8ae505170ef402a84210282014c14584e88b834abc58286c489d301541de84210282126e02a8c2e8843126c0298a530842001437b84e9116a292c4598a572442294419d8a9b1cf2286425d8595149d13a689c8052877b015402983bd09d244e42748055149913a602983bd2279126e89e80528843108452a82bb1845108615882af15090ef603e805500a60d9c0a0909d0bd61dec1de8b4f14aa30dc05a815125ee13741b18c1506f2062c0dc876b0e6e059c61e43bd8282014c145c2b1152106c60a882070e12196c0ee41578b2e17020a0c05502821bbc10f85f50515050614585eb02ae014c0a082b100aa06c454c84dd01b20d9c02982b1144e081c1be833902a20d8c1828a7304ba062c1de833d14ca059416581e90f9e0d1a1dec0531f6e38fc7f841b18516055c1b3805302820ac41de8a2106720ac40d88a5c877b17a42f3836700a60ac400286ef0dfa0cf41cb81eb03da0c842538a2106721c4c37b81511cb212e425e84b315150a2e0ab836700a60504158807d00aa1bbc1de8e69064e0d8c1458b85190a165c12e818b18da0b2c774936f068d0a4e07080891c910a2e389821309ae0d8c3778e69064e0d9c2ec8e7f18c219c41a187cd1072490c25c81b116ba0974165863b1dd20d1c5c087c5030e208c8be845326e22df20d8c2130e260d0c41c924309721e7c0b2867109ae0df40a884e902fe194c3ae86610f7a16c49b18ee905220a4c177876903620a2a1decfd50e260d9c51482070dde1bf419c81511cb212e425e83bd15420cf41cb81eb03da0d8c8be91670641055e21080550282055c24d86ef043e17d673f85c18112162c2278f6889d30544103868715f621fc43b81e30ee61ee40dc828105fd126e02982b1151910860ab807d1991055e0ab814100fa0154002849b0bce17ac2f486970841128e32d87131479108638984d700a60ac400286f70dde176425184e9064e0cf42108a2d11b6237453c8a6b0a4a19c431d859515491086389821309ae0ac41be865b084228f4389821309ae12e425d85f50ce20d0c4248695117622f42e08a708beb22dc45c8a630b831a342924421943a286c34a8671084113a61cb821d06e1128e389821309ae0ac41be85d906c222ac51688ad1446149419c80d909d2286c3388165068620e4424876924861a4c0c384b92396289224dc71309ae014c1be86ef0bb2126c734832709460d842cb8cd10bb23184389821309ae19c41a188490d2a31f2251ce69064e1c4c10984d706fa) (q (ReplayFast.packedGroup 6 0xb251cc337066a2c420c0c18104224b42207c5a1081d28ce6818d469463358410140b7a5be02da507c22f14c624f24d0cb351639216e2968a3c855b08bc1564853a4421892394c729046d0b9629a8e9914f90b464298e811c320b4414282791da2356a168c2d11ca60e0c1bf905085a328c45078e1914720adc1c08385134209b428d838304d600941728e3910a63a049d38d5b050a4834738839f0b1a07e411387030de639f43128553274614a45d88bbf05a2216a518c3811c32214c74089a1274e356c5078a39056a0e14136851b070609ac01282e51c720a140ff81f1049a046c51982cb146128e61bf8e1910a63a044d093a71ab60a141c18ba507022edc1c2826d0a3609ac01282e51471283e70c88531d0226849d38d5b050a0e145cb49a190a63a0470c8e01134209e41c1838517220e045c98a0f14730b2c71c4a0f8df60e04379837f23520dac90c836890a736ec4298e851d9a0e041c1930119f926860fc82911c011e061088215141d1d063ec887910421d8419d8219158e1c4c9c08167229614049a8852b00b22b3a39fc5910b8900060008dca8c6f08a4047872487fb089c522405b81fa2a92000c637000614bc000805b1d66183c714405b8c6e000c1fe873f1cf6016c27083e508a234dc0778781147118de39f83e71cf50ff639f8e7b07fa14bc1f3800287fb17ec39f8e7b00b6000400183e31d660ff469b80350f0208cc3c3874100f2041c71443fd8e7e39ec2fd8b1f000318dc39f8e7b07fa3a8c02d80130af2213c42b87270f1208cc67f80011a6e0f547488833082a0f84759473f8a76016c9c746379ad218dc69b873f1cf6268423f82f91d952c7e1f5800293430fac005473f9ad200ec02d853b04661e1c3f58d0c8c6f35a401d805b1c5203f431b8ea3012202e43c0873e8c6f137c270940b1c1618dc29a91691d911e06270805700b22c7a02dc7811706016c4d08b839c1609d471449a19d960be46cc8e29050235a405080491c291e0676482831c5113d6387833710e61f6474187d684c7023c3c084f509e63c0c1314781846626843c084f91036098a4d0cd290465254619682cb0ce21a544d0895097031c8431249a18f7a1f244d04ac789b247145634b7ba44218aa0d3c1a716f52d6e0228b5a96ff1b642ea41b1867206c25bec6a90a4a101425a46418c82190c4784b63874e150c5b14b7b834600b25bcc1a925191aa635486ad0a492d9e070843496cb02ac2074b638b4214925afc5130ba11ff640887fc89b7137426d84d719a92d7626d84d719712d6e051802c96af04f4016418f8f1233fa04bc81b012e09940c7872496ab091428a82de96a737bc9668492969f086476a4b4b8a86347a5a4c3051d3a1e4a5a1c21f05252d0605693c2800b001462b47b18f620a0413a8f6a967f00647254b3d8036009c0624b3ba2ae091259cc51d0a1e175259acb3505f20bbc7e84b3786ae4c7a59acfa505e24092590c5ed23022c841534b2f8c920b7a325c50d0cf5191e32586470e092cb69e285c7164f038c1544b2181c609c258ecfe305da446a58cc2070412281a58ac33d0cf5204e40987e68c7f190431f8704960b082405a81be95cf1a9c1af47f582b2056c914463981b24922300c71b04320e443ec88790cde1a2c3ee883d09e2059c573833b0cde1c6c10c84d706ee10ec307860100be0e443ec87d50ec22084423880127024dc431c8497025a01643fa4ae786761c6c10c934526a2183c9684acf8fb21f74410883d2702227c3f8916f10652b362c592aa8eab08543aa810c958f0b0450144d98e2e1362561c713066e36a428044d9842e110427844a58676470a248c5e506fa13643ec87dd0faa20846828847094a1242560cf3305e23d12416c82d098d159e2b38704802318c40084abfa1a2435435f90d6855b08b4156438f842a0e3a55cc21512e52ab655682bb17f12ade5e69391194d173628485cc8d871c3c3619340955f1bdc375862495531bdc37585810c49224e10c8892954f12e42764587a5764af43e987aa8b0316042c386a0819f033c0014aa580b2181c2948dea95471c5c3868ca895433dec13d9088953b0864610486585662192531c10514c515962d385649537186c5234a2b8a7628aa50bc5b1142d22ce38988b292bf083c4af480d8e22203254cc3331dd12a162f2928e94ff169c6a64a7d8a6a34722cac6a90b29133e35284ce94f316946bb4a7789b2366a539c2871ff529c602e8cc494c74594437908b04f63df252fca5f14c63e6413d905894df2f3c5ea843b17ad29ae2d2840894d314f42e8482d905a1f9a532c44f023d298e52f90ac8c27184c50144eb8e2e13aa30ac615140529861f0804e8acb15946ed4a5f94be09f493e4a5f9e9a09fc8014a55a0723e2c13d909e90df459413e908a8c2721bc3094a51a4d218564378614949f026c7454a4ba45e4f12523c5451089291603091f6947b14dc8304a2d80ae01647f94a2b8a6614b482f4a298a5e14d429d9142944f00646c24a259e423bcc13e8f08860f441413e9082853f0a7c1834a2380b2015c8334a1f850e495a50ec03f1dd5286e29c86369433164413f808f258202e250bc533228d285602c805720e9284e96282831f320a049624a11a0320a1c7bb4a0da03e422413e9112935b41fc13e90128ef7405413e90808d1b26b434641dd8666) (ReplayFast.packedGroup 6 0x122425c922713e100a628782d313f2242c19c85210cce00ac1d183a907320cf44c082e10052122425c850713e21c4c27683431071030e7cf8fb505de3ef2014c0290a3a0e1c061826f12de0074015815d1246278c23e83a704ba0d844c843a7874e0ea428b869f0d86125433646c3a15e0bbc849469fa1520bbc847466da12a0bbc8584517874e0ea4802900108fa12548034507842627c21ccc0290a3a0e1c061826f003a0b4c4fc890b06720e6439082411cd20874060849f9fe224c21ccc0290a3a0e1c061826f12de143c4fb85cf05660d3683e901104fa435217fc21714890b4e47181bf11ce1c3c34f850f0a42199c169890726821f7441e82ff1256248c4f689df0976489a17fc02b074600741d481ad093e057456a42d385a60bfc91e88810fbe1f8447f42ff8a42143c28e85170cde1fa2169c65b0e1e0e641d183a9268208444a987d90faa13d4372866b0cda19c43b087bb0f9216dc50b86c3097212240a5880105fe0bf40f18161044a09f4283834d0f6e0b4a473c70f0a42143c28e851711ce464c48a895291c71484287851d0a2e238c49a88e72326243c3c79188926b238c014851d070e030c137850f003a17540648a62926341f4808827b1edd238e498850f043a248c2908667127e00a428e8387018609bc28785210a2e0e5c38387210b9e298c47188e72326252c10984bb06722caa498c50f005214741c380c304de1484333851706c224fc59c8a63232624d44a8833d126124fe1d183a903ae3082491c4cd1829245633789469207059c4ec48f5a0224ec486348f38bb210ba471c5210a1e00a428e8517231209bc53148c996f2134a011c02b004600a400e88f284cb024413d859904c921be021853b1af617fa3b5d18f095d098e01d8262896f37cc03d42398ab208e21d2c5b110dd06fe01580230052007447a40c3837e030c4cc8ba323e506fe06189990a42143c014851d07460ea41b381bf06c209c43339261186612220dfc0df005214749b9836104e21e843778e69048e075c8dd40c39332030c0df84b711c6247c1d2836712ba25644a8836112690e96287801d074a00a428e88c906ca09c422885d1018a1daa464c8c90972270c4df91831395238e46483a51206248c494843d11c62fb449549038e42143c28e821d06ce0d8461f8240896f06fc4cc84b701851dc60f78c388ed7297c4df91d9138512de25b91e306ce245225bd1e3122a24c428780290a3a075c1b082710baa298a0dfc999018612dc49f81bf0e42143c28e858b24a106fe46480b5035a00a400e80c109720e94287851d0b9e478c0df82bf1efa16ec4e541bf816a06b41d383a913a225f40df89dd16f20dc20dfc37b01a61374104818d037e1dac39b8165120512de4cc80c3035a00a400e80c1096e2c8428780290a3a0d8c13885d114c512de4648b21096e0c9c1d285210a1e147428b894312aa462421f91e31262464c9499194896f06b45908029003a030446483a5096d180e3b88602896f1c7c290850f0052147428b83a707520e5c0f583630dba1b3c25b827114c6250c4aa894b2312465421f8717031a05442224b2180521474590824103de0d8c138924c96431c7c28e83630dba2c8261ec2130945030e464899901860d9c61e83a307521484287866709123114619c50f005214741b081d304e230ca622c50f0a3a1c841b08c3f8baa2c8261ec21d0482148428780290a3a0e8c1d4836104e2199c24481d31867173c531893e964348cc1248b2081872664014801d018630ca61dd0bf22220bbc80e4c3984e20aa2619cc331872478c1c285210a1e00a428e85170ba217542f6872106c609c492682010d9a19ec3824c3993861c849594c33a3c61484015801d127e247c15f80b505c23db47a182ed02ba3cd2610c1d30911043610b810d09b3175c41d84d8874b17dc1d283a701d610da60dc5eb085d30560cf92f098234b1c3a792ba981f03ac8b94c0da802459c0a1917c9817196c3d84c078a862fba274c7e11cf21f6425c887909d21222409c813088d30163668e64977b2ef44a88bae888b083425e8444966b130410692788b5716ac1ab8272895b12b424449a1966a26822cec59d0b3e1c12601c16506664d425fdc09f227d2fc62f68bc097df481c29285a305512fae2ce85a30f412f965208df717e52bd62858c4c94572cdc1ca870486532bd41958328945328a451590490a52411a55bd035050644c2194c32916052ab655b8aad2722395257acaf5066a31520b5c4f7256e05aa5ddc5a317752f8e47d80c497c314b42a98d6a97bf189c02a85d517831c743154b638c862d8a5dfc6ed0dfa18aa5ddc11d04da0294155493b82ce24ec9c04bb781be0aaa5d6c5a30d012eae38e9232975343141768fce88ab11545bb49a19342412a5d2c44d16cd2e8688b8f7f04fe42325cec1c909a5016e018805a97372d04925840a972708ec1554b9182ca387c54c4b4984d603945a440cf819e18fa5c6c4392515068e0d18b8b88c612c231ec55900f218f49924b898a7634325abc04716ad1dde1bd81650eed20a658684efa7fe2c1a254c4ef105212a25c3d2db16ed2e1615880d102152e0e1789022963f1c847344b1d8bb2015414c415784d602940ab4acf8572178438b84d908824fd2522c71709b211046994a3d8bde2d9a47ac999132a00b2479c8f511e6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x6c060830300a608bc490850f12810c0e49e805304ba304405a891a84470c0c1b389c906060d84280805306fa088c1c7849d139a22942f289d511fa02644f5449d86c212744c48361093a261c013851f0b0e148c34786931316103426692768b0f19bc4c7452380a6179438684d706fa25a224ec9b10d2a1c3426b805306fa179424e87ab10964aec12e89450a46144428f85190cde464a24ec70d11850e3e02988cb11a222bc45d870d0d2a097495d87ab0f4a20f43e592a503b613c2181c501060623444fa88c08607014c181838f13ea27bc4e68365131a253c12e858725760fd43d284cf0f9649ec4ed438f80a6266c4d78365130624e412e858725760fd43d284cf0f9649ec4d1430380a60c0c4dd84d70e1a0e3c4cd87b30bca22da1c7d33124be1f743ea84bb0fa61e8c4d88053257a2a1495d8639275a201439c82388607014c1be88a7134a273438784dd0bca34841c787dd0faa1f5c3e987a310e24af495d88d7131a241c336894f0d1e276c13f88472626127418148d7a72619c44f548a793ea2652280c0530a021ffc45382b5127122de029837d133e26ac337920111c1229e3ff88ae8a032704029821d06c20d9c3908397064e0cf428082b111a2229c46b9293116d14064ad8501125d272e15e8a5084df06640ec40ad815a16b413749c78f9249ca4e1c44d11a526fe074802c8953063410684a88fef01640838e6f1b7d15fe14193b088bf04b422f435d8d520d740d5457d98ce236466f45678fee08e2279c57f09e615f22b1c5630acd26d68b893ce92db0cdc4b6401d803a2fba4cec01d180d266600e92f2932300745ab4981803a2d6a4bfc01d16f91aa600e86a890a7007442941a7803a069a4bec01d16f525ee00e8aa88feb00743fa4199803a06622c0c01d0b011cd600e87348af700742bd4899803a2262442c01d110925e600e938692ef00749bc4975803a481a4b8c01d246125be00e922090f7007443d46a1803a1a820b7c01d02dd227600e889c80ff007403f402d803a00b2292c01d0a49259e7c6935292cb259413a8f6492cb400c13b8f4c92a7254c8b1495d8b8e2e6c5358b2692b32b047aa495585020a0c7c7495385020a0c7ce40b7807a02dc1d9494b9706403a401c231045a0be440149478bca218a1d7c03d075d250e37b862a819f07e4067493f8d4a267249ac219158d19f638a867c85b3148c16c47f983421fe2498c5ed1725216e29d885a8f0308643c0492b8e362a8a494c0a1166d1e3600e828f00a648a207bc0f70f19248e19c8de886870cb41a1491f86563a3a33ec33b0cf91e5619d8794917b0cdc45e490b8e1e254a210c70d0841240e1bd8d4a92031c4c9ac42d98cee0b6247bc20712cd23ae19791e88853492c21448e9860e4062469c0e10f250a6e99891d705351ffe02982af056223023e3c7ff09821f1a3ffc9250976249a3e3c4bf13b51ece34786930d2a126a181c7d50f461f741be80d1042a220c18181e88f2f1ffc52746999412269410988ec8a03255c4a88932868b1c34278405392ca08b41178ded00a50ab6116890280a7014c4b282ad122a1142029c965068a014c8a8890b123e10f448a88d280a70d144b28053045a08bc8a8938d054a1bf437781ef15a622dc2808397064e229c94988d68a0323043d988b680a725941a287c711ee4e3437e8ad3045e08b415281ef0dde17648bf805312f625c438b8397064e23a44bf9211106a34ac40386990f2e25dc908883910f214040b382f107311e5e118822d045e424485d90710136166415f879680a725941a287c7271a1bf45698053067e08b4127807311da4d2c4d5405384624e3437b822f045a0a940fb835f03de1bbc8bf8397064e08c447589f300a6263a475c2312526240447580538596014c85d48f7a71a1bf4569822f045a0a940f786ef055a266c4ba8397064e23dc94989d28f8f0d1410b89650f8e24549c686fd15a625ec74b832f1201247e156822d045e45fc4e747c7858227921a2c965055a273448a89e70bbe1374118822d045e45449c682a511a2242c37e86f7019a07dc569835f12f226341bd88fd13d6083c38887c7059642441a28b90922b08b4117917e921f2b9c1b4490b92ca0ab4487890b11a1243e4b282ad088210fc4e6490b8876232a483c231045e3172156c0eb0bee0ab2029c2bf00a5240e1f68dce91ff3f3481082ed2185239e28f85110ba208bc59e8a6291c716c453148938e1616ec360466d835219b23aac7150ea91fe616a835e8fd326a466545bf89f216fa3ddc61b0c4218fa3dbd1071f8e0be480c46c3888228da34fc20d04160824540466d846208bc358835e8a4314dc1d9451d8e2e0e6228bc71b1125143e05a825d1ebd141e3869242896f00dc25b43a98ce20cc434343a787e2048a00ec01d138d0e8e19383968733084c75f401d803a26d21c6c4d109110b4e10c83370fa106fe38987f880570cec9aa4029a47613b2011c71f1cd100760118167067219bc014801d037e1c5433e82110e2a0ce41d183a9071a0ed43ec87dd029621e441e86870ca6122425c84d1244e24a200ec02906ce0b4c337833902ce0074015815d137e0e8c1d4871304262bec0bf86530ec2122441c8aa685a7054448f402985a6257416989f912160ce448185210a1e199c1d183a9005206fc38a8211071a0ed43ee814b107a) (ReplayFast.packedGroup 6 0x137c1b391fe85a71c5c21d80650de207cc1cb832709be0d9c9fd814b03c207ee0b3839883c3500c585419180ca052c26f855716de2ccc5b885b7157a2dbc38b8b6b02ce0e641d1819116c1019625c87010df2080437881f303f6137c03281d90aae139420b85b708ae2ccc5b885df0e2e078436f85b1157a084c30489cb057e0acc5b0839714422d1c08d8247176d078626f8b6d08b213543298b730cde0b4c5b083a312021f449a7849703c2504a1d1c6f103e60e8a274c21306721f4222bc41709be115c25e8656882f12e40fd81f300ca0764272845709be13846608b6f036e105c8b486d91ac635c424a8d67162e0bc46aa441788ae12e40fd81f300ca07645b781b70aae33242ef84e50df21bc436f8d6d19961c442748417000513a665c8ccb0cde194c67b84df198213542b7846d282a125c6b344e589be05a60b48ccd198212fc5b7416982d22dd425d8b6c88af108c25c81fb03e601940ec855709be148c0328d4508462f54224853d0ba2168c31a44498aaa367a032c44900ca367c6ba84e508ae2f52272c0650df2112437884b909ca1b7c26f84e123ba364c2a584e9198612542368d968a97019421184df0aae148e2db852289d31be437884b90dbe35d43298d9f09c20d9c22b8bd1179e2f0c21d82d317b1139622480651b3e108c26f84e123fe04942de85bb196a10ec291406580ca11b458b809483230af44fa4169897a130466340658892137c27091dd09aa152c0328d071d5237140b48cb917aa32bc6608cc9199609f424b87110bbe19bc1768e07109a39043e5834f238231ea0b4c06509be13848ee86f908921bc425c8ea902d21b7c6e286630ca6139451385570b6e0bb47208eb10321139603284df09c2477437c84490de212e475481690dbe37143298367032219d427289a9066e1a6423f828309d22b0c3028cba8323137c27091dd1c420a0c22e8bd105a62f0a0b4c4df09c2477409291ff0b7a16ec65a843b1d3e180c71040658892152c09684df09c20e7c24a8cb7198633046568bd3136e1c5c21d8659198e13042dd8b6d1a1e3aec228811501de34f47198b0b02d200cc15e8079191e1cec1b080d70e4a31e40c880648cb3137c6608cb709721be437886df0ca633141698c8f06ce2db432bc1511615152e25c86f90de23b0c32b86df0ca6372432c82f30a962f5434cc4e117a22f3c5e18bd717b2086421d87d08cdb137c1b482ed1c8a0d3c704827d0cbf474c5ea46598df21bc425c86df1b920d9c513836328020bb4722465789be138409291ff0b7a16ec65a843b1d5e389c301c60707da000a2decbd309762f6a2a5c2831c4d112626f8101091637d4224450f9d8a0be46e4448b812a368c6ba82ef1b0d025624580948893174c25c81010a960d945d6836709be13848ee84890a8a0f9c2e880030846143c3f488290b1a004c2558675101a084451c88a90fb221e42de82f90cae37146e48dab08920e7c11493848b7b137c7558ec5269e46da2a5c587020212e426f8a2708ce12241f381010972289c26f858708ce12241f480c7040207cc2a5850e8b6f10ec5b884bd1985161e28d850d0ba1143e21184b90a1e12222abc4df09c232b465784bd16d1148e1f68d948a1f0f84280cebd05f2371a27ac5450ba1137602b806980b201a2256c015273112ae295852f1bad116622c8b6a895312ac256449d842223ac46c8165046a15bc4a6802a8937212417c880888bb2f6464a82bd199d11161bf87210c8d0fe609d84e682ab04b422e414f816a1d4a00dc3f9003605540a78445067d053e0a7815487f30fe400d81550bd608c4116849b0896162c1fe862704a61c1c376871d0b6201cc456869902be07f421a83bb093a26ac9488904893b12744cf893b11d9127694884f51211126e0aa801b088b1c841fec5eb08964a2a1fcc155064e053a1d2c7451bb90e3e180833e860742ec88382ef20310ad67a18f6d05de3dfa156d0d720220bbc85a415591ce24f2085c2170215006e00d8155118d0976779930d1e21088e177907a82ab26c421e89ba829f162c9f2401b803624f42fd88e681833f3c7df82ef1f41009e0b281670acd006e0aa825d0446006c4dd891b042e014c0138303056202d45c285d710761f6c67c9331135e260c353849a804f014c25e82ad12720ad492f401b82aa097411180530036253c4c68927016a19b41b18209170a276c4f78751031a1f1c3b68b048037009c111801b0182014c0aa825d045e085c0a7890d122e0ac43368363124a24b41d28d2e829f085c029814f060602d45c285d7107633e44c2866d06c62782181c9330cda25220a7c21709ae014c068837d031a12f415689331282228c1b185e512b633e43868d2f0d26233497f8835095211142c788470cbe053a156c21700a602d43018b8482ab0974111805306fa22ac46588a111a222ec10684dd01b2179433688cf031a12f445782ad06c6236c67c870d1a5e1a4c46692ff106a12a422285bd0b6e211c0a7c65910060fe40aa814f0aae0ff2156c7ff24be230212ec223004e08bc00d80c104ba0c0c45782ad12c90c0e029837d01a20ac4486894f0316255c472871300ca251212ec3030446014c45588cb11a222bc106818b04ba4aec3d587a5107a1f2c95286e109e10c0e1118053060627344a7892704ba082405a92bb0e9e2e12181c0270446)) (q (ReplayFast.packedGroup 6 0xcc04a87e316ee0f446de4095844e1c940458013044e45ac3bf8725104e0254130828f1ba64a9c6d543c583e6364417c8e9a877f07cc6a082f91a250e9e0f98e8705f236321d1cd9503e614021bcc24705a50dde14393b085a706d4005800103e639ac6dc82f908fa36220cac2c9001600040ca847b09150ade00a92e88403011c0d741f3801611ec00041b5832a002c000847b036a375c17b8d74836b0bcc17a8da2832b002c23e800082a71fbc40a84988243157c1e640d9808e057205dc4df091637d42878d9680cb18c431980651b9102562c785911b8a502c6d54065962e36d202ecaab06ce2a02015c2b714a1002e26f805d1bea002c0158cc117aa138406c91dd0176025414181b5092a388202ec00b09be00ac6608bd509c20194090805d23ba0362090c065281e0172032c46d0016137c0158cc117aa019406cc0d90242502c1e28dd304fe36aa090c0bb050e0252032c06509be00ac66084e123ba025409084951c8a074c1768d96824339040e982ed1b2503666b68d491ace09f424a840080cb00ac665800b17aa137c27080d900ca502c8ee8a6281b300ac5b7800b17aa11dc20e8a27024203646a44121836e112206cd3ed1a89019626f802b19822dbc0c68bd5001632e403281f30176025414380d904822c3419390a681b3137c0158cc1001602ec5ea828716de063464883370e2a18ec176866d092a3902005c00b0a8647f428d8b7e812b371424a8dc88017137c27091690016017626f802b00ba3302005c06500562c3426f800b199a32e425c87011bea025424483e107ce4aac6658c910cde242a04ac14b0b16178a02ec05d091611bc04a84951d560bbc72040959d8a0bbc722405d9b8a12546e48b1708de122a005c02b161a1ad426f802b198226f44dc84e1195e2f5465c84d502ce002c5b7836706ca324463d837704220cd434e819501b230ac02e8153029a025416484c9238220ac3e780d703d1017626f8cc1032a1a7410883771972059c38084d51002350c4e3875c801700ac65c816709be33045ea806502a206340058e51066a0e8c648400b8016187c10081f3016202d40908a8c805712e437c86f109be00ac272845905a601745b6815106f20e9c36f43798426194c1bc8cc509c61aea1d3c4b900ca00ac272845909be0b4c2ab83bf073201745b683a702ce08040f9836318f2062c248843d15162c7c090832701623942248c02b09ca137c032855708b20b4c1df839909720d8c270916900ba2db41d381511b2a3a7c75e846f09023abc73b8dc710de0bd47218e5f08af0cf498043a782a2059c37c86f103e6137c21c83790dbe0d8c30f8c79072e002c0c583271ca10de632984e919890176032802b0aae139426f82d308b20efc1cc84bd074e2ccc10981670e02080437881f309aa0e5c1b1832716b21a740ca805d0c4a1b6406c8b47249a0aac08e8017004a05749e8848a81b30de406c87792549017621c84590ade231402e43a78e02080437881f30c560e9c5998a21018e10f42828d64877f059c10081f30e360cd45cc8e97087210f4948929714410e6644b8b6085a7501c55e402b80ca137c01582d303c20c9c0f984df066a09040c842d380560d9c034ca39192a0ce457f402b80d2137c01582d280d300ac1b380691d2e3252034cce100571c4c032870103e6137c0158241067a0d9c9fd81e10cde084c0348839242210e4566406990f20d0c91e8c6480571c4c032820109be1384034802b27f607840c8866f02ce084c1df890b0fc231946638cb5092224c41cc40698e021bc45e18ad1171a24da015c6b50e2606b426f84e108ae32dc6568b0b098e323c3378167042620ac41883bf1d2e00ac1da916b0e861eb421e80331c9e01a403c44578e02080437884df09c2115c926893112ba0cfc72d84951cc2162c237862506ca2eb427f445788ae125c57f8a9d06ca2be224bc21306fa1c4c27084970a0619bc0b38523191629ec06c85e514ee34aa291c1670cde084c38982af23861d042488a868a074fdc74b8c8c892f125c6468a9d06ca31da24bc2130e26113c38082010de207cc31581230ade140a22bc713040207cc2708c27182e2b946128e9720e610e421e80730246293220bca9309762a2a1cccc31097630a2169d36b19a5064664784bb192d0196032814b05a633240c88399192106461698191035a155c66485df17aa01940a584170e22332a20bcb0d0746081c65c816709be33040c68cc9040207cc0bf8d5d0ec602c400580b510d215bc54684170872048220bc617050a1842169c191035a155c032814b0de207cc26f85b708b212f41068cc317a62c2c38b81fb1bde0c9c42087df0d6e0e5c647419180ca052c26f819105a6105c8ff8457125607849fd816709be138424b8cb5192e10ec6924497842612ec1da8c8e88af174c0a584e117aa32bc6488125161a177c15e821113ae074c2b7800b1ad9105e0328483097201940c8848102b21ad437c86f109be138436f91690b0e074c1b28d0b05c6105c6e48db50efa371220bc41705de3b14743886f1d55105e6aa8e451c8238ec5c4849510590e6658682111972059c38c83b485a70b4c66484e1195e177c032814b06ce174c0928ccd1a1e1c2c0e98d6d001615bc26f8cc10d2632e426a8ccb0cde196ca0a42d389be13841cc82d3195a12ec1b38cb48733) (ReplayFast.packedGroup 6 0xbe413383d72099099e8bd8a131c46041c32c41ab87260e548f1838503560de433d83c501ea1b2c13341ab851e014c1c284890a920e8c05992150d52069c25a4155851e014c1c2848302ee11f41df815508de152400b835503560d7490684ae8ae3094c11f87bd00aa478c40188fb0ae20d84418924b08521924674400b80b22ddc69187e5057e002a418c38510120f122b8c803018d0c2e1858570905b2cfc0628173013d1f6e2d480f48f7b200c35d46a7a6c61ef443a880d01f238143538eb681f303e415e87da90070224401482ba2560a0c819482792aa4bb240bc2bd1d2e03da401c253047608fc12c838501e646ec02a88fb0f420f1440183611011200e129823d01e646ec1c2821f00aa1e8412c88fb078a08ec11f8055144e037c3d0880310131a04402c51b0cf5200e1c283550d310ec61d88f33050a3eb207bcb2501ee33ba3d9c67b01e9017602e83e90f651f865dd82a68c03154430047d3870a0a743bd811d0176173e012817280bb1f4c3d98089010e01cc1478053070a01543f08251047e08ec02e9329093e168c14e877b0b9e174c36686d50dba0d8c1b3811d241a009425a815d09120e8c233480187de0f7c40182811f063e247c38f8500862002401d0311e8e40dc81a9033007a2006307866c8307402413b8f5080bb08d4556870f26120aec3ff816526c619c43e287bd0eca21d46018183247a257c107805c8fff296c15f8c548fc301543d98247054e2eec3f083630ba51f863d980890d751f6e15f8a808faf0d942e947d38f66021c04487c780aa2f8a3ddd03504ea426a2bed03b04ea428215dc2bb057a15f2067c0cf23f91ece12c80f300aa0e54129823b047e0e142e986cd01ea1eb62c3867a8f4b03f44ac477d81ea0d7c101867a84cf0e4c0cd826703b20dc20f9c1f3039a071434c477b86aa02a408e477991723ada3b1c6cd0daa03d23aecc5505662ffa3a9c1f103fe048a03fc07f12ee02ba3a8c56d0d411d3e1f6811e8d771aec15d82bf19251d1605593c48e7302d45b0470f8e1e0af4786470f940a0afc581470b846a07e4101831b08021492382ccdd1a7d1c06051840d0192144c8ed86f08df30ce419a859c8de308d40fc80bb02de0b4a370caff057a2c3a368cf9f201a0bc47fc46bb9cda2a3a353c60f020e2a0a351c5031f511a7692584508b9f0e142e74659846a2a7c12c823b064e4e5c53345cf8a86267432c85ce8d3305cc05d457d91d6299a211c5cb0e3a108c364857c8cdb154430146598da20de232bcbeb0ba1192602580c48c8f46d4982463f8b162b8a31dc24505a606749a146358986144c050826b04a60cf41228015259518b60448a528c2314242898bde8c0714b46b546018a5a4f7c68645ff8a7a4f222f1c0451ba116f60c982448b6f027c062459d98460acc653457d832614922b1c13b00591406280894a85ef0bcc17b90228abf0bcc80c45578afa326a2aad02322c2445a2a5ca1314224412291cf4f20ba4072290c1a70965143e35484ae8a0b20542ff450385e60bdc82d450185f22ea227fc77b21dd13f60de935f21a90e861ce83a121d1070e2c781c289cb312c47444e3a50e02c44b2901904f6420a270c20305c1137e35484b489bb459c93a8df489ab06940d0802c865f0cbc19d8c62899309849a144c7899a2272255c20d09da063441b876d262d00762a2801c892f0d3c8b3406f80de01ac05d4491808e05da245c0a901751166206840b0b5212ca222c0bb033205da000c001088911260008562884700043dd441d80022cba208c00117f51006000859c878b000451543bf800228c20abc00102ad0e9e0008816813f000404f43a38002191a1bcc0010c7d0b4e0008b3a84c30004421425f80022a5a112c0011a21080e000864883e7000499c414580020512031c00100c506d6000889a832b000435141938002484a0bbc0010c590556000916c81eb000438240bb8002080a059c0010c8e385a04ac33b0c01024e32293ba80f732cc548843d199501968b7800e8027003c20a80f50fe500363c1800b8e561fc2001c361067d0006005800108fa07cc05d800d1aea04b46eb806501260e8426f84e100f60fc41f483ef06f2000c6de8dc71b4e004c25580411a32089c03087e30e4a1dfc393808b0b1a003c2088dc480f700346ba81f31bae024c00580011a2e0164019809500f61d0c3f6852108f236f204ac00d1aea345c019809300b207cc05d812d1bae01941dd83a105a606540da800b000213840bb84791b7a14dc1d987e30fda1f9440a87430e56117c0aa80951b4e092400183f31a4634e43f84095a2d61c9c02c82270ab22c8c3928079264a034c0c98902801b003417c842307ce0e9c29c83f101260efc02c83ed0746467c6c1400d8016000423c81f31b4600fc05d812d044a024c1d0800b00020e9c29d800d07e20efc02c83b30fc61c949d88d2301de02cc70d8d70801b07cc1d380030126368c68c87e30fda1d0c3f2872b012a35048b58727007e02ec096822507424ec41f78379074600340078061279e13f412f8724812b1c9c04980130a7607cc6d1803f09c2016403c8ea50af203bc68d83a2812707cc2708093078a48ac1ee83df001a000c21183bf002612ac17c803f07a20e9c5bb8d511c6d024e0f980bb0742375c0328dc1012635d41ee83df025a000c68b84ab09ba))) (q (q (ReplayFast.packedGroup 6 0x1a9e0948a6502521a9c02a862517021c741b946a7a68604a4005825304b208d40fc86a70e3a1b3421485bc8d4f094c1b98e65077e091216dc6eb128504a616d83bf025119e60ab8104857f2544158c2bf14ea0ac460942bf857e0acc524463b84ea0d1a1accf5b0c7504a600583591c22002c1ac81288cb33fd415f82b314ad0d66005865906b2002c08f84390d4e0acc33c8ae48d4f33245878bed18c119e66008bed1855196661782b3199d192e95c82bf056627fa31ac635257205447e9463b94ce0ac46044635857e0acc983415d82ee057415b863a86b30b6c1ac83bf867a09621acc2db06fe0d6402583bf04a609641c9846910590efe1ac863503a602f416d836107c20d64005804b24720b6c1bf86970992094c1168b55077d18d616d821f06b2012c5058a2712ee46b2319c173074517d66218b4d18820354623435985b60dfc005835904a609642b5863507260e5471f8469048a064c31986cd0d9617d231dc02501d918ce16d83590016094c2b582590c6a38fc1bf839308d209142e685090a2a199c2fac30b1452031c59f836105ba192a234c01513d201ba1acc00b04a615ac16d805504b20e541bf846914520d641b183671c7a10749a1802f061609140c986cb0c950d6600582530ad60fcc0888b4304b20e54116821f06fe0d641b880bd017e071c0eb86f10e0215c403791f9171600b21acc00b06fe0d8431d9343144e064c1ac869888d311a42e945e3843607622cec23503f21b3436a92390ae1141615e82b30a0a167460f80d5183910a636686d50851167e37a8353064915c60c982d28a0b0af41598b4488e332842ce4469846a07e4116800b0d9a1b540c98429048a17d400a801f01ba086c0e386f0885308d40fc831500aa03d21fdc3fb05063bc21dfc02d08d60522163c6cf058d09de72381ef04ed0e8e08b811101750b6e005864684ef42ac28982d28407172438e85cb0d9a055607380f482a70d8406341358cb6254a061d2ef08a10176269846916f100be513909680170a3c029838500ba17ec2f683a3249649348bf81f703de07f40718235047e0efc5c087212556090412380cf005e1ec49e2800b0dba25c400082030852030c0a48a610f19030e240806b82aa060c13b852b0fe204d44279043208a4094282903e801701741d185ed077e4aac926917f0e4207bc120802f048e08ec11f81f7070a054c00580c306c210741f0917f00d6038c0fe81ef03ee49841478053009e00b42f1814881870dc426986b10ef9002e0a9805d0746492c2f683bf255649340718b81278a00bc8bf82350e4207bc12080cf048e08ec11f806b03ee17ec14781d906e20f8476b87b100a6013c016848907ae46f416d81550a4e060c13b92a30186002c319415380ba0e8c926828f00a61fd402e83a3249a038c92585ed077e2e049e2917f047e07dc147805306e215c40a98471119115c62a2804d0b3e06bc1af415386e201741d1924b0bda0efc955924d01c62e049e2917f046a1c840f78241019e00bc3d88247047608fc0fb85fb051e014c1c283d708de1df41a9859f0a4e055409a8f971ff904d613b81830ae2054c00581351dfd055613a828105de3d820a9c18304ee002c3f881551df63b6477f8153109d09de7a582771ffd00be02e85ed077e0e8c8bf8235249a07bc1208247047608fc0719261070a386c71f8649018e031459f836106ce00bc16e8b810e42033c95585fb07ae1224000867b0802175429380c30c97192c4d046339df2412c81290471ffa40fc81e8633045604ac1cf809b0b3201642a891f68c97192c13a82ed05f24262325c57105e23c1c830800b209d15c677a9027001640aa061c0c31f4a09d47dc40c387661f94395857104ea030a13cc28304f21b422f1c0c508d207621dfc05d074645fc11d83bf048e49340719261010e0314577849e8b3f167c3558524877f096402e83a31d9e45fa1d1c3a300ba0efc5f843a380ba17b41d192ab077f0fbc1df45719f4e1fc47d544498a3609c21d1c3bf00ba24441df8087011211241d18dd104a208ec577880088930efc02e85ed06d60d3c123918103fa112222ec43d191511261ba86ed115a0cfa1dfc25904a608f411d823f00ba17b40798b8107260efc1ab87d2877f0e1439085ed01ea0efc1b187d2877f192c9e543a38a8a4f2a1aec43324550d561098a0486670e8c244432f84f23eda16dc2db06be0aee357852480db0e14224806c81f31c3c5569309057603e43ff42c78dae03d2142c6e108ba099c40b8c5103be3242133c32f0666314207cd3630f8a1d9407c86a71805039e33c86770a490176073805d04ce06f43de91e310064ca2133c0e704b2021c40187c681cf017440187bd01ce091c133828f1a4e0e1c1f783e907be284c5148285075a209a142c60f0fda1f943da872b058e36fc2bc81030aa63d62133c0550357178c15341559e0209d478540e784a61ef402a80e707260e548f1805d051e014c1c28571020a0a740aa8361083a099c0d583b908f209ba0d5c3b104a6041414e823f00aa039c02781ab08f6254c17882f9205a0a147a24267838a0efa0aac05d0ae245ec69382531006055423f83e10902254c5098ed70a56183c08387f70cb1055602e88030f7a15c41298105053a45ec693823f00aa039c1c991e31452209c00581550762013c0d5847b12a6) (ReplayFast.packedGroup 6 0x14407180010a7a076c13c89670c9605dc14183391fe10a0e02880e3000214f40ed827912ce192c71f8339050618d41b38b4b08521962141cfb704ea3e8a13cc685255a0d8c571426981c600040ed85fe849714f42ea41ab83fa092415541058152465a07cd3212301038e00081db00a2041407c824925de038c126917b07da284c08381aa837b0d3c16f851b0d01038e0828055000203e412482ab01c60a9c1c2858302ee478c1e2880902ee01440a9418584d20d3c073832481f3061408281bd01f2478c0ed8051265106ae54791d91519061602a810500a200040c2824b03550616028810501f2478c0ed800126520a0c1f683dd07ce2adc4158279020e016401b80790e861fb48f584c5207103e60ed8105000223740288235047603e20bbc1db00a21aea09ac051057e2b8a082c10507e20002082c05103b62b8c1bf818506160e4c1ca8105026a0d9c1b1815704d607f400b81770c6a0ec209ac05112ce0154571837f0002196414281348617061402881db12ce192c19c81bc830b01440ed896715c60ca419e8e3f06b206141858635057f0d9c1b082bf0cb106160288e3f12ce2b8c261939d0a16146c1b083630cce18d432c865b03090ca602881db0c960ca471f832e86530144325896715c60dd4261939d0092142c28d836106c618d432c86670cb60ce47ef42839dee0a0c7934279a2520a0c818424186f20cca0ffc21d0481014e029824e81ef0144063408181022242028c05101ee09e400040518002014402a80f703fe087c1bf824100460ca41b080890e5a174c33c432980a239a43768023043e0904000805501ee07fc2c180890e5a046c2e980dd06e2041422d824e81ef03dc017c1d3005d0af6388868a85671c4c3848cf084f309343a740f7800203dc1f6928283ff46ec1258bb681ef07fc028800103b603dc2c1853d067a0e541bf85d10b0e19ec20041ff80a2015400080f704922edc19e8395049a0dfc07781ff06ce0d84142939d083a0f9c1ee82791342033c24d853b20c507fe0288055000203dc19e8395049a0dfc07781ff06e210742c183dd07ce0acc4d080cf057714dc29d8a1720c50ace1bc86cb0f6507fe02880f700020cf402a8249176e07fc1ca824d06fe160c2c483ed0282289c50584e1055f0d7c35582ba850b14fc1bc866683ff0e5402a837f000224a405083c50986097c40240f7800203dc0288055176e092c37140f781120144011821f04820004517824f0ac203dc05e81c706c202fc2e9939d0de20cbc08880e11052312a07bc0511cd21c1c011821f048202c40ff939d01ee174c19741ff80a2008c10f82410ba60144000824f043e09041f68e690dda087c1bf800102821a5c407805306420d3c24883fb0616312c0bc882881ef07fc07b82b315d22bb4570820d0ee903de0ff82b31569033e40e89a11cce1fea029c56105a50146044828501ee000429e81db0cae02240ed805101ee4cd405880010a7a014c2b780551bc6160c1f683dd0ea605045b38d2d0ba6174436a86d90dba100426f82af0cd2033c3ca81d30cea1be45f688250f760c443ae4285823e0fb400040f7811200041f6800108e201545db823b049208d43d081db1bb21a341ee933f0b8e1b84000856f050a2adc415867501ee0af44d4871b110e3182142c329057a19d4142447183b6191a210c4c309c90cbe1fd849102f20c2a07bc0f70aae182c20a912c83b7162c000405380a60acc0ed42afa52a0af41598c1e83ff2b1457e8aeb164a108459441db80a60abc4d3419b8d621d5a067c5050bea0abc238400180aa033c0ff800100171c74312400183fe000404380cf0336002c316864b12ce0d9c1b186350672076c19e84fd1c7e0dd41978fdc83ff000406789110002021c067819b001618b4325896703fe0ce427e83750923124484f827520711246141937c86eb45dc050836104d507fe000800b0c5a0dfc0cd89670cb2021c067833d07260d644a8865b05620d8431a81ff14c6254c1d88af5215612420ffce3f22ee0c2a067c001010607fc36686d90daa066c00d800b00aa0dd42e0837f06ce0d8c07a92ad04a2064c1228677018e25c4067896686eb015400081ff0daa066c19385c106ce0d8c19e837503b70004039800b0c96259c31a835902ca0ac41658a990f8a1efc3b287b90f9605ec17d81db0c75170602a81ff0daa066c000800b06ea294a234c1cf105907fe0ff83ef000107fe0cd800b0ba6015495587048337022400040c9813e0322094c0550c49000600581ff0252000402a8b810e09060e00f85ce819f1ec40c18683093d01ae42d89a0800b071c04f8411002a0312000c2590252170439081ff0036001402a83630d9a002c1b386dd07fa0e4c12985c90b961c841bf80f501ce064c2b88971048a000400f8021278a22d2002c2590252170400283e10b820cf41c98129000a186c732872107fa0dfc0ff85fb0016094c11a82d3048a15ac06781f703364b0c3bd802108d24f1427087b101662e740354183830609d41408f668b83002c38281ff825207fc8c6457d95fe30f464a41ff825207fc53244298cb615f20ffc6a7038e02fc0059335017a086c094825304b208b411a81f900de00b40ff811107461bc44b1859d1cc907fe11a81f900160b6c30882d3067a10a43fc836a800b1c8495580050b8107c60f881ff0235)) (q (ReplayFast.packedGroup 6 0x1bbc2b648ab8ce236ca454ca4b22d1229e0c985f8914b216c29c852f228912c60cf84b091470b7c30e841c914316845b2414382860b822dbcc9118562a344a38cae8b5316a48e741e195fe078490b41cb839616da426c84d06560ce45d9489d97b20ce4568489b9786145c5ea4739803e18ba398c73917861cc45ea4739912e1cc439c4897951a02d45b74893889647920a7c217029d224686a90c720220ddc7b7455f8abe4332245c0a509151eae0cd80ad16f11e9e3d387ab0ec207a40bf818724b11d36000874c8b0316048d54887a18e404414593b090df0bd47a147398e7229ea234c0c7018a007c2344857992e145c666427f800209fa428c2170a0d2136565832d15b9035656c8add1566035456b484b8b16095a13fcfcd1f6609fc79a418f831e1fc2424c9b5164507d60fe81f49087029c05d483192c232e2374c7130dd1202e4058bd488c7118c47845bf876616fc301482d842e08344fd482b8cc61994292418f831e215a413c5ed0d79205e9018af09007200c88c425f81ea097c2fc48139e423bcc1438eda9013402c649480580024332401d13305de40d2400c7351385193632686e7112518262f086088fff0bd4175c2eb201d1ff606f90aa8ff304fc17147f78e6a10ba1c8ca030722203467747db8fa22f1a1b6d37b06d91f4e5798a4c8ea319843a84509839e071c05d43c38a1248da09fc13f07851116116831308891f1e2d284088f6349d48b346999f8a1ec487843c5904619140a1c143027e0f1416f42f785ee1a623dec55320cd1eee7e090d705e242d20d9c1b320f91ed61a78a6286db23c41b647b380024ec2370d0110dc23f022d2c5a50fb51ca63d987288df31be4020803d1e6904f609e86508b9b1d8c2e647b3a3b232c454742f785ee3e8417a8fce8f630be480a455f8abe3f1a264c4c9203d1e2e17c8fc68efb405c85c82ef21f904f609e80d88ef73f1c17c9106899313247e54501940e2c3c2208b0c8183140406047578eae02b23a1c0430e8505561c181548eeb2d245314767a496483460746f580861bd23aed1171f9a0bc48614757a67e171a232c03d08c91d0e01d803f1e711ca65468caf087e3322139c19d04e51b0e5eb86c317a91c3e21a86fd0dee194439a4705815a298a230c4610a1d1c0613c87628df33dc401c8fc28deb00f47a1443b96e22da421d8b6e8de314245af46e39f96407c17690c08dc30bb485a401d8d4e00722aac9530aa913fe00084fe84c709ec13146d18002283214ec001234109de14e827687531c541d446bda71a266235dc91512f506ce01e81b28c9b000435e428980020a222e0c64d0b810ace38882b28d5f08348df46ab887e4972353d151003514361a7850d0a161d9c1384193846a064a351c2270e51025e1148096876b08441da42e5850e0b92350c21915851a667e0901105f2435a342ca7b08ba324233ccfe105f2450233bc0ed0175196680990e3050e3dc232bc0011f423f341438f348c97405480b8fef20320b3c7fb46479f86404c17690b68c87439480982f91f850146028938a8b9f19142e7463b992e13045b0463586423d740b7462d997232448398b0c8c4740d49d891248bff3a5c2ff445b9cf2116a308cccb066e32422ffd29f15fd0a061408b108787050c05d41a183420e8a0d2c025034a0f0a255c56b04a509ce0548272866b3a5456e83351799046625e84aa8227046408980ba82ef1c7411a81f9045a05da280c14b0a0117d642882dc8b9f190c0a445c186a60b7a2ccc0bd017e00b22becbd917aa2b442508bd0874f0d4c1d3455d8872145a1c5c7150715155e5ea89f51785144e487837286b306641ac419383f2064a282c46b1131140e37586f70c4513565688bc317a22f64108893a834f069c25841f583ea02bc0b741098d620422264c2f922291246031869888e33d04932446580823cca22dc57d192d042608484b4889f431c86590d1216a433c4379010888f3dfc214d02304f642321fdd01321ca0bbc85b43c5870202ea1d8c0011ee2404c13d907e86eb154c3c58e4e86df144c1e6435f80862f821acc4d506dd0d3640991ea8667105422387fd149d0c1e0008306859f166404d8415059e003a185c00106150cbe0008d4f1c620a1c6d7432994aa0ca413f8a7286533d1c13e8f6286170ac487142bf80022892142c55d0cf505de121817684f34e9413c41778b92172c350815481ef022407b817724c2162c12c8253045a08d40fc844f02821a5c31382db09920afc38e86d90b960a0c315819304ea0a14186835f11320da405e80bf08ca00b215fc23503f213247328245050a0c3464c42b1800226b2145c00106990a1610f833d05a50a0e38e85cb12f90a065898af912a22bc213cc0011bf24cf46a74275846a07e41228c050b7909a6296852921c5099e00091a483b700045d04177851603dc99a9225047602240bb844f23a20cfa0bbc08911bd04d60208fa081ef022453240e384ce31d2028c6a30a060bd47f4400183b60004071853d00aa05dc02880f704920a9c3f083630d0903de0bb805100aa09a415481ef072e1c7c0ed85d301c501460bb837f000201540ed80e30a7a0144325896704f20a0c1938395067a0d6409a863501ee0a141b182b1083a0b2c54c87bf0f720bec13a82811ec10a160ed805101c6000429e827912ce2d2c60586588507) (q (ReplayFast.packedGroup 6 0x1cc193801b06fe0cf439092ab072611a41fe840100aa17b426d85f50dea0ecc3f2872b084611f42378af702ba071425982b518760d8403881f3014e24b40d382810c96105c06687d3268e09ec107837d0f4e2c72211c8a11d4213221ffc8270e990d761f7806c80e307cc3fa90aa80db01c4080806c86834f242e88909055d099602a8b9315c5097611d92ee81873b9c4838f2280db097419f82650d9a1b540618071003601b41ee85830b1209241ae83ff1c7e0d042c493c90e5224ba1ffc07104ca1b54366833f06ba1b7424480c11212129a1aec01b00aa2b8c0aa85a3054d01b612e833f0706099436e86cd0daa030c03883f300da233c2378e3f04a6216c8ad831524561d8c209842b18760fec3be82b50dea0ecc04887e30fde0ffc49b849520360bbc85e406d80aa2b8c767806c84bb09940388363067a0dfc061835d04ba094a1c0c8d709110d7612483f306ba232a15bc05515c60e1407a40c381861b64132425d8b12111208ecb150ec5030e08e833f0706099403886d501861b7421c85b1064e0fb4598896304a6456c18a82430ec610042ec85f9084a108c024861504ba0ad43c081cb01f62a02061c071023a2b8c76780c2823b01c413286cd06ce031c38f86dd06c60cf41f6825303260e0415b8017048a047434e44458de2161c422867b0ec5108e24484dd01810f6e5de8bf487031224035d1bd07da0f5c03543559e6a3dfc1788f6c8683161c8e487f684cb01c42e941cb842e0d520d3d06921ba2f84881417787021382038c0710e3a0ff42c58253046a48ac0fc83f3084610e430d8177067e0d9c0638363083a0694000870b056a02d444b8b7316a22fb455e41a5834e2b420adca3b148627f42508a3e80e3162c0e5862107e61bcc0d2859b00364c9c19f8253166248ac038915b0e9a03041b9815902b623040e684448397162c1fe8e9307ae10e41fe81a50b160c9c132846f04a608d48ad8ecf0b6e0dac0428e970f560642024c0c70092072a132c5fb0b364c9c129915b1271069e5ec8ba71d6e2f520d2c3db0e420ff42cd9327067a0dfc732858b003619ec20085250a4e094c91583f30c3603d43478af708de11f42fa825d006e0ecc3f1881b072638fc15a81a70b360dc41a086b1034a0d5c0b4877d210e099480e41a786c207140ad86b300de1e3459681a68d1f1c841bf8e650b360cf433d861b01ea094c915893a80bb01741b843db867a00042c58055255610e420d872106fe166c73285b1064e19ec07a868f17b2196c38486c1111e21e41ed493b8b364c9c19e85fb0b8224e642d8819103a26843fd8b870fe124de87e9111092a442a499c587083101b603682aa925f138c46446678a86166c333492d97aa2f3c51b86e917b1249e4939110914f02d45c741a58b42171c20493c50d6206923cdc79b1575080620088a6827b080409e47b3810a18b2248c46f11e100360068232814f029c206802509211e962608a9280d7268406087fb00d61ecc3d2491784b2094404188af8326091234ac6ed115d1a4e34a869318f122d623f83f2882f105c546470b951a281c5488eb714b9196648b88b48ac7000432c44238b92108a0a7c001029d0e9e37583a688c703a4967432f899a118a13cc279065d09de0fb82768543169c150445b8462158a117c01b01ee2702042c06908b501fe042807e830b08bc0c24423845a108a2eec2310e150a36000828c874f1bdc1d3410983520422141c2830c4d176e2ed85dd0efd24ae2c185248837106c56f49279f920bc485f48cb9196094a21fc5df18690f2e5f283cb147e10fc5ee4925816a3dba489cc19122630da490c3df1229106e5fe8bb517da2fda00bc0170835246e0ad81590059245e08381031dbd24561ee825892232f0c7168bd6921f01543f08ae291ab235453d48fb947e0b045f948a191f641ba416c213105906d633d81b485430a84855440f9142210c20748dd863209422b6c517032110de46e825087b30f6421b40e781ce149439a858304860f242b6490d87ce0fa412c456b87de4d9212ac3f30ad60952485c13f05b924161f2890492130e0c1888400920f0be4779490587c6094a481c5c106a215c2480c8c10e6a1e4a47ed2b103b10f0633781670782124a47dcfb105f23fba167d08d20de43c416790fc91df43e48359089059e43b2474c3e904a522d678e80ff1ef1229600d83cf116a1142397cf192032439c88090bb21e63ddc87f803500b21cba031c1cd038a018a42dc8a510b6412c29590468d47024435141e183c206040c84137826e05644744679a76219e21a9c31106a603d2476c8c108690e061c082dc91d743849d8901e91d30cfc0d788ac91cf23044c0843083430e040d04723872a1c8a472ce97073117d63218af707f50a8e698841d054617d23c6c37f067a0b4c12942a58f1a0a9246dcd8f05a51de611a877889570cf425548d983f632fa363c33d0d8d235e8de80c091a300dc0208ee482730c3469840cfa12e23bc09b8139074501ae03580ce919f094c466d15b0181232e2b583f28cef01bc1898676919340649d890dc918f35bc72748c3a03a4ec486f40a7814e4f1245ac8c1086d185645a85170c2a3322386c2b30e1a1c5c67a48a7914e03d2460c0e5137d22ee89d93b120a922e621788b7886a0394207474999761d2465c48b59926305c3048c90915f) (ReplayFast.packedGroup 6 0x1e32064c253002a050407b80c9067a0c3411d851301420a7c09fc0ad11a6072a064c015067e087c8e886970192012c4654117a37608f200ac13f01ee094c0a185d30daa1b3400a801f862a11341004015827e03dc3788587234600546c785e304a6050c12282d3003e008410f92a71b16144a00ac143027e03dc08b85d304a6005419e83150ec601544664015848a00542ce4143828646ec0364143827e2cc406f80f70ba6045c2c38143067e0d8c5d687a100aa0302122c07d048a15a42e6423d91b6094a054c30f015202ea111ccd30b76333a09fc3d704460cf410f825301de04fc76b91bb023609dc531823d072a240a11ec2cf018104fe111833d043e094c0778395027e0f844818340827f088c19e8253047a0f84088821f06a60d4409f863286a703bc1a0c0c100021fec06089a1006e0b3a111c25322b6094c21c88cd0002088c40c860702b50b3e3fd8819103a0b145528888857703dc02a8bb7054b00045e191f117ad0a7619e807085372f0c5a78bd485071b7c90d875083e73a5c1cc81f316c2054457f427b8daa1bc41a042679786461c5ec422381ee2b6c5f98bc517f107ce07b8e9716c2324c3af8afe83c303dc0e5c0c1039300045378824834f0d3c48541998a6a287c53e4177a6ee0f32029c05304b1056e24d912320c60bb47f6414d8576451a076c0ed05c102ae055840c815302a41ad84490ff104f62b280f482530c2c15f8e6709fd04768a98d231df903e6257816881db18740bb40cb84d609b400f836e814f14e444a40a3a6f6483413886ad095d02667978efd05f23bb2045c781039502163c0813d041e2a02035c6c50711017602e802d003611f4035871d12f61b7a035c02d0b16189c2c5805d08de11f40168327003610e422583ef07ae022c09d9179074e026419f837306da021403540998e420cf45c0839324660d442f4878c8117112c1eb843900ba11bc23e83270036022c19f8373010a0dac9bd806a810b1fd4498406b810a1d3420b83a110ae15b461589b9199632e40358b0c8117162c016801b1702152444c406b813232ba02ec05d005a4a0202ec05d067e0fb41f7844b00d601b40638383039e258c002406d96620cfa035c02d07da2abc02e83d7087217ec193806b0e3a1b7c09484b909a21be4398806c80d701ac01683ed2706017419f808b0bda3b3c49880f9054e07f41b5850d0309022e21c832706e6028c244888b08a637d404588cd0649028e21c8327097202163a68857010a2a346658831192101ae01683ed155e017419f838307de112c053806b018e12b4266927701462cc44b180ed0a11029e38e893e80d700b41f68aaf00ba0cfc18083d707de112c21c85fb064e029c0d48373099a122493a81d908a6171c0f78c991262456c04586f900da155c14e826704d201aa045c0010116056c08e8be717ee25845e440a780ba0daa035c0a7109e21548b587eb1c9e0ebc832405d805a1c8402e836307da112c00d8b8124660e4c19e88f90a92032a02ec721005a0fb41bf844b2466017406384ad167e08740e38f2b0821017639083ed005a2e0409483d7089617ec19e806b06c201740b484d31ef24434875860121bd01761bf81a90726053402e9274829b18bc0c1884280d700b421c83ef07da0f5c19e806b0e4248cc5c085e704da04a437c85e906fe17ec24483a106e208740e482d300da01c4140829d04ce09fc13480a71446053442788550c6e1fac1d7907e82bb2584666409986fa179404c413d8f02072c5804137963220b45b7411d9d2e2f0a065caaf0e3a1b7c2bd8624816f22cc0c040af9542407a045c001116101c65ec8bd515a22fb45d3406d9ee63dec3368f70805b01b41ef80710db202bc1ae806d00e2021c041813d0daa1b74366824d10b6091c039832700361bc42c3811d067e032c0a5846f1c7e14840ae86fd026e00b406c808b035a0d9420c88ad06060fec15a815f265a02dc406862d11aa11041da8b0e82bb0e0c3b18311060622e439440cb891203040a382e309ba37d40168407019504762c386f10dba0cf41b383630726047416f85f507020c0c1d687690e521f8c21682a108261fbc3be864b059e293c111413d80da0d7403880af010e015400086dd048e01cc19386f10b0e1b0c45d811d15c62ab448792ef0d7a2cb4406836503462394316411d86fe0472057c35d00da093403880870106091c0398327003617ec5f882db177e0a0c38e85c90b96198c31583fd17be176436e81a7067e0c040ae846f1c7e04f445488990332246c58d892d0c9624bc05788ef07620d7c34287d3019a0a6c2db41a780e201b4126835d05b6006c14186630b9617245ef86dd177e0cf41b3813d070101c603885d281970e0c060848905aa125c1a984dd054a032a038c66700e1029e2bc87f10f7901c61ae806d049a0b6c2fd83df010e020c1238073064e006c038833f06b20c04053815d029611f423784b3034e1c1c4598c9507fa332c03d8e96834f18b40f087b282bb216c32188a10846213c42a916b0fd608e42629014814f01b4043807106ba09345df8247014e04dc1ff40a780da021c041801b00e20dcc2cd835d049a0b6c1238073014e12240ae8b3f1302100c233415d803609bc0f791810e99029e02a862b0e0e0c9c25c87b280e3166c036824d10b60d745df82db0bf60f7c0438083048e))))) (q (q (q (ReplayFast.packedGroup 6 0x18920f8c2130a0d079e55780f700361c7436f866310a5070e13682710356122a0ccc53d0b42162c2e8418f8b1224aa0c2c08903e105ae39a88d282bb12745d8412f9e3e03fc88140d98a8a3752048ccb902ba332a003cfaf1f9e000400393b11fc5001e1f3800680f3472c4bf4007800e0fa4777405b812229f40e1858f050e032425f8198800f3f3c7f5805b1e7a001c03c83d11fc9001e025800701de041c97a8b3f1fd20154452407980020b147d7405b9fd60004058803101fa016c7f3809101721d1c39e80d9079e01e402c8fe481b3000403980071fd2047c3078a4080b73fac02d8fed000e09ea02dc05b1fca181c07e80b100e6001c1e7811f151d001e7d7812f1fc60f9c7e7800101b2001c77785fb1fd6189c0c783cf1fc904be7e780d90afe3fb206cc58b1fd63f3c00080071dde03dc2fd8faf04b2063c7f283d100590036021852f0002003203ec52f0c0a45d417240079f9e0614427872707e23fac03e8fe307aa3f942a883e51fd202247d7816b025e3cf4003841501b106161f88feb00fa3f8c1ea8fe50aa20f947f48faf09ee3f3a03ec07d27623eba06ccfe7010f011497a408385ce098203ec0011f9d001638e83fd0b9203dc00d85cb030a00b4002858b086e09642b58083010e2f7c315897d17e201f433182d9004a1b741ac80d908de064e6fa80c081b303dc00d84891132052c06c8b1b06ce079c034849e830b162c1f482530b9611fc1f0846b030a1c742c580f7003624344be82db177e2fc4328830d22b60e4c481400586a600120c2c7030e3a07e411a858b120a18aa002c0f7018e172c2e4858b0036064c2f485ed0bd6015441581d3039e0d9400281fd030a0904485830f11b9090607b801b0a0906160c280c083271c742c5819307c218aa0c9c0f71c7e031c26884ad167e172c2e4871d0b16006c120802d0a4a0d7423384890d92064c128435d8e3a03dc00d86a5099e064c4c0884a86b707dc0f781d886b314548e5874508c10d4e07b87030de6162c312862b013207e411a92b486a300042918f79050e443a1a0c04b25e90c5621782a108610b5e1f08488839702240e5829303e20b3a149c293039602241f08753059f005412c4293852602c40448015055f378442f429383962b22142c02f05ed072e36a81cb01120fb43a9422d81ee0a4a0e5c1cb0112005412741cb81ee161c43d823503f208b444280f5050a14f411685610a4a168440088850bba022407b83ed023e00bc0e54293905219d43ca87e884f7168427a426f916e45a2097c001025e13da130c26f2242431413d860f223e09841498f8101fa0fbc7924293a18a09bc890827b0c1e447c303912304c20b0415c85fb01de000414980c70ba60d9c34e8b9485272eb43eb80c684f740bc862826f224214bc000827b271e446a13dc26f22424314000902f04f60f94792818f079e447213dc261218a447c083829284c34314000902f04f60984149c3e91e49098681790c504de448400082c504c109ee9d8911a84df43141f88f2504de40bc000853b07da0f7488f911d020e1e7a0c7c52f031d09be1f3911a84c30f4488e425f94fa0b943c184f90aed09161ec879284872354648423d803600640108b3f04dd08ce47e8b3f05c508665cb860d17ad0416340810503b106ce86a8f6f0366431a100c33511e9079e5ec8bd103ce2b42064c03b275e03220f9cddd10c21cfa0f3cbc302ce1c541da40d7825a00cc2a88727102a176c3bf93b708be0fdc06b841e83c31d0425241c98e4248ca0d8d1bd26f64c2a0c2c38d06ca459a02ec0f700b90606108866f067636ca014c213005205fa0a1c2dd05be0094224413f8b4a097a09ec74308c904a60948c9104222c32094c2191bc90476210854a822f10bc21a81fd081d033e07a83110839032601d823281330f8401640818e5a046c06f8156803f0c5409e401783a6033a00ac01501021d3a00ac081023e020407b80150de2005c10f833d022d005e19f801501ee174c36686d51662007c129401581021cb46c7801504a608b400b8261023a356200bc253045a02046c78439002a0c9c07b8017013204a414f83e10a9204fc19e8b31061a0c54121868d015a0b1c26f82a507f61bd40f980c8827f0cfc13b91b8825302041298d8f0872298c094833d061a144a094c253046a069204cc25301021cb46c78373043e0cf405d827714c6026208ec0db123503b607a83150b7902060178015802a02043a7409997b22b445ed8ba703622cca040c08116860e5419e80f7028647440f088a306c2289c0764081802a160c2c4824901ee02041f6809904360d940eb82930396459c1f3848881330fb434b8141067e03dc5058369027e0b5c29283e704f60da41a783dd147a053407b80ef025229bc33c8099208228b408e413f86d2282c07b82af064a061437e813e8103005419f824901ee0dac1b9821b05260fb434b80810b3e335c0e5836b06e60b542cc414387da0052064c0f701de2dbc6488b0d199226f4615838902a21c642f087d90fba1f540c083b50ec21dcc3d181e702c6058445f829900f218dc39d4015802a047c00a80c90286086c07b825302821a5c6ec880f06ca04e40e54143819202fc129822d002a086c091814100de376434b81c9067a0e540a183610b7a131c8fc41c9901e03dc8ad81c91199050e0a0821f23a2) (ReplayFast.packedGroup 6 0x2af40838b0d01122d0c00a88290ca61f445844107841a2c32066c02906c60d9c083816506f6087c0778327034a05d45b98c7f199605440c582cb09ae0a7418486e506961f343e787610ee607a40bd81b9019a01cc91f41a58426081c5b74175830a02245a180150ca6069410381751992054438981dc834b2dbc21d8bec82eb1c440a881dc820f06141b3833d064e318c6308b510e22081c0a88089002a194c6af8c5a80530cf41938219005229746318c6115e2317c2209211107220dc3b0876d06ce2d4405a88be80530d9c0148a07161e0cf410c801d157a031c05a8b0d08823ddc22882ff15ca0d8c98d4029864e0594014836716e605446678ccb265a1472014c33d043200a4547810706ce2dc2083c0b5123e062c1b18c7c805300a4109820f151900a60ba87110ce2059419e821900360c9c38f8367020e1104510834302a21dbc2ba802915f62a2c25c86530d4a1b7c378835d005905d619e821917da041e00e8367018e2dbc44b81511e6a0d8c63d930105963db200ec00103822e9c00e8bd715a2041c108836717b20a24599410780022f645ed81c1174e041c4a8833f177205d41b08b3282eb000414b401d80022f640ba858b17aa00740ef8bda803b000408381c1174e19c400e80f7146e06945e18215064e216200ec175044a08fc2c5800101ee041c21c8bf10c4e166c09e80eb003a00b20d2c225046a162c0e0805500024aac21c81a4844b03dc0e0817500024bbc405807083bf1c740ef4211820e0cfc0e0c10702ea0cf411d82bb0382162c02a817504760aac0fe8241064a0b24153825b020e0cf415d81c100022b445e18211064e08945ed88730faa1f241a4834f17710896153871d044a2eec9194241820e0cf40ba823b057607040008a3717b22f0c3768bd112c22f6c2c581df800a48ca083c05502ea041c1208bb704760a42083c00102ea162c083882f174d041e0008bd915a20a945e1833b01ee28dc0ba8bd503be10e409e8107249602b41dd84d4854b162c0008ad100aa05d48f192ab174e2f5421c81de8543077c628429d8596062c3e287bf0ee61ee43e581b90eb60bec50d8346852305d4000805517ae2b445d38bd517b21de45db424182ea00040e091e304331b0c03841c1800224420bac17504320904000805517b600142c58b8082eb0004568817504820864390800100aa2ccc94581ff08720a720bac00104320a441508151098205d4357810303810a8607b8a36852300045ea42198522000410c4291848200041488b3315a224f41b38bdb17b222741b08bb912a22e9c19e85970dda1bac5ea81710426128c25c84bb17a623c4197845322ce16642be832108720ef2148c24100022f5c148829797b62b445ec878f17a90a460008ad117b21c7c2cb8ba70513248c5ea427997da314213bc71d257d090615280f70e9908b60b3871b173105de1348d2282db189c39440ada67e02b418a407d80fa4adc53e40618ab2018402182270a660e6c262835f07024ec43f185b504fa1c9c8b5877f10660f1c9e7823925760cb4166816d0f522a52090d0df0a66443a00fc0df01b60904135834f003d0386180865301ee03bc13b867512e61fa200fc185003e09043fe80df021e038415080db0b560484127801504f215bc28d826b0002037408881fd01de49041b186d3067e03d418081770cd208b413bcf19142a439c83480350c79048600f80e1021e092414480dd0242000407782771e26435486480590cba1b841568487218d09de120801f049207f413b828906421bb40f7839700d10a2606f824101b60d3c135427981be038412080db003e02b4135825b0002037408881fd03de033480c9021202e09e411a827704920d3c000901101620c84376812105120e5c80a879d082a1e8c14b891284f300040878ef31fde015c077865d07ce404a131c5350a5e444a00fc241021e094c0c287fd01be036c2d580e101ee09dc12c82cf003e1b4c57a4241821e0afc077826304f20c2c000824100b20f7427f427987ce098e0c2810f01c2044412982cf245622d2120c65d1a4614ec81041f98bda398a0c2c18503f208d412088e884af1a7c4af879a84830f9c0c2c2af05a200f40588389030a36bc13c93c70f0e1fac1b74185a73e0e242b781f9046a1bec37986ff06fe061415b8dc304ad061607b8185274e00041c4856f03f208d41c2838304ae37fc08a82911cba183c5cf4185830a0904044839084830e1412093a50e061bcc1c4856f06fe1894571424184820e240fc856f046a0c9c1284241848206146ff424183f20a440c283911aae36dc1ef826300c2395a0c2c6fb0de61bfc1bf8241030a0ada120c3890ade1c0c37980f704810e0e1bf8001070641421c8c3890ade07e411a825687130e641c88389070a0dfc42f80b1030a18fa1ccc3911b020e648d48e3505f236ba1ccce1305da36ba1c8cde104f20e241c88daf27620b421c8c58b1bc2061437d86f30dfe0dfc15b438985a238ac00093b11b990e0629692dc86df14b468642af855e28ca1b6cf7d01fe441207ec0fd020e3e621aec54504f611ac2874359861a208a09eca6f01ee202a02dc53500b501266f0804881170eac09e4085811602121a9c6fb074d0b961c1867685b314a42df42c5a3860e42151c4ab04b1011602288e684e31c04531426d9a760a8a120c62b0132)) (q (ReplayFast.packedGroup 6 0x2ac182861b0bd6074c16580c880a3014402480990dfa19842f685f106ca032c970883f04760414499831e8197026402480550bee17b4040836715de07e439490cc813301440658099019e1aec8d540cf8196001404c40cb80a20124971823b24360d943f0409981320d94024808106ce2bbc06581d32602033c99d84fd0ece1b0c2288802819f007444840cb86ce2bbc1b280510102032c16e82df004a08f428d87708197012400e87ba81330d9411287e1047e1eb2028c6dd00a2162c5d5405182aa1b5c36e81d506ca0124040862908661ca40284049810201241b28147024e055c21980990dae1b3c394814900aa033c4124099824e0d940ab84330132051c075804901020d9c330815903b207dc0cb82a90476069c39480ca82b307bc76782aa82af049c0a3815586ca020498e414980921eda093c081028e0d9c571809906ca03ac02481270f6e1b0c3ba8728824f0d9c040814715c60d9402480c122ce012426882d68133051c1b2804901020d9c0a480990d9a1b5437e80cf01820004571812710490526040822502922a6c0164149828e03b6366808106ce1b5415b80ec828f00140a3858b2705051e1b280eb064e020400d8367027219842f585ed09720c14531813d053504e610c8581001503ae1b280eb22ce051c0248081071a027432440eb809203040a38139009202041b3800115c603ac1e58a58828f04e4024808106ce096c19f830f04ca030209cc0050102006c09c81d70b0104e638e93c10c49049e21983ca81974c74412404981020124065824d048e011c03981d3064e006c1b383e90a9207340ea80630cc20fbc00583df02b2246c093828311da0a5c383872902be17fc31640cb8092020400d81d50272160409c824900920754330921b039a0d940e9808106ce0cfc093920d030a133c00e851b08320c940fe81ab27e2091406584510e521cba09cc367010201240e9836503aa198400581cd04a60cfc079831302ae049e53181238d860b32024c081005a01242a2804d0102006c1b3800502b2291c2c3827b27922294480836504161ca420c83028093020400d8367035a07f4091804d0a8a012400281590fea291c13d93c911822b8c45287290193138c88390191eee43cc29c80c882470204016409b81820c3417b408181360204088825b06ce048c093833f010202f405f809b01ee05bc18b86d30d96146428f86a71b6203d2093c56b0135048e040809b022a0fb414e411d82de096a040c01d01120d9410d8081013610e41b3810f14c6155a087c6d90395026e941812301ee02fc05e932f023a05f44bb81f703fa07441b2809b024e01540878485090e151c23985cf0292116436c86d30d96055416f410f82fa043c091801503a60142093c123024e074c3db412788fe026e0be80bf01ee048c997811d12ee02f400e809b21e6102c2d4832e8137048c0be80bf01ee04744bb81f703a20d9400e810f03a6420c1148f1921ba037c0fe809b024e051c85d901905da3f1a093cfc7006e0e6c09381492032131417987e3219a1c9409c805720d107460be80df06ca4e720bec21b25ad047628f85110d4e174408e893c8247086c93f821b2506022409e8123003e4a0c36c829281db1b641b28587022e0d943948433255a1b0c2c386cd0daa1b6400d817d005a09ec2a28a4708c61fdc07683d282fb0bdc20c81d3055a1ffc08341178606406420c877a8157186c377817d0155041e000844681b3045c07b8107010e168412580ab00360f7c13781d1033e036466d8407086a07bc0ec899126f64aac1b540d98156041c1ef85a101ee1d5c04380d9005a092c95582cb09c60b3600e8556859704f424f82c78c221a1403d833b12d6281a0e8c5a1049602ac0e841178b42092c055811703a34aac1b94117820e0f7c05581d1099a045a083c5a10baa092c083419183223242083c0f7020d02ae2d080ab01b20b1c07b802d00aa066623e82f6815703dc00d85e90dee16842f58409015612cc5b191cf0b8e18642ec83f501b201540168199093e138c057807b0d0610a4500419981ee2f645ed8bcf146e1c246958bd482fb168407b801b0b9606642f5896f081202ac0be4199833218aa08bc11722d10b1e2a18b7e83bf14fc0ef8524801b181c00642c1824a27d440442bf80b2432215dc5032355098617682f904c10abe00f8122854f00a401140d7800216ec27540338426059c33787111bde2d4c94f8839106a016443c880702ce19bc1098b5309421c449a788c503f64a7c31885730066035c93841558b5e0552105c05505522b8a104cb330416082451a41c3861a17020c2c18503850a960c28e1c853b06141674063830a018a14bc185091504fe0c2813e802b061400a4017830a005a08bc185022d0a460c28902819f061406740a9830a02a2040c185010103b60c280ec834f06140d34053830a014a101c18504050a260c2846884b706142844241830a1f1a112c1850ec5044e0c28112843306141634215830a0e8a108c1850ae101be0c2806e816706140594157830a055a04fc185013d077e0c283788383061416941b9830a203a0a2c185028906560c2819481eb061407a40bb830a02ea0d2ca2116e62da43748b6e82f70b0422089f482eb061407b801b2356065441541078a8a00b412c40cd92ea1e82014c185064e00a41b380cd1622) (q (ReplayFast.packedGroup 6 0x22cc09a841701fa00447bf8f3505f20a32008c0ff025e3c54791807f0a56154400841358cb243ac843833321ed049e1db8627012a4f2a08ec1e1195503161e880c50e52047402586c3015a298a08ec27b148e10ba062c04b07d2047a05ec62705b612bc25981f723de1d12025c3e900960f9c12c404b88fe0054025409d817a0472025c04b018a012c04e828881fb442487f90f521d23c6c07e9084813b0f9c04e812103da0efc12d82208243027c4b1818282330074060411799a21104666408385ea020a08ac0490ba5044e24f88f4820700747e040fd9a2a10543cb87f281db0c9c0ff806881d7096c53140e988f60172070c20706723e5204ac58b01d5017e5b58b73003a03845b08b6f00be2dc404a8abc80bf03845b080e916e62dac3378b6f0d1a00746d9871523861f6443c868b0ade145c21c865300be12e44b68b7501d7001415d40e196e62af40758a21003a2dbc0708b710e42162c1fe8b69034a10f40398bed077e2d42070c0eb14422ccc5b98abd05fe11045a38bed01c103ae5b58b73157a03a448c891d01de03dc5b88b6f00662d0c21d40e9957a0ce45b940e1a3c62d4206ac13b27a5033600a824e817700142cd40938002445c13e908c810300d450e407f9dba3ca40818f1680df03f41b6406b8d52105c4788a210f4a2a32027ce3f0a95009600088128043456c1294019804a008432292b10032013c10a811506320c3c127404f8042013c0378311063610da027c6d3004a1b2c36c8021010211fc33280890c8a08c439a8975009e0c9c186825301121bf407b8645046215bc1ee818f027e165c02a85a70d1a0384325404f81121a5c37e80f71cd20c8c2b2805500d2221a00cc47f003a0094040848301de008432292b10db61b4c36c82310d6a1be400c846d22fa2d04027866500fe01ac5b98abd067206cc188806f0e6a090203fcb411efa3dc47af853323d616443f3885d14c61712035c1b70242421c50c910e809f1be47e68fb31e6a3f0c2998a18803319149588025090608c40358019012601fc027406b804a0204010864525621b641188653019a0d3c1b182d503ea25dc03582050175033601280210da6165c040836880d71ed419a82c90f6a01aa012c6db0db2012406683690c8a0b8c0128c0d0156008406a91e304d503565318bd916662b445ea811917a50336066836300d1033636c80ab0092194c1b1834f0592095c531806b803a2ccc5688bc302a201ac17e4021804236941b1834f06ca1b6c0d886d9067e0334194865f04ce2f52066cda506c62bba010c0211b4a0d8c1a783650db606c48af86d9016202ac577833f05162ccc07b80d502a23f6c7e08fdd0c162fe40ae8bca804319141708da51afa00840d080aa804336941a786d914c619943228da506c60d3c1b292b10da61b2c32990510042082400e8bc3174e22ac5ec402185c200846be823102260cfc06688af049d02ae02480c680cf4ec4810405381ee006c4b7404d88662d22024c0490db20d9c0268c91009a014c024808106ce02143298067192a01a43e88c8c80cf02041b388d4809b02ac033804d13ea0cdc670404d809202ac033804d01020d9c04286530a2e33846d9866900dd03965ae8776819f2d740f440cb96ba1cda064cb5d108d02ae024836700ce02040428611009a194c03786691b66332a037c6d30d9603d2033c08100a6000403786c30102019c1b38049155a000419a80850ca61f44055893517d102ae0408a3a80df0d9c0248001066a014c0408aad010a194c5e48a35179611043ed4067800223ea029c277009b01341b2806700a6156c02486f70dfa020400d897902ea0c1422883e700aa01ba04cc13d0599019e02480810036014c2ad806680a70124040801b00a617cc033c5ef1055014e029825907d2014c02a83670402019c02986fd06ce02ac0ca85ed09860262055c05304a20d9c2b2809980d20a2a037c06f0e521392037c3cb1191019e029805506ce1ad40d6825104b20d9453f8a6307d228a419a8a63218e435483e8f6f0dea07ca029c04d06ca0124040801b12f20c141b3866503ce014c53183cb0599018e21c816c80a70124040801b12f2014c0408f5306ce0154394845109ca155a029c1cf038e02041b38627067e0fbc1298963013e0b92028c051026a404a028c043007e3f0a026c6db0093134402880490102006c026806300a61c742c5825104b2019c13a820300aa0bda029c04d00920204028836700a5018e90d8049009a020402883670036198409c805395c60bda026c04d00de074c040804900a20d9c04c8ae308a21ca4866854b06690136026806f03a60204024805106ce026457183e900c5013603781cd038a074c040801b009201441b3809915c6013407280bb00a6093c12c831900c611d499d83e30a821c3a031c069112101360e681c500a20124029804900a201bc90d806306ca074c040866106ce0264571826b015609c402682008157116c31a406f80a2026402480ab0daa07140e686cd01960944108806f009215ac076406f80de020400d831d019202ea031c1cd038a018a065c53d01322114065406380c605c402940cb8156020404c801b2392091407480c981ca246a055c36501320204228805106ce2b8c3948587022d0266024858b01321c74746928a81330d94024805101020d9c0d680550cc2) (ReplayFast.packedGroup 6 0x283c6ac82a501be00ac04c80df026e12e406d402b99223324092802a826f005c094843901ee2d3c4048c93026e13aa08dc01706e500a67e6902105e6435200bc01701120fb408783e101de007408d83d70051046e0118089002200741f080f701de05ec19c8f13218e0f5c15f865c8053438c790911321de01640bb4017843e022400b91bb0236043c21c80f70052005419e8af500e242ac5314017830a004400e80170222087c0878089087203dc0148015067a194c1e288ff02f604945f684e918b506161f68ac8830701ac00a41378bc2305a08ac049022a435421c80f7026d00ae015843f14a10576008815100bd04de16082cc82030e2c3ec887907510336044806b0199038619e841a818b0e7c35140b987ba02b2004c009017102de2ef81c0810b02147d2406b87e20fb429f858300d602dc1938069018a057205bc06b020207141f883ed016e087c5a181a7027902de03581010b1607141ee853f0ca615bc09480b7192a324433a89950d122e940c2887f107a13b425c869b0972324431d8641032102de03581290202162c0e2801d07ba14fc329856f016e25cc3ee8ccf0fd22714665883d174a061491385d90972184c34d817a80d7162c0e2801d0ca615bc0d5806b265a1a2444087df04862ae48e18a8c80d706ac070858b038a0fb41ee8729267e06cc29f85830ade004409b821d0e524cfc0d9837d0ca64cb4344887f107a21d4159846d003611ec24181b700d60d840b3866f022e083c06880cf030e01e40ec869315ea473447980c8826f00441be8653265a1a2443f883d0e5211b400d805f08f604dc0db806b02ce045c06888f7019e061c0c68079198103860d5858b038a194c2b7932d0d1221fc3b281cb067a0124008818300be059407041cb83560d9c02f80110906054408141ab8022162c0d581c480d72a2454681cb0cde01ac67541cb95262a3420b81f0838b00741f6804e83831c4430b41bf8aa60e020ddc6730ab2124a080c58b020106de65d8a89088232e20d9cc2b185a110452640dd8976214206dc21b03ee036c06e891b03b106b6285851b0b421fda016c17d021e00b20d5c3392659043e07b810f0ba500ae2f0802a834b220c3cc829882ff012c1f940ab81ee02aa0afc03700863bca045c03717c100e604580388103010c04040bd8d8e096205bc387058902be00080ae800b0f7c1f7815f009205fc240814b00e638fc07685d3017a07fc00e8005022602b405b415f808e05fc24181af003a057a0bfc481005902de03d8685058e02da0bdc22317b1035e41c88370ec21db40bf81e30375004600e8011161a035c57f817b2692485a0bdc00502f6086c0d6801d01ae2bfc4fa8b0c82f7281c58780d715fe05ec58640d795a22c340088b13000a2c3c06b8a0724a6017c0d281ab15c906965688b0d00222c4c0028b0f01ae281c929805f0a02069206bc011162600145878ad1161a087c0d680d700be0d8457c828110ca478c57240d7841a13042dd80d70dce2cd20d6cb0d000a10e493f84ee835700448f183610501069643281a4834f0abc08f41a586c22be2008c005161e053c57f8b0d002205ec50340119622012402f8b0d15a2053c57f8005161e1adc3ee883d003a06fc90b89f5161612e458486a508722b440a78aff000a2c3c024805f0d6e1f6441080891622069433788bd0ade00441f983bb091e114c259847109110696586814f15fe194c00e8b110d422c220a7c005054e281c002801d161a012402f814f15ca478c40b8ad10052031c492414f940e001458782ff15a10016002814f06ce017c07b8a0715a202d40638363003a162c58881a50db2298c00581c9060906967a182b51efe280417c8f6f08ae3cd20a7cb0d029e00141b081590501068620c8232829f2c4c02f934915a21abc41b876d01ee281c0028721003a02d4582932b03ca2c1c0a785eb171900160d2858b161a2bfc07b801d0342001438e8893058e27d20d2caff161a1c6c2c580f7140e00748e187dd107a145c44f8439160e17ac5e081a195fe03dc5038b13162225845844197803a06561f0804e830b1cd45d2418394ba317c2208c6082fb0f8400e81758022013a0b8c36b00920da20b7c3ef009d045607b811482db408c88b90e506ee3dfa0afc2ad01060bac81140398e863d2401c8fa482bb087c8e88697028239a412786ed0642070207ec0fd0efd056619e81fe82af026c4504155887200420a4c53504bd051e00e804e827f154430286028273068c3b5404f809e441c241847f0271013e80c804f09021e2a027d0190ca61dec027901905ea433486e865306060fe47bb811f005a0ddc882404f809e40641f4877b0273437480c8fc705da42ec322801923fa2bd49d8854b0b260c1a027c08907d204e4016804f119104e6866855f20320bd409c40ed809203b42e941398906441a09ac8c716ed04be81082ef2185049e0a8865681fb19ac34886550e1203246a940c580320a5205ec8050c45025602188d0810b010401f919c80ff0a1c80b4011818a11e423583d107ce0ee41db801119f6306c2f581f700fe09bc313407f99b603dc00d852122fa01e4732850280230f442358479018a0f9c05e80c507ce189c1e8804b08fe11ac2408479003a03141f483e7024e0edc04a85d50b1a03dc00d859b12de04f48b485b100f617ec95580850d0a)))) (q (q (ReplayFast.packedGroup 6 0x1f044108761012e00749c0809d18a2038c75b8c03152a07ec02b81bb109201dc09592c7018a1aaa04ec097182e02246488109003a09740664097823e324c0448c911326265c00e80110bc203441be82171bde02bc17f8609159e02c441a884100ea01dc3d191f511061644047809d012e042c1d2409d81ca032c727809d0f21042e068818b03120692084c45d010a043a080c111010a04f207ecfa105ce3efa074c47901d103de00291aa81eb00145c040f3a48a00149594061800a2aba006c00d00c101a608b806880c7005c03140d781ce033604c804e8163110426c810a815f110408640ad80be2f6405a80b0802f001401e8049003e1bc400e80d7005a24842b5804f022203340738017015a29a407e80af0225035e016890c817300140e440b38662040204ac7b102710216225805481030fb405c407b812a020404240458092007a00dc01d005a04cc00d804503922e0407b80bf01790116099801b00f6112c00f81c7039e02fc19f812101e60424129402380a641b200dc04b003e01240e381d703a61c8c00d8099004612240228193096a068c1a980c0808b012c00f81d303ae12240e78a79084e096c0a280b3095203d418b80f702e5008e04c84390096007c02481d7064e00440228ccf1996334c05882171d2e0d1464a8837004621c4662933317b101163298327008a32e474b8bed191a0cf462d404585664d3c43f887710fa20f4438886924223324666864d17a9006e099804b003e01240eb81d3005a0c9c0278063019a048c008801b056604d43298af5078247341dd846302fe035c0224135824619bc01683270912114c6fa93710eba249c40f91ff10ea181415e41338096007c02481d703a60c9c2b7806b02660fb40278489019a048c008845305661eba099c04b00d6017205bc26326cd019e03390e2802b005405b4129802a3cfa00bc0170359048e00a81b6823f0054121411d802a35e208dc0150681046600a812280c700540314079802e01e208ac015082d044600a86c2821f005446a4045802e0112084c01505c9041e00a889681fb005c41540f7802a12b2073c0150e51035e00a8b3e819b005499640c7802a2a32058c015152102ae00a8ab0813300542284089802a29ea043c015146d01a600a8a92806700545454023802a054c1c9801b033e01240e983ef07da008c1e18af5020a492c3c64023802a0e4c2ca81530342074c08c401b802a00b400d801f039e16540e9802306c20e540d09185002a030400086c31049008e00d801f0b2a05c40848405002e00b419f80e7031e152200fc015018d006e00a80c708da4dec25888f11252492c00a806b010e05c415188b4802f006c00ac015043601a200ac017003a0044044801f002a194c0118b43199632440c08cb8804703dc04c80230cea007c019843b002202c419387e9101a0b0a00bc011002e32f400b80ab1686017c1168c94802f017c109801f006602c4193801709da054406b40178156022400f80150ca6060c1938017098212f445a83c90776033465f8cb7136619943318525080a05aa066c713078102ae00f8089030600cc08383bb01ee026441480150ca60c9c3f48713078202aa034c01f005a026404480170199008e00b8089043e007c01681a7168604f404c401f804601a400f40238132022400b821f004600f4066c6970282069c0dc813c803f007c0aa8098803f043c0198ac901fa007c0008089002e1a5c06681a7051628bc12d8561043e028414f828506e6502436d86d303be1b8423b85ad089d03f607b8bd7013203f49d890390c1623d2055c09901ee1d22005c005015601ac07b801b001617a42f3882a8157162c03d83e100ba162c0028aaf235611f42c5800506c607240058305009202ac02f814f02a2040c13f889c804f0df43d1881f0c72159c11c802726e21e4406581330e65041e044801702fd03f600e90c681df16cc07e40eda03e3fbc810901301b718145f040d9800a002a05bc01d199602dc54640bf87e20fbc03d40bb800a349a05bc7c30ea901ee002862680ab00149404053860204d201ec5d3000b00f42a18004807b036c05b801d005a00f407680bf219203dc03d81ff0d0a01242fd85d52796168483e90cb082a0044199811d195d001606d801d02fa10e405f80f7005a16141f9800505ed00f601e80550bda186437b86ef01b610e405f80f7005a05541f980050176014c2a180d8807b03dc06380db087202fc2fd802d003a162c566815500d200f206cc2510136245a05bc0db087202fc2f58c1b0b1618ac38e80d8807b3dbc863803d016d036e06d80df87de051a06dc147005a187c12c4037a21a437c78e803721d619b486f40bf87be00b448a40b7a192434c33690c6815f041c34180ae813b05840b187328133005c0a340338112005c08f402b861e0f1200bc0331996005c008802b00be19f465c4033803a02642ae8017802e32440198010805701240154033802e03dc6498213087237bc41d8869106a201c3d1809d0602007400b808901de01a42268c95132e264c64580b70ade2cc460b8639150a00cc2b3409d802e10e413c8c94805700740158099802e01a2015c017005604541b9402b802e043c21c811b06d60674015802f11360264118822f139216ec47f4099817e044400b809d067d00ae00b8129021e022421c80f70e5a) (ReplayFast.packedGroup 6 0xb6400684f30cb6120c8114009805e00240168003009e18140024009805a000c027802f02fa002403d802904a60034323856305620c340de400d805a000c302832723d60b6430187e30fca13ec2a7854d102a1cac40884f30cb61c24343800d10fe21d441e846d2456104c1a68443042e13b406e86b9019235fc22f8e24805f05f4004802d0006438437184c900322bd49d893610b261b42014c17d07e500160028bd6804f00141114023800a0b0200fc005023100565fe88a70155003e002800b007a003c193801d0006049400a8111003e05ec011865b010e085c3e88bd08047001408880e0803f0014088803d003a000c09283270a2e2f0a00ac005001600f4007801d0006049400a880913ea485c03484b909821afc25d85bb00be006c0b8800d1986076c1ab8490802b0014005803d001e00740018125064e05ec00a843900d2039c32d8eb900be00340e98361009a076a00ac01d009e001404c8413001e00740be800b007a000c0a6801b0ac6298c37a808107de0f5c1d99361004a1f8c39393b70d32002480a400f800a007417b814b001600f4001812502f61c3423e801106722afc03488d88017007400a8049003e002c011847d001240740078f4280470054024800b0046007c23e8011067202b45388f788047007c7b7847d001e434200ac005002e012400f801508f2053401c801d0c860ecc3f18727004602641f783ed07ae104c06184c9276e1a62011c005002e007c027805f0022049c0884015803a012400f801509120b5c0ba4015801601246fa8355124e003e32f805f020e12f405a803280170074007846f0015003e35284cb26f612cc0b881eb0e3e0e5c016893e8017132c00580c127aa0252005c00b002e003c321400b800a132c06082f703620254016830d0622046c49f866104e2002c38f8171022206a41db804f00f20f8c1e78694801f132c49f871f02e24dec006819b237a0c040018531075a1f8c8b5800f02ae08e41ee8698801f0eac001800d0a620eb43f1916b0602014426481571c9e036c0b780c2801b003487282f7204600b4001837700363dfa006c3e705ee00b40018007204600fc060911507a20f841f490f1009e01f49df8f7f04a6024c04d81bc8017001406b400980120fa40178247049a0f7c016800300160a1c2b193611ee600347ab400b80120fa4017824d07be00b400193b11ee2438486c803b277e05ba004c02d005e0024005848127623dc2005c4810012002c0018a7d0f0a2174329837707f611f4461888d00b641fc9ea90da8017000c005848302da0f9c88a807d0329002e2418f7e8013002424185548013000c143800905ea3dba004c653000600249b08025050e0ad400188e309021ed406a8f710286014c7ab400980060a1c035855505ea0ad4007935e8007001481080030902438c0218483222e0024790804705ea04bc86a81af049a091c024911320da0fbc0df804f0cb601a2004c0730016096400a800b2226000c24191170012298c01390e3025e1ed406a80230285009e24080028013000c2419117002a3df481080350016444c67f80670f0e1d2c1f0806f0012029a00ac02f0005003e0178a630f6a05c419e814280170f9c2b783dd002a43ba001c003222601ac88b80371f99000e7e68003006e445a001d0210062438c01493b111fe1914005800f091a0c341ac8003144d003e007864e8017009c0188029001e3c847be87b50016123483640278062003c0148f211f9a408417c911711fe191402a802719fe01043da848c80ab006c0144041806209a400790e31e42499c8364031a0423f3417c847f222d003e1f88fcd07d20fbc1ef8029009e43bc01b91170062091c83690211f9a1f8c3f6872722d61e240078239279e02dc87d8301051e23fc382833f0c8a0cf41c98d7d05be027c094403785f24082018d0e31f9a01048c8911700d6444c13483b2804f1e1c3f58b7721c50056889805921c601ac88b85371a46408417c8fcd025e0fb409d84e700dd002e2a980f101f603fc0188057044e38bc13490e307360e044358be1096e1c443f1916b1c9e08dc0b2931110ce21b43e080cf153204c40464005817e237c00d858b000a02e405f806d11bd001602a83e1010a002c0318327003a02fc02a84390b160014382889b01ea1ce405e400b80aa0f5c002801d00ea09a40318327006e03a402a84390bf6002c0138517018e30ac2c580d90bb20214030807501ee0054665865301660dd443140378bf6162c00e80bf00c60184038805d01d211b407c803680e3015421c85fb0b16007405f8063064e018402e80e9090600dc93b811500e208740138517012101c6031805d15ea222c1ad81d904e6015421c800501d601c4166407580c6006c03a8077003a162c475407780ea01da038c08502b204f40384077810a04f40cb40758b1602ea031c0850b16018c06f88de804f022403b80851916034c6488109042e264c4cb801d012e20d441d85d723be4b1c0188073002201d464a8027182e023c07982a0811f01dc00e89971326324404482170212021464580d3012e20d441d85d7258e477c0188073002201d464a8027182e162c0364027900e1e8c95d8639150a023c11a8027071e212a04bc089192204244708c9480ef32540088c8d02ce3244044810919261c5c10b84f11076175c41a88071072)) (q (ReplayFast.packedGroup 5 0xc9c0188027003e00542208021009e2ccc1f6821d06c2001c2fe839500120f5c1f0801904a6003403d802504da0e742a883b3003611543f1822b01dd00560078001002a2b62010c0011d7229b456e401582a22ccc1b083da8027003c0008005005200540098441109a008a009c001000a005c56c8baf0656004c010860b004715ac0114029800a0ae401580090ad6243400783bf005100ae018806b05ed00a61478254802b478c00a4007800e407a013c0071b59009600390128047001c81a4021800e40e200fc0071f41006e003900e8033001c7794013800e4042006d015000f0024003825900d6003404182610025001e0188007003a0034060806b0dc5001e003801d001a00c400d8646800f00c4016804b08fe00040048ed7278e1e1442e800d04c2056c06080070c0e0bbc79b81490cb6170a006c17d0062007c011806b00420e4c006839500320f0c32292b10012094c19e81c3036a0a42010c06b00120082011c01f00d6002412c401f80024ec400e8642803700049d8401580022e5a009c0310205003e000801e801b07f4015400580020012004c0df02020006013803d001a0004004828500360022006c0090036003c0358009001a0a2a007c06b064e00240258001090601440048001000609641f783df009e0034368830b027e13fa006c0a1023a0962004c00f004e298c00480a5090611ec236835106b6028c0b440098002004c004803300620302004c4fd0012000400180130aaa1afc0cc83508013004c2aa802700020024006801510dd0026009855500121a0c1f88d268027008c27e84830cae000400985630dea000c531847b08da0d448f582f30fc63d0c80d87ef102a0ba40968499005e4f5401440238906195c00480010026158c37a8003048e00cc01782ed00d603b40b74009801200c432b4009804a00040018027002205e49af8033005e00d4178855500d611ec004835108da10e49bd816906c2008a01aca63004e0dc40a58027000203040b8847b15ea0874082403394c6009c3da875906e2050c10e80a8805f000401740318906003a017d00f050e3db2009c3e10002004c48683e70011004e486800100060fac1ea82471a4e0f94027801300521c141478031050e40540178fee80633dcc7ab802f8cfe3422014c00100fe3dd2009c001009e004c1438f731eae01946844013809e3d0c80a80131fdd009e013804902b9009e014802f0002040c013802f00020bda017c02d0052011432b40298906002a013c01901f9003600b80030092009c5fe4009805a000c027817d005200247799013203e057c302808b1fde407c0168003202647ac3f2872b0c0a) (q (ReplayFast.packedGroup 1 0xc40a8801e800f003c002800100260cf40018ad917ee2fd45d7820f00921c44599815103ba194c00540038002003c00280170026007400185b9067a) (ReplayFast.packedGroup 0 0x1010e0044002800f0002004c0018007088203840248b33003a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33881 : (runProg 6 (evenMask 217) (s33881,get4 s33881 0) p33881).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H2_R1.H3 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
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
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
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
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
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
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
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
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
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
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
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
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 30] (by decide))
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
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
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
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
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
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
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
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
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
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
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
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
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
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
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
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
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
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2468 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2470 := (m.upC 47 0 [45, 63, 15] (by decide))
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
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
  have Z2517 := (m.upC 48 0 [50, 16] (by decide))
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
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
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
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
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
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2983 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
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
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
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
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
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
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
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
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3911 := (m.poolC true [21] [16, 32] 1 0 (by decide))
  have Z3959 := (m.poolC true [47] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4049 := (m.poolC true [11, 13] [16] 0 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4085 := (m.poolC true [11, 37] [16] 0 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4153 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4269 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4271 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4297 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4299 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4601 := (m.poolC true [37, 44] [16] 0 0 (by decide))
  have Z4605 := (m.poolC true [37, 47] [16] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4709 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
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
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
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
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 26, 44] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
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
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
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
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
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
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5878 := (m.poolC false [5] [30, 46] 0 1 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5887 := (m.poolC false [17] [30, 46] 1 0 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5914 := (m.poolC false [33] [30, 46] 0 1 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [30, 46] 0 1 (by decide))
  have Z5930 := (m.poolC false [40] [30, 46] 0 1 (by decide))
  have Z5938 := (m.poolC false [45] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5946 := (m.poolC false [53] [30, 46] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6113 := (m.poolC false [9, 23] [30] 0 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6177 := (m.poolC false [17, 23] [30] 0 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6296 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6376 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6377 := (m.poolC false [23, 40] [30] 0 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6393 := (m.poolC false [23, 53] [30] 0 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6645 := (m.poolC false [39, 53] [30] 0 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [20, 23, 40] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [20, 24, 45] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [23, 24, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [23, 24, 40] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [23, 34, 40] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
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
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  intro h26 h38 h82 h84 h86 h88 h90 h94 h100 h102 h106 h108
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u30 := (R u94 Z1500 94)
  have u36 := (R u100 Z1818 100)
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
  have good : Claims4 f s33881 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3666,(R Z7194 u82 82),(R u1 Z3 1)⟩,⟨(R u79 Z755 79),(R Z4738 u76 76),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R Z1894 u38 38),(R (R Z5434 u38 38) u102 102),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z2865,Z6310,Z2865,Z2865⟩⟩,⟨⟨(R u100 Z174 100),Z3864,(R Z7402 u88 88),(R u100 Z174 100)⟩,⟨Z1088,(R Z4855 u112 112),Z1088,Z1088⟩,⟨(R u108 (R u106 Z2177 106) 108),Z5684,(R u108 (R u106 Z2177 106) 108),(R u108 (R u106 Z2177 106) 108)⟩,⟨Z3082,Z6562,Z3082,Z3082⟩⟩,⟨⟨Z368,(R Z4110 u76 76),(R Z7548 u88 88),Z368⟩,⟨Z1341,(R (R Z5008 u76 76) u112 112),Z1341,Z1341⟩,⟨(R u49 Z2518 49),Z5914,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3260 127),(R Z6760 u82 82),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R Z589 u44 44),Z4468,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5184,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u84 Z2680 84),(R Z6114 u88 88),(R u84 Z2680 84),(R u84 Z2680 84)⟩,⟨Z3488,Z6970,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3719,(R (R Z7213 u82 82) u88 88),(R u65 Z25 65)⟩,⟨(R (R Z810 u76 76) u112 112),(R (R Z4759 u38 38) u102 102),(R (R Z810 u76 76) u112 112),(R (R Z810 u76 76) u112 112)⟩,⟨Z2002,Z5461,Z2002,Z2002⟩,⟨Z2899,(R Z6372 u88 88),Z2899,Z2899⟩⟩,⟨⟨(R u65 Z226 65),Z3895,Z7433,(R u65 Z226 65)⟩,⟨Z1171,Z4895,Z1171,Z1171⟩,⟨Z2312,Z5744,Z2312,Z2312⟩,⟨(R u127 Z3151 127),Z6608,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R Z403 u88 88),Z4158,Z7631,(R Z403 u88 88)⟩,⟨Z1390,(R Z5048 u76 76),Z1390,Z1390⟩,⟨(R u113 Z2537 113),Z5980,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u127 Z3299 127),(R Z6804 u88 88),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u79 Z656 79),(R Z4532 u107 107),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5325 u86 86) u124 124),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2732 113),Z6166,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3531,(R (R Z7039 u82 82) u88 88),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3764,(R Z7250 u82 82),(R u1 Z44 1)⟩,⟨(R u84 Z951 84),(R Z4796 u86 86),(R u84 Z951 84),(R u84 Z951 84)⟩,⟨Z2050,Z5500,Z2050,Z2050⟩,⟨(R u113 Z2943 113),Z6420,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R Z294 u86 86),Z4006,(R Z7498 u88 88),(R Z294 u86 86)⟩,⟨Z1202,(R Z4916 u76 76),Z1202,Z1202⟩,⟨Z2364,(R (R (R Z5807 u38 38) u102 102) u112 112),Z2364,Z2364⟩,⟨(R Z3199 u30 30),Z6664,(R Z3199 u30 30),(R Z3199 u30 30)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4282 u86 86),Z7753,(R u65 Z447 65)⟩,⟨Z1447,(R Z5087 u86 86),Z1447,Z1447⟩,⟨(R u113 Z2570 113),Z6028,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3357,(R Z6902 u82 82),Z3357,Z3357⟩⟩,⟨⟨(R Z696 u30 30),(R (R Z4610 u38 38) u102 102),(R Z696 u30 30),(R Z696 u30 30)⟩,⟨Z1785,(R (R Z5361 u86 86) u124 124),Z1785,Z1785⟩,⟨(R Z2776 u38 38),(R Z6200 u82 82),(R Z2776 u38 38),(R Z2776 u38 38)⟩,⟨Z3575,(R Z7083 u88 88),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3817,(R Z7291 u82 82),(R u1 Z104 1)⟩,⟨Z1039,(R Z4832 u107 107),Z1039,Z1039⟩,⟨(R u106 Z2115 106),(R (R Z5622 u38 38) u102 102),(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨(R Z2986 u42 42),Z6472,(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨(R u79 Z335 79),(R Z4051 u76 76),(R Z7528 u88 88),(R u79 Z335 79)⟩,⟨(R Z1285 u90 90),(R Z4954 u76 76),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z5835 u124 124),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3232 63),Z6728,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u15 Z513 15),Z4320,(R u15 Z513 15),(R u15 Z513 15)⟩,⟨(R u94 Z1529 94),(R (R Z5139 u38 38) u102 102),(R u94 Z1529 94),(R u94 Z1529 94)⟩,⟨(R u113 Z2624 113),Z6068,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3434,Z6933,Z3434,Z3434⟩⟩,⟨⟨(R u15 Z729 15),Z4706,(R u15 Z729 15),(R u15 Z729 15)⟩,⟨(R u108 (R u100 Z1855 100) 108),(R (R Z5395 u86 86) u124 124),(R u108 (R u100 Z1855 100) 108),(R u108 (R u100 Z1855 100) 108)⟩,⟨(R u63 Z2815 63),Z6246,(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3620,Z7130,Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3683,(R Z7199 u82 82),(R u1 Z8 1)⟩,⟨(R u15 Z760 15),(R Z4743 u76 76),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R Z1918 u102 102),Z5440,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨Z2873,Z6328,Z2873,Z2873⟩⟩,⟨⟨(R u100 (R u84 Z186 84) 100),Z3873,(R Z7408 u88 88),(R u100 (R u84 Z186 84) 100)⟩,⟨(R Z1097 u30 30),(R (R (R Z4870 u38 38) u102 102) u107 107),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R u106 Z2187 106),(R Z5705 u124 124),(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨(R Z3095 u44 44),Z6572,(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨Z375,(R Z4118 u76 76),(R Z7554 u88 88),Z375⟩,⟨Z1364,(R (R (R (R Z5023 u38 38) u76 76) u102 102) u107 107),Z1364,Z1364⟩,⟨(R u113 Z2525 113),Z5930,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u63 Z3265 63),(R Z6779 u88 88),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u15 Z619 15),(R Z4490 u107 107),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R Z1627 u30 30),(R Z5189 u112 112),(R Z1627 u30 30),(R Z1627 u30 30)⟩,⟨(R u100 (R u84 Z2689 84) 100),Z6124,(R u100 (R u84 Z2689 84) 100),(R u100 (R u84 Z2689 84) 100)⟩,⟨Z3496,Z6979,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3735,(R Z7220 u82 82),(R u65 Z30 65)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4765,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2013,(R (R Z5476 u38 38) u102 102),Z2013,Z2013⟩,⟨(R Z2909 u88 88),(R Z6388 u88 88),(R Z2909 u88 88),(R Z2909 u88 88)⟩⟩,⟨⟨(R u65 Z237 65),(R Z3976 u76 76),Z7467,(R u65 Z237 65)⟩,⟨(R Z1179 u88 88),(R (R Z4899 u112 112) u124 124),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2319,Z5751,Z2319,Z2319⟩,⟨(R u127 Z3162 127),Z6624,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u1 Z411 1),(R Z4176 u112 112),Z7650,(R u1 Z411 1)⟩,⟨(R u26 Z1395 26),(R Z5055 u76 76),(R u26 Z1395 26),(R u26 Z1395 26)⟩,⟨(R u49 Z2542 49),Z5994,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3319,Z6856,Z3319,Z3319⟩⟩,⟨⟨(R u79 Z660 79),Z4544,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5344 u86 86),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2743 113),(R Z6174 u82 82),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3540,(R Z7046 u82 82),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3771,(R Z7255 u82 82),(R u65 Z66 65)⟩,⟨(R u84 Z1005 84),Z4801,(R u84 Z1005 84),(R u84 Z1005 84)⟩,⟨(R (R Z2056 u36 36) u38 38),Z5507,(R (R Z2056 u36 36) u38 38),(R (R Z2056 u36 36) u38 38)⟩,⟨(R u113 Z2953 113),Z6440,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),(R (R Z4016 u38 38) u102 102),(R Z7503 u88 88),(R (R Z298 u86 86) u102 102)⟩,⟨Z1235,(R (R Z4937 u76 76) u86 86),Z1235,Z1235⟩,⟨(R (R Z2374 u38 38) u42 42),(R (R (R Z5811 u38 38) u102 102) u112 112),(R (R Z2374 u38 38) u42 42),(R (R Z2374 u38 38) u42 42)⟩,⟨Z3208,Z6696,Z3208,Z3208⟩⟩,⟨⟨Z455,(R Z4294 u86 86),Z7779,Z455⟩,⟨(R Z1469 u30 30),Z5094,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R Z2593 u82 82),(R Z6036 u82 82),(R Z2593 u82 82),(R Z2593 u82 82)⟩,⟨Z3375,(R Z6907 u82 82),Z3375,Z3375⟩⟩,⟨⟨(R u94 Z707 94),(R (R Z4618 u38 38) u102 102),(R u94 Z707 94),(R u94 Z707 94)⟩,⟨(R u100 Z1797 100),(R (R Z5369 u86 86) u112 112),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨Z2781,(R Z6212 u82 82),Z2781,Z2781⟩,⟨Z3589,(R Z7091 u88 88),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3829,(R Z7313 u88 88),(R u65 Z118 65)⟩,⟨Z1064,(R Z4836 u124 124),Z1064,Z1064⟩,⟨(R u108 (R u106 Z2163 106) 108),Z5629,(R u108 (R u106 Z2163 106) 108),(R u108 (R u106 Z2163 106) 108)⟩,⟨Z3018,Z6490,Z3018,Z3018⟩⟩,⟨⟨(R u79 Z344 79),(R Z4070 u76 76),(R Z7533 u88 88),(R u79 Z344 79)⟩,⟨(R u26 Z1291 26),(R (R Z4962 u76 76) u112 112),(R u26 Z1291 26),(R u26 Z1291 26)⟩,⟨(R Z2475 u44 44),(R Z5863 u112 112),(R Z2475 u44 44),(R Z2475 u44 44)⟩,⟨(R u63 Z3247 63),Z6735,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u15 Z524 15),Z4352,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R u94 (R (R Z1547 u86 86) u90 90) 94),(R (R Z5157 u38 38) u102 102),(R u94 (R (R Z1547 u86 86) u90 90) 94),(R u94 (R (R Z1547 u86 86) u90 90) 94)⟩,⟨(R u113 Z2635 113),Z6088,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3445,Z6944,Z3445,Z3445⟩⟩,⟨⟨(R u15 Z741 15),(R Z4711 u112 112),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u108 (R u100 Z1859 100) 108),(R (R Z5405 u86 86) u107 107),(R u108 (R u100 Z1859 100) 108),(R u108 (R u100 Z1859 100) 108)⟩,⟨(R u127 Z2837 127),Z6264,(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3637,Z7157,Z3637,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3690,(R (R Z7203 u82 82) u88 88),(R u1 Z15 1)⟩,⟨(R u15 Z764 15),(R Z4748 u76 76),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1923,(R Z5450 u112 112),Z1923,Z1923⟩,⟨Z2880,Z6348,Z2880,Z2880⟩⟩,⟨⟨(R u1 Z201 1),Z3879,Z7416,(R u1 Z201 1)⟩,⟨Z1130,(R (R (R Z4874 u38 38) u102 102) u124 124),Z1130,Z1130⟩,⟨(R Z2212 u44 44),(R (R (R Z5721 u38 38) u102 102) u112 112),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u63 Z3125 63),Z6588,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨Z383,Z4130,(R Z7563 u88 88),Z383⟩,⟨Z1371,(R (R (R (R Z5027 u38 38) u76 76) u102 102) u124 124),Z1371,Z1371⟩,⟨(R u113 Z2529 113),Z5956,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u63 Z3269 63),(R Z6793 u88 88),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u15 Z632 15),Z4512,(R u15 Z632 15),(R u15 Z632 15)⟩,⟨Z1631,(R Z5314 u86 86),Z1631,Z1631⟩,⟨(R u49 Z2707 49),Z6136,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3505,Z7006,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3749,(R Z7228 u82 82),(R u1 Z36 1)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z4786 u86 86),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z2025,(R (R Z5480 u38 38) u102 102),Z2025,Z2025⟩,⟨(R u49 Z2920 49),(R Z6394 u88 88),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z247,(R Z3988 u86 86),Z7485,Z247⟩,⟨Z1185,(R Z4903 u124 124),Z1185,Z1185⟩,⟨Z2343,(R (R Z5793 u38 38) u102 102),Z2343,Z2343⟩,⟨(R u127 Z3166 127),Z6638,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u1 Z423 1),(R Z4264 u86 86),Z7671,(R u1 Z423 1)⟩,⟨Z1401,(R Z5077 u86 86),Z1401,Z1401⟩,⟨(R u49 Z2546 49),Z6006,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3324,Z6881,Z3324,Z3324⟩⟩,⟨⟨Z680,(R (R Z4590 u38 38) u102 102),Z680,Z680⟩,⟨(R (R Z1735 u36 36) u38 38),(R Z5349 u86 86),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨Z2753,(R (R Z6180 u82 82) u88 88),Z2753,Z2753⟩,⟨Z3547,(R Z7054 u88 88),Z3547,Z3547⟩⟩⟩,⟨⟨⟨Z88,Z3794,(R Z7269 u82 82),Z88⟩,⟨(R (R u84 (R Z1018 u82 82) 84) u88 88),(R Z4809 u112 112),(R (R u84 (R Z1018 u82 82) 84) u88 88),(R (R u84 (R Z1018 u82 82) 84) u88 88)⟩,⟨(R (R Z2080 u102 102) u112 112),(R (R Z5599 u38 38) u102 102),(R (R Z2080 u102 102) u112 112),(R (R Z2080 u102 102) u112 112)⟩,⟨Z2961,Z6448,Z2961,Z2961⟩⟩,⟨⟨(R u15 Z308 15),(R Z4034 u112 112),(R Z7508 u88 88),(R u15 Z308 15)⟩,⟨Z1248,(R (R (R (R Z4943 u38 38) u76 76) u86 86) u102 102),Z1248,Z1248⟩,⟨(R u106 Z2393 106),(R (R Z5815 u38 38) u102 102),(R u106 Z2393 106),(R u106 Z2393 106)⟩,⟨Z3214,Z6706,Z3214,Z3214⟩⟩,⟨⟨(R u26 Z471 26),(R (R Z4299 u86 86) u112 112),Z7830,(R u26 Z471 26)⟩,⟨(R u94 Z1479 94),(R (R Z5118 u38 38) u102 102),(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨(R u49 Z2597 49),(R Z6048 u88 88),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3393,(R Z6914 u82 82),Z3393,Z3393⟩⟩,⟨⟨(R u94 Z713 94),Z4640,(R u94 Z713 94),(R u94 Z713 94)⟩,⟨(R u108 (R u100 Z1846 100) 108),(R (R (R (R Z5384 u38 38) u86 86) u102 102) u107 107),(R u108 (R u100 Z1846 100) 108),(R u108 (R u100 Z1846 100) 108)⟩,⟨(R (R Z2802 u86 86) u102 102),(R Z6226 u82 82),(R (R Z2802 u86 86) u102 102),(R (R Z2802 u86 86) u102 102)⟩,⟨Z3596,Z7097,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3847,Z7325,(R u65 Z130 65)⟩,⟨(R Z1074 u86 86),Z4844,(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R u106 Z2169 106),(R Z5650 u124 124),(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨(R u63 Z3025 63),Z6538,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z354,(R (R (R Z4085 u38 38) u76 76) u102 102),(R Z7538 u88 88),Z354⟩,⟨(R u26 Z1298 26),(R (R (R Z4982 u38 38) u76 76) u102 102),(R u26 Z1298 26),(R u26 Z1298 26)⟩,⟨(R Z2479 u44 44),(R Z5870 u112 112),(R Z2479 u44 44),(R Z2479 u44 44)⟩,⟨(R u127 Z3251 127),(R Z6749 u82 82),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u79 Z555 79),Z4426,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u94 (R (R Z1551 u86 86) u90 90) 94),(R (R Z5162 u38 38) u102 102),(R u94 (R (R Z1551 u86 86) u90 90) 94),(R u94 (R (R Z1551 u86 86) u90 90) 94)⟩,⟨Z2652,Z6100,Z2652,Z2652⟩,⟨Z3455,(R Z6949 u88 88),Z3455,Z3455⟩⟩,⟨⟨(R u79 Z745 79),(R Z4720 u112 112),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u108 (R u100 Z1864 100) 108),(R Z5411 u86 86),(R u108 (R u100 Z1864 100) 108),(R u108 (R u100 Z1864 100) 108)⟩,⟨(R u127 Z2847 127),Z6284,(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3644,(R Z7175 u82 82),Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3701,(R (R Z7208 u82 82) u88 88),(R u65 Z21 65)⟩,⟨(R u15 Z768 15),Z4753,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1983,Z5456,Z1983,Z1983⟩,⟨Z2886,(R Z6362 u88 88),Z2886,Z2886⟩⟩,⟨⟨(R u1 Z212 1),Z3883,Z7422,(R u1 Z212 1)⟩,⟨Z1153,(R Z4879 u112 112),Z1153,Z1153⟩,⟨Z2302,Z5727,Z2302,Z2302⟩,⟨(R u63 Z3138 63),Z6598,(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨Z397,(R (R Z4153 u38 38) u102 102),Z7571,Z397⟩,⟨Z1381,(R Z5033 u76 76),Z1381,Z1381⟩,⟨(R u113 Z2533 113),Z5968,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u63 Z3273 63),(R Z6799 u88 88),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u79 Z645 79),(R (R Z4520 u38 38) u102 102),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1659,(R Z5319 u86 86),Z1659,Z1659⟩,⟨(R u49 Z2719 49),Z6156,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3524,Z7020,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3760,(R Z7236 u82 82),(R u1 Z40 1)⟩,⟨(R Z941 u20 20),(R Z4791 u86 86),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z2030,Z5487,Z2030,Z2030⟩,⟨(R u49 Z2929 49),Z6410,(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R Z270 u38 38),Z4000,(R Z7493 u88 88),(R Z270 u38 38)⟩,⟨Z1192,(R Z4909 u76 76),Z1192,Z1192⟩,⟨Z2348,(R (R (R (R Z5803 u38 38) u102 102) u107 107) u112 112),Z2348,Z2348⟩,⟨Z3185,Z6647,Z3185,Z3185⟩⟩,⟨⟨(R u65 Z437 65),(R Z4270 u86 86),Z7738,(R u65 Z437 65)⟩,⟨(R u26 Z1410 26),(R Z5083 u86 86),(R u26 Z1410 26),(R u26 Z1410 26)⟩,⟨(R u49 Z2550 49),Z6020,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3328,Z6891,Z3328,Z3328⟩⟩,⟨⟨(R Z692 u30 30),(R (R (R Z4605 u38 38) u102 102) u112 112),(R Z692 u30 30),(R Z692 u30 30)⟩,⟨(R u106 (R u100 Z1753 100) 106),(R (R (R Z5354 u38 38) u86 86) u102 102),(R u106 (R u100 Z1753 100) 106),(R u106 (R u100 Z1753 100) 106)⟩,⟨Z2764,(R Z6188 u82 82),Z2764,Z2764⟩,⟨Z3564,Z7072,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3803,(R Z7276 u82 82),(R u1 Z92 1)⟩,⟨(R (R u84 (R Z1022 u82 82) 84) u88 88),Z4826,(R (R u84 (R Z1022 u82 82) 84) u88 88),(R (R u84 (R Z1022 u82 82) 84) u88 88)⟩,⟨(R Z2104 u42 42),(R (R Z5617 u38 38) u102 102),(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R u26 Z2972 26),Z6460,(R u26 Z2972 26),(R u26 Z2972 26)⟩⟩,⟨⟨(R u15 Z320 15),(R Z4044 u124 124),(R Z7522 u88 88),(R u15 Z320 15)⟩,⟨Z1277,(R (R (R Z4948 u76 76) u86 86) u112 112),Z1277,Z1277⟩,⟨(R u63 (R u15 Z2417 15) 63),Z5829,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u94 Z3221 94),(R Z6714 u82 82),(R u94 Z3221 94),(R u94 Z3221 94)⟩⟩,⟨⟨(R u106 Z492 106),(R (R Z4308 u86 86) u124 124),(R u106 Z492 106),(R u106 Z492 106)⟩,⟨(R u94 Z1483 94),(R (R Z5129 u38 38) u102 102),(R u94 Z1483 94),(R u94 Z1483 94)⟩,⟨(R u49 Z2610 49),Z6056,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3417,Z6923,Z3417,Z3417⟩⟩,⟨⟨Z719,(R Z4692 u107 107),Z719,Z719⟩,⟨(R u100 Z1850 100),(R (R (R (R Z5388 u38 38) u86 86) u102 102) u124 124),(R u100 Z1850 100),(R u100 Z1850 100)⟩,⟨Z2806,Z6236,Z2806,Z2806⟩,⟨Z3616,Z7105,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z3860,Z7381,(R (R Z164 u20 20) u36 36)⟩,⟨Z1080,Z4848,Z1080,Z1080⟩,⟨(R u108 (R u106 Z2173 106) 108),(R (R Z5675 u38 38) u102 102),(R u108 (R u106 Z2173 106) 108),(R u108 (R u106 Z2173 106) 108)⟩,⟨(R u127 Z3062 127),Z6548,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z363,(R (R Z4098 u76 76) u107 107),(R Z7543 u88 88),Z363⟩,⟨(R u26 Z1308 26),(R (R (R Z4993 u38 38) u76 76) u102 102),(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨(R u49 Z2514 49),Z5882,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3255 127),(R Z6754 u82 82),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z579,(R Z4454 u112 112),Z579,Z579⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5168 u112 112),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R (R Z2670 u20 20) u36 36),Z6108,(R (R Z2670 u20 20) u36 36),(R (R Z2670 u20 20) u36 36)⟩,⟨Z3462,(R Z6955 u88 88),Z3462,Z3462⟩⟩,⟨⟨(R u79 Z749 79),(R Z4732 u124 124),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1886,(R (R Z5415 u86 86) u124 124),Z1886,Z1886⟩,⟨Z2855,(R Z6294 u88 88),Z2855,Z2855⟩,⟨Z3651,(R Z7189 u82 82),Z3651,Z3651⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3668,(R Z7195 u82 82),(R u1 Z5 1)⟩,⟨(R u79 Z757 79),(R Z4739 u76 76),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R Z1896 u38 38),Z5435,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨Z2870,Z6312,Z2870,Z2870⟩⟩,⟨⟨(R u100 (R u84 Z177 84) 100),Z3866,(R Z7404 u88 88),(R u100 (R u84 Z177 84) 100)⟩,⟨Z1089,Z4856,Z1089,Z1089⟩,⟨(R u108 (R u106 Z2178 106) 108),(R (R Z5696 u107 107) u124 124),(R u108 (R u106 Z2178 106) 108),(R u108 (R u106 Z2178 106) 108)⟩,⟨Z3086,Z6564,Z3086,Z3086⟩⟩,⟨⟨Z369,(R Z4112 u76 76),(R Z7549 u88 88),Z369⟩,⟨Z1361,(R Z5009 u76 76),Z1361,Z1361⟩,⟨(R u49 Z2520 49),Z5915,(R u49 Z2520 49),(R u49 Z2520 49)⟩,⟨(R u127 Z3261 127),(R Z6761 u82 82),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R Z590 u44 44),Z4470,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5185 u124 124),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u100 (R u84 Z2683 84) 100),(R Z6116 u88 88),(R u100 (R u84 Z2683 84) 100),(R u100 (R u84 Z2683 84) 100)⟩,⟨Z3489,Z6972,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3722,(R (R Z7214 u82 82) u88 88),(R u65 Z27 65)⟩,⟨Z811,Z4760,Z811,Z811⟩,⟨Z2003,(R Z5462 u124 124),Z2003,Z2003⟩,⟨Z2906,(R Z6376 u88 88),Z2906,Z2906⟩⟩,⟨⟨(R u65 Z227 65),(R Z3911 u86 86),Z7451,(R u65 Z227 65)⟩,⟨Z1174,(R Z4896 u124 124),Z1174,Z1174⟩,⟨Z2313,(R Z5747 u112 112),Z2313,Z2313⟩,⟨(R u127 Z3152 127),Z6616,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R Z404 u88 88),Z4160,Z7632,(R Z404 u88 88)⟩,⟨Z1392,(R (R Z5049 u76 76) u124 124),Z1392,Z1392⟩,⟨(R u113 Z2538 113),Z5982,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R (R Z3316 u112 112) u124 124),(R Z6805 u88 88),(R (R Z3316 u112 112) u124 124),(R (R Z3316 u112 112) u124 124)⟩⟩,⟨⟨(R u79 Z657 79),Z4534,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5340 u86 86),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2733 113),Z6168,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3536,(R Z7041 u82 82),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3765,(R Z7251 u82 82),(R u1 Z45 1)⟩,⟨(R u84 Z952 84),(R (R Z4797 u86 86) u124 124),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R (R Z2051 u36 36) u38 38),(R Z5503 u112 112),(R (R Z2051 u36 36) u38 38),(R (R Z2051 u36 36) u38 38)⟩,⟨(R u113 Z2946 113),Z6424,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R Z295 u102 102),Z4007,(R Z7499 u88 88),(R Z295 u102 102)⟩,⟨(R Z1203 u20 20),(R (R Z4917 u76 76) u112 112),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R (R Z2369 u38 38) u42 42),(R (R Z5808 u38 38) u102 102),(R (R Z2369 u38 38) u42 42),(R (R Z2369 u38 38) u42 42)⟩,⟨(R Z3200 u30 30),Z6668,(R Z3200 u30 30),(R Z3200 u30 30)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4284 u86 86),Z7766,(R u65 Z449 65)⟩,⟨Z1466,Z5089,Z1466,Z1466⟩,⟨(R u113 Z2572 113),Z6030,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3359,(R (R Z6903 u82 82) u88 88),Z3359,Z3359⟩⟩,⟨⟨(R Z697 u30 30),(R (R Z4612 u38 38) u102 102),(R Z697 u30 30),(R Z697 u30 30)⟩,⟨(R Z1786 u36 36),(R (R (R Z5364 u38 38) u86 86) u102 102),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R Z2777 u38 38),(R Z6202 u82 82),(R Z2777 u38 38),(R Z2777 u38 38)⟩,⟨Z3577,(R Z7085 u88 88),Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3823,(R Z7292 u82 82),(R u65 Z115 65)⟩,⟨Z1046,Z4833,Z1046,Z1046⟩,⟨(R u106 Z2116 106),(R (R (R Z5623 u38 38) u102 102) u124 124),(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨(R u106 Z2997 106),Z6484,(R u106 Z2997 106),(R u106 Z2997 106)⟩⟩,⟨⟨(R u79 Z340 79),(R Z4052 u76 76),(R Z7529 u88 88),(R u79 Z340 79)⟩,⟨(R Z1286 u90 90),(R Z4955 u76 76),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2468,Z5836,Z2468,Z2468⟩,⟨(R u63 Z3233 63),Z6729,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u15 Z517 15),Z4322,(R u15 Z517 15),(R u15 Z517 15)⟩,⟨(R u94 Z1530 94),Z5140,(R u94 Z1530 94),(R u94 Z1530 94)⟩,⟨(R u113 Z2632 113),Z6072,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3436,Z6934,Z3436,Z3436⟩⟩,⟨⟨(R u15 Z731 15),Z4708,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u100 Z1856 100),(R Z5396 u86 86),(R u100 Z1856 100),(R u100 Z1856 100)⟩,⟨(R u63 Z2820 63),Z6248,(R u63 Z2820 63),(R u63 Z2820 63)⟩,⟨Z3632,Z7136,Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3684,(R Z7200 u82 82),(R u1 Z9 1)⟩,⟨(R u15 Z761 15),(R (R Z4745 u76 76) u107 107),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R Z1919 u102 102),(R Z5441 u124 124),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2875,Z6336,Z2875,Z2875⟩⟩,⟨⟨Z194,Z3874,(R Z7409 u88 88),Z194⟩,⟨(R Z1101 u30 30),(R (R Z4871 u38 38) u102 102),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z2203,(R (R Z5717 u38 38) u102 102),Z2203,Z2203⟩,⟨(R Z3096 u44 44),Z6578,(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨Z377,(R Z4120 u76 76),(R Z7556 u88 88),Z377⟩,⟨Z1366,(R (R (R Z5024 u38 38) u76 76) u102 102),Z1366,Z1366⟩,⟨(R u113 Z2526 113),Z5938,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u63 Z3266 63),Z6789,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u15 Z621 15),Z4494,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R Z1628 u30 30),(R Z5190 u124 124),(R Z1628 u30 30),(R Z1628 u30 30)⟩,⟨(R u100 (R u84 Z2692 84) 100),Z6130,(R u100 (R u84 Z2692 84) 100),(R u100 (R u84 Z2692 84) 100)⟩,⟨Z3498,Z6980,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3742,(R Z7224 u82 82),(R u65 Z32 65)⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z4766 u124 124),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2015,(R (R (R Z5477 u38 38) u102 102) u112 112),Z2015,Z2015⟩,⟨(R Z2910 u88 88),(R Z6390 u88 88),(R Z2910 u88 88),(R Z2910 u88 88)⟩⟩,⟨⟨(R u65 Z238 65),Z3978,Z7471,(R u65 Z238 65)⟩,⟨(R Z1180 u88 88),(R Z4900 u112 112),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2329,(R (R (R Z5790 u38 38) u102 102) u107 107),Z2329,Z2329⟩,⟨(R u127 Z3163 127),Z6628,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4184 u124 124),Z7658,(R u1 Z414 1)⟩,⟨(R u26 Z1397 26),(R Z5073 u86 86),(R u26 Z1397 26),(R u26 Z1397 26)⟩,⟨(R u49 Z2543 49),Z5996,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3320,Z6866,Z3320,Z3320⟩⟩,⟨⟨Z669,(R Z4546 u124 124),Z669,Z669⟩,⟨Z1712,(R (R Z5346 u86 86) u107 107),Z1712,Z1712⟩,⟨(R u113 Z2744 113),(R Z6176 u82 82),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3542,(R Z7050 u82 82),Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3773,(R Z7256 u82 82),(R u65 Z68 65)⟩,⟨(R u84 Z1006 84),Z4802,(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨(R u100 Z2062 100),(R Z5508 u124 124),(R u100 Z2062 100),(R u100 Z2062 100)⟩,⟨(R u113 Z2955 113),Z6442,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R (R Z299 u86 86) u102 102),Z4018,(R Z7504 u88 88),(R (R Z299 u86 86) u102 102)⟩,⟨(R u26 Z1236 26),(R (R Z4939 u76 76) u86 86),(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨(R u106 Z2380 106),(R (R (R (R Z5812 u38 38) u102 102) u112 112) u124 124),(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨(R u94 Z3210 94),Z6700,(R u94 Z3210 94),(R u94 Z3210 94)⟩⟩,⟨⟨Z459,(R Z4296 u86 86),Z7780,Z459⟩,⟨(R Z1470 u30 30),(R Z5098 u112 112),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2594,Z6040,Z2594,Z2594⟩,⟨Z3378,(R Z6908 u82 82),Z3378,Z3378⟩⟩,⟨⟨Z708,(R (R Z4620 u38 38) u102 102),Z708,Z708⟩,⟨(R u100 Z1798 100),(R Z5370 u86 86),(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨Z2790,(R Z6220 u82 82),Z2790,Z2790⟩,⟨Z3591,(R Z7092 u88 88),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3830,(R Z7317 u88 88),(R u65 Z126 65)⟩,⟨(R Z1070 u86 86),Z4837,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R u108 (R u106 Z2164 106) 108),(R Z5640 u107 107),(R u108 (R u106 Z2164 106) 108),(R u108 (R u106 Z2164 106) 108)⟩,⟨(R u63 Z3019 63),Z6492,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u79 Z346 79),(R Z4074 u76 76),(R Z7535 u88 88),(R u79 Z346 79)⟩,⟨(R u26 Z1292 26),(R Z4963 u76 76),(R u26 Z1292 26),(R u26 Z1292 26)⟩,⟨(R Z2476 u44 44),(R (R Z5864 u112 112) u124 124),(R Z2476 u44 44),(R Z2476 u44 44)⟩,⟨(R u127 Z3248 127),Z6738,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u15 Z525 15),(R Z4354 u112 112),(R u15 Z525 15),(R u15 Z525 15)⟩,⟨(R u94 (R (R Z1548 u86 86) u90 90) 94),(R (R (R Z5159 u38 38) u102 102) u107 107),(R u94 (R (R Z1548 u86 86) u90 90) 94),(R u94 (R (R Z1548 u86 86) u90 90) 94)⟩,⟨(R u113 Z2636 113),Z6092,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3451,Z6945,Z3451,Z3451⟩⟩,⟨⟨(R u79 Z742 79),(R (R Z4714 u112 112) u124 124),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u100 Z1860 100),(R (R (R Z5406 u86 86) u107 107) u124 124),(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨(R u127 Z2840 127),Z6268,(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3639,Z7171,Z3639,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3691,(R (R Z7205 u82 82) u88 88),(R u1 Z18 1)⟩,⟨(R u15 Z765 15),(R (R Z4749 u76 76) u124 124),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1977,Z5451,Z1977,Z1977⟩,⟨Z2881,(R Z6350 u88 88),Z2881,Z2881⟩⟩,⟨⟨(R u1 Z206 1),Z3880,Z7417,(R u1 Z206 1)⟩,⟨Z1135,(R (R Z4875 u38 38) u102 102),Z1135,Z1135⟩,⟨(R Z2214 u44 44),(R (R Z5722 u38 38) u102 102),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u63 Z3127 63),Z6592,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z386,Z4132,(R Z7564 u88 88),Z386⟩,⟨Z1375,(R (R (R Z5028 u38 38) u76 76) u102 102),Z1375,Z1375⟩,⟨(R u113 Z2530 113),Z5960,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u63 Z3270 63),(R Z6794 u88 88),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u15 Z633 15),(R (R Z4517 u38 38) u102 102),(R u15 Z633 15),(R u15 Z633 15)⟩,⟨(R u94 Z1644 94),(R Z5315 u86 86),(R u94 Z1644 94),(R u94 Z1644 94)⟩,⟨(R u49 Z2712 49),Z6140,(R u49 Z2712 49),(R u49 Z2712 49)⟩,⟨Z3506,Z7007,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3756,(R Z7229 u82 82),(R u1 Z37 1)⟩,⟨(R Z887 u20 20),(R Z4787 u86 86),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z2027,Z5483,Z2027,Z2027⟩,⟨(R u49 Z2921 49),(R Z6396 u88 88),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z250,Z3990,Z7486,Z250⟩,⟨Z1186,(R (R Z4905 u76 76) u86 86),Z1186,Z1186⟩,⟨Z2344,(R (R (R Z5794 u38 38) u102 102) u124 124),Z2344,Z2344⟩,⟨Z3175,Z6640,Z3175,Z3175⟩⟩,⟨⟨(R u1 Z424 1),(R Z4266 u86 86),Z7672,(R u1 Z424 1)⟩,⟨Z1404,(R (R (R Z5079 u38 38) u86 86) u102 102),Z1404,Z1404⟩,⟨(R u49 Z2547 49),Z6008,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3325,(R Z6884 u82 82),Z3325,Z3325⟩⟩,⟨⟨Z684,(R (R (R Z4598 u38 38) u102 102) u107 107),Z684,Z684⟩,⟨(R (R Z1736 u36 36) u42 42),(R (R Z5350 u86 86) u124 124),(R (R Z1736 u36 36) u42 42),(R (R Z1736 u36 36) u42 42)⟩,⟨Z2755,(R Z6182 u82 82),Z2755,Z2755⟩,⟨Z3550,(R Z7068 u88 88),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3795,(R Z7270 u82 82),(R u1 Z89 1)⟩,⟨(R (R u84 (R Z1019 u82 82) 84) u88 88),Z4810,(R (R u84 (R Z1019 u82 82) 84) u88 88),(R (R u84 (R Z1019 u82 82) 84) u88 88)⟩,⟨Z2083,Z5600,Z2083,Z2083⟩,⟨Z2965,Z6454,Z2965,Z2965⟩⟩,⟨⟨(R u15 Z309 15),Z4038,(R Z7509 u88 88),(R u15 Z309 15)⟩,⟨Z1261,(R (R Z4944 u76 76) u86 86),Z1261,Z1261⟩,⟨(R (R Z2398 u102 102) u112 112),(R (R (R Z5816 u38 38) u102 102) u124 124),(R (R Z2398 u102 102) u112 112),(R (R Z2398 u102 102) u112 112)⟩,⟨(R u94 Z3216 94),Z6708,(R u94 Z3216 94),(R u94 Z3216 94)⟩⟩,⟨⟨(R u26 Z473 26),(R (R Z4300 u86 86) u112 112),Z7832,(R u26 Z473 26)⟩,⟨(R u94 Z1480 94),(R Z5123 u112 112),(R u94 Z1480 94),(R u94 Z1480 94)⟩,⟨(R u49 Z2598 49),Z6050,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3395,(R Z6915 u82 82),Z3395,Z3395⟩⟩,⟨⟨(R u94 Z714 94),(R Z4642 u124 124),(R u94 Z714 94),(R u94 Z714 94)⟩,⟨(R u100 Z1847 100),(R (R (R Z5385 u38 38) u86 86) u102 102),(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨(R (R Z2803 u86 86) u102 102),(R Z6228 u82 82),(R (R Z2803 u86 86) u102 102),(R (R Z2803 u86 86) u102 102)⟩,⟨Z3613,Z7098,Z3613,Z3613⟩⟩⟩,⟨⟨⟨Z141,Z3854,Z7359,Z141⟩,⟨Z1075,(R Z4845 u112 112),Z1075,Z1075⟩,⟨(R u106 Z2170 106),Z5651,(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨(R u63 Z3035 63),Z6540,(R u63 Z3035 63),(R u63 Z3035 63)⟩⟩,⟨⟨Z356,(R (R (R Z4086 u38 38) u76 76) u102 102),(R Z7539 u88 88),Z356⟩,⟨(R u26 Z1302 26),(R (R Z4987 u76 76) u112 112),(R u26 Z1302 26),(R u26 Z1302 26)⟩,⟨(R u49 Z2509 49),(R (R Z5871 u112 112) u124 124),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3252 127),(R (R Z6750 u82 82) u88 88),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R (R Z562 u76 76) u107 107),Z4428,(R (R Z562 u76 76) u107 107),(R (R Z562 u76 76) u107 107)⟩,⟨(R u94 (R (R Z1552 u86 86) u90 90) 94),(R (R (R Z5163 u38 38) u102 102) u124 124),(R u94 (R (R Z1552 u86 86) u90 90) 94),(R u94 (R (R Z1552 u86 86) u90 90) 94)⟩,⟨Z2658,(R Z6102 u82 82),Z2658,Z2658⟩,⟨Z3456,(R Z6950 u88 88),Z3456,Z3456⟩⟩,⟨⟨(R u79 Z746 79),(R Z4722 u124 124),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u100 Z1867 100),(R (R Z5412 u86 86) u112 112),(R u100 Z1867 100),(R u100 Z1867 100)⟩,⟨(R u127 Z2849 127),Z6288,(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3645,(R Z7179 u82 82),Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3703,(R (R Z7209 u82 82) u88 88),(R u65 Z22 65)⟩,⟨(R u79 Z786 79),Z4755,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1989,(R Z5458 u107 107),Z1989,Z1989⟩,⟨Z2888,(R Z6364 u88 88),Z2888,Z2888⟩⟩,⟨⟨(R u1 Z213 1),Z3884,Z7427,(R u1 Z213 1)⟩,⟨Z1154,Z4880,Z1154,Z1154⟩,⟨Z2303,(R Z5728 u112 112),Z2303,Z2303⟩,⟨(R u63 Z3139 63),Z6600,(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨(R Z400 u88 88),(R (R Z4154 u38 38) u102 102),Z7596,(R Z400 u88 88)⟩,⟨Z1382,(R (R (R Z5043 u76 76) u107 107) u112 112),Z1382,Z1382⟩,⟨(R u113 Z2534 113),Z5970,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u63 Z3274 63),(R Z6800 u88 88),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u79 Z646 79),Z4522,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5321 u86 86) u107 107),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2724,Z6160,Z2724,Z2724⟩,⟨Z3525,Z7034,Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3761,(R Z7237 u82 82),(R u1 Z41 1)⟩,⟨(R u84 Z948 84),(R (R Z4793 u86 86) u107 107),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z2038,(R Z5496 u107 107),Z2038,Z2038⟩,⟨(R u49 Z2930 49),Z6412,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R Z272 u38 38),Z4002,(R Z7494 u88 88),(R Z272 u38 38)⟩,⟨Z1196,(R Z4910 u76 76),Z1196,Z1196⟩,⟨Z2351,(R (R (R Z5804 u38 38) u102 102) u107 107),Z2351,Z2351⟩,⟨Z3189,Z6648,Z3189,Z3189⟩⟩,⟨⟨(R u65 Z440 65),(R Z4271 u86 86),Z7750,(R u65 Z440 65)⟩,⟨Z1413,(R (R Z5084 u86 86) u112 112),Z1413,Z1413⟩,⟨(R u49 Z2551 49),Z6022,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3351,Z6899,Z3351,Z3351⟩⟩,⟨⟨Z693,(R (R (R Z4606 u38 38) u102 102) u112 112),Z693,Z693⟩,⟨Z1765,(R (R Z5357 u86 86) u107 107),Z1765,Z1765⟩,⟨Z2768,(R Z6194 u82 82),Z2768,Z2768⟩,⟨Z3566,Z7080,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3810,(R Z7277 u82 82),(R u1 Z100 1)⟩,⟨Z1023,Z4827,Z1023,Z1023⟩,⟨(R Z2105 u42 42),(R (R (R Z5619 u38 38) u102 102) u107 107),(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u26 Z2978 26),Z6464,(R u26 Z2978 26),(R u26 Z2978 26)⟩⟩,⟨⟨(R u79 Z328 79),Z4046,(R Z7523 u88 88),(R u79 Z328 79)⟩,⟨Z1280,(R (R Z4949 u76 76) u86 86),Z1280,Z1280⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z5830 u124 124),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u94 Z3222 94),(R Z6717 u88 88),(R u94 Z3222 94),(R u94 Z3222 94)⟩⟩,⟨⟨(R u106 Z503 106),(R Z4310 u86 86),(R u106 Z503 106),(R u106 Z503 106)⟩,⟨Z1490,(R Z5134 u112 112),Z1490,Z1490⟩,⟨(R u113 Z2621 113),Z6062,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3420,Z6929,Z3420,Z3420⟩⟩,⟨⟨(R u15 Z726 15),(R Z4694 u112 112),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u100 Z1851 100),(R (R (R Z5389 u38 38) u86 86) u102 102),(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨(R u63 Z2808 63),(R Z6240 u88 88),(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3617,Z7111,Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),Z3861,(R Z7398 u88 88),(R (R Z165 u20 20) u36 36)⟩,⟨Z1082,(R (R Z4850 u38 38) u102 102),Z1082,Z1082⟩,⟨(R u108 (R u106 Z2174 106) 108),(R (R (R Z5676 u38 38) u102 102) u112 112),(R u108 (R u106 Z2174 106) 108),(R u108 (R u106 Z2174 106) 108)⟩,⟨(R (R Z3068 u107 107) u124 124),Z6556,(R (R Z3068 u107 107) u124 124),(R (R Z3068 u107 107) u124 124)⟩⟩,⟨⟨Z364,(R (R Z4100 u76 76) u107 107),(R Z7544 u88 88),Z364⟩,⟨(R (R u26 Z1309 26) u30 30),(R (R Z4998 u76 76) u112 112),(R (R u26 Z1309 26) u30 30),(R (R u26 Z1309 26) u30 30)⟩,⟨(R u49 Z2515 49),(R Z5886 u82 82),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3256 127),(R Z6756 u82 82),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z586,Z4458,Z586,Z586⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5169,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R (R Z2671 u20 20) u36 36),Z6110,(R (R Z2671 u20 20) u36 36),(R (R Z2671 u20 20) u36 36)⟩,⟨Z3463,(R Z6956 u88 88),Z3463,Z3463⟩⟩,⟨⟨(R u79 Z750 79),(R Z4733 u76 76),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1891,(R Z5416 u86 86),Z1891,Z1891⟩,⟨Z2859,(R Z6296 u88 88),Z2859,Z2859⟩,⟨Z3661,(R Z7190 u82 82),Z3661,Z3661⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3670,(R Z7196 u82 82),(R u1 Z6 1)⟩,⟨Z758,(R Z4740 u76 76),Z758,Z758⟩,⟨Z1911,Z5438,Z1911,Z1911⟩,⟨Z2871,Z6316,Z2871,Z2871⟩⟩,⟨⟨(R u84 Z179 84),Z3868,(R Z7405 u88 88),(R u84 Z179 84)⟩,⟨Z1092,(R Z4857 u124 124),Z1092,Z1092⟩,⟨(R u106 Z2179 106),(R Z5702 u112 112),(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨(R Z3092 u44 44),Z6566,(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨Z370,(R (R Z4114 u76 76) u124 124),(R Z7550 u88 88),Z370⟩,⟨Z1362,(R (R Z5010 u76 76) u124 124),Z1362,Z1362⟩,⟨(R u49 Z2522 49),Z5918,(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨(R u127 Z3263 127),(R Z6762 u82 82),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R Z591 u44 44),(R (R Z4478 u38 38) u102 102),(R Z591 u44 44),(R Z591 u44 44)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5187 u112 112),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u100 Z2685 100),Z6118,(R u100 Z2685 100),(R u100 Z2685 100)⟩,⟨Z3491,Z6973,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3724,(R Z7217 u82 82),(R u65 Z28 65)⟩,⟨(R u49 (R u1 Z821 1) 49),Z4763,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z2006,(R (R Z5473 u38 38) u102 102),Z2006,Z2006⟩,⟨(R Z2907 u88 88),(R Z6377 u88 88),(R Z2907 u88 88),(R Z2907 u88 88)⟩⟩,⟨⟨(R u65 Z232 65),(R Z3959 u112 112),Z7452,(R u65 Z232 65)⟩,⟨(R Z1176 u88 88),Z4897,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2314,(R Z5749 u112 112),Z2314,Z2314⟩,⟨(R u127 Z3153 127),Z6618,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R Z405 u88 88),Z4170,Z7645,(R Z405 u88 88)⟩,⟨Z1393,(R (R Z5051 u76 76) u112 112),Z1393,Z1393⟩,⟨(R u113 Z2540 113),Z5990,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3317,Z6817,Z3317,Z3317⟩⟩,⟨⟨(R u79 Z658 79),(R Z4538 u112 112),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5341 u86 86),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2738 113),(R Z6170 u82 82),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3538,(R Z7043 u82 82),Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3767,(R Z7253 u82 82),(R u65 Z62 65)⟩,⟨Z969,(R Z4798 u86 86),Z969,Z969⟩,⟨(R (R Z2052 u36 36) u38 38),(R Z5505 u112 112),(R (R Z2052 u36 36) u38 38),(R (R Z2052 u36 36) u38 38)⟩,⟨(R u113 Z2947 113),Z6428,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),Z4008,(R Z7500 u88 88),(R (R Z296 u86 86) u102 102)⟩,⟨(R Z1204 u20 20),(R Z4918 u76 76),(R Z1204 u20 20),(R Z1204 u20 20)⟩,⟨(R (R Z2370 u38 38) u42 42),(R (R (R Z5809 u38 38) u102 102) u124 124),(R (R Z2370 u38 38) u42 42),(R (R Z2370 u38 38) u42 42)⟩,⟨(R Z3201 u30 30),Z6672,(R Z3201 u30 30),(R Z3201 u30 30)⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z4290 u86 86) u107 107),Z7767,(R u65 Z450 65)⟩,⟨Z1467,Z5091,Z1467,Z1467⟩,⟨(R u113 Z2573 113),Z6032,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3372,(R Z6904 u82 82),Z3372,Z3372⟩⟩,⟨⟨(R u94 Z703 94),(R (R (R Z4614 u38 38) u102 102) u124 124),(R u94 Z703 94),(R u94 Z703 94)⟩,⟨(R Z1788 u36 36),(R Z5365 u86 86),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R Z2778 u38 38),(R Z6204 u82 82),(R Z2778 u38 38),(R Z2778 u38 38)⟩,⟨Z3578,(R Z7086 u88 88),Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3826,(R Z7310 u88 88),(R u65 Z116 65)⟩,⟨Z1048,(R Z4834 u112 112),Z1048,Z1048⟩,⟨(R u106 Z2119 106),(R (R Z5624 u38 38) u102 102),(R u106 Z2119 106),(R u106 Z2119 106)⟩,⟨(R u106 Z3008 106),Z6486,(R u106 Z3008 106),(R u106 Z3008 106)⟩⟩,⟨⟨(R u79 Z341 79),(R (R Z4058 u76 76) u86 86),(R Z7530 u88 88),(R u79 Z341 79)⟩,⟨Z1287,(R (R (R Z4957 u38 38) u76 76) u102 102),Z1287,Z1287⟩,⟨Z2469,(R (R Z5857 u107 107) u112 112),Z2469,Z2469⟩,⟨(R u63 Z3237 63),(R Z6731 u82 82),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u15 Z518 15),(R (R Z4334 u38 38) u102 102),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u94 Z1536 94),(R Z5144 u112 112),(R u94 Z1536 94),(R u94 Z1536 94)⟩,⟨(R u113 Z2633 113),Z6076,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3437,Z6939,Z3437,Z3437⟩⟩,⟨⟨(R u15 Z732 15),(R Z4709 u112 112),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u100 Z1857 100),(R (R Z5403 u86 86) u107 107),(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨(R u63 Z2826 63),Z6256,(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3633,Z7144,Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3686,(R Z7201 u82 82),(R u1 Z10 1)⟩,⟨(R u15 Z762 15),(R Z4746 u76 76),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R Z1920 u102 102),Z5442,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z2877,Z6340,Z2877,Z2877⟩⟩,⟨⟨(R u1 Z199 1),Z3875,(R Z7410 u88 88),(R u1 Z199 1)⟩,⟨(R Z1102 u30 30),(R (R (R Z4872 u38 38) u102 102) u112 112),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z2204,(R (R (R Z5719 u38 38) u102 102) u107 107),Z2204,Z2204⟩,⟨(R Z3097 u44 44),Z6580,(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨Z378,(R Z4126 u86 86),(R Z7561 u88 88),Z378⟩,⟨Z1369,(R (R (R (R Z5025 u38 38) u76 76) u102 102) u112 112),Z1369,Z1369⟩,⟨(R u113 Z2527 113),Z5942,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u63 Z3267 63),Z6790,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4498 u112 112),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R Z1629 u30 30),Z5191,(R Z1629 u30 30),(R Z1629 u30 30)⟩,⟨Z2700,Z6132,Z2700,Z2700⟩,⟨Z3500,Z6998,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3745,(R Z7225 u82 82),(R u65 Z34 65)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4767,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z2019,(R (R Z5478 u38 38) u102 102),Z2019,Z2019⟩,⟨(R Z2911 u88 88),(R Z6392 u88 88),(R Z2911 u88 88),(R Z2911 u88 88)⟩⟩,⟨⟨(R u65 Z239 65),Z3980,Z7472,(R u65 Z239 65)⟩,⟨Z1181,(R Z4901 u124 124),Z1181,Z1181⟩,⟨Z2338,(R (R Z5791 u38 38) u102 102),Z2338,Z2338⟩,⟨(R u127 Z3164 127),Z6630,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u1 Z415 1),Z4186,Z7665,(R u1 Z415 1)⟩,⟨(R u26 Z1398 26),(R Z5075 u86 86),(R u26 Z1398 26),(R u26 Z1398 26)⟩,⟨(R u49 Z2544 49),Z5998,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3321,Z6867,Z3321,Z3321⟩⟩,⟨⟨Z671,(R Z4548 u124 124),Z671,Z671⟩,⟨(R (R (R Z1733 u36 36) u38 38) u42 42),(R Z5347 u86 86),(R (R (R Z1733 u36 36) u38 38) u42 42),(R (R (R Z1733 u36 36) u38 38) u42 42)⟩,⟨(R u113 Z2745 113),(R (R Z6177 u82 82) u88 88),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3545,(R Z7051 u82 82),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3774,(R Z7263 u82 82),(R u65 Z70 65)⟩,⟨(R u84 Z1016 84),(R (R Z4804 u38 38) u102 102),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R u100 Z2063 100),(R (R Z5589 u38 38) u102 102),(R u100 Z2063 100),(R u100 Z2063 100)⟩,⟨(R u113 Z2956 113),Z6444,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z300,Z4020,(R Z7505 u88 88),Z300⟩,⟨(R u26 Z1239 26),(R (R Z4940 u76 76) u86 86),(R u26 Z1239 26),(R u26 Z1239 26)⟩,⟨(R u106 Z2381 106),(R (R (R Z5813 u38 38) u102 102) u112 112),(R u106 Z2381 106),(R u106 Z2381 106)⟩,⟨(R u94 Z3212 94),Z6702,(R u94 Z3212 94),(R u94 Z3212 94)⟩⟩,⟨⟨(R u26 Z462 26),(R (R Z4297 u86 86) u112 112),Z7800,(R u26 Z462 26)⟩,⟨(R Z1471 u30 30),Z5099,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u49 Z2595 49),Z6044,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3380,(R Z6910 u82 82),Z3380,Z3380⟩⟩,⟨⟨(R u94 Z709 94),(R Z4634 u112 112),(R u94 Z709 94),(R u94 Z709 94)⟩,⟨(R Z1817 u107 107),(R (R Z5371 u86 86) u124 124),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R Z2800 u102 102),(R Z6222 u82 82),(R Z2800 u102 102),(R Z2800 u102 102)⟩,⟨Z3593,(R Z7093 u88 88),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3831,(R Z7318 u88 88),(R u65 Z127 65)⟩,⟨(R Z1071 u86 86),(R (R Z4840 u38 38) u102 102),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R u108 (R u106 Z2165 106) 108),(R Z5647 u112 112),(R u108 (R u106 Z2165 106) 108),(R u108 (R u106 Z2165 106) 108)⟩,⟨(R u63 Z3023 63),Z6534,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨Z349,(R Z4078 u76 76),(R Z7536 u88 88),Z349⟩,⟨(R u26 Z1296 26),(R Z4965 u76 76),(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨(R Z2477 u44 44),(R Z5866 u124 124),(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨(R u127 Z3249 127),Z6741,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4356 u112 112),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u94 (R Z1549 u90 90) 94),(R (R Z5160 u38 38) u102 102),(R u94 (R Z1549 u90 90) 94),(R u94 (R Z1549 u90 90) 94)⟩,⟨Z2645,Z6096,Z2645,Z2645⟩,⟨Z3452,(R Z6946 u88 88),Z3452,Z3452⟩⟩,⟨⟨(R u79 Z743 79),(R (R Z4716 u112 112) u124 124),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u108 (R u100 Z1861 100) 108),(R (R Z5408 u86 86) u112 112),(R u108 (R u100 Z1861 100) 108),(R u108 (R u100 Z1861 100) 108)⟩,⟨(R u127 Z2841 127),Z6272,(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3641,Z7172,Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3697,(R (R Z7206 u82 82) u88 88),(R u65 Z19 65)⟩,⟨(R u15 Z766 15),(R Z4750 u76 76),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1978,(R Z5452 u124 124),Z1978,Z1978⟩,⟨Z2883,(R Z6354 u88 88),Z2883,Z2883⟩⟩,⟨⟨(R u1 Z207 1),Z3881,Z7419,(R u1 Z207 1)⟩,⟨Z1139,(R Z4877 u107 107),Z1139,Z1139⟩,⟨Z2300,(R (R (R Z5723 u38 38) u102 102) u124 124),Z2300,Z2300⟩,⟨(R u63 Z3128 63),Z6594,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z392,Z4140,(R Z7565 u88 88),Z392⟩,⟨Z1376,(R Z5031 u76 76),Z1376,Z1376⟩,⟨(R u113 Z2531 113),(R Z5962 u82 82),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u63 Z3271 63),(R Z6797 u88 88),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z4518 u38 38) u102 102),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u94 Z1645 94),(R Z5316 u86 86),(R u94 Z1645 94),(R u94 Z1645 94)⟩,⟨(R u49 Z2717 49),Z6144,(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3517,Z7013,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3758,(R Z7231 u82 82),(R u1 Z38 1)⟩,⟨Z917,(R Z4788 u86 86),Z917,Z917⟩,⟨Z2028,(R Z5484 u112 112),Z2028,Z2028⟩,⟨(R u49 Z2926 49),(R Z6398 u88 88),(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨Z261,Z3992,(R Z7489 u88 88),Z261⟩,⟨Z1190,(R Z4906 u76 76),Z1190,Z1190⟩,⟨Z2345,(R (R Z5795 u38 38) u102 102),Z2345,Z2345⟩,⟨Z3177,Z6644,Z3177,Z3177⟩⟩,⟨⟨(R u1 Z426 1),(R Z4268 u86 86),Z7683,(R u1 Z426 1)⟩,⟨(R u26 Z1406 26),(R Z5080 u86 86),(R u26 Z1406 26),(R u26 Z1406 26)⟩,⟨(R u49 Z2548 49),Z6014,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3326,(R Z6887 u88 88),Z3326,Z3326⟩⟩,⟨⟨Z686,(R (R (R Z4600 u38 38) u102 102) u107 107),Z686,Z686⟩,⟨(R (R Z1737 u38 38) u42 42),(R Z5351 u86 86),(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨Z2757,(R Z6184 u82 82),Z2757,Z2757⟩,⟨Z3551,Z7069,Z3551,Z3551⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3799,(R Z7274 u82 82),(R u1 Z90 1)⟩,⟨(R u84 (R Z1020 u82 82) 84),(R Z4811 u124 124),(R u84 (R Z1020 u82 82) 84),(R u84 (R Z1020 u82 82) 84)⟩,⟨Z2095,Z5605,Z2095,Z2095⟩,⟨Z2966,Z6456,Z2966,Z2966⟩⟩,⟨⟨(R u15 Z315 15),Z4040,(R Z7510 u88 88),(R u15 Z315 15)⟩,⟨Z1273,(R (R (R Z4946 u76 76) u86 86) u107 107),Z1273,Z1273⟩,⟨Z2401,(R (R Z5824 u107 107) u112 112),Z2401,Z2401⟩,⟨(R u94 Z3218 94),Z6712,(R u94 Z3218 94),(R u94 Z3218 94)⟩⟩,⟨⟨(R u26 Z476 26),(R Z4304 u86 86),(R u26 Z476 26),(R u26 Z476 26)⟩,⟨(R u94 Z1481 94),Z5124,(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨(R u49 Z2606 49),Z6052,(R u49 Z2606 49),(R u49 Z2606 49)⟩,⟨Z3397,(R Z6916 u82 82),Z3397,Z3397⟩⟩,⟨⟨(R u94 Z716 94),(R (R Z4678 u107 107) u112 112),(R u94 Z716 94),(R u94 Z716 94)⟩,⟨(R u100 Z1848 100),(R (R (R (R Z5386 u38 38) u86 86) u102 102) u112 112),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R (R Z2804 u86 86) u102 102),(R Z6230 u82 82),(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩,⟨Z3614,Z7100,Z3614,Z3614⟩⟩⟩,⟨⟨⟨Z146,Z3858,Z7363,Z146⟩,⟨Z1077,Z4846,Z1077,Z1077⟩,⟨(R u106 Z2171 106),(R (R Z5672 u38 38) u102 102),(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u63 Z3037 63),Z6542,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z357,(R (R (R Z4088 u38 38) u76 76) u102 102),(R Z7540 u88 88),Z357⟩,⟨(R u26 Z1303 26),(R Z4988 u76 76),(R u26 Z1303 26),(R u26 Z1303 26)⟩,⟨(R u49 Z2510 49),(R Z5872 u124 124),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3253 127),(R Z6751 u82 82),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z567,Z4438,Z567,Z567⟩,⟨Z1553,(R (R Z5164 u38 38) u102 102),Z1553,Z1553⟩,⟨(R Z2668 u36 36),(R Z6104 u82 82),(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3458,(R Z6951 u88 88),Z3458,Z3458⟩⟩,⟨⟨(R u79 Z747 79),(R Z4724 u124 124),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1871,(R (R (R Z5413 u86 86) u112 112) u124 124),Z1871,Z1871⟩,⟨(R u127 Z2850 127),Z6290,(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3647,(R Z7186 u82 82),Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3706,(R (R Z7211 u82 82) u88 88),(R u65 Z23 65)⟩,⟨(R u79 Z787 79),Z4756,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1990,Z5459,Z1990,Z1990⟩,⟨Z2896,(R Z6368 u88 88),Z2896,Z2896⟩⟩,⟨⟨(R u65 Z221 65),Z3885,Z7431,(R u65 Z221 65)⟩,⟨Z1167,(R Z4881 u124 124),Z1167,Z1167⟩,⟨Z2304,Z5729,Z2304,Z2304⟩,⟨(R u63 Z3140 63),Z6602,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z401,(R (R Z4155 u38 38) u102 102),Z7604,Z401⟩,⟨Z1387,(R (R Z5044 u76 76) u107 107),Z1387,Z1387⟩,⟨(R u113 Z2535 113),(R Z5976 u88 88),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u127 Z3292 127),(R Z6802 u88 88),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u79 Z647 79),Z4524,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5323 u86 86) u112 112),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2727 113),Z6162,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3527,Z7036,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3762,(R Z7248 u82 82),(R u1 Z42 1)⟩,⟨(R u84 Z949 84),(R Z4794 u86 86),(R u84 Z949 84),(R u84 Z949 84)⟩,⟨Z2039,(R (R Z5497 u107 107) u124 124),Z2039,Z2039⟩,⟨(R u49 Z2932 49),Z6414,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z275,Z4004,(R Z7495 u88 88),Z275⟩,⟨Z1197,(R (R (R Z4912 u38 38) u76 76) u102 102),Z1197,Z1197⟩,⟨Z2352,(R (R (R (R Z5805 u38 38) u102 102) u107 107) u124 124),Z2352,Z2352⟩,⟨Z3191,Z6652,Z3191,Z3191⟩⟩,⟨⟨(R u65 Z441 65),(R (R (R Z4278 u38 38) u86 86) u102 102),Z7751,(R u65 Z441 65)⟩,⟨(R u84 Z1425 84),(R Z5085 u86 86),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R u113 Z2568 113),Z6024,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3352,Z6900,Z3352,Z3352⟩⟩,⟨⟨(R Z694 u30 30),(R (R (R Z4607 u38 38) u102 102) u112 112),(R Z694 u30 30),(R Z694 u30 30)⟩,⟨Z1782,(R (R Z5359 u86 86) u112 112),Z1782,Z1782⟩,⟨Z2771,(R Z6196 u82 82),Z2771,Z2771⟩,⟨Z3572,Z7081,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3813,(R Z7288 u82 82),(R u1 Z101 1)⟩,⟨Z1025,(R (R Z4829 u38 38) u102 102),Z1025,Z1025⟩,⟨(R Z2107 u42 42),(R (R Z5620 u38 38) u102 102),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u26 Z2980 26),Z6466,(R u26 Z2980 26),(R u26 Z2980 26)⟩⟩,⟨⟨(R u79 Z331 79),Z4048,(R Z7524 u88 88),(R u79 Z331 79)⟩,⟨(R Z1282 u90 90),(R (R (R Z4950 u76 76) u86 86) u124 124),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z5832 u112 112),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u94 Z3223 94),Z6723,(R u94 Z3223 94),(R u94 Z3223 94)⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),(R Z4312 u86 86),(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨Z1493,Z5135,Z1493,Z1493⟩,⟨(R u113 Z2622 113),Z6064,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3432,Z6930,Z3432,Z3432⟩⟩,⟨⟨(R u15 Z727 15),Z4700,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u108 (R u100 Z1852 100) 108),(R (R Z5393 u86 86) u112 112),(R u108 (R u100 Z1852 100) 108),(R u108 (R u100 Z1852 100) 108)⟩,⟨(R u63 Z2811 63),Z6242,(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3618,Z7116,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R (R Z167 u20 20) u36 36),Z3862,(R Z7399 u88 88),(R (R Z167 u20 20) u36 36)⟩,⟨Z1083,Z4851,Z1083,Z1083⟩,⟨(R u108 (R u106 Z2175 106) 108),(R (R Z5677 u38 38) u102 102),(R u108 (R u106 Z2175 106) 108),(R u108 (R u106 Z2175 106) 108)⟩,⟨Z3073,Z6558,Z3073,Z3073⟩⟩,⟨⟨Z365,(R (R Z4106 u76 76) u112 112),(R Z7545 u88 88),Z365⟩,⟨(R (R u26 Z1311 26) u30 30),(R Z4999 u76 76),(R (R u26 Z1311 26) u30 30),(R (R u26 Z1311 26) u30 30)⟩,⟨(R u49 Z2516 49),(R Z5887 u82 82),(R u49 Z2516 49),(R u49 Z2516 49)⟩,⟨(R u127 Z3257 127),(R Z6757 u82 82),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R Z587 u44 44),Z4460,(R Z587 u44 44),(R Z587 u44 44)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5180 u107 107),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R (R Z2672 u20 20) u36 36),Z6112,(R (R Z2672 u20 20) u36 36),(R (R Z2672 u20 20) u36 36)⟩,⟨Z3465,(R Z6957 u88 88),Z3465,Z3465⟩⟩,⟨⟨(R u79 Z751 79),(R (R Z4735 u76 76) u86 86),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R Z1892 u38 38),(R (R Z5417 u86 86) u124 124),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨Z2860,Z6298,Z2860,Z2860⟩,⟨Z3663,(R Z7192 u82 82),Z3663,Z3663⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3680,(R Z7198 u82 82),(R u1 Z7 1)⟩,⟨(R u15 Z759 15),(R (R (R Z4742 u38 38) u76 76) u102 102),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1912,(R Z5439 u112 112),Z1912,Z1912⟩,⟨Z2872,Z6320,Z2872,Z2872⟩⟩,⟨⟨(R u100 (R u84 Z183 84) 100),Z3869,(R Z7407 u88 88),(R u100 (R u84 Z183 84) 100)⟩,⟨Z1095,(R (R Z4868 u38 38) u102 102),Z1095,Z1095⟩,⟨(R u106 Z2182 106),(R (R Z5703 u112 112) u124 124),(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R Z3094 u44 44),Z6568,(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨Z372,(R (R Z4116 u76 76) u124 124),(R Z7551 u88 88),Z372⟩,⟨Z1363,(R (R (R Z5021 u38 38) u76 76) u102 102),Z1363,Z1363⟩,⟨(R u49 Z2524 49),Z5922,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3264,(R Z6763 u82 82),Z3264,Z3264⟩⟩,⟨⟨Z618,Z4482,Z618,Z618⟩,⟨Z1606,(R (R Z5188 u112 112) u124 124),Z1606,Z1606⟩,⟨(R u84 Z2686 84),Z6120,(R u84 Z2686 84),(R u84 Z2686 84)⟩,⟨Z3495,Z6975,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3733,(R Z7218 u82 82),(R u65 Z29 65)⟩,⟨(R u49 (R u1 Z827 1) 49),(R Z4764 u112 112),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2007,(R (R (R Z5475 u38 38) u102 102) u107 107),Z2007,Z2007⟩,⟨(R Z2908 u88 88),(R Z6380 u88 88),(R Z2908 u88 88),(R Z2908 u88 88)⟩⟩,⟨⟨(R u65 Z233 65),(R Z3974 u76 76),Z7459,(R u65 Z233 65)⟩,⟨(R Z1177 u88 88),(R Z4898 u112 112),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2315,(R Z5750 u124 124),Z2315,Z2315⟩,⟨(R u127 Z3154 127),Z6620,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z406,(R Z4174 u112 112),Z7649,Z406⟩,⟨Z1394,(R (R Z5054 u76 76) u124 124),Z1394,Z1394⟩,⟨Z2541,Z5992,Z2541,Z2541⟩,⟨Z3318,Z6827,Z3318,Z3318⟩⟩,⟨⟨(R u79 Z659 79),Z4542,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R (R Z5343 u38 38) u86 86) u102 102),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2739 113),(R Z6172 u82 82),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3539,(R Z7044 u82 82),Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3769,(R Z7254 u82 82),(R u65 Z63 65)⟩,⟨(R u84 Z1004 84),Z4800,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R (R Z2053 u36 36) u38 38),(R Z5506 u124 124),(R (R Z2053 u36 36) u38 38),(R (R Z2053 u36 36) u38 38)⟩,⟨(R u113 Z2952 113),Z6438,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R (R Z297 u86 86) u102 102),(R (R Z4014 u38 38) u102 102),(R Z7502 u88 88),(R (R Z297 u86 86) u102 102)⟩,⟨(R Z1207 u20 20),(R Z4920 u76 76),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R (R Z2373 u38 38) u42 42),(R (R Z5810 u38 38) u102 102),(R (R Z2373 u38 38) u42 42),(R (R Z2373 u38 38) u42 42)⟩,⟨(R Z3203 u30 30),Z6692,(R Z3203 u30 30),(R Z3203 u30 30)⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4292 u86 86) u107 107),Z7768,(R u65 Z452 65)⟩,⟨(R Z1468 u30 30),(R (R Z5093 u38 38) u102 102),(R Z1468 u30 30),(R Z1468 u30 30)⟩,⟨(R u113 Z2575 113),(R Z6034 u82 82),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3373,(R Z6905 u82 82),Z3373,Z3373⟩⟩,⟨⟨(R u94 Z705 94),(R (R (R Z4616 u38 38) u102 102) u124 124),(R u94 Z705 94),(R u94 Z705 94)⟩,⟨(R Z1789 u36 36),(R (R Z5367 u86 86) u107 107),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R Z2779 u38 38),(R Z6208 u82 82),(R Z2779 u38 38),(R Z2779 u38 38)⟩,⟨Z3579,(R Z7088 u88 88),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3828,(R Z7311 u88 88),(R u65 Z117 65)⟩,⟨Z1063,Z4835,Z1063,Z1063⟩,⟨(R Z2135 u107 107),(R Z5628 u112 112),(R Z2135 u107 107),(R Z2135 u107 107)⟩,⟨(R (R Z3013 u90 90) u124 124),Z6488,(R (R Z3013 u90 90) u124 124),(R (R Z3013 u90 90) u124 124)⟩⟩,⟨⟨(R u79 Z343 79),(R (R Z4060 u76 76) u86 86),(R Z7532 u88 88),(R u79 Z343 79)⟩,⟨(R u26 Z1290 26),(R Z4958 u76 76),(R u26 Z1290 26),(R u26 Z1290 26)⟩,⟨Z2470,(R (R (R Z5858 u107 107) u112 112) u124 124),Z2470,Z2470⟩,⟨(R u63 Z3238 63),(R Z6734 u88 88),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u15 Z519 15),(R (R Z4336 u38 38) u102 102),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u94 Z1542 94),Z5145,(R u94 Z1542 94),(R u94 Z1542 94)⟩,⟨(R u113 Z2634 113),Z6080,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3439,Z6943,Z3439,Z3439⟩⟩,⟨⟨(R u15 Z735 15),(R Z4710 u112 112),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u108 (R u100 Z1858 100) 108),(R (R (R Z5404 u86 86) u107 107) u112 112),(R u108 (R u100 Z1858 100) 108),(R u108 (R u100 Z1858 100) 108)⟩,⟨(R u127 Z2834 127),Z6260,(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3635,Z7151,Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3688,(R (R Z7202 u82 82) u88 88),(R u1 Z12 1)⟩,⟨(R u15 Z763 15),(R (R Z4747 u76 76) u112 112),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R Z1922 u102 102),(R (R Z5445 u38 38) u102 102),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z2878,Z6344,Z2878,Z2878⟩⟩,⟨⟨(R u1 Z200 1),Z3876,Z7415,(R u1 Z200 1)⟩,⟨Z1129,(R (R Z4873 u38 38) u102 102),Z1129,Z1129⟩,⟨(R Z2210 u44 44),(R (R Z5720 u38 38) u102 102),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3124,Z6586,Z3124,Z3124⟩⟩,⟨⟨Z380,(R Z4128 u86 86),(R Z7562 u88 88),Z380⟩,⟨Z1370,(R (R (R Z5026 u38 38) u76 76) u102 102),Z1370,Z1370⟩,⟨(R u113 Z2528 113),Z5946,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u63 Z3268 63),Z6791,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u15 Z630 15),(R Z4506 u124 124),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R Z1630 u30 30),(R Z5192 u124 124),(R Z1630 u30 30),(R Z1630 u30 30)⟩,⟨(R u49 Z2706 49),Z6134,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3501,Z6999,Z3501,Z3501⟩⟩⟩,⟨⟨⟨Z35,Z3746,(R Z7226 u82 82),Z35⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z4784 u86 86),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z2024,(R (R (R Z5479 u38 38) u102 102) u124 124),Z2024,Z2024⟩,⟨Z2912,(R Z6393 u88 88),Z2912,Z2912⟩⟩,⟨⟨Z244,(R Z3986 u86 86),Z7478,Z244⟩,⟨Z1184,Z4902,Z1184,Z1184⟩,⟨Z2342,(R (R (R Z5792 u38 38) u102 102) u112 112),Z2342,Z2342⟩,⟨(R u127 Z3165 127),Z6632,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u1 Z421 1),(R Z4262 u86 86),Z7670,(R u1 Z421 1)⟩,⟨Z1400,(R Z5076 u86 86),Z1400,Z1400⟩,⟨(R u49 Z2545 49),Z6000,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3323,Z6868,Z3323,Z3323⟩⟩,⟨⟨Z678,Z4550,Z678,Z678⟩,⟨(R (R (R Z1734 u36 36) u38 38) u42 42),(R (R Z5348 u86 86) u112 112),(R (R (R Z1734 u36 36) u38 38) u42 42),(R (R (R Z1734 u36 36) u38 38) u42 42)⟩,⟨Z2750,(R (R Z6178 u82 82) u88 88),Z2750,Z2750⟩,⟨Z3546,(R Z7052 u82 82),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3793,(R Z7264 u82 82),(R Z87 u82 82)⟩,⟨(R (R u84 (R Z1017 u82 82) 84) u88 88),Z4808,(R (R u84 (R Z1017 u82 82) 84) u88 88),(R (R u84 (R Z1017 u82 82) 84) u88 88)⟩,⟨(R u100 Z2075 100),Z5595,(R u100 Z2075 100),(R u100 Z2075 100)⟩,⟨(R u113 Z2958 113),Z6446,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u15 Z302 15),Z4030,(R Z7506 u88 88),(R u15 Z302 15)⟩,⟨(R u26 Z1242 26),(R (R Z4941 u76 76) u86 86),(R u26 Z1242 26),(R u26 Z1242 26)⟩,⟨Z2384,(R (R (R Z5814 u38 38) u102 102) u124 124),Z2384,Z2384⟩,⟨(R u94 Z3213 94),Z6704,(R u94 Z3213 94),(R u94 Z3213 94)⟩⟩,⟨⟨(R u26 Z465 26),(R (R Z4298 u86 86) u112 112),Z7801,(R u26 Z465 26)⟩,⟨(R u94 Z1478 94),(R Z5100 u124 124),(R u94 Z1478 94),(R u94 Z1478 94)⟩,⟨(R u49 Z2596 49),(R Z6046 u88 88),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3392,(R Z6913 u82 82),Z3392,Z3392⟩⟩,⟨⟨(R u94 Z711 94),Z4638,(R u94 Z711 94),(R u94 Z711 94)⟩,⟨(R u100 Z1845 100),(R (R (R Z5382 u38 38) u86 86) u102 102),(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨(R Z2801 u86 86),(R Z6224 u82 82),(R Z2801 u86 86),(R Z2801 u86 86)⟩,⟨Z3595,(R Z7094 u88 88),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3832,(R Z7319 u88 88),(R u65 Z128 65)⟩,⟨(R Z1072 u86 86),Z4841,(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R u108 (R u106 Z2166 106) 108),(R (R Z5648 u112 112) u124 124),(R u108 (R u106 Z2166 106) 108),(R u108 (R u106 Z2166 106) 108)⟩,⟨(R u63 Z3024 63),Z6536,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z353,(R Z4080 u76 76),(R Z7537 u88 88),Z353⟩,⟨(R u26 Z1297 26),(R Z4980 u76 76),(R u26 Z1297 26),(R u26 Z1297 26)⟩,⟨Z2478,(R (R Z5869 u112 112) u124 124),Z2478,Z2478⟩,⟨(R u127 Z3250 127),Z6747,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z550 79),Z4368,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u94 (R Z1550 u86 86) 94),(R (R (R Z5161 u38 38) u102 102) u112 112),(R u94 (R Z1550 u86 86) 94),(R u94 (R Z1550 u86 86) 94)⟩,⟨Z2647,Z6098,Z2647,Z2647⟩,⟨Z3454,(R Z6947 u88 88),Z3454,Z3454⟩⟩,⟨⟨(R u79 Z744 79),(R Z4718 u112 112),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u108 (R u100 Z1862 100) 108),(R (R Z5410 u86 86) u124 124),(R u108 (R u100 Z1862 100) 108),(R u108 (R u100 Z1862 100) 108)⟩,⟨(R u127 Z2846 127),Z6280,(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3642,(R (R Z7174 u82 82) u88 88),Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3699,(R (R Z7207 u82 82) u88 88),(R u65 Z20 65)⟩,⟨(R u15 Z767 15),(R Z4752 u86 86),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1980,(R (R Z5455 u38 38) u102 102),Z1980,Z1980⟩,⟨Z2884,(R Z6356 u88 88),Z2884,Z2884⟩⟩,⟨⟨(R u1 Z211 1),Z3882,Z7421,(R u1 Z211 1)⟩,⟨Z1150,Z4878,Z1150,Z1150⟩,⟨Z2301,(R (R Z5724 u38 38) u102 102),Z2301,Z2301⟩,⟨(R u63 Z3137 63),Z6596,(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨Z394,Z4142,(R Z7566 u88 88),Z394⟩,⟨Z1377,(R (R Z5032 u76 76) u112 112),Z1377,Z1377⟩,⟨(R u113 Z2532 113),(R Z5964 u82 82),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u63 Z3272 63),(R Z6798 u88 88),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨Z643,(R (R Z4519 u38 38) u102 102),Z643,Z643⟩,⟨(R Z1657 u88 88),(R (R (R Z5318 u38 38) u86 86) u102 102),(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u49 Z2718 49),Z6148,(R u49 Z2718 49),(R u49 Z2718 49)⟩,⟨Z3519,Z7019,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3759,(R Z7235 u82 82),(R u1 Z39 1)⟩,⟨(R Z940 u20 20),(R (R (R Z4790 u38 38) u86 86) u102 102),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z2029,(R Z5486 u124 124),Z2029,Z2029⟩,⟨(R u49 Z2927 49),(R Z6400 u88 88),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R Z269 u38 38),Z3998,(R Z7491 u88 88),(R Z269 u38 38)⟩,⟨Z1191,(R Z4908 u76 76),Z1191,Z1191⟩,⟨Z2347,(R (R (R Z5802 u38 38) u102 102) u107 107),Z2347,Z2347⟩,⟨Z3183,Z6645,Z3183,Z3183⟩⟩,⟨⟨(R u65 Z434 65),(R Z4269 u86 86),Z7685,(R u65 Z434 65)⟩,⟨(R u26 Z1407 26),(R (R Z5082 u86 86) u107 107),(R u26 Z1407 26),(R u26 Z1407 26)⟩,⟨(R u49 Z2549 49),Z6016,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3327,Z6888,Z3327,Z3327⟩⟩,⟨⟨Z689,(R (R Z4601 u38 38) u102 102),Z689,Z689⟩,⟨(R u106 (R u100 Z1752 100) 106),(R Z5352 u86 86),(R u106 (R u100 Z1752 100) 106),(R u106 (R u100 Z1752 100) 106)⟩,⟨Z2762,(R Z6186 u82 82),Z2762,Z2762⟩,⟨Z3559,Z7070,Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3800,(R Z7275 u82 82),(R u1 Z91 1)⟩,⟨(R (R u84 Z1021 84) u88 88),Z4812,(R (R u84 Z1021 84) u88 88),(R (R u84 Z1021 84) u88 88)⟩,⟨Z2096,(R Z5606 u124 124),Z2096,Z2096⟩,⟨(R u26 Z2969 26),Z6458,(R u26 Z2969 26),(R u26 Z2969 26)⟩⟩,⟨⟨(R u15 Z318 15),(R Z4042 u124 124),(R Z7511 u88 88),(R u15 Z318 15)⟩,⟨Z1274,(R (R Z4947 u76 76) u86 86),Z1274,Z1274⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z5828 u112 112),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u94 Z3219 94),Z6713,(R u94 Z3219 94),(R u94 Z3219 94)⟩⟩,⟨⟨(R Z481 u42 42),(R (R Z4306 u86 86) u124 124),(R Z481 u42 42),(R Z481 u42 42)⟩,⟨(R u94 Z1482 94),(R Z5125 u124 124),(R u94 Z1482 94),(R u94 Z1482 94)⟩,⟨(R u49 Z2608 49),Z6054,(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3399,(R Z6918 u88 88),Z3399,Z3399⟩⟩,⟨⟨(R u94 Z717 94),(R Z4684 u107 107),(R u94 Z717 94),(R u94 Z717 94)⟩,⟨(R u108 (R u100 Z1849 100) 108),(R (R (R Z5387 u38 38) u86 86) u102 102),(R u108 (R u100 Z1849 100) 108),(R u108 (R u100 Z1849 100) 108)⟩,⟨(R (R Z2805 u86 86) u102 102),(R Z6232 u82 82),(R (R Z2805 u86 86) u102 102),(R (R Z2805 u86 86) u102 102)⟩,⟨Z3615,Z7104,Z3615,Z3615⟩⟩⟩,⟨⟨⟨Z152,Z3859,Z7380,Z152⟩,⟨Z1079,(R Z4847 u124 124),Z1079,Z1079⟩,⟨(R u106 Z2172 106),(R (R (R Z5674 u38 38) u102 102) u107 107),(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨(R u127 Z3057 127),Z6544,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z359,(R Z4090 u76 76),(R Z7542 u88 88),Z359⟩,⟨(R u26 Z1304 26),(R (R Z4989 u76 76) u124 124),(R u26 Z1304 26),(R u26 Z1304 26)⟩,⟨(R u49 Z2511 49),Z5878,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3254 127),(R Z6752 u82 82),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z576,(R Z4446 u107 107),Z576,Z576⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5166 u107 107),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R Z2669 u20 20),Z6106,(R Z2669 u20 20),(R Z2669 u20 20)⟩,⟨Z3460,(R Z6952 u88 88),Z3460,Z3460⟩⟩,⟨⟨(R u79 Z748 79),Z4728,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1885,(R (R Z5414 u86 86) u112 112),Z1885,Z1885⟩,⟨(R u127 Z2852 127),Z6292,(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3649,(R (R Z7188 u82 82) u88 88),Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3716,(R (R Z7212 u82 82) u88 88),(R u65 Z24 65)⟩,⟨(R u79 Z792 79),Z4757,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z2001,(R Z5460 u112 112),Z2001,Z2001⟩,⟨Z2897,(R Z6370 u88 88),Z2897,Z2897⟩⟩,⟨⟨(R u65 Z225 65),Z3886,Z7432,(R u65 Z225 65)⟩,⟨Z1168,(R Z4891 u107 107),Z1168,Z1168⟩,⟨Z2305,(R Z5740 u107 107),Z2305,Z2305⟩,⟨Z3149,Z6604,Z3149,Z3149⟩⟩,⟨⟨(R Z402 u88 88),(R (R Z4156 u38 38) u102 102),Z7617,(R Z402 u88 88)⟩,⟨Z1389,(R (R Z5047 u76 76) u112 112),Z1389,Z1389⟩,⟨(R u113 Z2536 113),Z5978,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u127 Z3294 127),(R Z6803 u88 88),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u79 Z648 79),(R Z4530 u107 107),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5324 u86 86),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2731 113),Z6164,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3530,(R Z7038 u82 82),Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3763,(R Z7249 u82 82),(R u1 Z43 1)⟩,⟨(R u84 Z950 84),(R (R Z4795 u86 86) u112 112),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z2040,(R Z5499 u112 112),Z2040,Z2040⟩,⟨(R u113 Z2940 113),Z6416,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z284,Z4005,(R Z7497 u88 88),Z284⟩,⟨Z1198,(R Z4913 u76 76),Z1198,Z1198⟩,⟨Z2358,(R (R (R Z5806 u38 38) u102 102) u107 107),Z2358,Z2358⟩,⟨Z3194,Z6660,Z3194,Z3194⟩⟩,⟨⟨(R u65 Z446 65),(R (R (R Z4280 u38 38) u86 86) u102 102),Z7752,(R u65 Z446 65)⟩,⟨(R (R (R Z1443 u76 76) u90 90) u124 124),(R (R Z5086 u86 86) u124 124),(R (R (R Z1443 u76 76) u90 90) u124 124),(R (R (R Z1443 u76 76) u90 90) u124 124)⟩,⟨(R u113 Z2569 113),Z6026,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3353,(R Z6901 u82 82),Z3353,Z3353⟩⟩,⟨⟨(R Z695 u30 30),(R (R (R Z4608 u38 38) u102 102) u112 112),(R Z695 u30 30),(R Z695 u30 30)⟩,⟨Z1783,(R Z5360 u86 86),Z1783,Z1783⟩,⟨(R Z2774 u38 38),(R Z6198 u82 82),(R Z2774 u38 38),(R Z2774 u38 38)⟩,⟨Z3574,(R Z7082 u88 88),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3816,(R Z7290 u82 82),(R u1 Z103 1)⟩,⟨Z1026,Z4830,Z1026,Z1026⟩,⟨(R Z2108 u42 42),(R (R (R Z5621 u38 38) u102 102) u112 112),(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u26 Z2983 26),Z6468,(R u26 Z2983 26),(R u26 Z2983 26)⟩⟩,⟨⟨(R u79 Z334 79),(R Z4049 u76 76),(R Z7527 u88 88),(R u79 Z334 79)⟩,⟨(R Z1283 u90 90),(R (R Z4951 u76 76) u86 86),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R Z5833 u112 112) u124 124),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3224,Z6727,Z3224,Z3224⟩⟩,⟨⟨Z512,Z4318,Z512,Z512⟩,⟨Z1499,(R Z5136 u124 124),Z1499,Z1499⟩,⟨(R u113 Z2623 113),Z6066,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3433,(R Z6932 u88 88),Z3433,Z3433⟩⟩,⟨⟨(R u15 Z728 15),(R Z4704 u124 124),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u108 (R u100 Z1853 100) 108),(R Z5394 u86 86),(R u108 (R u100 Z1853 100) 108),(R u108 (R u100 Z1853 100) 108)⟩,⟨(R u63 Z2814 63),Z6244,(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3619,Z7117,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u84 Z173 84),Z3863,(R Z7401 u88 88),(R u84 Z173 84)⟩,⟨Z1086,(R Z4853 u107 107),Z1086,Z1086⟩,⟨(R u108 (R u106 Z2176 106) 108),(R (R (R Z5678 u38 38) u102 102) u124 124),(R u108 (R u106 Z2176 106) 108),(R u108 (R u106 Z2176 106) 108)⟩,⟨Z3080,Z6560,Z3080,Z3080⟩⟩,⟨⟨Z366,(R (R Z4108 u76 76) u112 112),(R Z7546 u88 88),Z366⟩,⟨(R (R u26 Z1314 26) u30 30),(R (R (R Z5003 u38 38) u76 76) u102 102),(R (R u26 Z1314 26) u30 30),(R (R u26 Z1314 26) u30 30)⟩,⟨(R u49 Z2517 49),Z5890,(R u49 Z2517 49),(R u49 Z2517 49)⟩,⟨(R u127 Z3259 127),(R Z6758 u82 82),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R Z588 u44 44),(R Z4462 u124 124),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5183 u112 112),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R (R Z2673 u20 20) u36 36),(R Z6113 u88 88),(R (R Z2673 u20 20) u36 36),(R (R Z2673 u20 20) u36 36)⟩,⟨Z3467,(R Z6958 u88 88),Z3467,Z3467⟩⟩,⟨⟨(R u79 Z754 79),(R Z4736 u76 76),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R Z1893 u38 38),Z5432,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨Z2862,Z6302,Z2862,Z2862⟩,⟨Z3665,(R Z7193 u82 82),Z3665,Z3665⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33881 ok33881)
