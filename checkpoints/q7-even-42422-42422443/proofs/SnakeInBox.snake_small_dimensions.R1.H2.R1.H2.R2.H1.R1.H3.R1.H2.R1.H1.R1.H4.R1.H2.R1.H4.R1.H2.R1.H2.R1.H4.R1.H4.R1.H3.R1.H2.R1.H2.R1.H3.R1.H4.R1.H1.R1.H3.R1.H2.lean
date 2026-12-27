import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H3_R1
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
private def s25099 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 864780749122306076) (lf 90117) (lf 90117)) (node (lf 25841543503883) (lf 138546787385388) (lf 25841543503883) (lf 25841543503883)) (node (lf 65426915254355) (lf 990868890009763852) (lf 65426915254355) (lf 65426915254355)) (node (lf 114852675792889672658419772) (lf 828760192534904882) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 11476885643) (lf 10939531316) (lf 11476885643) (lf 11476885643)) (node (lf 64325255864341) (lf 122608834625599) (lf 64325255864341) (lf 64325255864341)) (node (lf 942187) (lf 7305739396888977145876) (lf 942187) (lf 942187)) (node (lf 3285391) (lf 9002956972751445442630) (lf 3285391) (lf 3285391))) (node (node (lf 12282159251) (lf 1117010368419266646) (lf 12282159251) (lf 12282159251)) (node (lf 35738222026797) (lf 129757338239012) (lf 35738222026797) (lf 35738222026797)) (node (lf 16040943787) (lf 134148203773988) (lf 16040943787) (lf 16040943787)) (lf 3440961)) (node (node (lf 221207) (lf 7084387479601361141788) (lf 221207) (lf 221207)) (node (lf 56630687948871) (lf 122608163520572) (lf 56630687948871) (lf 56630687948871)) (node (lf 2023543) (lf 9002839863767970807850) (lf 2023543) (lf 2023543)) (lf 3277173))) (node (node (node (lf 1597579) (lf 100066497314860) (lf 1597579) (lf 1597579)) (node (lf 33538124898317) (lf 105560632983604) (lf 33538124898317) (lf 33538124898317)) (node (lf 189122443157590) (lf 6789203536828359393292) (lf 189122443157590) (lf 189122443157590)) (node (lf 139104664527037) (lf 846777890921480248) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 3154239495) (lf 981891933365026870) (lf 3154239495) (lf 3154239495)) (node (lf 135802102669491) (lf 860268902083624972) (lf 135802102669491) (lf 135802102669491)) (node (lf 1990819) (lf 765703198936973348) (lf 1990819) (lf 1990819)) (lf 3293461)) (node (node (lf 101165808402568) (lf 1135043458626453624) (lf 101165808402568) (lf 101165808402568)) (node (lf 68723570810925) (lf 122606955561002) (lf 68723570810925) (lf 68723570810925)) (node (lf 7584211051) (lf 1062977062656868388) (lf 7584211051) (lf 7584211051)) (lf 3244363)) (node (node (lf 1826959) (lf 1116978477548699676) (lf 1826959) (lf 1826959)) (node (lf 50033081278475) (lf 122610311200836) (lf 50033081278475) (lf 50033081278475)) (node (lf 66528440393817) (lf 127555295051826) (lf 66528440393817) (lf 66528440393817)) (lf 3506557))) (node (node (node (lf 10000375941) (lf 138551552344108) (lf 10000375941) (lf 10000375941)) (node (lf 131403384938639) (lf 136347495825460) (lf 131403384938639) (lf 131403384938639)) (node (lf 9224371956933029609626) (lf 9003001976861882023948) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 2105595) (lf 9003002001051137835064) (lf 2105595) (lf 2105595))) (node (node (lf 5570256915) (lf 1135009371618508858) (lf 5570256915) (lf 5570256915)) (node (lf 66524816023605) (lf 1062954524816015372) (lf 66524816023605) (lf 66524816023605)) (node (lf 1892455) (lf 557092) (lf 1892455) (lf 1892455)) (lf 3326245)) (node (node (lf 14698373275) (lf 105557411659792) (lf 14698373275) (lf 14698373275)) (node (lf 516143) (lf 14966898758) (lf 516143) (lf 516143)) (node (lf 7852679219) (lf 6936777503711955402790) (lf 7852679219) (lf 7852679219)) (lf 3490139)) (node (node (lf 1368227) (lf 6442876972) (lf 1368227) (lf 1368227)) (node (lf 1941645) (lf 127550328864831) (lf 1941645) (lf 1941645)) (node (lf 141303956283577) (lf 12617187388) (lf 141303956283577) (lf 141303956283577)) (lf 10939170832))) (node (node (node (lf 7305658333200028598407) (lf 95668451278894) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1089971177395601554) (lf 981890279399964736) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 16980353181) (lf 101165002326036) (lf 16980353181) (lf 16980353181)) (node (lf 8658067569) (lf 1098981670956761148) (lf 8658067569) (lf 8658067569))) (node (node (lf 1243022085866012676) (lf 1135012670153392192) (lf 1243022085866012676) (lf 1243022085866012676)) (node (lf 103916399648939) (lf 1099000914557960212) (lf 103916399648939) (lf 103916399648939)) (node (lf 8121098345) (lf 846777889042399268) (lf 8121098345) (lf 8121098345)) (lf 3391797)) (node (node (lf 121508719730843) (lf 864776894657429532) (lf 121508719730843) (lf 121508719730843)) (node (lf 1153027620231151776) (lf 105015306387506) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 68727329415221) (lf 1098969576328855590) (lf 68727329415221) (lf 68727329415221)) (lf 3342691)) (node (node (lf 1035927981061849222) (lf 105559559241772) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 14430134419) (lf 103363220307976) (lf 14430134419) (lf 14430134419)) (node (lf 16980599003) (lf 129755928952906) (lf 16980599003) (lf 16980599003)) (lf 136350381572112)))) (node (node (node (node (lf 155659) (lf 963877533110681628) (lf 155659) (lf 155659)) (node (lf 90068884532267569981440010) (lf 1116988373152989230) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 65426915254295) (lf 7748398199865981878284) (lf 65426915254295) (lf 65426915254295)) (node (lf 114852675792886373586534460) (lf 8707691962986127622194) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 24740957921293) (lf 136347495333923) (lf 24740957921293) (lf 24740957921293)) (node (lf 64324987297813) (lf 12818907144) (lf 64324987297813) (lf 64324987297813)) (node (lf 1925349) (lf 846758099712180244) (lf 1925349) (lf 1925349)) (node (lf 3326217) (lf 1044946171204403274) (lf 3326217) (lf 3326217))) (node (node (lf 14429905047) (lf 119859854573658) (lf 14429905047) (lf 14429905047)) (node (lf 33539064504349) (lf 14966636582) (lf 33539064504349) (lf 33539064504349)) (node (lf 9224444023324234301610) (lf 1062958370958917668) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3547567)) (node (node (lf 1319067) (lf 864776895597117468) (lf 1319067) (lf 1319067)) (node (lf 12027736550504384708614) (lf 1004418178241675324) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7986667575) (lf 9002902914162754109482) (lf 7986667575) (lf 7986667575)) (lf 3375481))) (node (node (node (lf 872488965) (lf 107215269134380) (lf 872488965) (lf 872488965)) (node (lf 59927477723173) (lf 6443089972) (lf 59927477723173) (lf 59927477723173)) (node (lf 67626206978123) (lf 7748461250260765179916) (lf 67626206978123) (lf 67626206978123)) (node (lf 9445872513900345131196) (lf 101160975892536) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 11745222791) (lf 107214598438966) (lf 11745222791) (lf 11745222791)) (node (lf 9076653869361651925158) (lf 14966423564) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 7852597349) (lf 846767993437601828) (lf 7852597349) (lf 7852597349)) (lf 3440925)) (node (node (lf 6107144219) (lf 1116978477548142608) (lf 6107144219) (lf 6107144219)) (node (lf 139101174472891) (lf 122606955724842) (lf 139101174472891) (lf 139101174472891)) (node (lf 7449731119) (lf 8560054953404329705510) (lf 7449731119) (lf 7449731119)) (lf 3457359)) (node (node (lf 6509830173) (lf 95661001654316) (lf 6509830173) (lf 6509830173)) (node (lf 99740291233317385788735498) (lf 1004423676470984774) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 66528306077753) (lf 12348588088) (lf 66528306077753) (lf 66528306077753)) (lf 3408255))) (node (node (node (lf 4764852231) (lf 837765199141748782) (lf 4764852231) (lf 4764852231)) (node (lf 1071961176664227982) (lf 864793390553235514) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 53332555816989) (lf 891794094777729044) (lf 53332555816989) (lf 53332555816989)) (node (lf 2105535) (lf 891816085010546748) (lf 2105535) (lf 2105535))) (node (node (lf 10403094675) (lf 105558351306816) (lf 10403094675) (lf 10403094675)) (node (lf 136902151184567) (lf 1004393986301149204) (lf 136902151184567) (lf 136902151184567)) (node (lf 6912794663) (lf 720932) (lf 6912794663) (lf 6912794663)) (lf 3457321)) (node (node (lf 51129237069837) (lf 963875879145439248) (lf 51129237069837) (lf 51129237069837)) (node (lf 1564847) (lf 1826904) (lf 1564847) (lf 1564847)) (node (lf 111830139851395719213236274) (lf 828753595465138214) (lf 111830139851395719213236274) (lf 111830139851395719213236274)) (lf 3318163)) (node (node (lf 3020201989) (lf 864791188308672556) (lf 3020201989) (lf 3020201989)) (node (lf 12322920488879339945998) (lf 1099000919389798492) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 1153058410315284664) (lf 134153036005436) (lf 1153058410315284664) (lf 1153058410315284664)) (lf 105564055535632))) (node (node (node (lf 1122437) (lf 100066497314868) (lf 1122437) (lf 1122437)) (node (lf 31339638579221) (lf 1116998268757999680) (lf 31339638579221) (lf 31339638579221)) (node (lf 778331) (lf 111060607123476) (lf 778331) (lf 778331)) (node (lf 8658034785) (lf 108857557303364) (lf 8658034785) (lf 8658034785))) (node (node (lf 1220755) (lf 119859854393422) (lf 1220755) (lf 1220755)) (node (lf 138001394393259) (lf 1564708) (lf 138001394393259) (lf 138001394393259)) (node (lf 136355080093924) (lf 1062950674377408548) (lf 136355080093924) (lf 136355080093924)) (lf 3424567)) (node (node (lf 121508719763613) (lf 85768349777948) (lf 121508719763613) (lf 121508719763613)) (node (lf 581699) (lf 1004418177570586674) (lf 581699) (lf 581699)) (node (lf 13724936103172250681396) (lf 101166478721066) (lf 13724936103172250681396) (lf 13724936103172250681396)) (lf 3309933)) (node (node (lf 7046750245) (lf 117653516173356) (lf 7046750245) (lf 7046750245)) (node (lf 8929206034056095482002) (lf 129751499767816) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16846250203) (lf 129756465823826) (lf 16846250203) (lf 16846250203)) (lf 85764860043292)))) (node (node (node (node (lf 1335429) (lf 89620667564060) (lf 1335429) (lf 1335429)) (node (lf 837765199679471754) (lf 864793387331960884) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 135804116164807) (lf 9395798028) (lf 135804116164807) (lf 135804116164807)) (node (lf 139105067180221) (lf 891810587452407858) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 9887652997286160605188) (lf 138551552344116) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 30239992635415) (lf 1004406080123928584) (lf 30239992635415) (lf 30239992635415)) (node (lf 1925351) (lf 81369766592532) (lf 1925351) (lf 1925351)) (node (lf 3408145) (lf 1044956066809086040) (lf 3408145) (lf 3408145))) (node (node (lf 10805747849) (lf 10939662432) (lf 10805747849) (lf 10805747849)) (node (lf 68723570860061) (lf 1004411579695415334) (lf 68723570860061) (lf 68723570860061)) (node (lf 68727060930605) (lf 115454627168292) (lf 68727060930605) (lf 68727060930605)) (lf 3260741)) (node (node (lf 1826977) (lf 864776897878818844) (lf 1826977) (lf 1826977)) (node (lf 1035945575395639430) (lf 1098983325056270396) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16712130743) (lf 1098971775352111146) (lf 16712130743) (lf 16712130743)) (lf 3506553))) (node (node (node (lf 1409392645) (lf 119857706909740) (lf 1409392645) (lf 1409392645)) (node (lf 1433647) (lf 117655261069364) (lf 1433647) (lf 1433647)) (node (lf 67626072629275) (lf 7305757406889440149516) (lf 67626072629275) (lf 67626072629275)) (node (lf 9445872510601273245884) (lf 909828285704781880) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 1224996691971784716) (lf 864793393975787578) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 1515577) (lf 860290892316508172) (lf 1515577) (lf 1515577)) (node (lf 7315693637) (lf 11408850980) (lf 7315693637) (lf 7315693637)) (lf 3359007)) (node (node (lf 10537361555) (lf 102258474057744) (lf 10537361555) (lf 10537361555)) (node (lf 138551351550138) (lf 14966734898) (lf 138551351550138) (lf 138551351550138)) (node (lf 62129856946281) (lf 11140628518) (lf 62129856946281) (lf 62129856946281)) (lf 3227987)) (node (node (lf 1319069) (lf 1116988373152940076) (lf 1319069) (lf 1319069)) (node (lf 1053962173196812426) (lf 1004423676739420234) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 113643749955258445950943320) (lf 120958627840056) (lf 113643749955258445950943320) (lf 113643749955258445950943320)) (lf 3539327))) (node (node (node (lf 9597689991) (lf 95668451000366) (lf 9597689991) (lf 9597689991)) (node (lf 32439150206995) (lf 981890277923471424) (lf 32439150206995) (lf 32439150206995)) (node (lf 1810651) (lf 91269397528596) (lf 1810651) (lf 1810651)) (node (lf 2023663) (lf 9002902924058358759484) (lf 2023663) (lf 2023663))) (node (node (lf 14161207443) (lf 981890282822516800) (lf 14161207443) (lf 14161207443)) (node (lf 1531963) (lf 1004400583371014164) (lf 1531963) (lf 1531963)) (node (lf 16040911047) (lf 16375513124) (lf 16040911047) (lf 16040911047)) (lf 3391789)) (node (node (lf 51131384569869) (lf 1135012667535654928) (lf 51131384569869) (lf 51131384569869)) (node (lf 96718788228421268288241696) (lf 15570108511) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 16443662515) (lf 8117396146029278461990) (lf 16443662515) (lf 16443662515)) (lf 3473761)) (node (node (lf 3691372583) (lf 864793387331960876) (lf 3691372583) (lf 3691372583)) (node (lf 50033618214931) (lf 81372987424776) (lf 50033618214931) (lf 50033618214931)) (node (lf 2056315) (lf 14764703812) (lf 2056315) (lf 2056315)) (lf 117658683621392))) (node (node (node (lf 2885902347) (lf 105557411659811) (lf 2885902347) (lf 2885902347)) (node (lf 64325524299827) (lf 136347495694414) (lf 64325524299827) (lf 64325524299827)) (node (lf 1827031) (lf 127553281785876) (lf 1827031) (lf 1827031)) (node (lf 8657838145) (lf 115454627168324) (lf 8657838145) (lf 8657838145))) (node (node (lf 1220741) (lf 13087146062) (lf 1220741) (lf 1220741)) (node (lf 138001260044443) (lf 122607894986788) (lf 138001260044443) (lf 138001260044443)) (node (lf 7449960523) (lf 990895278289027108) (lf 7449960523) (lf 7449960523)) (lf 3359035)) (node (node (lf 6936696433977169445004) (lf 837755296490618908) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 1663171) (lf 1098983324385181746) (lf 1663171) (lf 1663171)) (node (lf 139104933028083) (lf 127554758180906) (lf 139104933028083) (lf 139104933028083)) (lf 3408241)) (node (node (lf 3825508361) (lf 117655261069356) (lf 3825508361) (lf 3825508361)) (node (lf 16443482261) (lf 9002857859474782650376) (lf 16443482261) (lf 16443482261)) (node (lf 2072701) (lf 15838576728) (lf 2072701) (lf 2072701)) (lf 783715955829489692)))) (node (node (node (node (lf 1335431) (lf 1135014318951071772) (lf 1335431) (lf 1335431)) (node (lf 8633913991695749628042) (lf 105558351282228) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1108007568553951382) (lf 120955675049996) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 141304224719037) (lf 9002956961756329164850) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 1171471) (lf 100066497511478) (lf 1171471) (lf 1171471)) (node (lf 93696104730989123407855638) (lf 122604674023432) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1990891) (lf 945837291514511380) (lf 1990891) (lf 1990891)) (lf 3391763)) (node (node (lf 828750302433935496) (lf 138551552344160) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 35738221912093) (lf 1062972118746890278) (lf 35738221912093) (lf 35738221912093)) (node (lf 16980484331) (lf 127550328864804) (lf 16980484331) (lf 16980484331)) (lf 3211591)) (node (node (lf 1826971) (lf 8043744272225569259548) (lf 1826971) (lf 1826971)) (node (lf 1908873) (lf 115454224400447) (lf 1908873) (lf 1908873)) (node (lf 16577781943) (lf 111062620389426) (lf 16577781943) (lf 16577781943)) (lf 3375485))) (node (node (node (lf 4630683653) (lf 10939662380) (lf 4630683653) (lf 4630683653)) (node (lf 11142328850567594819598) (lf 1135026961187029044) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 120410684874907) (lf 7748524300655548481548) (lf 120410684874907) (lf 120410684874907)) (node (lf 1007727) (lf 990893079266000952) (lf 1007727) (lf 1007727))) (node (node (lf 1543675923) (lf 102265520914490) (lf 1543675923) (lf 1543675923)) (node (lf 4362543159) (lf 1004418175020449804) (lf 4362543159) (lf 4362543159)) (node (lf 6778560549) (lf 1044928579017981988) (lf 6778560549) (lf 6778560549)) (lf 3178789)) (node (node (lf 12550627475) (lf 6442811408) (lf 12550627475) (lf 12550627475)) (node (lf 138551351550108) (lf 12617244732) (lf 138551351550108) (lf 138551351550108)) (node (lf 1657395039200706664) (lf 127554489745446) (lf 1657395039200706664) (lf 1657395039200706664)) (lf 3277145)) (node (node (lf 303139) (lf 105557411659820) (lf 303139) (lf 303139)) (node (lf 14832722061) (lf 1062972121699680338) (lf 14832722061) (lf 14832722061)) (node (lf 136905775554793) (lf 12617023548) (lf 136905775554793) (lf 136905775554793)) (lf 107212852920336))) (node (node (node (lf 11208351879) (lf 963877534318641198) (lf 11208351879) (lf 11208351879)) (node (lf 102816619585683) (lf 1135012667535769664) (lf 102816619585683) (lf 102816619585683)) (node (lf 14832853149) (lf 7305676346494193844244) (lf 14832853149) (lf 14832853149)) (node (lf 1958079) (lf 8707809062073997606972) (lf 1958079) (lf 1958079))) (node (node (lf 7748434236364146507923) (lf 105564055928896) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 67623924949035) (lf 1004418175557320724) (lf 67623924949035) (lf 67623924949035)) (node (lf 15503777959) (lf 945853783786012708) (lf 15503777959) (lf 15503777959)) (lf 3522863)) (node (node (lf 85837127663781805736230924) (lf 783712100156801052) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 141300197728441) (lf 16376389748) (lf 141300197728441) (lf 141300197728441)) (node (lf 16846315699) (lf 8560136018197622521894) (lf 16846315699) (lf 16846315699)) (lf 3162467)) (node (node (lf 100617059360903) (lf 1135009369000722476) (lf 100617059360903) (lf 100617059360903)) (node (lf 12470512451469747699730) (lf 6936723444023752441864) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 8255332443) (lf 115462009143366) (lf 8255332443) (lf 8255332443)) (lf 10939531280))) (node (node (node (lf 11476770955) (lf 13086867508) (lf 11476770955) (lf 11476770955)) (node (lf 33538930286629) (lf 1135043453861691488) (lf 33538930286629) (lf 33538930286629)) (node (lf 12987084341976450662432) (lf 7748434233061047418900) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 3162371) (lf 1062977062656868420) (lf 3162371) (lf 3162371))) (node (node (lf 1237139) (lf 138551552344142) (lf 1237139) (lf 1237139)) (node (lf 9224227824150619963546) (lf 122609103093796) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 16846266603) (lf 115454224400420) (lf 16846266603) (lf 16846266603)) (lf 3522875)) (node (node (lf 8117414155484147122316) (lf 85768349843484) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1459221259480481796) (lf 122607895248952) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 16980582645) (lf 7453313361573549899818) (lf 16980582645) (lf 16980582645)) (lf 3506545)) (node (node (lf 1333096278577676296) (lf 1117012562409111596) (lf 1333096278577676296) (lf 1333096278577676296)) (node (lf 134155184259220) (lf 7748299120674179547148) (lf 134155184259220) (lf 134155184259220)) (node (lf 68727329366077) (lf 134155183489116) (lf 68727329366077) (lf 68727329366077)) (lf 819744752848519196))))) (node (node (node (node (node (lf 155653) (lf 878307490923020316) (lf 155653) (lf 155653)) (node (lf 58827026571307) (lf 136347495825452) (lf 58827026571307) (lf 58827026571307)) (node (lf 48934106587159) (lf 91268860657676) (lf 48934106587159) (lf 48934106587159)) (node (lf 114852675792889672658288700) (lf 7305739413381651562546) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 13624369291) (lf 13087014964) (lf 13624369291) (lf 13624369291)) (node (lf 33538661720085) (lf 105012487553032) (lf 33538661720085) (lf 33538661720085)) (node (lf 876579) (lf 7748461254658811691028) (lf 876579) (lf 876579)) (node (lf 3326211) (lf 1098987168514900038) (lf 3326211) (lf 3326211))) (node (node (lf 14429642899) (lf 1135024766928781398) (lf 14429642899) (lf 14429642899)) (node (lf 35738222026781) (lf 134155384815652) (lf 35738222026781) (lf 35738222026781)) (node (lf 16846250187) (lf 909835981346619428) (lf 16846250187) (lf 16846250187)) (lf 3473729)) (node (node (lf 221199) (lf 837755300114546716) (lf 221199) (lf 221199)) (node (lf 47834057990151) (lf 891816085010505788) (lf 47834057990151) (lf 47834057990151)) (node (lf 8121147479) (lf 891806189405896746) (lf 8121147479) (lf 8121147479)) (lf 3309941))) (node (node (node (lf 1597587) (lf 107214597963820) (lf 1597587) (lf 1597587)) (node (lf 59927477723179) (lf 1116998268757737524) (lf 59927477723179) (lf 59927477723179)) (node (lf 189124053770326) (lf 7305712370893166362636) (lf 189124053770326) (lf 189124053770326)) (node (lf 139104664395965) (lf 8117414170323392626744) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 5301723143) (lf 100066497658934) (lf 5301723143) (lf 5301723143)) (node (lf 135802102669479) (lf 122604942032908) (lf 135802102669479) (lf 135802102669479)) (node (lf 8929278100447367282850) (lf 11140382756) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3326229)) (node (node (lf 101165808386184) (lf 85764859985936) (lf 101165808386184) (lf 101165808386184)) (node (lf 68723570810909) (lf 1004411579963850794) (lf 68723570810909) (lf 68723570810909)) (node (lf 7584211047) (lf 1099005860212703268) (lf 7584211047) (lf 7584211047)) (lf 3260747)) (node (node (lf 8191210140627507527822) (lf 1134992876326617116) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 12175256455500754599946) (lf 134153237332036) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 66528440295513) (lf 129754318340146) (lf 66528440295513) (lf 66528440295513)) (lf 3539325))) (node (node (node (lf 1105927) (lf 95668450787374) (lf 1105927) (lf 1105927)) (node (lf 855780147877691534) (lf 1135043453861691444) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 9224371956382669815962) (lf 9932406804) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2105591) (lf 8707908139066776682552) (lf 2105591) (lf 2105591))) (node (node (lf 5570453523) (lf 1135014320964337722) (lf 5570453523) (lf 5570453523)) (node (lf 8120639541) (lf 1098983321835044876) (lf 8120639541) (lf 8120639541)) (node (lf 7047274567) (lf 13288128548) (lf 7047274567) (lf 7047274567)) (lf 3162407)) (node (node (lf 8043618171440365453450) (lf 117653515960336) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1581247) (lf 14094426194) (lf 1581247) (lf 1581247)) (node (lf 7986896947) (lf 801731999043043366) (lf 7986896947) (lf 7986896947)) (lf 3178845)) (node (node (lf 1400995) (lf 7516618796) (lf 1400995) (lf 1400995)) (node (lf 129757137682572) (lf 129749620555839) (lf 129757137682572) (lf 129757137682572)) (node (lf 136905641238713) (lf 120958896275516) (lf 136905641238713) (lf 136905641238713)) (lf 13086654480))) (node (node (node (lf 1122313) (lf 1116988376039227438) (lf 1122313) (lf 1122313)) (node (lf 1089973376418857106) (lf 9150566950839874437184) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 16980353181) (lf 103364025614356) (lf 16980353181) (lf 16980353181)) (node (lf 8658067553) (lf 9003002003250161090620) (lf 8658067553) (lf 8658067553))) (node (node (lf 10182836931262867980292) (lf 1135014321366990912) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 103916399648923) (lf 122606686879780) (lf 103916399648923) (lf 103916399648923)) (node (lf 13282196226605860044900) (lf 945857082320945188) (lf 13282196226605860044900) (lf 13282196226605860044900)) (lf 3424565)) (node (node (lf 88521223348365) (lf 85767141818396) (lf 88521223348365) (lf 88521223348365)) (node (lf 1153027620231119008) (lf 122607492431922) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 68727597867061) (lf 8707908129171172032550) (lf 68727597867061) (lf 68727597867061)) (lf 3211625)) (node (node (lf 8486322024707295297670) (lf 105560632983596) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 16309248211) (lf 9127362568) (lf 16309248211) (lf 16309248211)) (node (lf 16980598971) (lf 134153975529546) (lf 16980598971) (lf 16980598971)) (lf 136352529055760)))) (node (node (node (node (lf 77978150488493595035746308) (lf 981891931620196380) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 102816082649227) (lf 9298023799943902789678) (lf 102816082649227) (lf 102816082649227)) (node (lf 65426781003847) (lf 97865930522636) (lf 65426781003847) (lf 65426781003847)) (node (lf 139105067245805) (lf 9002839868166017318962) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 9887652990688889487364) (lf 136350381572148) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 93091568025198314593337380) (lf 14966390792) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1990885) (lf 9002857866071852417044) (lf 1990885) (lf 1990885)) (node (lf 3178765) (lf 1098989367538155594) (lf 3178765) (lf 3178765))) (node (node (lf 10134659209) (lf 1117012567442522202) (lf 10134659209) (lf 10134659209)) (node (lf 68723570860085) (lf 1004400584578973734) (lf 68723570860085) (lf 68723570860085)) (node (lf 1941613) (lf 1098987168514752548) (lf 1941613) (lf 1941613)) (lf 3178821)) (node (node (lf 1319063) (lf 7896071240443822080028) (lf 1319063) (lf 1319063)) (node (lf 15503909063) (lf 122608163684412) (lf 15503909063) (lf 15503909063)) (node (lf 16712130803) (lf 8707809052178392956970) (lf 16712130803) (lf 16712130803)) (lf 3408249))) (node (node (node (lf 1409359877) (lf 10939383852) (lf 1409359877) (lf 1409359877)) (node (lf 59926403915789) (lf 136347495546932) (lf 59926403915789) (lf 59926403915789)) (node (lf 51133398212635) (lf 8117396131735627300876) (lf 51133398212635) (lf 51133398212635)) (node (lf 9445872513900345000124) (lf 7453376419664914595896) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 95667109314694) (lf 1116999922186387510) (lf 95667109314694) (lf 95667109314694)) (node (lf 9076653869361651925142) (lf 860285394758287372) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 7047258181) (lf 91265370996772) (lf 7047258181) (lf 7047258181)) (lf 3473693)) (node (node (lf 3959644179) (lf 95660598984720) (lf 3959644179) (lf 3959644179)) (node (lf 139100906021021) (lf 1004423674591936554) (lf 139100906021021) (lf 139100906021021)) (node (lf 16040943791) (lf 97867675353126) (lf 16040943791) (lf 16040943791)) (lf 3490127)) (node (node (lf 4362346513) (lf 95662746484780) (lf 4362346513) (lf 4362346513)) (node (lf 15772377291) (lf 1099000917913403462) (lf 15772377291) (lf 15772377291)) (node (lf 66528305946681) (lf 111063023042616) (lf 66528305946681) (lf 66528305946681)) (lf 3441023))) (node (node (node (lf 4764917767) (lf 864786796906020910) (lf 4764917767) (lf 4764917767)) (node (lf 8781505959233624260750) (lf 9150449853951027707962) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 68725718605853) (lf 945837291111481364) (lf 68725718605853) (lf 68725718605853)) (node (lf 2056439) (lf 945859281344299068) (lf 2056439) (lf 2056439))) (node (node (lf 12013707411) (lf 107215269249088) (lf 12013707411) (lf 12013707411)) (node (lf 16711622839) (lf 12819005460) (lf 16711622839) (lf 16711622839)) (node (lf 16040927463) (lf 14764703780) (lf 16040927463) (lf 16040927463)) (lf 3162411)) (node (node (lf 33537050976269) (lf 981890277923356688) (lf 33537050976269) (lf 33537050976269)) (node (lf 1581121) (lf 14967079004) (lf 1581121) (lf 1581121)) (node (lf 16577896691) (lf 7453313359374526644262) (lf 16577896691) (lf 16577896691)) (lf 3375457)) (node (node (lf 3557072901) (lf 100062001020972) (lf 3557072901) (lf 3557072901)) (node (lf 12322920488879339913230) (lf 1099008066416705644) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 1121531563521933496) (lf 13288128580) (lf 1121531563521933496) (lf 1121531563521933496)) (lf 107215269134352))) (node (node (node (lf 1138699) (lf 107214597963828) (lf 1138699) (lf 1138699)) (node (lf 64325255864371) (lf 1135012667535917120) (lf 64325255864371) (lf 64325255864371)) (node (lf 778327) (lf 115458653700116) (lf 778327) (lf 778327)) (node (lf 8658034753) (lf 1098987168514752580) (lf 8658034753) (lf 8658034753))) (node (node (lf 10537312403) (lf 10939531342) (lf 10537312403) (lf 10537312403)) (node (lf 138001394393243) (lf 1826852) (lf 138001394393243) (lf 138001394393243)) (node (lf 1925227) (lf 1098979471933243428) (lf 1925227) (lf 1925227)) (lf 3473719)) (node (node (lf 103914386137229) (lf 85769423519772) (lf 103914386137229) (lf 103914386137229)) (node (lf 614467) (lf 122607492595762) (lf 614467) (lf 614467)) (node (lf 13724918087124272316468) (lf 103365502009386) (lf 13724918087124272316468) (lf 13724918087124272316468)) (lf 3342701)) (node (node (lf 3825524745) (lf 7516831788) (lf 3825524745) (lf 3825524745)) (node (lf 16443482323) (lf 134149546344456) (lf 16443482323) (lf 16443482323)) (node (lf 16846250171) (lf 134154512400466) (lf 16846250171) (lf 16846250171)) (lf 89620667007004)))) (node (node (node (node (lf 1597573) (lf 107212853608476) (lf 1597573) (lf 1597573)) (node (lf 1053944579064422562) (lf 102262098051124) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 118211661586583) (lf 111060070252556) (lf 118211661586583) (lf 118211661586583)) (node (lf 139105067049149) (lf 945853783786160178) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 10537246859) (lf 878304194132918326) (lf 10537246859) (lf 10537246859)) (node (lf 65424633258023) (lf 122604673859592) (lf 65424633258023) (lf 65424633258023)) (node (lf 1990887) (lf 7453376399873705295892) (lf 1990887) (lf 1990887)) (lf 3457297)) (node (node (lf 12416458901) (lf 13087146080) (lf 12416458901) (lf 12416458901)) (node (lf 35738221977645) (lf 1004413778718703654) (lf 35738221977645) (lf 35738221977645)) (node (lf 68726792429613) (lf 1062964968028782628) (lf 68726792429613) (lf 68726792429613)) (lf 3293509)) (node (node (lf 1269911) (lf 9150449837458353291292) (lf 1269911) (lf 1269911)) (node (lf 1908935) (lf 1099000917242314812) (lf 1908935) (lf 1908935)) (node (lf 16577880279) (lf 101167015591986) (lf 16577880279) (lf 16577880279)) (lf 3539321))) (node (node (node (lf 2483134469) (lf 119859854393388) (lf 2483134469) (lf 2483134469)) (node (lf 25841409253391) (lf 1117010363385823284) (lf 25841409253391) (lf 25841409253391)) (node (lf 104576584825608357357961242) (lf 7748479264659274694668) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 1056891) (lf 8707773031077955321912) (lf 1056891) (lf 1056891))) (node (node (lf 1224996691971784712) (lf 878307492936286266) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 35737953558581) (lf 122604942295052) (lf 35737953558581) (lf 35737953558581)) (node (lf 7315693605) (lf 891806189405683748) (lf 7315693605) (lf 7315693605)) (lf 3408159)) (node (node (lf 10537361547) (lf 105557411594256) (lf 10537361547) (lf 10537361547)) (node (lf 1135012671898730652) (lf 12819300408) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 1657386792662171752) (lf 115459861659686) (lf 1657386792662171752) (lf 1657386792662171752)) (lf 3277139)) (node (node (lf 12953329821) (lf 1135002771930857516) (lf 12953329821) (lf 12953329821)) (node (lf 1810635) (lf 1099000918181838922) (lf 1810635) (lf 1810635)) (node (lf 113643749955258445950943288) (lf 127555697705016) (lf 113643749955258445950943288) (lf 113643749955258445950943288)) (lf 13086654499))) (node (node (node (lf 10134560903) (lf 95662746656814) (lf 10134560903) (lf 10134560903)) (node (lf 63225878470707) (lf 105559559356480) (lf 63225878470707) (lf 63225878470707)) (node (lf 16980353243) (lf 6936723450620822208532) (lf 16980353243) (lf 16980353243)) (node (lf 2023647) (lf 7748542341442337062972) (lf 2023647) (lf 2023647))) (node (node (lf 12013756563) (lf 981891934036115520) (lf 12013756563) (lf 12013756563)) (node (lf 33539064487979) (lf 860290892853379092) (lf 33539064487979) (lf 33539064487979)) (node (lf 16040911015) (lf 828760191729549348) (lf 16040911015) (lf 16040911015)) (lf 3359023)) (node (node (lf 85835946946058649289785356) (lf 1117012562409111568) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 11806492703664705601568) (lf 15571083368) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 16577880275) (lf 8707691956389057855526) (lf 16577880275) (lf 16577880275)) (lf 3490145)) (node (node (lf 30239724199943) (lf 102261024309292) (lf 30239724199943) (lf 30239724199943)) (node (lf 63227757748243) (lf 9127100424) (lf 63227757748243) (lf 63227757748243)) (node (lf 8389615731) (lf 15570108484) (lf 8389615731) (lf 8389615731)) (lf 117660831105040))) (node (node (node (lf 5033517067) (lf 105564055535668) (lf 5033517067) (lf 5033517067)) (node (lf 29140480991253) (lf 9150566962934502342742) (lf 29140480991253) (lf 29140480991253)) (node (lf 12987084341976450695256) (lf 129752305074196) (lf 12987084341976450695256) (lf 12987084341976450695256)) (node (lf 17249050873) (lf 1098993765584617540) (lf 17249050873) (lf 17249050873))) (node (node (lf 10537312389) (lf 136350381572174) (lf 10537312389) (lf 10537312389)) (node (lf 7010609527555859234970) (lf 122608163455012) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 8255266891) (lf 1044938474622779428) (lf 8255266891) (lf 8255266891)) (lf 3391803)) (node (node (lf 8117288054694580748428) (lf 864776894657495068) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1728707) (lf 1099000916571226162) (lf 1728707) (lf 1728707)) (node (lf 16712114419) (lf 129753781469226) (lf 16712114419) (lf 16712114419)) (lf 3441009)) (node (node (lf 7046897701) (lf 1135024762163740716) (lf 7046897701) (lf 7046897701)) (node (lf 16376365266) (lf 9003056017858387312648) (lf 16376365266) (lf 16376365266)) (node (lf 68727732084797) (lf 16375513176) (lf 68727732084797) (lf 68727732084797)) (lf 878297595318222876)))) (node (node (node (node (lf 1597575) (lf 95668450738220) (lf 1597575) (lf 1597575)) (node (lf 33538124898341) (lf 963875879145439284) (lf 33538124898341) (lf 33538124898341)) (node (lf 1108007568553853078) (lf 127552744914956) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 141304224653501) (lf 1044932977064869938) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 3154255887) (lf 963870386754863158) (lf 3154255887) (lf 3154255887)) (node (lf 93696104730989123407757334) (lf 1004423672310235144) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1925315) (lf 990873288056700948) (lf 1925315) (lf 1925315)) (lf 3178773)) (node (node (lf 87970997764232) (lf 136352529055856) (lf 87970997764232) (lf 87970997764232)) (node (lf 68723839311917) (lf 1099000915765919782) (lf 68723839311917) (lf 68723839311917)) (node (lf 16980484325) (lf 129749620555812) (lf 16980484325) (lf 16980484325)) (lf 3260743)) (node (node (lf 1237135) (lf 981870487116922908) (lf 1237135) (lf 1237135)) (node (lf 15570878600) (lf 122609640030276) (lf 15570878600) (lf 15570878600)) (node (lf 16577650871) (lf 115460666966066) (lf 16577650871) (lf 16577650871)) (lf 3391869))) (node (node (node (lf 4630814725) (lf 13087146028) (lf 4630814725) (lf 4630814725)) (node (lf 96218744414351) (lf 7516979252) (lf 96218744414351) (lf 96218744414351)) (node (lf 9224371956933029675210) (lf 9002902897670079692812) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 1007679) (lf 1044936275599753272) (lf 1007679) (lf 1007679))) (node (node (lf 3422724115) (lf 107214866743354) (lf 3422724115) (lf 3422724115)) (node (lf 66524816023607) (lf 76971720040460) (lf 66524816023607) (lf 66524816023607)) (node (lf 15906709733) (lf 11945787428) (lf 15906709733) (lf 15906709733)) (lf 3227941)) (node (node (lf 14698111123) (lf 7516553232) (lf 14698111123) (lf 14698111123)) (node (lf 532543) (lf 14966816828) (lf 532543) (lf 532543)) (node (lf 1990771) (lf 129753513033766) (lf 1990771) (lf 1990771)) (lf 3342681)) (node (node (lf 319523) (lf 5234917420) (lf 319523) (lf 319523)) (node (lf 15906463885) (lf 1098993765584617535) (lf 15906463885) (lf 15906463885)) (node (lf 136905775554745) (lf 108864268189756) (lf 136905775554745) (lf 136905775554745)) (lf 10939105296))) (node (node (node (lf 13355835527) (lf 981880387217866798) (lf 13355835527) (lf 13355835527)) (node (lf 133603213631667) (lf 9150548936441364922432) (lf 133603213631667) (lf 133603213631667)) (node (lf 139103053766813) (lf 7748398204264028389396) (lf 139103053766813) (lf 139103053766813)) (node (lf 9445859000902036996286) (lf 9002956967253887303740) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 1220629) (lf 107215269527616) (lf 1220629) (lf 1220629)) (node (lf 94905178124558541550665770) (lf 122605479329812) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 9076870068535266164902) (lf 97862440861732) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3162419)) (node (node (lf 86322065875085) (lf 85765396987932) (lf 86322065875085) (lf 86322065875085)) (node (lf 869299194305118368) (lf 1004403883919212594) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 16309182643) (lf 9002857875967457067046) (lf 16309182643) (lf 16309182643)) (lf 3228003)) (node (node (lf 819750800901554310) (lf 105558351282220) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 12470512453668770955282) (lf 9002758780282980319240) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 8255135803) (lf 127556637229126) (lf 8255135803) (lf 8255135803)) (lf 13087014928))) (node (node (node (lf 13624254603) (lf 117660831105076) (lf 13624254603) (lf 13624254603)) (node (lf 64325524332597) (lf 14965792804) (lf 64325524332597) (lf 64325524332597)) (node (lf 876645) (lf 801722103438393364) (lf 876645) (lf 876645)) (node (lf 3187075) (lf 1099005860212703300) (lf 3187075) (lf 3187075))) (node (node (lf 1237127) (lf 981902379597906006) (lf 1237127) (lf 1237127)) (node (lf 9224227823600260169882) (lf 122609640030244) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 15906726091) (lf 5906137124) (lf 15906726091) (lf 15906726091)) (lf 3350935)) (node (node (lf 8117414157133615890572) (lf 85769423585308) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 1459221259480481796) (lf 1004423675531460664) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 16712114405) (lf 7748461266753439596586) (lf 16712114405) (lf 16712114405)) (lf 3539313)) (node (node (lf 1333122668064718856) (lf 1135026961187029036) (lf 1333122668064718856) (lf 1333122668064718856)) (node (lf 16376365204) (lf 9395535884) (lf 16376365204) (lf 16376365204)) (node (lf 68727329235005) (lf 129757942218856) (lf 68727329235005) (lf 68727329235005)) (lf 878301993364799516))))) (node (node (node (node (node (lf 90119) (lf 89620667285532) (lf 90119) (lf 90119)) (node (lf 90068884478223274941366282) (lf 138546787516460) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 65426915254343) (lf 93467883945996) (lf 65426915254343) (lf 65426915254343)) (node (lf 114852675792889672121417788) (lf 7748461271151486107698) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 13624500363) (lf 10939662388) (lf 13624500363) (lf 13624500363)) (node (lf 64325524299813) (lf 122604673597448) (lf 64325524299813) (lf 64325524299813)) (node (lf 106994141370981130044981282) (lf 828743701202665492) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3490055) (lf 9002956974950468698186) (lf 3490055) (lf 3490055))) (node (node (lf 12282159239) (lf 119859854442586) (lf 12282159239) (lf 12282159239)) (node (lf 68723839311931) (lf 1004396186532397094) (lf 68723839311931) (lf 68723839311931)) (node (lf 16846250155) (lf 945864778902454308) (lf 16846250155) (lf 16846250155)) (lf 3506497)) (node (node (lf 778267) (lf 9150422815860589019164) (lf 778267) (lf 778267)) (node (lf 12027664488512300269574) (lf 1004411581171810364) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 8121147447) (lf 945849385739649066) (lf 8121147447) (lf 8121147447)) (lf 3342709))) (node (node (node (lf 7158066364012550996100) (lf 102265520603180) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 59926403964941) (lf 1135012667535654964) (lf 59926403964941) (lf 59926403964941)) (node (lf 189124053827673) (lf 7748434228663000907788) (lf 189124053827673) (lf 189124053827673)) (node (lf 139104127525053) (lf 891813885987291192) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 5301985295) (lf 107214598307894) (lf 5301985295) (lf 5301985295)) (node (lf 135801968418983) (lf 860280996711710732) (lf 135801968418983) (lf 135801968418983)) (node (lf 1876069) (lf 801731996492808228) (lf 1876069) (lf 1876069)) (lf 3375389)) (node (node (lf 1269787) (lf 864776894657298448) (lf 1269787) (lf 1269787)) (node (lf 68723570745373) (lf 1004413778987139114) (lf 68723570745373) (lf 68723570745373)) (node (lf 7584211023) (lf 1099008059235991588) (lf 7584211023) (lf 7584211023)) (lf 3342667)) (node (node (lf 2214830097) (lf 1116978477548830748) (lf 2214830097) (lf 2214830097)) (node (lf 12175328513094792527882) (lf 134155384815684) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 70926621122649) (lf 134152364916786) (lf 70926621122649) (lf 70926621122649)) (lf 3359103))) (node (node (node (lf 2617319431) (lf 107214061076526) (lf 2617319431) (lf 2617319431)) (node (lf 1071961176664260774) (lf 9150449851752004452406) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1810525) (lf 801722100888141844) (lf 1810525) (lf 1810525)) (node (lf 2105583) (lf 9003056044246666379320) (lf 2105583) (lf 2105583))) (node (node (lf 82814444134824463330082835) (lf 105558351282211) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 8120705081) (lf 1099000914021089292) (lf 8120705081) (lf 8120705081)) (node (lf 7047274535) (lf 13556596772) (lf 7047274535) (lf 7047274535)) (lf 3375401)) (node (node (lf 1286173) (lf 6442876944) (lf 1286173) (lf 1286173)) (node (lf 1564859) (lf 14966997074) (lf 1564859) (lf 1564859)) (node (lf 8255332403) (lf 9002812839971183280166) (lf 8255332403) (lf 8255332403)) (lf 3244381)) (node (node (lf 1466531) (lf 136347495333932) (lf 1466531) (lf 1466531)) (node (lf 61028197556295) (lf 129757338239064) (lf 61028197556295) (lf 61028197556295)) (node (lf 141303956185273) (lf 127555966140476) (lf 141303956185273) (lf 141303956185273)) (lf 107214597963792))) (node (node (node (lf 1188959098322862084) (lf 1116999921649516590) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 8929061901273685835922) (lf 9298140903429819285568) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1826911) (lf 9932668948) (lf 1826911) (lf 1826911)) (node (lf 8658067521) (lf 909835981346619460) (lf 8658067521) (lf 8658067521))) (node (node (lf 1243022086335799300) (lf 117658683621454) (lf 1243022086335799300) (lf 1243022086335799300)) (node (lf 138001394393267) (lf 122606955348004) (lf 138001394393267) (lf 138001394393267)) (node (lf 16712016103) (lf 101160975794212) (lf 16712016103) (lf 16712016103)) (lf 3359031)) (node (node (lf 103914654638229) (lf 963856087935975452) (lf 103914654638229) (lf 103914654638229)) (node (lf 1597507) (lf 1004411580500721714) (lf 1597507) (lf 1597507)) (node (lf 68727329300533) (lf 9003056034351061729318) (lf 68727329300533) (lf 68727329300533)) (lf 3178861)) (node (node (lf 3825524773) (lf 1116998268757737516) (lf 3825524773) (lf 3825524773)) (node (lf 14698569875) (lf 9127526408) (lf 14698569875) (lf 14698569875)) (node (lf 16846315739) (lf 14093582418) (lf 16846315739) (lf 16846315739)) (lf 138549404860432)))) (node (node (node (node (lf 1106053) (lf 89620667432988) (lf 1106053) (lf 1106053)) (node (lf 129205167055019) (lf 864791188308672564) (lf 129205167055019) (lf 129205167055019)) (node (lf 47834326425623) (lf 101164465455116) (lf 47834326425623) (lf 47834326425623)) (node (lf 139105067245789) (lf 846774592386596914) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 9887652997286160605194) (lf 136352529055796) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 93091568025198314593337364) (lf 1004400582565707784) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1876163) (lf 891794094777991188) (lf 1876163) (lf 1876163)) (node (lf 3326221) (lf 1044950569250914386) (lf 3326221) (lf 3326221))) (node (node (lf 12416376981) (lf 1135026963804553306) (lf 12416376981) (lf 12416376981)) (node (lf 33539064438813) (lf 1004406082137194534) (lf 33539064438813) (lf 33539064438813)) (node (lf 68727060930667) (lf 945866977925742628) (lf 68727060930667) (lf 68727060930667)) (lf 3195205)) (node (node (lf 1319055) (lf 8043645193033766928412) (lf 1319055) (lf 1319055)) (node (lf 14430036103) (lf 1004423675799896124) (lf 14430036103) (lf 14430036103)) (node (lf 16712130791) (lf 9002956957358282653738) (lf 16712130791) (lf 16712130791)) (lf 3424633))) (node (node (node (lf 2483101701) (lf 13086867500) (lf 2483101701) (lf 2483101701)) (node (lf 59927477723149) (lf 981902372551442484) (lf 59927477723149) (lf 59927477723149)) (node (lf 67626072694859) (lf 8707691942095406694412) (lf 67626072694859) (lf 67626072694859)) (node (lf 9445872513899808129212) (lf 9002902921859335503928) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 18143082815497) (lf 1135007172595253302) (lf 18143082815497) (lf 18143082815497)) (node (lf 9076653869361651826838) (lf 1004400582834143244) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 7047258149) (lf 1062940778772611108) (lf 7047258149) (lf 7047258149)) (lf 3490077)) (node (node (lf 6107127827) (lf 3490021392) (lf 6107127827) (lf 6107127827)) (node (lf 139101174472861) (lf 1062972119015325738) (lf 139101174472861) (lf 139101174472861)) (node (lf 16040911023) (lf 101166210285606) (lf 16040911023) (lf 16040911023)) (lf 3539279)) (node (node (lf 6509830161) (lf 95663954444332) (lf 6509830161) (lf 6509830161)) (node (lf 14698504331) (lf 1004418179181199434) (lf 14698504331) (lf 14698504331)) (node (lf 70926621024345) (lf 115461069619256) (lf 70926621024345) (lf 70926621024345)) (lf 3473791))) (node (node (node (lf 4765048839) (lf 878307492130979886) (lf 4765048839) (lf 4765048839)) (node (lf 1466419) (lf 9298023806540972556346) (lf 1466419) (lf 1466419)) (node (lf 68725987057693) (lf 81369766330388) (lf 68725987057693) (lf 68725987057693)) (node (lf 2056431) (lf 103359999148092) (lf 2056431) (lf 2056431))) (node (node (lf 14161191059) (lf 963875884313002048) (lf 14161191059) (lf 14161191059)) (node (lf 16711688377) (lf 14966489108) (lf 16711688377) (lf 16711688377)) (node (lf 16577798375) (lf 15570108452) (lf 16577798375) (lf 16577798375)) (lf 3309867)) (node (node (lf 51129237020685) (lf 105559559241744) (lf 51129237020685) (lf 51129237020685)) (node (lf 11806208975238779568160) (lf 15570108479) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 16846332147) (lf 7748461264554416341030) (lf 16846332147) (lf 16846332147)) (lf 3408225)) (node (node (lf 88255274414894044026257412) (lf 100063074762796) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1728595) (lf 76974940848136) (lf 1728595) (lf 1728595)) (node (lf 1153058410315186360) (lf 14093533252) (lf 1153058410315186360) (lf 1153058410315186360)) (lf 10939383824))) (node (node (node (lf 2885787659) (lf 102265520603188) (lf 2885787659) (lf 2885787659)) (node (lf 33538661834789) (lf 1135012667536048192) (lf 33538661834789) (lf 33538661834789)) (node (lf 778319) (lf 9932832788) (lf 778319) (lf 778319)) (node (lf 8657969249) (lf 945866977925742660) (lf 8657969249) (lf 8657969249))) (node (node (lf 10537312389) (lf 13087014990) (lf 10537312389) (lf 10537312389)) (node (lf 102816351084699) (lf 122607492284452) (lf 102816351084699) (lf 102816351084699)) (node (lf 7315742795) (lf 891816085010481188) (lf 7315742795) (lf 7315742795)) (lf 3506487)) (node (node (lf 121508719730837) (lf 1116978477548273692) (lf 121508719730837) (lf 121508719730837)) (node (lf 680003) (lf 1004423675128807474) (lf 680003) (lf 680003)) (node (lf 13724936101522781798452) (lf 11409063978) (lf 13724936101522781798452) (lf 13724936101522781798452)) (lf 3285391)) (node (node (lf 7046897703) (lf 136347495546924) (lf 7046897703) (lf 7046897703)) (node (lf 14832787605) (lf 7748434226463977652232) (lf 14832787605) (lf 14832787605)) (node (lf 16846119099) (lf 14764703832) (lf 16846119099) (lf 16846119099)) (lf 85766403620892)))) (node (node (node (node (lf 1138823) (lf 1116999920441557020) (lf 1138823) (lf 1138823)) (node (lf 1053937981793255562) (lf 1116994970222805044) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 1108007568553951430) (lf 115458116829196) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 141304224719085) (lf 97862441009202) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 10537246853) (lf 864791194952532022) (lf 10537246853) (lf 10537246853)) (node (lf 65424633159703) (lf 1004413776705437704) (lf 65424633159703) (lf 65424633159703)) (node (lf 1892547) (lf 7748542319452104507412) (lf 1892547) (lf 1892547)) (lf 3490065)) (node (node (lf 12416360585) (lf 136352529055840) (lf 12416360585) (lf 12416360585)) (node (lf 35738221977629) (lf 1004418176765280294) (lf 35738221977629) (lf 35738221977629)) (node (lf 13429734148749317144620) (lf 1098993765584617508) (lf 13429734148749317144620) (lf 13429734148749317144620)) (lf 3342661)) (node (node (lf 1269903) (lf 9298023790048298139676) (lf 1269903) (lf 1269903)) (node (lf 1630345) (lf 122608834625604) (lf 1630345) (lf 1630345)) (node (lf 16577880247) (lf 103366038880306) (lf 16577880247) (lf 16577880247)) (lf 3187075))) (node (node (node (lf 4630618117) (lf 10939531308) (lf 4630618117) (lf 4630618117)) (node (lf 61026049810471) (lf 119853210615860) (lf 61026049810471) (lf 61026049810471)) (node (lf 104576584825608357357895706) (lf 891789696731480076) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 1056879) (lf 945857082723811384) (lf 1056879) (lf 1056879))) (node (node (lf 1224996691971768328) (lf 102265520767034) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 3825655861) (lf 909832137485139980) (lf 3825655861) (lf 3825655861)) (node (lf 7852564549) (lf 945849385739436068) (lf 7852564549) (lf 7852564549)) (lf 3473695)) (node (node (lf 12550643867) (lf 117653515894800) (lf 12550643867) (lf 12550643867)) (node (lf 1135012671898730652) (lf 14966784056) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 1657395039200723052) (lf 11140792358) (lf 1657395039200723052) (lf 1657395039200723052)) (lf 3424599)) (node (node (lf 1581217) (lf 100059182432300) (lf 1581217) (lf 1581217)) (node (lf 1941707) (lf 122609640079442) (lf 1941707) (lf 1941707)) (node (lf 113643749955258445950812216) (lf 129754720993336) (lf 113643749955258445950812216) (lf 113643749955258445950812216)) (lf 13087014947))) (node (node (node (lf 11208302727) (lf 107214061289518) (lf 11208302727) (lf 11208302727)) (node (lf 92487031301390908245950482) (lf 105560633098304) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 14832853149) (lf 747678907909849108) (lf 14832853149) (lf 14832853149)) (node (lf 2023615) (lf 909830484728037436) (lf 2023615) (lf 2023615))) (node (node (lf 14161240211) (lf 105564055797824) (lf 14161240211) (lf 14161240211)) (node (lf 67624059232283) (lf 122605479165972) (lf 67624059232283) (lf 67624059232283)) (node (lf 16577781959) (lf 846774590507466788) (lf 16577781959) (lf 16577781959)) (lf 3457327)) (node (node (lf 85837127663781805736280084) (lf 136347495694352) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 11806492703664705568800) (lf 15839256684) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 16577880243) (lf 846767993974652966) (lf 16577880243) (lf 16577880243)) (lf 3514795)) (node (node (lf 56628540203047) (lf 102262098051116) (lf 56628540203047) (lf 56628540203047)) (node (lf 12470512453668972421186) (lf 846751500763168776) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 8389615707) (lf 15838576708) (lf 8389615707) (lf 8389615707)) (lf 119857706909712))) (node (node (node (lf 9597722763) (lf 107215269134388) (lf 9597722763) (lf 9597722763)) (node (lf 64324987412517) (lf 1117012562409160794) (lf 64324987412517) (lf 64324987412517)) (node (lf 106390194929471084095537184) (lf 134150351650836) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 17249050817) (lf 120952453791812) (lf 17249050817) (lf 17249050817))) (node (node (lf 1237015) (lf 136352529055822) (lf 1237015) (lf 1237015)) (node (lf 9224227824150620029098) (lf 14965833764) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 7181262891) (lf 1098981670956531748) (lf 7181262891) (lf 7181262891)) (lf 3440955)) (node (node (lf 8117414157133615939732) (lf 963856087936040988) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 178127595151426) (lf 1004413779926663224) (lf 178127595151426) (lf 178127595151426)) (node (lf 16980549875) (lf 134151828045866) (lf 16980549875) (lf 16980549875)) (lf 3457393)) (node (node (lf 7046733833) (lf 119853210615852) (lf 7046733833) (lf 7046733833)) (node (lf 14765670548) (lf 81373255860236) (lf 14765670548) (lf 14765670548)) (node (lf 68727732019293) (lf 127558113624156) (lf 68727732019293) (lf 68727732019293)) (lf 89620667072540)))) (node (node (node (node (lf 1204363) (lf 10939170860) (lf 1204363) (lf 1204363)) (node (lf 24741897609229) (lf 981890277923356724) (lf 24741897609229) (lf 24741897609229)) (node (lf 9076798001593970114710) (lf 129751768203276) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 141304224522429) (lf 1098976173398622258) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 5301739535) (lf 963877534855512118) (lf 5301739535) (lf 5301739535)) (node (lf 101717107957927) (lf 1062972116733624328) (lf 101717107957927) (lf 101717107957927)) (node (lf 1925283) (lf 1044916484390453268) (lf 1925283) (lf 1925283)) (lf 3227925)) (node (node (lf 101165808402580) (lf 138549404860528) (lf 101165808402580) (lf 101165808402580)) (node (lf 68723839311901) (lf 12819185706) (lf 68723839311901) (lf 68723839311901)) (node (lf 138554371817700) (lf 134148203937828) (lf 138554371817700) (lf 138554371817700)) (lf 3162443)) (node (node (lf 1826967) (lf 9150566931048665137180) (lf 1826967) (lf 1826967)) (node (lf 1663051) (lf 5906137151) (lf 1663051) (lf 1663051)) (node (lf 9150697582724241866934) (lf 11946098738) (lf 9150697582724241866934) (lf 9150697582724241866934)) (lf 3416479))) (node (node (node (lf 9463472261) (lf 136350381572140) (lf 9463472261) (lf 9463472261)) (node (lf 131403384971431) (lf 136347495694388) (lf 131403384971431) (lf 131403384971431)) (node (lf 8191345281055680184474) (lf 8707809035685718540300) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 974959) (lf 1098979471933505592) (lf 974959) (lf 974959))) (node (node (lf 5570207763) (lf 102265521045562) (lf 5570207763) (lf 5570207763)) (node (lf 8120639543) (lf 122604942458892) (lf 8120639543) (lf 8120639543)) (node (lf 16443580645) (lf 12348489764) (lf 16443580645) (lf 16443580645)) (lf 3260709)) (node (node (lf 12550627467) (lf 136347495268368) (lf 12550627467) (lf 12550627467)) (node (lf 516155) (lf 1564740) (lf 516155) (lf 516155)) (node (lf 7986913395) (lf 134151559610406) (lf 7986913395) (lf 7986913395)) (lf 3359067)) (node (node (lf 352291) (lf 117653515960364) (lf 352291) (lf 352291)) (node (lf 1941725) (lf 1099000918718709842) (lf 1941725) (lf 1941725)) (node (lf 136905775456441) (lf 111063291478076) (lf 136905775456441) (lf 136905775456441)) (lf 13086588944))) (node (node (node (lf 11208417415) (lf 95668451147822) (lf 11208417415) (lf 11208417415)) (node (lf 837769598262853778) (lf 9298122889031309770816) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 2072797) (lf 765693306419363860) (lf 2072797) (lf 2072797)) (node (lf 2105473) (lf 990895278289256508) (lf 2105473) (lf 2105473))) (node (node (lf 1243008891726479364) (lf 1116998271643877440) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 94905178124558541550665754) (lf 1062972117538930708) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1908841) (lf 1044932977064558628) (lf 1908841) (lf 1908841)) (lf 3309875)) (node (node (lf 103914386186389) (lf 819740897712635932) (lf 103914386186389) (lf 103914386186389)) (node (lf 1153027620231151800) (lf 860290894866645042) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 2007157) (lf 91265371242534) (lf 2007157) (lf 2007157)) (lf 3260771)) (node (node (lf 1035927981531652258) (lf 963875879145439276) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 14698602707) (lf 97865662087176) (lf 14698602707) (lf 14698602707)) (node (lf 16980599027) (lf 129755660517446) (lf 16980599027) (lf 16980599027)) (lf 10939662352))) (node (node (node (lf 11476787339) (lf 119857706909748) (lf 11476787339) (lf 11476787339)) (node (lf 31339638464533) (lf 1826879) (lf 31339638464533) (lf 31339638464533)) (node (lf 942181) (lf 8560090972305744085012) (lf 942181) (lf 942181)) (node (lf 3219847) (lf 1099008059235991620) (lf 3219847) (lf 3219847))) (node (node (lf 1499287) (lf 117660831187030) (lf 1499287) (lf 1499287)) (node (lf 1548349) (lf 14965997604) (lf 1548349) (lf 1548349)) (node (lf 15906726059) (lf 127550328700964) (lf 15906726059) (lf 15906726059)) (lf 3375425)) (node (node (lf 270363) (lf 1116978477548339228) (lf 270363) (lf 270363)) (node (lf 1459221259480481796) (lf 1062972119954849848) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 16980549861) (lf 828755795830571050) (lf 16980549861) (lf 16980549861)) (lf 3391859)) (node (node (lf 1400875) (lf 7516979244) (lf 1400875) (lf 1400875)) (node (lf 1761367) (lf 891789696731217932) (lf 1761367) (lf 1761367)) (node (lf 68726792364093) (lf 134155988795496) (lf 68726792364093) (lf 68726792364093)) (lf 837759151358033948))))) (node (node (node (node (node (lf 155655) (lf 107212853329948) (lf 155655) (lf 155655)) (node (lf 90068884532266470469812234) (lf 1135043453861691436) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 48934106488855) (lf 7305676342096147333132) (lf 48934106488855) (lf 48934106488855)) (node (lf 114852565098911132447113276) (lf 828760193877082162) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 1155085) (lf 13087146036) (lf 1155085) (lf 1155085)) (node (lf 64325524299797) (lf 1004393985495842824) (lf 64325524299797) (lf 64325524299797)) (node (lf 1892581) (lf 7305757411287486660628) (lf 1892581) (lf 1892581)) (node (lf 3211529) (lf 990902974870650954) (lf 3211529) (lf 3211529))) (node (node (lf 14429642887) (lf 119857707090010) (lf 14429642887) (lf 14429642887)) (node (lf 33539064504365) (lf 12819152934) (lf 33539064504365) (lf 33539064504365)) (node (lf 15772246187) (lf 108857557303332) (lf 15772246187) (lf 15772246187)) (lf 3522881)) (node (node (lf 86441664369572614215221262) (lf 9297996768450533867548) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 12027736546106338197510) (lf 1004413780195098684) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 7986896951) (lf 93464394498090) (lf 7986896951) (lf 7986896951)) (lf 3252619))) (node (node (node (lf 1089541) (lf 105564055535660) (lf 1089541) (lf 1089541)) (node (lf 33538124849165) (lf 117653516173364) (lf 33538124849165) (lf 33538124849165)) (node (lf 51133398278219) (lf 7305739392490930634764) (lf 51133398278219) (lf 51133398278219)) (node (lf 9445872513900345131228) (lf 945857082321043512) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 11745222795) (lf 100066497790006) (lf 11745222795) (lf 11745222795)) (node (lf 7010591510958326464662) (lf 12818939916) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 7315726437) (lf 828753594659684388) (lf 7315726437) (lf 7315726437)) (lf 3391773)) (node (node (lf 3959660571) (lf 85768349646864) (lf 3959660571) (lf 3959660571)) (node (lf 106115557187741) (lf 1004418177033715754) (lf 106115557187741) (lf 106115557187741)) (node (lf 7584210991) (lf 93469628776486) (lf 7584210991) (lf 7584210991)) (lf 3359055)) (node (node (lf 4362346525) (lf 9298275991627431346204) (lf 4362346525) (lf 4362346525)) (node (lf 12175328519691862294538) (lf 1004413780866187334) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 66528306077785) (lf 103366441533496) (lf 66528306077785) (lf 66528306077785)) (lf 3383707))) (node (node (node (lf 4764803079) (lf 819750800632234030) (lf 4764803079) (lf 4764803079)) (node (lf 1071961176664260750) (lf 9298023804341949300790) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 68725987057755) (lf 846758097832935444) (lf 68725987057755) (lf 68725987057755)) (node (lf 2105567) (lf 9003074058645175894072) (lf 2105567) (lf 2105567))) (node (node (lf 10134659219) (lf 105564055650368) (lf 10134659219) (lf 10134659219)) (node (lf 12953526455) (lf 122605478903828) (lf 12953526455) (lf 12953526455)) (node (lf 7986798663) (lf 14093533220) (lf 7986798663) (lf 7986798663)) (lf 3424553)) (node (node (lf 33537051025421) (lf 136347495333904) (lf 33537051025421) (lf 33537051025421)) (node (lf 1564855) (lf 1564760) (lf 1564855) (lf 1564855)) (node (lf 7718199347) (lf 6936804525309719674918) (lf 7718199347) (lf 7718199347)) (lf 3277149)) (node (node (lf 3557138469) (lf 138546787024940) (lf 3557138469) (lf 3557138469)) (node (lf 43435743043599) (lf 134155384815704) (lf 43435743043599) (lf 43435743043599)) (node (lf 1153058410315284712) (lf 129754989428796) (lf 1153058410315284712) (lf 1153058410315284712)) (lf 102265520603152))) (node (node (node (lf 1122439) (lf 1135002774548742190) (lf 1122439) (lf 1122439)) (node (lf 31339638579237) (lf 105560633245760) (lf 31339638579237) (lf 31339638579237)) (node (lf 794719) (lf 108861583835156) (lf 794719) (lf 794719)) (node (lf 8658034801) (lf 945864778902454340) (lf 8658034801) (lf 8658034801))) (node (node (lf 10537312403) (lf 119857706909774) (lf 10537312403) (lf 10537312403)) (node (lf 103916399583387) (lf 516132) (lf 103916399583387) (lf 103916399583387)) (node (lf 16712016101) (lf 990893079265738788) (lf 16712016101) (lf 16712016101)) (lf 3408183)) (node (node (lf 103914654638221) (lf 981870486713892892) (lf 103914654638221) (lf 103914654638221)) (node (lf 565315) (lf 1004413779524010034) (lf 565315) (lf 565315)) (node (lf 13724936103172250681444) (lf 97867943788586) (lf 13724936103172250681444) (lf 13724936103172250681444)) (lf 3244397)) (node (node (lf 2617548809) (lf 1135012667535654956) (lf 2617548809) (lf 2617548809)) (node (lf 16309182611) (lf 127552476479496) (lf 16309182611) (lf 16309182611)) (node (lf 16846315707) (lf 127557442535506) (lf 16846315707) (lf 16846315707)) (lf 138551552344080)))) (node (node (node (node (lf 1204357) (lf 107212853477404) (lf 1204357) (lf 1204357)) (node (lf 129205167022219) (lf 1116992771199516724) (lf 129205167022219) (lf 129205167022219)) (node (lf 103367511432038939215151126) (lf 103363488743436) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 139105067245757) (lf 9002857882564526833714) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 9887652997285959254020) (lf 138549404860468) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 1499191) (lf 860288693024784392) (lf 1499191) (lf 1499191)) (node (lf 1876131) (lf 945837291111743508) (lf 1876131) (lf 1876131)) (node (lf 3375377) (lf 1098993765584666706) (lf 3375377) (lf 3375377))) (node (node (lf 12416376969) (lf 1135026965952036954) (lf 12416376969) (lf 12416376969)) (node (lf 68723570860077) (lf 122606687125542) (lf 68723570860077) (lf 68723570860077)) (node (lf 68727060930661) (lf 111056580591652) (lf 68727060930661) (lf 68727060930661)) (lf 3227973)) (node (node (lf 1564833) (lf 864776896805077020) (lf 1564833) (lf 1564833)) (node (lf 127008023044231) (lf 1062972120223285308) (lf 127008023044231) (lf 127008023044231)) (node (lf 16712130775) (lf 990885382684606506) (lf 16712130775) (lf 16712130775)) (lf 3449251))) (node (node (node (lf 4630585349) (lf 117660831105068) (lf 4630585349) (lf 4630585349)) (node (lf 11068532865973856059428) (lf 117654187327540) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 50033349713947) (lf 9002839847275296391180) (lf 50033349713947) (lf 50033349713947)) (node (lf 9335178535360133824700) (lf 7748542339243313807416) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 1224988445433233416) (lf 1135014320695902262) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 9076653868811560468630) (lf 1004403881369075724) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 7852630117) (lf 1098969576328445988) (lf 7852630117) (lf 7852630117)) (lf 3522845)) (node (node (lf 6107389979) (lf 100059182366736) (lf 6107389979) (lf 6107389979)) (node (lf 105565801365660) (lf 12819251250) (lf 105565801365660) (lf 105565801365660)) (node (lf 131407344877742) (lf 103365233573926) (lf 131407344877742) (lf 131407344877742)) (lf 3162451)) (node (node (lf 6510092321) (lf 95665028186156) (lf 6510092321) (lf 6510092321)) (node (lf 15772246155) (lf 122609103208522) (lf 15772246155) (lf 15772246155)) (node (lf 66527500640313) (lf 12348751928) (lf 66527500640313) (lf 66527500640313)) (lf 3506559))) (node (node (node (lf 79187223900077411688054791) (lf 95662746484771) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (node (lf 32439284441139) (lf 963875879145553984) (lf 32439284441139) (lf 32439284441139)) (node (lf 1567320846287716380) (lf 1044916484390027284) (lf 1567320846287716380) (lf 1567320846287716380)) (node (lf 2056415) (lf 7453376421863937851452) (lf 2056415) (lf 2056415))) (node (node (lf 12013723795) (lf 963877535526600768) (lf 12013723795) (lf 12013723795)) (node (lf 136352328261814) (lf 860285395295158292) (lf 136352328261814) (lf 136352328261814)) (node (lf 15638257831) (lf 15838576676) (lf 15638257831) (lf 15638257831)) (lf 3326251)) (node (node (lf 51131384569877) (lf 1116998268757737488) (lf 51131384569877) (lf 51131384569877)) (node (lf 11806492703664705601592) (lf 15570821224) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 16443662547) (lf 828753596807315494) (lf 16443662547) (lf 16443662547)) (lf 3440993)) (node (node (lf 1368103) (lf 1116992771199516716) (lf 1368103) (lf 1368103)) (node (lf 63228026216531) (lf 630578719186059272) (lf 63228026216531) (lf 63228026216531)) (node (lf 1153058410180968632) (lf 720964) (lf 1153058410180968632) (lf 1153058410180968632)) (lf 13086867472))) (node (node (node (lf 5033271307) (lf 107214866432052) (lf 5033271307) (lf 5033271307)) (node (lf 33538661834773) (lf 9298276011418640646208) (lf 33538661834773) (lf 33538661834773)) (node (lf 1827035) (lf 120956211920916) (lf 1827035) (lf 1827035)) (node (lf 8657969217) (lf 111056580591684) (lf 8657969217) (lf 8657969217))) (node (node (lf 1286293) (lf 10939662414) (lf 1286293) (lf 1286293)) (node (lf 138001260109995) (lf 105015708942372) (lf 138001260109995) (lf 138001260109995)) (node (lf 7315742763) (lf 103359999082532) (lf 7315742763) (lf 7315742763)) (lf 3522871)) (node (node (lf 121508719730829) (lf 1134992876326191132) (lf 121508719730829) (lf 121508719730829)) (node (lf 1630403) (lf 1062972119552196658) (lf 1630403) (lf 1630403)) (node (lf 13724936103172250566708) (lf 11409227818) (lf 13724936103172250566708) (lf 13724936103172250566708)) (lf 3375473)) (node (node (lf 7046750217) (lf 138546787237932) (lf 7046750217) (lf 7046750217)) (node (lf 16443400341) (lf 8560136001704948105224) (lf 16443400341) (lf 16443400341)) (node (lf 9298289549712696230074) (lf 15570108504) (lf 9298289549712696230074) (lf 9298289549712696230074)) (lf 107212853051420)))) (node (node (node (node (lf 1204359) (lf 1134996726765027356) (lf 1204359) (lf 1204359)) (node (lf 1053944578863022218) (lf 1135009369000722484) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 999917328870719638) (lf 9395961868) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 141304224719069) (lf 9002902918560800620594) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 85771370446980) (lf 878307492667850806) (lf 85771370446980) (lf 85771370446980)) (node (lf 93696104730989123407855654) (lf 1004418174752014344) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1892515) (lf 909808494495481876) (lf 1892515) (lf 1892515)) (lf 3522833)) (node (node (lf 12416458889) (lf 138549404860512) (lf 12416458889) (lf 12416458889)) (node (lf 68723839311925) (lf 122606687289382) (lf 68723839311925) (lf 68723839311925)) (node (lf 13429788191944845590572) (lf 120952453791780) (lf 13429788191944845590572) (lf 13429788191944845590572)) (lf 3162439)) (node (node (lf 1564827) (lf 1116978477548552220) (lf 1564827) (lf 1564827)) (node (lf 15637995657) (lf 122609103093828) (lf 15637995657) (lf 15637995657)) (node (lf 16577781975) (lf 11945934898) (lf 16577781975) (lf 16577781975)) (lf 3219847))) (node (node (node (lf 2483200005) (lf 13087014956) (lf 2483200005) (lf 2483200005)) (node (lf 11142328850567594852366) (lf 1117012562409111604) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 138003542139091) (lf 945832893065232396) (lf 138003542139091) (lf 138003542139091)) (node (lf 1007735) (lf 8707809059874974351416) (lf 1007735) (lf 1007735))) (node (node (lf 1204243) (lf 963877535123947578) (lf 1204243) (lf 1204243)) (node (lf 66524279136309) (lf 945860934504169484) (lf 66524279136309) (lf 66524279136309)) (node (lf 7852564517) (lf 93464394285092) (lf 7852564517) (lf 7852564517)) (lf 3490079)) (node (node (lf 14698127515) (lf 119852807585808) (lf 14698127515) (lf 14698127515)) (node (lf 138551150198940) (lf 12819333180) (lf 138551150198940) (lf 138551150198940)) (node (lf 1657395039200723048) (lf 120957419880486) (lf 1657395039200723048) (lf 1657395039200723048)) (lf 3211609)) (node (node (lf 1335331) (lf 102258474123308) (lf 1335331) (lf 1335331)) (node (lf 1663117) (lf 1004423677276291154) (lf 1663117) (lf 1663117)) (node (lf 113643749955258445145505848) (lf 134152767569976) (lf 113643749955258445145505848) (lf 113643749955258445145505848)) (lf 89620666875920))) (node (node (node (lf 13355786375) (lf 963865988708352046) (lf 13355786375) (lf 13355786375)) (node (lf 92487031319405306755432466) (lf 1116998268757852224) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 16980353243) (lf 93468420816916) (lf 16980353243) (lf 16980353243)) (node (lf 1958111) (lf 945859281747066940) (lf 1958111) (lf 1958111))) (node (node (lf 14161436819) (lf 107215269396544) (lf 14161436819) (lf 14161436819)) (node (lf 32439015923739) (lf 1004411578487455764) (lf 32439015923739) (lf 32439015923739)) (node (lf 16577781927) (lf 891810587452260388) (lf 16577781927) (lf 16577781927)) (lf 3506479)) (node (node (lf 85837127663781805736280076) (lf 1135043453861691408) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 106115557171361) (lf 16376127604) (lf 106115557171361) (lf 106115557171361)) (node (lf 16846315731) (lf 846767995316830246) (lf 16846315731) (lf 16846315731)) (lf 3539297)) (node (node (lf 88859811120685952352403462) (lf 1116994970222805036) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 12470404365078690807826) (lf 91268592222216) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 8389615675) (lf 16375513156) (lf 8389615675) (lf 8389615675)) (lf 119859854393360))) (node (node (node (lf 10403029131) (lf 10939383860) (lf 10403029131) (lf 10403029131)) (node (lf 64324987412501) (lf 9298276025712291807322) (lf 64324987412501) (lf 64324987412501)) (node (lf 12987084341976450695200) (lf 7305712375291212873748) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 17249018049) (lf 134148203937860) (lf 17249018049) (lf 17249018049))) (node (node (lf 5838921751) (lf 138549404860494) (lf 5838921751) (lf 5838921751)) (node (lf 9224227824150620029082) (lf 122608834625572) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 16040960235) (lf 108856349327396) (lf 16040960235) (lf 16040960235)) (lf 3506491)) (node (node (lf 8117414157133615939724) (lf 981870486713958428) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 178125514752004) (lf 1004418177973239864) (lf 178125514752004) (lf 178125514752004)) (node (lf 139104933028069) (lf 7305739408983605051434) (lf 139104933028069) (lf 139104933028069)) (lf 3482023)) (node (node (lf 7046897673) (lf 119854284357676) (lf 7046897673) (lf 7046897673)) (node (lf 16376283284) (lf 7305577262904345001996) (lf 16376283284) (lf 16376283284)) (node (lf 68727329366109) (lf 129757136912476) (lf 68727329366109) (lf 68727329366109)) (lf 107212853116956)))) (node (node (node (node (lf 1335435) (lf 13086654508) (lf 1335435) (lf 1335435)) (node (lf 59926403964965) (lf 105559559241780) (lf 59926403964965) (lf 59926403964965)) (node (lf 66526963769431) (lf 134149814779916) (lf 66526963769431) (lf 66526963769431)) (node (lf 139104664527069) (lf 9003056040948131495986) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 5301723147) (lf 981884785264377910) (lf 5301723147) (lf 5301723147)) (node (lf 101717107957911) (lf 1099000913752653832) (lf 101717107957911) (lf 101717107957911)) (node (lf 1990851) (lf 9003056024455457079316) (lf 1990851) (lf 1990851)) (lf 3277077)) (node (node (lf 101165137297544) (lf 138551552344176) (lf 101165137297544) (lf 101165137297544)) (node (lf 33538661785629) (lf 14966669354) (lf 33538661785629) (lf 33538661785629)) (node (lf 1957999) (lf 1098999263142838308) (lf 1957999) (lf 1957999)) (lf 3195211)) (node (node (lf 1564815) (lf 9298140883638609985564) (lf 1564815) (lf 1564815)) (node (lf 58829979639883) (lf 14965997636) (lf 58829979639883) (lf 58829979639883)) (node (lf 2039929) (lf 120958225186866) (lf 2039929) (lf 2039929)) (lf 3441021))) (node (node (node (lf 10000343173) (lf 138549404860460) (lf 10000343173) (lf 10000343173)) (node (lf 131403384971407) (lf 138546787385396) (lf 131403384971407) (lf 131403384971407)) (node (lf 9224371956933029675162) (lf 9002956940865608237068) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 115457138689183988937637950) (lf 8707854095871248138296) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 5570224147) (lf 1116999922454822970) (lf 5570224147) (lf 5570224147)) (node (lf 4362543157) (lf 990896930777956364) (lf 4362543157) (lf 4362543157)) (node (lf 16443613413) (lf 12616957988) (lf 16443613413) (lf 16443613413)) (lf 3309861)) (node (node (lf 14698111115) (lf 138546786959376) (lf 14698111115) (lf 14698111115)) (node (lf 516151) (lf 1826884) (lf 516151) (lf 516151)) (node (lf 7852679251) (lf 6789203551122010554406) (lf 7852679251) (lf 7852679251)) (lf 3391835)) (node (node (lf 417827) (lf 119852807651372) (lf 417827) (lf 417827)) (node (lf 1810573) (lf 122610311200856) (lf 1810573) (lf 1810573)) (node (lf 141303956283625) (lf 115461338054716) (lf 141303956283625) (lf 141303956283625)) (lf 95668450738192))) (node (node (node (lf 13356032135) (lf 107214061436974) (lf 13356032135) (lf 13356032135)) (node (lf 1089973376620322978) (lf 981890278326222912) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 1810589) (lf 97866467393556) (lf 1810589) (lf 1810589)) (node (lf 8658067577) (lf 1044938474623008828) (lf 8658067577) (lf 8658067577))) (node (node (lf 1243022086335799314) (lf 1116999922857476160) (lf 1243022086335799314) (lf 1243022086335799314)) (node (lf 94905178124558541550600218) (lf 1098983322371915796) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 7584161895) (lf 1098976173398310948) (lf 7584161895) (lf 7584161895)) (lf 3375413)) (node (node (lf 103914386186381) (lf 837755296490553372) (lf 103914386186381) (lf 103914386186381)) (node (lf 9445602264933595545760) (lf 1004406082942500914) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 66528306159669) (lf 1044926379995103270) (lf 66528306159669) (lf 66528306159669)) (lf 3309923)) (node (node (lf 1035923583015338118) (lf 981890277923356716) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 16309215443) (lf 101164197019656) (lf 16309215443) (lf 16309215443)) (node (lf 16980599019) (lf 134153707094086) (lf 16980599019) (lf 16980599019)) (lf 13087146000))) (node (node (node (lf 13624270987) (lf 119859854393396) (lf 13624270987) (lf 13624270987)) (node (lf 64325255864357) (lf 122608163479612) (lf 64325255864357) (lf 64325255864357)) (node (lf 942183) (lf 9002812830075578630164) (lf 942183) (lf 942183)) (node (lf 3252619) (lf 9002920943954426413126) (lf 3252619) (lf 3252619))) (node (node (lf 1761431) (lf 117658683834454) (lf 1761431) (lf 1761431)) (node (lf 35738222026805) (lf 122610311200804) (lf 35738222026805) (lf 35738222026805)) (node (lf 16040943819) (lf 129749620391972) (lf 16040943819) (lf 16040943819)) (lf 3408193)) (node (node (lf 270351) (lf 1134992876326256668) (lf 270351) (lf 270351)) (node (lf 1630279) (lf 1099000916973879352) (lf 1630279) (lf 1630279)) (node (lf 1135043461982863588) (lf 8707691958588081111082) (lf 1135043461982863588) (lf 1135043461982863588)) (lf 3178869)) (node (node (lf 32438747504683) (lf 136347495694380) (lf 32438747504683) (lf 32438747504683)) (node (lf 48934106587207) (lf 945832893064970252) (lf 48934106587207) (lf 48934106587207)) (node (lf 114852675792889672658419804) (lf 134156257230956) (lf 114852675792889672658419804) (lf 114852675792889672658419804)) (lf 878304192388087836))))))
set_option maxRecDepth 524288 in
private def p25099 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x338666885f719951ace359818699ab00e41be4c4781c622267a4837c8d4322245218fbf1f521a823a4c0bd06f51a8651186a11f723382350ca230cca0b3c7dc828f067632a4623834f053a1c0466a878f01761b1c12a81f90dba00ac3a486a101c13efe52183f101de25f47df831d1f52288a7e2c4bd09d23ebe249857e9113290c4448fae8db71b6c3ca877f0ad53f063c786c6911332f47e08fa911113f0e07f8f8702353cce3c786e89113288c1678665051e0a747dc833b111233d4623834f19aa1c043c786c703f200ac7994fc1997a044c1b08fc08dd728cc3bb858901ee1bac14d4fc181b6288c167829d1f5a0cec18e81a71e721c143aa86ad1f7e11147cc8155142a049409482f70bda28da7dfccf11f77113451e4ebf9d7e09527dbc13502e13ebe5218d2d1f6e3eec51181151f5e356c6aa8bd91f7b00bc7da4fbb82260d827dbcfa914463edc7dcc31b13893ede6ad8d5518a600e47dac56b06fa3ece38987829f6302ec1bd4faf863a3eb6077897c9f5706cc1b04fa9836a0d827d3c56b01be3e967a787829f4701647cf81de8b9f01542e742418cb609040d14fa180be13641c84f9f8152029c0124f9d892a006c0ef4f9b868e164407e82aa98df31bc6e1814b18313e2607f8f889f33069c181812702a93e5e0d4875702aa3e5638486ae9f0b06bc7c24f938bc60bd223cc46708f13e461a380fd054d3e3e3a7878d8f1e1e327c6c4cf09d13e2e321864b0c4d0dee1b3803901c23d241bd4a4b86e60fda4c2ca4b13262614180896c9f1311c42cb838b08353e1e2388eaf1efa165c20d4f8588ce19c423a8f0106a5292e52589e50606275a17bc34505ed3e0e277806d090a08143b086cf8df61b3a08cc1191f0306c40c981749eff191427b862c9efb01540f04f7b89ae134c32d4255837e095208cc1b10231292e186831914953de61168bfa9eef178c17b4f758cea0d7a75dc1c1099e0772369cebb0da53dce04d823885f30d1417c4f71868a178c17c4f6f826a05da7b6c507010a085a7b5c65f0ac6180a124c34904913da61a181b306b53d9e296852b09453d961ff84229ec706f403682068cf7089433d4f6187220e6a7afc9f9133a02244a94f5d8cc2180a7adc0ff08310de601a83789eb306240c9811a9eaf06f403982069eab153c1fa467b896213bc1b381bd00da00d433d47138e921c4a7a9c189032604827a8c0bd006e0a247688ecb9d9603827a7c7490d413d360e280fb019e078424982609e9712fc310857e9e931c54351c6fb0d453d1e24884930bdd3abe26c8eae9e8b19d43164f438a4e0d0404d82369e831e6c3ce87709e7f0cb479ec67506c13cee29385110a693ce633283509e6f119c33684769e6b0d9c1bcc4b106f11cce25787329e67150405d80e104aa3cc6793869a9e5f1774339865a9e5b0dbc23883909e5716f42e2865a9e5301cc1024f278f2a1b6a73ecf27096e12cc73e4f2799fe12bc68041239982079c698411f823e062c0914f2581ae0fa214cc33f05313c8e017837900ca1a1e343870c9dff0cec77f4f21853a3aba78fc6fd1e3b1e9c3694f1b9886079c6284f198e9a3c5e3ce86a69e2b03fc0904f138cda119c29283cb1e2314dc75d87268bbb177c2ee84a283bf07040ef4eaf83823aba787c3430cee0b241b14f0d86860d8a785c4bd0af213a2784c4bd0b8613a2783c5270a6d3c162f283e3087d3c0e23381af1dfe11dc780c7050ea71d543a94eff835e0d5277ec041018e009277dc0fd036a0b1c0904ef98bb604bc16e4ef788de0d142f6865a9deb13942e34ef38af218aa0bdc55b01ae09820bcc179031205ea773c4851dce145a778c2770176038a777c4c9009a0e22343c7970d0d3bb614282290399173e02f839a8b97173c32185ca9dd73b6c35d47678bee145a33fc67f0ece1452774c7170e150dd61b383749dcf1d943ca87589dcb06e4019822b03990df61b3837c9dc706c408e415b812e056c0b181a29dc30b9c0d14edf86f2145c76ec70f1db71e1c3b34ed982ce025a6a7c1e91a9d1b2e76c86ca8cf7081c365867b0e160df238ec71d1db31e543854ed78222042c0d14ed5896a00e41be4ed38ab217b41314ed1896e0a240e64ecf8b36042420c4ecd8352061c23a86b10f4e1d2a765c6bd0d3f1db434f468b830e1cfc3ce86b28b7f023c38e87950d1516e62dc85bf0cb53b262f0843e9d8f01e404b4ec582263b0e08681a29d8313b428b40c9894614bc2a6865a818f032406381a29d7f1b6c3ca877e8c630d24123462f8c5e19043184ea1838a3a8275ec63f0a6e1e9475dc7a70edd3ae63ca871c8e2f19ec38b471f8f2a1b2a38cc7190e3d1d8e2778eb88e6717e428b46818d021cca33ec67d0ec51c6633e87189d731d9428b42438692090a361c7950d853ade05a8eb58ea21a4e3bb8692820f040c0838024820b041408080249d6703ec07c802486c30d0c1b04eb1813602ca757c05f03c13ab619381b306c10d4e19d83529d57032c1304a45857e0b0c15a8a449d5330141158d729d4f2fec667822519613a960e0823b04213a8e1158c1e9d43032c2a882609d3f062c0c981769d3b06c407e81209c8306340ca817699cf39041428ce69d333a6413d827919a13a6e65f82751b293a6665e82851b6d3a5e324864700b201740d1437786ce0dda74ac223045232c2749c1af06a1) (q (ReplayFast.packedGroup 6 0x1b165758a430d8a0d5c1a1888d111628f41638069022a043c50781d11412117c6658447146e04dc1fa81a307ca3e7a362c1cf138a2f4c0f78ccd06ae223444582c7141e074450486c50336046c07680e71f3d1b16124852d148213a428884bb199d144e1178513039e0b1c50781d114121b144be82c7141e074450484a5039e0d5c5218fbb17a607bc66686eb0236066c36846eb87e21ba666084b519a11b46124852d09d1144e11782c7141e074450481cf0a261b16034894712fa27140448bfb1d8e025c05382428a2708bc1638a0f03a228244be81cf06ae2f4c7de81ef023633340cd82490a5a3c2474e43638df21d5a123c0d70ab6098a117c2b106c60d5c1588a4305fa1bac19389c5142a144c2eb82c7141e0cf41a180ef147a08bc0318067128e06b465181f90dd21ec4362818114661b942c4829a845f0d0c08d8ca3033603ec35082470dce07f4368822e8dd70d5c1638f87194625f4521888b1d5e1bac08d8cc91f76330c1f68cc7082e3f2a120c3490481056e020815a9da306f47c14ecd88ce3b32758c3671dbd091e0e082469d2707047e347b183823f0a3d7c3671e451eb60e08fa28f57198479d4767895e1d9a3d4c33b1e051e9e1148f788f4b0d047b9479d81fa3d323cdc33b1e711e5e0dc8f508f2b13d4794478f806e3b423c3c03d1db11e0601c8ef08eef163477a47558ce63bca1aac33b06a908de1a08236840f06f41034209837a0822102c1bd04090ea61b583a88e8306ac758447788ce11da1c4c36907110a6e19f829a83af06ec0eb4239868208e21d2c36b07490a5e19f829685b70cf416d41cd8372073212bc1bf04ad1c2619d8e9286a30cec1a8434f86760d3a1a6c33b06990f661b683d8870b0da41c2438786d20e1a1eac36d07a90f5e1b683d6886b11a421a43c988da0f22383c7090e0d1be638486f88ddf1c2437746d98e121b6234bc7090d2d061e3aa8186809f1d5402746ad8eaa1ab2395c7550e551bee3aa87408d2b1d5434a400b8df6002a360c6fb0d811a3637d868c8d131bec34447758eee1dd2394c7770e511b563bb86d48dc71e3c37147358f1e1cd22a4c79d0a9103163ce80c48efb1e743cd473f8f3a1cfa379c79d0de51b863ce86e08da31e7436847598f4e1d62341c7a70d051cf63d3873c8e4f1e9c39346f18f4e1bc2372c7a70dc91db63b687808e8f1db43a347398eda1ce23a2c7870e891c863c387208e6f1e5c39b46b58f2a1ad233cc7950cf11cbe3ca872e8c7f1eb431f47618f6218fa3afc7a90c7d1d763d7863e8eb71eac31f47598f4a18fa2a4c77d0a9112163ae84848d6f1d6c24246b58eb21212358c76109091a663af8484830f1adc0c346858d6a061a341c6b1030d031634c80c4809f1a14027400b8d06002a33cc67900151a9e0d4846708ee1d343ce86a7024e05543cd85d70c061d2c3d386f104ee0b72776c1b9095e3bb216ec33d05b90b7e19e82de886711a4219440f88d6103a1e5c46d07950e8e1b583a2874f0dac1d343db86da0f6a23ac46708e911ce23384729f270d147c94ec988de3b227bac3431ee93dfe3268f7e9efb07047be4f5b88e23d6a7bbc3451eed3c8626c8f209f4306b479b4eff8ce23bfa7abc4f51ead3c962ad8f249dab0d9c76a4ee589663b92769c1c51da53be619e8ef89ddf0da47774f0588de3c12122c3490489092e1a4824a8423070c108421583860852109c1c3042510ee237843a87630dc41d84eab838a3aaa154c34705510ab61a382ac855f0d1c15742fb868a0bea17ac34505e90bce1a282f283c307040f041dd838207720f1c1c103c5085e0e182169d4b01f4752425d838a0972130c1c504c10fa61b983e883b707040ed441d88e2107220dc471083510662388418854f0d1c15342ab868e0aaa756c3451d5909960e2826484bf071412f4263838a098a10cc1c304310e461b78390882b11c420a441788e2105a1aec34306b90d7e1a1835e86b70d0c1ad444388de110a21fc46f087d10f6237843c888311bc2204f9b86de3e827b6c2cb1f353cfe0e18f6c9d9f06cc79f46af88e23b3a0bdc1c502f5161e2c38327142a14ec44582c70d5e283a2c3c5871f0f0b1c4be8343111601a40338947138a02246518bfb03b63b1c04b80a7048d161e52182c706ae222c2c380db0236328c375c0fb1f8d161e163897d128e28f450782fd0b0e1b2604489c48d5f097c1298cba8b0f161c19f85d30cc611340d481590d4e1abc3ce87090dce1e8c14b85410c051b1e25e857e886f01640ef43638d8e0d0c0da843706c51a8607a80fd01fe3f2450744378d8e1a8444582c7141e0cfc7d6843700c6043c65181f91f0e1bac3644437836a0d0c6518eaf1986310c575888b1486046c6648fc3033603ec7a68a33048e078465d83ff090e12442498f7b0176331c2bf82e90bde10dc6688fbb1f4d3eb608a8fbd1f591ba6507833f11163f0c519846b0b1203dc14d86ed0dd21d543c786b70dea061c16f809903fa091e0ed81e109a6091a7e5c3ff14653f1e75781e1099e0e6a7deca4317a63ef47ddcfbb19953ef61f88e9d99a23ef466046c78d42288c521866505fa0cec1a787010f1e1b1c0fc80630dd20ce40d88fc71d3a048478a8a0f01ea3f26519858905353f1e51183390362290c17e82cf0cca0cec1a787010f1e1b1c0fc80631f7f03f47dcc0ef0235) (ReplayFast.packedGroup 6 0x109c66383ef02f618ac0ec903e9ffb19b457387030eea3ff2824c22b045a32fa822c9c50cda02e4168830115ce1c0c3ba90451e7e3ff4823c0871fdd41163188d6b0a3e410e11285349ea33eb41138cca8d9327140438a3d128e28244be86c914460c6c7a846c9938a29042888a3d0cda25f405c81b306c21904364503f8c8a09227a8cf511f593fe6382875308f128260d68a3c8447088c504477b8bd60be2111ca41128e026c4be8a3d0cda3fe4511877b016240fc809868f1e3a3d0c11189c48ef73fe4511866d0a4e271482185350ede1dec78e87071e8608845735043845a08945738f1f1e853d460d88f50a0830f7421f864b08313fe63368ecf148641040438ff9207d41067678a4303663d447d087510eea1eac4e24f51817211142238f5102ed40fe04d85271de140f618e866506a540ee04d80b0a0731944125501d889a3fc6331847692fb28f44be89470172290480e8a43206e288c7f88319138940de33a8fa8a06b1d443ba86930e963c7404d85271e0f3c1c819c7a503de02ca80dc31d20353fc64a38a41147a19c40d28fad0d0a111438287030e561dd47f880871f4540c632682f8a03b407419289c4a03b40744e2502f8bae0b7a816c4fd042540ae3be86fe9e5303b47944fa39f4640427ebcfd70a693fc64a38a41147a19b45158525013a0f247f88534a05302540798172a04702248115027848609242958216a04b1b0438a5023813607fc0588f4320433c74347501f814a0f2a80ec44d202d406e0d3844d1f5940662f68442a02f06a40448fa10e761d440c186930161405607e82aa9fc714947f15013813640461a98fdd0161403e2938ff31fb214d2806c14108811e8e7ca87a2a017117c1f95009831a066c08d500781fa0ab2802c05503bd400e10f8d269f873f0c23b5001899e077a117cfdd06a502e617e8a41045e288c51e81af017219741a98705128e1c0c3ba872b0d2a28ac292809d079614dc0598fff86fe13747f3c063073508be1178a3d0172190432e8a410cea290c4e285110d93251c51581ad013a149429a87790ea61cac23b83c9088a111c1ce8a370c0b04dc220422f947a290411782fd12fa288c7f987050d2a06a430246a18a4a0f22302c9471456027436480b0845f25f451e80b90cea290c22681a90cba290423b8ff905fa181205cc22f05fa290435080b9065a288c3378a3d035e3f9c1a940b9948208bc17e897d0172288c0d3866f1fe63f9e38287030d2a1dd44a38a2b0393027429280b303ea14da05cc97d0d4208bc17e8329138a072451e8a41142a049c4a389c501120cf405c8a2a8e7706a47f340b9835219b4233809d0a4a02c434786910d261c9c3418f170ea20f2c0a984790172101c21180e10d461cea350ca4105fa290c3308a3d0d42288c0d783530e061dd47ff4ffb83623fea7ffca430cc227142888ffd8a6a14945154ffb81de05ca350ca41148608bc7fd8a3d064e271450a8511067a175c33086a09fab19843028fa09467175c3d5852703fe1dbc78e86f11faa08da350c467128e28ac0d6809d0a4a14d43b987790ede3ccc3a986950e561d6423c80b30796160420281e703e20dfc51986a108353fee5208a430cc20bf44be8a3d089a06a423b86051ff314444e24ff78ef214da7fac1410c6b17b422045398ca2106a299c5390c6a14ca7f9c1a70d0918163a687510efa1dd430286390a691a163378352845f28ac17e8685045e0cb45118463147a06bc33883530e0a251c52087030eea1cac34a809d0a4a02c41e48535010e3fc61ce8fef8a160f0a7eec6950e092b9e33883528d0b290451e822f128e25f47ee8445089228dc2f081a908ce28ac04e8525138a02245738cc917f602c41db868f0d26110421d8727024a0f741e58685080e28ca7f6c087073a0f0a7f5c51b0afa189a7f4c14d18e13f9e7d08f1902ad3eb63388fac9fcb047c07e82ce9fc702741e44fe18eea14da7efcfb30add3f76665845d045d3f6e2f084409fb31c1c3bd4fd79f9e11e27eac18305bd3f4e29285369fa311dc7e7c7530ef13f36393868e9f97133c7be4fc981663e1e76f85369e9b1a043884f418baa10ca79dc09d0d051b167a086048b0f03bc1fd422f8b0e288c1178f87148622344458f3a8b0f08bc7a68f86845f3e1c521888d11160ac41178a23059e0d1c07e81b1147a161c2228447146e03bc237813702360fd40d1817300ce01a41f280750049161e33287a8845f0ac47c3822f0d8a161a7e3c19b02413f0e3028fbf8efa1d327decfa11f773ad40594f8792fa290c51e844d199627144a38089077e2fea781c1ef199908be521888d111608bc7818a231f0e3cee0d88a3d1f7611142238f3b146d3eee5218665035e0bf47d6c3531f4f1c143a984769f4702745154f879e060ce27c1c37d0d331c4c34c4f798d9e1ac27b9cdb51ad236a433d8c0c9ea304dc51b4f4d83663c3279dc0ef026e047c08e817300d2024c7594f3980a2014c0d14f2981d60092791c4bb09d13c0e1178ef5836a3c3275bceb71f413bce0c3875c9de302c429a8edf8d2e1dea76cc4b51f69283e25d8f8c8da306c47dc422f845e288c1588a43059e2234445833903621b440338069022a28f45078445088e28dc09b83f502e60f9474ec0930049283e33287a914791bae2ae83fa8da306c47df4513813a02ca117c22f0a26))) (q (ReplayFast.packedGroup 6 0x150425c803b0f02445a505c253097200ec5558aa11562446c56180bb039a15043c0c6b90d7e1af47938f4f0eda095c3c083110ad90cd657490fb154e2ba459e8b6114161ac41fd834506860cd2505ca0b04a62d5486a84b9007628545a781cc84a7094c567828916e1282e1a2834706860cc42bc82ce8d630d141a190c485a7069c51b425384ea09cc56f41d58186151c1ed41d385a62ad455280bb06ce0d1c1a48343029e0c441818abf1d822b0430f8a471416094c58381bb068a0d240ea81d30d6219e4275806b0431446e10d8229154a43945605119897200ec1be5117839a086c86a8b1ca22b13bc28b5113860a26e23c9c3550e0e1e4a888c4b100723ac2887c66b06a92d86574824d221e12e425b8b60a21f2cf48848acb221e167c873911105123b54388876d0ad614fc5a15111a2162d5a28ac4ef0a29443e88790fba1f62c1a76ec37d1dba1452887c34706860b3a886c37d1e9a0f62885c345068e4382884c345068e418287dc1e516651d9e2778766a17f01bc21383a6969f087c58e4b0795d22d3c0fa8b07217e2a225a7d109169d2ad655290fb156918ae047862b1d814426583834706923aea883c0bd01c144162fb8eb0a2071c7c10350f1868a0d1c1a4821321e20842880d0bb0da61e92860c7110a82430287fc49303b92e8e24c857e96c30d141a38ba321c22d8287ec06d011543ee1a283490a0e021410c50eb895209dc87550f98d021c6a87bc46d014a061a875c54121d543d62a386b4a1e70d1c1a484d900be078a878c491002a078a877c4b921d128ae5158154a1d300ec874462580e613d41d343358c4a05bc19a50ed9d960732875c5a70ad543a650a81cca1cf0d141a380d70ab6099286ac34506924352872c345069240b2871c0e11f4a15aa870c55104bd437e1818a16a1bb15042b650db80da023a86cc97312e20c144bf50d78b4e02e286ac0790421434e2618047071143462d580b8a19f151c06183d8a187430c0e650cd8eda1af2865c5f12193051419950c78a8215aa862c6210661430e35e90c18eda15aa85fc347069242f602a81daa177149c29a50b9862e1e6a85bc33d0bae1d6285ac66f202306ac80850b38386070412242238ab2088a858c5750afa3d9a822c4dd208a0e6a1c7c0a5071d42be3408484a15b03fc08d44358ea61bec23b817d0869416622385d50cc606a480e832320b142ae0da835a8d0f1a1c1bb50a9828217b421f50a78ce615e42e4505b8cc6416a852cfdd06a9428e09385d705b942862cc82aea13f198c22384769d2f191474b8248944706b4511429b8b1203dc14d509d89c237ba84dc1f11999426625c837c8c133efc3045097999e07cc6fd509597be36cc0fa8cbc9dfb01e40e18efca127306c1158ccca12330341158cbc93f742444fd844912dd4246223844d12cd3f4e2708fd2a11f33246f8822b182d4236084841ca11717547e150898b0616d2068c0d501a2068a843c3dd082942161a281350345420e09a82f89f7306c474e8fb89f6712d41be8fb30acd420610e8ae8a0a732fc607821d1ad52b9e07b905285bf07fc18085db025e2b9c16f86f30dfd41fe27e8214846f3c7c11b488b8656222a83ec1af15cd41ee231862c911b1d644465079813a069483bd01d20eb3ad40584a098cda06b4504507381d203c40125071807a025a837c3dd083141b625f857ea0d7090c0cd82aea0d3141410b5067850209dc14c46f78dee0552832c27517d51ca639487509df3093c77c5063849e0b72830c0cb04b9417e084841aa0bb03fc20d505b88ea41667df86029f87198c7e150579f3e0922083c10707ba192c21f5055849e368a21ec37306e210f2814c13708be03ac1f28173076e10f274ec45f032603ec07c8ffb20523a72829c5890531041e1ee843d08320eb408350518e9611da827c3ad209b04fc220504b8cc20694288904981123bc2822c0630165410e3d181568def1ab437b4fd58a223f5281fc4ab06f940be0208ec6a04b010404b46a7889a1a9a366cf4f0d9940361ee86ae9ffb1a3438a4fa38e2a0df27b7c03f1e7200927a8c3cd07ed37de37d81290baa061c20184329bc303f408e4a43835e3eb2520c2150422141c8064a3d8e7e1d3251bc35302ae28ae3568704944702740584a15a04a0df2504c525013a3bc24e2c18d06c1251e093894692fb04c40998024928f0c44817488d8ede14d2445c1351ee11dae09880eb02e91b26293809b0e961d4478e86930eea3d0c82180b08c6b190c325862c8c571a343b5455583fe35aa1f0c5930cb50e3e29483c88447155432d40f38a5208da05cca3d128e2824520822301e62714336897d128e02e4446888b0c56290c7678463144618d404a8093076e0f0431786c90602285409a85e305ee3dc4220862d0aa2083451b864307c208a46f08df7084e0e3c6f443e1946e1544446888b199633142138cc7071f15f479283e102f6128c084841b071e0092364ca091f4518d64e2866d128e282405c8c0f1456149404e87a71de118ae05c85110c560efc1db83c11bee371c223830f146e285409b86348c5702e46078c1d06360c3c1de8a23142a06cc7b740f3928e28241118a41147a25f405c888d1116021c4e286c914863b3c2318a2302f239047a89045142a04d42f182f71ee2032c10590491ffa089c66783b5088228dc0798025198a) (q (ReplayFast.packedGroup 6 0x29fe0d68eb68ed32f2c5e485fd172501160228aea8d331a641bc476786ce1da43b3404596a629fc0228add152a07d454e4a9583e604545be4045808a2b321d9c29d03b5011654d84ef008a44bc53f8a9500662d4c25683b3168a0fb459f83ef169644145ac43b3837212b4019847107662d047cd81e916110ece1b684ef09860ecc59f8b4b1d620df42fb870b0cf62d6435a82d12256151c5984ae58e2a1a3487e4a9b808a44bc58f4a95845608745964a7f876a01160228acd15d62d4c1f88033167e2d245ac8a7f03ea2a2a53fc3ed168a12b42d3853f1f6a09fc08a8b3494e30fc45ac499f8e221ce47b2499989fa085a3a3c4f50d691b3e26284c308ff2b8c7cd8af6808b01141fd8b4b008a2d4c32386530b8e11fc5cb86cf0e8e2c3c0f48af48e8f2e945cf85a709520dac238846f1f362e542618999084e2e6c1b98f250e4a2d8c3a3853b037e1ad43bf856b04ea2bd24ccc19d08e2194c237890b07e63c943928493022a0aac7be4723885610a477946cf96a611c454981ef161e3e6c1cd447f8ca6011432385c716962d4c391847f0b4e2d2223fc47f0d9d1c8e5a98999098a130c391499996a62f1c32986470b8e1b3c2d78b7f13320dfc4cdc115073526665a9872317560e540f78a9e88ff12ac23f84c509861c8c1f9803508e211bc1b98f2506fa1c443b6856b13323e6c5b2827515ed2666585827515c51c8e2388b1b1f362eaa367c03509560d9c0438471033211bc3678bb306fa1c2c75c872307e60dcc7928b73037e1ad43a38ffb1ebd1d1e1cf8a71089203bc4cb472588e211bc76e472388e211bc240853b217e3b745de46cf806a12ac1be87110eda0fcc255847108de0dcc79280cd07d214ec24c848b0ace15ac2f885f70d9e09d428e8b6e8d9f14745804335806a023c3468fa283ab13f428e4045808a2b320bbc42703a9011619a8b5307de05dc3a3806d037a01145df8bb717622e841b684f5095600d41be870b0e2a1c7c39786cf22562db4061854707b2002c35a83ff008613047968ba88d9f0b447b1821d15fd01165a983ef02ee1d1c03681bd0332193c32386530d9e2eb45d78b97095600d41be870b0e2a1cbc3918481008a2d9c2a8912b05f23d2c57c85cd056207a48a4404587de2eb41b68baf08e2030c1ec800b07fe2e9c7cd8b13008a0e5454a47238e5e1c7c1b6806d037a1c8c8958b670186151c1ec800b0d6a0ffc02184c11e5a2e9a391c2d11ec6087457c46cf89ea26645cd8427217e1c9439186cf0d0207545b1912b05a23d8c10e8af4933313d4255803506fa1c2c75c90bf168925de06582628e8f11c45908b25164e2ca459584ab006a109c1be870b1d721cbc85f848107aa0ffc5918f9b15ca07a45824177810e05dc1e14335810e0f0a0bbc3ef010e2d4c0c8819908de0cd457a8aff15f62be4255803506fa109c037870b0e2a1c44397868d0e8e075457685510196098c170817715e60544047844f064225da19ac4fd097e2d4c8a183ef228e021c327864708e206440cc846f02ee0cd45cf8b9b172e2e845c0842702a226644cd91350af225dc4cf8361062e2d8219ac033095a0df401984ad0e161c5475c872f0d1a1b0419a81f303d207d45c3806f011e2a6c5c68b89084e29fa5c3cb8704da452253fc55d03aa29fc8a4cb1316ea2d9c14e8ea094ff075403783a3011e0e9c0458481034a02741ed80bf018229fc54dc151153604545bd4a7f88ca29fc14686e10d65451e01984ad08e2089c8a28b81171a2e2c5c48b87084e0df43858eb90e5e42fc24083d507fe2e147cd81e91619451627e84bf2287188428e514189720cd27fec22521b63ff479a475b8b621e343ad51258d02449289fc481074d0e1e02684c9070d44f62318174a2773e3c2db513989da1cc434087210e220e9c0008f348b7f16fc1d35137817a449e89380e0946b11bc05c841f146944d6237899b083e26723b3c2250ecd44ce24c83e8a26312c475847698ed21c4c1bc512f88de44b60428507076144ae06591298aa2098a893c69f224b1c441bb5123806202f41b68f4906f1102e206840b078b0f1c1e28ef28147005404b409f813e028c33c51218efa180288fc2e106614476238846f1d95446e170832e81e703847d2856c814b02940795117835243ee7e784769e933d2406e47378e6e1c3211bc0a50a5208da862c66f0a4a06ac846cf4d06a940ae3368fa11f9f3f3c29b4fe18cde0d3a7a6cfe10e053cc60d786710baa111c18b90b92056180a76ec0cd07d13b2e1b98f24979f12c476e4b918a8a175c12b4b71836a0b347864b61888a111c21f898c969f02ec2a0827701c23cc412b4adf85a2085a569c4cf15412b3e1708f3e95870b8414e825c95830a1411381cc957f178421d4ab78926078255ac2150922077a558c13708852aae0238386954b13bc1128f6295430a740f04a478bc618a251bc29d04c1285635180e094173b2c77247818b36423219ac03b0399094e019802d179d074e7a6837c81c72ba45b08b3d007612e419a82530f022aac5508ab1223609cc05d81cd0d721afc35d86c11e4e3d3c76d80e3029e074c55f825707d6151c55b47818f02282c136827315a5282e59b84b9007628523c0c4b900762b3c5ae82831429094e25c803b04a6282c3c08a1516b91e0625c803b0f022e4450aca15222d1e065658b370176) (ReplayFast.packedGroup 6 0x3d415747a38baa112c09487a28b6b158c33485b49d9b11240948ecca3031144854517f8a02084a813c0150152409a835c1c303820714835517d83a20a6a8bdc1ad08f145e624984990a5d1e8e0aa87a31ed545de1b9836f0f0220ba8bad17512b60c0c4db5175862a0bfc4af5173827a08528b8c1931d9145be3788ef8a2db13dc28e516b88be05e28b4c1c1038a0aa22dac5b508e9459e26584e88def2f2418881270ded45964b5831d1409458e1918960a2c30dcc1b78414a2bf15cc251515d838a0dcc2ad84a2906f20d441b84a2825f176c0978432a2b709cc87743df87be3d6a8acc3df0d5d3d4606d8f50a2af0afc85c51558156068a8a9c1a91249454622b8440a29f093c2c2828b22a21b7c0c0914ea2a30a2c36f86e10de21e2c16e86330b65453e3728ba6a29b03fc83745b58e9e1d343c6877d0b6a18dc7b5514b80fa08528a4c5d50252180c3d1815485333ccc14c445b88b618127cbc66908f1042608482ae881f03dc2074609889a2edc191860899bb191432885c6989f3e5c23b4b7596ea313c6918277051233728a3c193055d3e9e3388fa70e1144d63be878aa21b19b423c4c4f96ea313a882cfad0345440632c86570ca20abc17681a2a1fb0424156462d8c9a1914195862ca03b034c80e479b834e0c743cd50f788be3fea87acaf912d942fe14490ee82b311345db8f1902b11a9e33186a6a15f01740f04feb80ee3faa851cb5b064e3b1a84dc4570c4d422e0a082faa0bf017c0ef503d98fa0ce27d6c1951f5a090a817c141026e0cda80ec2e304c5404e22883dd07e5403e32f85630b69014e02a8053055d028e00680a29ff309dc6524feb82be025a7afc1af1ebd3ed6385871707113eb61738081204d3e8e17382169f07117c1fd4f638652098a7afc6711ff21c222dbc01d012d024689d8478811b16142db4001812200040464f2d9f1e11e24ecc78d0ee527464e8831705fe27624e8c9d10616279a792c0cf04c13b76793825680f702ec03d4ed183523afa56ec29d15ba2a82505c03314153b061128ed09d7f111c8454eb78a4e4402758d0931bf53a760c58e9c9d2f19bc8074a33861e28ca748c1ab20251a9e18586a696f7132c5bd474583521d125b0c1ad16c133562558cd4964b09dc5924e8d806a0df2744c4b11d81387e1a090f6993f02a474b4c7d88ba3faa5e5c1ad1f592ec61128bb084a700ec1294bc98622428a5dfc1a720792ede0d4901c86f30d9c1bc4795837a1e523c7c1b90f1d1c26338870897670cc419c813505f52ec603684ef04092eb625a837c9757166c82f4ba98996133432d4b7f88aa2dfa5d3c58505312e8603c80750c612e3623b872907952dfe1ee8b7e970f3a2474884271d192dfe09b843e96fb064c0c5817296f713dc25d84a296f307dc84d4b7796ee31ec1368c4c96ef0a0c1378cda96eb2dd470f828918f92dd613a8273193d2a2658381e715112dc611182628e8b112423a46cf883e1b3a398c42702ee113c3a2873096cf093c1464b61813641d47d047a98ce21ea25afc09d0a4a0f2a5adc079042d2c9e322864d0c4d2bfe33985c695f319dc5b84af183660d7a557c52520552a8e0d48154952b06b484f46cf8cd2422203dc54104a90126144827715d9001658f83690d9e137459f84ab009201145668a9507de00145518abd15fa2f145da8b6b037200ec2a38f8309d613b403d8bae9547001426e8049159a0fbc0228b3f09562c7c5578aad15722a8c2a380c307fe00ec8864aaf800a13740248acd07de2c7c54a8b3f09560da41bf86cf07360edc55781b900760df4385811503e62ddc5ba8b5b16fa13b487a4aaf86d22bb457d8b0115f206fc1ff8547018613b45934a7387fe433a0ccc64f03320bdc17d816b205d001626e8049159a01145848ea1053a00145394a7d891a15fa539caa303e62aba002cb1f167e13740248a95159a2c24750829d07de29f425586cf076e29cc5788b7716fa2dd401d83ff09da0df438587171d720e2400283a7084e0fc45bd4a73963e13740248acd07de2c24750829d076e29f432986470b9a07cc57d8af914e6109c1f88afe94fb2bf40f98b788093012459f84ab14fa2dac05d837b04e62bf253ecb0916be015459f84ab00720df4385871f08de44742a88bb515fa02f40dc837b04fa0a0c5bc8b8b053a2a840ed826104be1244118801d05c20ec40e38b290f2a2eba31dc0bb04e60dea2d6c4330c761a0a025c2c70239012659f8b1f095600e41be87110e721c54351870b0e5e1c5c367846516ce11141f58b610712108c2108007009601242d680dd035211dc3a58b4507ae04a453e868296c32d9c1f58b61163d2d9e06d8b6707ea11c42378b6d8a9e0fa25b3cb3f095602dc011837b01b611c42378aeb04e60fd47928b3096c30ffc5a24b5f963e0dfc5914b2d8aa228da595c5510afd2bce5798aed05062d7a579c27304de2bca593d0af07b12c9605d85411d7e43aa591c4dd073511fe238847e963f2d042388f9b16112c6e1418b0c96270a747554b118556078256fcf27037e1ad412b84eb15bd2c161f483f695bb005c1304aa98af20ce2543c03701c11b3e26e8b530982131426186cf150e2d4c26184711f362d02543cb111e5a015c0f481f5150d1b3e23886ce953701e410a4a95808a0f045544a7388e211bc2d783ff14e501ee237807b0761)))) (q (q (ReplayFast.packedGroup 6 0x4228ffcda504e631d21e9c04706da1c5c33c83d321a5383e0f08ebb00b218c2062c0c50d65322e29f855698ff31fc13982831c1d31fe645826d18fd47f62c89006845f06ac18c8089045d3f767ee80ae86bb19dc1ae507b8cea0cb483d4a3d8352112479b8a3d086543667aa857e930343644c391991301460611390ee87c311c41f050e387ba4602560c53f017a438a0bfc4b7158102d625c8e8c815f02bc0bf80b4a3f7027485a51e18bc63d128e9c27719a146368898f229fab0c847ea412b861604aa108c21100fa463282fc2c51dfd408e0f281e717bd2f5e5eb8d2c9a4719b43648792988b06948114255818609525b3c4ab1a451ebe248848909d11be624a848d09d11b7e24b848f09d11a760e191e08cff2eac7b0905e8c030b0418b85630519023e018814b011d14c68e98bf5029e303a1d2c0890f5d0b6e1ff90d2852f00140f48b5285170e9488c41858a7e0f6a0c0c03b00723112095c2b7049e16142eb865f0ac6060436f87890f322d9c14585b30c0200dc25382970dea2f2416e82db030a04ac277821f0df214c406e867f0d390a5e2b185d70cbe093c15b81810b0a1e242d986df05163ccc0f4829683031b943788180a0b711340d4905a9e031e4c780919ea2bf15ec8af504f869214b432d454f8a9e3d6a09fc457209d04ee09f813aa3f306c408d5043a086180a8fbc1410bda0bda1aec2cd06b904ee09d8024a30b0eac8c25019828240628fac453157d17962f285e9094547ce2668593094547c614480de80e31c7c0388207025619e212ac54704a93de627683a6837b06f47bc4fa7835e3e9a8f7c3470b22196a8f6c1cf049147ae2cb841aa0d30ba483450c38446097a2abc4b72185154e2ab85530cb510762c9865b0aae1072876c0bb04e643b28f4c4cf03c1153689a8f6a8a9715342a5865aa3cf0694192808902ad41262f182fa8f4b0694824458d8a5207443d2458b8b1a162c25151e58a4a14d2852c1ab2149401e1659006a14b429405951e389ca478a3c9c66d22f51b3e33482c10f261b3a8f1c4e70bb9473633986268b63199c8bd874f0ea21e343ba85b10c7a14da794c58f083538ee8e684d59c7607cc0f68ca28267135432d40ed9eb205ca073c0ed01ce0d247cf81a302663ca28f0c1c10495477e0d58fd8a3bb0dc41e15039a0720aba5b6c3fb16da0fd21a9c1ab06a508be11780b4a227121c248851c93b3276429b49b7936e444c4e351db89f214728ecc45d0c5d475e320864b0b8d47562bc8afe81cb03f41574005800a2d4a06fc0e50006037a88bc66d222d474e0a6815118c53fa67f48c1aa3a30dbc8e851b38cda198c5364a5f931e29ac2258a5e805700ac1be42df835e0b7a8d4c4b9236543f628591a894cf199c533501f8a52407a22dc5e108b50f7e2c983dea0bf166c87e4f6189b2417a391c4690e45102e236840a9bef11a46fb4107887a041a5d3cba71ec1260e5d389829fe73fcc8864e3b9a7207946664d4f9c76353c6724d5f9abe07cc0f68caa9abf34640f28d5ea3a3134425151cf8cd211d2572c03515ca0df28e6cdb3197a07a46964ea98b5216ac2d78dfc9d4f3a9c8e18ea9043a307272fc10f0345355e72f8d5703d233ba8e5ccc91bde07a469a50cda19a15ba8d8c05523614726041843902853f7e25a80391fbd300e60d81e9180547168e28dc4a38f087487751c5997e07a469744d389a607727bcc4f51ef21e527e8c66d1fa214d26bcc4ed09de35e28e1cea7043e3aa28e0cdfb237f2fa40fa8cce941702ec505452f89a214ba7ecc6851fb246728dec0351db146ee5fd8c43029a332a7efcfdf06f9348e25a8d22a3730b1415e89c897af07c45eb51b7843e359a8dac4b71bfd46ce25884ab1a4139e625684b3097239e28d8c4d303bd46be0178ed88dd31ba425b84b91bad3c0e29f8ed89ab3087c62b4be79ade087c6f84bd999e62f9c5ec8bd299e733cc7818ca299e707d40f38d3897df2f9c0f98bd297b307d40f48bd697ab14fc2b6471d8e3a2fbc5ea81e917b11c7638e8cf303de32a238ec1e703ea35621d2c71d074943ee5f28d3503ce3322694cbe5199207d46f74cb98cda43ea650ccb903de07d46504cb99972079c6945191847a46428d6ceb3024146ae01c8ed8a35312c473e51a39ae6468a8d3cd75043e33428d2cccd1ae2087c6fd4e959ada087c6604d739d2a35cc10d8ccea34735ac6e3821f197d3fce3368fce9e9b19bc7a68ff2a34304a42248aa2a33f19bc1aa519d8cde14d22d4cdaf1bde16a46f9519b8cda3f5a23cc1af0ce211e4780907ca2e73f643424f2d9f2645cc7bb4ba786de0e6a4a3c5d50252112c2194363976e0d8c4a347618cd2107c79686ce8df30cf42c282b7049e1d8437786f903032e9c0c082dc8de7093c3af86f317914666184830b13292636223898ca32f06bc23c40918cd2160c20f8090960b11445825195819a0fca8c4c24722560fd28bfc4d1072129262a8826092f725ec5108a4906122642533c6690cd6299a532c995089229924c3c2ff062a0c5c4c34a138aa246224c1cf6109a20e6a4bdc98312f60c0c5094983862a0bfc4c1510580ee01d40d146598cb2195c11e823f22093b8632c865722fe452c770519381a60b8c12e51918a0208528c7c24f15cd463604081a2a3170dcc1f95189a2ba0fda8c3c19505f54616228843aa307) (q (ReplayFast.packedGroup 6 0x34d437c8aa11b391be61b98de50a8e373c24a86f91e12167c6f9882984ea3b62401cee906f91f2e32586410b911a9e4038bbf11f11a2e33687930a4a3f3a2ffc4270c4911d604384098a16470a0bec8d702fa238c204923311a611d4043801311b621343e5809b0042126c0d68b610162112434788031e3a3d0c10a882903fe17fa23ac8d7081211d22ffc88b116511d63e581ad0026213446d852702fa238c1b991dd0a16466c34583f30af2237a204d22b02fb05f446b840910061114223922682fb1024401845f02fa142c46b8663002621348ee80870f96026c239c1ad20ea11da0bec8d70cc610244018475002621341a086a710ea48744698447112e48a446f9161119e232c2ff87a10ea61bec23b847302fa30562008432919721d4204880306e615741fcc0ef07f1225e331846706e61d643cc85ff0aba0fca43ad22d0813102446b447586e20dcc2eb922288131a9c20488df0cbe48a4009884d06820dc41b984670352113434584750e961d4c3ae90b724451a9e009884d0a4e236a345c41f0a7a233a204c875002621341a088d708ce198c0d4844d22c2233c35388d30252175444b8df7119614a43ae840108121a2c2194897a2c2233c009884d06823b3407b88970b223e7480348758026213404d87ca8d4f235c1b88373203222cc353887497830b1c3de82e106b521069178c1510311e06191831f10811d6e246849f06c715fc525401386c61d6c009878108be1fdc24f828f0046098400d849503c20ad45e08e3b1a5a32f41cc90229783204c3fb8af9102a1be45e084e117b240dc311811516e92f0640c88130fee127c24688150df215fc27085631bf921ae04b8ea69077199c411478180260d8c3c0875a9047027429284e11f911e062468021093620ec3c08bc110d605bc19382171046342628e8ea698270a8c0f0486b90460b1c24f848d115e21ac190835d0afe22ac2b181c719e9208e16388229783123424d851d093e008c010849b1ed205bc193821704c63a9c3de88228f030dbc1b987fb0fee1e0440488131032123424d836f06e61fbc28e81c70a22342468983ff1a3520ee33a8ecf0ff606d47a3401386c61d6c5e080128f7b06d416380fd242e0aaa009c7bd00262104222849f091a126c24a8837105a02740d2836f176e1d44349883b208a2aba009c7bd028a00840098097091a126c28e808918262fec60e8511038e2242609d231110d2f0622e875a970f22943c088fc8f7b1f6c3de87de9563036c1fb47bd8f7a2be43f147bd888a1ef43dc87cf0a4a138488b47bd8f9e11b4222837106e62f043e2833f0f7a1f8c33485850fbe14945c3874b0eb2174455887d70baa118c3f34b878cd211cc20f8b868f7b19dc231848d0042126c7568fab0f7a147410b816f1d4d2f060d98bc11e1e1f8a5e0c7c306de0dcc3c087d30b06107c33482c30fbe138489d84728eb70d8c6098af90df21f8c3ef84e10fc61f7c33387cf0a4a11b41b987db07e615743ad8b878a7a1f4a3adc37106e6107c2c18b8717821d6c6fc87d6982748ec609523da47a2454336891aa47b199c3348912a4770dcc91cc0ef07e948de0d9832d1ee9304e1b18c130042004c04b4c15982a24626fcc5d10875304e60991dd091a126c28e4c158892243a609d1dd2466127c01190370c423d8c91a8c131066207c60a8d9f1bf209d46654c15893e123424d8495089220da609c08906e20dcc60f8c0b1826306460a8bfb084e09d443f523586e20dcc3f7880b0fee071c6658cc5084e331a919c37106e62afa918c089038e2fea917d22f08961134482522f901e111c405522d88be200a915c45d11c545862c79160a4530dbc1b985850b06225c3c088cea44f48744695221845a288a760c45d078514f61b7837308b303fc20b43638f96488447188db11960274118836f11ae06b41b188d3213e111c3a88aaf0d2641121b1c1ad0a4a0dc41b1921d100641e422680871fde3f421b1c37306e2406445985d7035a1984292846d06ca111422c84771fa22abc401874b0e9a143c26f907906220d8c85b877d1d8214f47ae5221a442236c3e588cb06de235c1cd84dd0df22abc2229224a443236c3e588cb0a4a0274031922111c6235c0d6866d01661a4c34a87510ef23e8429b844509c2237c912c579231547d61b8837323e9488603188db1196488446b52239166175480c88d2a44302740d680b30d261d447d08a95176e1114469921d1005487e0ff9020a43b04dc21e5021944640840524de18596378286fc1b1210940be18e8980930f26044c390de9e8f0b1c78642eba05e0bac7a3521b858e3e4290cc1a90892313a7e1c44d03523f0a27cc0830761041e228810689ef13dc27c865aa2ab44148aa52178c863c3290acf67094613f43184ba38b22429a244c489174510660818418a353194432285cc99ff39e42bbd1a919fe129c67e45718ae215dc25140e78362039c08e52138692029c04181a2a4230c8c5264a478cea291a904c45d07f5456627e920887170dbc1c591590945483e1b7838b07be128a906c3fd07b12c1658283fa9ec308c47b0520b807202ec89352099332084c03e8248988f00e4623520781fe10662c78418a40b04a451e52038352112423b4b5b89fa2d6a506c2bd14193e5e0d68f96a40303f485748899112037a3d3c7a7199e089c60e41098b36) (ReplayFast.packedGroup 6 0x9561b7837319b20ffc66b420986de0dcc63c83ff18ed060622f8808825b117c228880911fa416447d404f888a013c096816d0302074e29e887a83030bf424f802306e20dcc0c087f704c6406443f8209025211ac06d836f06e61f0c0d2874502aa1a940df86830806074c733420986760d04009884483a70dbc1b98c3904aa34120dfc73d08d60ffc20385ac83030dcc0c081bf0fee04540e983ff19b230945f684b921de011c1d241d386de074c3e141bf83020dbc0df83ff19ae380c70b803b0b563c0a0e9ccd704aa308a0c0c36f06e6384c1ff8e10825b013c52540a181120b4a027c49f004612342ae862307e215fc0c0826104c60b84165889106e60dc480c887f0baa0b448b0887b0f660bf4222836506de04b41ff840307a2074c12b8bfd1892340c659803500de19ec27a91070c0e1a6c08f91fd0f421c7c33c8063039e013c050820884af458443d83ff06de12e412b837b17ed095e6f081b10f861fdc12ac08921dd074e1b78371186a33dc6c18e65191a00cc10e80e10d9a3d5a096c37306e2406443f82fd025a361461b8cf9043a207a096c8910baa11141b988871eba074c3d08bff18961bec01a837708661c540968a1483a7123424d837321de074c604851d043e30f20e9c48d09360dcc877821d045614746c541819b2e06fc0c0913718bd06fe1b98d9a8187030c664417797ce3322061cd6f043a305a039c03b097205da005c88b001601cc6728e29097200ec0e940738df20dcc08a83f480171cc40df86f900420d9424a836f06e20dcc44b88cb001633ec6878d111a0e347406184b50db615ac147877f1efa32ac26486b515be13d465b400b86e6225c4658731037e1be4010849b06ca12541b78371001639a47378e711cee030c25b856b0efe3c9c12a8257051e0b447be82171aba361c2648746801712e401d837311961cc40df86f90042126c1b2849506de0dc40398e691cde39c473b80c30ad61dfc3c28f2704aa095c14782d11efa085c6ae800b1b0d01ce1b988cb06fa1c2c38a8f2700e5232e2a385411d1d01ce39881bf0df2008424d8365092a0dbc1b883731db23a2c7478e830186095412b828f05a23df410b8d611b22002e02680730015225e44b888b1b5d225e1f8873118da0dcc05c85c31bca1cc437c84951b9e37bc66a91cb0e163df4793828f04a91cc620681c70e61074e1b883731c5238d47188e3902ef074c0bb4731849a10341b883731a1e344444b8cef063e0c841388b770e6234741f88d16912f0dcc6888547111633940df86f9112e232c68e8277022a3132465c36f1a0e0dc46878cfb093e123424d836507e2188c626857f0b86346425584c319aa1c2c35a84ed0a3a346a44bc3731a220dc46878cfb091a126c68b889702ee44e41f991431a35222e37c8cc903e60e646f746db896a150436d8254855316441544833826a0bca3c0c27922811d1604e88788e7740bc4c3442d95f205f2206c833081a332437c802106e20dcc216845d07e61884217d071078510b624f848d06e610b41f9857f06e20dcc21788411bd910be80c8af9066510b617e86f9093e12341b98451085a15fc1fb80db022a10bc3fb889110fe220c33191a11e321d12217c49f00460dc4217827f04ce38747458e7704c6446416882e10e16222c6c8442f893e008c1b888d31c52098c88c82d105c21c2c38f8780885b114422282fd093e008c1b88373119639bc738842f0aba0fc4648842d04e609f470a88d71c5110b63fb889110fe220c216905a885f0dcc73883711cde167c37c8e7707ee14fc08a8e2904fe1fdc43f88830aae10bc01987c30e76221a465c6f9093e008c1b88373223243bc385871f11960fdc08a88db04c6098416882e123fa1e047ce82bf0025236e00d84951eda078446981e504fe3582469ce0704ea38f2465c6f9092a0fc446588d304ce09cc64285c3059632747be81e918a9234e37c849518f609f470385c30596386c7be81e91a85232e24f802306e2098c13082d105c20b2c3c0827d192e3d5c62e47819c623d5c6be440d9992127c00d848d092a103472691190e161c5439786c122821e0441988cb0afe234c1f88c8904e609f47068e211542170c6ab48d386e6395c1b88e55004639740bb88411c1a3b4c21d48cb86e6395c1b88e5523ea11744698e5c90670dcc22f92388f03398472691410df209fc3c78e21022a3222206ccc911961e04206845d050a09e437c883307e2045471e4833850609e400d848d092a2ddc5258c8516562a842e18c5503d23272206c45d0fee0dbc1b8837311220c4418e886f00264064422887f068220cc44188db21de39a42068e7091b7198c766483381361f0a206c36f06e603d4206841710f51e0640f88cb1992127c2468021093612541b882790506236c88c870b0e3e1fbc3c08309062a47d40098833042a20dc2248e871eae363a46dc6f91c52045464848d785960982465ccc90df20dc446b88cb1cde446438a86c1228209e41418e31022a325a46bc6f906e639c488c87150d82450413c82831c6a045464c48cb9992117c90e88cb11a7109c41948cf81de05e2465c6f91cea446438a86c1228209e41418e39022a326a459c0130429225e1b883731a1e109c688488b8e3e3d5a43ac3f70c460fd2426c3f107851be61b7839b17ca33246e7802f003612540f881e71b5e))) (q (q (ReplayFast.packedGroup 6 0x117448c81550eb60fc444185631cb60ffc7284155883e0c8c4414147809e14f447e845d08a2240c062c8fb01420c8c43d40a1920606a42cf837301420fdc06d87a303a5028624f8a7c813f004c42c404f8a7a11141b88373013e013c47e88fb0352406422988b71206175c5e4866306221bdc37880db0f32292c2ae8602809f027c00d836f06e60b4c0278257014203141ff8bfd050a0a0c61d83f117ed03165ff8285050630fc1f88bf88143008424d837301420ffc5ff8c3721de0c6410d8013042a3022050c02109360dbc61a8bfd21de086c18c88b3180d013e1b7837106e6013c0a580a1018a051c8c08e6d07fe39920a3c36f06e20dcc68183ff1a1903161b88373018a0ffc6868c95050a0fc474240c586de0dc46818c93050a0fc473f40a18296127c011836f06e20dcc06283ff028e0fc41048c49191a089c25c90e9062a09e4130826302fa0284640414787fe0dbc0a38cf71cd60a1411380331915051e037849f00460dbc01a83770e161c543888eb90d821db41d3847b0902051c1d28d0b044e43a43c083151c5a0984163817c828f3b641918566818b0dbc1b9815507e203147408d051cce0a148c040c580de052c0a381a908d60dcc2028407018a198c191832506a200d487783771a2a1c2c76c8eb9227d0d46037837319f22e6473980330be605fc2ab86b909023ae41e283a8818b0dcc0628cf91ce60a1401984b7219a05fa062c06f08d60d941b9803506ee1c2c3888eb90eda0e9c1d1847b0902120c1c183c70ace19e45dd80c482ab052c24f802306e20dcc1048c8f1896089c877831504f20984131817d1906028680c82c91215013e1b78373009e01bc050803506ee1c2c3888eb90e5e1db41d38f7908f6120427884f302aa0ef472c4155835211ac22283ff08020f6c5c180bd0182055464386a507e21d6472886630acd02861b7837301410b4e22889048143392c1ff8e48813f027c05088ec816b117448c40a1803604a404f80b5088a0b4c3e78671014220b2169c31510f1095e1b7837318620ffc61941e394560d4a05ac17d06ba23d204fc53d0036111422e809f016a004c0be81e306ba24020f1c257013a0d740d4812910ca246c91e8921068214a42ea81e3080628f212bc35d0fc5095618e8671035204a4627847701b61d34525877d0aba159205ac0b51485055e3419050816b0c7418a8890813f04a41b2836f122a23f43da89190baa04b419d81a7063a013c12a86ad0df637dc0aa815708660f1c01880bd19da392404f870b016909563828bbe83c711a40c386b30eba1cfc60a412d86ba05f2027c36f06e20dcc72783ff1ca5006e29e849f091a04b42cf801b1496188c2bf401b825a05b400d8809083e203a00dc04f00460fc4096849f00361254169834b0026095c0f1826106a2045412a8cdf0c02351212ac49f009e008c130801b092a0d2c00981e3025a158c2d682550c0f34ac300c1e717b916b622e890286a3127c011826106de0dcc1a885ab1a7e38046108e031c0a334c02684c9016a0ffc7da4351893e008c1308e0b074a0adc44e425780460fc424f82c70f7a098c7b1825705c245dc4818563058633ac6c0821d185d0b4e0b680db05fa11140be82c10cd6069c1a887010e0a1b8c35686010d9a1b9c20f86db07a2243a096c2fd088a0dc41b9812d05620b4c06d816d0b5a05f430382cb102a1bb438286ad1f321b3445f901912151bb638489148c0f05b42d6817d01b60ac417e84450c0e20240d386e71e2e1bfc1a646e786e20dcc7cc86cd116e406447d460782fa0bf4222837106e6181c57387fb034e0d3438286ad1f321b3444990191141181e0be82fd088a1bb437286ad0dfa1c2436d86070d9a2064332834e8db70bf42228453101e2414366c1a7025205522d6c49f003612541a582c7059a004c0f08eab115621940e88d2a85a704b4158849f091a292c311857f05a63db42d682cd0c0f0bf40be83d111f6228457386e50dfa1c2448245ad809e04b4525855d0c46127c246857f05a63db415882fd059a05f430386cd120616b457346cd888a3cc42b2879f1e662b9c47e4607915e3cc445245ad888a1b9c372877d0dfa1c2448c85658baa199430143d186e20dcc80c845506650b4e525849f091a188c2bf802311ad04b602782fd093e008c1b8837308be04b413082632032095c4808ba30b220b4c6f081b506710b4e47d88090252036c1f885c90cba486447e4257893e008c13182e105a20dbc1e883f104ae159416985ad0c0e081c613827d17ed181e1b78371192609f471545ad9aee09f462c42d386de389413e8c8c84af0dcc1ff825705a60dc41b9827d17f2323c64a820718b50f4624f802304c60b84168837106e60f442d683ff1d0a30fc68a8d8d040e39ca2d6c36f06e239fc61d8e6b1a16081c6c443d186de0dc41e88565096e09fc7158c271aee38940378e8d043a13d4881870a8acb0dbc66143d186e60ffc12b827f05a733e45ff8cb50cf60ef4689425786e20dcc7178ce3185235ec713820780de087427a82070d964462096c04f06de0dcc09682d304aa0fc41d2827f04ad0e961b783731c320ffc70b412d88ba013c480812d07e23db444e836f06e6240c57c817d0566382c7008c211c0638142b2899f1d1904b652586231206157409642d386de0dcc104825504fa095e70183ff1c09) (ReplayFast.packedGroup 6 0x211c2c0858f05fa215c42191a101ee419a1d4c01b10b6198c22481a90eae11da00dc14100350e8e27083a2874f096417d43a5801615e432591e315fd0e8e0d7852500250e0e195817486e712e42558ccc86e334c46e981e919810d4601c835086df37ec1b2cd3b03d2333a1b1c039017a0d467a4837c86233a6c6e442dd8fea2204224887c845f09d42ab41a78a6231ba04fc3111449008e0d481a7034a253200dc1c5038617b417d40138cde4232005c0130b3e006c005809f093e008c6d788d71b3905f61669236813f006c445404f813a3eec8bd4021a0462f5a009c021009e245400d83730df210343f18063002619c411783511029004e010801b081a002c027849f0046004c0be81b505ba02e413181c719b5008600d802106c614f437c87d300c606b47cb87510eae1a4c38380b320be026c04f4363804214f447e435181de11841fa40218042006c48986f907324272010c01b0df2013c8fa849f00420dc41b9845d07ea0fcc0778111204a04542ae83c31e9618541af817d053248d46f6844910fd0b7624f802309360ca47968f75058e098214cc1af0d9d0606193883282b335a465e821f1b69013e0ac849f091a15fc490804f0301095e0d68d22809f0d2c02741819122006c1b9817d05821be420683f703020c4c07783391c41074e8d38dfe82b3123424f857f06e605640e983230642402c3f741d38042126c0e98013042a05f417e849f0046207c187832510de1fdc09a908305e6190413082c715e1074e18b831b103d06061b9811507ed05660ac804f8042126c0098215091a14740274159893e12342bf815908a2462a0acc49f091a15fc1b98159088a0fe4420415980363e1448a8883120a056416085630aca44d4807415986de0dcc2c18585170d02861d08678809f006c0bb840c803714f405089130142006c0ac82991232220c0278257101e0d44235849f00460dc41b981810cc2074c80c843b1176098c2e88f6d114a162437941d38142006c0ac8299123219840c08257101e220c191837307e61574027835108d6210448281290baa3d743d087990df630543ac41598142220c1a881590b06028400d837307e615741618913247a060427089d90b65056648a80a186a2095c00d849f091a0dcc20f80a1102a0fcc1fa80db017215fc919890b02b20bf40e94159a3423c5c37f8159057e1bb20acc6a91e6605f40da801310ca127c0118f9d028e22ac07e82c7054e3d8c7ba4147856a45f2050c2570036127c011837106e602841f983f50532157406d87f71032051c0ac801302fa1fcc7ce82cd23fa1fec13082b503a2354469f8d4b1a9a35240398ca682b30dc41b981af22ae0afc3808f310dc6202c1469019049a1ffc7b6824f0ff5051e17e81468143056417e80a106ba05f418a8299112105660ac801b06e60fcc2ae83f501b60b74224812915463c5c3a6829903523cdc48f42dd889206a433191488533006c912415985320564338842c8533006c8c541598af215741a8801b06e20dcc1fa80db02b2406421e843b06c644ac09285d1089a3db444888c3115e093c07b858905ba0ad414c86f482b306a400d8371121e21fc0ac90470c110d8e06d855d06e20dcc80c843d087644ac09285d11eda2a8c35286ad0de21e8430188911186418c457435184ae006c1b8837310120fcc1fa855d01b621ec47e81a906a215e4481844d0cc60c8c8a488fb203222dc89586f71eda093c44e435184ae202447e81a906e6006c1fa887b01b60fcc24f848d120215fc334923311f604a42248c4f063e20ba169c5251fb1095e91d801b877e006a104c2cb174505560d88171025b064c08e40c58e6e0dda05ac6652149028617e831d0259006e104815500361f6c47680b5018a02740c0849f091a126c24a904b106d013e19d83410026217a00dc04f00360934222836f0736018c05081ad1f421d443ab86930e0e02cc04e809b10aa117422f86a700250826027846b00360934489841f1236117422f84511eda247c4098909115204a419f80f703522edc3ef88f11e761d2a0aac15504120ef424f848d0042126c24a8837042a3a9a12ac66f0a6d08260aa804f0fb6004c337833b11da060426e846b06e20dcc0d590c5013a14dc15883990ef21dbc3958b5f0d423d4c20284071d7a1a0c2e88431088624120c0c52511d9055626e804f0036093422280a1155e055422f880682ab111488b815508a223a20aac527088a117447c885504aa004a050c41f08d61f8c7b6845d08be11443e287e70f721f5c19f85890baa1f3c33685250141013e29e804e818b117c40740a18eba1d4c901404f893e123402782fd08ba031448080a1101205b41b140c591fa006c027845d15f205f40d7890305fa09341b9887b07a223ec062855d04d609dc1fb90b902da1c1440486ad2341031647d89031e623db4159889c809f16b42f8804f1202117c4048451018a23f2050c45111fa028447d404f88be202400d844506ba05f42d6824d10f6013c7b6889c809f199418e837106e6093c15988b70f36406438286ff11f61ab43be85d50d9a09dc301401b8a7a013c0c0804f0036117c22e88188037013c00d815508be203c0a3841f10290556222845f101e107c40a835d148605f20a3c35d02fa0c5c3fb404f809e051c00d815483a70c5481b817c82ab107c2cf836f06e6)) (q (ReplayFast.packedGroup 6 0x14741da8c1918161104196824f05b906f6027834d0fb203dc46a8303091e12740e18ea7011214740bec32d101903de07b834d009e23ac0e1817d21661f6428f8911035647ec23a8fd882fb013c41a40f7809e0d3417e83f911720f1c46a83011069013e07b817d037a0a4c02784dd08f203dc3e488c70d162362027c1c117b203dc0be81bd052607040318d5f1ebe1f2446381ad009e19b446c429383820a4c1cc82cd1abe353a149cbe5199207040f38d34837b0d3417e830302fa03dc0de8671232e1d5c38381c503823bfc15882bf05520a4a0dec34d05fa0fe407b84670f92231c45881ad013a0cf446c866d0f2614943a587511fae1c9c3498775244206f2201c4e10a6d05f607b81c10dbe472a07bc0f702fa0f1e1a682fd06050cee19d83c7104a0c7c3fe43c7860e0c243f5433b903a21b418687f4860707040e190b3048619144e240f782fa03dc1a682fd07f2100a16ac1c503823e42149c2b910d103de1a6817d05fa0fe407b87c90f8e0c043dd40f7869a05f40e081c301ee0b5414984dd07320c0c86281b104860ac47e342d588620d32149c66d03821354679848c81ef19b41a682fd07f2231c458847b01ee0dfc1ca8b5f0e5a1c9c34b876f14464794043850b052503de29281ad0cda03dc46e8fe7104503de19e809d035a119c00c81c1092e47f42318895119a03dc2c48ba700c6144c347868305aa1d620bec46703820cec22181ad02fa231c04e88d90cda149423d83c700c60e54411851311ba1a3c34991fd08c61c9c3a88895119a1a847d0833f01ee16241ce84450d061d6439181250ba21104468447b91b21494336809d035a119c0e084dd0dbe0e4c1e88aaf0a6e47f404384450ede225419f8463119a03dc341812502923fec400446381fe3ca21e3c1c117b10a4e46385250cda02740d68019003e127424b8ba7073603fc1bf8f13171a138422288dd0786163c83783b082fb05f41a68839038a42cc149865120d6229c44281c7078d05f60be84430cda06b4231882b090607046798823059a20f2231c34d0382070c85982430c8a0634786417d891e12741a6817d0a3a110c33681ad038a007c0e081c300223a9c0438097077e0edc0c090b30486194428f864d013241ac77886050162144434788c1121a22b48b7888e87a319b42928f87144505f61a681c1092e070c0be83d1036641ec231832d09bd0f460be801f03860044435417d888619b41a681ad0a160f041de83b507a205f4402901708f6112404c88e70d3a178421d865107ba239420f88f3093f0b34853417d8cda119c1a681c50382070c0c0832d08b622d47208e9f11ce0cf434e90390bb6147c44c888d0b0a05f4479447b8cda0d340e081c3202e1e94224851f11ce092c2f0819522a10f46285809d0a4a47943d287790d2a1cac2898b5f00c60dfc1cd86df02fa0d741668efb065211ec3fc83d10ff9110e3ee87bb091e12740e1849f1a120cec3e487bb093e110c206866d069a1f34292850b0a6a1de43a983b503820cb430887b724061f547d69150893f0cec3e487bb003e070c00880970782127c8d144df8c5e48dc3268f0904961c740ca811502e9127e19687e50f82071c66785110fb9072626e8536837b02cc0e281c1038614945af91e50d42072429b836909ba129c26f81ef194232940de85430a8a1d6219dc671035e0d340e081c32166090c328851f0c9a02640ca819b20d641f438287030d2a1dd419d80b300c613c447788a70572127a278c1c10a6e13745ec433b869a42cc0e181c10486065404c864d0a3e1f343ee81af06761f943dd85111fb10cee0e281c305f61f1c19d866d20fa1c1437e87030e561dd41e48537073a13c48a887d489e3137423385db0eb216042d191d50fc110c617e83f90861127e338833b0e123e9c38284450e560f2c1e4837f073a106c22088ff120e162407b8722852707140e081c32166090c326918711790a4616c829105263bca24dd049065d12562c082ae891b02748524483859a1b7a23dc7f50f82220443b8089141111ae6a98e4303d233a2181c2fd07f20c0c4138801061a22c2181c46b0fd60c0c412446b86020c643fe443d904e238418788b0886320ac18088b4880720e446c830111790fe60e281c305e60bd40ca864d0d390ea60d582d2869b218442183f908060ea44258431069a1c0c3ba843d0a162144292919c88d3006c198443d903610f4221c1c31d4d10f642e83a910961efc201843110860fe41a687050d2a021c511885088630ea442581af10b9054e1398152885b070c20683c1234510360e190528807206c1d4884b0626210a200c44d1b850fe61d4884b03820b04159886323fa211a1edc1c11a5d0ea60e281c10752486c42343d1849e0f421d4c3a910920714421824f1036071c65d43d1838a0ad40e38cd2878f093c65d43c5822a1c721d4c1c5038606043f884a1091e210c1d48f9305e60bd443381890c820c8c1af83c5078e0f44166857e87a3071463f8cf4878f219c1e287f110860c8c250848f038204541ae857f1ab633d40f38bf0878b210c2b182cd10c50ea6421885d0652219c0e281c303021fc400d885b078e15742b18863059a0f141d443c78652219c33181c5038606043f881a90036216c2ea844b10360bf4094904301121efa1e2c6ef1f2a07140e081c30cee1f2c15485c905ea) (ReplayFast.packedGroup 6 0x1eaa22dc5790c4d0b7e78b91e685ab03dc027832b08b61f1c3dd82df0fa904260e081c50212233416a841f0596237211bc7dd0b0a204402788ef0a5211b448880f7068208dc48e86630bba23641938839117a175c0ff80a50dae1b543a9872b0c7e45ec54a901f0b021014483837f210e23fa2eec91111de08dc48e866301ee0bf40278a431d22111c0438303120d08de07b82fd009e0cb419588d9117a20e483e81ff046d161602787dd0136244447780f705fa177448e85e511b219c42c288388bcb03dc0278329107222f4044921e8bbb41e4044883882a72fec0a98c0a8bb728cc3e345d1946622e22d6c34f0235168e25d851c81d70f9407583f48b27139c27281d08b1717842bc867307b61ddc1f98c7d0a320f8c0e84585811240422b8c4df02e51596042850704290e0e09a8382886f0bec0d1823b086d0bce22a813705e515561ee906f08a645c2268c1ad1f790f9e20a8bab0b26098203dc4cf038201ea099c4d10265039e1f3855101b1002e00580e68a8b002c90a4543801615c229ec00b20ad14c6005915e89e7002c2f244f1801647ca09dc00b0275137e005897c89ab002c8f144a38016162a250c00b235912760058b7a892f002c858449580163ee2241c00b20e511ee0058efc88eb002c7b3446980163a72221c00b1edd10f600587ac885b002c797436f80161772064c00b019104160058104869f002c7594025801600920e8c00b094501ee00585b90a0a457a00cc01903822f6471d807b022a0d3a03dc1c117b238ec08a8c50803307048e5836f0032013c0e2842d03a210f401b81e91b4237f403d84b70dba1c4c1be8dd2887b07146668cbb164a3342216c04f038a07040e18ca31a7234ac6938d3d006e150405d90eb0b4e08bc3bf81ff1db90dbe06d8019038a10b45ba81e90303474c65d401983822f6471d80f703860604310811506de2bac5748cb1199e310c277810f022e013c11880f70032070c008843d1d4e3fac8aa443d8be20704888837086df070471d8bd9022a03dc0c08621038a0dbc259843d08d234ac2218c5088d3070471d8bd9022a07140f4834f1b42110e01b90ec887b07040e191a5043e07a4693434f988607a46384181891e128407b857f038206045ec82b10aba013c1658af9022a0d3c0e88869115a22544518f3108d2227a1a7c0f705fa07140e081c31a4e34ac6518d3918a202ec01b84ad04e60384439888f0d361a7c3328f270d7a0d3c5c881cd0dfe087c8904431806e08be2a0822e885b07140e0842d195e09cc6a2442d838a07041448ff885a7122c16943a3858a0e8a12ac52704a910361a5873a87f306d45e043db8bc2426a1e3c1af1e01080e32c8202874f04e41d343c595122ba21a6c5e122a105fe019817e867b12e45b343058356467a17ac67123650b7603c906885b3002c118804f1f3d0b5e0d48c4e85a7124c5094291856e453a145c2b11d51080e2808ee084030bfc8cc40218042328c65e81eb17a50606250848f0b8615fa07bc18101ee3b3c16e8305040608040278341038a07040e187bb1072209c04d8527035619bc3428d6b1a5e2ce437e82d705b21a0c148875901ea1254410420384020b7402781c30aa9080616e81c5038603dc7c9804f0f8e209445e82f5116232fc8d1840d1ad606ac28583bb040608041698db9051636f219dcc0504362fea16ec18101ee3b3c16e42f581ee3b3c0c042dd85ba07140e180f71f260bd4436831310490bd616e830105fe207216ec1c5038603dc7c988b110e60c1c4134235810e02c2119d07d1e3e08e20c0c181038a070c07b8f93009e070416e88250fd620d409381a906760c1469782d9046a08cc19e882105ea40dc413433d849e207219dc1c5038603dc7c9833a85eb119c0278341038a0704338907d0e0a1bf40c382f50eb10b760e281c301ee3e4c19d842c830307140e180f71f260cec0c042a98a4e19b47a186d30a6906060e18d6a81ef03dc1e0818105b903de07b840d05b903de15482dd01ee07140e1831b064a10f4419880085530b7407b81c503862384154830106322304419881685530b7402781c307b6074445682a90aaa2302182c1c51b290c0e09b84551ff50b7616e80f7104e20fc41288350cca0c1423381af20fa1c1437e804f068207140e081c31a5e35ac6ca81d1046a08cc16b8821216e061c17ac58123050bce0d880ef02e90b7616e82a9115a07140e182f3026a205c02781d101ee23840e08d2f062a223a16ec1c503860bcc09a80f705ba0bd440083170fe90bd607b82dd063a209a16ec04f05ea074416e42f58552208216ec1c1195207146a082a901ee0b7415a827504e6351c6ad8c53059e170c1e242dd838232a48778d54855307140e081c305ea0bcc32591468303070c8d140f781ee013c247849d0382070c28e91a3107e1eec41c8663035a40d47d08bb7213e11143f5883103663da409b848302ea04545ec40f7922e03dc44081c503860c2c19188b90302203207bc0f7106906f60f38be081ef245c488848f093a144428e8dc6809f013c1a680f711aa24440e2801f0382070c00890b304860c0c328864d032a41ac17d88a3117206f41e08835012e0cb448b88810a224152149c24f1b3d06f602781c5038607041a68243032a42cc32682fb1172194483588a301ee2354181848f093a20d475381bd077a))))) (q (q (q (ReplayFast.packedGroup 6 0xec42a8801516210aa68978b29038213ec1d78bc5043e43bc13381f116d62a640658055007e009214acb9f15fa11141f983f5052a2ebc154912b0aa218940e88b2909fa0b845e28b8b04521e020d0c44507ea0fcc227800303320ddc0ce8653071e0aac89580cb0322048426781c10cae068402a803f004a077c10586308a5306740c88120871f11141fa83f3089e000c1bb8ea11f960e3c57d8af515da2a14539802f22490e3e1c781f1152d0e3e1c781f115250e3e88c870b0e5e29cc0f88a8c86ef06640ce8653055a2c545718b0f1d424464585870b0e5e29ca001c00306ee1204294437783ca2bf2001c44507e60fd438b870b00062e7c88c8afc80071c5c385871b0d020664329819d039e0ab4750837f0a920e3c5b18b6906ea0ddc23e800307b1152638d868114e614a60f28afa889f066459a425787fe120487c90ce84a712f4294419984ae06640e78005047312f42e18f8c8333095c22283fb047211c47cd899b09163e3429d8199089e2bac2cf839904a60d065ac8ed9167d066622283fb01de113c12b84711f3611141fd899b0472122c1f9911d0c9e191c23783c11f1a066431382cd06660d0451f8a39089225fa227c44507e644742274529888a122c11c4341888a0d043b44527a2660ec228bc4912009101e01c888884af095c203450d961a079c54844c38732046a240c3ff1ddd095e1cc8256806700cc2ab444f96b22bac13a8b30886726fc4e08447138d095e5848aeb03ce2a2a024c46f08e20124765825715b106167bc8009030910ae5cb912f1641102629f854108122bea214c47108de2dbc7658bb8881f15b4240873288134474576440796120f9c5a9432d865a2cc21f3c1e915d50f4e033802487432d141ff8b40871f2da41ff8b64868317dc2fd8b8e865b3b2c5a242d58a921d7a154c3ef175e109c5da429595fa2e7c5b58bb500e62eba12bcbbd05122bea024c04915c22b1c13a8ad0809301245b98273160508e61fd872507e508de22e85791f1508ce23a853c83ff162420741b78a32146c25141878102045c72f410387ce040c20b417d897a170c59541538e061dd43308527046614da0a4c08920ed04b65fd8c0b04ea307a093cdd704ea365a084cdb7197a09d46c940f583623fec077812c814b06b405840718cda14da014cbd320ca2f7200cc2751acd004607b82fd009e08dc2938011014a026c00d81530031006e0d6809b0cda149c39687270db21a5c3b78f06803308dc00d80a5024e00440d6804f0cda119c2938fe316be04240a480191fa2466c214842b030d006602781ff073e0e841b5809b036e00647d084d116c22abc3a58029008e129c261873d0a2e3b9c3b285d900e20f4c2194019885210ac0d6804f013619b400c9035221900661bf866d08ce013c2938341038a070400c85371d7a1de43b78581080a387c78e80f502fa08e20ffc3a1035a026c33685271e86408436b8f1d0ea61a543b79203016642ec29b8029094e18aa0a4c39d002202940d682370cda119c02782570d9211dc2228429085605240438fef030f0dfc0278527068207140e08eb70a6a22343bc8581080a387c07a817d852a0abc20d889a829300641e84109814a08dc00d80110212013c293866d0a51049e07b804f11ee231c19683291056201462288b4821306b4027809b01ee1a54058810911ee231c196882b01122012084c1ad01361a5405880b30cda1d4c23b879308ce0d047f18b5f00de042420381870292113c3a18eb91ef2189415441098136149c084876f1e3a3d0c11c86250e323bba084c527217614dc7bc871921a5029600d8237002219b407b804f0f9a1f9408487c9065a0ca43db87bb0f8e06a409381ff014a1b5c3a9872b1c3e4434901901f01ea101c3ea837f0fa204961ee84168213006c3f287cd0022013c11b852701ee0bf4521907d035e3f6438286fd0e061cac78e8775071e029412a839d094e0b543db840908921f1c31281ff1d721d8a00dc237002219b4233804f0a4e03dc17e834100361f340848a4308f241f40d78fd9088e17d438286fd0faa1d643958581203e0dfc20290870fa1042602787c9024a1edc5db87510eea1eac3dd401b846e0044336804f0a4e06b40be850d0a6a466c3b78f1d0036013c46381090b1a2252286c50d009e06b43369035176d1436288804f0a4e026c336882b0a1a14a67fb801989ba0062286c50d0a2206b43a986950e56427c05980b100523f8c03785be8467149c0d6809b0e0a1bf434a8f1d206505f602782370a4e004404d80f705fa054e83e82330e0a1c0c34a87750e8207bc12a4011809e08dc29380f705fa1f640a9801111aa245c8ef8511106900460a98011046e03dc0278917101a0c9c2e8883482a7004407b817d0fb208dc027809b0a4e03dc17e81c311aa477c85a850b010e3a9c41a412581ee013c19385db0f7500463ec823700220694027809b024a02c43478f1d1e86013c41a81ff117104960448834803f31d462f82751885006e57c86df0031004641a8237003610240d2804f013603dc17e8089207642d43488f17122e007c0a28011012e03dc17e81c503860ca4824812502a621ca204c14501ee0bf4027801f038600443f28329012e1eec3e484091d2d006e11b801b009e149c294809b209620d2294c66101ee0bf402787d50f76175422585110d8a) (q (ReplayFast.packedGroup 6 0x10da03dc00300f504ce0018132830f000c0c344098006430a1f3c00324250f6600184f687af000c86f400b8006002a108c00304210f56001904e875f000c20e43a180062dc21c7c00322090e260018552870b000c2a54377800647ba1b6c0031dad0d060018ba88447000c111432d8006421216dc00308f5034600180d085af000c221429780063ce2120c0030481056e001815a84ef000c7bd41bf80063caa0d1c0030859067600185b88323000c76240c980060322070c0031d85031e00180c68143000c32d40498006068a022cb7917dd010e0d88b7d023900b625185c8800b000c0e0860b0c2a14647bd81d080070124016839916a6010c5da80031ea200140f48afc8007000c5a58045077e2af2021c04900062d2c1f68adb0086000c5a583eb223a2f1c0be8b6a809300b41cc800316960efc07080a107fe000c5a58049159a01141f68ab88093010c07080a107fe06745a9804919aa1c443b68191037e2c0c2d382d6837f010c66a87150d8201247728b590086038466a87110eda02841ff8003169643ac1de8428833b2d4c0018b4b07d600140f48afa8323000c5a58ab907d6447456290eb155903860c8802d072a2d4c58f81e915ed028605080e083230e6401640bf80aa4002050c04908e228bc4a180a11461010e5cf8043005a191c32980bf0732171a05fc02d073202fa070c04908e2289a05fc043174a012486b8b52814300b40318003013a1342026c4c90d69010e0018b4b033a064413b8af5052e00b45cf811515aa2bd4024800316960fac5cd80bd150e1a6c39780370372013455981bf172e0db42388397172a0ffc1eb8a2700860282026c00316960fac5cd83f115aa02f401882db06da01240ce8191023a038434d8af50e5e06e433c82970087010c5cf800316960fac5cd802d072e2e54539804d017d0b6e037806d085500b6545802d03e22baa16bc409235506fe00183b9169500b65a48a8b005a000c5a5819d032229c408d415782524862016c529033a1b440ab82db05fa11c4024802d0172067436881910236036c2d28f9b037e000c5a583ed074106fe024800308e211bc5168a2f12ea04a416b4157809211c40c880030c8e055c51787a906c2286a0abc0490a5200b451a80b9083e25e40948a2908e2169c2ae8aeb000616842d2864f0c8e11940ab8629147e17541968f9b147625142928fd3013a069475e876f037e2a02196c50d0bf2113a16dcb0903ce2baa0abc003077a2d2a060c48b09d100b62cf80c10b860b6c016815685b701245818409235e2bd2060c6470ca6171c0018b4b07d62d4c02480c115ea2bec1d784ab0e91055e238846f16b2055c2a0853f06590a3620f80b884ef0fc408e417d896a09da0abc049068103060fa8b52817f2d8c5698b0e80930f9c1c2804902fa11fc0608b0315f62bd454284b5005e0df438587150e221c5c39786890e72120405f40c1967e06740c8811b01b605f40ab82fd071e0ddc01d84b906fa1c2c38887170e7203045de828d153e0ffc16d8f650dc2011c21086690f160e2426385b2818306740c8811b097200ec1be87110e72055c0018b4b02da036c0e380c11eca2d12060c55f0b4a2d1438887390e161cbc0ab82fd08e20ffc1ec83d50842030490c896488ff0e145758a8b03ce2c7a227ca9d03ce2c621f3c38515fa0f9c56d8b9f153200b41c78b6b02ae113c23790990e161c7c0f381f5038e2c5c5a9829d15a641847558ebb002a0b8424c823116520ec43ca8bae870b113c08a8acd02fa0e121f3c17d178e0a2457e438581b601241fb417d82ae113c0018b4b0c4615b40be83e682af055c1c283e796a60f9c0024385870a11fc57e4385870a055c0018b4b089e1614579817d0c3e13ec1cb80490b1200dc1418b89170a2e0424084b91005162657d8af716022bd424084b10072200a1c2c44f09f61614579838516362b8a2c2c15700062d2c1f884fb072e113c024838f158e2b6c56b8ad915a22b5401d84b906fa1c2c38b8481070a2b2227dc15700062d2c0ce819107e2046a23fc15700062d2c1f88b8b05062b6a0abc15716b10e1602a8ad282af2cec1428aea817f29ec29f800308ca11fc27d80471eca0f641c2842100ca169405f80c1013a06b40ab404980062d2c1e683eb07da01222b6c38f1661155e33d82d1065d152600e8216889f0ddc59a43af80062d2c1f88acc871f0e3c1398aea871f2b345758275000629c45a54377856206740c8811d071e0ac432381911e1a0ddc17e83af089e0ac415f82c30ca6191c2e480ef00c6036c237899314ae298c53481a923421aac3498513129d0dde32982b10c8e000c5a583af0b920ddc1f682c3057e0674238819106be291452d82ad039e13ec13f8279172513ee57d83ff08fd113e1588528875f0ebc5818281158d0ebe13e827f15c10e3e00183f116950dde5e3827f15f90aa62e781e0852b287450f84471449000e0018b5315d607cc227427784ee3ec2129c0bb04d203820ccc21f2229000e1c98b41033206740c880030239068601c912680072d2400187250a760fbc88e844f03422d642d584b506ea1c443b6856b04d609fc57641a18006194c0cc864707de172488e844f16c62e9413590d08007113c1298199088a0674329846f07ea0fcc00181a115fa2c5c5cf81c1099e446438587151d721b0414a82a903a2) (ReplayFast.packedGroup 6 0x9840bd84188c77126439d4193853e0b8c024418b8c2a182c31d41698326062a0b0c16902c201223c2cc571886087c63946c58d8a34ea3c0c2832281059e0b3815f00911dfe286828b0171142632885088ed3121c7d7472184c645e41d04287850e310a067c0cf0e411d963258b7e8ec71d0c29843d9897e0f64305851c8ebf29242a886c981a6033c364825e8a1b143465e8c61051236da3adcfe91be91b7614186dc83af13140eb47339d4e0b8435446dd84e63652016c4e5005916e633a86dc8a0713fc28140358e6600e401a8bf48a1b1434621827f18e90a1e1438cd0863b0c74666422f845e34aa07bc1a30b7203da355c6ab197d1d1e192831914491d166628d9904ea378a3a1c5050a02176a29cc1e918a209cc695431d98e20a246fe41818dd20c7400fc181003d0ebe29c83ae8c770d1c31d46f980761be218ec31d21de0df466890c119751d062b28ea68183124c060443b87c610ea332c6730cc900ce0198bfb19a246f46604033a1de30440198dd68e7f34dc6fa81e919951cee245851c8b5339d48778d1685170a2c2d48db30b4e36da39bccd11aea307c8e38dd68e6730440188c648e37306c66682271b891be601a8bfa8db3332460b82271b811b4e6388ccd04e636820c5c18b02e10176878805c89ef070c27b40058a3600122a2c0110a89115622a9174863f0c7c36c445586261b4a0ccc4b3033103ae22a80ea8a7b42cc29e45e9806a3ff2169c49905a5156638d8b3288df156437c44658bd211ba053c0a708c909de0e7827683c706940f147318cce3f4a076c1b101d91c9637089e48d2f33046ea822b182119ee6218c7304562fd2327cc65198209cc6cb458d80fa02041b644319be2373c6b7867b182d0c766eb8d97198210c463242ab8b1a193c18b831d12f10416155916902090a9e34b81c1054d1c8e37189730586264a327ca1f0646263a2c6c9a314d60c5451f45438c9e29aa242c58d0a8612122e4c5430b911c8606980488e372c1c0f28ae88e3337f466881e91a791c2632f85630b65027e04f8a108403080490840d187ea03445b6446388c603fc1cb812087c30f8405046df938e1b7c4dc46fd93a226da0c0c0db03011b6636c916313cd06f60de8d2e8ccb128c332860b01411bee16186e313c91be6172825e8deb110c0ef46f3988607a4628447f88fe0742377ccbf21de36e2376ccbd21de36a2373c3391b4d1b8e15f82c501711b864b6831d140d1b7e18e895a8dbb178405046d9862e0c544b7449b89360ce20f5cb070db207ac0f28a828db746e44f282b9139d1b665838a8f03ce2bba36bc1cf03ba09de5838276851b270414689bc8dab0c7c4b9831b12fd0c3618689728da70c0418c89708d9f09845d94045808a42521d7c3af23d60742039cda91b5636c46c98dad00e632f2366cc0317f5049e0938cc08d930d1402446b7948a1ada10ecc11198208746b646c5a006328a063c34f004a031c08e42138a0a084a35ccaa716aa08ac57446b781720b1450646b39d2a37522ceccbf1b8a07d45f044cd899a1672355cc630512372210dcb1d04362ba218fc313063e0c844ca433ba0a60cec113822119611a9e87286a68d531e9c65f8c0f0456371a353cb1d21022a9a255c4ab094e3752112cd691b6a0894606469d8072310a34dc4b323691a5e2ca82aa8d23165480a419b8336063408e468b81023e8a2f3c5eb0bce164a344c17b07ed1a161a08f088d0712d425c90fd1a491a0632886450b9119c62f382fa8a13192c28445bf8b7e0842332c4a30b8d196e226898c8cb30f6428e45098a1216522f6c5ed2115195e25f84890a39108633b84208ca7146c28c85948c9f287c2b18a688c9303fc856838f0905191e22181da8c7f0a8405046138c960b9415746018c26180231dc595014118ae13b81e0820705ec08143e187c2165c0e846298932085a312c3bd07f518762f581d08c1319cc1ed46018c3a02822ccc16f1d8d16562cc859503a117ee118804f0692082c173834f009117de30780a08beb04ec22045f38462013c296852b0a6233721eac6730462013c2dd83d50a85140e28180a08bcb15f40e845dd877e0fea2edc5bb0b8202822c4c231009e08ec10585888bb313f40e841638462013c1a484fd047a058a2ebc2e7065d17461738081133116fe17380488b73184430d80a08b4b117c0ba45a180ee025a16dc4d71825058e2c6851c82b706540c6817480bb01e4812807902b6058c02e82da88f7032c23d458d8946068a2c4c34f07ad0e2e1c58f9a8b0b045c087838e8adb045c08780488aa741fc0c3c07d030d152e26f80488993032c012418189920602294c36f0c4d143613e828119a113ee1a78ee289ef0964107802489e733447518dfe887713cc21d44ed8176366a264c28923fd131e8488db4890b195432485c8805b14c40164481810601fc1b6447f9e0a0ec223dc22304c1109e28183b0828717840a1418599a233146678ca31996331c0dd818486d7091c7fa8eca830b12bc276836b084e14fc35b84850e421a040c2413d85060a1463a4139827a04e40124471868e03f4024446f87ba4612232c20b027a40c4318444f85c2091a221c05d00b2012221bc0d70ab628da080d0a102020fa2216c4b90c7510ae0408048885333446fe81f517d510862c785cc883b02740d686930eea411403840038006))) (q (q (ReplayFast.packedGroup 6 0x2244d340c9802214bc1d482af097e040406487af22ce062c167410187520abc305861f0a5e004408a806700d20e541678bab076a17d428c83470c3e15d40ec83f5000a0402064c3a9055e18543058621097e14bc008839b059e0d1c09985190ca6062c0a981d1019245fc7cd8595204d0abe2978011077a0b3c07e879f055e12ec3d78f23141e0e4c27890a1076a1e8a157c52f059e0ea41de801107360ed428c851b0ca603f41f9920f06d60aba1d4c63b20da1e7c29783bd0c4a0b3c8c6839b2226142c008849506722f643eb81df1f36120c80680a70f6a0ea2297c7bf0a5e188432b452f8f7e0d641a182c7077a1f0c19486110d5e189408a839b1d5e04cc00885190a3607441f9920f07120e44813852e8f870b1c8c68625022a108a3dfc7bf206e195a3dfc3bd058e40dc8c6911305520fec08a918d17b1153e802854f217916b603385ac8b1b170c7e244a38f86287a13dc58d090500b6251802d0b9909e63df87c504f609e468f4307860e2742365c0590d9516e61a185b88d730ca452346a78d4e1ae22ecc5010f9d13260e284c88b17070c2ec441d8a4a1072001c3450005154e872855288af115c2c546b58a42148c35a47d7941e173a225ca0113ea112c4b4447d8eda11f20f5c1eb1342269c223899c875326141d48dc28fab271c4ad844d13810ea60f583a8860f0c4c1838321149907ae0f5844d089229da3ccc2610f32097a1f4c175026204dc1f443c792c225a44b583c712451f4e6688dc9044e307a3dbc7b71a79034e130825f01a63dc2186c45514220c344dc47d1a2021e2a3e7c23f22951f3623083fa84e309c465d47c985b21f1e23a86308f8b33c413f8e628b23190c2c847c3835a25023e0c1ad22a51efe6738e228f770a245e947b9a03a05ca3dbcc510512328a3dac09f1b8a37242d38dc0875324a44c989a50752265a365c23b03b51a4636582ce867b1a4419e8d01095233f23cfc3bd022a0fea121c011004a061c12142e585420b94050473b9ba631c46fe817d1b411bee1f986db07d11bd66688d3d03ce2faa278c4f120b91bb602d80aa8db746541fd45958b2a096c8a38f7680c30184012424385b2090a0f5c1eb14f104062498ecb020109be13786dd19751b2e2ca80e48d9306540c681708847108c5ec440d85b218c2100c201050a2fcc0f38d6484030a140fa81e917b5027e04f8981081a080204fc40d013e26021c5cea102f60fd21b5c38b1d5d0abe1b582ae81cb039416746af86823c8a348c33d096e12b473d45efa40e1abc16745e589c214ca2dbc0d52391164632586510caa0f822abc6c904c1050e0ee82770bc6050a2a7c4870922124c4bb86908287073c58381dd03b6191c13b8015002e050a298c951089a24920a4c1ad029101861a78060885701f4215452b801e16da15ec7b701720af44da44d7812a024c1a74485871e40921d0c0cb07410ebe00b80ab019d088611086fc83470bbc0d1433b89de2f3a17cc6cb1ead082e2f1832e83d7112c53a41d98aea17920d1c5050bdd058e13b86f482a703fc1f083af0ca2153c8e840fb8f2a02e207bc0ff175647ac0f0405d808a01743cf407b8dc61bec4dc405d823e03ec0f58f530042133c90081210362017400a80a30416139c03d816303b216440d1907f01ee0ce419d815282c7133c0e08ebb090a058c3da407b81f607ac01084cf0416017490081210362028c00a807b03b23db426b81539ea6047c09081b102a6068e7b6864d0d024644895820905f1054e2c88f6d09ce04840d884cf0382047c0d183390a561e544e189a91382256c49689b9138e054c5df452b833a179c89544d78d521ccc197407b81f60084267820b09ce070475d84d700f61216340852b0a6101ee75d84cf240204840d881c103d61ed403d84850dda26d415c89b8890b12143ca44d780423aec07d84cf0416017490084e7024206c405181c10d523a9c11e8485865e0ce41068484841700842679201024206c402e80a300be005407d87af09d2283c25e820b03b22eac10a8ea7051a1bec3ca8d691b6a30342ab8da88417008402e84cf09d212f407d8a0f0f5e480409081b10146005410587b51d4e191432686db0dda40f439d420b842e082c36d86ed197a36dc39d827505c2364a105c6b7098d017601084cf240204840d8818d03d6070408f80fb23d240041058f6d09ce135c318816300b9135e26b868080bb164426781c10c62068c03d805d06721aa43ca89c71382256c80d89b88f2b3a6439d87951b91082e010900123d2133c9008121036206347a9811f01f60304274820b0c621944322864d202a31f44bb82f986720be2105c021099e13a425e80fb141e030480091e9240204840d8818d0382047c02e87bb07262eac241828d0f72082c74c897706211eee354832f0416120a3dcc20b010a3b0419b47b785860ad44e740fb808a06d409080fb1df647a401047b5899e383a3d9c3f707f6114476544239d5e0e6a062c0c508451eb66eb8c65169e365a3d5c0070341019601780648adf12f42744265819e09922b4c1f1199d11f62b7847d0ad11e96223909f09a21d2c0c1873d1e811e8e1b583f28f3f36bc5f281f11991135e2a88474846f146411b4417816e0d4220ac6af1d5e105420b84d7215d1e6e1358cba8f33034c17c479584fe32fa3c5c0cf04c51cee74c8da68833) (ReplayFast.packedGroup 6 0xa9e07e82a6805f1eac0174287829a006a0b5c16b02260434242413d8d5604f414342f1888647a215dd12d078509e67ee8304849f1ee40bc41eba0d2176405040fb8066146c25f84bb0b96093c1e0848f0a160ef41da82bb00ba03ec05c806700d206d4178835f04f219042fa81ea85e302e417e83371fea07ac178833f003624a44d289a71faa268219fc33f12aa255c7688952867f069404489f913fe3afc50342f19856310413f8c0081f70ce407d42bb897e12ec145424f897e0ef42c3424b8b961dfa0e4c48b090e2b720a3c6071975046e63383631bb102ae3c58263003a02aa058c55f095e3b9a00dc11b12d602c44b0866f1246006c2468962823702c44b082bf12b502c687a801b124625ac4b481ad1076258a00dc96900c6072408f82b12012006c4b280b1023625b416582cd12ba25844ad8eff0e023ccc0a3829b23da25620e4c01b12ca02c407480f112b6180c158811312d2046c4b682cb059a25744b087a91dfe11143808f3315ce051c8c7829b049a25644af81cf06920b6412585fb23ee0644178875513f5046e20f81c8803725ac127896d1246258c00d837f16be1c9c3b787308037093c4b6801b0caa166c4ae811b00c642b478a89630a4a11b407f8485067e1604333812508b2259c1f6803312d210e41e1896f13f60e742ea84350eb9046e49181b512c225a415d83050e0a1c0c395896312462d7c1bf841c803703fc031892320ba258c1bf8b5f0e5a1c1c00d811b023e06d4158830512c1006e82e837f124603fc4b18b5f0e4e1d2c3968707071a41bc4b3824f12da018c3f5848312b60d4c4b78969003625641bb81b512c20b041824377869241741c680ff1e2a19241f380331d810d4e1a98922849f03fc4918f29049e163c1bf896f20de258c4b3896b16be1c9c3a58353952a25a2127d2070b1e02c43f58673074a0ddc050895b02f625741a1834512c2257c22a832f049e2d720e4c96b06a617c40e4896d124606b488687510eea1fb43f485e509c23fcc2d885210a4612bc773855f12b50d4e0e4896d124625bc4ad856303ff13842d841c9924606b488687570e0e07244ae81ff12c20f1c159895a83ff248c0d6910d0e961bc43ab8707039225743a78f3301620d7417e81ff0652256c4af8ef912ce16e42c78965056a463a0ffc923035a44343a587570e0e07244ae833f0e9e1cd44b783c90b02163c4b281ff079a0d4c3938923079617544b39019073a3f8c4b143cb8cda119c3ac852512c50f264b78677059a0d0c05880a106a63bdc4b389fb0bee15743e54353866e0d720e4c66d04122be4491896101920d4a058c9690792258c491809d035a18940e480b0879325b44b18923013a25a44b5866d0a3e1fac22d84450796134c26e84cb09ce14dc1e88779010e1cac1e4839d087612741e144d38c8a19448ea85f30b9a171c16682cb1552032426991c488b725a43368923035a147c79b902b206a13742f98958879725a4328845b13f600cc85341c9835a021c04e84ff035a1894289809d0a3e3e5c3a5872707960dfc0318f970ea21dd4334851f073607244b544ff8cd21934322851f0ca21fac20f89651eb641741ef83dd06fe0f2c5c6872713f61dbc63e853509fe4742312c09d0a3e194434786930e4e1d441e58f9706fe107c82e89648a6b147c760850b0a6a25aa22dc64d0c8a111422d89fa8c07018c02e45f78baa198c1ae892305fa06b43018fbf213d152675387330a9209722e4c25d04be00743144255a2e609520dbc673036e14642e4434d869a3fd419b4239873a3f8a023c047022a34a2023c1151b9e332487d823921de37cc6648b47050a011c6e08ad3053a464c02c81908813028415084088157014405545c59b422f740fa8cba8b7b310c63881f517a116565fd8bcd03ea306a2bbc44305b50cb6334832c8a0b141410a432d8cda280a18cc31914de0c944c9416982d208440b4832c853f0a7c0408048844745944f141a38446068c050442787b6109c313453b8c6e16ca297c29d21fe28da293c6831cf9145e30c85f68417189c105862e863f0afc15a89c88103020417686290f15034e2a880d281930c7c06444f18af24762272cc63197e36e42168d9480cb03fc08e402f805e1a1c0324439a0ba11641f78f8a8193032436f43ad88a20eb41e140d5a12e36d2041c0d501050f66325864107b1020e04184390a4d13561a7848302390a9e7c88517054d0c66370831b0632269a225c69b0aed108e14e8eba875327ec2254373865240da1b5c65b14c90d1e0348024855f0dcc66084ad1ba509466ed8eef1a71040e5d581028437086c59b421d84da317a091cbd10f762faa064c7470da901be63186dd197d011e6f98d9d04ea3322019c2210732032411084e5002212ec2e185bd0b8a0abc26a851903a217c422e83f322ba170c2cf839307820ed401983c5037d00ce29d86e922f200cc09380290e8a04b41b383750df201bc3858fb31bbe33446d28047037219e4128820706d635d2019c033068e08745f1823d02450d1e37c8fb3068e2fac668836b847a079c69e434780661cdc7d9821c855f12ec1e2865884430324157857901920abc1b5834706860d1487286b1022a2c7459b822101c50dae06482af07360d1c8798bd8868f16ec2e084bf0cb10abe3cf80c903170b2c2114153926e24e4223893e8203)) (q (ReplayFast.packedGroup 6 0x1cfc05e83eb1a650366114907f1a75027e0fe8ca305062a1a047c0e3000e2f6471d810f022e1d0c0b0400781c6015c8e28bd91c76045400382cd0e86023c32683d5016a0322047c0e31c76001c2dd80110ec6136c1ca8bd8800f015c8e281fd1c76001c1b882af011e09bc05c809f01ca192c3288249032a0dec20382f7017605144bd84e11b41027e5ec8e3b021e04547d4864507d609240ca824e811f038c047848b17b238ec0fe8057000e0dc415791c5030e045404f82c704c202dc0c7835102961b3204fc10f022e0b3c15080d90492037c30b809f04b201a416c409fa252027c05b817081bf038c05082ef0c1a44a404f80eb03450366071823f0fa1023e071800700ae38ec008808f0aa22cac23a90370c2e183431f82ce811f001c02b91c503fa38ec008826f011e1a44106848908c20c32047cbd91c76043c08b811500223ea432283eb0492065403480d90299001e02b800717b238ec0fe873f238a053c1b882af082e00f40338196800f07f439f91c5029e08c4366803106e20abc746870b0e2a1b0c351868d01be0374047828304de001c05b871b19461544130828f03ad053629e82330ca219142a8836101c9015e071814d1c762f640c3810f022e015c83f8215042215942448623065610ba02bc0e317b238ec08b810f03d6061c0a682170912188c02b819503fa2f6471d8117022a05140b9803d05b202dc1b882af06a1085e071814d1c762f640c3821705c2095c13182430c860d64072426381c638ec5ec8187042e0b8408b810f03d60654101811507d6093e06c824e84af038c5ec8e3b030e085c0a6832b00ad090e0718bd91c76043c08b8203030e0e140f5814d03fa04542bf84a506e2090c02bd07100ad090e0ca814502e600f420b82d883d7038c10182490b7d05360718bd91c76061c08781170b8216ec3a18161040607ac12440578436090c36681fd17b238ec08a914504c61b4c29c83651976129c05d80570e7e05341e5405783fa02ec6518bd92396188c1f583710ed2331c1bc82570a8e1c2c661872f00ae48341c842638d9a07f4131873f07d60dc4157874909da0dea131c1fd0062053406f869f0e220dc4157837c849f01a429e424381c62f6471d81170aa20b8412f878b04c60b2c16382a1047e02dc28b81fd0afe0ccc252814506a20dc210dcbd91c7604540338069032e02dc10d82e1003e0cf4121421b81c62f6471d806900ce065c05b8187021e045c08a820322b2085c834844b0932086c00f824383fa08b61bd83708437038c204864306b2446c1988601049d07f65ec8e3b022a1bcc638419781c6090a0c7caf900d241c41df80771d9e12248514171828a0d42004c14d0011058618380e381c60d0c1a2818f032e0d2459b8b1d205a43545aa8aa7045a05840b840e382c207f41a1818f032e038c10d808702e305c400d836915950d0e0b080e3010e2b2c1a18b2f083a2cf21a1cb3d068a0d0c873910b16862d5c05e84b51daa1c443b68435188e432c5ea443585122ba220ecae90d4e456a20ac60d0c2e09da135c26b218d103e2ad8b128807040c3d943e7883e473a1f0c5f9095e103a1e9c0b700490da60a58b36809b0da4026429f853e155a0b4c6c902d10f263338402878f18cc29d40f381761504079419fa21211ea03ec19f00f905ae0b0816a878b19542bb43758a0a29020edc32923c107060f084930382121c3e381da86df06bc3e0436380221f22137c2fd04dd0c6e0b08484861f15e48e6430788560852180c51b06de0f82059cda71b8a07cc65f407181663b7c03842f98af6139c2e542d388be056a004c03106fa1c5435180090669023e018808f0296002600480dc84cf06fc02e422184ce3692107c1790035024e0498024830310545d34161878a04542ac415581be3e948634131836200440348067021e05842b840b5806a06c46f080f921c216ec16680b523aa0cc4272811b860e046c0aa4077836200440ba81791eb201dc098803d07a5055651289c70602285a08dc5f10dfa0c3c18d8a1081f302d42e580350362047457c83b502aa2df43118330816b0e641de4035836203bc05a84c3077a03bc07c811b0362378409a810f0f960884193832b006a0bec16986ce806b01a4077811b04420b841da832b016a0b440a280110b3e0d3c10785a3003e1ba401a81810f5a101c33d4221821e004426b8154823702d407781b10b86046a05ac1b101de02d408dc11d002211a205ac11b026a02d48eb82fb077a043c1eb81b101de378436581450442112c00f873b06e2101c379407d80fa07aa08dc13521ee17042dd83bd016a06c4077810f07ae0f0409a8345052e0b440a28011007a01d401280b7006633fc1e381eb02de17b41db811b05f2193c2198dd085f30d441ba8c5705f231a208dc6b306a21e1205ac0ef05a60ef40d880ef1bc20984166817b0bde0f24170803319fe0e5405b810f07ae0f0404c80630562051408d8363016a310c1e5c35119810d8e63583511b9902d61b18dcf0d660ffc4f98935016a27721b1c36318da315c63983ff0bd2087c4f8893504f2277208dc11b1b950f260d880ef078f04d42d243c1826a0cac89e43bd802212521dac01109ad0dde00882d709410dae1b58a5e84cb0784249826486bf15e42e542819daa0a0423e871086a709a4905433f829e037a182c2d12191) (ReplayFast.packedGroup 6 0x8b48b3800681cb1884311808f07160f0c30c860f038a09dc1528170811f15e42be855100a60394295826101460b8430c860f038a0edc284822d092e459c047800681cb188c8c4408f84ee077a039ceb50f25014e11380730c1e014a039c1b108c203bc11385791d9e083c0298073023204c407a4073844e08cc04780ef00a608b400884d70362057c08e83c5000d014e76780ef044e15e410781b108c20e0c2ba8073002218d40bc815b1f0200f40268187023a014c167408f88c201cc11385790362004476786450c5a125c047865101de06c410791b101ca010c11fc4d7023908ce119822701de118430c80768467089c06b8f0a82330654364862302e501ce01982330362089c25f86210c3e3b3c07785750af201943b58f8102b604641f483bb07ae061c01e8b5b06c601cc15386b68467089c310861f119d06463058615032108be6218c730452318a116c6190c1e027a10ec39d010e3b020b8c17103b100de01b869d198100de01d803718c9059e00884d702cd01be037826f043a310a082c4c90209086603d821900da0c7a06cc0d900b9058e1208162844f03bc3e6421b803e0a7428641338266078210cc9b900f60ae403689b4842f111403b40938022024a10ac4650b21084626b91f8829f053c2034175836a42b202bc58d0c32015a09ac135064e05d2107cfe523f1083600680150b59002626e800882ab04cc0aa42098ac639120fec5111fa107ae0f581e503e6358a0f5cd2103da32b2071c0e3060107a6071858483af038c2b641d181c609920dfc0e306ed04c607181308377038c24041a781c610aa0d1c0e305e1064e07181928103038c040419d81c60b920cbc0e304f5064607186ae831f038c1d0416381c6058a0c3c0e30f15033e07180ce830b038c1ec416781c6059a0b8c0e30a05034607180d082d3038c332415581c618aa0a6c0e30bb5052e07186468267038c221411b81c604ca079c0e3030d0386071838e81bf038c1c440d981c60db206bc0e30681031e07182d6817f038c14b40bd81c606fa055c0e30339029e07181908143038c070409f81c60282024c0e30091023e0718721003a0eba002c0e3000901b61048f6d059601b404f912b011e0e6408f408f80da023c1ae811b0155027e047835d00da046c7b682470596167c3ca8dc9197e36fc25b853f0ad61e0c3898db900762eb2036c08f06ba47f416580350192027c05e806d018e02fc3ca80a720e21aa437740c78596172a036c0bd0596172c7b6825b0022164c05e82cb0bd61a0403640bd9eda096c04791fd059600442bd80bd099e031c0e884750a021dec05f8f52818f038c267861d033902f6047835d006a0324055c2cb0165027e165809f011e0d7401a80c90165027e7b6825b011e47f41658011099e12ec0e8858b0ef63d4c0ca8545017d023e57c808f006a082419c408f84120cc2045c035066101b6071826680af038c342860f0b190146071842b018d013607181b10a95003e0078259020900c635481a7041d001e5ec8009000e00c48d28371199a472c0fe90ef217e35c46fd8e79006e0df43878edb03321c2c139833b09de0e5433087171a7206ec5a68b5104a2376c1ff8405009a0e1c2e9852505a900c60198e3a80132f6471d8063239607f400380510d9a0dc4157803300620df43878edb0e221ce438a868d0e161c7c02b806d1d4e0d940048bb10a2a022c04d84e109a21092028c0e317b238ec028837103fa00e415791c50b0a00f4003801100ce00cc01283651ae602dc06c837a80a3038c5ec8e3b0b0a00f40fe810f00220dc4157808f028a059c1a8805107a5023e0718bd91c76161483840579a4e07a46584007800e1c6404f84a917b2023c01e81fd00ae0dc420381451d8d027e71d80ab238a027c0198dfa8157001c5ec808f007a38ec08a859907f5027e0fe8ccd006e001c38c805704523bb435e86bb0eda3b6c1f0408f81c61b345ec8e3b000e061c047809f0156086c83f40ab9c76472c0fe80070e32015c22580ab199a37ec5058da0815700c41b285a701720b340558cbb01e605545a785f1060902ae0f4822b045d027e36681fd238a052c02b800706e20cf4203408f8d9a015c00381fd17b238ec8e580ab238a02f404f808e817b038c0c381170022035c12382ed052e0d1a04fc14b0062045c08a80bd1f6e006c113871b0fa612a404f40bd81c6061c4cc40ab81c62f6471d8187089e0b844cc808f83fa1b340188057000e472c225809f011e37f46f38eb10f2d023e0f48d3d011e34ca04fcccd19a2331c047c5a71581015e071800717b238ec0c38117022a0c7409e87b7003e07a4262844f05c2015c10d8219093202aa02bc03d16b6166479f8184800f2f6471d81fd00ae4714003808f013e02f413740d983fa0a0c1be83510e1e053c1918edb0e7e3a241dc8cc4817b038c2a88187021e045c10a8211053e12240289037059e01a427b409f83fa02f401b809e817b038c0038057238a2f6471d818703fa045c08a8ccd017a41fc06c86cd02d2052c3d3801a81b32f6401e81fd0022019c01280b7045902f62538553199d027e071809f000e015c8e28bd91c76061c0f480d9017a154c73c40d9845241fc6fd40bd839a1afc389911906e1027e071800700ae47145ec8e3b030e07f46518d39006e12b414180d9039a1afc7a7833f013e)))) (q (q (ReplayFast.packedGroup 6 0x2820bcc6690b663e3c23b4173835606bc49c41499ab2310a09bc09d026b149478886a082633bac0e6412f833a067a095cff50c0a0cba08ccfa10ea21a4c0d6851303ee2aba07dc033036a3c3433b80f92226195c07d8f23049503ee0da8f0d01f218ec88986410c860d6c00880ef066e07f408c82fb01f6075208cceab049e032c1568efb08e201a421e40f98cea3bd2072c49d235101c604e852500e1038e5e88bdd04e62f4a05fc0ef01f102d62268148815f15e433980bf0eee00cc0db409f83d241c2046cdc5199a1c6c13690ee80cb03bc05a40478276064a016c9c3008e00b44fe806513e2027c501832d083e160c05782b1058e273404686e50f124224807855d24122812046c9fd00ca27c420f893b011a1e443a98f96811b0ac414d81cf00120232057c9fd00ca27c404f8a03083e011c016804b057a36ba04fcaf9008f011c01689fd00ca27c44f1907d0e023ccc4e1809f05621ea422280af140601b44e6829b15ce073c12680070b86007a057c6eb0531027e4e189fd13c601944f8809f1406107c1608dae813f270c4fe804713c641f438286950e023ccc016893b00ca27c4036811f139a018c15987a918c2463c4ea80af006a0a1a023c02d008e278c4e1826705fe0c5c0d889d507822812023c9c305fa06d401680471eea2814191830b026a006a023c9fd05fa0d741968a03005a24ec0d6806513e20ac40238a050646158c00d821704dd011e17e802d008e006c2308076808f0c2402389d4805b03bc00d89c301c606d401682fd06460c2450289d51eea011e22e803303b500b607189c301de006c4fe806513e200b4502844d008e039420f809e808f24ec0d6806513e20ac41668a03083e16d2016c9c300ca27c401682cd1406107c023402d80ca27c4008802d1406107c072c1311b5d00b60168237093d038e07780e3088a0392071c9fd01b6270c4f18267003641f438286ad234227dc03289f10022038c08c841f08ae280a072c9fd13c608643d440e393fa278c4e182670036281419c840080cb01944fe409f95f2280a032c06500a6019422e801b0256019409b89f70252038c7ad83cd013e482406d80e50a3618bc17e91a10d4a3c5c39e86ff025e41f44ea832913c5039607f80e30836019449d8011241e004424885190a5218bc32e867505fa078c4f1409f81fe106c1bf8f5b02560f7c03280110af215f41f78a03138603940b9809f02f2177c7a289e305821ea20bcc0650afa004490741739efe4742072c579065a15f449d81ad01ca013c28f89af13d6026c5c640e380ca0044321864b0ca2166c2c7859701c631f44e68a030c6a189c4e181eb056e1ea44f181db0526275209bc011229a0f742cb8abf07e60eac0ec412b80ca0044029801b089227dc8a684652026165c0ec4065940a0194222844d088e006c09b89f680cb2814032812b13c6088c521412b803604ac0bc8a02825704ac5d583951df504ae4e68a051386158c09589d521c641644fb406581de019415887a913c60b341638a0313862734095813593aa117c09a4065836203bc032413185860ad4501806d1399013e118804f092e08b2090c121023a019c128402d8cee0b3401640e78226043418d404d81da03bc008821102e6278409880ed01de0514087803d03d208fc50f81c701ce019c026816f00a6004401280b706620e9c309821b1886436466084a506a1013600880ed007a05cc0878067009a03bc16940e780ce27840b98a1f038e03b40f4803d021e04c4077801109be00940298a6b0a860c846688cbf0912039c1988a9b0b12001a11fc17302620b3a0b9c0ed01de06c4008823e826303bc50f8131016a04f2098c03500a60cc2076c45f0087010c13d81b101de05cc0ca813101d9010e077845f008509ee077916a84e319d4213426f883e42247c783e6841b00441064137826e064a130c18704c1099e18a8313003507160e28e9a84cb15e430441eb80f62caa007c01d001d02060ca8080838704542a740e38a32038a0cbc1ad0f49060e0f5846a805b0be40164081831202020a5c1c3032d050e0a1814a829305245db818305be1d32123cfcd144507f61238f5283530c940d4844d0a2207f431c8fc284430cc4029832e828f051c13a86f482130424110879b19a102fe1d2845d061d005619c82410d520862006c015001a1e1c7f580be84c71d948a641a7802203c424180e9034d096e335866713c5096610d87b682d305a428e425780be2b4a12ac1c91f19027e305809e84a306ec241424f81fa3c92124c1b50096066c3af424780ce01a409c424386de008c4c7424181921b9a119cccf04ea368a0b2c4cf240105760ae81650091064e07f9040830f064c0c3422184fe088208dcecb0cfe05ea06bc0d702360e6a0d9c3190e49069e0d3840c81cf039c3634071835a01c204fc615013d04d60d981348117022c19c42278a8200ec414420f8d12007a0aac46f232605520efc13d21c201ba0e2c28504e1052e0ee814b05d61b5a0bcc1b5059a118c210417181962b0a025c1b501fa012a0afc1b51e1a19d457c815f0a1a3f143b48f7d000d057e07e81b50239056e4f08255135904664fe847913c503d6764876881bf0fcc06f86fa81cb08b486c408f81c2132203dc5790c461884047838b23120b4417083290e660394150807b1ee50396072857d0af2) (q (ReplayFast.packedGroup 6 0x504056807f031a036203fc3db0cea08840a085e108a604ac07a83e307ca02b404285ed1d5611c4078807f037d016e755839d04420b44029800b05fa10dc0b58113030e0914218807f018e1ccc04c802d03d2016c1cd84dd02b604d44f6841f13d103d62f08453215210fc11081890cea3c3401983da810b114c0428795006618ba042c5e108a60214220812b0ba219d41ed4085815a014c22981b7159e141c0428f3f02121a2c19480330416044c64f81e8815b114c1fd403986f21c3c76d87150d1a1c2c38f84af0ece2b9455290db222a02b437b402b805610a401580070a1a045c63a8dd7007200ac6fe8df3207e1c4439c801f086e3c8407a80d48057007c07b802b17d503de1cb8402805737cc668850d003e1ba46eb8c7500c600ac38881d50e72133c12b81c9086e13a407acddf033a37aa06ac21b003e04f4167835902a902be01b80af226213bc6588c5722b6359a067c29d043d02fe20a81d8811325444f38089132901b60e28311005f09b46d24003805e000c5f4811507320352001c00300c6470202cc06d0d523a9c39982210b9225dc16480c08007375401785691b6a015c6678dff2232079c38a8d3b0d82000c03683bf22820fcc2078232800737542b48db5199e079c69d8165099e4464388876d0e2a1b0402b8dff0a4e00bc60e817f1b8e016475381c702e2368c11390dd0b3e17c43d7868b0006057411d914a80070cdc19c82e906ae000a02ccdd50ad236d40178ccf22321c5436080571bfe05fc6e381e71a7645041198ad3053a01648c980a680db03bc020816b1d8e468a017c0bf019e37ec66780571bfe37540368be918e603d460e8ed50e2a1a8c85f8289005e02248f840f5817e033c6fd8ccf00da2fa46398dd500ae37fc0f38d3b0512149c203817d028a368c0518ad2819f01b48df40bf80da2fa42b48db480db019c639806d022e0e640038ccf1baa00e46f88dfb207e1c4439c84ab085a368c790829d1542377424384c101ea37fc5248437019e37a43658f65017e167c59540f5807240fc386867d0e221ce42d390bf0512101c2128fdf0352138a036cc731baa019c6da80d5072e0d4c6d18ccf097209f40f281a10e9234ec05b8de91f96133c07b855b00da15bc58240ed80e60ce2024c07f009103a60a6848881cf01fc37640d384620b440e140a18cbe1384050863d0c7215342d940a18cbe14dc3b987710f1a1df4111409b81a6028450f80ed12e628844a08a1908a2287422e8a250baa48141e684450a4a069404e866d171a0dfc04d839f02520014438845914360e041e783ff08162f0c55d8b9d0a1e076a069c3bf014102d67c480e6814302d451280ed12e6287c0b18449143a028407a8a19000a04bc05c89411442034c07483d120e22c8a0b1ca21143e19b450c800512820274098c09b073a0f0c0438472816b287c0768973128202d44dc412f83ee0c3a076c0ed025e01dc0308063010e0edc50f89411442014c53f83311fea0a52097c05301da11140438a1f094625045128ff10ea21a4c5118a1881eb001413280b9143e021c2298a21143203a63368941013a0f0c1ce84e10269039e0ec901281a705141bf8973143e25044dc80891432091c5af40c9825e063a05fc07b01a501de0778076816703bc0fe40ab81de039a052c00509e101ce02b80ef1f0501861da86d0802b01cc052400b80460dbc0988242800b00cc00584bf030a03a40308005015605a41af805d09fa02fc0368af9155203243cc801509c900160748061097e45b400280068157002c32b800b01d2018430a80ab0a320762055c18504ee001a030c18503e203d40558060801700cc005839900b9002e00580330b960114003828b049600cc07c8111021602e43ca81090c36184411082e302aa0a940b1400b8066172c889805d0516001c07d920100ce401400581b3067202ca120caf9011506de2b281b6847f06c42d242378ac61e443d08223878e3daa10fc25d04be005c55b4217858613841e4863d0e1104c60d58926815f00dc6608d6d0c9e04c2008c011015d04860088120808f00440234169802205a210ac0110429014600880508273004409c4213802213520e1c0110385076600881d8842300442f341fd802213ea0fbc0110749002e008800a8277004409d41f1802212720f4c0110905041e0088106818f0044063419980220d3a012c011004904c610f81310331078e6d48cc103e22f8a06ec03901ba1a7c3888cd51e6a37ea0edc3670d31075637a812305123c6a0c9c4510325073603d849a836f3fd41ba82132099067e043859d022a01546e083790e221ce435486ef09ca04f421b8f21154236fc6dd84150ed206762cf8f6483230c8c0ab413f80ae001a07ac0ab0add03a62ba863a81cb19bc12d89e481373f8c3948fa0811b026c268401581de0444085831b022a0044036835d1d4215ec2bc8573002a039406491db1b2a36e465f8241015607cc046401581de0d742bc811102160c6c08a80148143178409f40618322444a02bc58d08ba01847aa85c300ae014c363405780ae01841cc8f5880af028425e85c30afe015c2958061006618d41db8fdb16da0e4c82e40a180c200cc02b803080c303bc073839301e203a4089811507de12f42e18f8d002200cc1e1819d01420eb4030819501ea11fa0cec5c30f5d028627c83b100fe) (ReplayFast.packedGroup 6 0x111403a822100d6022c2f1830e80eb003401b834b04321ea403580a508660bcc3ea406b801a018401b80b9074626ea030c00d0059016604e866d026101462bc83da808311147f6403b95f2026a01bc00d138100965ef801d9b5200746308cbd22321c54360800d0f1e43bc0158cbd003a0e646d4800d000e446438a86c118c21e046d390ef02be09cc6c9879d00f6020c19c401d807e36a4002806702160444006802519d24464877870b0e3e00dc72382751c121324090801d00d6038471983991afe30b40c184f5040e034c10240379b5200140128ce922321c2c75c810b02220fbc71b8121003a0fc47198d7f0bfe38fa012ccbd1b5212c4088810b01de019c01f8daf000a00ec88c87110e72084c090801d01c208946bc90ef179e44c401283990b9600dc21283c300d6036c031844500820c8c330845102ae27e2020c929066a29fa01bc4e104110096088810b00ce00fc10980e1000a0484426401d80ce052a006c04100a200140018061007a01640068075003a009403c814902b205dc01b86b309620df438a86a304a601dc2f8807d03a601ec044407d8b560a0203bc051000a018401e8059001a01d400e802500f201040ac819b00ee01f400681c10d8a07940f68399199901f6025833880ef0144030803d00b2003403a8093003b0074059852a80eb01640308117021e01d4101805105ba00f400680e1004a025c0b780531fd6075c36d805701d2039a03ac05100c200f402c800d021e045c0708025016e025c0a28005000601040a4807503a612bc1a886b280eb0144002805900c200f4087811701c2025c02080030292003401280b7028a015c06e86b280c3014402c80411eb20184295807700ea0efc1db834d16da05d40e6833880eb01d4028407780a201042ee8041023e016402880611eb240241df83b7069a01dc19c835702ea034203bc05100b20184020811f00ae0e6c16e80a30c32035c1c8887503b21044280822c80b3001435491a300f2016483883bf00ed01660208f59047e0014354807d0082047c02b822f000614ac1df805900de2cb40034059855e016203ec0050d5201d602085dc80b316741148cc1029e332a020c051015603bc02085a1204a01d406c405181860164002824100b2030c05d80031d4e13cc25786970df202a41be87110eda0144263826b015a1ccc227900b066d014605480df00a21a5c37c80bb211e3a9c06182c706b203043d780b90d16152400f80c5014e0ff4266807c8153037c0da80510d2e02ec279908f1d4e000c06185ab21220b1c3d7868b0a9202b40be867b021a029c10181610152069a06fc051017613cc847800300b2030c06f85ab01da424206fc0510d2e1be405d84f3000612bc753805901860df4388876d01be016407680c280a31a5c37c80bb09e6423c00180590186424c2d3903f0e221db400381cf00a203d41678339017203bc12c40f5800602ec27984af1d4e016406180df898e09ac88f80ac80a3000c8478697212602ec27985a70df240fc00385cf0e221db42578ea7036a037c263805d04d601a405687331d4a014407e81d081bf06d4001908f212602ec27985a7000e173c16380b91d26045406a4059800a1a5c0618005000602ec27984af1d4e014c2f886f906fa1c443b680590ace1504056911b01f2030c0028ea700a61ccc88d82c70b91016600280bb09e6423c2d38eb1000616ac84886f9095e0df4388876d0be2009c90490dd00b202b205dc0bb0187001435440bb800a030c02b805f0176090400280c300ae017c05d80031d4e122434580df0456165408b810f03ae039e003823b02c1037e75384890d161da402f867b00062fec07a80e71ff60fac06f869681cf015c07340f58ed2015c0a280e7867206d41638133000d02ee33d80030c4601ec05680bb0d2e037421691ba8187001475380c301ea088417480ef0bae0ce431180e681eb03bc75380f9036a3c3419b83f10c820b9c073c3ef087e0aea061c0c3000a131c001867b01ea424c2d780f7049202b413480e681ef000c1108733015a09a405c8579011503d633d84c700061a5c01b84b106fa1c5435180f504421ccc12980ac81eb03e457c8fc481cf19ec00180ad0176424c253837b0d2d037e8918cc681871b648479145018503360138338818f117c1fa40ad997608ac6054089a36e32ea042c1c9000d020e0d880ef0239017e09f81150106136402f805707de0602041c11500ae0e6a03fc2890055016e354808304ce006c191807f00b60214044405b80360544191802d15f240dc500805b127e138455789ee810703bc09e405b84ce006c4f283090646275c35c8a068093281c0808956804f11741f9845d000a2c9c042805b00a64824013816b204a2e8408d8108804f117402d802700923b2c0844049800a3e2c82e839500b9009e013805b010a11740028b271d8202b437d80df0cea0884041912d0ce1009e02d8085006611745938ec1015a3e2c82e8033164e014c209838d004e08842db8357009209c2013d12d000617c4824819509f204e431884eb004e1d048988126815b0334765844f086e156c08182450226039c1304085800a476203fcc1f181e0a145fd405b88a6016c002862e80b7001407a83e307ba0f942f0845304ca0f6c593865d0cea0884095814100fe02b4042805b0bd901fe1ed86750442))) (q (q (ReplayFast.packedGroup 6 0x35d2000cf4d002606ac0004009802e049c004802906f21c2c38b8367096600340dc85250a42148c35a9131155615841c98dde804b017c00b80090b8a10a413a8014803f005c0048015003e07d40714021802e00240a3401f802e007c02b86d2803b005c142802e802f002400e80150042005c02f80570b3a0a0c2de4017804200cc00a800d002e007412680090062072c09e80db0156000c012805b181e09540678be11b9236e401c8211017a08f46b54025804a0052018c015003a00242ce82850851005e00a8021003a005c02b8423004b002401282850de9009600481bc802f0054010801d002e032c02f852f0062009200bc0150042007409e80070766005c596403180120802012c0090e39008600e801500421e5200ec023006200740129193019603c416c80a680630074012817b1d4200c40b683f28063007401280311d563a8400a8027067245e41ac80c8806300740128eab0926077400380410181009600e80ef0046007402f801500123bec06640238012017200ec01d0046015c012808503d5009600e802300ae15440048025149211bc20c801713060532012c29d000d008e00e80218012008402284bd00823e3200ec01d002a008c21b83f68047008c03f8f1a80470024091401d803a003428690ee803b078c004c02300120072011c03700aa008c079811500122ad401e80150476075c2eb808100dd008e08a811700660ac4004800b001a008c031802d000612cc00a803504ce3f843808fc1006e073c0fd84dd004a00c419c85f100f602ba018c033000636e4607819f0061009602a82db022a045c01a8015027a035457f8338801300540da806315f2010c0f9800900aa009408a82c705b6035485e8f7d0ed2013c79e404387322be400a81c70046001c0218115058e00f418e8f7d003612443b480bf0eb5010e011801500ce01a457c81c7036a03ec031815f1e1a0094321827f057a04146fe81bb109900de1cc80068047008c0318025006e001c04f803d80a6045c08a8015006a2be4163803c806b0054029803b1bc200d404581de807b3df43b480d4806f008c0318025022a0e5c02b80150806007a011c03715f2008a01bc067073207cc0f28d39056200f401b90bd03c214b45d081990dc6002c0da81a7023900de033803d01fa1b8c00581b50096023c3de4011801a00444d8800d005a199c270892b000a26b401b89aa80232be4006892b000a000c030800d0016010c0088047136626ac02685fd02321ea2026d07d179647ec3828445010e1cac11c83c2808f00344d64043801a26b400689b1001606bc030866f001a138416283a3221e1c04381878d0eea213c42980750029010602e8af9003b008c00e403b8046003401680e5001605cc1aa87050ea606c4077805308be0ef4106804300c6021c0288279205224e40a984768047002c15f80148017010403b8079035a00ec005804d008e29847d0874b0ea21c9c349802314a1011e005803b0082011c026c44506d601942c3404780ee01e40d6803b05ea11dc3a587510e4e1a4c0238a6d00462962023c07700f206b401d82f508ee1d44349874b0e7a00340238a550a26018c1de8991002a251c82c8323079a15745588156808f06b423b87510d261d2c393802313b5010601d800b0082022c1794041801a006c2288079007601dc002800d005a279c4ed844d00b100ee008800a806f0f445578041026d002e006800b13c9008e5578b5f1ffe144a005c02314ce01842708005002a0b0c03b80530016011c0488037129200ec5274047801600140308a6700ee003427080470a4a00ec65c89250892252a023c4e114a2262446288c924061d3c3a8878d0eea01d201dc137043a0f42011c0610046018c023804d06d601ac01d8a6a80d70184011806309c201ac4a8807114b101ae03080470046018c026836b14ce002c23b87510eea1d3c3c6821700290136006804d01de031c49989e713be0f340cb40478046019c034806300c2003409d8451020e011c035830301d60142035c4e1001601f40388a59149e2624226806a80fb14c44a4806b883e024416185a8808f25340268a53001620ea011ca6700c213840028023129a01340058047088a294c04e8731026e1de41ce8695046a0f0a023c02314d60134030803b802a0b0c00a82ab0075008e030802309c20ef40058925132a011c08f8f59056202444c5819306d62abc4c44047924a002c07880150e46158c03580ff00fa111432d8125071a011a03ec4e1205618f40bc402380c213840a2802300fa254404480150586024452e80931ea6020a049c06112a2001416785ef201a0fb452c836b00b102264a88023028a047c7ac82b101222974041c19306d62abc52c407d80c213842268bb70ea600541618323046d01e6006893280ef00344f040758a660b0c29b82170c7a148429180b10b6501ae005898f13261d844c54051812a024a01dc563014100de23280b4802b00ec05c8037001a24b403080151f421d443ba8731137500560068051002a014c219401580760144006892d00c200dc179830304c6021c14680150132059a01dc06b00750146006803700361f5422489bf001a01d4002806b013619d402880b907b61574496806103fe00da03ac00d000a01ac04d867507b615f4028828d042a1552035c34b001a00dc00282190f52) (ReplayFast.packedGroup 4 0x2c15882c7003a06b400a8007004e007e030800d001206d457c8a0709c202444f981750f6200da003c0090be20b1c57c820f1f8a1da41548006803b0024030800d00162be400a89ff09c20074500800f8ac6003c02f8016803b0184004800d15f227fc270800b058e272c00a8373206e274c008c2fd003a00a2007c5f10ac600ac7e28024801700340048061036a2be400a90ab01f23c3402e86430c8a018c0af80ef007e006400d83370016004415e844d07f2003c046802e803b157401340118586281a005c2c313fd0026006801504320064005800900ae01cc13380cd003d00260128021003a00b41cd80150076002c133801f0672003410c8019059e07bc013800905463d84008402d8042003410c818b00310086006802d0432002c0b9919f0e023f04006821900c60082019c1b5041a00ca010c007039e0082019ce93000d00060008ce08023013c0084031800246ea017c40d002100a60008290804b0004666402380023322010c00103f1007e0008cbe803b00045e94019800232f200bc00119a1004e0008bfa8013328c000c0050046003400f802d0006009426e805f0562005c00a80ab039601b4096801d0042049c1bc870b0e2a1c7c34680090002002c1ac8357002e005403680ef15f21ef43d78143034608c43458bb10032)) (q (ReplayFast.packedGroup 2 0x54005800700be009c004800d00c2001c077801b0016017c00b80ab0026008c06d801d000a000c57c80150002012420f85a713e6404c4f783a9155d0006030800d002e19b40008563032211444fc4007801a002400582b1058e00740d68015000e007c029801b206e008402b86230062027c01940218012) (ReplayFast.packedGroup 1 0x800d0012018457c893d09c2005400182c7125e003c49f8373206e00444984003801200340008af9127a005416180188003))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25099 : (runProg 6 (evenMask 217) (s25099,get4 s25099 0) p25099).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H3_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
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
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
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
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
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
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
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
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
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
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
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
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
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
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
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
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2983 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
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
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3083 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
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
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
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
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3347 := (m.bitC 2 4 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3918 := (m.poolC true [25] [16, 32] 0 1 (by decide))
  have Z3958 := (m.poolC true [47] [16, 32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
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
  have Z4125 := (m.poolC true [13, 21] [16] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4337 := (m.poolC true [22, 38] [16] 0 0 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4339 := (m.poolC true [22, 38] [32] 0 0 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4377 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4413 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4521 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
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
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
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
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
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
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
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
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5898 := (m.poolC false [23] [30, 46] 0 1 (by decide))
  have Z5910 := (m.poolC false [29] [30, 46] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6081 := (m.poolC false [5, 43] [30] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6177 := (m.poolC false [17, 23] [30] 0 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6296 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6359 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6360 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6382 := (m.poolC false [23, 43] [30] 1 0 (by decide))
  have Z6384 := (m.poolC false [23, 43] [46] 0 1 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6389 := (m.poolC false [23, 51] [30] 0 0 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6497 := (m.poolC false [29, 34] [30] 0 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6545 := (m.poolC false [33, 40] [30] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6549 := (m.poolC false [33, 43] [30] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6669 := (m.poolC false [40, 57] [30] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6677 := (m.poolC false [43, 51] [30] 0 0 (by decide))
  have Z6681 := (m.poolC false [43, 53] [30] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [18, 23, 40] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [18, 24, 43] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [18, 27, 40] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [20, 27, 40] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [23, 24, 36] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [23, 24, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [23, 34, 40] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [23, 40, 43] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [24, 27, 40] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [27, 36, 40] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  intro h20 h24 h76 h82 h86 h88 h90 h100 h102 h104 h106 h108
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u84 := (R u20 Z970 20)
  have u98 := (R u106 (R u102 (R u100 Z1749 100) 102) 106)
  have u36 := (R u100 Z1818 100)
  have u38 := (R u102 Z1924 102)
  have u40 := (R u104 Z2030 104)
  have u103 := (R u104 (R u102 (R u100 Z2057 100) 102) 104)
  have u112 := (R u104 (R u102 (R u100 Z2067 100) 102) 104)
  have u120 := (R u104 (R u102 (R u100 Z2068 100) 102) 104)
  have u72 := (R u104 (R u102 (R u100 Z2069 100) 102) 104)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s25099 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4146,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1026,(R (R Z5414 u86 86) u112 112),Z1026,Z1026⟩,⟨Z2192,(R Z6913 u82 82),Z2192,Z2192⟩,⟨Z3199,(R Z7568 u98 98),Z3199,Z3199⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z4406 u90 90) u112 112),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1304,Z5918,Z1304,Z1304⟩,⟨(R u49 Z2518 49),Z7109,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3324,Z7786,Z3324,Z3324⟩⟩,⟨⟨(R u79 Z550 79),Z4688,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1502,(R Z6228 u82 82),Z1502,Z1502⟩,⟨(R u113 Z2739 113),(R (R Z7256 u82 82) u98 98),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3616⟩,⟨⟨(R u15 Z731 15),Z5127,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1782,(R Z6496 u98 98),Z1782,Z1782⟩,⟨Z3018,Z7433,Z3018,Z3018⟩,Z3847⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4262 u86 86),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1084,(R (R Z5539 u90 90) u120 120),Z1084,Z1084⟩,⟨(R (R (R Z2264 u12 12) u36 36) u42 42),Z6959,(R (R (R Z2264 u12 12) u36 36) u42 42),(R (R (R Z2264 u12 12) u36 36) u42 42)⟩,⟨Z3221,(R Z7638 u108 108),Z3221,Z3221⟩⟩,⟨⟨(R u15 Z317 15),Z4452,(R u15 Z317 15),(R u15 Z317 15)⟩,⟨Z1371,Z6030,Z1371,Z1371⟩,⟨(R u113 Z2538 113),(R Z7173 u82 82),(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3418⟩,⟨⟨(R (R u76 Z616 76) u108 108),Z4732,(R (R u76 Z616 76) u108 108),(R (R u76 Z616 76) u108 108)⟩,⟨Z1518,(R Z6312 u98 98),Z1518,Z1518⟩,⟨(R u63 Z2808 63),(R Z7290 u82 82),(R u63 Z2808 63),(R u63 Z2808 63)⟩,Z3665⟩,⟨⟨(R u79 Z755 79),(R Z5188 u112 112),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1886,(R Z6556 u98 98),Z1886,Z1886⟩,⟨Z3074,(R (R Z7498 u24 24) u88 88),Z3074,Z3074⟩,Z3878⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4312 u86 86),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1174,(R (R Z5584 u90 90) u120 120),Z1174,Z1174⟩,⟨Z2345,Z7033,Z2345,Z2345⟩,⟨(R u127 Z3248 127),Z7684,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u1 Z424 1),Z4510,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1407,Z6094,Z1407,Z1407⟩,⟨Z2594,(R (R (R (R Z7205 u24 24) u82 82) u88 88) u98 98),Z2594,Z2594⟩,Z3496⟩,⟨⟨(R u79 Z660 79),(R (R Z4815 u72 72) u90 90),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z6368 u24 24) u88 88),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2921 49),Z7321,(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3739⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R (R (R Z5336 u86 86) u90 90) u112 112),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u104 (R u102 Z1966 102) 104),(R Z6677 u108 108),(R u104 (R u102 Z1966 102) 104),(R u104 (R u102 Z1966 102) 104)⟩,⟨Z3110,(R (R (R Z7517 u24 24) u88 88) u108 108),Z3110,Z3110⟩,(R (R Z3994 u72 72) u90 90)⟩⟩,⟨⟨⟨Z139,(R Z4358 u120 120),Z139,Z139⟩,⟨(R Z1285 u90 90),(R Z5744 u120 120),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨(R u106 Z2393 106),(R (R Z7083 u24 24) u88 88),(R u106 Z2393 106),(R u106 Z2393 106)⟩,⟨(R u63 Z3266 63),(R Z7726 u108 108),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R (R Z483 u12 12) u42 42),Z4550,(R (R Z483 u12 12) u42 42),(R (R Z483 u12 12) u42 42)⟩,⟨Z1478,Z6168,Z1478,Z1478⟩,⟨(R u20 Z2665 20),(R Z7227 u82 82),(R u20 Z2665 20),(R u20 Z2665 20)⟩,Z3564⟩,⟨⟨Z707,(R Z5077 u86 86),Z707,Z707⟩,⟨(R Z1656 u88 88),(R Z6410 u98 98),(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨Z2972,(R Z7391 u108 108),Z2972,Z2972⟩,Z3774⟩,⟨⟨(R Z967 u84 84),(R (R Z5369 u86 86) u112 112),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u106 Z2113 106),(R (R Z6795 u24 24) u88 88),(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨(R u127 Z3153 127),(R (R Z7544 u24 24) u88 88),(R u127 Z3153 127),(R u127 Z3153 127)⟩,(R Z4042 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4168,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1049,(R Z5429 u90 90),Z1049,Z1049⟩,⟨Z2199,Z6940,Z2199,Z2199⟩,⟨Z3203,Z7576,Z3203,Z3203⟩⟩,⟨⟨Z261,(R Z4413 u90 90),Z261,Z261⟩,⟨Z1308,(R (R Z5974 u24 24) u88 88),Z1308,Z1308⟩,⟨(R u113 Z2526 113),(R Z7123 u108 108),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3359,(R Z7809 u108 108),Z3359,Z3359⟩⟩,⟨⟨(R u79 Z557 79),(R Z4700 u120 120),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1506,(R (R Z6240 u24 24) u88 88),Z1506,Z1506⟩,⟨Z2750,(R Z7263 u82 82),Z2750,Z2750⟩,Z3620⟩,⟨⟨(R u79 Z742 79),(R Z5140 u103 103),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R Z1789 u36 36),Z6512,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u63 Z3037 63),Z7460,(R u63 Z3037 63),(R u63 Z3037 63)⟩,Z3858⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4272 u86 86),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1094,(R (R (R Z5562 u90 90) u103 103) u112 112),Z1094,Z1094⟩,⟨Z2303,Z6976,Z2303,Z2303⟩,⟨Z3225,(R (R Z7647 u98 98) u108 108),Z3225,Z3225⟩⟩,⟨⟨(R u79 Z343 79),(R Z4460 u120 120),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1389,(R (R Z6048 u24 24) u88 88),Z1389,Z1389⟩,⟨(R u49 Z2543 49),(R Z7177 u82 82),(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3454⟩,⟨⟨(R u15 Z622 15),(R Z4766 u72 72),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1530,(R Z6332 u108 108),Z1530,Z1530⟩,⟨(R u63 Z2826 63),Z7304,(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3684⟩,⟨⟨(R u15 Z762 15),(R (R Z5313 u86 86) u90 90),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1897,Z6588,Z1897,Z1897⟩,⟨Z3086,(R (R (R Z7502 u24 24) u88 88) u98 98),Z3086,Z3086⟩,Z3882⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4322,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R Z1180 u88 88),(R Z5660 u120 120),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2352,(R Z7044 u82 82),Z2352,Z2352⟩,⟨(R u127 Z3252 127),(R Z7688 u98 98),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4523 u103 103),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1427,Z6108,Z1427,Z1427⟩,⟨(R u49 Z2610 49),(R (R (R (R Z7210 u24 24) u82 82) u88 88) u108 108),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3512⟩,⟨⟨Z680,(R Z4853 u72 72),Z680,Z680⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R (R Z6384 u24 24) u88 88) u108 108),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2935,(R Z7333 u98 98),Z2935,Z2935⟩,Z3756⟩,⟨⟨(R u20 Z876 20),(R Z5341 u86 86),(R u20 Z876 20),(R u20 Z876 20)⟩,⟨(R Z2001 u40 40),Z6700,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R Z3120 u108 108),(R (R Z7521 u24 24) u88 88),(R Z3120 u108 108),(R Z3120 u108 108)⟩,(R Z4006 u72 72)⟩⟩,⟨⟨⟨(R u100 (R u76 Z182 76) 100),(R Z4370 u90 90),(R u100 (R u76 Z182 76) 100),(R u100 (R u76 Z182 76) 100)⟩,⟨Z1291,(R Z5748 u112 112),Z1291,Z1291⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R Z7087 u24 24) u88 88),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3270 63),(R (R Z7736 u98 98) u108 108),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u106 (R u76 Z489 76) 106),(R Z4632 u103 103),(R u106 (R u76 Z489 76) 106),(R u106 (R u76 Z489 76) 106)⟩,⟨Z1482,(R (R (R Z6178 u24 24) u82 82) u88 88),Z1482,Z1482⟩,⟨(R (R Z2695 u84 84) u120 120),(R Z7236 u82 82),(R (R Z2695 u84 84) u120 120),(R (R Z2695 u84 84) u120 120)⟩,Z3575⟩,⟨⟨Z713,(R (R Z5084 u86 86) u112 112),Z713,Z713⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6428,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R Z2988 u42 42),(R (R Z7399 u24 24) u88 88),(R Z2988 u42 42),(R Z2988 u42 42)⟩,Z3816⟩,⟨⟨(R u20 Z974 20),(R (R Z5391 u86 86) u103 103),(R u20 Z974 20),(R u20 Z974 20)⟩,⟨Z2135,(R (R Z6804 u24 24) u88 88),Z2135,Z2135⟩,⟨(R u127 Z3164 127),(R (R Z7555 u24 24) u88 88),(R u127 Z3164 127),(R u127 Z3164 127)⟩,(R Z4125 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4178 u120 120),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1070 u86 86),(R Z5521 u90 90),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2229,(R (R (R Z6949 u24 24) u88 88) u98 98),Z2229,Z2229⟩,⟨Z3212,(R Z7588 u98 98),Z3212,Z3212⟩⟩,⟨⟨(R Z273 u38 38),(R Z4420 u90 90),(R Z273 u38 38),(R Z273 u38 38)⟩,⟨Z1355,Z5988,Z1355,Z1355⟩,⟨(R u113 Z2530 113),(R (R Z7132 u98 98) u108 108),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3393,(R Z7843 u108 108),Z3393,Z3393⟩⟩,⟨⟨(R u76 Z602 76),(R (R Z4710 u112 112) u120 120),(R u76 Z602 76),(R u76 Z602 76)⟩,⟨Z1510,Z6260,Z1510,Z1510⟩,⟨Z2768,(R (R Z7278 u82 82) u108 108),Z2768,Z2768⟩,Z3637⟩,⟨⟨(R u79 Z746 79),(R Z5145 u120 120),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R Z1817 u103 103),Z6530,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u127 Z3051 127),(R Z7482 u108 108),(R u127 Z3051 127),(R u127 Z3051 127)⟩,Z3863⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4294 u86 86),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1129,(R (R Z5574 u90 90) u120 120),Z1129,Z1129⟩,⟨Z2315,Z6983,Z2315,Z2315⟩,⟨Z3229,(R Z7662 u108 108),Z3229,Z3229⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z4470,(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨Z1394,Z6058,Z1394,Z1394⟩,⟨(R u49 Z2547 49),(R (R (R Z7188 u24 24) u82 82) u88 88),(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3460⟩,⟨⟨(R u79 Z645 79),(R (R Z4787 u72 72) u86 86),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R (R Z1548 u86 86) u90 90),(R (R Z6352 u24 24) u88 88),(R (R Z1548 u86 86) u90 90),(R (R Z1548 u86 86) u90 90)⟩,⟨Z2860,(R (R (R Z7310 u24 24) u88 88) u98 98),Z2860,Z2860⟩,Z3701⟩,⟨⟨(R u79 (R u76 Z785 76) 79),(R Z5325 u86 86),(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨(R Z1923 u103 103),Z6616,(R Z1923 u103 103),(R Z1923 u103 103)⟩,⟨Z3092,(R (R Z7508 u24 24) u88 88),Z3092,Z3092⟩,Z3886⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4338 u103 103),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1241,(R Z5727 u103 103),Z1241,Z1241⟩,⟨(R u106 (R u102 Z2379 102) 106),(R (R Z7054 u24 24) u88 88),(R u106 (R u102 Z2379 102) 106),(R u106 (R u102 Z2379 102) 106)⟩,⟨(R u127 Z3257 127),Z7704,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u65 Z447 65),Z4534,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1447,Z6120,Z1447,Z1447⟩,⟨(R u113 Z2632 113),(R (R (R Z7214 u24 24) u82 82) u88 88),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3528⟩,⟨⟨Z691,(R Z4858 u72 72),Z691,Z691⟩,⟨Z1629,(R (R Z6391 u24 24) u88 88),Z1629,Z1629⟩,⟨(R u113 Z2947 113),Z7339,(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z3761⟩,⟨⟨(R u20 Z922 20),(R Z5352 u86 86),(R u20 Z922 20),(R u20 Z922 20)⟩,⟨Z2096,(R (R Z6734 u24 24) u88 88),Z2096,Z2096⟩,⟨Z3124,(R (R (R Z7527 u24 24) u88 88) u98 98),Z3124,Z3124⟩,(R Z4026 u72 72)⟩⟩,⟨⟨⟨(R u1 Z211 1),(R Z4377 u90 90),(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1295,(R (R Z5833 u103 103) u112 112),Z1295,Z1295⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R Z7092 u24 24) u88 88),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3274 63),(R (R Z7754 u98 98) u108 108),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u106 (R u76 Z500 76) 106),(R (R Z4640 u103 103) u120 120),(R u106 (R u76 Z500 76) 106),(R u106 (R u76 Z500 76) 106)⟩,⟨Z1493,(R Z6188 u82 82),Z1493,Z1493⟩,⟨(R u49 Z2712 49),(R Z7244 u82 82),(R u49 Z2712 49),(R u49 Z2712 49)⟩,Z3589⟩,⟨⟨Z718,(R Z5103 u90 90),Z718,Z718⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6446,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2992,(R (R Z7408 u24 24) u88 88),Z2992,Z2992⟩,Z3827⟩,⟨⟨(R u20 Z984 20),(R (R Z5405 u86 86) u120 120),(R u20 Z984 20),(R u20 Z984 20)⟩,⟨(R u106 Z2181 106),Z6838,(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨Z3177,(R (R (R Z7559 u24 24) u88 88) u108 108),Z3177,Z3177⟩,Z4130⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4188,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1075,(R (R Z5534 u90 90) u103 103),Z1075,Z1075⟩,⟨(R Z2238 u108 108),(R (R Z6955 u24 24) u88 88),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3216,Z7622,Z3216,Z3216⟩⟩,⟨⟨Z300,(R Z4438 u103 103),Z300,Z300⟩,⟨Z1364,(R Z6012 u108 108),Z1364,Z1364⟩,⟨(R u113 Z2534 113),(R Z7158 u108 108),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3403⟩,⟨⟨(R u76 Z612 76),(R Z4720 u112 112),(R u76 Z612 76),(R u76 Z612 76)⟩,⟨Z1514,Z6288,Z1514,Z1514⟩,⟨(R u102 Z2787 102),(R (R Z7284 u82 82) u108 108),(R u102 Z2787 102),(R u102 Z2787 102)⟩,Z3644⟩,⟨⟨(R u79 Z750 79),Z5178,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u104 (R u100 Z1863 100) 104),(R Z6545 u98 98),(R u104 (R u100 Z1863 100) 104),(R u104 (R u100 Z1863 100) 104)⟩,⟨(R u127 Z3062 127),(R (R Z7493 u24 24) u88 88),(R u127 Z3062 127),(R u127 Z3062 127)⟩,Z3873⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4302 u86 86) u120 120),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1154 u24 24),(R Z5580 u90 90),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2339,Z7003,Z2339,Z2339⟩,⟨(R u63 Z3238 63),(R Z7678 u108 108),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u1 Z408 1),(R Z4498 u112 112),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u20 Z1399 20),Z6080,(R u20 Z1399 20),(R u20 Z1399 20)⟩,⟨(R u49 Z2551 49),(R Z7199 u82 82),(R u49 Z2551 49),(R u49 Z2551 49)⟩,Z3488⟩,⟨⟨(R u79 Z656 79),(R (R (R Z4795 u72 72) u86 86) u112 112),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R (R Z1552 u86 86) u90 90),(R (R Z6359 u24 24) u88 88),(R (R Z1552 u86 86) u90 90),(R (R Z1552 u86 86) u90 90)⟩,⟨(R (R Z2885 u24 24) u40 40),(R (R Z7317 u24 24) u88 88),(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩,Z3729⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R (R Z5329 u86 86) u90 90),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u102 Z1959 102),Z6668,(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨Z3099,(R (R (R Z7512 u24 24) u88 88) u98 98),Z3099,Z3099⟩,(R Z3980 u72 72)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4348,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1273,(R Z5731 u103 103),Z1273,Z1273⟩,⟨(R u102 Z2383 102),Z7073,(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨(R u127 Z3261 127),Z7721,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z455,(R Z4542 u120 120),Z455,Z455⟩,⟨Z1465,Z6148,Z1465,Z1465⟩,⟨(R u113 Z2636 113),(R Z7221 u82 82),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3543⟩,⟨⟨Z697,(R Z5073 u86 86),Z697,Z697⟩,⟨Z1645,(R (R Z6400 u24 24) u88 88),Z1645,Z1645⟩,⟨(R u113 Z2956 113),Z7350,(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z3765⟩,⟨⟨Z960,(R Z5362 u86 86),Z960,Z960⟩,⟨(R Z2107 u42 42),Z6768,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u63 Z3136 63),(R (R Z7533 u24 24) u88 88),(R u63 Z3136 63),(R u63 Z3136 63)⟩,(R (R Z4034 u72 72) u112 112)⟩⟩,⟨⟨⟨(R u65 Z226 65),(R (R Z4392 u90 90) u103 103),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1299,(R Z5871 u112 112),Z1299,Z1299⟩,⟨(R Z2479 u40 40),Z7101,(R Z2479 u40 40),(R Z2479 u40 40)⟩,⟨Z3317,(R Z7766 u98 98),Z3317,Z3317⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),(R Z4648 u103 103),(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨Z1497,(R Z6204 u82 82),Z1497,Z1497⟩,⟨(R u113 Z2731 113),(R (R Z7251 u82 82) u98 98),(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3596⟩,⟨⟨Z722,(R (R Z5111 u90 90) u112 112),Z722,Z722⟩,⟨(R (R Z1735 u36 36) u38 38),(R Z6476 u108 108),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u106 Z3003 106),Z7426,(R u106 Z3003 106),(R u106 Z3003 106)⟩,Z3831⟩,⟨⟨(R (R u20 Z991 20) u24 24),(R Z5410 u86 86),(R (R u20 Z991 20) u24 24),(R (R u20 Z991 20) u24 24)⟩,⟨(R u106 (R Z2187 u98 98) 106),Z6895,(R u106 (R Z2187 u98 98) 106),(R u106 (R Z2187 u98 98) 106)⟩,⟨Z3195,(R (R Z7563 u24 24) u88 88),Z3195,Z3195⟩,Z4138⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4148,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1027,(R (R Z5415 u86 86) u120 120),Z1027,Z1027⟩,⟨Z2193,(R (R Z6918 u24 24) u88 88),Z2193,Z2193⟩,⟨Z3200,Z7569,Z3200,Z3200⟩⟩,⟨⟨(R u65 Z238 65),(R (R Z4408 u90 90) u112 112),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1305,(R Z5962 u82 82),Z1305,Z1305⟩,⟨(R u49 Z2520 49),Z7112,(R u49 Z2520 49),(R u49 Z2520 49)⟩,⟨Z3327,(R Z7790 u108 108),Z3327,Z3327⟩⟩,⟨⟨(R u79 Z551 79),Z4692,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1503,(R Z6232 u82 82),Z1503,Z1503⟩,⟨(R u113 Z2743 113),(R Z7257 u82 82),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3617⟩,⟨⟨(R u15 Z732 15),(R Z5135 u120 120),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1783,Z6497,Z1783,Z1783⟩,⟨(R u63 Z3024 63),(R Z7444 u98 98),(R u63 Z3024 63),(R u63 Z3024 63)⟩,Z3848⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4264 u86 86),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1085,(R Z5540 u90 90),Z1085,Z1085⟩,⟨(R (R (R Z2266 u12 12) u36 36) u42 42),Z6962,(R (R (R Z2266 u12 12) u36 36) u42 42),(R (R (R Z2266 u12 12) u36 36) u42 42)⟩,⟨Z3222,Z7639,Z3222,Z3222⟩⟩,⟨⟨(R u15 Z318 15),(R Z4454 u112 112),(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1376,(R Z6036 u82 82),Z1376,Z1376⟩,⟨(R u113 Z2540 113),(R (R (R Z7174 u24 24) u82 82) u88 88),(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3420⟩,⟨⟨(R (R u76 Z617 76) u108 108),(R (R Z4752 u72 72) u86 86),(R (R u76 Z617 76) u108 108),(R (R u76 Z617 76) u108 108)⟩,⟨Z1519,Z6316,Z1519,Z1519⟩,⟨(R u63 Z2811 63),(R Z7291 u82 82),(R u63 Z2811 63),(R u63 Z2811 63)⟩,Z3666⟩,⟨⟨(R u79 Z757 79),(R Z5189 u112 112),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R Z1893 u38 38),(R Z6566 u98 98),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨Z3079,(R (R Z7499 u24 24) u88 88),Z3079,Z3079⟩,Z3879⟩⟩,⟨⟨⟨Z88,(R Z4314 u90 90),Z88,Z88⟩,⟨(R Z1176 u88 88),(R Z5586 u90 90),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2347,(R (R (R Z7039 u24 24) u82 82) u88 88),Z2347,Z2347⟩,⟨(R u127 Z3249 127),Z7685,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u1 Z426 1),Z4512,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u20 Z1409 20),Z6098,(R u20 Z1409 20),(R u20 Z1409 20)⟩,⟨(R u49 Z2597 49),(R (R (R Z7206 u24 24) u82 82) u88 88),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3498⟩,⟨⟨Z669,(R (R Z4820 u72 72) u90 90),Z669,Z669⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R Z6378 u24 24) u88 88),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2927 49),(R Z7327 u108 108),(R u49 Z2927 49),(R u49 Z2927 49)⟩,Z3742⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R (R (R Z5337 u86 86) u90 90) u120 120),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u102 (R Z1975 u98 98) 102),(R Z6681 u108 108),(R u102 (R Z1975 u98 98) 102),(R u102 (R Z1975 u98 98) 102)⟩,⟨Z3112,(R (R Z7518 u24 24) u88 88),Z3112,Z3112⟩,(R (R Z3996 u72 72) u90 90)⟩⟩,⟨⟨⟨Z141,Z4362,Z141,Z141⟩,⟨(R Z1286 u90 90),Z5745,(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R u102 Z2394 102),(R (R Z7084 u24 24) u88 88),(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨(R u63 Z3267 63),Z7729,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R Z484 u42 42),Z4552,(R Z484 u42 42),(R Z484 u42 42)⟩,⟨Z1479,(R Z6172 u82 82),Z1479,Z1479⟩,⟨(R Z2668 u36 36),(R Z7232 u82 82),(R Z2668 u36 36),(R Z2668 u36 36)⟩,Z3566⟩,⟨⟨Z708,(R (R Z5080 u86 86) u103 103),Z708,Z708⟩,⟨(R Z1657 u88 88),(R Z6412 u98 98),(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨Z2978,Z7395,Z2978,Z2978⟩,Z3794⟩,⟨⟨Z969,(R (R Z5370 u86 86) u120 120),Z969,Z969⟩,⟨(R u106 Z2115 106),(R (R (R Z6796 u24 24) u88 88) u98 98),(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨(R u127 Z3154 127),(R (R Z7545 u24 24) u88 88),(R u127 Z3154 127),(R u127 Z3154 127)⟩,(R Z4044 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4172,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1063,Z5463,Z1063,Z1063⟩,⟨Z2203,(R (R Z6946 u24 24) u88 88),Z2203,Z2203⟩,⟨Z3208,Z7577,Z3208,Z3208⟩⟩,⟨⟨(R Z270 u38 38),(R Z4414 u90 90),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1310,(R (R Z5976 u24 24) u88 88),Z1310,Z1310⟩,⟨(R u113 Z2527 113),Z7127,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3372,(R Z7811 u108 108),Z3372,Z3372⟩⟩,⟨⟨(R u76 Z593 76),Z4704,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1507,Z6244,Z1507,Z1507⟩,⟨Z2753,(R Z7264 u82 82),Z2753,Z2753⟩,Z3632⟩,⟨⟨(R u79 Z743 79),Z5142,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u100 Z1799 100),(R Z6516 u108 108),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u127 Z3045 127),Z7477,(R u127 Z3045 127),(R u127 Z3045 127)⟩,Z3859⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4282 u86 86) u103 103),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1095,(R (R Z5564 u90 90) u103 103),Z1095,Z1095⟩,⟨Z2304,Z6978,Z2304,Z2304⟩,⟨Z3226,Z7652,Z3226,Z3226⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z4464,(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨Z1390,Z6050,Z1390,Z1390⟩,⟨(R u49 Z2544 49),(R (R Z7183 u82 82) u108 108),(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3455⟩,⟨⟨(R u15 Z630 15),(R (R Z4784 u72 72) u86 86),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1536,Z6336,Z1536,Z1536⟩,⟨(R u127 Z2847 127),(R (R Z7307 u24 24) u88 88),(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3686⟩,⟨⟨(R u15 Z766 15),(R (R Z5319 u86 86) u103 103),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u102 Z1905 102),Z6600,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨Z3087,(R (R Z7504 u24 24) u88 88),Z3087,Z3087⟩,Z3883⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4326,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1181,Z5661,Z1181,Z1181⟩,⟨Z2358,(R Z7047 u82 82),Z2358,Z2358⟩,⟨(R u127 Z3253 127),(R Z7691 u98 98),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4524 u103 103),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u76 Z1430 76),(R (R Z6114 u24 24) u88 88),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u113 Z2621 113),(R (R (R Z7211 u24 24) u82 82) u88 88),(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3517⟩,⟨⟨Z688,(R Z4854 u72 72),Z688,Z688⟩,⟨Z1606,(R (R Z6388 u24 24) u88 88),Z1606,Z1606⟩,⟨(R u113 Z2940 113),Z7335,(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z3758⟩,⟨⟨(R u20 Z878 20),(R (R Z5348 u86 86) u112 112),(R u20 Z878 20),(R u20 Z878 20)⟩,⟨(R Z2002 u40 40),Z6712,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R Z3121 u108 108),(R (R (R Z7522 u24 24) u88 88) u98 98),(R Z3121 u108 108),(R Z3121 u108 108)⟩,(R Z4008 u72 72)⟩⟩,⟨⟨⟨Z194,(R Z4372 u90 90),Z194,Z194⟩,⟨Z1292,(R Z5749 u112 112),Z1292,Z1292⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R Z7089 u24 24) u88 88),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3271 63),(R Z7740 u98 98),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u106 Z492 106),(R (R Z4634 u103 103) u112 112),(R u106 Z492 106),(R u106 Z492 106)⟩,⟨Z1483,(R (R (R Z6180 u24 24) u82 82) u88 88),Z1483,Z1483⟩,⟨Z2700,(R Z7237 u82 82),Z2700,Z2700⟩,Z3577⟩,⟨⟨Z714,(R (R Z5085 u86 86) u120 120),Z714,Z714⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z6432 u108 108),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R Z2989 u42 42),(R (R Z7400 u24 24) u88 88),(R Z2989 u42 42),(R Z2989 u42 42)⟩,Z3817⟩,⟨⟨(R u20 Z978 20),(R (R (R Z5394 u86 86) u103 103) u120 120),(R u20 Z978 20),(R u20 Z978 20)⟩,⟨(R u106 Z2168 106),(R (R Z6805 u24 24) u88 88),(R u106 Z2168 106),(R u106 Z2168 106)⟩,⟨(R u127 Z3165 127),(R (R Z7556 u24 24) u88 88),(R u127 Z3165 127),(R u127 Z3165 127)⟩,(R Z4126 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4180 u120 120),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1071 u86 86),(R (R Z5529 u90 90) u120 120),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z2230,(R (R Z6951 u24 24) u88 88),Z2230,Z2230⟩,⟨Z3213,(R Z7591 u98 98),Z3213,Z3213⟩⟩,⟨⟨(R u102 Z282 102),Z4424,(R u102 Z282 102),(R u102 Z282 102)⟩,⟨Z1356,(R Z5992 u98 98),Z1356,Z1356⟩,⟨(R u113 Z2531 113),Z7137,(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3395⟩,⟨⟨(R u76 Z603 76),(R (R Z4712 u112 112) u120 120),(R u76 Z603 76),(R u76 Z603 76)⟩,⟨Z1511,Z6264,Z1511,Z1511⟩,⟨Z2771,(R Z7281 u82 82),Z2771,Z2771⟩,Z3639⟩,⟨⟨(R u79 Z747 79),Z5146,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u104 (R u100 Z1850 100) 104),Z6532,(R u104 (R u100 Z1850 100) 104),(R u104 (R u100 Z1850 100) 104)⟩,⟨(R u127 Z3056 127),(R (R Z7489 u24 24) u88 88),(R u127 Z3056 127),(R u127 Z3056 127)⟩,Z3864⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4296 u86 86),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1141,(R Z5575 u90 90),Z1141,Z1141⟩,⟨Z2318,Z6986,Z2318,Z2318⟩,⟨(R u63 Z3232 63),Z7665,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z4472,(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨Z1395,(R Z6064 u98 98),Z1395,Z1395⟩,⟨(R u49 Z2548 49),(R Z7193 u82 82),(R u49 Z2548 49),(R u49 Z2548 49)⟩,Z3462⟩,⟨⟨(R u79 Z646 79),(R (R Z4788 u72 72) u86 86),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R Z1549 u90 90),(R (R Z6354 u24 24) u88 88),(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨(R (R Z2882 u24 24) u40 40),(R (R Z7314 u24 24) u88 88),(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩,Z3703⟩,⟨⟨(R u79 Z787 79),(R Z5326 u86 86),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u104 (R u102 Z1952 102) 104),Z6628,(R u104 (R u102 Z1952 102) 104),(R u104 (R u102 Z1952 102) 104)⟩,⟨Z3093,(R (R Z7509 u24 24) u88 88),Z3093,Z3093⟩,(R Z3918 u90 90)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4339 u103 103),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1248,(R (R Z5728 u103 103) u112 112),Z1248,Z1248⟩,⟨(R u106 Z2380 106),Z7057,(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨(R u127 Z3258 127),Z7706,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u65 Z449 65),Z4536,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1452,Z6126,Z1452,Z1452⟩,⟨(R u113 Z2633 113),(R Z7215 u82 82),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3536⟩,⟨⟨Z692,(R Z4896 u72 72),Z692,Z692⟩,⟨(R Z1630 u24 24),(R (R Z6392 u24 24) u88 88),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u113 Z2952 113),Z7341,(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z3762⟩,⟨⟨Z934,(R (R Z5359 u86 86) u112 112),Z934,Z934⟩,⟨Z2099,(R (R (R Z6750 u24 24) u82 82) u88 88),Z2099,Z2099⟩,⟨(R u63 Z3125 63),(R (R (R Z7528 u24 24) u88 88) u98 98),(R u63 Z3125 63),(R u63 Z3125 63)⟩,(R Z4028 u72 72)⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z4378 u90 90),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1296,Z5855,Z1296,Z1296⟩,⟨(R Z2475 u40 40),(R (R Z7093 u24 24) u88 88),(R Z2475 u40 40),(R Z2475 u40 40)⟩,⟨(R u127 Z3291 127),(R Z7758 u98 98),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u106 Z503 106),(R Z4642 u103 103),(R u106 Z503 106),(R u106 Z503 106)⟩,⟨Z1494,(R Z6192 u82 82),Z1494,Z1494⟩,⟨(R u49 Z2717 49),(R Z7245 u82 82),(R u49 Z2717 49),(R u49 Z2717 49)⟩,Z3591⟩,⟨⟨Z719,(R Z5104 u90 90),Z719,Z719⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6448,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u106 Z2994 106),(R (R Z7409 u24 24) u88 88),(R u106 Z2994 106),(R u106 Z2994 106)⟩,Z3828⟩,⟨⟨(R u20 Z985 20),(R Z5407 u86 86),(R u20 Z985 20),(R u20 Z985 20)⟩,⟨(R (R u106 (R Z2183 u98 98) 106) u108 108),Z6882,(R (R u106 (R Z2183 u98 98) 106) u108 108),(R (R u106 (R Z2183 u98 98) 106) u108 108)⟩,⟨Z3184,(R (R (R Z7560 u24 24) u88 88) u108 108),Z3184,Z3184⟩,Z4132⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4254 u86 86),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1081,(R Z5536 u90 90),Z1081,Z1081⟩,⟨(R Z2240 u108 108),(R (R Z6956 u24 24) u88 88),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3218,(R Z7624 u108 108),Z3218,Z3218⟩⟩,⟨⟨(R u15 Z308 15),Z4446,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1366,Z6016,Z1366,Z1366⟩,⟨(R u113 Z2535 113),(R Z7163 u108 108),(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3412⟩,⟨⟨(R (R u76 Z613 76) u108 108),(R Z4724 u120 120),(R (R u76 Z613 76) u108 108),(R (R u76 Z613 76) u108 108)⟩,⟨Z1515,Z6292,Z1515,Z1515⟩,⟨(R u102 Z2796 102),(R (R Z7285 u82 82) u108 108),(R u102 Z2796 102),(R u102 Z2796 102)⟩,Z3647⟩,⟨⟨(R u79 Z751 79),(R Z5183 u112 112),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R (R u100 (R Z1868 u98 98) 100) u108 108),(R Z6548 u98 98),(R (R u100 (R Z1868 u98 98) 100) u108 108),(R (R u100 (R Z1868 u98 98) 100) u108 108)⟩,⟨(R u127 Z3063 127),(R (R Z7495 u24 24) u88 88),(R u127 Z3063 127),(R u127 Z3063 127)⟩,Z3874⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4304 u86 86) u120 120),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1167,(R (R (R Z5581 u90 90) u112 112) u120 120),Z1167,Z1167⟩,⟨Z2342,Z7008,Z2342,Z2342⟩,⟨(R u63 Z3240 63),(R Z7679 u108 108),(R u63 Z3240 63),(R u63 Z3240 63)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4500 u112 112),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1401,(R Z6081 u108 108),Z1401,Z1401⟩,⟨(R u113 Z2568 113),(R (R (R Z7202 u24 24) u82 82) u88 88),(R u113 Z2568 113),(R u113 Z2568 113)⟩,Z3491⟩,⟨⟨(R u79 Z657 79),(R (R (R Z4796 u72 72) u86 86) u120 120),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z6360 u24 24) u88 88),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2912,(R (R Z7318 u24 24) u88 88),Z2912,Z2912⟩,Z3732⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R (R Z5332 u86 86) u90 90) u103 103),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u102 Z1960 102),Z6669,(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨Z3101,(R (R Z7513 u24 24) u88 88),Z3101,Z3101⟩,(R (R Z3986 u72 72) u86 86)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4350,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1274,Z5741,Z1274,Z1274⟩,⟨Z2384,Z7076,Z2384,Z2384⟩,⟨(R u127 Z3263 127),Z7722,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z459,(R Z4544 u120 120),Z459,Z459⟩,⟨Z1469,(R Z6152 u108 108),Z1469,Z1469⟩,⟨Z2645,(R (R Z7222 u82 82) u108 108),Z2645,Z2645⟩,Z3553⟩,⟨⟨Z702,(R (R Z5074 u86 86) u90 90),Z702,Z702⟩,⟨(R Z1653 u88 88),Z6404,(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R u113 Z2958 113),Z7352,(R u113 Z2958 113),(R u113 Z2958 113)⟩,Z3769⟩,⟨⟨(R Z964 u84 84),(R (R Z5365 u86 86) u103 103),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R Z2108 u42 42),Z6778,(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u63 Z3140 63),(R (R Z7536 u24 24) u88 88),(R u63 Z3140 63),(R u63 Z3140 63)⟩,(R (R Z4036 u72 72) u112 112)⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z4400 u90 90),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1301,(R Z5886 u82 82),Z1301,Z1301⟩,⟨(R u49 Z2510 49),(R Z7102 u108 108),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3318,(R Z7767 u98 98),Z3318,Z3318⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z4676,(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨Z1499,(R Z6212 u82 82),Z1499,Z1499⟩,⟨(R u113 Z2732 113),(R (R (R Z7252 u82 82) u98 98) u108 108),(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3613⟩,⟨⟨Z723,(R (R Z5112 u90 90) u120 120),Z723,Z723⟩,⟨(R (R Z1736 u36 36) u42 42),Z6480,(R (R Z1736 u36 36) u42 42),(R (R Z1736 u36 36) u42 42)⟩,⟨(R u106 Z3005 106),Z7428,(R u106 Z3005 106),(R u106 Z3005 106)⟩,Z3832⟩,⟨⟨(R (R u20 Z995 20) u24 24),(R Z5411 u86 86),(R (R u20 Z995 20) u24 24),(R (R u20 Z995 20) u24 24)⟩,⟨(R (R u106 (R Z2188 u98 98) 106) u108 108),(R (R (R Z6903 u24 24) u82 82) u88 88),(R (R u106 (R Z2188 u98 98) 106) u108 108),(R (R u106 (R Z2188 u98 98) 106) u108 108)⟩,⟨Z3196,(R (R Z7564 u24 24) u88 88),Z3196,Z3196⟩,Z4140⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z4158 u103 103),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1046,(R (R Z5416 u86 86) u120 120),Z1046,Z1046⟩,⟨Z2197,(R (R Z6932 u24 24) u88 88),Z2197,Z2197⟩,⟨Z3201,Z7572,Z3201,Z3201⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z4410 u90 90) u120 120),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1306,(R Z5964 u82 82),Z1306,Z1306⟩,⟨(R u49 Z2524 49),(R Z7113 u108 108),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3347,Z7807,Z3347,Z3347⟩⟩,⟨⟨(R u79 Z555 79),(R Z4696 u112 112),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1504,Z6236,Z1504,Z1504⟩,⟨(R u113 Z2744 113),(R Z7259 u82 82),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3618⟩,⟨⟨(R u15 Z734 15),Z5136,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R Z1787 u36 36),Z6500,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u63 Z3025 63),(R Z7447 u98 98),(R u63 Z3025 63),(R u63 Z3025 63)⟩,Z3849⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4266 u86 86),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1086,(R Z5541 u90 90),Z1086,Z1086⟩,⟨(R (R (R Z2268 u12 12) u36 36) u42 42),Z6965,(R (R (R Z2268 u12 12) u36 36) u42 42),(R (R (R Z2268 u12 12) u36 36) u42 42)⟩,⟨Z3223,(R Z7643 u98 98),Z3223,Z3223⟩⟩,⟨⟨(R u15 Z320 15),(R Z4456 u112 112),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1382,Z6042,Z1382,Z1382⟩,⟨Z2541,(R Z7175 u82 82),Z2541,Z2541⟩,Z3451⟩,⟨⟨Z618,(R Z4757 u72 72),Z618,Z618⟩,⟨Z1520,Z6320,Z1520,Z1520⟩,⟨(R u63 Z2814 63),(R Z7292 u82 82),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3670⟩,⟨⟨(R u15 Z760 15),(R Z5190 u120 120),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R Z1894 u38 38),(R Z6568 u98 98),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z3083,(R (R Z7500 u24 24) u88 88),Z3083,Z3083⟩,Z3880⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4316 u90 90),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1177 u88 88),Z5606,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2348,(R Z7040 u82 82),Z2348,Z2348⟩,⟨(R u127 Z3250 127),Z7686,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z429,(R Z4521 u103 103),Z429,Z429⟩,⟨(R u20 Z1412 20),Z6100,(R u20 Z1412 20),(R u20 Z1412 20)⟩,⟨(R u49 Z2598 49),(R (R (R Z7207 u24 24) u82 82) u88 88),(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3508⟩,⟨⟨Z671,(R (R (R Z4822 u72 72) u90 90) u112 112),Z671,Z671⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z6380 u24 24) u88 88),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2930 49),Z7331,(R u49 Z2930 49),(R u49 Z2930 49)⟩,Z3745⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R (R Z5338 u86 86) u90 90),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1989,(R Z6684 u108 108),Z1989,Z1989⟩,⟨Z3115,(R (R Z7519 u24 24) u88 88),Z3115,Z3115⟩,(R Z4000 u72 72)⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),Z4364,(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,⟨Z1287,Z5746,Z1287,Z1287⟩,⟨Z2401,(R (R (R Z7085 u24 24) u88 88) u98 98),Z2401,Z2401⟩,⟨(R u63 Z3268 63),(R Z7733 u98 98),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R (R Z485 u12 12) u42 42),(R Z4626 u103 103),(R (R Z485 u12 12) u42 42),(R (R Z485 u12 12) u42 42)⟩,⟨Z1480,(R Z6176 u82 82),Z1480,Z1480⟩,⟨(R u100 Z2681 100),(R (R Z7233 u82 82) u108 108),(R u100 Z2681 100),(R u100 Z2681 100)⟩,Z3572⟩,⟨⟨Z709,(R Z5082 u86 86),Z709,Z709⟩,⟨Z1659,Z6416,Z1659,Z1659⟩,⟨Z2983,Z7396,Z2983,Z2983⟩,Z3810⟩,⟨⟨(R u20 Z972 20),(R Z5371 u86 86),(R u20 Z972 20),(R u20 Z972 20)⟩,⟨(R u106 Z2116 106),(R (R (R Z6801 u24 24) u88 88) u108 108),(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨(R u127 Z3162 127),(R (R (R Z7552 u24 24) u88 88) u108 108),(R u127 Z3162 127),(R u127 Z3162 127)⟩,(R Z4046 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4174 u112 112),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1064,(R Z5510 u90 90),Z1064,Z1064⟩,⟨Z2204,(R (R Z6947 u24 24) u88 88),Z2204,Z2204⟩,⟨Z3209,(R Z7583 u108 108),Z3209,Z3209⟩⟩,⟨⟨(R Z271 u38 38),(R Z4416 u90 90),(R Z271 u38 38),(R Z271 u38 38)⟩,⟨Z1311,Z5980,Z1311,Z1311⟩,⟨(R u113 Z2528 113),(R Z7128 u98 98),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3380,(R Z7834 u108 108),Z3380,Z3380⟩⟩,⟨⟨(R u76 Z594 76),Z4706,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨Z1508,Z6252,Z1508,Z1508⟩,⟨Z2755,(R Z7266 u82 82),Z2755,Z2755⟩,Z3633⟩,⟨⟨(R u79 Z744 79),Z5143,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u100 Z1800 100),Z6520,(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u127 Z3049 127),Z7478,(R u127 Z3049 127),(R u127 Z3049 127)⟩,Z3860⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4284 u86 86) u103 103),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1096,(R Z5572 u90 90),Z1096,Z1096⟩,⟨Z2312,Z6980,Z2312,Z2312⟩,⟨Z3227,Z7659,Z3227,Z3227⟩⟩,⟨⟨Z364,Z4466,Z364,Z364⟩,⟨Z1392,Z6052,Z1392,Z1392⟩,⟨(R u49 Z2545 49),(R Z7186 u82 82),(R u49 Z2545 49),(R u49 Z2545 49)⟩,Z3456⟩,⟨⟨(R u15 Z631 15),(R (R (R Z4785 u72 72) u86 86) u90 90),(R u15 Z631 15),(R u15 Z631 15)⟩,⟨Z1542,Z6344,Z1542,Z1542⟩,⟨(R u127 Z2850 127),(R (R Z7308 u24 24) u88 88),(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3688⟩,⟨⟨(R u15 Z767 15),(R (R Z5323 u86 86) u112 112),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u102 Z1906 102),Z6608,(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨Z3088,(R (R Z7506 u24 24) u88 88),Z3088,Z3088⟩,Z3884⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4328,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1235,Z5662,Z1235,Z1235⟩,⟨Z2364,(R (R Z7048 u82 82) u108 108),Z2364,Z2364⟩,⟨(R u127 Z3254 127),(R (R Z7692 u98 98) u108 108),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u65 Z441 65),Z4530,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u76 Z1439 76),(R (R Z6116 u24 24) u88 88),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u113 Z2622 113),(R (R (R Z7212 u24 24) u82 82) u88 88),(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3524⟩,⟨⟨Z689,(R (R Z4855 u72 72) u112 112),Z689,Z689⟩,⟨(R Z1627 u24 24),(R (R Z6389 u24 24) u88 88),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u113 Z2943 113),Z7337,(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z3759⟩,⟨⟨Z889,(R (R Z5349 u86 86) u120 120),Z889,Z889⟩,⟨Z2083,(R (R Z6717 u24 24) u88 88),Z2083,Z2083⟩,⟨(R Z3122 u108 108),(R (R (R Z7525 u24 24) u88 88) u98 98),(R Z3122 u108 108),(R Z3122 u108 108)⟩,(R (R Z4018 u72 72) u103 103)⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z4374 u90 90),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1293,(R Z5751 u120 120),Z1293,Z1293⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R (R Z7090 u24 24) u88 88) u108 108),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3272 63),(R Z7742 u98 98),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u76 Z496 76),(R (R Z4636 u103 103) u112 112),(R u76 Z496 76),(R u76 Z496 76)⟩,⟨Z1490,(R Z6184 u82 82),Z1490,Z1490⟩,⟨(R u49 Z2706 49),(R Z7239 u82 82),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3578⟩,⟨⟨Z716,(R Z5086 u86 86),Z716,Z716⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6436,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R Z2990 u42 42),(R (R (R Z7401 u24 24) u88 88) u98 98),(R Z2990 u42 42),(R Z2990 u42 42)⟩,Z3823⟩,⟨⟨(R u20 Z979 20),(R (R Z5395 u86 86) u103 103),(R u20 Z979 20),(R u20 Z979 20)⟩,⟨(R u106 Z2169 106),Z6812,(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨(R u127 Z3166 127),(R (R (R Z7557 u24 24) u88 88) u108 108),(R u127 Z3166 127),(R u127 Z3166 127)⟩,(R Z4127 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4184,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1072 u86 86),(R Z5530 u90 90),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R Z2236 u108 108),(R (R Z6953 u24 24) u88 88),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3214,(R (R Z7592 u98 98) u108 108),Z3214,Z3214⟩⟩,⟨⟨(R u102 Z291 102),Z4426,(R u102 Z291 102),(R u102 Z291 102)⟩,⟨Z1361,Z6000,Z1361,Z1361⟩,⟨(R u113 Z2532 113),Z7146,(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3397⟩,⟨⟨(R u76 Z605 76),(R Z4716 u112 112),(R u76 Z605 76),(R u76 Z605 76)⟩,⟨Z1512,Z6272,Z1512,Z1512⟩,⟨(R Z2776 u38 38),(R Z7282 u82 82),(R Z2776 u38 38),(R Z2776 u38 38)⟩,Z3641⟩,⟨⟨(R u79 Z748 79),Z5147,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u104 (R u100 Z1851 100) 104),(R Z6536 u98 98),(R u104 (R u100 Z1851 100) 104),(R u104 (R u100 Z1851 100) 104)⟩,⟨(R u127 Z3057 127),(R (R Z7490 u24 24) u88 88),(R u127 Z3057 127),(R u127 Z3057 127)⟩,Z3866⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4298 u86 86) u112 112),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1142,(R (R Z5577 u90 90) u112 112),Z1142,Z1142⟩,⟨Z2319,(R Z6992 u98 98),Z2319,Z2319⟩,⟨(R u63 Z3234 63),(R Z7673 u108 108),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),(R Z4482 u103 103),(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨(R u20 Z1396 20),Z6070,(R u20 Z1396 20),(R u20 Z1396 20)⟩,⟨(R u49 Z2549 49),(R Z7196 u82 82),(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3464⟩,⟨⟨(R u79 Z647 79),(R (R Z4793 u72 72) u86 86),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R Z1550 u86 86),(R (R Z6356 u24 24) u88 88),(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨(R (R Z2883 u24 24) u40 40),(R (R (R Z7315 u24 24) u88 88) u108 108),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩,Z3719⟩,⟨⟨(R u79 (R u76 Z790 76) 79),(R (R Z5327 u86 86) u90 90),(R u79 (R u76 Z790 76) 79),(R u79 (R u76 Z790 76) 79)⟩,⟨(R u104 (R u102 Z1953 102) 104),(R Z6656 u108 108),(R u104 (R u102 Z1953 102) 104),(R u104 (R u102 Z1953 102) 104)⟩,⟨Z3094,(R (R Z7510 u24 24) u88 88),Z3094,Z3094⟩,(R Z3958 u112 112)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4340 u103 103),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1259,(R (R Z5729 u103 103) u120 120),Z1259,Z1259⟩,⟨(R u106 Z2381 106),(R Z7063 u108 108),(R u106 Z2381 106),(R u106 Z2381 106)⟩,⟨(R u127 Z3259 127),(R Z7707 u108 108),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4538 u112 112),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1457,(R Z6132 u98 98),Z1457,Z1457⟩,⟨(R u113 Z2634 113),(R Z7216 u82 82),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3540⟩,⟨⟨Z694,(R (R Z4899 u72 72) u112 112),Z694,Z694⟩,⟨(R Z1631 u24 24),(R (R Z6394 u24 24) u88 88),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u113 Z2953 113),(R Z7343 u98 98),(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z3763⟩,⟨⟨Z935,(R (R Z5360 u86 86) u120 120),Z935,Z935⟩,⟨(R Z2104 u42 42),(R Z6753 u82 82),(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R u63 Z3127 63),(R (R (R Z7529 u24 24) u88 88) u98 98),(R u63 Z3127 63),(R u63 Z3127 63)⟩,(R Z4030 u72 72)⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z4380 u90 90),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1297,(R Z5864 u112 112),Z1297,Z1297⟩,⟨Z2477,(R (R Z7094 u24 24) u88 88),Z2477,Z2477⟩,⟨(R u127 Z3294 127),(R (R Z7759 u98 98) u108 108),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨Z512,(R Z4644 u103 103),Z512,Z512⟩,⟨Z1495,(R (R Z6196 u82 82) u98 98),Z1495,Z1495⟩,⟨(R u49 Z2719 49),(R Z7247 u82 82),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3593⟩,⟨⟨Z720,(R Z5109 u90 90),Z720,Z720⟩,⟨(R (R (R Z1733 u36 36) u38 38) u42 42),Z6464,(R (R (R Z1733 u36 36) u38 38) u42 42),(R (R (R Z1733 u36 36) u38 38) u42 42)⟩,⟨(R u106 Z2997 106),(R (R Z7410 u24 24) u88 88),(R u106 Z2997 106),(R u106 Z2997 106)⟩,Z3829⟩,⟨⟨(R u20 Z986 20),(R (R Z5408 u86 86) u112 112),(R u20 Z986 20),(R u20 Z986 20)⟩,⟨(R (R u106 (R Z2184 u98 98) 106) u108 108),(R (R Z6887 u24 24) u88 88),(R (R u106 (R Z2184 u98 98) 106) u108 108),(R (R u106 (R Z2184 u98 98) 106) u108 108)⟩,⟨Z3185,(R (R Z7561 u24 24) u88 88),Z3185,Z3185⟩,(R Z4134 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4258 u86 86) u90 90),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1082,(R Z5537 u90 90),Z1082,Z1082⟩,⟨Z2241,(R (R Z6957 u24 24) u88 88),Z2241,Z2241⟩,⟨Z3219,(R Z7626 u108 108),Z3219,Z3219⟩⟩,⟨⟨(R u15 Z309 15),Z4448,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1369,Z6024,Z1369,Z1369⟩,⟨(R u113 Z2536 113),(R Z7164 u108 108),(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3415⟩,⟨⟨(R (R u76 Z614 76) u108 108),(R Z4726 u120 120),(R (R u76 Z614 76) u108 108),(R (R u76 Z614 76) u108 108)⟩,⟨Z1516,(R (R Z6294 u24 24) u88 88),Z1516,Z1516⟩,⟨(R (R Z2801 u86 86) u120 120),(R (R Z7286 u82 82) u108 108),(R (R Z2801 u86 86) u120 120),(R (R Z2801 u86 86) u120 120)⟩,Z3661⟩,⟨⟨(R u79 Z753 79),Z5185,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1871,(R (R Z6549 u98 98) u108 108),Z1871,Z1871⟩,⟨Z3068,(R (R (R Z7496 u24 24) u88 88) u108 108),Z3068,Z3068⟩,Z3875⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4306 u86 86),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1168,(R (R Z5582 u90 90) u112 112),Z1168,Z1168⟩,⟨Z2343,Z7025,Z2343,Z2343⟩,⟨(R u63 Z3241 63),(R Z7681 u108 108),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4502 u120 120),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u20 Z1403 20),(R Z6084 u108 108),(R u20 Z1403 20),(R u20 Z1403 20)⟩,⟨(R u113 Z2569 113),(R (R (R Z7203 u24 24) u82 82) u88 88),(R u113 Z2569 113),(R u113 Z2569 113)⟩,Z3493⟩,⟨⟨(R u79 Z658 79),(R (R Z4797 u72 72) u86 86),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R (R Z6362 u24 24) u88 88) u98 98),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2914 49),(R (R Z7319 u24 24) u88 88),(R u49 Z2914 49),(R u49 Z2914 49)⟩,Z3733⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R Z5334 u86 86) u90 90),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u104 (R u102 Z1964 102) 104),Z6672,(R u104 (R u102 Z1964 102) 104),(R u104 (R u102 Z1964 102) 104)⟩,⟨Z3106,(R (R Z7514 u24 24) u88 88),Z3106,Z3106⟩,(R (R Z3988 u72 72) u86 86)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4354 u112 112),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1282 u90 90),Z5742,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u106 (R u102 Z2391 102) 106),(R Z7077 u108 108),(R u106 (R u102 Z2391 102) 106),(R u106 (R u102 Z2391 102) 106)⟩,⟨Z3264,(R Z7723 u108 108),Z3264,Z3264⟩⟩,⟨⟨(R (R Z481 u12 12) u42 42),Z4546,(R (R Z481 u12 12) u42 42),(R (R Z481 u12 12) u42 42)⟩,⟨Z1470,Z6164,Z1470,Z1470⟩,⟨Z2647,(R Z7224 u82 82),Z2647,Z2647⟩,Z3560⟩,⟨⟨Z703,(R Z5075 u86 86),Z703,Z703⟩,⟨(R Z1654 u88 88),Z6406,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨Z2965,(R (R Z7357 u98 98) u108 108),Z2965,Z2965⟩,Z3771⟩,⟨⟨(R Z965 u84 84),(R Z5367 u86 86),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨(R u106 Z2110 106),(R (R Z6793 u24 24) u88 88),(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨(R u127 Z3151 127),(R (R Z7537 u24 24) u88 88),(R u127 Z3151 127),(R u127 Z3151 127)⟩,(R (R Z4038 u72 72) u120 120)⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z4402 u90 90),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1302,(R (R Z5898 u24 24) u88 88),Z1302,Z1302⟩,⟨(R u49 Z2511 49),Z7104,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3320,(R Z7768 u98 98),Z3320,Z3320⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),(R Z4680 u112 112),(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨Z1500,(R (R Z6216 u82 82) u108 108),Z1500,Z1500⟩,⟨(R u113 Z2733 113),(R (R Z7254 u82 82) u98 98),(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3614⟩,⟨⟨(R u15 Z726 15),(R Z5113 u90 90),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R (R Z1737 u38 38) u42 42),Z6488,(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨(R u106 Z3008 106),(R Z7429 u108 108),(R u106 Z3008 106),(R u106 Z3008 106)⟩,Z3835⟩,⟨⟨Z1023,(R (R (R Z5412 u86 86) u112 112) u120 120),Z1023,Z1023⟩,⟨Z2189,(R Z6908 u82 82),Z2189,Z2189⟩,⟨Z3197,(R (R Z7565 u24 24) u88 88),Z3197,Z3197⟩,Z4142⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z4160 u103 103),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1048,(R Z5417 u86 86),Z1048,Z1048⟩,⟨Z2198,Z6937,Z2198,Z2198⟩,⟨Z3202,(R Z7573 u108 108),Z3202,Z3202⟩⟩,⟨⟨Z247,(R (R Z4412 u90 90) u120 120),Z247,Z247⟩,⟨Z1307,Z5968,Z1307,Z1307⟩,⟨(R u113 Z2525 113),Z7119,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3352,(R Z7808 u108 108),Z3352,Z3352⟩⟩,⟨⟨(R u79 Z556 79),(R Z4698 u120 120),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1505,(R (R Z6238 u24 24) u88 88),Z1505,Z1505⟩,⟨(R u113 Z2745 113),(R (R Z7260 u82 82) u108 108),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3619⟩,⟨⟨(R u15 Z741 15),Z5137,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R Z1788 u36 36),Z6504,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u63 Z3031 63),(R (R Z7448 u98 98) u108 108),(R u63 Z3031 63),(R u63 Z3031 63)⟩,Z3854⟩⟩,⟨⟨⟨Z35,(R Z4270 u86 86),Z35,Z35⟩,⟨Z1093,(R (R Z5560 u90 90) u103 103),Z1093,Z1093⟩,⟨Z2300,Z6973,Z2300,Z2300⟩,⟨Z3224,(R Z7646 u98 98),Z3224,Z3224⟩⟩,⟨⟨(R u79 Z340 79),(R Z4458 u120 120),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1388,(R (R Z6046 u24 24) u88 88),Z1388,Z1388⟩,⟨(R u49 Z2542 49),(R Z7176 u82 82),(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3452⟩,⟨⟨(R u15 Z621 15),(R (R Z4764 u72 72) u112 112),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1529,Z6328,Z1529,Z1529⟩,⟨(R u63 Z2815 63),(R (R Z7293 u24 24) u88 88),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3680⟩,⟨⟨(R u15 Z761 15),Z5192,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R Z1896 u38 38),Z6572,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨Z3085,(R (R Z7501 u24 24) u88 88),Z3085,Z3085⟩,Z3881⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4318,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1179 u88 88),Z5607,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2351,(R Z7042 u82 82),Z2351,Z2351⟩,⟨(R u127 Z3251 127),Z7687,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4522 u103 103),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u76 Z1426 76),(R Z6104 u82 82),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R u49 Z2608 49),(R (R (R Z7209 u24 24) u82 82) u88 88),(R u49 Z2608 49),(R u49 Z2608 49)⟩,Z3510⟩,⟨⟨Z679,(R (R Z4824 u72 72) u90 90),Z679,Z679⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R (R Z6382 u24 24) u88 88) u108 108),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2932 49),Z7332,(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3746⟩,⟨⟨(R u20 Z875 20),(R (R Z5339 u86 86) u90 90),(R u20 Z875 20),(R u20 Z875 20)⟩,⟨Z1990,(R Z6688 u108 108),Z1990,Z1990⟩,⟨(R Z3118 u108 108),(R (R Z7520 u24 24) u88 88),(R Z3118 u108 108),(R Z3118 u108 108)⟩,(R Z4002 u72 72)⟩⟩,⟨⟨⟨(R u100 (R u76 Z176 76) 100),Z4366,(R u100 (R u76 Z176 76) 100),(R u100 (R u76 Z176 76) 100)⟩,⟨Z1290,(R (R Z5747 u112 112) u120 120),Z1290,Z1290⟩,⟨(R u63 (R u15 Z2411 15) 63),(R (R Z7086 u24 24) u88 88),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3269 63),(R Z7735 u98 98),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u76 Z486 76),(R Z4630 u103 103),(R u76 Z486 76),(R u76 Z486 76)⟩,⟨Z1481,(R (R (R Z6177 u24 24) u82 82) u88 88),Z1481,Z1481⟩,⟨(R u100 Z2687 100),(R Z7234 u82 82),(R u100 Z2687 100),(R u100 Z2687 100)⟩,Z3574⟩,⟨⟨Z711,(R Z5083 u86 86),Z711,Z711⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6420,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R Z2986 u42 42),(R (R Z7398 u24 24) u88 88),(R Z2986 u42 42),(R Z2986 u42 42)⟩,Z3813⟩,⟨⟨(R u20 Z973 20),(R Z5372 u86 86),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨(R u106 Z2119 106),(R (R Z6803 u24 24) u88 88),(R u106 Z2119 106),(R u106 Z2119 106)⟩,⟨(R u127 Z3163 127),(R (R Z7554 u24 24) u88 88),(R u127 Z3163 127),(R u127 Z3163 127)⟩,(R Z4048 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4176 u112 112),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1069,(R Z5519 u90 90),Z1069,Z1069⟩,⟨Z2212,(R (R Z6948 u24 24) u88 88),Z2212,Z2212⟩,⟨Z3210,Z7587,Z3210,Z3210⟩⟩,⟨⟨(R Z272 u38 38),(R Z4418 u90 90),(R Z272 u38 38),(R Z272 u38 38)⟩,⟨Z1341,Z5982,Z1341,Z1341⟩,⟨(R u113 Z2529 113),(R Z7131 u98 98),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3392,(R Z7836 u108 108),Z3392,Z3392⟩⟩,⟨⟨(R u76 Z599 76),Z4708,(R u76 Z599 76),(R u76 Z599 76)⟩,⟨Z1509,(R Z6256 u98 98),Z1509,Z1509⟩,⟨Z2764,(R (R Z7267 u82 82) u108 108),Z2764,Z2764⟩,Z3635⟩,⟨⟨(R u79 Z745 79),(R Z5144 u112 112),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1811,Z6528,Z1811,Z1811⟩,⟨(R u127 Z3050 127),(R Z7479 u108 108),(R u127 Z3050 127),(R u127 Z3050 127)⟩,Z3861⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4292 u86 86),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1098 u24 24),(R (R Z5573 u90 90) u112 112),(R Z1098 u24 24),(R Z1098 u24 24)⟩,⟨Z2313,Z6981,Z2313,Z2313⟩,⟨Z3228,Z7661,Z3228,Z3228⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z4468,(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨Z1393,Z6056,Z1393,Z1393⟩,⟨(R u49 Z2546 49),(R Z7187 u82 82),(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3458⟩,⟨⟨(R u15 Z634 15),(R (R Z4786 u72 72) u86 86),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R (R Z1547 u86 86) u90 90),(R (R Z6350 u24 24) u88 88),(R (R Z1547 u86 86) u90 90),(R (R Z1547 u86 86) u90 90)⟩,⟨(R (R Z2855 u103 103) u120 120),(R (R Z7309 u24 24) u88 88),(R (R Z2855 u103 103) u120 120),(R (R Z2855 u103 103) u120 120)⟩,Z3697⟩,⟨⟨(R u15 Z768 15),(R (R Z5324 u86 86) u120 120),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u102 Z1907 102),(R Z6612 u108 108),(R u102 Z1907 102),(R u102 Z1907 102)⟩,⟨Z3091,(R (R (R Z7507 u24 24) u88 88) u108 108),Z3091,Z3091⟩,Z3885⟩⟩,⟨⟨⟨Z113,(R Z4337 u103 103),Z113,Z113⟩,⟨Z1236,(R Z5726 u103 103),Z1236,Z1236⟩,⟨(R (R Z2373 u38 38) u42 42),(R Z7050 u82 82),(R (R Z2373 u38 38) u42 42),(R (R Z2373 u38 38) u42 42)⟩,⟨(R u127 Z3255 127),Z7697,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u65 Z446 65),Z4532,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R (R Z1442 u84 84) u90 90),Z6118,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R u113 Z2624 113),(R (R (R Z7213 u24 24) u82 82) u88 88),(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3525⟩,⟨⟨Z690,(R Z4857 u72 72),Z690,Z690⟩,⟨(R Z1628 u24 24),(R (R Z6390 u24 24) u88 88),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u113 Z2946 113),(R Z7338 u108 108),(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z3760⟩,⟨⟨Z917,(R Z5350 u86 86),Z917,Z917⟩,⟨Z2095,(R Z6721 u98 98),Z2095,Z2095⟩,⟨(R Z3123 u108 108),(R (R (R (R Z7526 u24 24) u88 88) u98 98) u108 108),(R Z3123 u108 108),(R Z3123 u108 108)⟩,(R (R Z4020 u72 72) u103 103)⟩⟩,⟨⟨⟨(R u1 Z201 1),(R Z4376 u90 90),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1294,Z5752,Z1294,Z1294⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R Z7091 u24 24) u88 88),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3273 63),(R (R Z7743 u98 98) u108 108),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u106 (R u76 Z498 76) 106),(R (R Z4638 u103 103) u120 120),(R u106 (R u76 Z498 76) 106),(R u106 (R u76 Z498 76) 106)⟩,⟨Z1491,(R Z6186 u82 82),Z1491,Z1491⟩,⟨(R u49 Z2707 49),(R (R Z7243 u82 82) u108 108),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3579⟩,⟨⟨Z717,(R Z5087 u86 86),Z717,Z717⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6444,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R Z2991 u42 42),(R (R (R Z7406 u24 24) u88 88) u108 108),(R Z2991 u42 42),(R Z2991 u42 42)⟩,Z3826⟩,⟨⟨(R u20 Z980 20),(R (R Z5396 u86 86) u103 103),(R u20 Z980 20),(R u20 Z980 20)⟩,⟨(R u106 Z2172 106),Z6836,(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨Z3175,(R (R (R Z7558 u24 24) u88 88) u108 108),Z3175,Z3175⟩,(R Z4128 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4186,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1074 u86 86),(R Z5531 u90 90),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R Z2237 u108 108),(R (R (R Z6954 u24 24) u88 88) u108 108),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3215,Z7604,Z3215,Z3215⟩⟩,⟨⟨(R (R Z294 u72 72) u86 86),Z4428,(R (R Z294 u72 72) u86 86),(R (R Z294 u72 72) u86 86)⟩,⟨Z1363,Z6008,Z1363,Z1363⟩,⟨(R u113 Z2533 113),(R Z7147 u108 108),(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3399⟩,⟨⟨(R u76 Z608 76),(R Z4718 u112 112),(R u76 Z608 76),(R u76 Z608 76)⟩,⟨Z1513,(R Z6276 u108 108),Z1513,Z1513⟩,⟨(R Z2778 u38 38),(R (R Z7283 u82 82) u108 108),(R Z2778 u38 38),(R Z2778 u38 38)⟩,Z3642⟩,⟨⟨(R u79 Z749 79),(R Z5170 u103 103),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u100 Z1854 100),(R Z6540 u98 98),(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R u127 Z3061 127),(R (R (R Z7491 u24 24) u88 88) u98 98),(R u127 Z3061 127),(R u127 Z3061 127)⟩,Z3868⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4300 u86 86) u112 112),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1153 u24 24),(R Z5579 u90 90),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2327,(R Z6995 u98 98),Z2327,Z2327⟩,⟨(R u63 Z3237 63),Z7676,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z406,Z4492,Z406,Z406⟩,⟨Z1398,Z6078,Z1398,Z1398⟩,⟨(R u49 Z2550 49),(R (R Z7197 u82 82) u108 108),(R u49 Z2550 49),(R u49 Z2550 49)⟩,Z3465⟩,⟨⟨(R u79 Z648 79),(R (R Z4794 u72 72) u86 86),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R (R Z1551 u86 86) u90 90),(R (R Z6358 u24 24) u88 88),(R (R Z1551 u86 86) u90 90),(R (R Z1551 u86 86) u90 90)⟩,⟨(R (R Z2884 u24 24) u40 40),(R (R Z7316 u24 24) u88 88),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩,Z3726⟩,⟨⟨Z811,(R (R Z5328 u86 86) u90 90),Z811,Z811⟩,⟨(R u104 (R u102 Z1954 102) 104),Z6660,(R u104 (R u102 Z1954 102) 104),(R u104 (R u102 Z1954 102) 104)⟩,⟨Z3096,(R (R Z7511 u24 24) u88 88),Z3096,Z3096⟩,(R Z3978 u72 72)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4346,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1260,(R Z5730 u103 103),Z1260,Z1260⟩,⟨(R u102 Z2382 102),(R (R Z7068 u24 24) u88 88),(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨(R u127 Z3260 127),(R Z7718 u108 108),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4540 u112 112),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1464,Z6136,Z1464,Z1464⟩,⟨(R u113 Z2635 113),(R Z7218 u82 82),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3542⟩,⟨⟨Z695,(R Z4903 u72 72),Z695,Z695⟩,⟨Z1644,(R (R Z6398 u24 24) u88 88),Z1644,Z1644⟩,⟨(R u113 Z2955 113),(R Z7348 u108 108),(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z3764⟩,⟨⟨Z943,(R Z5361 u86 86),Z943,Z943⟩,⟨(R Z2105 u42 42),(R (R Z6765 u24 24) u88 88),(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u63 Z3128 63),(R (R (R Z7530 u24 24) u88 88) u98 98),(R u63 Z3128 63),(R u63 Z3128 63)⟩,(R Z4032 u72 72)⟩⟩,⟨⟨⟨(R u65 Z225 65),(R (R Z4390 u90 90) u103 103),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1298,Z5868,Z1298,Z1298⟩,⟨(R Z2478 u40 40),Z7098,(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨(R u127 Z3297 127),(R (R Z7762 u98 98) u108 108),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4646 u103 103),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1496,(R Z6200 u82 82),Z1496,Z1496⟩,⟨(R u113 Z2727 113),(R (R Z7248 u82 82) u98 98),(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3595⟩,⟨⟨Z721,(R Z5110 u90 90),Z721,Z721⟩,⟨(R (R (R Z1734 u36 36) u38 38) u42 42),Z6472,(R (R (R Z1734 u36 36) u38 38) u42 42),(R (R (R Z1734 u36 36) u38 38) u42 42)⟩,⟨Z3002,Z7425,Z3002,Z3002⟩,Z3830⟩,⟨⟨(R u20 Z990 20),(R (R Z5409 u86 86) u120 120),(R u20 Z990 20),(R u20 Z990 20)⟩,⟨(R (R u106 (R Z2186 u98 98) 106) u108 108),Z6892,(R (R u106 (R Z2186 u98 98) 106) u108 108),(R (R u106 (R Z2186 u98 98) 106) u108 108)⟩,⟨Z3194,(R (R Z7562 u24 24) u88 88),Z3194,Z3194⟩,(R Z4136 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z4260 u86 86) u90 90),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1083,(R (R Z5538 u90 90) u112 112),Z1083,Z1083⟩,⟨Z2248,(R (R Z6958 u24 24) u88 88),Z2248,Z2248⟩,⟨Z3220,Z7631,Z3220,Z3220⟩⟩,⟨⟨(R u15 Z315 15),Z4450,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1370,Z6028,Z1370,Z1370⟩,⟨(R u113 Z2537 113),Z7171,(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3417⟩,⟨⟨(R (R u76 Z615 76) u108 108),(R Z4728 u120 120),(R (R u76 Z615 76) u108 108),(R (R u76 Z615 76) u108 108)⟩,⟨Z1517,(R (R Z6296 u24 24) u88 88),Z1517,Z1517⟩,⟨Z2806,(R Z7289 u82 82),Z2806,Z2806⟩,Z3663⟩,⟨⟨(R u79 Z754 79),Z5186,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1885,(R (R Z6552 u98 98) u108 108),Z1885,Z1885⟩,⟨Z3071,(R (R Z7497 u24 24) u88 88),Z3071,Z3071⟩,Z3876⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4310 u86 86),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1171,(R (R Z5583 u90 90) u112 112),Z1171,Z1171⟩,⟨Z2344,Z7026,Z2344,Z2344⟩,⟨(R u63 Z3247 63),Z7683,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u1 Z421 1),Z4508,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨(R u20 Z1405 20),Z6086,(R u20 Z1405 20),(R u20 Z1405 20)⟩,⟨(R u113 Z2572 113),(R (R (R Z7204 u24 24) u82 82) u88 88),(R u113 Z2572 113),(R u113 Z2572 113)⟩,Z3495⟩,⟨⟨(R u79 Z659 79),(R (R Z4798 u72 72) u86 86),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R (R Z6364 u24 24) u88 88) u98 98),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2920 49),Z7320,(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3735⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R (R Z5335 u86 86) u90 90),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u104 (R u102 Z1965 102) 104),(R Z6676 u108 108),(R u104 (R u102 Z1965 102) 104),(R u104 (R u102 Z1965 102) 104)⟩,⟨Z3108,(R (R Z7516 u24 24) u88 88),Z3108,Z3108⟩,(R Z3990 u72 72)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4356 u112 112),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1283 u90 90),(R Z5743 u112 112),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨(R u106 (R u102 Z2392 102) 106),(R (R Z7082 u24 24) u88 88),(R u106 (R u102 Z2392 102) 106),(R u106 (R u102 Z2392 102) 106)⟩,⟨(R u63 Z3265 63),(R Z7724 u108 108),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R (R Z482 u12 12) u42 42),Z4548,(R (R Z482 u12 12) u42 42),(R (R Z482 u12 12) u42 42)⟩,⟨Z1471,Z6166,Z1471,Z1471⟩,⟨(R u20 Z2654 20),(R Z7226 u82 82),(R u20 Z2654 20),(R u20 Z2654 20)⟩,Z3563⟩,⟨⟨Z705,(R Z5076 u86 86),Z705,Z705⟩,⟨Z1655,Z6408,Z1655,Z1655⟩,⟨Z2969,(R Z7389 u108 108),Z2969,Z2969⟩,Z3773⟩,⟨⟨(R Z966 u84 84),(R Z5368 u86 86),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u106 Z2112 106),(R (R Z6794 u24 24) u88 88),(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨(R u127 Z3152 127),(R (R Z7538 u24 24) u88 88),(R u127 Z3152 127),(R u127 Z3152 127)⟩,(R (R Z4040 u72 72) u120 120)⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z4404 u90 90),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1303,Z5910,Z1303,Z1303⟩,⟨(R u49 Z2515 49),Z7106,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3322,Z7775,Z3322,Z3322⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),(R Z4682 u120 120),(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨Z1501,(R Z6220 u82 82),Z1501,Z1501⟩,⟨(R u113 Z2738 113),(R (R Z7255 u82 82) u98 98),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3615⟩,⟨⟨(R u15 Z728 15),(R Z5114 u90 90),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1765,Z6492,Z1765,Z1765⟩,⟨(R Z3013 u90 90),Z7432,(R Z3013 u90 90),(R Z3013 u90 90)⟩,Z3842⟩,⟨⟨Z1025,(R (R Z5413 u86 86) u112 112),Z1025,Z1025⟩,⟨Z2191,(R Z6911 u82 82),Z2191,Z2191⟩,⟨Z3198,(R (R Z7566 u24 24) u88 88),Z3198,Z3198⟩,Z4144⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25099 ok25099)
