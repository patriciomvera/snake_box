import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1_H3_R1_H1_R1_H2_R1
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
private def s36399 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3424537) (lf 9003001974662858768392) (lf 90117)) (node (lf 8117414157133615939732) (lf 102265521045562) (lf 8560280149878373056580) (lf 8117414157133615939732)) (node (lf 98531217821732469624815622) (lf 109955995041838) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16712016101) (lf 1098953083654496264) (lf 16712016101) (lf 16712016101))) (node (node (lf 9739988966106397196292) (lf 3260741) (lf 6936723450620822208532) (lf 9739988966106397196292)) (node (lf 1515657) (lf 900803493189845008) (lf 1515657) (lf 1515657)) (node (lf 12322920488879339945998) (lf 622644) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 16577896691) (lf 1062954526560845862) (lf 16577896691) (lf 16577896691))) (node (node (lf 3422740499) (lf 3441009) (lf 6936804525309719674918) (lf 3422740499)) (node (lf 3825639445) (lf 83566373748760) (lf 3825639445) (lf 3825639445)) (node (lf 104576584825608357357895706) (lf 1135017065582231616) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 141303956283577) (lf 1062952873400983612) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 101715094462601) (lf 1008913529116033048) (lf 7305757431078695960632) (lf 101715094462601)) (node (lf 7010609527555859234970) (lf 10469359644) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 942187) (lf 1135030259721961548) (lf 942187) (lf 942187)) (node (lf 1007727) (lf 7748263089678137262088) (lf 1007727) (lf 1007727)))) (node (node (node (lf 1204363) (lf 3227941) (lf 6567788564747913576460) (lf 1204363)) (node (lf 1319063) (lf 13423370312) (lf 9002956974950468698186) (lf 1319063)) (node (lf 57729259986953) (lf 109956263641134) (lf 57729259986953) (lf 57729259986953)) (node (lf 16846250187) (lf 909832137485139980) (lf 16846250187) (lf 16846250187))) (node (node (lf 5033287691) (lf 3408207) (lf 9002812830075578630164) (lf 5033287691)) (node (lf 12684976269) (lf 102258474123280) (lf 12684976269) (lf 12684976269)) (node (lf 1835208) (lf 1008923970718318644) (lf 1835208) (lf 1835208)) (node (lf 68727329300533) (lf 1098971775352168490) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 29139004497941) (lf 3219847) (lf 6936804527508742930474) (lf 29139004497941)) (node (lf 93696104730989123407855638) (lf 1116976278525083672) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 53332555816989) (lf 981902372551442496) (lf 53332555816989) (lf 53332555816989)) (node (lf 16980599027) (lf 1098986069003329604) (lf 16980599027) (lf 16980599027))) (node (node (lf 6107144219) (lf 10469531676) (lf 8560181064089500958776) (lf 6107144219)) (node (lf 11658900736126696767516) (lf 100066027552796) (lf 11658900736126696767516) (lf 11658900736126696767516)) (node (lf 1990819) (lf 14630649946) (lf 1990819) (lf 1990819)) (node (lf 1958111) (lf 9002677715489687502856) (lf 1958111) (lf 1958111)))) (node (node (node (lf 565253) (lf 3359023) (lf 9002839847275296391180) (lf 565253)) (node (lf 2214797329) (lf 1135020366734786638) (lf 2214797329) (lf 2214797329)) (node (lf 1908937) (lf 900819985864507444) (lf 1908937) (lf 1908937)) (node (lf 13429788193594314358860) (lf 860285395295158292) (lf 13429788193594314358860) (lf 13429788193594314358860))) (node (node (lf 42333143932939) (lf 3490139) (lf 8707709960891962720276) (lf 42333143932939)) (node (lf 63225610018867) (lf 5100797968) (lf 63225610018867) (lf 63225610018867)) (node (lf 12617996332616565440534) (lf 7896107283534492270646) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 8121147479) (lf 860290895269298232) (lf 8121147479) (lf 8121147479))) (node (node (lf 1677910023) (lf 10939662403) (lf 9003074050948594499626) (lf 1677910023)) (node (lf 31339772813337) (lf 1008889885857677336) (lf 31339772813337) (lf 31339772813337)) (node (lf 139103322218653) (lf 113263120072776) (lf 139103322218653) (lf 139103322218653)) (node (lf 68727329235005) (lf 1044946171204288575) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 15944730714125) (lf 107214597963828) (lf 8117450201319434911804) (lf 15944730714125)) (node (lf 70922862567481) (lf 1116978477548437532) (lf 70922862567481) (lf 70922862567481)) (node (lf 16443613413) (lf 105012756471820) (lf 16443613413) (lf 16443613413)) (node (lf 17249018081) (lf 9002812823478508863496) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 10134560903) (lf 3440955) (lf 7748542315054057996300) (lf 10134560903)) (node (lf 160535408967684) (lf 1135024764781297750) (lf 160535408967684) (lf 160535408967684)) (node (lf 1053962173398212802) (lf 109955995140148) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 70926084186217) (lf 1062930883168428052) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 5301739535) (lf 3195235) (lf 8560199058696801173524) (lf 5301739535)) (node (lf 1089973376620322978) (lf 15033171984) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 16711868569) (lf 900822185156345914) (lf 16711868569) (lf 16711868569)) (node (lf 2039929) (lf 1062950674377728056) (lf 2039929) (lf 2039929))) (node (node (lf 1253401) (lf 1597456) (lf 7453376416366379712562) (lf 1253401)) (node (lf 33539064487979) (lf 7896134288639582126104) (lf 33539064487979) (lf 33539064487979)) (node (lf 1585337444088922204) (lf 1117002666804641864) (lf 1585337444088922204) (lf 1585337444088922204)) (node (lf 141304224653501) (lf 1062970471157170268) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 121506572230805) (lf 138549404860468) (lf 9003002003250161090620) (lf 121506572230805)) (node (lf 11953940561512800755778) (lf 8265069172313467502620) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 16577781959) (lf 846751503112175624) (lf 16577781959) (lf 16577781959)) (node (lf 3211529) (lf 8707709954294892953608) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 155659) (lf 3244315) (lf 6124985642184786214924) (lf 155659)) (node (lf 270363) (lf 13086851136) (lf 9003056050843736145988) (lf 270363)) (node (lf 113812943986823) (lf 117653515960366) (lf 113812943986823) (lf 113812943986823)) (node (lf 1925227) (lf 860280996711710732) (lf 1925227) (lf 1925227))) (node (node (lf 110511187370119) (lf 3211591) (lf 7231889370199221420052) (lf 110511187370119)) (node (lf 127555698213000) (lf 1116976278524854288) (lf 127555698213000) (lf 127555698213000)) (node (lf 13893197967) (lf 138546787221556) (lf 13893197967) (lf 13893197967)) (node (lf 16577880275) (lf 860290894329774122) (lf 16577880275) (lf 16577880275))) (node (node (lf 10403094675) (lf 3539313) (lf 9002857875967457067046) (lf 10403094675)) (node (lf 7852236853) (lf 1008889885857529880) (lf 7852236853) (lf 7852236853)) (node (lf 138003407855819) (lf 123151745384512) (lf 138003407855819) (lf 138003407855819)) (node (lf 17249018089) (lf 891820484734795844) (lf 17249018089) (lf 17249018089))) (node (node (lf 101715631349909) (lf 1134996726496591896) (lf 8560136028093227171896) (lf 101715631349909)) (node (lf 9224227823600260169882) (lf 85766202359836) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1925349) (lf 123159127523406) (lf 1925349) (lf 1925349)) (node (lf 909407) (lf 9002641686692668473352) (lf 909407) (lf 909407)))) (node (node (node (lf 1597587) (lf 3162407) (lf 6789203536828359393292) (lf 1597587)) (node (lf 1269903) (lf 113260637044812) (lf 9003056054142271029322) (lf 1269903)) (node (lf 1646791) (lf 136347495530542) (lf 1646791) (lf 1646791)) (node (lf 1941613) (lf 990896930777956364) (lf 1941613) (lf 1941613))) (node (node (lf 10403029131) (lf 3162451) (lf 7453313349478921994260) (lf 10403029131)) (node (lf 1941693) (lf 113254932578320) (lf 1941693) (lf 1941693)) (node (lf 12470512453668972421186) (lf 123152819290164) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 13724918087124272316468) (lf 882810542271004722) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 10182836931262867980292) (lf 3539325) (lf 8707691958588081111082) (lf 10182836931262867980292)) (node (lf 135802102669491) (lf 819738700165857304) (lf 135802102669491) (lf 135802102669491)) (node (lf 68725987057741) (lf 1117015860944044096) (lf 68725987057741) (lf 68725987057741)) (node (lf 16846315739) (lf 945864779774967878) (lf 16846315739) (lf 16846315739))) (node (node (lf 85232590957988797898440714) (lf 1008895937198424092) (lf 8560199078488010473528) (lf 85232590957988797898440714)) (node (lf 16980091067) (lf 7379535384781250838556) (lf 16980091067) (lf 16980091067)) (node (lf 7852597349) (lf 138553498501216) (lf 7852597349) (lf 7852597349)) (node (lf 8658067577) (lf 7231889363602151653384) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 10000375941) (lf 3522863) (lf 8117414146134136815628) (lf 10000375941)) (node (lf 6509830161) (lf 15033172035) (lf 6509830161) (lf 6509830161)) (node (lf 50033081294923) (lf 981884780365135924) (lf 50033081294923) (lf 50033081294923)) (node (lf 1957999) (lf 882810540257738772) (lf 1957999) (lf 1957999))) (node (node (lf 9887580933094851559428) (lf 3277149) (lf 7748515297854340235284) (lf 9887580933094851559428)) (node (lf 32439284424723) (lf 138546787123216) (lf 32439284424723) (lf 32439284424723)) (node (lf 16577650899) (lf 1008906378532192310) (lf 16577650899) (lf 16577650899)) (node (lf 7986798679) (lf 882806688410271800) (lf 7986798679) (lf 7986798679))) (node (node (lf 5838659603) (lf 89620666875920) (lf 8117396152626348228658) (lf 5838659603)) (node (lf 66524279136281) (lf 900803493458673688) (lf 66524279136281) (lf 66524279136281)) (node (lf 1135030266232520860) (lf 927851481917931592) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 114852675792889672658288700) (lf 1062960569982378058) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 33537050976269) (lf 4496818228) (lf 8117459208518689669180) (lf 33537050976269)) (node (lf 11806492703664705601568) (lf 109961632350236) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 1892455) (lf 860264503768612872) (lf 1892455) (lf 1892455)) (node (lf 3195139) (lf 7453313342881852227592) (lf 3195139) (lf 3195139)))) (node (node (node (lf 13355835527) (lf 3277117) (lf 9002920912068589207564) (lf 13355835527)) (node (lf 56628540203047) (lf 123156241973344) (lf 56628540203047) (lf 56628540203047)) (node (lf 8634058124478159274122) (lf 119852807749684) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1657395039200723052) (lf 860288695038050342) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 113259295359110) (lf 3178857) (lf 8707809040083765051412) (lf 113259295359110)) (node (lf 3825639475) (lf 981902372551442448) (lf 3825639475) (lf 3825639475)) (node (lf 16711753881) (lf 1116994970222952506) (lf 16711753881) (lf 16711753881)) (node (lf 13872528070710259515496) (lf 882808887433527356) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 31338296188949) (lf 123156241842192) (lf 9002902918560800620594) (lf 31338296188949)) (node (lf 67623924949035) (lf 136349643374616) (lf 67623924949035) (lf 67623924949035)) (node (lf 1585337444088922144) (lf 14362001484) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 139104664395965) (lf 1062977068226936936) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 88521223348365) (lf 100066497495094) (lf 7453376426261984362564) (lf 88521223348365)) (node (lf 11953940561512599404548) (lf 123155772080156) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 1908841) (lf 891787499385962504) (lf 1908841) (lf 1908841)) (node (lf 3178765) (lf 8560172030501967134728) (lf 3178765) (lf 3178765))))) (node (node (node (node (lf 1138821) (lf 3522845) (lf 7231790286609372577804) (lf 1138821)) (node (lf 221207) (lf 1597504) (lf 8560280150977884684358) (lf 221207)) (node (lf 8486466157489772093634) (lf 1116992771199516718) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 8255266859) (lf 860288693293219852) (lf 8255266859) (lf 8255266859))) (node (node (lf 13490004101) (lf 3342663) (lf 6789203541226405904404) (lf 13490004101)) (node (lf 1342130966160039946) (lf 900805692213133328) (lf 1342130966160039946) (lf 1342130966160039946)) (node (lf 131405532717199) (lf 1008919572671742004) (lf 131405532717199) (lf 131405532717199)) (node (lf 16309182643) (lf 891817740988891178) (lf 16309182643) (lf 16309182643))) (node (node (lf 14161207443) (lf 3342709) (lf 8560199068592405823526) (lf 14161207443)) (node (lf 1499191) (lf 83567179104280) (lf 1499191) (lf 1499191)) (node (lf 9224371956933029675210) (lf 13825065024) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 2056315) (lf 945863680263340100) (lf 2056315) (lf 2056315))) (node (node (lf 101715631349897) (lf 878301993364799516) (lf 7453367412465659838520) (lf 101715631349897)) (node (lf 68723839311931) (lf 10469408796) (lf 68723839311931) (lf 68723839311931)) (node (lf 1925351) (lf 8265105228598277226574) (lf 1925351) (lf 1925351)) (node (lf 2105583) (lf 6789068426640514777096) (lf 2105583) (lf 2105583)))) (node (node (node (lf 1409359877) (lf 3309863) (lf 9002812825677532119052) (lf 1409359877)) (node (lf 1564823) (lf 119857706909772) (lf 9003056058540317540434) (lf 1564823)) (node (lf 13490512009) (lf 917550) (lf 13490512009) (lf 13490512009)) (node (lf 68727060930661) (lf 1062954524816015372) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 13624270987) (lf 3293523) (lf 8707691946493453205524) (lf 13624270987)) (node (lf 25841409253391) (lf 138546787024912) (lf 25841409253391) (lf 25841409253391)) (node (lf 102158438020456222074355730) (lf 900819985864589366) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 139104933028069) (lf 945860937054306354) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 702645114753925252) (lf 3506559) (lf 7305793452179133595690) (lf 702645114753925252)) (node (lf 135801968320663) (lf 9150404799263056248856) (lf 135801968320663) (lf 135801968320663)) (node (lf 12839492374438441861196) (lf 1135043453861691456) (lf 12839492374438441861196) (lf 12839492374438441861196)) (node (lf 16846119099) (lf 1044943972181205062) (lf 16846119099) (lf 16846119099))) (node (node (lf 14698127515) (lf 1134996726765027356) (lf 8560280143281303289912) (lf 14698127515)) (node (lf 1564735) (lf 9150422815860589019164) (lf 1564735) (lf 1564735)) (node (lf 7315693637) (lf 8265123247394833252438) (lf 7315693637) (lf 7315693637)) (node (lf 8658034801) (lf 6936777487219280986120) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 1105927) (lf 3424565) (lf 7305793435686459179020) (lf 1105927)) (node (lf 15100813465) (lf 1597552) (lf 15100813465) (lf 15100813465)) (node (lf 50033081278475) (lf 1135007169977434164) (lf 50033081278475) (lf 50033081278475)) (node (lf 7584210991) (lf 909832138022010900) (lf 7584210991) (lf 7584210991))) (node (node (lf 9887797112474236461060) (lf 3375457) (lf 9002893894868871446548) (lf 9887797112474236461060)) (node (lf 11289920815357227335731) (lf 1008916274136809488) (lf 11289920815357227335731) (lf 11289920815357227335731)) (node (lf 16577650839) (lf 136351656640566) (lf 16577650839) (lf 16577650839)) (node (lf 16712130775) (lf 909828286174543928) (lf 16712130775) (lf 16712130775))) (node (node (lf 12282175639) (lf 13086654480) (lf 7231970451485188653106) (lf 12282175639)) (node (lf 66524816023577) (lf 9150485864056349065240) (lf 66524816023577) (lf 66524816023577)) (node (lf 778331) (lf 13422690376) (lf 778331) (lf 778331)) (node (lf 139105067245757) (lf 1044950575089516626) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 85835946946058649289785356) (lf 548916) (lf 8117477222917199183932) (lf 85835946946058649289785356)) (node (lf 581699) (lf 9298059818845317169180) (lf 581699) (lf 581699)) (node (lf 7986798631) (lf 860278797419986952) (lf 7986798631) (lf 7986798631)) (node (lf 3285391) (lf 8707691939896383438856) (lf 3285391) (lf 3285391)))) (node (node (node (lf 7305658333200028598407) (lf 3440961) (lf 9002956940865608237068) (lf 7305658333200028598407)) (node (lf 15503646887) (lf 136350381572208) (lf 15503646887) (lf 15503646887)) (node (lf 59929625469003) (lf 138546787123252) (lf 59929625469003) (lf 59929625469003)) (node (lf 7986913395) (lf 891817740720455718) (lf 7986913395) (lf 7986913395))) (node (node (lf 1224988445433233416) (lf 3178861) (lf 8707908119275567382548) (lf 1224988445433233416)) (node (lf 33538661834773) (lf 1135030259721961488) (lf 33538661834773) (lf 33538661834773)) (node (lf 136353804779672) (lf 138550948364346) (lf 136353804779672) (lf 136353804779672)) (node (lf 13872528070710125199416) (lf 909830485197799484) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 10330320810210796666888) (lf 878287699444989976) (lf 8560235103986494619698) (lf 10330320810210796666888)) (node (lf 94905178124558541550665754) (lf 9150593950447406153752) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 15101304993) (lf 16643981388) (lf 15101304993) (lf 15101304993)) (node (lf 9445872513899808129212) (lf 1099008064269221996) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 121506840682637) (lf 100066497790006) (lf 9002902928456405270596) (lf 121506840682637)) (node (lf 1026930679425286276) (lf 8043744272225569259548) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 66528037642313) (lf 945830694914506760) (lf 66528037642313) (lf 66528037642313)) (node (lf 3375377) (lf 8707754990291166740488) (lf 3375377) (lf 3375377))))) (node (node (node (node (lf 1138823) (lf 3490079) (lf 8117234002149041668108) (lf 1138823)) (node (lf 778263) (lf 10939662400) (lf 9003074066341757288518) (lf 778263)) (node (lf 8486466157489704943750) (lf 5100797998) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 15906726091) (lf 882810539720867852) (lf 15906726091) (lf 15906726091))) (node (node (lf 1006739467) (lf 3260747) (lf 7453286327881157722132) (lf 1006739467)) (node (lf 1053944578863022218) (lf 100059182383120) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 15034073288) (lf 15033172020) (lf 15034073288) (lf 15034073288)) (node (lf 66528306159669) (lf 1044940128319766570) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 7748434236364146507923) (lf 3449251) (lf 6789203553321033809962) (lf 7748434236364146507923)) (node (lf 65424767508519) (lf 963853888912785432) (lf 65424767508519) (lf 65424767508519)) (node (lf 9224371956382669815962) (lf 15033172032) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 8255332443) (lf 1044942872669577284) (lf 8255332443) (lf 8255332443))) (node (node (lf 6789122479188201341064) (lf 89620667269148) (lf 8707746009480191049784) (lf 6789122479188201341064)) (node (lf 35738221977629) (lf 1134992876326256668) (lf 35738221977629) (lf 35738221977629)) (node (lf 1990891) (lf 9150593980134220103758) (lf 1990891) (lf 1990891)) (node (lf 2056431) (lf 7453151213295266594824) (lf 2056431) (lf 2056431)))) (node (node (node (lf 106501) (lf 3244331) (lf 7453313345080875483148) (lf 106501)) (node (lf 2214830105) (lf 138549404860492) (lf 9003074078436385194076) (lf 2214830105)) (node (lf 13490495625) (lf 1135030259721961518) (lf 13490495625) (lf 13490495625)) (node (lf 13429788193594314408036) (lf 860278798225293332) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 7453250302387237781643) (lf 3473751) (lf 7453331363877431509012) (lf 7453250302387237781643)) (node (lf 11142328850567594819598) (lf 1116992771199516688) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 1089988771729391762) (lf 1008906378532094006) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 136355885498596) (lf 1062947375842844722) (lf 136355885498596) (lf 136355885498596))) (node (node (lf 85771907383428) (lf 10939293760) (lf 8560181056392919564330) (lf 85771907383428)) (node (lf 9076653869361651826838) (lf 900803493190172696) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 12839492374438441746460) (lf 981894675969966152) (lf 12839492374438441746460) (lf 12839492374438441746460)) (node (lf 68727732019293) (lf 1098987168514957382) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 14698111115) (lf 1597486) (lf 9003056044246666379320) (lf 14698111115)) (node (lf 516143) (lf 10469507100) (lf 516143) (lf 516143)) (node (lf 827461) (lf 9298276025712291807322) (lf 827461) (lf 827461)) (node (lf 8657969217) (lf 7748434226463977652232) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 2617368583) (lf 3211577) (lf 8707745985290935238668) (lf 2617368583)) (node (lf 1466531) (lf 16913031292) (lf 1466531) (lf 1466531)) (node (lf 99740291233316286277107722) (lf 12482723892) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 16040943823) (lf 990873288258060308) (lf 16040943823) (lf 16040943823))) (node (node (lf 1171471) (lf 3490145) (lf 8707754996888236507156) (lf 1171471)) (node (lf 133603213631667) (lf 13825064976) (lf 133603213631667) (lf 133603213631667)) (node (lf 16711950551) (lf 900822184887844922) (lf 16711950551) (lf 16711950551)) (node (lf 16577781975) (lf 990893079467360312) (lf 16577781975) (lf 16577781975))) (node (node (lf 12282159239) (lf 10939269136) (lf 7305793456577180106802) (lf 12282159239)) (node (lf 136901614297241) (lf 1008889885857775640) (lf 136901614297241) (lf 136901614297241)) (node (lf 1827035) (lf 8265105225299742343240) (lf 1827035) (lf 1827035)) (node (lf 141304224719085) (lf 1098993770618060882) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 85837127663780156267462668) (lf 119857706909748) (lf 8560235109484052758588) (lf 85837127663780156267462668)) (node (lf 1630403) (lf 1134992876326453276) (lf 1630403) (lf 1630403)) (node (lf 15638257863) (lf 801715506838388744) (lf 15638257863) (lf 15638257863)) (node (lf 3350935) (lf 7453331357280361742344) (lf 3350935) (lf 3350935)))) (node (node (node (lf 40133852209159) (lf 3547567) (lf 8707908114877520871436) (lf 40133852209159)) (node (lf 1908903) (lf 702645106632753168) (lf 1908903) (lf 1908903)) (node (lf 51132458639373) (lf 1008916274136809524) (lf 51132458639373) (lf 51132458639373)) (node (lf 7986896947) (lf 990896932522786854) (lf 7986896947) (lf 7986896947))) (node (node (lf 1204243) (lf 3342701) (lf 6936777503711955402790) (lf 1204243)) (node (lf 64324987412501) (lf 702645109048705048) (lf 64324987412501) (lf 64324987412501)) (node (lf 67626206978123) (lf 13422362688) (lf 67626206978123) (lf 67626206978123)) (node (lf 16712130793) (lf 990895278490615868) (lf 16712130793) (lf 16712130793))) (node (node (lf 10330428900450345582600) (lf 83567380529176) (lf 9003001997752602951730) (lf 10330428900450345582600)) (node (lf 138001394393267) (lf 837755296490569756) (lf 138001394393267) (lf 138001394393267)) (node (lf 876645) (lf 1008926169741606988) (lf 876645) (lf 876645)) (node (lf 1056887) (lf 6789032397843495747592) (lf 1056887) (lf 1056887))) (node (node (lf 121508719730837) (lf 102265520750650) (lf 9002920942854914785348) (lf 121508719730837)) (node (lf 47834058006599) (lf 9298167905236374257692) (lf 47834058006599) (lf 47834058006599)) (node (lf 136904835915977) (lf 1044909887320743944) (lf 136904835915977) (lf 136904835915977)) (node (lf 3522833) (lf 8707809033486695284744) (lf 3522833) (lf 3522833)))))) (node (node (node (node (node (lf 155653) (lf 3473689) (lf 8707908112678497615880) (lf 155653)) (node (lf 8117414157133615939724) (lf 1116994973108994106) (lf 8707854102468317904964) (lf 8117414157133615939724)) (node (lf 98531217821735768159698950) (lf 5100699694) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15638241481) (lf 860268902083624972) (lf 15638241481) (lf 15638241481))) (node (node (lf 9740205138888510980100) (lf 3293509) (lf 7231871355800711905300) (lf 9740205138888510980100)) (node (lf 1908921) (lf 83567984181264) (lf 1908921) (lf 1908921)) (node (lf 12322920488879339913230) (lf 119852807847988) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 16846332147) (lf 1062940778773078054) (lf 16846332147) (lf 16846332147))) (node (node (lf 5570256915) (lf 3457393) (lf 7231952430489609371686) (lf 5570256915)) (node (lf 7852204085) (lf 83567179055128) (lf 7852204085) (lf 7852204085)) (node (lf 121510733439179) (lf 622656) (lf 121510733439179) (lf 121510733439179)) (node (lf 16712114409) (lf 1098983325056270396) (lf 16712114409) (lf 16712114409))) (node (node (lf 10268893321) (lf 89620399128600) (lf 7453331383668640809016) (lf 10268893321)) (node (lf 9224227824150620029098) (lf 1134992876326207516) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 876611) (lf 138546787516492) (lf 876611) (lf 876611)) (node (lf 1007711) (lf 8117197971152999383048) (lf 1007711) (lf 1007711)))) (node (node (node (lf 1335435) (lf 3260709) (lf 9002758782482003574796) (lf 1335435)) (node (lf 1319055) (lf 1008916278633300040) (lf 8560280153176907939914) (lf 1319055)) (node (lf 57729259970569) (lf 927851479636181038) (lf 57729259970569) (lf 57729259970569)) (node (lf 16846250155) (lf 909804096918732812) (lf 16846250155) (lf 16846250155))) (node (node (lf 2885902347) (lf 3457359) (lf 6936804515414115024916) (lf 2885902347)) (node (lf 15906349227) (lf 4295393296) (lf 15906349227) (lf 15906349227)) (node (lf 1728595) (lf 117655261069364) (lf 1728595) (lf 1728595)) (node (lf 13724936103172250681444) (lf 860288695843356722) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 83417800140907063963435012) (lf 3391869) (lf 7231952432688632627242) (lf 83417800140907063963435012)) (node (lf 93696104730989123407757334) (lf 1134990677303001112) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 68725718605901) (lf 1008923970718318656) (lf 68725718605901) (lf 68725718605901)) (node (lf 16980599019) (lf 909835989198389318) (lf 16980599019) (lf 16980599019))) (node (node (lf 3959644179) (lf 13087506460) (lf 8707755016679445807160) (lf 3959644179)) (node (lf 11658900734477227950108) (lf 8264961085922410414108) (lf 11658900734477227950108) (lf 11658900734477227950108)) (node (lf 8929278100447367282850) (lf 138553095848026) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 1958079) (lf 6936723444023752441864) (lf 1958079) (lf 1958079)))) (node (node (node (lf 9463472261) (lf 3440943) (lf 7231970430594467725324) (lf 9463472261)) (node (lf 4362346521) (lf 14362632278) (lf 4362346521) (lf 4362346521)) (node (lf 1646729) (lf 100060658843700) (lf 1646729) (lf 1646729)) (node (lf 16980484331) (lf 801722103908155412) (lf 16980484331) (lf 16980484331))) (node (node (lf 15944059559941) (lf 3539291) (lf 9002857866071852417044) (lf 15944059559941)) (node (lf 32439150206995) (lf 524304) (lf 32439150206995) (lf 32439150206995)) (node (lf 12618104422856248672278) (lf 9150485880549023481910) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 8121147447) (lf 846777891391242296) (lf 8121147447) (lf 8121147447))) (node (node (lf 3691192343) (lf 136350381572163) (lf 6936804531906789441586) (lf 3691192343)) (node (lf 66524279136309) (lf 83570400428056) (lf 66524279136309) (lf 66524279136309)) (node (lf 138553499295962) (lf 7896134315027861192776) (lf 138553499295962) (lf 138553499295962)) (node (lf 68726792364093) (lf 1044946177043005514) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 33537051025429) (lf 102265520603188) (lf 8560172059089269456956) (lf 33537051025429)) (node (lf 11806208975238779568160) (lf 1134992876326354972) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 15906676933) (lf 105014501302310) (lf 15906676933) (lf 15906676933)) (node (lf 141304157634784) (lf 6936804508817045258248) (lf 141304157634784) (lf 141304157634784)))) (node (node (node (lf 11208302727) (lf 3506491) (lf 8117477196528920117260) (lf 11208302727)) (node (lf 160535408967684) (lf 119857707090010) (lf 160535408967684) (lf 160535408967684)) (node (lf 981897982089117834) (lf 5100798004) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 13577380161132323242088) (lf 1098983322371915796) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 5301985295) (lf 3228003) (lf 8707773011286746021908) (lf 5301985295)) (node (lf 1089971177395601554) (lf 917520) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 16711950537) (lf 9298059835337991585850) (lf 16711950537) (lf 16711950537)) (node (lf 70926621122665) (lf 1098983324787834936) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 13745439023113) (lf 117658683621392) (lf 7748524321546269409330) (lf 13745439023113)) (node (lf 67624059232307) (lf 119856968712216) (lf 67624059232307) (lf 67624059232307)) (node (lf 1585320401457348640) (lf 13825065036) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 141304224522429) (lf 1062970465587028060) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 103914386186381) (lf 837769597188259894) (lf 8707908141265799938108) (lf 103914386186381)) (node (lf 11953832472922519257092) (lf 927827292662120476) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 16577781927) (lf 882810539452432392) (lf 16577781927) (lf 16577781927)) (node (lf 3227913) (lf 9002857859474782650376) (lf 3227913) (lf 3227913))))) (node (node (node (node (lf 548883) (lf 3391773) (lf 6567707499954620760076) (lf 548883)) (node (lf 270359) (lf 113260637044800) (lf 9003074065242245660740) (lf 270359)) (node (lf 127008023109831) (lf 123151745187886) (lf 127008023109831) (lf 127008023109831)) (node (lf 8255283307) (lf 765688908842614796) (lf 8255283307) (lf 8255283307))) (node (node (lf 13490004103) (lf 3227975) (lf 8117333085738890510356) (lf 13490004103)) (node (lf 1400875) (lf 85765396856848) (lf 1400875) (lf 1400875)) (node (lf 16040714439) (lf 13825065012) (lf 16040714439) (lf 16040714439)) (node (lf 16577880243) (lf 846770194809847850) (lf 16577880243) (lf 16577880243))) (node (node (lf 12013707411) (lf 3178869) (lf 8560172046994641551398) (lf 12013707411)) (node (lf 64325524299797) (lf 1116976278525034520) (lf 64325524299797) (lf 64325524299797)) (node (lf 120410684874907) (lf 7516815424) (lf 120410684874907) (lf 120410684874907)) (node (lf 17249018041) (lf 909834889686761540) (lf 17249018041) (lf 17249018041))) (node (node (lf 10805780629) (lf 107212853067804) (lf 8707709980683172020280) (lf 10805780629)) (node (lf 1548349) (lf 900805692213329948) (lf 1548349) (lf 1548349)) (node (lf 1990885) (lf 136353267253326) (lf 1990885) (lf 1990885)) (node (lf 115457138689183988937637950) (lf 6124985639985762959368) (lf 115457138689183988937637950) (lf 115457138689183988937637950)))) (node (node (node (lf 7158066364012550996100) (lf 3211559) (lf 6936777489418304241676) (lf 7158066364012550996100)) (node (lf 1564827) (lf 1335372) (lf 9003074068540780544074) (lf 1564827)) (node (lf 15638012103) (lf 13825065006) (lf 15638012103) (lf 15638012103)) (node (lf 68727060930667) (lf 990868890211549196) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 11476770955) (lf 3195219) (lf 7748461254658811691028) (lf 11476770955)) (node (lf 1941645) (lf 426000) (lf 1941645) (lf 1941645)) (node (lf 12470404365078690807826) (lf 1135030259721961524) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 13724936101522781798452) (lf 882803389875388466) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 10182836931263069331460) (lf 3359103) (lf 9002839863767970807850) (lf 10182836931263069331460)) (node (lf 135802102669463) (lf 100065759117336) (lf 135802102669463) (lf 135802102669463)) (node (lf 53332555702301) (lf 1135030259721961536) (lf 53332555702301) (lf 53332555702301)) (node (lf 16846315707) (lf 990900782491205702) (lf 16846315707) (lf 16846315707))) (node (node (lf 10537361555) (lf 1008913529384468508) (lf 8707773031077955321912) (lf 10537361555)) (node (lf 139100906021021) (lf 102265050841116) (lf 139100906021021) (lf 139100906021021)) (node (lf 7047258181) (lf 16643981424) (lf 7047258181) (lf 7047258181)) (node (lf 8658067569) (lf 7305676339897124077576) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 13221601413) (lf 3162419) (lf 8560136003903971360780) (lf 13221601413)) (node (lf 6510092321) (lf 15033983072) (lf 6510092321) (lf 6510092321)) (node (lf 58829174317131) (lf 1008906378532012084) (lf 58829174317131) (lf 58829174317131)) (node (lf 7584211051) (lf 882786897200971796) (lf 7584211051) (lf 7584211051))) (node (node (lf 9887797105876965343236) (lf 3293533) (lf 8117450179329202356244) (lf 9887797105876965343236)) (node (lf 63225878470707) (lf 927851479636181008) (lf 63225878470707) (lf 63225878470707)) (node (lf 14430134423) (lf 1116992771199696950) (lf 14430134423) (lf 14430134423)) (node (lf 7986667575) (lf 891817741928415288) (lf 7986667575) (lf 7986667575))) (node (node (lf 5838921751) (lf 107212852920336) (lf 8560118010396182773810) (lf 5838921751)) (node (lf 35737953542169) (lf 109961363914776) (lf 35737953542169) (lf 35737953542169)) (node (lf 138553297944732) (lf 117661166649416) (lf 138553297944732) (lf 138553297944732)) (node (lf 114852675792889672121417788) (lf 1098989372571549770) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 51129237020685) (lf 109964249595956) (lf 8560181066288524214332) (lf 51129237020685)) (node (lf 11806492703664705568800) (lf 7896107269240841109532) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 7047274567) (lf 630578720997998600) (lf 7047274567) (lf 7047274567)) (node (lf 3219847) (lf 7748461248061741924360) (lf 3219847) (lf 3219847)))) (node (node (node (lf 11208417415) (lf 3350935) (lf 8117513225325939146764) (lf 11208417415)) (node (lf 1324114368627269638) (lf 123158389456992) (lf 1324114368627269638) (lf 1324114368627269638)) (node (lf 51132458688581) (lf 123151745286196) (lf 51132458688581) (lf 51132458688581)) (node (lf 1657395039200723048) (lf 846767995786592294) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 9346855575561) (lf 3211625) (lf 8560280123490093989908) (lf 9346855575561)) (node (lf 31339638579221) (lf 1008923970718318608) (lf 31339638579221) (lf 31339638579221)) (node (lf 136354475983048) (lf 123157785346106) (lf 136354475983048) (lf 136354475983048)) (node (lf 13872528070710259515448) (lf 891817742196850748) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 31337759285257) (lf 10939662352) (lf 7748542335944778924082) (lf 31337759285257)) (node (lf 67623924883483) (lf 138548666662936) (lf 67623924883483) (lf 67623924883483)) (node (lf 1843421) (lf 14630469708) (lf 1843421) (lf 1843421)) (node (lf 9445872513900345131228) (lf 1062977062656868447) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 103914654638229) (lf 12215148598) (lf 8117459212916736180292) (lf 103914654638229)) (node (lf 125907571875973) (lf 10469900316) (lf 125907571875973) (lf 125907571875973)) (node (lf 66528037642343) (lf 909832137216704520) (lf 66528037642343) (lf 66528037642343)) (node (lf 3244301) (lf 8707745983091911983112) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 1204357) (lf 3359007) (lf 7305577262904345001996) (lf 1204357)) (node (lf 221199) (lf 119857706909760) (lf 9003002008747719229510) (lf 221199)) (node (lf 7896134315035445444742) (lf 102258876825646) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 7181262891) (lf 828739303625916428) (lf 7181262891) (lf 7181262891))) (node (node (lf 13490135177) (lf 3162443) (lf 6936777493816350752788) (lf 13490135177)) (node (lf 1342130966965346314) (lf 10469212176) (lf 1342130966965346314) (lf 1342130966965346314)) (node (lf 131405532684431) (lf 113257214492724) (lf 131405532684431) (lf 131405532684431)) (node (lf 9224480056519836713138) (lf 945860936517435434) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 12013756563) (lf 3252619) (lf 9002920926362240368678) (lf 12013756563)) (node (lf 31339772796967) (lf 900803493190074392) (lf 31339772796967) (lf 31339772796967)) (node (lf 8191345281055680184474) (lf 1008919572671742016) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 8389615731) (lf 990899682979577924) (lf 8389615731) (lf 8389615731))) (node (node (lf 10805780617) (lf 837759151358033948) (lf 7748515317645549535288) (lf 10805780617)) (node (lf 33539064504349) (lf 963856087936040988) (lf 33539064504349) (lf 33539064504349)) (node (lf 1990887) (lf 8265123242996786741326) (lf 1990887) (lf 1990887)) (node (lf 2105567) (lf 6936642379230459625480) (lf 2105567) (lf 2105567)))) (node (node (node (lf 73733) (lf 3326247) (lf 6936804511016068513804) (lf 73733)) (node (lf 1564815) (lf 119859854393420) (lf 9003074072938827055186) (lf 1564815)) (node (lf 128106595147913) (lf 16643981358) (lf 128106595147913) (lf 128106595147913)) (node (lf 62129722662989) (lf 1062926485121916940) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 11476885643) (lf 3342675) (lf 9002839851673342902292) (lf 11476885643)) (node (lf 61026049810471) (lf 100059853537296) (lf 61026049810471) (lf 61026049810471)) (node (lf 133605092909203) (lf 100060658925622) (lf 133605092909203) (lf 133605092909203)) (node (lf 1135043461982863588) (lf 1044940128856637490) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 702645114753925252) (lf 3539327) (lf 7453367404769078444074) (lf 702645114753925252)) (node (lf 7010591510958326464662) (lf 837753097870065688) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 12839366271999406604316) (lf 927851479636213832) (lf 12839366271999406604316) (lf 12839366271999406604316)) (node (lf 9298289549712696230074) (lf 1062958376529264710) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 12550627475) (lf 13086654510) (lf 8707854095871248138296) (lf 12550627475)) (node (lf 532543) (lf 9297996768450533867548) (lf 532543) (lf 532543)) (node (lf 893029) (lf 1008923971792142422) (lf 893029) (lf 893029)) (node (lf 8658034785) (lf 7231925392399170682888) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 1543577607) (lf 3359031) (lf 7453367388276404027404) (lf 1543577607)) (node (lf 123156108116120) (lf 16644333688) (lf 123156108116120) (lf 123156108116120)) (node (lf 99740291233317385855918146) (lf 102258876825652) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 7449960527) (lf 909808494965243924) (lf 7449960527) (lf 7449960527))) (node (node (lf 10537246859) (lf 3408225) (lf 7453376399873705295892) (lf 10537246859)) (node (lf 11289920813158069854226) (lf 622608) (lf 11289920813158069854226) (lf 11289920813158069854226)) (node (lf 135804116164807) (lf 138550679928886) (lf 135804116164807) (lf 135804116164807)) (node (lf 16712130743) (lf 945860937456959544) (lf 16712130743) (lf 16712130743))) (node (node (lf 14429659287) (lf 100066497314832) (lf 8117414167024857743410) (lf 14429659287)) (node (lf 11511308765289750364184) (lf 9298059816646293913624) (lf 11511308765289750364184) (lf 11511308765289750364184)) (node (lf 778327) (lf 136352864600136) (lf 778327) (lf 778327)) (node (lf 139105067180253) (lf 1044950569250971730) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 85837127537679366701088780) (lf 1597492) (lf 8560199080687033729084) (lf 85837127537679366701088780)) (node (lf 614467) (lf 10469605404) (lf 614467) (lf 614467)) (node (lf 6912794663) (lf 747672311309844488) (lf 6912794663) (lf 6912794663)) (node (lf 3293443) (lf 9002839845076273135624) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1122313) (lf 3473729) (lf 8560280119092047478796) (lf 1122313)) (node (lf 1035927981061849222) (lf 136352529055856) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 51132458688525) (lf 109956263641140) (lf 51132458688525) (lf 51132458688525)) (node (lf 7852679251) (lf 909818390569893926) (lf 7852679251) (lf 7852679251))) (node (node (lf 1224996691971784716) (lf 3195245) (lf 9003056024455457079316) (lf 1224996691971784716)) (node (lf 64325524299827) (lf 136347495825424) (lf 64325524299827) (lf 64325524299827)) (node (lf 136354475868312) (lf 8265123232001670463546) (lf 136354475868312) (lf 136354475868312)) (node (lf 136905775554793) (lf 945860937725395004) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 10330428900450345598996) (lf 107212584632344) (lf 9002956961756329164850) (lf 10330428900450345598996)) (node (lf 94905178124558541550600218) (lf 1116976278525575192) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 2105569) (lf 16912449612) (lf 2105569) (lf 2105569)) (node (lf 9335178535360133824700) (lf 1099008059235991647) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 121508719763613) (lf 1116992774085738550) (lf 8117477227315245695044) (lf 121508719763613)) (node (lf 1026930679425286276) (lf 8265105201110486532124) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 13282196226605860044900) (lf 990896930509520904) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3440913) (lf 9002902895471056437256) (lf 3440913) (lf 3440913))))) (node (node (node (node (lf 1204359) (lf 3522847) (lf 8559955859918876213260) (lf 1204359)) (node (lf 778255) (lf 136350381572160) (lf 8117513259410799607882) (lf 778255)) (node (lf 1646665) (lf 524334) (lf 1646665) (lf 1646665)) (node (lf 15906726059) (lf 882782499154460684) (lf 15906726059) (lf 15906726059))) (node (node (lf 1812045835) (lf 3293515) (lf 8117369114535909539860) (lf 1812045835)) (node (lf 1548459) (lf 376848) (lf 1548459) (lf 1548459)) (node (lf 1687752) (lf 917556) (lf 1687752) (lf 1687752)) (node (lf 68727329415221) (lf 1044928579018416170) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 1220629) (lf 3506553) (lf 6936777505910978658346) (lf 1220629)) (node (lf 30239992635415) (lf 981868287690702872) (lf 30239992635415) (lf 30239992635415)) (node (lf 1810525) (lf 917568) (lf 1810525) (lf 1810525)) (node (lf 8255332411) (lf 1062957277017636932) (lf 8255332411) (lf 8255332411))) (node (node (lf 1269787) (lf 107212853313564) (lf 9002893914660080746552) (lf 1269787)) (node (lf 68723839311925) (lf 6863008536317934354460) (lf 68723839311925) (lf 68723839311925)) (node (lf 1925315) (lf 123159664394326) (lf 1925315) (lf 1925315)) (node (lf 2056383) (lf 8117233999950018412552) (lf 2056383) (lf 2056383)))) (node (node (node (lf 4630618117) (lf 3260715) (lf 8117396131735627300876) (lf 4630618117)) (node (lf 2214830097) (lf 13826023502) (lf 9003074085033454960744) (lf 2214830097)) (node (lf 15638012101) (lf 1135043453861691438) (lf 15638012101) (lf 15638012101)) (node (lf 13429734148749317144652) (lf 747678908379611156) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 1155085) (lf 3490135) (lf 7748479269057321205780) (lf 1155085)) (node (lf 1466419) (lf 900822184887795728) (lf 1466419) (lf 1466419)) (node (lf 1089990970752647314) (lf 100063074844726) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 138554908754148) (lf 1098976173398417458) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 85772108734596) (lf 10939367491) (lf 9002902914162754109482) (lf 85772108734596)) (node (lf 9076653868811560468630) (lf 83567984508952) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 139103322218715) (lf 1008916274136842312) (lf 139103322218715) (lf 139103322218715)) (node (lf 68727732019261) (lf 945866978798223434) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 14698373275) (lf 117660831105070) (lf 9003074058645175894072) (lf 14698373275)) (node (lf 1564859) (lf 963856087936139292) (lf 1564859) (lf 1564859)) (node (lf 15906709733) (lf 1117015860944175200) (lf 15906709733) (lf 15906709733)) (node (lf 8657838145) (lf 8117369107938839773192) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 2617434119) (lf 3277113) (lf 9002893890470824935436) (lf 2617434119)) (node (lf 19596214276) (lf 981902377450422358) (lf 19596214276) (lf 19596214276)) (node (lf 99740291233317385788735498) (lf 1008908577555300404) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16040911055) (lf 1044940126843371540) (lf 16040911055) (lf 16040911055))) (node (node (lf 1140973579) (lf 3514795) (lf 9002902902068126203924) (lf 1140973579)) (node (lf 133602945163411) (lf 963883575726948368) (lf 133602945163411) (lf 133602945163411)) (node (lf 15101255833) (lf 12482773050) (lf 15101255833) (lf 15101255833)) (node (lf 16577781943) (lf 1044940129259290680) (lf 16577781943) (lf 16577781943))) (node (node (lf 14429642887) (lf 10939367440) (lf 8117450195821876772914) (lf 14429642887)) (node (lf 16711622809) (lf 83570400526360) (lf 16711622809) (lf 16711622809)) (node (lf 1827031) (lf 8265123239698251857992) (lf 1827031) (lf 1827031)) (node (lf 141304224719069) (lf 1098993765584724050) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 85837127663781805736230924) (lf 123158389325876) (lf 9002956967253887303740) (lf 85837127663781805736230924)) (node (lf 1663171) (lf 113260167282716) (lf 1663171) (lf 1663171)) (node (lf 15638257831) (lf 860288693024784392) (lf 15638257831) (lf 15638257831)) (node (lf 3482023) (lf 7748479262460251439112) (lf 3482023) (lf 3482023)))) (node (node (node (lf 13745036271621) (lf 3178821) (lf 9003056020057410568204) (lf 13745036271621)) (node (lf 12416508041) (lf 83566373568528) (lf 12416508041) (lf 12416508041)) (node (lf 59928551661581) (lf 109958679560244) (lf 59928551661581) (lf 59928551661581)) (node (lf 8255332435) (lf 990883183862710310) (lf 8255332435) (lf 8255332435))) (node (node (lf 1812111379) (lf 3285391) (lf 7231925408891845099558) (lf 1812111379)) (node (lf 4094107701) (lf 85772107743256) (lf 4094107701) (lf 4094107701)) (node (lf 51133398212635) (lf 1008916274136809536) (lf 51133398212635) (lf 51133398212635)) (node (lf 16712130745) (lf 1044940129527726140) (lf 16712130745) (lf 16712130745))) (node (node (lf 84122774184073) (lf 10939990040) (lf 9003056040948131495986) (lf 84122774184073)) (node (lf 102816351084699) (lf 85766202310684) (lf 102816351084699) (lf 102816351084699)) (node (lf 942181) (lf 1135026961187029068) (lf 942181) (lf 942181)) (node (lf 1056879) (lf 6936606350433440595976) (lf 1056879) (lf 1056879))) (node (node (lf 121508719730829) (lf 927843788759089210) (lf 8117513256112264724548) (lf 121508719730829)) (node (lf 98531217821735768226848834) (lf 100059182432302) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 16712016103) (lf 1062954524547579912) (lf 16712016103) (lf 16712016103)) (node (lf 3277077) (lf 9002956938666584981512) (lf 3277077) (lf 3277077)))))) (node (node (node (node (node (lf 90119) (lf 3490073) (lf 9003056017858387312648) (lf 90119)) (node (lf 8117414155484147122316) (lf 1135009371618508858) (lf 9003002007648207601732) (lf 8117414155484147122316)) (node (lf 118211393167559) (lf 113254932578350) (lf 118211393167559) (lf 118211393167559)) (node (lf 16712016073) (lf 666609717040283660) (lf 16712016073) (lf 16712016073))) (node (node (lf 9740205143286557491204) (lf 3342661) (lf 8707610881700160389140) (lf 9740205143286557491204)) (node (lf 1908873) (lf 10200743952) (lf 1908873) (lf 1908873)) (node (lf 13893198023) (lf 123151745384500) (lf 13893198023) (lf 13893198023)) (node (lf 16443662547) (lf 1098983323579875366) (lf 16443662547) (lf 16443662547))) (node (node (lf 5570453523) (lf 3482023) (lf 9002839861568947552294) (lf 5570453523)) (node (lf 64325255864341) (lf 83567984361496) (lf 64325255864341) (lf 64325255864341)) (node (lf 138003542139083) (lf 117653516156992) (lf 138003542139083) (lf 138003542139083)) (node (lf 136905641238713) (lf 1098981670956818492) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 12416393367) (lf 107212585173016) (lf 7748479288848530505784) (lf 12416393367)) (node (lf 9224227824150620029082) (lf 819740897712701468) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 13060808272824844976194) (lf 117661569302606) (lf 13060808272824844976194) (lf 13060808272824844976194)) (node (lf 974959) (lf 8559919828922833928200) (lf 974959) (lf 974959)))) (node (node (node (lf 1597579) (lf 3309861) (lf 6789167508031340363788) (lf 1597579)) (node (lf 1564833) (lf 109962102440008) (lf 8707854105766852788298) (lf 1564833)) (node (lf 13490512069) (lf 13422362670) (lf 13490512069) (lf 13490512069)) (node (lf 15772246187) (lf 945860934504169484) (lf 15772246187) (lf 15772246187))) (node (node (lf 5033517067) (lf 3490127) (lf 7231952420594004721684) (lf 5033517067)) (node (lf 15906201741) (lf 109955995041808) (lf 15906201741) (lf 15906201741)) (node (lf 63227757748243) (lf 1135024762163740724) (lf 63227757748243) (lf 63227757748243)) (node (lf 112434676557187077582389300) (lf 860290894866645042) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 10182836931263069331474) (lf 3416479) (lf 7453313361573549899818) (lf 10182836931263069331474)) (node (lf 101717107957927) (lf 819738699360550936) (lf 101717107957927) (lf 101717107957927)) (node (lf 51133398229021) (lf 1135026961187029056) (lf 51133398229021) (lf 51133398229021)) (node (lf 16980599003) (lf 909835982755938374) (lf 16980599003) (lf 16980599003))) (node (node (lf 3959644171) (lf 963877533110681628) (lf 9002902921859335503928) (lf 3959644171)) (node (lf 11658900736126696718364) (lf 9150404801462079504412) (lf 11658900736126696718364) (lf 11658900736126696718364)) (node (lf 1876069) (lf 15033303136) (lf 1876069) (lf 1876069)) (node (lf 9445859000902036996286) (lf 6789167505832317108232) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 10000343173) (lf 3457327) (lf 7453331359479384997900) (lf 10000343173)) (node (lf 6509830169) (lf 14362894422) (lf 6509830169) (lf 6509830169)) (node (lf 15638012041) (lf 12214255668) (lf 15638012041) (lf 15638012041)) (node (lf 16980484325) (lf 860288693830090772) (lf 16980484325) (lf 16980484325))) (node (node (lf 42332338626565) (lf 3178845) (lf 7305793440084505690132) (lf 42332338626565)) (node (lf 63225878454323) (lf 123151745286160) (lf 63225878454323) (lf 63225878454323)) (node (lf 12618104422856248573974) (lf 12214435894) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 7986896983) (lf 882806686598291512) (lf 7986896983) (lf 7986896983))) (node (node (lf 5838675991) (lf 89620398407696) (lf 7231952437086679138354) (lf 5838675991)) (node (lf 35737953558553) (lf 1116976278525181976) (lf 35737953558553) (lf 35737953558553)) (node (lf 123160135155868) (lf 8043708267617806041160) (lf 123160135155868) (lf 123160135155868)) (node (lf 114852675792889672658419804) (lf 1044946171204460618) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 51129237069837) (lf 102259078152244) (lf 8707746011679214305340) (lf 51129237069837)) (node (lf 11806492703664705601592) (lf 900805692481929244) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 16443547845) (lf 107764958093380) (lf 16443547845) (lf 16443547845)) (node (lf 3162371) (lf 7231952413996934955016) (lf 3162371) (lf 3162371)))) (node (node (node (lf 13355786375) (lf 3178813) (lf 8560199054298754662412) (lf 13355786375)) (node (lf 1368103) (lf 1117012565295038554) (lf 1368103) (lf 1368103)) (node (lf 1053955576127045770) (lf 524340) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 13577380161132323242088) (lf 1098959680724262932) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 13892706443) (lf 3309923) (lf 9002920916466635718676) (lf 13892706443)) (node (lf 1089973376418857106) (lf 16643981328) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 15101141145) (lf 12482871354) (lf 15101141145) (lf 15101141145)) (node (lf 66528306077753) (lf 1098979471933562936) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 31337759301653) (lf 117660831105040) (lf 8117459203021131530290) (lf 31337759301653)) (node (lf 33539064422427) (lf 123155503644696) (lf 33539064422427) (lf 33539064422427)) (node (lf 12987084341976450695200) (lf 963883575726948428) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 139104664527069) (lf 1098999268176199772) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 121506572230797) (lf 878304194132918326) (lf 9003056046445689634876) (lf 121506572230797)) (node (lf 97926681079912863791333380) (lf 9298086840443081441308) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15503777959) (lf 882780300131205128) (lf 15503777959) (lf 15503777959)) (node (lf 3293449) (lf 7305793433487435923464) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 9518817189505810874372) (lf 3473693) (lf 6789068428839538032652) (lf 9518817189505810874372)) (node (lf 270351) (lf 1335360) (lf 8560199086184591867974) (lf 270351)) (node (lf 118211393151111) (lf 138546787024942) (lf 118211393151111) (lf 118211393151111)) (node (lf 7315742795) (lf 860285394758287372) (lf 7315742795) (lf 7315742795))) (node (node (lf 10268778629) (lf 3260743) (lf 8560054943508725055508) (lf 10268778629)) (node (lf 32438747488267) (lf 837755296490422288) (lf 32438747488267) (lf 32438747488267)) (node (lf 13893165199) (lf 963883575726948404) (lf 13893165199) (lf 13893165199)) (node (lf 16846315731) (lf 882810541734133802) (lf 16846315731) (lf 16846315731))) (node (node (lf 14161191059) (lf 3277173) (lf 9002893904764476096550) (lf 14161191059)) (node (lf 7852171285) (lf 819738698689445912) (lf 7852171285) (lf 7852171285)) (node (lf 138003407855771) (lf 136347495530560) (lf 138003407855771) (lf 138003407855771)) (node (lf 16712016057) (lf 909834883244310596) (lf 16712016057) (lf 16712016057))) (node (node (lf 10268876937) (lf 89620667072540) (lf 9002857885863061717048) (lf 10268876937)) (node (lf 35738222026805) (lf 85767007666204) (lf 35738222026805) (lf 35738222026805)) (node (lf 1876163) (lf 138552290541646) (lf 1876163) (lf 1876163)) (node (lf 2105595) (lf 6272559592575707807752) (lf 2105595) (lf 2105595)))) (node (node (node (lf 1089541) (lf 3227943) (lf 7231925394598193938444) (lf 1089541)) (node (lf 1826971) (lf 622659) (lf 8707854110164899299410) (lf 1826971)) (node (lf 13490512009) (lf 14362001454) (lf 13490512009) (lf 13490512009)) (node (lf 62129722712141) (lf 1044940126306500620) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 13624254603) (lf 3227987) (lf 8117396136133673811988) (lf 13624254603)) (node (lf 15906349197) (lf 123151745187856) (lf 15906349197) (lf 15906349197)) (node (lf 12470512451469747699730) (lf 138546787516468) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 13724936103172250566708) (lf 891817741525762098) (lf 13724936103172250566708) (lf 13724936103172250566708))) (node (node (lf 86321931657363) (lf 3383707) (lf 7231970447087142141994) (lf 86321931657363)) (node (lf 100617327796375) (lf 8264961083723387158552) (lf 100617327796375) (lf 100617327796375)) (node (lf 68725987057693) (lf 136347495825472) (lf 68725987057693) (lf 68725987057693)) (node (lf 16846250203) (lf 990900776048754758) (lf 16846250203) (lf 16846250203))) (node (node (lf 10537361547) (lf 89620667564060) (lf 9002920936257845018680) (lf 10537361547)) (node (lf 16980091037) (lf 8264979100320919928860) (lf 16980091037) (lf 16980091037)) (node (lf 860261) (lf 16912449648) (lf 860261) (lf 860261)) (node (lf 8658067553) (lf 8560054936911655288840) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 13221666949) (lf 3227955) (lf 8707709956493916209164) (lf 13221666949)) (node (lf 10805813401) (lf 1335408) (lf 10805813401) (lf 10805813401)) (node (lf 58829979623499) (lf 100063074762804) (lf 58829979623499) (lf 58829979623499)) (node (lf 7584211047) (lf 891817739512496148) (lf 7584211047) (lf 7584211047))) (node (node (lf 9887797112474236461066) (lf 3342685) (lf 8560172037099036901396) (lf 9887797112474236461066)) (node (lf 63225878437907) (lf 13422362640) (lf 63225878437907) (lf 63225878437907)) (node (lf 16577650887) (lf 123157516910646) (lf 16577650887) (lf 16577650887)) (node (lf 16712130803) (lf 891813887665029176) (lf 16712130803) (lf 16712130803))) (node (node (lf 10268893331) (lf 10939170832) (lf 8707691962986127622194) (lf 10268893331)) (node (lf 66524816023605) (lf 7896107267041817853976) (lf 66524816023605) (lf 66524816023605)) (node (lf 138553499295900) (lf 119860189937736) (lf 138553499295900) (lf 138553499295900)) (node (lf 139105067245805) (lf 1098989367538212938) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 51131384569877) (lf 113260637044788) (lf 9002902924058358759484) (lf 51131384569877)) (node (lf 1597507) (lf 8265042150715703230492) (lf 1597507) (lf 1597507)) (node (lf 7047274535) (lf 860268901815189512) (lf 7047274535) (lf 7047274535)) (node (lf 3227907) (lf 8117396129536604045320) (lf 3227907) (lf 3227907)))) (node (node (node (lf 13355901063) (lf 3375425) (lf 8560235083095773691916) (lf 13355901063)) (node (lf 1324114369164140550) (lf 1117015865977405536) (lf 1324114369164140550) (lf 1324114369164140550)) (node (lf 59928551710789) (lf 7516717108) (lf 59928551710789) (lf 59928551710789)) (node (lf 1657395039200706664) (lf 882810541465698342) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 18143082815497) (lf 3309929) (lf 8707854076080038838292) (lf 18143082815497)) (node (lf 64325255864371) (lf 123152819290128) (lf 64325255864371) (lf 64325255864371)) (node (lf 123159665246360) (lf 12483166266) (lf 123159665246360) (lf 123159665246360)) (node (lf 13872496543863466164280) (lf 891816086688284732) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 31338296188937) (lf 136350381572112) (lf 8560199075189475590194) (lf 31338296188937)) (node (lf 94902964506261946789871642) (lf 9298140881439586730008) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 15101304993) (lf 15033172044) (lf 15101304993) (lf 15101304993)) (node (lf 9445872513900345131196) (lf 1099005865245966440) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 121506840682645) (lf 13087719478) (lf 8560181070686570725444) (lf 121506840682645)) (node (lf 125357748953282) (lf 136349911810076) (lf 125357748953282) (lf 125357748953282)) (node (lf 62129454243913) (lf 909801897895477256) (lf 62129454243913) (lf 62129454243913)) (node (lf 3293453) (lf 9002893888271801679880) (lf 3293453) (lf 3293453))))) (node (node (node (node (lf 1335429) (lf 3440927) (lf 7453151215494289850380) (lf 1335429)) (node (lf 778267) (lf 123156241842240) (lf 8707908146763358076998) (lf 778267)) (node (lf 8486430125394151096454) (lf 12482723886) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16040960235) (lf 860290892316508172) (lf 16040960235) (lf 16040960235))) (node (node (lf 900803497552822404) (lf 3195211) (lf 7231925398996240449556) (lf 900803497552822404)) (node (lf 12550758539) (lf 1008892084880637968) (lf 12550758539) (lf 12550758539)) (node (lf 8781650092016033906830) (lf 1135020364117164084) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 2007157) (lf 990896932791222314) (lf 2007157) (lf 2007157))) (node (node (lf 14161240211) (lf 3375481) (lf 9003056034351061729318) (lf 14161240211)) (node (lf 31339772796951) (lf 83567984410648) (lf 31339772796951) (lf 31339772796951)) (node (lf 9224371956933029675162) (lf 14362001472) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 8389615707) (lf 990899676537126980) (lf 8389615707) (lf 8389615707))) (node (node (lf 12416458905) (lf 89620667170844) (lf 8117450199120411656248) (lf 12416458905)) (node (lf 68723570860085) (lf 1008892084880834588) (lf 68723570860085) (lf 68723570860085)) (node (lf 1892547) (lf 981897975981359182) (lf 1892547) (lf 1892547)) (node (lf 2105535) (lf 7231790284410349322248) (lf 2105535) (lf 2105535)))) (node (node (node (lf 4630585349) (lf 3162411) (lf 7231952416195958210572) (lf 4630585349)) (node (lf 8191210140627507527822) (lf 123156241842252) (lf 8707908158857985982556) (lf 8191210140627507527822)) (node (lf 1646789) (lf 16912449582) (lf 1646789) (lf 1646789)) (node (lf 68727060930637) (lf 1098983321835044876) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 13624369291) (lf 3359063) (lf 7231970434992514236436) (lf 13624369291)) (node (lf 11142112669538808283150) (lf 12214255632) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 1089990970954113218) (lf 12214337590) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 1135043461982863588) (lf 1044932977064927282) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 85772108734610) (lf 10939293712) (lf 8560172049193664806954) (lf 85772108734610)) (node (lf 9076653869361651925158) (lf 837753098675372056) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 12839492374438441861148) (lf 13422395464) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 2072701) (lf 1062958370959122502) (lf 2072701) (lf 2072701))) (node (node (lf 14698111123) (lf 107214597963822) (lf 9003002001051137835064) (lf 14698111123)) (node (lf 516155) (lf 900805692213428252) (lf 516155) (lf 516155)) (node (lf 7852564549) (lf 9298167937122211463254) (lf 7852564549) (lf 7852564549)) (node (lf 8658034753) (lf 7305712368694143107080) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 2617319431) (lf 3424567) (lf 8117450174931155845132) (lf 2617319431)) (node (lf 1368227) (lf 16644595832) (lf 1368227) (lf 1368227)) (node (lf 99739700883462732043010058) (lf 900822184887795764) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 7449927727) (lf 945860935041040404) (lf 7449927727) (lf 7449927727))) (node (node (lf 10537246853) (lf 3440993) (lf 8117459186528457113620) (lf 10537246853)) (node (lf 11289920815357093109778) (lf 117653516156944) (lf 11289920815357093109778) (lf 11289920815357093109778)) (node (lf 9076798001593970114710) (lf 8265123229802647207990) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16577880279) (lf 945857083193573432) (lf 16577880279) (lf 16577880279))) (node (node (lf 12282159251) (lf 107214597963792) (lf 8560136024794692288562) (lf 12282159251)) (node (lf 12416639129) (lf 10201169944) (lf 12416639129) (lf 12416639129)) (node (lf 778319) (lf 138551887888456) (lf 778319) (lf 778319)) (node (lf 139105067180221) (lf 1062964973599031378) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 85837127663781805736280084) (lf 117658683621428) (lf 8707773033276978577468) (lf 85837127663781805736280084)) (node (lf 680003) (lf 1008892084881031196) (lf 680003) (lf 680003)) (node (lf 16040927463) (lf 860280996443275272) (lf 16040927463) (lf 16040927463)) (node (lf 3318163) (lf 7231970428395444469768) (lf 3318163) (lf 3318163)))) (node (node (node (lf 13745036271623) (lf 3506497) (lf 8707854071681992327180) (lf 13745036271623)) (node (lf 1515687) (lf 138549404860528) (lf 1515687) (lf 1515687)) (node (lf 59928551710733) (lf 927851479636181044) (lf 59928551710733) (lf 59928551710733)) (node (lf 7852679219) (lf 945860936248999974) (lf 7852679219) (lf 7852679219))) (node (node (lf 1224996691971784712) (lf 3244397) (lf 9003074038853966594068) (lf 1224996691971784712)) (node (lf 3557187605) (lf 702645108243398680) (lf 3557187605) (lf 3557187605)) (node (lf 1794139) (lf 109956263641152) (lf 1794139) (lf 1794139)) (node (lf 16712130805) (lf 945859282216828988) (lf 16712130805) (lf 16712130805))) (node (node (lf 10330428896601853558792) (lf 107212584681496) (lf 8560280139982768406578) (lf 10330428896601853558792)) (node (lf 103916399648939) (lf 9298275989428408090648) (lf 103916399648939) (lf 103916399648939)) (node (lf 1843361) (lf 981902372551442508) (lf 1843361) (lf 1843361)) (node (lf 9445872510601273245884) (lf 5460866824533992112136) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 103914386137229) (lf 1135007172595253302) (lf 8560199085085080240196) (lf 103914386137229)) (node (lf 125357547602052) (lf 1008892085954936860) (lf 125357547602052) (lf 125357547602052)) (node (lf 13282160193960349040712) (lf 990866691188293640) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3457297) (lf 7748542312855034740744) (lf 3457297) (lf 3457297))))) (node (node (node (node (lf 1335431) (lf 3178789) (lf 8707529812508821061644) (lf 1335431)) (node (lf 86441664369572614215221262) (lf 138549404860480) (lf 8560235117180634153034) (lf 86441664369572614215221262)) (node (lf 57729259987013) (lf 123151745286190) (lf 57729259987013) (lf 57729259987013)) (node (lf 16040943819) (lf 891817738975625228) (lf 16040943819) (lf 16040943819))) (node (node (lf 2885787659) (lf 3342667) (lf 8560090972305744085012) (lf 2885787659)) (node (lf 1400973) (lf 136347495284752) (lf 1400973) (lf 1400973)) (node (lf 1835214) (lf 16643981364) (lf 1835214) (lf 1835214)) (node (lf 68727597867061) (lf 1062942977796333610) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 29138736029715) (lf 3539321) (lf 7231925411090868355114) (lf 29138736029715)) (node (lf 65424633258023) (lf 1008889885857579032) (lf 65424633258023) (lf 65424633258023)) (node (lf 53332555817037) (lf 16643981376) (lf 53332555817037) (lf 53332555817037)) (node (lf 8255266875) (lf 1062957271447494724) (lf 8255266875) (lf 8255266875))) (node (node (lf 1946378259) (lf 927831143905607708) (lf 7453376419664914595896) (lf 1946378259)) (node (lf 68723839311901) (lf 819740898383806492) (lf 68723839311901) (lf 68723839311901)) (node (lf 1925283) (lf 14362214486) (lf 1925283) (lf 1925283)) (node (lf 2023663) (lf 8559955857719852957704) (lf 2023663) (lf 2023663)))) (node (node (node (lf 172037) (lf 3309867) (lf 8560117989505461846028) (lf 172037)) (node (lf 4362346525) (lf 981897979403911246) (lf 4362346525) (lf 4362346525)) (node (lf 13490495625) (lf 837769590141796404) (lf 13490495625) (lf 13490495625)) (node (lf 13429788193594314408012) (lf 860280997248581652) (lf 13429788193594314408012) (lf 13429788193594314408012))) (node (node (lf 15944059559947) (lf 3359067) (lf 8117414150532183326740) (lf 15944059559947)) (node (lf 32439284441139) (lf 12482723856) (lf 32439284441139) (lf 32439284441139)) (node (lf 8929206034056095482002) (lf 1116992771199598646) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 138555110105316) (lf 1098983324385181746) (lf 138555110105316) (lf 138555110105316))) (node (node (lf 1237015) (lf 113260637044803) (lf 9002920928561263624234) (lf 1237015)) (node (lf 1515577) (lf 10201071640) (lf 1515577) (lf 1515577)) (node (lf 123709890977949) (lf 109958679593032) (lf 123709890977949) (lf 123709890977949)) (node (lf 68727329366109) (lf 990902981514461258) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 8043618171440365453450) (lf 100066497314868) (lf 7305793462074738245692) (lf 8043618171440365453450)) (node (lf 1564855) (lf 1008892084880932892) (lf 1564855) (lf 1564855)) (node (lf 16443580645) (lf 1135030259722092640) (lf 16443580645) (lf 16443580645)) (node (lf 17249050873) (lf 8560090965708674318344) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 4765048839) (lf 3359035) (lf 8560181039900245147660) (lf 4765048839)) (node (lf 19596607540) (lf 117658683834454) (lf 19596607540) (lf 19596607540)) (node (lf 129207314800843) (lf 102262098051124) (lf 129207314800843) (lf 129207314800843)) (node (lf 131407344877774) (lf 1044916484390510612) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 1140973575) (lf 3539297) (lf 7748542319452104507412) (lf 1140973575)) (node (lf 133603213598867) (lf 113257214492688) (lf 133603213598867) (lf 133603213598867)) (node (lf 16711868617) (lf 1008908577555349562) (lf 16711868617) (lf 16711868617)) (node (lf 16577650871) (lf 1044936275599810616) (lf 16577650871) (lf 16577650871))) (node (node (lf 14429905047) (lf 113260637044752) (lf 8560172053591711318066) (lf 14429905047)) (node (lf 136351858475160) (lf 1116976278525280280) (lf 136351858475160) (lf 136351858475160)) (node (lf 1827023) (lf 9150593976835685220424) (lf 1827023) (lf 1827023)) (node (lf 141304224719037) (lf 1044956072647655516) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 86322065875085) (lf 10939662388) (lf 8560280145480326545468) (lf 86322065875085)) (node (lf 1728707) (lf 7896134290838605381660) (lf 1728707) (lf 1728707)) (node (lf 16040911047) (lf 828737104602660872) (lf 16040911047) (lf 16040911047)) (node (lf 3383707) (lf 8117414143935113560072) (lf 3383707) (lf 3383707)))) (node (node (node (lf 40133315338245) (lf 3195205) (lf 9003074034455920082956) (lf 40133315338245)) (node (lf 15637880999) (lf 819738698689216528) (lf 15637880999) (lf 15637880999)) (node (lf 59929625468941) (lf 1135017065582231604) (lf 59929625468941) (lf 59929625468941)) (node (lf 8255332403) (lf 1044940128051331110) (lf 8255332403) (lf 8255332403))) (node (node (lf 3422724115) (lf 3375473) (lf 8707664934791293583398) (lf 3422724115)) (node (lf 33538930286613) (lf 8264843990133075312664) (lf 33538930286613) (lf 33538930286613)) (node (lf 67626072694811) (lf 109958679560256) (lf 67626072694811) (lf 67626072694811)) (node (lf 141303956283625) (lf 1044938474623066172) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 101715094462613) (lf 13087473688) (lf 9003074055346641010738) (lf 101715094462613)) (node (lf 138001260109995) (lf 900805692213280796) (lf 138001260109995) (lf 138001260109995)) (node (lf 876647) (lf 123152819290188) (lf 876647) (lf 876647)) (node (lf 1056863) (lf 7231754255613330292744) (lf 1056863) (lf 1056863))) (node (node (lf 6936696433977169445004) (lf 12483584058) (lf 8560235113882099269700) (lf 6936696433977169445004)) (node (lf 98530627489893313900199942) (lf 102258474123310) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 15638257865) (lf 1062924286098661384) (lf 15638257865) (lf 15638257865)) (node (lf 3293461) (lf 8560280116893024223240) (lf 3293461) (lf 3293461)))))) (node (node (node (node (node (lf 155655) (lf 3522841) (lf 9003074032256896827400) (lf 155655)) (node (lf 8117414157133615890572) (lf 10939367488) (lf 8707908145663846449220) (lf 8117414157133615890572)) (node (lf 127007486189767) (lf 426030) (lf 127007486189767) (lf 127007486189767)) (node (lf 1117020816129425608) (lf 747674510333100044) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 10268778631) (lf 3162439) (lf 9002758786880050085908) (lf 10268778631)) (node (lf 15637880969) (lf 1008889885857349648) (lf 15637880969) (lf 15637880969)) (node (lf 16040714443) (lf 7516815412) (lf 16040714443) (lf 16040714443)) (node (lf 16443662515) (lf 1098969576328912934) (lf 16443662515) (lf 16443662515))) (node (node (lf 10134659219) (lf 3506545) (lf 7231970444888118886438) (lf 10134659219)) (node (lf 4094074901) (lf 10200924184) (lf 4094074901) (lf 4094074901)) (node (lf 121510733373595) (lf 119852807848000) (lf 121510733373595) (lf 121510733373595)) (node (lf 16712114361) (lf 891820491177246788) (lf 16712114361) (lf 16712114361))) (node (node (lf 88520954912905) (lf 1116982327987077144) (lf 8117414170323392626744) (lf 88520954912905)) (node (lf 9224227824150619963546) (lf 837755296490618908) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1892581) (lf 119860592590926) (lf 1892581) (lf 1892581)) (node (lf 974943) (lf 8707493781512778776584) (lf 974943) (lf 974943)))) (node (node (node (lf 1335443) (lf 3326245) (lf 9002776796880513089548) (lf 1335443)) (node (lf 1269911) (lf 1117002669690388552) (lf 8707908148962381332554) (lf 1269911)) (node (lf 13490512069) (lf 622638) (lf 13490512069) (lf 13490512069)) (node (lf 9224444023324234301610) (lf 945832893937762316) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 9597722763) (lf 3539279) (lf 7305739396888977145876) (lf 9597722763)) (node (lf 1548429) (lf 5100699664) (lf 1548429) (lf 1548429)) (node (lf 63228026183699) (lf 1008926169741606964) (lf 63228026183699) (lf 63228026183699)) (node (lf 13724936103172250681396) (lf 846774592856358962) (lf 13724936103172250681396) (lf 13724936103172250681396))) (node (node (lf 10182836929063844724740) (lf 3506557) (lf 8560118005998136262698) (lf 10182836929063844724740)) (node (lf 101717107957911) (lf 7379517368183718068248) (lf 101717107957911) (lf 101717107957911)) (node (lf 68725718605853) (lf 123152819290176) (lf 68725718605853) (lf 68725718605853)) (node (lf 16980598971) (lf 945864786217418822) (lf 16980598971) (lf 16980598971))) (node (node (lf 6107389979) (lf 981874339434151964) (lf 8117477220718175928376) (lf 6107389979)) (node (lf 12685107357) (lf 837755296893321244) (lf 12685107357) (lf 12685107357)) (node (lf 7315726437) (lf 136354475212896) (lf 7315726437) (lf 7315726437)) (node (lf 2105473) (lf 6936741458422261956616) (lf 2105473) (lf 2105473)))) (node (node (node (lf 13221568645) (lf 3506479) (lf 7748479264659274694668) (lf 13221568645)) (node (lf 4362346513) (lf 14631329882) (lf 4362346513) (lf 4362346513)) (node (lf 1663051) (lf 963870381587218484) (lf 1663051) (lf 1663051)) (node (lf 138554371817700) (lf 860290892853379092) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 42333143965709) (lf 3244381) (lf 7453367392674450538516) (lf 42333143965709)) (node (lf 63225475784723) (lf 136347495432208) (lf 63225475784723) (lf 63225475784723)) (node (lf 14430134471) (lf 963870381587398710) (lf 14430134471) (lf 14430134471)) (node (lf 7986896951) (lf 882810542673657912) (lf 7986896951) (lf 7986896951))) (node (node (lf 3691175955) (lf 107212584452112) (lf 7305739413381651562546) (lf 3691175955)) (node (lf 66524816023607) (lf 1134990677303099416) (lf 66524816023607) (lf 66524816023607)) (node (lf 1135030266232520860) (lf 8265069196502723313736) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 114852675792889672658419772) (lf 1062960575552520266) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 18143888187405) (lf 10939269172) (lf 9002893916859104002108) (lf 18143888187405)) (node (lf 96718788228421268288241696) (lf 7600959364060951412764) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1099008067021611204) (lf 127556167467103) (lf 1099008067021611204) (lf 1099008067021611204)) (node (lf 3187075) (lf 7305739390291907379208) (lf 3187075) (lf 3187075)))) (node (node (node (lf 11208351879) (lf 3244349) (lf 8707773006888699510796) (lf 11208351879)) (node (lf 30239724199943) (lf 1135026963804553306) (lf 30239724199943) (lf 30239724199943)) (node (lf 1053962173196812426) (lf 117653516058676) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 1657386792662171752) (lf 860285396503117862) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 13892706439) (lf 3342691) (lf 8560235087493820203028) (lf 13892706439)) (node (lf 8929061901273685835922) (lf 16912449552) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 16711950489) (lf 1008908577555447866) (lf 16711950489) (lf 16711950489)) (node (lf 70926621024313) (lf 882810542942093372) (lf 70926621024313) (lf 70926621024313))) (node (node (lf 31337759301641) (lf 119857706909712) (lf 8560181060790966075442) (lf 31337759301641)) (node (lf 32439015923739) (lf 10201464856) (lf 32439015923739) (lf 32439015923739)) (node (lf 12987084341976450695200) (lf 981897974504865868) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 139104664527037) (lf 1098999263142862940) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 121508719730843) (lf 100066497396790) (lf 9003074060844199149628) (lf 121508719730843)) (node (lf 11953940559313576148996) (lf 119857237147676) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 9076870068535266164902) (lf 891817738707189768) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3326217) (lf 8117450172732132589576) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 1106053) (lf 3490077) (lf 6936642381429482881036) (lf 1106053)) (node (lf 778273) (lf 548928) (lf 8707809067571555745862) (lf 778273)) (node (lf 127007486173319) (lf 100059853537326) (lf 127007486173319) (lf 127007486173319)) (node (lf 7315742763) (lf 801717705861644300) (lf 7315742763) (lf 7315742763))) (node (node (lf 110511187370117) (lf 3293511) (lf 9002776801278559600660) (lf 110511187370117)) (node (lf 58827831894059) (lf 85766202163216) (lf 58827831894059) (lf 58827831894059)) (node (lf 16040714383) (lf 981897974504865844) (lf 16040714383) (lf 16040714383)) (node (lf 16846315699) (lf 882798991828877354) (lf 16846315699) (lf 16846315699))) (node (node (lf 12013723795) (lf 3309941) (lf 9002902911963730853926) (lf 12013723795)) (node (lf 93091568025198314593337364) (lf 837753097467363352) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 138003407790235) (lf 138546787221568) (lf 138003407790235) (lf 138003407790235)) (node (lf 9445854497302812360888) (lf 945863686705791044) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 12416393365) (lf 819744752848519196) (lf 7305793459875714990136) (lf 12416393365)) (node (lf 35738222026781) (lf 927827290380206108) (lf 35738222026781) (lf 35738222026781)) (node (lf 1876131) (lf 8043744299713359953998) (lf 1876131) (lf 1876131)) (node (lf 2105591) (lf 6567707497755597504520) (lf 2105591) (lf 2105591)))) (node (node (node (lf 872488965) (lf 3260711) (lf 8117369110137863028748) (lf 872488965)) (node (lf 1237135) (lf 1597516) (lf 8707908153360427843666) (lf 1237135)) (node (lf 15638012103) (lf 15033172014) (lf 15638012103) (lf 15638012103)) (node (lf 68726792478797) (lf 1044912086343999500) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 11476787339) (lf 3277139) (lf 8560117993903508357140) (lf 11476787339)) (node (lf 129754989936780) (lf 7516618768) (lf 129754989936780) (lf 129754989936780)) (node (lf 12470512453668770955282) (lf 837769591349788726) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 139104933028083) (lf 891810589130145842) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 86321931657349) (lf 3473791) (lf 9002857878166480322602) (lf 86321931657349)) (node (lf 135801968418983) (lf 819738702581776408) (lf 135801968418983) (lf 135801968418983)) (node (lf 68725718491165) (lf 138546787516480) (lf 68725718491165) (lf 68725718491165)) (node (lf 16846250171) (lf 1044943978019749958) (lf 16846250171) (lf 16846250171))) (node (node (lf 12550643867) (lf 1116982328255512604) (lf 9002956965054864048184) (lf 12550643867)) (node (lf 138551150198940) (lf 837755300114546716) (lf 138551150198940) (lf 138551150198940)) (node (lf 7852630117) (lf 138555109113976) (lf 7852630117) (lf 7852630117)) (node (lf 8658067521) (lf 9002776794681489833992) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 882786900221427845) (lf 3277107) (lf 9002857861673805905932) (lf 882786900221427845)) (node (lf 15100813469) (lf 917571) (lf 15100813469) (lf 15100813469)) (node (lf 58829979639883) (lf 1116992771199516724) (lf 58829979639883) (lf 58829979639883)) (node (lf 7584211023) (lf 891794096455729172) (lf 7584211023) (lf 7584211023))) (node (node (lf 9887797112474035109892) (lf 3318163) (lf 8707745989688981749780) (lf 9887797112474035109892)) (node (lf 11289668611578937106450) (lf 963880277192015888) (lf 11289668611578937106450) (lf 11289668611578937106450)) (node (lf 14430036119) (lf 12214730806) (lf 14430036119) (lf 14430036119)) (node (lf 16712130791) (lf 909832140437930040) (lf 16712130791) (lf 16712130791))) (node (node (lf 10268893319) (lf 4496719888) (lf 9002839868166017318962) (lf 10268893319)) (node (lf 66524279119897) (lf 900803495874592792) (lf 66524279119897) (lf 66524279119897)) (node (lf 794719) (lf 123158724870216) (lf 794719) (lf 794719)) (node (lf 139105067245789) (lf 990907373118521426) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 51131384569869) (lf 1335348) (lf 7748542341442337062972) (lf 51131384569869)) (node (lf 565315) (lf 9150485866255372320796) (lf 565315) (lf 565315)) (node (lf 7986798663) (lf 666607518017028104) (lf 7986798663) (lf 7986798663)) (node (lf 3260675) (lf 8560117987306438590472) (lf 3260675) (lf 3260675)))) (node (node (node (lf 13356032135) (lf 3408193) (lf 8707809035685718540300) (lf 13356032135)) (node (lf 12282290311) (lf 1135030262339436640) (lf 12282290311) (lf 12282290311)) (node (lf 42336231399437) (lf 136347495432244) (lf 42336231399437) (lf 42336231399437)) (node (lf 1990771) (lf 882796792805621798) (lf 1990771) (lf 1990771))) (node (node (lf 10035172900632860393480) (lf 3342697) (lf 9003001981259928535060) (lf 10035172900632860393480)) (node (lf 4094074931) (lf 1117015860944044048) (lf 4094074931) (lf 4094074931)) (node (lf 136354475983000) (lf 136351925076026) (lf 136354475983000) (lf 136354475983000)) (node (lf 13872528070710259417144) (lf 909832140706365500) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 84626873552489231146975240) (lf 138549404860432) (lf 9002920932959310135346) (lf 84626873552489231146975240)) (node (lf 94905178124558541550665770) (lf 1008889886931681304) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 17248821469) (lf 917580) (lf 17248821469) (lf 17248821469)) (node (lf 9445872513900345000124) (lf 1099005860212703327) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 103914654638221) (lf 981884785264377910) (lf 8707755023276515573828) (lf 103914654638221)) (node (lf 109964384813188) (lf 138548935098396) (lf 109964384813188) (lf 109964384813188)) (node (lf 62129454227529) (lf 945860934235734024) (lf 62129454227529) (lf 62129454227529)) (node (lf 3326221) (lf 8117459179931387346952) (lf 3326221) (lf 3326221))))) (node (node (node (node (lf 1597573) (lf 3473695) (lf 7748299120674179547148) (lf 1597573)) (node (lf 188431) (lf 123151745310784) (lf 9003056051943247773766) (lf 188431)) (node (lf 8486466154191170060422) (lf 109955995140142) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16846266603) (lf 846753702135431180) (lf 16846266603) (lf 16846266603))) (node (node (lf 1138699) (lf 3244363) (lf 7305712375291212873748) (lf 1138699)) (node (lf 15772115115) (lf 1116978477548142608) (lf 15772115115) (lf 15772115115)) (node (lf 15101190345) (lf 14630469684) (lf 15101190345) (lf 15101190345)) (node (lf 68727597867123) (lf 990885382885965866) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 14161436819) (lf 3424633) (lf 9003074048749571244070) (lf 14161436819)) (node (lf 31339772698647) (lf 10200973336) (lf 31339772698647) (lf 31339772698647)) (node (lf 9224371956933029609626) (lf 14630469696) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 8389615675) (lf 1044942878508122180) (lf 8389615675) (lf 8389615675))) (node (node (lf 12416393353) (lf 900827138327379996) (lf 8560172056890246201400) (lf 12416393353)) (node (lf 68723570860061) (lf 85769423585308) (lf 68723570860061) (lf 68723570860061)) (node (lf 1892515) (lf 9298140911126400680014) (lf 1892515) (lf 1892515)) (node (lf 2056439) (lf 7305577260705321746440) (lf 2056439) (lf 2056439)))) (node (node (node (lf 1409392645) (lf 3195179) (lf 7305739392490930634764) (lf 1409392645)) (node (lf 1318945) (lf 136350381572172) (lf 9003056064037875679324) (lf 1318945)) (node (lf 15638012101) (lf 1117015860944044078) (lf 15638012101) (lf 15638012101)) (node (lf 110016824881924623630630988) (lf 1098955282677751820) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 13624500363) (lf 3424599) (lf 7305757411287486660628) (lf 13624500363)) (node (lf 11142328850567594852366) (lf 100063074762768) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 981902380672499858) (lf 963870381587300406) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 138555110105330) (lf 1062954527366152242) (lf 138555110105330) (lf 138555110105330))) (node (node (lf 83572884127876) (lf 89620667195420) (lf 9002893906963499352106) (lf 83572884127876)) (node (lf 9076653869361651925142) (lf 102264782405656) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 105181121531399715726917660) (lf 963880277192048712) (lf 105181121531399715726917660) (lf 105181121531399715726917660)) (node (lf 68727732084845) (lf 1098987173548294214) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 12550627467) (lf 1335342) (lf 8707908139066776682552) (lf 12550627467)) (node (lf 516151) (lf 85767007764508) (lf 516151) (lf 516151)) (node (lf 958565) (lf 9298167939321234718810) (lf 958565) (lf 958565)) (node (lf 8657969249) (lf 7453286321284087955464) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 4764803079) (lf 3506487) (lf 8560172032700990390284) (lf 4764803079)) (node (lf 1400995) (lf 16912769148) (lf 1400995) (lf 1400995)) (node (lf 99740291179273090748661770) (lf 102259682132020) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7449731119) (lf 945837291984273428) (lf 7449731119) (lf 7449731119))) (node (node (lf 85771370446980) (lf 3473761) (lf 8560181044298291658772) (lf 85771370446980)) (node (lf 102816619585683) (lf 123151745384464) (lf 102816619585683) (lf 102816619585683)) (node (lf 15101255881) (lf 1116992771199991862) (lf 15101255881) (lf 15101255881)) (node (lf 16577880247) (lf 990896933730746424) (lf 16577880247) (lf 16577880247))) (node (node (lf 14429642899) (lf 102265520603152) (lf 9002857882564526833714) (lf 14429642899)) (node (lf 16711622839) (lf 963853888912982040) (lf 16711622839) (lf 16711622839)) (node (lf 1843423) (lf 8043744296414825070664) (lf 1843423) (lf 1843423)) (node (lf 139105067049149) (lf 1062964968028889170) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 85837127663781805736280076) (lf 117660831105076) (lf 9002920938456868274236) (lf 85837127663781805736280076)) (node (lf 1614019) (lf 1116978477548535836) (lf 1614019) (lf 1614019)) (node (lf 16577798375) (lf 860285394489851912) (lf 16577798375) (lf 16577798375)) (node (lf 3326211) (lf 7305757404690416893960) (lf 3326211) (lf 3326211)))) (node (node (node (lf 40133315338247) (lf 3522881) (lf 9003001976861882023948) (lf 40133315338247)) (node (lf 1368201) (lf 1135043456478969976) (lf 1368201) (lf 1368201)) (node (lf 59929625468997) (lf 13422362676) (lf 59929625468997) (lf 59929625468997)) (node (lf 7986896979) (lf 945847187588923430) (lf 7986896979) (lf 7986896979))) (node (node (lf 1224996691971768328) (lf 3260781) (lf 7231889380094826070054) (lf 1224996691971768328)) (node (lf 7852171315) (lf 6715317487938654404632) (lf 7852171315) (lf 7852171315)) (node (lf 51133398278219) (lf 927851479636181056) (lf 51133398278219) (lf 51133398278219)) (node (lf 136905775554745) (lf 990896933999181884) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 10330428900450345598984) (lf 89620398735384) (lf 8707854092572713254962) (lf 10330428900450345598984)) (node (lf 103916399648923) (lf 85765397004316) (lf 103916399648923) (lf 103916399648923)) (node (lf 843877) (lf 1008923970718318668) (lf 843877) (lf 843877)) (node (lf 1056891) (lf 6567671468958578475016) (lf 1056891) (lf 1056891))) (node (node (lf 121506572181645) (lf 102265520652346) (lf 8707773037675025088580) (lf 121506572181645)) (node (lf 1630279) (lf 9150593952646429409308) (lf 1630279) (lf 1630279)) (node (lf 13282196222757368004680) (lf 1044940126038065160) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3490065) (lf 8560199052099731406856) (lf 3490065) (lf 3490065))))) (node (node (node (node (lf 1597575) (lf 3195173) (lf 9002677717688710758412) (lf 1597575)) (node (lf 1319067) (lf 927851479636181059) (lf 8707809069770579001418) (lf 1319067)) (node (lf 40136939708425) (lf 136347495432238) (lf 40136939708425) (lf 40136939708425)) (node (lf 16040943787) (lf 891789698409218060) (lf 16040943787) (lf 16040943787))) (node (node (lf 5033271307) (lf 3359055) (lf 8707664924895688933396) (lf 5033271307)) (node (lf 1941675) (lf 100059182432272) (lf 1941675) (lf 1941675)) (node (lf 15034073288) (lf 16912449588) (lf 15034073288) (lf 15034073288)) (node (lf 66528306044981) (lf 1098983323848310826) (lf 66528306044981) (lf 66528306044981))) (node (node (lf 29139004465171) (lf 3187075) (lf 9002812842170206535722) (lf 29139004465171)) (node (lf 65424633159703) (lf 83570400329752) (lf 65424633159703) (lf 65424633159703)) (node (lf 68725987057755) (lf 16912449600) (lf 68725987057755) (lf 68725987057755)) (node (lf 8255135803) (lf 1098986074036666436) (lf 8255135803) (lf 8255135803))) (node (node (lf 3959660571) (lf 10940022812) (lf 8117459206319666413624) (lf 3959660571)) (node (lf 68723570810909) (lf 7379517370382741323804) (lf 68723570810909) (lf 68723570810909)) (node (lf 1990851) (lf 123159932829786) (lf 1990851) (lf 1990851)) (node (lf 2023615) (lf 8707529810309797806088) (lf 2023615) (lf 2023615)))) (node (node (node (lf 4630683653) (lf 3326251) (lf 8707691942095406694412) (lf 4630683653)) (node (lf 6509830173) (lf 113260637323342) (lf 6509830173) (lf 6509830173)) (node (lf 128106595131529) (lf 100059853537332) (lf 128106595131529) (lf 128106595131529)) (node (lf 13429788191944845590604) (lf 765693306889125908) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 42332338626571) (lf 3391835) (lf 8560136008302017871892) (lf 42332338626571)) (node (lf 30240126951443) (lf 109955995140112) (lf 30240126951443) (lf 30240126951443)) (node (lf 1761367) (lf 109963377180726) (lf 1761367) (lf 1761367)) (node (lf 2023543) (lf 1098976173398679602) (lf 2023543) (lf 2023543))) (node (node (lf 1677910035) (lf 119857706909763) (lf 9003056036550084984874) (lf 1677910035)) (node (lf 35737953558581) (lf 981868287690801176) (lf 35737953558581) (lf 35737953558581)) (node (lf 139103053766813) (lf 1117002666804346952) (lf 139103053766813) (lf 139103053766813)) (node (lf 68727329366077) (lf 990902975072010314) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 1286173) (lf 100060054863924) (lf 7453367414664683094076) (lf 1286173)) (node (lf 35738222010401) (lf 85769423683612) (lf 35738222010401) (lf 35738222010401)) (node (lf 15638241477) (lf 1135043453861691504) (lf 15638241477) (lf 15638241477)) (node (lf 17249050849) (lf 8707664918298619166728) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 9597689991) (lf 3391803) (lf 9002902897670079692812) (lf 9597689991)) (node (lf 19596607492) (lf 1117010366271782998) (lf 19596607492) (lf 19596607492)) (node (lf 120410416439435) (lf 1135009369000722484) (lf 120410416439435) (lf 120410416439435)) (node (lf 62129856946281) (lf 1062954525352886292) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 3154255887) (lf 3162467) (lf 8117477200926966628372) (lf 3154255887)) (node (lf 837769598262853778) (lf 1135020364117164048) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 14430052505) (lf 102262098100282) (lf 14430052505) (lf 14430052505)) (node (lf 9150697582724241866934) (lf 1062954527768805432) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 7896026202252887867526) (lf 1335312) (lf 9002893911361545863218) (lf 7896026202252887867526)) (node (lf 1531963) (lf 113259898847256) (lf 1531963) (lf 1531963)) (node (lf 1843297) (lf 9298167929425630068808) (lf 1843297) (lf 1843297)) (node (lf 141304224653533) (lf 1044956066809110620) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 103914386186389) (lf 7516741684) (lf 8707854098070271393852) (lf 103914386186389)) (node (lf 1613893) (lf 8043708243428550230044) (lf 1613893) (lf 1613893)) (node (lf 16040911015) (lf 860290892048072712) (lf 16040911015) (lf 16040911015)) (node (lf 3178761) (lf 8560136001704948105224) (lf 3178761) (lf 3178761)))) (node (node (node (lf 40133852274697) (lf 3227973) (lf 6567788569145960087572) (lf 40133852274697)) (node (lf 15637733513) (lf 83567178874896) (lf 15637733513) (lf 15637733513)) (node (lf 1695823) (lf 113254932774964) (lf 1695823) (lf 1695823)) (node (lf 7718199347) (lf 1044926379995160614) (lf 7718199347) (lf 7718199347))) (node (node (lf 5570207763) (lf 3408241) (lf 9002812839971183280166) (lf 5570207763)) (node (lf 64325524332597) (lf 9150287705672744402968) (lf 64325524332597) (lf 64325524332597)) (node (lf 104576584825608357357961242) (lf 1117002666804314176) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 17249018101) (lf 1062954528037240892) (lf 17249018101) (lf 17249018101))) (node (node (lf 10268893333) (lf 981874339165716504) (lf 7231970454783723536440) (lf 10268893333)) (node (lf 138001260109979) (lf 927827290380156956) (lf 138001260109979) (lf 138001260109979)) (node (lf 942183) (lf 1117015860944044108) (lf 942183) (lf 942183)) (node (lf 1007735) (lf 7305541231908302716936) (lf 1007735) (lf 1007735))) (node (node (lf 8117288054694580748428) (lf 13087752250) (lf 9002956971651933814852) (lf 8117288054694580748428)) (node (lf 98531217785703672605851654) (lf 4295393326) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 136904835899593) (lf 1098983321566609416) (lf 136904835899593) (lf 136904835899593)) (node (lf 3326229) (lf 8707854069482969071624) (lf 3326229) (lf 3326229)))))))
set_option maxRecDepth 524288 in
private def p36399 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x153c2b443f3808e0fca9abc3bd02a20cca9aac8d5122f246448b5353a6a64d540e681cf1ee94d567cd81c91f054d4e7c98f7b03963f72834c46d08f641a29a8c84b10f54d3e3c787970ed54d361e7803f024e3e1c1f344b98d2212e29a5c1ad01a607f225cc11709714d262a787bb0aca4bd41e4534787b618942d1438587760e129a2c21f044e066241fc86b107d4d0e08684baa683178c2ef87a4a67f09340cc4cef97da33bc1c78d1ca67b0f7408684b8a6771c9c1c24ce99a1a2f5c1c78ce8a673183c964533787ba12e23f2c8cf0fc94a1e3358841a50e210283ac0df05711f662e88679063a161413687d911cd0e1e1dd8386a0cf0eec3938386a0c706bc10150598a821282829c5ab0bed313e04e829296632cc4627905508da41d2627cb31189e11ac82c4c6f884616ac1f34c4f88e22cc6833906308ee414a590cb31164231bc61f8351189d31be1a2834918dd2c865988b21161a0d1c588527387a6184c9399330a40711cc2379202a66b00ec1f4533387761a0c3438382a663029414943e98b620fa2441c8cf11054cbe07f803d061a4a5c3fd81268ffb233c3fe532d8ed21ada7c3c8850fff21ac3ff48e388ee11e47c348398b22164c39947f58b76176c983414784921edc2a786510772037c1af88d111ae24b44828813108224ac3fa890326560ae407980f50cd219ac14585cd00aa0274017860f0b4e0a4c41e8839119e244c3e988e3105a00342c2826d028e1b1c10e878b03361c441c3532b8ca20ee406f82b6a6531eac38a86350a461d2c33488ff9246249447f53278f5e0f1a2b3c54f0f6e159a3bac0d30eea019c01553258b5e00cc96052cf8b5e4b3a991c5b30c1e0274962829126434a0440e531fa60e1ef43d2531d814a0a42425c91f10954c6e2db85b324154c662d186af0c8d0c861db8320a62f1f8443e52f387664bca98ac03507c90b6e015925d05b60cda989c0ad08c54c460d881ad08c54c3e436930d925a21020e9c54f0ace074c985c8d3101724944055309a50e227a983c7230e42168a982c0ad08c94c0e10980f2a6031c9429f8770a5ff068428052fd8ca219aa97dc0ad08cd4be629f92f7875a1dca97ac87511b3236c46c52f384960f2a978c71f034e0dc2977c55907761cc43d243f1809a0fc2976c691022e0b8a103c6810b461b3c35c4205840a087c10352c98b0a4b2431f52eb85f203f409442618b5a0982974c5d300ba1002973c25f25cb020c971c81f0fc324843f052e18086035a96fc10b25bb01240fa8138a5b7015c0b08084a5b321ec1f352d788fe126a96ac8f510414b4e39e847d0c7d4b463e3887aa59f1cfc31f52cd8b1a161c2168414a5971614964c8f1123e237a963c73d0d554b1601c8262a587183431d47d591061f544128260a5830c2413152bf879e0fa295ec60f0c754aee1f2863f10fe23d648988f4a5730c2495bc73f0d554ad631685f4a567220c3ea92b1904a097a957c1f7255b012406b47d18fa2243435552ab8b4a097a954c6dd02ba0cda950c0a925414a9e40e825e9127224c48f887aa54b224c48f881ca54700ec2dc825ea543006400880a7253e02521f0c3cf07c14a7e0c3817b04694a762da803f07d14a6e347873105c94a6607f8128a52f16dc1868262a52b0f5433980ff095d1fee41188fb0ff54a4e0678893123e1fa2948c6f30dfa1e92947c04b07e14a360a286c102ee1bbc945c80511b6246a09dc7250a2904d609d801302694a0e37c87090f4919061ed92828c7b19042bc863ca5131834238863ea507189405b8464a4b3168c32e86830f49490e0848107046920a62fb928310511dd60ee81e901a608d408392428ee71dcc3c68774a487095406b802b03ba07a4921483384b249623ecc7d9106549be418888f919e223a1f7c3d707dd20d69378834a50f24b447e4887923e224a3e3c7c7110d4a164439283923e23a2940c91f106949fe3a1863e87eb170c1fa43ef886a0fba93ac60f24e949f60a98234a267183c3069132915f1f4445748eb8b960ffa3e5c7cb11d5213e3e8884e91131f2c444527b87ae0fba93cc3d707e549de1eb83f4a4eb23c431f527388ae226c41e52718c7e224c937c91f11e120ae490882aa4db16fc1eb843707e149ae1eb85c507e949a6085813891371f5444d5267923e20a2426c84d24cb244c41c5263821a04e2930c8d724bf24143fa415b82ae056c015525d82b20554015525b829e05340154cbd8e4a06c428a47dd81be03d21e4c3b307911f6e32887b70aa2037c124856711a2235c3ee87db117a1fd4481850101e611d43344b45815e0a6235ec10b05c51ade35e858b0d6d2cc65988b45069e0d0c5924b45966232f41a08b4496630d3419f834b16614966085868705c5495e11082270405495692a919508de469a92ac47308f24642929c1ad0362119a928d251235611ec8c8525188ea11bc8cc524f88f646fa3c9c7950f2607840f682348b2b095400f859504e5493611182290405492618491b4a0934124826847923bd412623d84772091491e12a859305b209ca8edd1db2492491a925d02b05ee413a924c30305d2455a8edc2fb249128ce1ee83db07ae471c8eb91db23c211ac27b8a32a48f491c924c30905de453a923d14305ee4632922c067248701ac11a5241809204e21f1c3cf07c548fe019803d00723dd291ec24b078d) (ReplayFast.packedGroup 6 0x502e31182988e5f1cbc1c354098e4a14ec3b854078f8a2074131540581be194496053bb873a4eeaa01d38d01e5500606f80f2a7ff14b49fec7ad0ac94fee145932aa7f3171493c527d8ab649f29fbc7af27eb0f243a593f391f621ba9f8c12f025a00aa9f7c07f01e94fb6125838b26914e569ca8668a7d719449e248f38f9623ca9f4c04b24f54f163dc93c4a7cf20043f953e584264f1a9f1c82711094f8603f80f727bf49842b453dd81e64cac9edd30d0fe14f661178198a7af1c7c2248500a7ab0f1c4028176a7a7497419c53d181c6120a9e7d2bb01e54f363988518833b06740ea53cb82a20cda9cdc64f27354f2606f93c787924e8c07953c5a74e4f0e9cb8668a75f18d43d5852f03421c54224874b275e1402406c1d7101a03ca9e0c1a70a014efe0a88338a6074c0c0eb53bd8b860fb29ddc7af07914ee60d88516a76f193c24053b58bca105a9d9c1a10a4e4ec638a8500a75f21ac49353ad8b664eae9c193a9a5aa18fa461c9070cd5201e0dd87310a2d19b640388c28ccf19b43bd8666a74f08f49d2c7b907914e8e3fb8874a7431eec1e4539f91b2211a9ced2f50ac94e6e0708480a733240c335530b83ae4c2c2b2539790ee24229cad3910ad120164028874a72715949c8c8d9120d4e3e95d80f4a71b227c3f8538b8cae0ae2406d25f10194cd64578880a64f1c5427f531d91f6234a98cd385262b498407a52ff907e2062975c8df11a14b9e3eb88d0a5b3017c0308234a5a71f4c40b52c7843a2382960c0f30cd24aee3fc8908a573038407a5297822e1a441725273801e006c09c523d8e9216bc3a541478776051a3bac0490ee9480e2da92d885b70ef416d50758b824c62637c3cf25751f6e28e87da83a708fc0e9493380664b9a498c5af258d24be2db92b8925b16bc969492b88ea480a492c47b2669248e01a8c6e92430294939491f877241d23fac2550fe924661d9932687d30f3c1f44913879e4c52486c613263924162a892fe91d70f4447548db807a4a5a467c5b72581230601f92ea87970ecc1e542b787720ada22dc3d308b51f7612387dc87f70f441fd440187a21002191c3b706450ae61dc82b8856b0ee415a445787a6115a1b7c3b506dd21e61d9923c878f0ecc1e343c587660f121e1c3b307850f961e783e4895b0f5425643fd87a20ff21ffc3d107fd100e1e8840289530f5425444b187aa12c2255c3d5095514062a8850089031554240481390f2204a43bc87910ed212643c8848900f21e440347f990f21fe210ec8db0439203e46d880e914b236c452486b91b623023fbc8db0fed201646d8804801b21ac006482790d6209a3f7c86b0fdd1f9e43587e68fa7233c3e948cb919e232a3f6c8cf0fd922c646788b09207241448148a3920a228a422c9051089214648c8850916f246445b48fb924a248a45fc925117d217e492885e91bf24b446f47d7925a1f5a45ec92d117922d649688b4913f24b444f485d925a2172429c92d10a5239e47d890c919323ec464486991f621a242dc8fb10b506a648981a8918f244c46348979226225a433c91310cd1fae48987ea90b3248442c481b923e206a3e2c91f0f8922a648f88a88f1724bc3c548e592661e2a470c9310f15237e495878a8b0b23842c2481b91be161240cc8e70b09205e4728584843b206410e4815902e0872409c81b0439202640a821c8faf204c10e41a9901206a2006c7d700191f4e3e9800c8f9f1f3c00647cd8f9a00323e4c7c900191f163e2800ca71316bc9605387809a49da1b6c3b506d90dc61da837086e70ed41b944ff8aa213fa261c553098513062a984c0898b154c26244838aaa120a22ac3d308a911661e9845888a70f4c22944af87aa12ba2b2c54f0ac915862a785608ac7153c2b143f587ae0fd29b2c55926c94d861259360a6b30eec9ac43f387ae0fca09dc55902754d1e12b9346a6770eec99d534387ba4d0a9c2c2490acd4bce3dd92f2a663184c998531187b64c42989c3db26254bee1ed92faa53b0f3c94e53838b664b12966c06525994a6e12c929aa5e30ed4978530587b64c12974c3d125d10fc61eb83f0a51f0f5c9475381809649da65ec53f19794dfe02683ee892b157424a45118ab214421f6c3d707d911a61ed846888c70f6c231446187b6118235ec2590d790cd61de833486730ef419c433b877a0cea25ac3dd09690e261dd838887070eec1c1438187760e02139c25504e52d1612b8b4485bf096416f42e384b20b8a25ec3dd097912de1ee84b6882f0f6420b44d58ab61352199c3bd06650cde1de833685cf096417342e184b20b82172c25905c90a6612b8298882b0f6420a441187b21042209c3d9082511961ed846488cf0f6c23344bb87ba12ea28cc5590a3114562ac85148a27156428945178ab2145a929c3db24a510661ec8418a6c70d649b152ed84b24bb2954c3bd25514df6025926ca6f7013493553798b7a1ad29bbc1f902694dd60b988d510032464400537383be08d29b8c03f07cd4dbe094936d9f0e0f9a45dc8db1175215648c8854a6d706bc0fe536981fa4d329b3c7fd121d178e2f185db0e1d4d960dc813a883301bc2f2841887cf0f3c1f35363877a1b4c0a88336a6c3153c3dd8564a6bf1c9429f876e89730f7425c535d847a0e3c0cf81d4902308fc46e81d510f220429adc24b26914d6639383828ad3)) (q (ReplayFast.packedGroup 6 0x39a639a86ba9ccf183c6274e398fd620820b2d4f11cce059417a8e3905d239a417b8e851cdb0ef40c78dd18e0e0d720b2c16505060594a788e67077a39f42d68e711cda010413088251046220c47383e7084637440cb835d0dc21c1ca798e84a95f106c1f34e798eca1ada73ac6850eca1aea738c1651cf239d420d8e7d0b5a05941de803304c2209440f87e50f9639c4370835d02c252ba738c41b0bee172c73854af810a015c738c4251ce12e1e5c48b8707222e62a47c1270ff60982740c6e106b939d60b28e751cf30a046e84e7582ca0ef4a47835d1cfa16b4a788e670066098440e88230f8e239c1f686e129de39d473e85c50b863a1474086750d4a52bc39e84ed0ad639e2a77c67f07da1714a77548f9cfa05940cb8dd10066098441287fd02c2063ca4754eb8ad613aaa57c4bf098e39c4936c4210b96015c20041659cd205949368e6d295e3274a758e7d05121b940498e850b8a0fcaa75c43b29d553de01e812729db1fec13154afa95e1814a75c5bf04620894a7554af8f2a1e7c3878169051149b60b281610b72010413188250ffa49b4a47ce3929da049aa18c41d0b96414a936c0410b72098c40e884b02ca39a4a788e67291e50c474287030b7a327435c866f0d0a49b2a18c16529e2399c2dc804104c620744128883104606346e8948f11ce212c7348675161a106c20f8e7128621b8435454318bb23274303858b0cea370c936ce75020a0b4c1a38c649b87131c99e4b0d808252ba2f9c4c7085e10f62ec841682cb39a41de8b2124da1c0c0b24315821a04da0b2c3bd1cd22c8493694f90dc253c47338e7d051216b4130881d104a207c42587fd0f9653dc0b28e3882d3171421e83f282cb53b403983bd16421b846e183bb076205945888b0d161e2c0453d8123062a037c12380f5033e50c20b2c3bb07620ef40b2816929fa0d1461e8bfb05a62a7c2bf871b0cf2037c07a85f30fe219443dc88dea9fb0eec1d88bff18a62a8c06f80f50fe24c343eb8367056953ee6208b13068a3182a7bc045026e006ca7b8e6d012a106c21890530b9639c2a7bc04529ed53e601680330082374473694f78b8a10f493c526d877a39a459087950f3e1c3ca7b802d008249b473654f79cd23a141de8b2129e2399c33a85b70dc253d2a78c3bb077a0b8416f94690d0e03e471c8e85061a00f42db8263104a208c3fe88e7024e53c40b086e106ba2c8473454f584c61aa44738822a9d306fc1d7443f887e53a2a79c6750d5153c61dd83bd05c219bc34394ef8d523a12a76c3bb077a03e407e82df1ccd53ae93c94e9009a0662a74c5bf07e5539e3429342a9cb194433454e387362462a70c3b50e2e237aa6fd4df18c20e4462a54df872a0e6c66c54dd90a621b2a6dc7b9278f091c9e354d990ee2392a6bc04125660f82259c593082a12cc26a54178d1e505aa6ac7170e95534e2b58498a9a300f412d41d7818e08ec0eb54cf8b8a4a3aa32c6c10dd150660719418a7ff147c38a87ad047e4ffc1cf9464a99b02149718262a99709140b9880111aa15a2a64c1bb0e621452a33c7ad28cd531e9d183caa98b067ca61c71706e153061d49066a97f1eb428f8564a97b1eeca5c54bb849250f2a5cc2490ad152de365814b064552d60a286c1098552ce42a8860a963209c40c54af8b720f9aa56c64f0cd152ae1a481430d860c8aa54c15d09a9529e36086eaa44b06ac0fe51f3966224ac8f9847b2449044608a81110469529621c944ca94714a42958bee998f050c0a28cc6a943090c1cd87af06960f1aa4fc7af0e2a148c9fa549d877606bc11a549b835e0e1aa4cc4e524f150d603f9434a8c3052ca305497a8d2476aa4ac04d026d217e42f886ea8570eaca1553a184964e829e0c71f27814cee0d7933aa9270cfc55c54918d0e1ae2a47c18f031a0a22a46c541049e418aa45c24726561ee4986886d0795522611d87ab018e50e2a17c8df285d4c0e11d87f7101e4c0aa43c0c704764ffca42d26101e5215e0a586cb043a215c1905483a86203caa16c23b024201fca168178a5cf153c0a292e70ad151dea3b81b505bd520602a826ca8ff01fc0bb5477a5da51dc170547d824208e40ea547b847e4ffaa3cc7150e954a6e172929b0d221452a3bc68f0a2951d63cb929b066d51ce0228094a8e3228c46b546f800a033aa36c2bd25e151ae15e8370a8d3042c16f54678aca519698e8748a8c70f741ed8512a8c31b2c19041c5a4be0714077545f803604c2a2ec813114d516e0da8234a8b301cc07a538da71a03d2404c8011011515e0c78134902f120c24085cb102e1162a2ac7d31079067608f819ca8a71f2c43e54518f361dc21fac04b07e91cae1dd872aa89f011496c802aa89b011c93d544b900221c41e55449836214f410154478b12166435c5403a8061202a22c5bd0d71510e45f88d2a8830f240eb943f901e21d2a1ec0e101e550ee9f183e6a87318d4a025437835606b40155435828605daa19c685267950c692f8814914322fc450542f91fa19a2a16d3e701e950ae0d79066a853171435c47db834e1c7c3ed54278f1e1e5c3b854258fde23e2a11c299055d50863df87270ee1507e224889f0901507636a87a4a8371124a0cc65709011cae3958385282f1a2c3d254158cae0adaa09c5f728231f2c40f540f90ea23642b448179136205aa06c03b019d) (q (ReplayFast.packedGroup 6 0x3c2aaafc30304c5552630992ff266118beaa4862f2aaf16b42dc8f168c5f0594aa4862eaa6b164432348b98846414a451c8a311713c1e2e08f06aa3f0eec1de810b05cd4da6022818d08860252945c145294e3cde94581729e5f5394420891e9e4718649824f078d6616643234de78a0612d233ec47f093918be31795572a6a1e543cf867d1e463cbc7838f37079e01049b4870f04f6547c6f35369aa6a55d475683bd193a1b94765827b06ba063c6f381611c9a108c9b44f23aaea3c8cabb8eb32abe558c0b0804104c620943fe888307ce107c6fb818d1cb603f40935563877a2c841ae8edaaabf1e543cf82750e1d556e020957f04c5555602b80849e471e543cf8f171e3e55b46f1827b1d8e1c3c775c6e5193919f631795572a6a555433e803d0c5e555ca9a83cf1dd63cbc791951f84c6209444189229e4754d4aaf4eeb9dd6107420f95809dd700f4a8f4e91807a05aca66467d8d2a18bcaab957d0cfa558c748841f2ab6396c7368edb1dd60a7c74c4eebab060aa477d4e918d2a19f402095572a6a3cbc726842304c6209444183e51e463a4473695351d96560c1548eeaab070eec1de836118a630f462a8347068a32742748b0e9e470a94aa88e1d08de3c8aab1d5352b02558caaf558184ee37daab1d57d083a558c02083cf0b821e6c11583bd04c62074412881f0f8e220c3e583e528621b8435b86b90eca164c33785990d0a09cc40d851500a2006403183ff08ce112c6f5557daa6a55567838f172aaa55b62e583bd0066108402b8263104a207c3f287cb010a17dc0b0955d8dc22c841ae8ec6aaaf55d4aab8ea92aba0bbc17a82e91e3e3b9c7248ec70b821d9cab65561813a54da740c1611d01555eab0867d05de0ba41549556aadb0ef435d86b70b2609cc1ad9567801e006c09b5557808254d477d8eeb1d8210741f3955704f6377aab2c7670d7519f6aba95352ada3acc020825f083a50ea317c67d0c5e5586aba82f7060609d4751555d85ee3aa2317c67d2a6a18bc7838f170b9609dc6f184210066098c40f87cb0bee1b9413a8ec68c5f19f431786752ace55f4aad95351e665574ab095650c1e5544748557f903e1f2ca18557daaee559ea9a8f2f1ed209dc6fb841f2ace38b423d938327c6244a317c3cf0cfa54d43178f2f1ed23acc02094f91ea219cc13188251046220c47383e707d22494497841f08ee11b47168efb1bee3d747a18043015a55ee0fd80d68c5f0f3ca9a95771d5a3ccc02094f91e4e19cc131881d104a208c44188e712460fa435595630c5e206aabbc041083a547aab5c62d103519f633e95772ad555e602b816b010955dea9a956d2ade55d475b804104be500c13b8dd6aaeb0eec1de957385c20b7c2c99571803609caab7c3bb077a3c7c7428ea8aadb0eec1de8ead1d0a3cdaab5c3bb077a3db47428eb28cfb54d433e8f171e5e3da402082771bee107cab38e2d08f64acc4895567aa6a3cbc20f80412ace3d0c2368913110a209c13a826305d23b6aab4c0ab0531559ea9a8f2f083e015c02083bd2ad2097c007881d04e61f1cab35569815a54d4797841f00ae010413a825f1db620943f28883010a244c0b5847701ae396c0fb8f5caacf16442e4930508fe0ffa6eac56b094119f633e8dd52aab09dc6f14dd59baa09dc6fd4dd5aaba5594aa895550c1e3752aaad55d2aca5584337867f2aa9559613b8deaaaab0104a9a83bd04ee379c6f7841d04be209444183e508ee11ec6f995551b91558602083cf2ac65592aaec041079e558c236860d2ac25574ab2d5531031558ea9a83bd0b92172c13980631bcd558623680412a6a098c412888307ca1074aafc2771bcd55761dd83bd058a0b046574dd584ee375233ed5350cfa3c1caadc4232ab30104a1d825eaaab140c05684bb08ce006c2c88272a80700d421088251106244c23d846d280519f62e5842100ae0f44a9a879b0f4608cc1d8822b006655546e28f1b04be19f440e8e8d0f8e554420084951e1612fc306881b093a19bc33f856b1e1e145c25a555780664acaaaac03307a24acc4915553904e097aa01c5cb0842015c40e8825103e1f1c3f287cb11d6021404185f50482038432f9402aaa30eecaa7c625016e0a6233ec5cb00ae183c12f881d104a207c3e3881b0fca1f2c47584010cfe19f433c80850bea17dc32794b50f6222ec4705549886a5522aa6c8b10959552e01982f704c155260b29519077a551e2c38273001e49eaaa2c60f1035550e3098456aa83004c93b553f8b221192a9ec5ad28260982971d2e304bd54ee2aa80e3043954e653e834714fd523e07e82f5291d030640e88250f8a1ff40608128916322c441255378fa62092a9ac3bd0bca01bc1395533807a0c040b5948eaa63186497d552f8b66098c96a9288aa5b0254a95c01901ad1f563ea92beaa53209c1315527813e549641295238fda033aa90c4850c81547ea1d8262aa3b172c1fd551b8a064beaa8cc43507d9545e263951580ca105aa89c0a50c261162a88c09f019d543e2b584ecaa1b0b9ca85c0130042035aa84c56b0a99541e2e29380aa0b208c47386a4aa07019404a5501886e0fb2a7fc6850d6510ee21d94fd8b7e0fb2a7cc3bb077a53ce08b869105cd53c630c8646a9df15ac279484d8002000c149884d05a9212642488e49d0b1a1c1704e7d871e317a738c09d019d) (ReplayFast.packedGroup 6 0x380c1538e189c0718241538e03014238349f08e092b1e0bd42dc804104c6209444182a3257e560e2368e30a7c303f417a816507760ef46228c5927c2301aabbc707265955d611e9440a7c30a349f054ed904e39d29f0c5b900820f3c13394069d1353b4094461b820a186a73ac5b90082097a720c769075d186e33f84ae8c1302843048ea51dce391c70a83cf008216e417a8263103a2094441861b1dfe0fa42368eef2aa2390230dc0410b723a9472382f504c620741e7861b1c830b2c7444dc18eca170435d42cb82ca0eec1de8c4518b2301c16595828c130284112822b1b8238647068e0303fa01042dc82ef04c6207441380fd079e371c5c88e4106c218247044e4187763162304c16507760b2c1c78bff04d2099c40c87c50c12025c14c4dc18142390472480a11d5203f401e82ef1b8a05941dd83b1077a0a747468361138a2ff46298c3d05620c6c13394d1103a1f1455080a31b81394618983529c830eec73a8e4105de31641b08e509ceb16e402083bb044a08ac1838c5918ca0e3c1c882631722327c41282010a821ff44418aab193204ac1f382470f764f82734c5c11ce9398e38386b69ca316e40208e3d2aa2186caba8e511cbe18242c4859908da098c41088f5259e18fc7348e62923b21dc48e550391ce23da7b8c0432a053d963da86eb123a21dc1e54e558f6a0f2a722c47707d1371e1dd83bd187a30fc1c78b849b83091ca41491b872e336a336c48509350ab6155876c81430aec05085b90b6e55ba050c66d2b32246c15680a1251a38d2050c91b2b3219b41568e0329f2389407f8dc100820c3433982630142209441187fd11ce5692156d4f91c8a0ab47a88e55061a03fc6e3804104c6028441287fd1106049c09483e702c205ac0df841b1e9637da72ad28d1ed90ab672a86e12566566cabb83bb077a0c1c16f928d2a163c0c15681fb1eca3dc2abbd57700820eec1de8263104a1ff4441812702520f9c0b081bf0836542c7a582e70d0e37fc0b5870d1dc5566e02083bb077a0c34131882510461ff447386a90cde566c17352b380824acc95f4e55808253e41de82831caa0c3413188250ffa56a40df929902563b4c0b08b20ab530eec1de950b05bd395602083bb077a55dc72a8263104a1ff4441812907ce06fc20d950b05ce54b62c9858b0c0d3d2e021952c9cab0eec1de830105c21a1c7714e459cb639541418e449cab53e472a8041054e391c17d82631046239cad48e630ce624bc7a555a987760ef434382e70042004c2de87030882035c112822b04024164359557781f255daad2c1270d520ef41a483511969028618680a0aa1b16ec303528d87760ef4742491bab320aec70c8e492b4a5432050c2630ce603fc1ea816507622074412882311521ff447384ad095e4a6409386a90d561b040a287150a4e068411c87a90dde4a3448d805510d608743e280a10a01569e02a816b01015696186956eaa1b0aac78d950d054e3b9aa86c03d29f23c3c1dd83bd04c6209441187fd11ce4adca868f1eab47183c31f839726614ade33992b6ab330eec1de9468ab0709a4147881aaaeb0eecab44f6588ee3d92960c6352581480e0b28265051119b61dd83bd28d219b27acc06526d137be37286a88cdb56643368def1c053a4e1328073051137be02083cf02ca17341de8def1b9a0154211892310f6221443e92670fce209c3e5826d010a0984829834302c21b841ae8e449bdf0eec1de8def1d0a398a6f7d4f91caa01041e781650b9a0eec1de86731d26560c16f82e10042006c2cc82991c7a37bc901881b0c1e3d2e1558e5e9bdf010c20d8dee9d27010c0208261104a208c44188e707ce1aa420d841d0dca393472280651bdf065c04a466dab3201041e781650b9a53e41dd83bd1eb2098440e882510461ff444188e71d264a7449183e7083610747a5866d1bde3c9c0218065012a05840cb81271da603e437282e70cde1aa2336c8a901fe19cc94c8127103612b425786a90d5608e40a2844d0e2a149448286e50cda05da7a5c8a91c4a372470e80ff0ce6019440d84ad095e12fc2268413090a3882749c04104c2209444187fd079e53e41dd83bd1d26389471a80ff0d0e248c1f3812705ce372420d81611d3f004c00d80949d27010413088250ffa3d2c14e94f907760ef47498e9f2a1b03fc34381292a1a0b9a7a5c04104c220943fe8f4b2b3655d2ad0c56b2b3f110c250559d88363752acdc0f9025254360df950a9e9720943fe81650b9a0eec1de80ff025206fca86866f0d0e3d2a7acd599008205942e694f907760ef418682df05c203e4010866f0b321a1c14c8e351d3e3d6412f8f4b879e2074454881b095e183c30984f51ee254c47a5559985760eec1de959928d255bc1868e48ab3353e478783d51c3205942e683bb077a0b7ca3482e101f20084724866f0b3200f414c82611d1a2074454881b095e183c30984f51e3654c4785461b8776186cab455978c1e24b2acac42307c9564e2d9803304bd5646307860d1d3255447a1558f9c125544710558d8b9617d2ac5c0cf284a4a22ac4c06326d1561e41e87ed1ce156163429336ab070c0c1868e44aa5f1d0ca97462f86c23a320b2c16504f218baac0ccb1069233faabfc599053155f63818606aaef03fcabac3bb077a53e417386871eb155b60fb80d6aac7027404f8e8d2aa2)))) (q (q (ReplayFast.packedGroup 6 0x44ee29780c704761eac1ce93e52881445e5f7851f17cd445639881bb070d444e3d7871527e943ae03793b4a1b30d5419c50d5a8a617d2869c05d04d5421617b830d1f1d19ee33d867f06e140762ec8414a0371fb49585015874e0b92809c30b03924a627ccc7250a213e3627b8d6a9f1716b412f463b8c3211922dfc62508cd0faea8c80478096011c02685c50b860fac2df80768bdb027c23a80ca81370f54081809b0f89152e0ca8185046912be2a181b10a99129e2a1854d089b06c428c432588fe534a060c4f30da213b203cd2d708ad01de2c585890b4a161c01680130022003c1ea901b00f2152c03b901d203e19cc955881d10461f1c45488e7125e403c06090150c1a206c2e59013082e12fc19284a9201613d427b90d520310306233846509ea11fc2549023097e105c80940778b1616242d2858707aa01dc87a8673018243642108d35254e172c3e3881b2046112c23f846521c503063398415082e11fc25f8325213e097c060881d21c622a47c68466864b19cc082954d2a95030604f867307aa097c40e8823110e22a447380c10952113423984f5103643b42e69085094e0c0c17183252161129e35587352b6d0306339845509ea13dc876856b0a863e6439a90c106121aaa03bc58b0b1216942c38f8b04be20743e380c100ee4394232848508fe408c86d407784be208447a88250fda207444383d5013e183423a80770bda129c22c40c184be207c3e5882111ea20741ea8673018217b487584ae8bdb183423a881b0c7617b469a44af8ce6097c41188e7125e20943f6881d115242e48698417097e12b4254800909ea12bc23e90df21ab15ac7ccc5430a8a0eac17244af9a6a032c03f8b5509b61282060c67304be208c47388251196207445487c708ce119427a847f095e12a400384bf082e03047cc855f0ad6435439e847d0a613e6627584ed0dc21aa418182e306b2429a7c5c5a5254e22a42c485a507aa097c41287ed1f164284082861b00ee13d423390e49f17169412f881f0f96221c2c483d50ce63e2c17b8f99212e43ae2e5842110364ad469a4f998b0e1054ad7847f2132115e04f860d08ad3e2e339825f1046239c41287ed11521aac35487350e7a1b847c5909b0ad613ac2a184bf1f1b13d42544f8b91520f54082861b095a01dc27a84bf08ce53ac86f454b8b1616242d283d51f3e3e847ba86731f164e0c40e882510464a0445487ed11ce1aac49787350e7a3e4c7cd8f8d1f1e186c27a84670a963e640df809f08ea033a7c6c2e506be0dd47338f8c9f17162c2d282f706120c0c7c78f931f220b8c172832506be0dd47c58f8d0b9a183c97f8e6680f316948758078a047172c210805707fd049e2e6948080f303fc2c585a50b0e00b4009800f00f23e2409390310cfe0bd4a47826302c2207440f88a90f9612b425f841709e2417c3708faf8b9610842fb412781fe54cc093904091d701fc555412785c60c4419290230b9a015413695a504bd01e607f858b0b4a00b400983d5024e401ca9991bb11d645f403c830705c60b948f38311064a0dd488b91410b9a015404e826d10561f2203cd00700f2098a475c0ff005a19fc17a948f04c6058440e882511521ff42568129097e072c276856b2471049e2c585a5005a004c09388eb01fe4e0c41287fd025232040638aaa91d70bd41838fc11fc60b941af837526423eba03bc09f08ea1f1406580771a69049e2c585890b4a161c07f802d0026004400783d504be54cc40e8825110e22a43f2807905ea0c1c093800500aa015c4758415082e11fc25f84ad0956160427a84672226115e23a845691d746948b488eb221d444e8d6916f222623ae19282e2824f22a493387c7005a004c008800f07aa1f1404e809f024e0b8c172831111d6108488a8417097e12b4255857f09ea09b42339113064a46b288ad13b06ea4732475cd35017e020a093c011001e45bc233846509ea11fc25584bf082e45a4060c42111d501e641287fd024e030403a80791599030641287fd0252207406087c5017a2b4a80dc58b0b121694016801307aa406c07f95b9247641ec8029115270622c4add5115805a004c17a8307060256d48bd91e523720c94172911506ea015489f956104bd56ee07f802d00224e0c41287fd024e04a40b081cb246e543c25f84ab09ea119c9148475190156e62d290eaaa5354a4459508d82c242323ffc7ff024d43ae33980ff061a4cbc46d8161103a208c45488e7095a1aa4846c4bf0dc213c280dd0f121e6406c339908d2706208c47386ab0d5256e439e86e1097e53ac875508d85ee0c2484e90bf05ca0d7c1ba908d2643183c12f9321189d56e63399383103a208c45488e709521aac27a87350e7a43acadbc56b0a8556d617a82e322f556ce45888daab6311ec1f254a98dba52a2ad7c5890b0e121420a95ad80321192938c09f0c1a11d4938845690cf098c1d18867104152361d5948c909b00e40198f7c859f21342bd825d103a4a0442582ce909b0b44426884f1046096aad5c03d06c203f4149883b2502213c40e82d50af6098a165ce0d05960ba47368e10ab534cd495f55a59056207aacdc6851c13140c9a142cf85a20b3c2c0800905250b2e02085b904c620744128883079e0b2c02085b9257e3824ac7846d053e38c29f0c5b90082098a701c7b5078e247437546098c12) (ReplayFast.packedGroup 6 0xcd232dd3550dd9196632d8658ad7b0574b5e94a8a09b475482691c4ad7f0d2caf3c2432bcd5af6348833aad1f0cfcb4755e782420e64af356bb809204ca068c34701a11bc634286b88ddb1bc43bc86ecad7306c425d56b7836207fab5ac0e904695ace11f8a8ead634cdc28c56af8a32089c26a56ad8d3a2c5ab4ec91711f61a74b4e56ab90aa0c82b54c0ff1d114e763dd82430a524e74a5053b98a7e4ee279bcf370dd55a9e3d98568ad4b008400d80e8a6eb4dd42b156a382ba0ceab50d61b2c3a1084842569f97d6048464d481190221592b4ec7470efe1baab28c6632ca21bc2b4dc12117d95a66296839d2cb95a5e113833a8fc3050cb1a47c98fc21f22b4ac5170a2206d499b56938f6e15a2b48c7b70ac15a3e1cc94dcad1b172ca9e568b80824afab44d24302bd5a1e1bd8234901320240b95685a4a240fc81a846d20711cde39b88dead07174c201568188da0fa2b3fc1bb036612eab3ec0332a66108402b92e4a42b057419c5003a006481c20f9214ace31e643c883ab0ee103be93080eea1a7174c869501b822659c245fc8bf10dd033601c901b01993efe7cf82f51f7d05be090816ea10b42147d082f51f81082e952845883b3076410481da82f300f412f417582f2082c0ba567b861a5902b3ccab306862a8aa9ccdab1a360d1c6674ab9957254e41a4834f153d2ae655c8c9d06822a22b3bcb43069e34b29eac24327a959d60dd8388a957138c272835ca00b1ed412194aa9fe71a746d647cd9fe6401420e8fec835306a43e6567380da133c20b567186ee0b92b37c7a90d3a1baab36c7b32cd709142b4566988da244ab33c71511bd5996418888f25d1596e23a8480a9bb092cb2d522b802248aaa55d4ab29ba0f1ab31c3f9098959869218130acbf108421191eeacbb4d8497a8878acb71eeca078878acb31c1c27940d18d861bba066c0d100020332b2ac0352ca9595e2198065203959560419317a62e244ab29d3550ad1594648b8900ac9f1a741a6918cac9b0bfc7755045a08a11b4821504d88de4132b18c8532c6148ae00c8094a0fb482c915846f20f9592e2439304ac93019420a56478cea03f416a50d5a1aa0f92b22c1290012033ab21c0fd2c0158c648a86eaac5306ac08c477584aa1dd2971c03325c556ae17895aaaa930f4caa448578aa6215a973c24525cd0b6e2cf82da98df16c46374def8b5237bab10c2472c410b2e05082caabcb0274af246a38b5e1a8a95bc30b256d500e2d89402a91f00f4a474f2f8ca23cbaaadc5ab2ab550d61209434a793091c9e456238b6258c2b0cc5d52c5157fe0899618a90b0924a4255fb807a57eaadbc03b2b6d55362d595fea02700dc809553b80765532a0dc3b92a754f5e071941a834f069c9eb5401848e50029a4c24926910f862dc83e0a98b0564b1150d982a24362426c041109951261cb94c4a77708f49dd4cbd849e5122492c3cf1249248e1e7892290f31eec43c45598ab232f2aedc5ab2bb559062dc87d4ac7f02743078290ac7b140c233563ba48604e2b1cc045031a04dab1bc5d50bae1e92728c2e91ca158d63618320a8e31594a388482ac67008400981f101ad58c623683e0ac5f06c428a562d80da104ab15c227044207fa259c01b02ae12cab14c6150b76168ab13c5dd082958960348234ac4709bc19c56218786587e987891eac3b587417b82f521b5587684b830d22d1586eb0d917b061a4272b0dc2f705ea43ca167c1651db63a64759836106260b3a971d2e301010b2e1658e18ac3308b41159617a82e0b92b0ac24302e5584e12a83d90bca4c1a53cc23d048e090c53c51d1ac2611dc23691d0ac27470423891beac232ee463281211679583e1c6838f1729583631280b70a7e119a32cc6590b45521606f94852709582e070864f0905582605a850708cd1f5602087d4ac0f1e443cc876aa8b71564a2d56058c9e4e62b01c7b3294d55062c59540ac0319d416955ff883a4dc2afec0ff29ed3a2601e8e88a22f445c5f455fb8602098aafcc09309d557de81195f5911e2092abcc0312af154ce0198f8a9d2316b41809533000e3a42477d5d911dd57ce02180ab01ad18de47a8636abe300cc02a95efa5c60212af6c10b2bd7012409b55658b8255927c6c46b1f1953360198055299955162d39544abd30d2caf3c173100a0f1aaf2c1cf019d514ea2990528d471cf435155e3804204c2af0c055126551062e087672881577e0858130ab7b56f495f55dd910e115aaedc4231225151e0df85468beb17342fa55d98b5a554aaebc0391f1557563438dc0aba7092c3dd83cb25ea4d82ae8d5bd07c9573e3b486baab9b1cf46b9545da8ba1202ae5c8a5090115769ef80f48aaf155c2ae849cab934e4433455c78072097aae2c4f70c35570e34395c182160b92adfc05d0ba60ffa94cc67326ce4a623e7c8af0f9d4a4e9498458ab7b22143f780ceab771f4444055b98b864e1aadbc46f257d12f62cc84bc8fff1ffc44255b583f21512ab0c68705c9151e39a8546aa9b11e495f554b821604da9b3d3670d5553ae5b2851f16d54056343810b2029510634386baa82b038ca0a53f5875a080a3f1c7eb0fc54f961d68770a76b4ac41e553998f6e4e1497fd3910cd54ad63dc83c4a5634e6443952ab84961eec38a851f0736538c9f98748a473043425b51418c32118289fc0650825)) (q (ReplayFast.packedGroup 6 0x5eee0cb818f2d415ee62f28414af6f11acb2057b5a82e0b82bd9cd5518ee1a746a954f58b6e53d2bd8ca5914aa1a744e950e3a1da433c23590e28d131a3434487a4af5f35ccbd6cc810d3a35c2bd5c4792bb55ea634186810f49247612387b5123a0f2abd3c72707114e2e071938aa5e71eec97957a590ea2364a5c52f384964bca366c6cf0d9a168abd1c7b90fba4aec97e57a18796085c4388801100950d61238345289650d2bcfc651123d5c6e321971aa8ff091ca3f54c786b24efaa3fd4c701e92016120947e8bff2014b9945f98bf217fabcec7b729715e6e22f84948bff17fc98357998f7a1daabcbc7850cd55b2eb658638a6cf07fc05d8608918316d4460867526cd5e562f087a4af2758dc30356e38b121664b715783a9be5e0abc8c5c324f15c46b8891a4adc71c8cb71576d84ea5db2bc7c2471f095e363289734af170e541cd8cdaaf13091c1e45787aec25e1671c8e70af0734041c68ce29083194415c88412e695e06328866910820ae2b9ac7b12e695da632b94192ed20ae2424c5550772195c42482b8aeff531c079577d82a20662bbdc03d04c61fee3fd8122aef30a141418198aeef1a1425a57758b26181abb9c64f1f094f0e32793c2aee30384a6d576f809a49ea230c62108c12cc6438886d10aa21745988320ae6f1ec4b9b576d84ee0662bb5c27506755da64528846a7871ee49e183c4825716e4afe41258256000c092553780aa54dc12d576784261202bb2c5d52af95d8e2438640ab4f00c4ad352b78b5e4adaba9c61f2ea55b2e31496caae171eccb85572384825c8ab7dc7b12df51f861a487e0ad7b1b74b5e53d18cae4f42259c6d5096509860198260aec316ccae353b98e4a4ee290ac6dd2429592e30e964aa6770eac99d545d8aaa5172b13c48b2c4d5d7e2ea865caebb34645dc85211a2d0fce2e183f2aeb705dcbacc8050785231e463887eaeaf14942958d9eaeab305460d838f17014f563dc93d4ad231ec494555c98f6e5724b4853938f6e4e4c3345397a72e5ccaba9c5df0cb94b962d6842100ae4b92ba8c02f08f631baba7c5dd091619729bac24526e93e169cb93a49eff3dfc20e8f84a42f108c20f9216a72f4e5cb295543814a550aba6d3650c755d2e9f0943b8b720104a1d534d81fe4d329f1d3e127c60f8291dc5ad24755d262d685b30b72481a355c6750d555d1e33986aaa5c70154971574589e613ac0a984d4ad8b0e3cb6252e580664b9413157158d225c52ba1c03d1f295d062d98262ad9716c498d5635ac6a5b2ab9fc35116b14ac63dc92b1274d5cf62208288ae7714846b556c5833e55d25d2c3492d892bde57b8ba4adf3090c1a89732ad975be4b655739822212da57bc35115ed5cdeb4985f125fd5cd62f8866aae671ee41e554d78b72535aa07d69127234e4433352f3a81e4bca82ec41f20b94e563db9394ae63092cb97c7bb0ad24bd49d0572d8b9a54f2b81d3972749594e3dc8668ac6b5be4121823d15f92e965d2834515fd580e1d69300a6171eccb299602a3ef187424384608f431e8c3d0861f05325c0c0578234a3e758d4598c21106e124ae124930a917f2cc48f9892b08fa11e48fb41a7917e069aae5d5cb10e94c2e063852b26155cae94b94a8ae530174136572780fe05d25e1c393072a2f0a546c399071a2a32b92d17f231611b48c1570b8f6a5c2a0edc12103b55bae29785251b45538eb6396eb0d71529e34e87a9048e0d34a71891d923a529ab91c24304722a3ab90c6150c8d5c7e85182f522855c761258568ae3719142d1571991f61d12b8bc0ef0ac95c5608b84baae2714ec3b557119fa6107c8cd4a89ae222a24563834f14fd2a261a5834d15115c4664e8aa306a229eab3cc34d068e2fea608c33f1821524ea499679158d524ea49834d068e2a7aa49d49319395b66b6c84d4a24b4494891846d22515a0e02e9682ae1f010c04a4409881201c2a95c00f2a555b36b668c44ad5f1e643ce96aeae1b1074ac64af795f20d1c57b570b8f5234aab84c46b08f24192b83c39319b14f963cc87910a824f9214ac29501715c168db903d08f6465ab81c0b32ded5c063da83c6adff043409956518be21ec4b2856fd87222ea2b71c6b90ed5337e34382e2977f5b8c6368cdf07262efab7dc7b30f6a349a84fc2f7213d5be6125823f048a2be29aac55326a95bde30f8298adeb500ca995677acee31b2b79c5dd08215bae2c396eaade3007400c800f04de497403842f185e2453ab77d18d21460be48a1569bad362da2660c14502863302b76d4c505b52ece1c6839907362ecab65cb4104722ef2af3c1452bcd50fe1a68cc29ac31ed43dc8d6083b70e64b65943f03b55bae2c4865cadd314bc2938d78ac9f0e6cb2756e7847a0e64b65943f03a12e6e1cc838d17352ec61cc838d17615b965bb839d18192de61cc838d16f15b8e5d78b97071e31725d7c399071a2eba5c1c39907362e0ab69c7a30f321e843c896d2adc318742325211a422107c90056df8152029c11a56dd801e004407456db82260ddc16f56d980d21052b6bc2bd28c15b563428510ada74d0413956d18d3a2e42b67c25704b2284cb3a89f6990714a428f8c82ad9b04845d0466391fa198ab65c23d07320f1ab64d1150a895b1e2c985990cb95b160a186c31e6d5b0e1a58c9cad8310a426a53558d825382376c25504b2) (q (ReplayFast.packedGroup 6 0x3c29d5c23b018e5012943c651250e4caa9c8c38f274d4e361a29396906b18fc41a9330a6e75cac954532f8b12166435d4bc38c7e2e9ebfb88f8970f2e1c5d98bc3174d4c8e04f81cf08e6033a97fc5bb0c8d4b061dd83ae9e3f0124056956c9e37166425d4f17857a450a789c5572f51156e2ad941c9e1f1eac9604f0b8b16191a1b6c19f06d93b9e9218137027205fc9b9420d8b7254ea07bc0452fb103c6078820d01ed1bbe3d8887110e6245c48197970ddd204e1db814310253b1e3d781a10a4e55d2280c51d08921402754c0e1271a582a280c56528861402746c77f06e1392621484949c73161c2c986ba9c334e449c24915872a24526f1c1b10a7e4c0415582029b8b19443db92ff2f392826b8a94a8940f2824503802a96bb3714b618b5c9b8b0d341a88b1497fb05d4550c2432895277e1eb86110461272608297ce938b16b412e49bf8c32119a4a7cb3b19660d0463148e58bf618042d1471bad1208d2382c5970b1e181a352d7bd22be0bd486846798b7216b48cb40c98072098c71c80c88c5f16742c786468c23166c2c6864686c716442c48606859b1b4c19b42c9a86e07f2118c56b117d0406242842929a5002e0b28dc507760ec41de8ea90016040477382ef17fa30f462989c506260c7418d82671d8e0a0c14095571bc62a8462e825d0066091c06f97330ca2522c3dc881d10ea21b410e88df0c225f42080c00b05360a9c1548e8d1c323c6c040ce6725022074bb0400b9d520eec0408e190072002c17a82f705de392478f8ee705360aa47468f1b0b665d8441288210fda23d411883af0e6a1da4080982c84630aa478d829b1d1a00e40df81f91ce2040623e8f1281030a74153862e80173aa41dd800b06c23a34aa7829f053a3c2c78d8e190c1a11d42d993832ac64eac41283972a45002e00583bd076205946e28ea902023b1c773829b054e0aa47468e191e360da4ab193832646207441282b30fca08c418e82670f8a272414182811e2e378c4ef866129b20202118c2a71c32558c0b283bd137e60ca005c3bd076205946e28ea902023b1c118800b05920b345fd83631dce0a6c15382a91d1a386478d828f0b664e0c40e881b0b9a0a0c78b43639d52041478783bd059230fc3cd83bb0f2a0e2c1b083911b8e3a34628954f053e4ee4a73876c82030c4c12d8bfb187e2074933884b153e313412380df0ca21ee433c82d3000e068c080826d043a204c2e8887511ca0d8cbc4467981be091c2bf871b0cf209b43c588df11ca016c38242319d5205946e283b1077a392430480fd2ac61a9478f82311d8e0c4ca688bfb187e26fc40e87c51096016c02c8a9f189a0b4c12386510f721c6c33c88df0f162394382c86d108a204cbc48365056d08c67548e49129e08c4382948f1e2d08c67548e4901fa18241188225077a0d74bbc95572ef607240e58ee7265a3c4a352cea91c9203f43048dc502ca0eec1d886950b6e19d446d881d104a208c410928110961ff447388f505a60c4c18e831b1d8e253c09181bf0392071c0e08ee705360aa41d78e8d1e361cd41b4860f2c7e5b2c35282b305621ec4963494f8c12558c7548e4901fa05941de816106ba0a0c14086e11e2e378c2e695372a7a01fc4a74ea987760ef4754956f29e60284a3482e11e1e00e4724866f265e0c340b0955d29e960cea9b82811bc518be3178ee6acaf1214b2b529fa4860114b1d813703c24a7ac18c243048e2a1abd2c7b32f4960beb8d876cb05b183c31f582b97a635cc2968d6cad3b173418985f711d2499c425826d000e0b4ab37d4251ce1504604e87c492331ebc1a6891910e25a7443751f38b5a54cca088fae922b0d0c15e86c30e2e47cc48a966ea3e7214c42e91f2a5eb5e7497a9732b05306c4127853d0401609e99d81af20c657b4100582581be520a0dcc5d9082106d60dc81b4afdb010cbf65817b02e1d1ac11c427302160860908c98b03f1ca42d1845d0a2d1a0e34186852c5d60660dd93cd09726062c0ec3af0a9a5322c0dc1bb30331cc41c25817925221dc1e441db8696076ac0ac5d92a29604e2e08646b02317141f6580387b61704c0141b5836a00aac07c22f09a960363928518b017176426a53cd83764f32c04c5510a9e367a394c7290e5a168aba3c5b70e820c24ba353358b6a4cd2c03c5550aa2361aaf1c0112bc51b5631a8f1c8baf175c36a85a2b00b15542a78d88b00718642d158018f7e1dbaa8bc03b2fca224c1f244318862545abffc5550aa20294309845aaffb09dc73757fb85523ba2bedd7e72fb65faabfcc4c71e75370e6e18f56afef209cbb057f5a64a3ba2bf9c045031a0252bf8c30d04c15f962aa85512fc94cd61f393352fdf15442a9867309515fae2a8854f2fd55fb6056802aafd71cf429857e98f8e0ff2bf3c5550aa21834229551d8aaa154ca8e57e5813e1152bf1c03f07c64cd4bef57e1839614cabefc5510aa603fc25557dd88aa5f6e44388c4afb3043401557d78f8e49b2beac05707f95f4e1428f6eafa34a04051829303461f12040d7890792090c04057cf8cfe0b4abe6c01b04de0b7abe5c60d08b15f2621295aeaf8f2244be2c8272a6518e639f85af0c715da60719768af871abc3588658af830ef436987a48b7f02dc2df57b980de5ee2bdfc6d10e1d49169228272af7b0c3417b90949f5344c489a84211f51) (ReplayFast.packedGroup 6 0x29ae3d893aa93771c7c4d18541075a14024b2c2432e6524a652a83d907ba1b0436189288e3f28bc5288a4714961c7c2a88a6b076a295428e856111b2259447086511371259636086c313761f6c4b25285a50a3eba7fec3cd028d3fbe7f38fef083a3ff2bb3c4210989262e06f898a83a724ac06382fd03a55c6611c8241129521e61cd834d10f14ec6452886b08925d9c9d849df87b6277a4b2c3d907ba25924ddc3d907ba26d4a5489baad575c644694861ad562182c2ac7af28fd614e3dc866ab0a311bc8eb584f8c6a2942c26c0c72909571618090c490bf217ca24422d845a1e92ad4c0410b7211acad495c4b0971b4c19a5849a4ce5ca2c23c89308ad61160d78380b08716e4adb584185f64f82258c5530aa212c2006c00d113a116aa03c039013e501aa58c5b30c1a52c413152b38b724aca077c24901de158a73ec025002e035a5d9ce7d176560fe23f849eacd316c4b344a3b845228ea98bd317010955662da9558ae53174cb94583d8e1e60363cb876caf630f6c1ee980caf4b037ca21c24901e5507629d89049f3313b406084d494e7510ca0e4a6d84924e4a4b2c95529522592535ca6b14da1edc5394a6b8f621ecc5354991932252a44d2490587b60f747cc48a1a76e22844824b318a7a2cc2984c0e108de11ec9db93092959518e1138221040147ae3819444966306c4a314663a4023f9c308c42123d514064d182a58a02292c5989701054a06c45238551035e27fc38f83b50452294451d86112f4a25f4528862909b6139c5228a5509ca1ec43608a2111be17c433157a584822582308c9610a02292c152819b035e27fc1da81b1148e1544598822914a228ec30887bf2e0218a42cf858d07b20f6c51997a513da25f427384e50d72126c3b7879909295e9610e89072ca62842308c6112e0114062808a1094770f641ed86490c9e125451d4501854a08a44b08b312e0206c452381af13fe1c7c0cd8500ae030f5c1ed88bf145d140631487bb04920f641ed8a2f14a214742808a3b092a19249c94b31854a06c452381af13fe2cc45258961137229443ed8a2eacbb52ec9ed941496630a9405d81af13fe25845088b3113da25f42738a550f6a59741c689d2acbb28cc9e34b318336091c0d789ff076a28cc0d88a470aa202eca414a3381be26e24f6c3d907ba050c0a28928854b0a944e9492993da52a452242a5854a2964494839b142124a62cf858d054a1aeca318029002e24a4525824f040204dc27397b1146524a62cf858d054a1aec52c9463148e0f5c1ed851f23c224a48ef91d1145d24a63d6851f0e2a18a43a58929060621dc43c8a10854b167c2c68b310d721dccb2e8727054a526ab2ec58d0b3e2cc435c802905ca59741268201031e476ab2ec58d0b3e2cc435c8a550052005c4be8137069e080411b824f2cba28444b08a4b2f4a5c02598d463148e167c0148017307a27b4171933b13fe1c7c15e8b3112fa04dc1a08201049e2844525838d10f2217c9784b31857a138450884e7148a0cfc1c68a4b0d962cc443c583d8f7a167c014983d05ca1c9ca4d8771054b0a94014801720c608141268136b07b00a400b9363026e08041108357059960eeab09297022604eac1cd1fb277a48b2c1bc68d096960d631a9392b0670934a4e4e7d873a2e1a5d9cb87176639f2b5bc24d2d6d5f668cd830121a1479e860830d23cd5976184941c98bb31746368cad07225972be7c7a50a125342be4c75f0ea61e92bdec4850c750a561d3936a836f06dc14a57a9847e148440857979ed211ec71654d587225352bbdc51d0a562f9abbcc47b08de3d1a79ec47908de3cf230ac6150c2e1e92b5ad6df2d695cae2dc9558ad0f0cb4b4356a397d6346c6d296991b592cbe59796a3068a0d0463656cb8d0a12eab53c6af0d62168ab51cb1f067e2d0a597cc4d165e0d2c65d45498a06152286ac5ab0b9a4352b4ec68530055a2606995e2ab0f1d94c094047a4f6011c1f65575847e14842b248ff84925a9a451c6c1028a193c07084811146130a332c74511fe1992ab7c67505da5a729b6d36d024955b636e96a2a8a7108ca2995daa9b3140cb8a54b3ab0e399a8adc395057a51b4a59946080ef5fdc03b847b2ada3ecca6c847d22b6224422084290ad645748ac867d204555b622194d8894b015c1ea87c70f8a129493655638bca09d49548272aabb1214bdc5523aa9e0a6c1c254d988f601dc23e8dd522b5534634484baa89702c42448462a2eb5fdc4484fb78a0a1182192c50703c2151203bc4352ede01dc21a832529fa4272192c43508ea11f47db847d00ee10d48ba976f21365f1c1929022a2eb01dc23a843522ea45c4bb79096a2eb5dbc84c5171ab5e121493c800f002254fc20a5163890a10528b0c0c7024901de03b801307dd01dea68944b00e6046c23a847d0c5202ec21d9161086a0fb4c08927b00ee458c8b551658b8a1aea8b1c589086a5f2493d8011008e11948b8847f22c5458699b84c722c245947dc843b22d9459621d9174a2c34cdc25f91611f7245928b0d4d922c145968b294d9af8e49b2a68c58b2a31458e8b194c7af8e408aa47c47f2045512e23a847d086a3eda7ddc6851f73140c25d4fb787da513493d85891f763edc00880472c7a3ee2a21c2f706120c34849541da83a0bd41839156a83b430c17790a0a80b1b4ca6353a3a746))))) (q (q (q (ReplayFast.packedGroup 6 0x2956528825904aa55b42d0858f0b3a295411e93bb10ea21b49868a47062d0c6e4db83b904b2095412b833f22864404890831b0562087218bc9b7077209644a689bd13ba037c328821d05720c6c18b914294ab29442ce87af04b20954ab689b7109e476c4a689bd13ba2634bc48651105e21b452294e1138516761cd859c94a3168412c858f1497271c523c6bb23b52916436930d10ea0ee406f8247123e0c7c10e47d986e21f641b94a3d8e0602541444a3b936e096412a8257057a446c87c915506e23ec414782672a6600ccbe8881c946700cca9b4a2f867e3c5a510c62b103516762ce882f07360e744c64a1184b209541ab984a93ff21d4452941893f700ec73849ed84b2095412b838307021e5cb4b49e58c52265a3ecc28f0fb1277e09e83328d7f1afca7049db8cd601cc2f4828886d30da418d831d258d275e12381729383091cb99477baada13c22cec9c713c20e444e1448184ae0abc1c5859d004611944eb896b147e28644d680e1048e031c07993c70fe21dec3d7889f14ea12044e0844914c5275e12b82af071616740118465034e27044e5895d12de25244ac864f0c6a4f124e5c9cb133a26c44ca863513a7091cbb949cb818e08ec4e5864f01c25dc47878a1c9397290489d8a0a834f0e2c0d383a913ae272c063823b13a6290451e8ec71415275e4ae896f12ce4ebc4a441a793ae25744b3894912b2255c292874b034e4e924ebc9cb018e08ec4e98a3d141627ec29287b92d89274e32780e12ee203cc509941f0fe1272e4ce89a7132a193c0708449048e572c9d249c18b1e005429d9277117d26ee1c8978893731c5c9fb49b5a3c20bdc8a949b384b2095c1d49358911f1c943b7484f8b42163c35d482f84b2095c1d398448f6714ac9ad47a99d1a0c82329c1bb0f51120e3da947e87f30fe444f88b509061e14b31444b8f6652f20b6c675083e174c2da8035079e015417683132e5220c4417882b111e1f94441884f0b0a56fcaaa808307ca58041688653089603840b68167034651724d5c4c721d5269637a86ff0f49268e05692ac93230eac10049858b9a16b42fb47fb861a236c01e87fa93031b3c2f3497db07241ac23a921a92eb0e6c5ec496185ee53d24a8c23f047a08ec56247a984b2095c39883888e9708f411d89588bff08fc29580c72e2d1636296874a879b146428987250a990a96152839b07322fba152cc9f073a2e420b9c7b9276900960128fd50842470a012c41f083a3f7a00bca5114221ee43d48173002e0f3401289db139625444d984e701be25d40e2c07f28fd05ce3d4802509c6005c4ed4029848617fcb0a401f8b6a0f9a00bc025003e005c4c084e309ce02544c0802509ce15ac2718029144229441e6897d13da0a944b0838b00fe4f545084029802e009401484e7026e15ac4d1898512fa009426c83cd2e3204842c68a4513da25842a9817300fe28cc4018f9b038a20224c2c02509c628824c0c7a9149525ce3dc94348f531ea450849558842463a4a3d03d083a40da3d4c3cd25e517be7e3841d1f9d165620f842323410f3652889851422092cb4988d712065cbc3dc83cd0cd6194417d89b2879b0f344a385ef130a2844125972f0f520094370859506220bec4b943cd804a2604a0289851422092cb97838b2d260f344c889b512aa27040a3838d13c926464c289471422092cb4988d724be235445b80251302138419f89b313ae25443ee814b0d965d9a4c2c0251302139c52549818f5225f24b9c25d10b20d4a4a3ca21004a13a43d4894714221ea44c88981130a5e7446b890324be234498687b704925cbc1c5897329ca4caca00862913370a2c4cbc0bb055d26462718024931752a4276471f8ca21c7a2aec0e10ab925c63ee93db123d216642c881e92971e643b74929884644e23d9d2610fb91ea6508834b13a51c7e13282b88dd71b4c19c459f806a4c5a012c025145d16361dc89b88a031ecc2b043dd8d860d1c37543dba4aa40ea1ebc7970edd014e900905708e647d2012ca5514a21ec40298a59004a27fc1eb89b9075606fc28085411496146c2b08ffd12c10f5e0298a5907ba0f6c01289ff279a291c1eb89a30a4a0ea42c68a4b0a8a08fc2cf8e7d117d167e5288629053e4e4c51d94c08b1b014c52c87bf004a27fc393859f0b1a15ac35c876e80a70f741ed802513fe4f34523892914aa1ea4c278a510e2a15444dc83b9129500960298a2f309e014c012871f125229543d489a31662291c2a88717076a26e4528894b8ca250ba482d4d5263a4d82409d07d20d247e423a905a8f9309045d2471f94aa014c3d48717076a24a4525854f13722584528979d0ca24baa2cdc38f0791014e0298a58804b0094517859b00a6277a2cdc1bf1cf905268e891d5238a11ac8ef402580a606fc2c680250b36005c06b864700a606fc2a6970080a71c7c482851b2f62066c1ee8559283a0ed452a89bb1356252c3d982490aca23744c5814900a60f6620d84a08293153c1ec83dd25ce204c4c8405393760f7438f8559132e252c4c5941d1356092452a87b3120a146c2b288d724be23444cd854f2f62066c1da83cd12e2137c4d287d701ea03cc02980bf018a05243e4808493771c7cbd8819b283a29545258a2f12c21ecc495838f14211c7e517871f1376009400b81bf01ae29541eb83db046218a44b089b914a2) (ReplayFast.packedGroup 6 0x29343d5865306be06fc4db8651034a0e2c1dc874b034e06744ae896712b2155407181a10e2a149c88983c9114218c443a886d10d6229498688df264e4f44a0a85cf0ced0676329819d0a4e28c20cec35f033a283233bc6772a9106764db80df0f5619440d2838b2f1e536cbc4862b017a030c43a886d101e1fdc452930d033a1f7499582b900aa313c41e87d307a2582c49e49c7834a0e2c50589f70ca626cc5098a1d0ce206843d689c693b3194c4d98a66938f4ffc18697a8931b0eb40d24671936e195c2aa898d047627840d2838b07720ebc4e3835f0ca61ebc9dd89d910ea21b443787150a4e444c43588a5261a237c47d87490b5e4ecc9e894150b9e19c4aa451d5845608949b351d18b7a1aea036c06d2c4946860639302a2e31eac34e834d0e8e4fcc95a514383761cc4a6484b90709275e1a689d6932306bc4c85139aa62119c3108770a25f09349a281fca2430b948ed511b8aae4d02880c0e70055056e06a80d302b541f61249318a0eb1c943b650698f5618d4a3c50058e2a147c46f88d127f93ff63ce87910e1d3f1e17d825c8fc703d40798057005e027c04287e3019d3e9e29498349f37090403f938f2e693c5e1d682049d8f5994b9445dd8bba5e5200bc0172d4d3a9e00b971a81ef005c07b48e5802e2392746c0172fd939f600b982e9cd7005cc0f4729802e1ca22ebc0170bad06d600b81b48593005c1644bd9802e50da2fcc0170bf11b3600b86cc9663005c9e94a63802e5f0a52cc0172de1196600b865894ab005cb0c4a51802e4fc2525c017289d1dd600b87748feb005c3fa4a47802e4c7a51fc01720e9081e00b82069477005c9834a33802e4962517c01724b9289600b925a82b7005c0ad402b802e00aa2d1c0170b45249e2f894648e8b148c32786350f561c549d889270e891ea6438886d10aa21743d446a3ab2e540c35149618cea258235fc25904aa1afc4f34a0184865d6a116c22b045924163d7890493db1eaca1c49e5848e0f2a4ddc7af1375278e328985293bf010cabd49dd82ca3c4a4eac06f2ac5270e2379516937b092c97a49778b7a5d92427c7b5109d10262d0840885b7168416d496d8f765c724b5c039119d258e2da953a92af16b4afd4857849660c2408c42522e108fe11f8810909f0d44af341db8486076a204c6d72dd90ede1db885685b71b5c16d431d81ce102218cc345200903463da80d0834b257c5068a4d048e0c7450681a5071a273a0d2ca0d04b2095c0d29359136e255c50089c3048e194418c9733069a0cfc427494186a24bca49ac7bf28110c769d2831d136d1e16177907e8d7f4d5c4bb46b5a7424c3c15c459d81be536a191c9f7033e265218dc6511f090ace11f8566841321d41e141a5936e082419e81a5143a29d44b786510f72091c19141a5841228340d2823d048e090c4a48945105e0d541ad895712a6253448a896c834b28343d78209067a096412b83cb034a1c443c087170706280418c8956834b28343d78209067a0f2c43689b7077216842c781a506aa0d6c2ce86b506360acc3c2894d0d7e25b2159c9b704aa095c3288a7113ba1a7489782b322111e1643687af136e0ee418c8a7113ba1afe361869d1e0a237a18dc86d0f5e26dc18d89f1063b194418c41a5941a1ebc104833d079621b44db81a506360c74328833d06470c641e5431d863a27c218dc9b704b209544b589530ca255b44f68a1112c6255c9aa896c834b28343d78209067a0f2c0d2887506360c8c4a2893510da217443a880f141a082414182810b3a253451d89570ca620bc4b389490ba3149ca3e432387960c644db80df079621d41dc898302860874a0d854f147e29a4a3f849700fe289218dc9b707721e24328896b1306037c0a1821c834b21b442e887110aa2834104828305020cf44db825904ae08440cd838106361e143288a0112d625041c881a3034a0c744f8832314760acc5198fa6863b096412a956d1422297453894a713b90c6e12c825703360e0410a821310de23ec436930d141a1ebc1048283050226dc1dc82b9056e237c2e8831b063a1b2c360859d109e0d9c7d894812b4a1afa427c9e31422280a35fc7af0066096c12f839b0b661a843a3431d92c60c6452e431b90da4c3410989b7056e028c15c825904ae066c1c0885d04aa55b418d893512ae254c1c881a306ce28ec5198fb08637096412a956d10da4c3410989b705720ee43d7821511be174412b819b0702217418c89f1140225044c186c3063a0e447d89155147600cc03f953c863321cc48188750fee26dc12b965313ca5002104c5a104b2163c1048a4a862f1c4438a87172d9d08264278209136e096412a82570f5e167418d894d13aa277412397890aa6194443a886d261a0c5c0cd831907020cd435f89c2862f26dc4a680df0772096412a831713be087218dc5a104b2163c523420984b2095412b956d14a2295418d819b070208244f089f5140a0e34517420984b20954ab68a5114aa0c6c10485a10b1e1ebc2ce83c910da291c18cd30d04b2095c0cd8381136e0ee44a689bd13ba270c99586510e2e0d9c46f891f0632450a52ac25904aa213c2ce8ea71cd63b0c18982e91379213e12c89e1109e476a18dca5104b20954ab689b70772095c52a89e114ea25bc4fa86510f72091c19f973310ea21b4522831b11be0e3438883831409)) (q (ReplayFast.packedGroup 6 0x9c10c85510642269c49f93c92f1e4ac4a3f86310519009e12387ab136e194406f83b9043a237c0a1814b0e2a296c270897e803b0afc08e802712be06941c589b7077229c44f98651003a068c501865314ca154450d89b30f724ad453b886d148a599a0d1c01d057e009c4f98a71023a257c15e89b70ca206941c58a1b0f724ad4b10886d0f52086418f94e114ee0eb44d78a3700fb1ee40d2838b136e031c9e4401d936e009c5388651057e27cc4a1811d12be037c00e81a50716084410a819b0346286c3dc92b529165884438886d10e609a442a89030582297c1478a03057a067c19089af0d8e0eb426f8a77144e4bf49e4978f28fe551431a807d0fd239c2160c9b70772096412b86cb11be5b5c38883891405068e4db865113e6250c0d2838b054e286c1ae92b529165884438826904ce21540d18a03051f194c4178a65034226ba0d1c0a3042226dc12c82bd03460a3c190914f20521b1c2db803925a50afe0138a1114a50476013825904aa0cf408e984b26ae261c1a58a1a823b047450689b70ca20cf44af81a50716095412387b9274a21d443987f71206276c3ee411d94320cfc4f84027804e0cf41a68343069e1afa013c95f004e0472146c055005e0274307828d024e0afc16092d2851b20c441587d3058e16120ced53300662074412881f24ce1f943e581270622120208ec1a50716096412a811d14321ed4bc4891d10e2297448b956d07ba27c208ec7b1034a0e2c12c8255141a4ad448e88711486245cab683dd13d5009e0d284a5054e0a0c14086e112be007407a847f04b21a7434f8027210a586c91f811d149a17c450689b70ca205840d2838b04b2163c00a89bd2c42015404287df0fce1f1c442902307ce587435284272932353a08ec6e30d3e1a6437081a504b209541ae956d033a0ea41d6811d1432260c52e884f135904762f58a4312f601d412089b701be0ee42a98145023a0c8c4ca81211011047612081a5071626dcb5f948b2bd224dc4c9828d051e0474969419d8dc20672013c1a5071609640138255002a046c0c7813106ba0eb4ab68a1d14c229d44c482470f720514af444a5803a069412c84a509f21a7434f84ff055213ea27fc2a7034913ee17b914d205201dc2e744f9803a129407a847f034a096412a914f220a0aa415391bb20825d8440e928124ce221c7338457057a46b4b9484852349129612c825722320bdc895445183421742227d56d06b900762c785a10d7216842c786bb003a06941c583ad145628343d9899e803b007451a801d14d225a40d2838b136e113c3388a15018e1672227c9b70ca206941c58a6f0c6a5e3c50a43c581be41f200ec01d04aa0054271870709ce28f20ceca570d3a294a07ac1a5071629340ce8677062e5cc407a4317913e2344bce40f5949a0c5c33b8a0b033a09244db86512736582c1e293d7272a26dc07a844f08a20f4c06f84f9270a41f4a42960511a200bc02b85a70b9622f431f92c911e21c64be884a509fd13e64db80f50492148427c84fb0aba52ec92f88d72d2515761e98249136e037c3db854f0ca206941c583b91b8a5a4c2ae85a711a200bc02b930d10ba237ca5987d9057103d6228824901be1edc328932b2cba211c98688d90fee23f42b2957501ea5394335802f0b4e562a1e2c677149a0c5c505939b033a26dc3db86510d8a211c483932b29ca19ac2d383c508e211d4a4247398a566132362c8d92f3919de4ac831712de25740ce89b7149a19440d2838b26b64e841258f8510ea21b443988a5261a240ca0c941513c611c42d3898d129214841e2d513110e49d218bc95f149a06744db865104920f149ca8a0b136e037c33b852d20fa1944a3d88d1261a0ae402a885d04921edc46c81bf0c62153c0d2838b077251c41e8831711c2271c0cf87d88cef26dc32882491f4e037c3db8a0b0cee230c4db80df0ca209247d38677108e0ae4995862b0c621edc2a786c5114e1fe407a80f300aa24e43a546c5936e037c32882491f4e19dc42382b9265618ac31887b70a9e0ee49cd960b07a6029402e88a108421d2ca5d94850fe2147c39c88df102e1b1c3628ec6914309243db855c8e97218c0d2838b136e0ee401794b31ce21c5c3f488e12fa21f6233bc62b049223643fb88a5297e03d4079802f2736027c94943c5833a06940d3c38b2e6106761e281a7149a06740d2838b0cee272c4cc4677878a29340d3819d034a0e9c3a5867714191d2e4db80df0ca206941c58a41143a28e43dc978f29b65e2423a89fe8cef1eac4db80df0ca206941c583b92f1e536cbc486350c6218ac43a886d13f228a449d87f7114a4c3442e87170aaa1f749cd932b0572237c0178055013e033c3ec97d10fd10f160ce81a5078a0eb44ce4671834a0eb44d443c5936e069c06f8a4d033a19440d2838b131a26543dc978f29b65e2443a88a5273611d44cc41a7833a29340d28949034e0eb44b741a792b21eac4db8651129a069c43989032ca618d44ad41a7834a0e2c12c8255078a528419e833f128a4d5c4a9419d92be26dc06f8a4d0ca206941c5819d0e6a069c95887b92f1e536cbc485a7018e21b4986932b0b9f2e9cc1644818bee3a0404241a7834a0a9c15481bf004e00740118015142a1204503419d833a06fc1d781a4833b06744d98a56833b06744a6819d0e6a06fc33889cc833b) (q (ReplayFast.packedGroup 6 0x33d49798d3aa1af296c19b50c594b64f2a84fc04d2f2108fe0cf823ea0bb16f43a88938a0072f045c4834317393fc60b5812a9f531e5c7d44fad93fe48aa7d5c5e30e1e1b4c1394fa98c4e296a7cfc7312ce93e7630a87329f2f311c4614f7f8d124cda773cc6b0d3a34a26e2d69f16cd35ee03684169a0f3c4c35c85870dbd33fe88d892092df25bc45f4cb9aae20b8a3b1c7570ec5319e52d874a988f1e5c1bc8336956b2ad47bf842320b92f460f388be974f1ef44614b5d829e01c255ad05120ae10847be459d98d616745a046d995862a141a28ab48ab7156c36c85a28bff084c2ff4a9f954629ec1a28a9e96332a4c5618ae12d322b9a53bcae715562b9455a8915157929d61228a7e89a313c42ba84d1046929c62c8870094df43c486784231f3d29a627687bd2f7d299e2df88be94cb1a24530c111266d1d8e3b1874a8adb07cc2b6825294bf177420a4a5d94ba43347ce841f21ad297652e8423083a3e5a52ecf950842431252dc6db0dae168a310c6210e95295e2ad93468e03166436f46f78dee1c043a547618d4a4214211961a8eab1d543b0874a94a71bec385874a949b32c41a18cfe9423412c508904294973de481a841f206d291e12681fc948b002c6ef84231df5290e801965f1fd610747f849299f52290c4948faa9487107420f8fac94831b343874a1982fe062c11a4025804a28648de45a98dca16a4ab74a3d8ede1e5c51cc5e7147528de8079043209e40acb219351003d28ce369870e93fb27f48254a318f7a1db2514c22904460802513c7970f1a1c3a50ec1f103ca08d24bbc79912ee1dba50dc30129ed28668e584231fad2856126927c9427463418690a29423108c7bd42dd85ba168a506c6cd0ffd282e3ac8f12940f58342b58a05892a12720c8c4cf082506060c881810469280e186904e93ff060c0c9823493fb1b9482749f997b208d24fbc10b005527d65428aab02422a4a4f9ca3b0ed527c61a38c9c93d7072c4f5882493df02d411a4515836a14524f5c0370ffa1fb4b2249e9862261224f3d52504b527866338b19068a311a105c60d04150dee1bb837b055d276e18690dc93b3228417149cf86120bbc8b9450d8a1a08b24e6c7430c7920d6307883493971d2c3b592c0935b01240bd8187126e26b406b81dd1011271e05a8466936f088c9ec49b3877a054411a49b181ca127a4d7d1152e290dd61ba9296935b007449b804914a2035a4d4c5b92d15269e2428418934b10a44d545cf85da173a035c06b00ce08d24cfc4232e950a3e339828e8063015c210816b006202124ced3571333485425c49958b6a4dc24c9c2f92c85263e0108136931b23044c4c1dd0469261ea19868509ba1ae24c1cf0305ee3a924bfc0b3046905be11e834b02dd25ee186974a92df119423186210a2925a641395fa8aaf5dd4359406d8aae01b22eec5570bb9259e2ab89a492bf155cbda495d8aae5ad230ac5570c29256e2ab97ce92b3155ca6849538aae60ca4a6c5572f9125262ab96868e37155c38d49458aae3b9a4a1c5572505152e2ab854a927f155c94f493d8aae5ce249dc5572c2d24e62ab9792926f155cb6f46898aae1a22490c5572489230e2ab97c09183155cb1d48a78aae58da450c557282d21ae2ab949c8223155c088482f8aae292a395c5570e5520262ab92d88eeb155c3ba47ff8aae291a3fcc55725211f7e2ab92a08fab155c51947a58aae490a3a5c5570f4908d62ab82348e33155c0ee96608863176421840c983920322371cb3d16d60e4459b46c7903e1f2cac646c5806654f235fc6732a891aae2c986b88d3f07e4a2b4699aaa6224233bc47b29ad19c6007945e8ca74a0473345eb808a04e22e8c3492aa9173e18989c88b4316e418087d48b3b0d0465c4131808a04c225ec4bd08d1163e01f936c8b0b16dc17b86aa8abb0be446042c7858e2f42290c5ab007e4afa28fd29d007e1ffa27fc8d724be510a27dc345199113e65ae8d0d16760d3c63144ad9a0e147c6874481890235b2252c145299512066b9851f1ad50f76290852d1af50e26b9d8bd28647170ca8c432189761a14390876e863f49ec1f6800f0b0e1052163d6fd17690b06186909e83b71ebc29780c703b50afe942926c851f03fc256428d8b6a11dc39e95bb07d108563888388803b00744e741a38ca23e9a08ec25904aa0d549ab407d8a524d6a00ec01d1499009e1869090803b00743dc8a0c803b28340d289b7057e04741c592b510e6240c013807d003a27d407a89e8803b069400e895f023a0e2c95a887312060af451581a5071626dc12c94e500ee4f2203ec1a5075a267a013c95f00fa28aa00ec1a5003a0ea44fe401d936e007415f811d12be037c0d2838b0772009c50e89f5140a091c95a882f13b221d44d88551034208740a1814b131213845304027936e04744af81a507161eac01389f7075e4ad40df88731206085407ac7ab0c6a5392013c2bf023a257c07a847f0ca620bc0d18027051a284c0d08994851b0a344d3807d14610a363d589b70ca206941c581a1265208564db948b0ca2037c0d2838b27925e3ca3f802f2965068e0d2838b136e279c4f7898f256a522c03e8875124221ac9d94027905e194c00e811d12be28344db8651034a0e2c95a80270f0e2912013c1a507164ad44388855136e1944b10826910da21d4a4587ab01be) (ReplayFast.packedGroup 6 0x3a8a0f3c1e70a9956062df9684a62b01fc12493152cd513ee27d8d088c471ebcc0b437d86fa188aabfd0b528a642faabdc62125f555be23d8fe6a58f0c248cd4b9da58e3de257bcaf7173a2be41a48bc0a53b14a494e4b4b9aa62d2c1a88cf892ab465c4aa8fc4aa9302c411a51aba36a0c348564b47968e31c25b8d1ab2a922dc45a05549869e0d2c69451b3aa9240fe81f847908f646ca81fd03f08ee40ea230d49b222a1182824d0492086471423e91c0a1233424b9f8d7e85e70bcc1859090a3573274635835116392dc61a68b70968f2d1c1a78d30870f46acab78477070d55463cb85e6a35746648d9846b2355295eaa88a56aaeb542cb5d557181aa034c598556fa32a11c48c85563926e035aaa4d199232a11f481a553f97a6340c1c78ce4aa7b3f4c1868f90896b1a2425a5537a28a0bdc8cd5535852e168aa92c00f082d545ea6b917eaa271ee49d547338c6a290a311c6230e655346bdc94d0aa07043c17154f7ae5645faa7ac7511a0f341c3a554eb884619daa6fc7690a991bce12b86f28a1b143411a54d5914e168aa68d215082258b42f08338a9971b4420b54bf8e5e168a30fc61f0c461fe2356c10f05cd1a9e356857b0d4d52f6202849ca3a3584c3a546f38dfa1bcc3ff8f1323a152ee3289394a963043c1725437a0aa4704a1b81cb2085528eb9983cb2df636ea98bc2a5262e31925d9c2f522a12e1e1cd8da892372ecc5c3891b1a3d517ea2f8416a94355fc157549d9f3e0a6cc0d547da9be5e0c63e547b99f235541ce8bc8a8f3326c0b98c64a8e3185497f546fac0e28e2a32d75717d12e366d48d9f0a4e2fa20dbc1b700552dfe328864f16fd25d64ba8c63171a0e746444bb7864e0ddc11a497592ea343c1cf8bb692eb0e644ba5055a8ca41540e69010a8cb073c0e490caa8bf20e42ee53618eb21d3463341f3844e4d820f3c1f303ce08d2a2ec1b50a31513e18393e083df07bc0f182349f531e747d4543f941213ba9b7c2e52d8e24ea96cc03f26dd043e08792d8a8731e9409b53b58e9a446c51f52558f821efc35b50398f3e1e5438743dba4aa0f6c9da846b2071452e85782f5229550deb9590b4a82716b4a09825ea86b18d46d44fb9a62252a24acd63d0b323ee2286c50d12b150be66f86870657044c087832b05c1507e3108466a83b1ef4387541b86065902a0ccb4b18ee04845e454179f76140c010932f08d15026b638f128c4318743105407839651ba9ffc12102e9261664c95d318c923be4778984a7fb4cbcc0953f786a25b0a9f9c6b10ffd4fc62c39534a7b3384423d8edea76b495481a4a418c8a29028f2c041276943f6810807721f90a3e85f91e523b2236c458828ea7af1ef45204cbf9aa22d2c6128cbf265233e29eac4852a7e59229e9c7bd0edd319e1de8c66a7a31f0424e53c58a7e08129dac039007a40429d9c1af01654ec62df981b2a9d4ebe3ce87990d2619629d0c5ad01994e3e1ce8cd8a71b2b0cae98ae0a6e308940fe536d984e35bc6818cc526522d528c0d181231210748bf53679072446a785c5991e1545568aa830705de42728aad15505ea42fa9b0c22103f9032618380c8a653090c99442c9834a0b229aac5b330590f7629583dca0d3148c83449278f62249a941c68f250510ce219981487e710e41f953518a06162423380210b1612ea048c09101160074015511b84ca446a006c3d300194d1e3d58664a6830f4ca0341d38a56074a994c65127194c9e12195e8a63f0eacc13458d8f5a16324a4c3bd12914b0694f92c117d10b761838309216506ce0d982dca1f7420c17a90fa8ddb0cdc3768a2ea63b06945288a46a1af435c12a8332a6330a9498bcd1f073e2ee2988c6912cfe4a5a983d33d0a312cc63768b30a5fb0ba403b52f5869e3472665c34d06962da2526ca4d067e50fa5ebd2eb17ae310c4f88c6297af32cc6658d0d2d1e2f5a659c34d068632ca975cd7f190a0d346845205a32a467c20f8fcc965b4814909841f200116762ce92eb163a0cfc59652eb868a0d2c62551a7a9f60cfc1a58b2689f713ec5ac438788da469a16ec1a505ba0e1a973c84904694b660898234a5a74b4c23b84791c614b4e7b0847b1c514b2617d8148a58f3f1423d8fd099bb4b1c9648c6b07263372964d60f0732316a963cbbd2c1e2eb2960c52f1b5112ce16f84b305c14a866d48ceb0722346216ec29705ba0e128e4d1c91fb9338e1c78ce2816702cc14c529f8abe528cc1551c9a3ba47cc8e449598222256279ec00b1e7a182294ec7ad2d561592949c5291a3d4a4620e91b08ab7156c3a5491987362462942ca5d060e0092941c37905c149f605a8462a4eb0de449d4f9d83623e72930cf13288949763cc87709f3b08ac11681af1f39496e00889bea237059488d52598bba35ea927c3d329612f469888bd08e8f1ebc3a393f3294149160d28203040a01145ec5243836a144a8fcc227017228ba8efc387036627641c142cb859618228e5c3bd145e00ac11a8113067521260da89c681c7038c42451ada9d62d8a099c7a50265462e68197311ad945ce6b68389aef60e22195c3bb0469057e195815ea2573214ae98c62a08b44ac822419180da064411a512b88ea493a83ac54520ea153288cd18b206611ec8bf5113917e13e2882c07117b12d466618b51164e0d1c59c4cc3ab020d141a88cc2a1e3)))) (q (q (ReplayFast.packedGroup 6 0x1c2c37d84e3163261146255055834a191451d876e9897106c314842914222e345d0ccf12e56454417b91c6971b2aac6328c9b137a28da58cd4690d7a28e6347949a946f31ac6258c0b163a4ca46544a11834a1914b8b45ef840a04343468f0b26790cee102818f249a495c19e835d077a14bc12790630f4a0ef420d8629092e15cc9b7833b0f2e1dbc2f789b519e2492cb6392b508f2471a2f7cc9f18ca31641c893c28a5f13bcab6963b27450a960d287bf0ede10a43cb8a38851f0a0c13a8281053e0aa41558629067a515c8fc828f0dc20d5c1ad852f054a29cc98c96632d6a470450885ef17424d4c0e596eb2afe42fc2e690808a5f0a7c15482ab0c52106c271963d16325a8cb1d9663146e4c64a2485ef137a2e32147d1f928ae0a0c14082a90c520a3c0ca835520aa0a9453993190a5e00945228f0b09361234a815055851e0d548fc945705060a7c15482ab0c520cf420d84e52c7a2c64b51963b2cc628dc98c944922e226f4bae4a37ad564152147d1f928ae0a0c13a8281053e0aa4314835d077a28dc27984f1097e057436e956d2c7652a41529319051e14bc2ba85730c2a5d3c450874b06fe1234b6391c708463f8a1bfc23506fe52c2297d7b31aaa2f24a24852f2d8928de1ae831123f20aac140945705520a7c314841b146e5194a44931928925c6495a56c7ad8e1a7468e8dab15ca274c6c55719892e5b1c297970197d62ee454989d317b558f653982a5972231946038c9b054a4faaa32c4ef274710a4a544a37a47e0e04b1d891b14e6512451b8aab1722072c063963ca56b5ebcb6251f9a8ae0a0c13a82810552069414f82ab067a1914321946523f20d6c0ca8355256a12843df876f09361e5c3cc879b14761c9cb6185e714e6121464e8c771902326cb8e85f12d254ad688a872528ee1dbc53987bf2cd547e6a2b804f067a47e41ab870b27a61e643cd872712be29cc58b8aab18ee01fc9d151f9834a13cc8fc835d09e21efca54876f256a28eaa32c6430c8a515c141827505020a7c15482ab0c520cf420d97192e0213941aa962d2cce29ccb31938d07130e24a32538da8924e34b4392f31a362ee468e8a6b18355c66a2b835709c64f4cb1687210e4e0b845395701a8ae013c0d291f906ba296cb8081a52e365c74b8c8a72ae3b2e446408525192d5c6e20d81a520aa26d4b8cc429287e1efcb8bc76f14731e6451c57018e4a4d9409d8511145e06d418e863aadfb2efc66e95c925e65bc63288bfeaddb1c94c1b51f9ac7606941ae83bd14b60cecab68221045e47e4277893d0a1260028fdc1c920e525963778964a0ab4154a244ba197d62bec5c0932917414156ba596df21964154b5491faadbf16e42db85ad24115b3e23984792f7a46fab63cd1f1b5a36344e98ae696ff2fac57d8bb916fe5c8c9cb568bad1634ac9ca8d2ead174bccb4556c5a9ae471a9e1cc6519364f0c64556c385be257c170810f091e5b1ab5fc4e309b2104ab5ad4491aaa2f242938d4ca3833f748e0842323b95126b9591c0a56b10a4278840b0935338e6718d009907320c64f4cf1af16347c1c68cf0a2e30cf468c8da51b522fa495a852710da367c42e911519d61c5ca249171057a369c1ac8cccad5732645c8852b190145ce1c4946522e55a9e6b98d0307223392b4cc24d2cc95a1e68c9687071a50ac6754b87970e3462346d35f06410e0688a971507060e04346967ead2f19449cb5693a40241cc2379222ad1f06c4289568ba72e36f2b33d6671ad94b06960982aad0f34641cc8be8a2e334648b88da8aceb1c9c4af566b98ca4bcc64c56679ade340c4de8ad2ac5b58b4640563bac765c52b32c20520c65702b1dd115252d26d6b1d89b4acc74454a3b566185de0c248b4917b23e63f02b2fc3b93049597606380f09e1f193c78753a398ca32045558c9b1722270406393a2ac8b403c23790b8a4df49bcb9456438c325822b1ed4d7216958ee18482ef22f158de3cb879d0f3e156a4e3c619138d0cae19582e2935f26bca7952e78c321224973562d980e2e4464d8c990e722aaab12d2ed034a15143a99115036a257c2438518a913327c6038b9119362aaca448c80ac3317742d15617a73e4e2a913c46f08f6489ab07c26502ca07c40f2806b12b936e6a1f92a89a4b14a428e8d2506a236e290bca51267d3fae18090bc9efb2ffc60f834f160525760f881e512b9238e4718feb08fa3df2620cc41225d1f363e6921723e2108490455e98e521462668d5e921260d3419f8cd0ac0b4bcc6b65601a94e366aaf4d093196a0d0c68e4d3f99ea34fc1a68c72951f25441df8249151d35766ae834d19f5117622e8a5aa93f2ab4562834d15dd424e64e8c65068e3112176d49f060a0bb4849549fa1860bac8ab472b8e5654d4a4f55e7815e2862ae5c45d0a8956ee128977cab5b28ec3b655a594b64efaa7dc247123152fe1a38c42988303540698a25267d29365268c40996734346598c6292ff02bc4bf4c41993a31041a38c60a93f1caca5f46378c6e20826bdc10b12752da65b48b3d069a2c5a4aac247293d0dde1bb8332837b105c6bd80190379198e5218ab508fa11ec33144118822104c2c895ac8bdf2ee468b85271a3d16564aa85950bdd2ff603f8bfca99713244ad51a7803603a40874cb18d9e532a59cd4fb234e2ce41a08cb0ab17122411a4ea385de) (ReplayFast.packedGroup 6 0x344636518daa1649027f5d17f2ab246322f7c4e5158e17bc21a81351fd618a424b931714264f0a7f5c41b2cc604d43148a89275615ac98b97191fd5598e4ba92b485db0bb4b7741b385c606cc1704af785f64eaa55ccab9018e2bdab30c279242928462fe8271051117be3228643003a17bc52d87bf088215ac508827120a94eae64e8ca30f6259149d596519efa0d44580564597120d4457a4ca398da0d4458f45ef89ca2c8409a841b0c5210d42b58497055617ba579d6e919452b1eac593bd00192a7658a8c4318c6300c9948c86952f2a5c5798a9d27d62b1ab1ed58b094158d685e830d23c158960d680b8ac131ce4636558b886a0032abfd49b2d91554e5df939319b9544e80d81fe9a4300742128d21093954160f581df101143de2b987c28a1b132c264850ca1a700e4aa9490da502499c486913121a643da8e3d0b5061a471aa81c7532d8952261dd82dea8f301942169626a8cb433417a915c970b2e145cb425d8cea0bdca82825c927f24fc0fe448381be120aa04c01d2a163a325c2cb7717122bd49948b848c27184c0124fb5883a3ed29cad1c7239a107c7f151cb9fda0bdc7d94db794b2472a651cd810a4a36da604cc0929ca328a9c7c74d0eb224e2673d43f089d1586a788dbc89ff13fc2b0491599ce24546c046698f6219a2535cc9d18162e546548c8514d62ab29c6cd3526db35342928bc8a6c311e4a6b47538ea6471a98ec24f0167080c83180b2821304dc084820294231efc2b584291421496ea5d8c6ca3f312bc98e854ca37f4e8c33851bd990e2a9c63189bd1909454678593f10b82600cb908494a25b034c06a802a98c31d64a0486b898ab3154630838f17153056603838d182944066328cdb07262ee2821cc6529ba326279ed17119ba5d5412492f32976346a724c18f2a95113e22784ee9b7b392424e4ce38452088c0fe463b816218ea163c2c719c636f49c74dbf8776246a6dec35f072e0b1a690cc13092933a61de956d2d7a122c45047db94e6611419d8c6d17fe2a8c6298c690fb631aa61cd68b187219446de4cbfae161eb43db8dbe98bb47e43a54c1381ca44025d4c6152e9e1d2a5d0c38d175109aeb1a826a92970b649ac47d58f22252a3bdd25b25cd129667a839917890f5e28e8d21094a2cfa19dd2f319525a5c605426b977e337497993950ca22ffc609839316f501463c783d6801b0034383800d0b821ae4154829f29221adc9ac828304ea39e414082ab067a0cec20d84a109360e2426d818f040a106c2c987590d2a18a43bd84850916105c50589dd00a2002c5228f3d1cea2efc674881d2ca2499c328864d04d51dee0128ab514ba2efc18381c9193a2ddc3289650867700342e082751cf2524415482ab0c520cec1c4818f040a45422efd7ab20150e263bd835c867700342e086b90d0a0aa414f86b70e9a09d473c8281034a0aac314833d0bbe13940ca8185031e127418e804f040a0cecb33938d197e0e2497385108bbf10a42e086b90d02164c35b87590c860aa40d2835d0bbe0ef424b87d48bdf08142f74983ae9a45022efc5c129220aa40d2835d0bbe13ba349d11b1d4d177e2e0956d29521a14a7f8ea70c86177c9b0461386121f32297d6092b150036006936c85933194a3c824715550a3e20d8cbe836b18a45bf400d851e0a0c13a841b0a5e0a0414f82a905560cf42b58429001a0d7437084dd036a0b24115822503fa5664b35966113050b26154829f051e14bc0da835d0df615ac28d8629067a0b2411b81ed0d26150c785911505c229cc51b86132ba65bc462e46938a3618a419e894d0c92184c3498da51a325a1c7c24693aba64e5468d4613946e574c9ca8c6c859314bc1ae86fb0e160a3c2b5849d053e0aa419e86930a863c2c88a82e1174259aa0dac35d0df61c2c2b5833d28ae15342a28253222a32fc28d86292d8625345398649146e5724ae98c6c801b15ac24e84290836063c0c284df009e48fc18e8cbf034a15ac0ca818f059215140da911509ea15343af8185093a11fc28d8629067a4b9cb12854b079a29cc2478f7f225603e4b7e9465237a46fc8219107225a017404f8613001951963a9897b2c8950de0be82348ea7614482746938552069414f86450ea614fc4a6942b091e1964b61893d0d254e8e0f681e1046914be297936d9baa0a3a297c357051e0a7c154827506aa14ba4c7c011131d4c6612096908a5f15ac297524baada58eca5451f9a23619728b8cac315260e3c55e5151979233e46a88d35184a544c5664cbfae56002a625d3f129e257a25fec6590bcd2dfe5558c65180e326c123969696332c5c63289411931273e78584dd267926d631484f68bdf2dfcb95943689ef32745c88aab180e326c5358c8086775aac4c2428f850609d4140829f05520aac19e828f040a063c19d8c4b06ae1c2c37d8b1905520a7cc2282ab040a046c31484a10abe13641278cbd0bde080c1158109026e003c0168cbf17fa13dca2f8cf1004913de15489b5045618540d681bf055618a439a8a1126da494cb6f825f104a232c29a9151139e0bbc18484f722dd2ff66328c9b0f722ff28a8d6cf2495312e102818f24ae0d7427984f1049e32f436e956d0406418cb8a84d52cca16646254bfd955631dc6328bfd162d312e2b9974f2bfd0cee15482ab051e08140c7828304ea0a7c19e833b06ae)) (q (ReplayFast.packedGroup 6 0x1e343bd47d984b227da3bfc77f0fb10da61da836889a3134406049e78e524c1a406c23b101926d62a89004931b078c5e849778eba41724a5c42929a125063c889768e3301244c645578b7a155a10fc21f0e31223e05691388fb7069473e477b8f3249d23a3c39b0e8d0ace0a382b28eeb320c64c468b85ba577c8ed45fd85ba1af48ed45ef895a073c0e6900c8a0300e44f344f788865cf2256d0a3230e072c819411385c60b84089906688bf1efc29d888e881309d4ab642a5938e55244df429586aa5df20dad5c10d7a05444a940b9a49a495c882820281132b1c0da84e50111023e13281650ee9022615580b9036a023c7858295011256e41268409054a080c0d889c707b646f2204c2ab017206d40478f0b052a0224097824d003a0a94b4c820317b2424c1379356854b04b4097824d03c2150c785801d0126137c99b8c4b0b760a240bf826502ca074c11a4089803a0aac0444295849a00748ed82dd2b82042c35e812f035e26cc0e9cc13093906d614a81d303690a560478f0b052a476cae080b9053e526c0d78797222a0aaca8f86bd0216074c31482a5049e59944c7813708be13da19dd4d723350a9608d854324ae2f5c1018339046e0994214833b1b725c2c1528c392c9e1a74691928b16810a9697982a509590cee204833b0a0252ec57745018676194479787ab2d15102661d8c1f161630dc9ce8c28867736ec9798d2c83a70a5404780b908120aac14f8c9d1e1618a45908a891946074c3d8824f09223cbca728265121221dc28092572cca0cea280cca30f6207844c784f718ca0d44bc48b2307222c3a27bd84505ae1cbc04892ff05111246b288c9c83a7327427c81d316e214a45a389411645102605c808f1e160a548ed95c1035e547c35e810b053e0aac88a872f25fe10241278203131e04dc048828908bf0cb49d184972db9102627c8b710a860bec16d85291a4a14745b642db8606478214ac0b9055607cc16e808f1e1618a416d824f052a4894172833b16fd0f5e6448c630722315a19dcc9d16422a2465183330f620994797965085b702e415582050a360b7464e808f0c520b6c2dd81d32e16110c1448265063a215c5ff8c6d1e5e2a8a18ec33b17fe496c63542dd8a020b7450942db8172023c1558ce309ed074e64e8b711512328c27c82491c3229b437287810ca24a74606408f958e074a044c24d18824d2c912808f011200aa152d2f307ad09ae3c7963683a710d405c86450c52074c127844109ca1efc2a0931f092e0a949af905522820aac1388f171642525c1ed8a9c83a709ac05c829f28560aac32286430c5200740e982db063a43148498b7e863b04b4097824d2b8251a420483bd035a080c4d9875f01ca4dba16dc26b0c520b6c27792a916422e3216dc1d301720a7ca15929728d2156424841d384d602e414f942b055619143218629040a4f140f9851b0ebe074c12680930331074e00e84ef2c6e074c19b8b21153a28dcae987db04922a8a135c49d23b602e414f942b003a09acae0868b292e53141de810b252e1564155844308521104144832d05b6093409792170ef6304cb1242db853e50aca4b91db252e1564a1f426b853e50ac8ed92970ab20aac0f981d3888610a4220933f287e55cc14440d199de2fb468e8da70f6635c205cc0b904d617bcb1e80d123b6074c24e82db063a117c509891b053e4454248c429287d0c76045826f02b20c7216dc5ef2c7a09ac0e9849d23b6007406886290c86191452d94c509220b6416d845f886a117a248ca5b0b4619642fe8271080e179a22fc5ef2c7a09ac0e9849d23b602e4129801d01a20ef420d862909f22a24155844108860a24027832d25ce2bdc54741d3826a02e613585ef03a602e4322854d262e4b04b1a40b98bde58f413581d301264d144db829f0c5213dc83380b905b73cf450940b98bde58f413581d3093a024c9a289b701a228448ed82ab053e007432190671d4e5694be68435009e0b6c05c845f0a8a45ccb1a9101069a33ba0e9c29f04d617bcb1e91db0556106cadc810b027200440e9858b0c8a57042a69663222a26fc8b98a6b07b5074eadc829f04d617bcb1e80d10126284400e841b0c52124411484f71d4e074c4a58f3d1fd5253612496b283a7066c14f963d05560ef4314801d0c863a9c52d95a5129609944da8bf7129a41543d38bb12e622a5c5e081d31a192ec65d89100929b18a428d894d0c922354ae497311a592fde66e8c3717ee36ec9f58d28936b18a4b7d834d136a302488094491a0614ac5dc4c098c52146c192894d0c922354547c3032a0523565479552892358f48ed810b0272004493995b9053e58ec1de801d14322354074864314b6124409d917314d62f5e924918694d70beca2444918a8a253424883cc936b349c60e8f2f1589235678587c32e421cacae04561869a346227bd7210ac109ae2f7962c81a317bcb1e862901a22c8409a829f09ee284c13591150a8a45cc8d540d18bde58f404989b5268a137c314829f01a23344509931729823cf2280c30105f60c0c86140d18c523274b558a6b2df6140406888d511ae17a442a8903051230241328bd72ba652dc61f4bd794d63274a498bd7049249041a390032c122ffa920cbfb297631324dad273012617bcb1e89b523b6525c35e92472e79034664e8a6b0a02235448b940f189a) (q (ReplayFast.packedGroup 6 0x4c1c6578b15190e47246638028a60f253c2ca8cf4995f0e346578ce1067e1652593c025164d4b1e273956726d20a22951c4e70aea15045a486af0e06559c1d6927d034a1efc3a68ea722360aac9228288969315041d6805124fa06943df87730ede1c3c3218b48a4fb0eb42a0927d0e0e1dcc9bf800ca4fb063c1d685750a824a8c101804926fe0034a1381372a96041c93e52a3831e0eb42a081ad03ba06bc0d59495001a4a763b99293a88e508a93ed76b06b9014637a8050a4eb289c3b54cc18e462d2639088e4964f31cc69e8b271692330467a468d8f7e1504a73868ca4bb00e4a9395c6a4b739c4a12982ca46b4c4c93e81fea30b193c91a5183a5da5324a3b46bf87aa1afa7c6d183230a461c7c6917ea1bf139c2504f9b885a12827b2d4b105ca008486f480584ca059412a93f2889311243f8889f27351bbe37789c089fb0514402436b84861b041a88f64835353d435b417781be19447cd407b86a21ec4360865101be09041dc81450aa65be4a45887110ea21b440088b7043a237c0bb94b5014613f4081836b00ea01ec0d452498f5618d4a56496586a22592920c24100fe1ed41a897a128fd0fe607092b907f21fc291ac0e104820d44b7c9227a72e21d43fb88a52cb603ca912c3f3001948663078292a41700ecae84a018696280242fc85f2775481eb8189e29a1334245ac834b19093886bbc95831c411c162db85b92335175e38283630b7654342eb980aa3c34acc8ca51cb9c2211e476b51c9868a0d2c62151bd8f22497261cc43d187128362dd8a0d2a1946ae23b9640a2ef1d2c194895ea2a700ccaf74257825e04b412b802b17b2579a89cd83f08ad445e38184410aad26664cc89aea20b0be4b2350df80be03a27f3d2b31fcd2c7627996c109dd09161228b1d048631aa501ca03201d431634e8da68a47148cb758be6a1271ef48229675146132e62c3858b19710916122824b162133063dc932694c310d427948a1899629821bec8a106fa1d2a5a6c76b269e51ba593ccc1169a052c5934fa98b9a09b222ec45d1f5141e63819032a0cf077ca1b505d9936327c31a8c80a09b31f463d863518e541163c887990ed93646a6b91ca978716cc5e14c558bba105a5d0cc551b220e645d05033aa5a5112287d54f117d014eb49970900a508b624a80b50a1e08b2815c727146112962528c72a00f027cbe55005a416401c20f9218941328249544fb9886a4fa2669cd1f19a60d1c6d74fab998a35c41a38d0285830b048be82f521e93e762dc931a9e7b0a24751c25500de00aa1f8c5c507e139f605a84649cf309940b2977d268a2482287c50f08cd386690a940509d51aae2c386aa9baf3ee49544dbb98da4d6c6544db984d613526d1c3072e953646b838bb49a4b1e54a284cef88ee4aca66bc33f069a335a4f8c9f11899328e24385169907141c93e4c61a44e11d48fa4c5798960c2440949619bae25846ff4c4ba08a413261dcc3b20ae41e423b9072987730ec9038479246930ee23e847b240112f608a80b50a1612f261cd0eb0511254e4a98c39040208aca584c3983c626cc1704c0998da574c65446ef8be21bba29cc1cb0a712fde3cd876c8e6f43b417a91768cbf197c39b4a7590ae29d25ebc85717ae09045624bed835a494c538941e823308bc08c8c1297af215c53a8b4097a30904b2f44638a16118a5d8c76d2aa256b25c6c47708da437a5bfc82725452db668c92931a0529d61248a7493b352244ec4b479b52148c6cf4aad8c2a5862551caa32ba62ab257bcac325e62b82579c6df1f392bbe1e783d123d129e653c8af8952f153c2a985551b212a3e15480888bff17fc49546938eb21d3432185c1218a5694343869294db446c1394a6b89d21ada1eec3dd222d296e3a585e70e512906b228c9c93cf45fc23c903293bb04b404749bf8c8628324c3d15305d2461a16dcbd705f60b6a2acca370bfa476c1dd88a08a2314440e5855891ab144485e472d8eca4ff2044d58b0111156617a902a8a230bd48a9419d8b5a067211bd5e32dfe04ec4df4089886a0a7c15582370112156439684f704ca05942e0862908361adc35c874d18c21a149998a0b092e1924243851122e6273ca2488d519b91cb627b801d0e59156604482ab046e081492b85c1003a13dc1328165130e1cb4a4886b70d72190c3ac8c610ab2277486b849723ee33441ed9666939f0f6ca6b91948e5b09940b286ff0dea18549da93fc8113110c04484e909c61cb411b8429139e04d416e96aa939f181451393d30dc24c5c8e449b98a3a14a46d1472d855602242748237040a263c3028a27249a4f4c7fe84e3139e36f4b1789be846f0aac00e8a5b09ba138c11b86ff0dea1d942e094f12b0e15342a193f1095e3c2c39686152d62279c11292248a330bec9634237803a296c302851909c608dc2a6475f85ba57048ed45198c861d7a11bc4f714b6138c24e86051ffa289c15582371b7a08a40738ce31f561ef42a189cf0a3108de52d8605003a186411b875f8ebe290211bca5b09c6590c14f8605144e55fc15586291e16138c274851b046e57048ed8a6b155a2c7412089b8846f07f416e823714d626e66558c6b18b64a844dc4a6b993e31644828c6494b739e4044421f8456087a51bd49705b9284ea95940887bb0f7457944618c821182508c2fb1d4527de21693d48ef7) (ReplayFast.packedGroup 6 0x507427784f30ee641140d2842901662c74117815b140e0aba059c3ad003606cc976933b0ace02cc176824585e60bc485940b38166005c1d689530036216c82287730a8250743d3879509e613bc0d9842909964bb499d85670886106c28d8245063a02ec50e80d91546302407984ff24be31ac4399732863b4cec28d8353075a005c39a8ce3140e44ac6049119198e0c743168d0706c2314cae98c5a8acf216c97c83ad0ee6263c0fb94a1268506ce00b8953075a216c2a0941d09e613bc97c8429141102ce00b83ad10b6254c0598353034a171cad68271036502ce4a9835310b6006c1d690450eda1c8c00b80b30e4e1504a0e87730a3628dc1228c9d18122a8c3d8856724a21b6406c8b2709fe497c63588732945159e97c83ad0ee6583497d82ae836741140d28bb11f360a22059c76d0e4e1dcc28d8a372255006e42d8953075a006c59087bd307a006c59087bd002e167442d83ad0d621abc05985910e461dc40d9851b2676257400d83ad16421abc35880b30b221c8c0d9933b0f7a216c3b8851b2c06005c1a981a50ace2c2c30e8b0f017607dc59ac60912cd2c3e0598017075a0d4c42d801b16421ac435787230b2206cc3de8771034a580c28d933b0ace2d14585cb8d034a0a7431388bd8cb212722b3c59d14ea2cbc2b388d1117a4c34587844716152c3e5878c53278231a2587cb35278230f41a28b0e966b31241a28b1a96172a7c597849d0cb2189c145932b180d25764a791c926b62c541c68b348db336f425040b3802e006c2ce8a7516422574393874f0f320eb442d8b2f0f6e1ef4b0184a1085212742b488d70166497c05d92fb092a036459386d892bb006c5908953075a1ac40d282070d5e168c3de8017223612842148bfd093912462488f7d069a0d2c585401b96d2254c1d681a50f7a1b4c38786b100361d3c51d8271127f1b4cab892570dd5006e4a987bd0da61c3c35786b110b60ef41d681a50ee21d2c32c893f2ea650ac69082cd2ac2006c4ae82ae9a430cb415780d501a61bb249fc6d3077a55c43758227044208bc49f828899974e7c9954b6996d2348466592f49a4332741a88c649a0f44a48128fa52ea2448a663d145229a11ec8144bf788365caa5a2d60d055d28163de93b527ad0d4e1918a05168a17141a94b45940a0eb45a28205055e171493b8011034a338cc08960d17ee005c24e4bf78b8a109424a86592dee1a1c99d4b45a6f62812584c687036a552a502c3ad002e41143b98fb9055e583466093872ede16242128a05009a005c5a2933b021634823c9c77327461e4c5fb4a87950e2d04584948b16dd33061d690451f720abc67187732c1a005c50283ad0ee6109482c4caf834a1ef42fd86012b59254e1d6885b12a61dcc2209058971b0bec6254b4999ae321a32dc65b2cd92c9e079944317ad254e220895290af04b4b1443cb90ae0f2a4a9d0330f7a216c1d685bd034a17ec51d90590ee1216e1d68017011212822a0c78f301910361159370877f1d6c3a78f1329a90d4e06a92768167081415780b3053209344c74029aa26081200bc0290a82005c78b414b87da49ec2c39524802f0efc00e8497029600a42ba87bf0a8206fc42d88c706a6580c1d693e501aa518c1008771111e3c4c1148bd90e461254207840d002e28ec27885a50b7a05844a98b271902455469a8d710be235ba593c7a102920c1c01e826313c320943fe81249283133492c48c78296150497b485b892e4fa21dfc3bf075a10d40a580290a820814a6787728d1b2c841c343bf8936138c26b87bf09ca052c01485750a824c7c1df826502ca580c1d68f1727ca03540699235096a0804aff82750d191e868718b8d219611c4863468d82961504a138575263e1bb45908f8d070e340c672838d19010efe0a58541077e0eb4a1343bf893611042218289077e126a280c5530aa235d21dfc01d09c610a42728443005215d42a0835d075a3c5c06a80d3040208a46db43b58ed6330493a4353805215048ea426b951e126a0a5c0290a820eb4155820481730c4c7564029805202e430c92530aea150415593f48213228411a40b980520eb42ba87bf0a82378c6928771284e55ec39192530405014646392be80530144155805101a60774024802924fa0eb42ba87bf0a824f9469287730ee2509c35592611e261c9cae086ed0172248414440b9875a150469280512c72110c4d68e9e80a300a41d685750a82523410181ad253a0eb42a08575040606ac0d6924d24ae5234014927d034a06fc9bf8089017204bc0c68a510936014475184950faa25043d08693021233441ed41099a6a16540128ab5125232cc04e8caf0a0101461d680890936136c32286430a8215d4101822b034a1efcad28051081e122c82a8a3b1a0d02e61d68089277215042ba820303561a34014927d0172559c92b924509e2175c14440b9875a02243228643277215042ba820303561a341159257005206943df80b9001e13c413584d52c4e474205cc3ad0a8215d40844051834a02e2014c5410f7e0eb495187710e462d2435880511a4a06949f287ff09ce15d498f870326f6263cab384e309b21b8493e8735258e584c1388299055e046c0df80bb03ba5c3c38d80d92e9200a40a4838716724b247e38929153e2784411855310b621a41d183a5076a0d941df9483028a052c1a94029964e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x20c19190d08107173402a80331f162074933826d103e1f2c41287e50b5a108c45c80830bea57c43d887c8966b121479145c38b865402226d6af089a12543cb980e948b131c8354961ae1e3d2c02f8061143923ae0c79659026a005c73143338d0a22820acc1590665231e0fb87728fff509c8de87fe855b110424d4233918e063c475937f001639d440e884b054e02ec050823302ca0eec1de8049146e2e3493182ad16a23a942e78ec091d7231c9bf800b168a0aac1de81f709ce063c6688bb0918f0a9c5a280bb26fe028411980492aea07dc46382ab001639d44128883161a26a420d88eb05020a1404a903900ca2cd2475c00b1cea20944418b0d00820eec1de88eb146e2ec46228c65068a2c5a475c3bb077a0d7414186e1148a25843718cf111d52ec676b8cef1dbd2d467798eb102ca2d4476942ad8f361e541568dbe971b3c0c01881651dc62d461898dc6968b4dfc0058bf7094123b647488ed25021f941498001010908ce7368b45031a08ca147d5911ed108ce147816504ca1e8c1198289054e0aac2de87030c0e155c2ec8d251e3e1254a694b45ad124abc147816504ca2d1414482a7055634943818556968b0a3c024956701292cd61de8b4508ee3b7c7998b351ed12d161de8ed71e563d7459ac41d16a12c3e38184f2851f4dec14748299052049a585cc71075a2e22551c5a3140f09c4ad24a05807656f24fdc03f02523e1c95f49ef8b824e3a4eccfa10fd6436a4eacd731ad63394662915b1ad1269e570935b1585257627490de8bc738e42f148ef9826127a379c2bb26c5187e30f86f309165d7a472c3612209238617793e2917b183c96592bc917700e447741b784aa043c45d81b7296122ee12a810f065a27bc01548a38ed25072420ca050c8d1f863c7832913b11db62f880df2f463a4c420454791ca289a22cd383104a1fb440e88870072183404f8459275a033c27a85468d87062c0bf9562882b1aac20a460b86023fc227fc5d9099716f4abe44398b6e00ccaaf425b9f5e5634811926d11465552018c03122be10e48be825b103a221c26590310cee106c03c916f09fe3f043059169083a0a148bd460b84b6207444384cb206200c48af843922fa19dc20d80790cda45ba27fc41b083e19b48b444cb887245f414e911f0c1e00c48af80410b66096c41088f5104a220c1539157013645e4a578dd4813711dc93f4031813640c4018916901d710949f4403180624dfc850403181d643fc12d881d24ce5ca404d903126fa45ec41287e5294a3f048f987eb0d8e00c43d886c32c621f8204dc09b294a3f0204dc25b103a221c265843922fa01e48b78811013645a221cc43907e63f04155903109964ef204dcebf1d76026c21d917a89973afc75d8425086e45a48bd809b81361b1a21cc439055640c221cca8f22be0a7c88f84cb22f60a147e0825b104a13fc8b484390552455a21cc5d92a1a00742dd80410fda3af421c87090df227ecaf28ba9037e45e451d950889ff107c21c94d68997096c412888312463f04221820d099510e623c84ca84b710e48bd860b20625d848be80391cea096c8af8437213e428418084fe8c1710e48bd937d1cea457a27fc283229d10e62d68ebd1cea54cc7c595c702f2457c7e0802d2062428421c89ad043e0252265cdd522f1130e022818d2dfd03b6214955c81d713fc3b6827922f63afc75d88bd013645a44ea90eb151e132c8be409baa6620743e380330b5a0f442e580572cfa47cc3f5902324da03b407587b10c9e1b040a2809b120e2384a56860b00ee206c3898bc2813722ec10e809b098522f613a827922f640c4155917d053a447c3079533103a1f1c0198ebf1d76453c2b3916907a2015cb3e87eb20465f4412080e102ce520a3b6c27922f609dc7e09533103e1f2c3b646c78b5a54cc21086c68fd716b4210805722a5132e4ea841908fe132a3b6c27922f616b42b391690c5b1084ac6461d8da650722b3c5e500de2754214841689ff09dc7e044cba1d6106c4d3842522de457cc239668843f19c402f800f043e07a44044397813a49943f588f51cce033c1cb982c877f02d47d643538c1e183489e42f38b7a1c0c1df9378836720ec43483a28167216c1a983ad00360bcc05981b323650bc63a58967288e081a059c4cb05e6006c42d835312a6005cacf80b3070e127423f848505e211dc8d88fcd2dea467a178d1971f8a531c8c740b3802e0eb44a98353003602ccacf81a50e9e13fc00591971f8a159c17884f309de10a425f861d231d13fe00b835301660bcc00d83ad12a6567c29f874f03ee13fc26581a508da3b3c8d48fc905e2159c27984ef085212fc8ce861d8b96015cbe384008acf1ac435788bd12cd13fe05d964b25f62cd4a2344cb802e567c42d801b1fa2254c8db80172a6620743e3849d094211fc214902323450bce00d885b06a60bcc265919885e70bc4179431d802e1282179c01b0166132c18e82f306a640d44a991970b4e1a541d68735037e13fc31f982d0c7a15f430691230cc24644b068443085208147e2918f02364e84a9980ed23e6015c40e91530f8e4a2c20044ff86a640d486988f8863b254c00d83530996465c39a82f1063a169c14e844322463f14c1692d52a65132e17894d6863b006c179c01721e10bc600b83d883672d14b4240b3802e0eb442d89530a82) (ReplayFast.packedGroup 6 0x56fc1fe83ff221612fc2e484b904e645741888992824703bc236858f1f720494009802d0092433409480431fd216cc3068263103a2094940884b0ffa058c8ae80fd05aa18e409181bf053a44d405295ab1c82470a31cc69502d6465c2b58707193a196c64c42d5a2ba0d7c16a93310cfe44d48fe96cb0542606a0b1c125005a16cc077846d1f72004c02490cd0252098c40e92812ac20d7c998829d22690496077846d1f72163c0928bfd219a04a618386e2824b03bc2368fb90c724824005858f0b661834092801d053a44d405282a72386058c0df81f703ca07c48668809007a56ac094826322ba058440e88250d0e4a043fe921902460d7c07c82e70056029c4d9416380164b8405480a713fe04a60058162824b04942d980ef08da3ee47f4803304c62074443858f0ad6035c04b867c824b16cc077846d1f723fa40198263104a1ff431c92090b1e07dc86681bf0252049407f80fd02d647f48ae91970aba398a31cc0ef08da3ee42c7860d0d22433418687311fd222840df81fb23864c9439f8825104620843fe88e710d223d409286a7074a259431c48a181de11b47dc8691219a163c46d881d01ae025c443856b0cfb18342a284f50cfa116a398d0cd0e6219cc33a91fd22ba2284af992e1226a025c46d881d25024864497c35f252d228608b801d001607940f881fb10124d2c015473191b6208c473892f0dc70a9c8e1469197fa163e077847508da11c49008fb920e5157629f971481df03bc832847d244618a4630830b886a3752077c0ef02c23ee48fa847724462ff4870830b037e07ec8e9944f060e2782185cfb923ea11dc91180ef17fa43842d8950b0ad60c2c91483d912f50c2e2b5816129be474c183959d269a4874342933701f7137c25040ef9f7247d423b922317fa4384077856b01f648a4a6f91d3060e0f64ba540fb9f7247d423b922317fa438415380fb23a5056e0b58af481f7513c41188e7060e1cfc4bd86a708361b84a7740ef9f7247d423b922317fa43842d880ef24523d0c91181631fee15ac0fd91d3037e007418580fb02b62872185c4ed09de106c38391a905fa05ac2c741638886258207dc22f244615ac0fd91d3037e00fc07d81630166487407f965908360c1c96c41638ad6150c25387310f2e1b8c6048b1c81f712fc1179223098e483402b841f07ce21ec3e383fd25d211fcb07911081df3ee48fa8477244615ac0fd91d3037e2ff4870803f0b6202ec7a18f411e8a0c2c39f92990aba48748b681170d2212ec25c88a12772131c06c8ae716d636a490682410ac603bc20f88d102c64b6407d87d6981305ac38391a897fb07dc8c64bd78612327a450c1f1114228725e8d5b325292d2641388da8e3308cc38c420b8b66082a10fc233043d0dfe3cd837e935b08cc4d647df84661f7a577c7bf16911f863ce87e087af10b41eb4857829a215a00dc33d00350396072979a94eb2f5c2af8a7488c702d4231477b8f361dea4c4c3d315dd25360f4823313110da6125894c86cf0d9c1b444d18f3e13425e2d687170d2ec6a658f7e8c5f18bc8a8472b834a1caa4dac3bb23bd1a3e3d689b484bb16dc12e437f8d1e0dfa5c6d0550ee52d4693795be96931c94b894b4581be031c0cf880c8bdf1104a864239847208ec11e8a7e895b491c2d1827105c512962f784ad20760724856431d951e129467a8d3d063a2f1431493eb1841129667a8d3d0c52129400b8d3b049652ec6104b27a61a0ad2517c2fb27c505be12183992eb205ba4ecc24927be2c9a499c9330f721ebc6c149339a161eac68746e79692342a21bc30d241109b63b68d028223546c2818599289612ecb1981108107020c868826d21ea10dc236847721ca43bcad08fa10202436c37390f30f9311046ea46e784da43d404196f521a1174602a80350b62576c21185cd10f64354b2a859f28a6499c3308241174a049a21bc083256643421ebc4852c9109b613682ab203d09b61eb8fa1010643442dc8041086e0a7c847825f103a1f1c4438a8f0106434424d827908fe09b484390db083e56fa21bc3d71f42020c86885f521e50f5e14290f3010643442dc9225151e0aac14f82a92166407c84782dd2b8e207440f87c7110e1f2c13b908707ae436c20e955b2e1a56fca6b8aa50dce4c221ebd0b304da44fc24f84d909b62da2136c08321a211fc24290e508de550a041c083086e53f4041c083294a3e82105c475013e5d84105860d08ea49742938bc284ab576444e408381060c8c87a4167884209b2041d0f30106407c0399533103a1f1c44384350ba2436c4ec91f3211a49b2041d0f312664e04a99882310d2207494080830f92162c15390c3053a423c15590f5009602ec73290b305ba2d1406b8cc1037e09540398b51197209bc517802b242e0b5c37183d702ce18d46068ab107460d945e84b51806261141b08c5f0c6a0f5a5a2c097004248641af836105ca00c2499d3e91266109c86d49338d8e43ca45cc0ad003a010c5098961144a28723e4c275010509b602b803322a6097c49991f30d8e090440e87b125165f5a041d08704da020c80f85f501d643422fac4232e55020e843826d00663e2c40e8887010643d42e894eb21a11746212881100f24392136c5cd00aa00cc7c5881d24ce09b441287e50f8e01cc86d89d9084247cc36384012cfa174498c4083a10e)) (q (ReplayFast.packedGroup 6 0x29e2050c18d0371022e043808d0055002e05c8165001618241198e2c801702e405081651bee002c05d808b1cb656641408eb31db60ba414797972c81022e04582a9001602ec0b280b92f2e59ec7b6928d1d660bd4b20416582ca0a040b680a10116002c15489c91bf505b60b280a10c1208cc1408dc882cb05940b68165001602ec14793d925650a3e154808a82cb022c1548165081a002c049808b054e4acc167800a82cb02e40b282650512002c04583bd164240e416580bb05360aa40dc8443051e0b3e6ea92d2851f16ac14782cf0012027471e830113f50b3e2d58a04851f0eec3cf81bf075e1cd4451828f0396397c0fe8e3c851f3d8474a81fd8c1e2f0a0dcd56726d102860058035017205941de9557037202841658609046638b471a8e0d08460bdc2d494cd2e5a3a0470841b9801602e404585f501760aa4bcb92b2811702e40b28265011601cc144800d0371022e00580b903720a7c045800d05563b6c70880411f1620944418a8f041a375476b416d8c1208cc708408b81720cf4aab81b900160eec112822b01163bec6fb804104be2074412884b110607f4050820d01760a3c7ae90392b861d940b6428f81723bec17d800b077a2c84a7c8f5102c206340958e5a83fb0bec74c833d02ca3acc167831306c21604168408b867a06e4005828f081a022c17381fd031a18220fec161031a00ec05d833d044a08ac1de81fd151e0b4c52684590be23274508831a88b305941dd83bd177e3a94174831318990b4ea7c8225045602ec0fe833d07760ef45478e85149a28dc64e82d30be22efa173c28f12ba022e19e840d017206e4314800b044a08ac1de82e708b240e416580bb011607f45478dd510b22e140638a9c90b3284446a85cf88f24aca045d3690176089411586710406022c6ea4459877a2c82173c33d081a02e41de8b2107760ef481c868705ce0ec62218e9e851f0a3c05c833d077a524c1dd83bd1d0a40e2169ce4702563bca147c1b901720a3c005803b01760cf41de82d302c210340c694930dc20ec418d440d8172480a1d8c3bb044a08ac0fe9170863705947528f8b10b23942169c62902ca0ef41698ea5062629f455b8ab31532090c18d42d3867a0ef45088a9e851f0cf41de82cb2072524a0dcc0b903720b4c0058f690b620a3c77d83bb059602ec23d82af1786553c3a18f431eba49742b5839f08b10b4e16980b902ca0994144800b03720b4c16580bb07760abcaa78e211cda16ac1d8842329ad0ec66ef8dcd0b9e37aa169c2810172002c0dc82cb077602ec157954f05a638842068eff1d823bbc723820b06020ec2206c00b017206e416583bb01760abcaa782d31c4210322e7c1c924b90b4e05d8e210776570c1698f691dfe3adc470841d1eb23cca169c2810776570c1698ec11dde3a94174820b07633bdc2b5845885a70eecae1828114225902165c9e1059506e605c800b02ca06e40508609008208cc70a8e2d1c1a38c471a82af0612173433a828b249e563a0dcc00b01760eec4cb954f1c424aca0b6c1fd123502e60b68b6b02ca0eec1de80b9059638d470a80a11c1a0bdc1418e110626371c61f8c3d0722254c62840b9850606e405c800b02da0a146ef8ddb3082209444185b9124a610ca9d8dfb1bd637cc164c6192b0d06e6142816d077a0eec1418a370172002c6ff93e1104a220c4b187c91be502e6141800b02ca16e41de81b9059216f405c8edf0e06110430385d91e66107c66195f081730b245b5800b0e0616e4020825f103a499c220950d06c654b42ec82d3083e3b2c05c94f92a3e3c9c3058e4c85a705942dc83bd29ae57c4661958723950b26005816d077a0eec51b93e1104a220c0dc85b90bd254ec1de8c4519363194603940f265219441648c99162e139c66840b982ca17242ec80b9290106e64e4800a82db002c2dc804118120a0c142825f1046239c4128883103a212c0dc8b6b05a62494acc800b02ca0ec41658e351b92383470882f70cea173c0b689311c4a387471485f303f219c2169d5990716058400585e905a627262dc8041096f097c412888312490b4e00585b902ca0ef41658e351b92383470882f725c60c4c61f824717f506e60058b6b18122ae42dc804104be2074443884b24ce5664154841b02ca3adc6fd8edf083e0c4c1748f33290227242be857f1eaa0b4c08684c7096e00240dc84f508fe121422d8f469573535c1548285050616e4acc8165077a38c475b8dfb25a64f64af895e103f20c4c0b080c7157218145cf4bfb877a2fec61f920718993026154800b0b721824ae388250fca1ff45b5828505064acc0b293d908f637ec72f816b2b4e0c048b04b6b817627861198608881b0e2c206953e932715ac4b2c429094125662b584eb12ba13b2450c4c72b091cc695990b48dc7027450246918a0616fa052c361014a486233ec67d039a072c825467da3f6477232dc23d1ca918e60d5850b1e36494a15cc6510571163e1ab928314a507ee2b581fb29bd11862d18a3b0c2a1dc21ffc6872b9d0b569a892770022004c4ac41638b6654a2094c10b24d204dcae081f908c2304c0da40ef81de11b423a812320ae0c2c2c74123824a00b42d980ef08da163c7dc8049219a04a4131882311ce207442587c7024648240218fe9001e0a9c8e192b723fa15ac6ea849d083610a423f91ed00ae) (q (ReplayFast.packedGroup 6 0x5a9c7d58f8c94b33c2c5794053831e30cc0ef812f003a2f640d881af03ba078411484e52ede06340bf84e7002e01c461a857314b24d9c0294a59986606c427384db031a15cc097801d17b208a452c8ba880a71adc45f83db197254343e680532c9a009265cc6b72f6651f43a94c358d6e5ebc69a96a7272930ce00e812d025e28646098c3189ca126a617d0010fd6484a616c2472efd30ae62592b492ab31946408c9f192e2aac82e895482f70074097817b0c11309e00e808d010e1822612cd351a0635c46b786ef15a5305600e848d00ca18225c0c5bf055d2a6e54d8c64960f01b42094a9b9a3e345468b8cdb22b632d227eccb9160e13f460d834b180d13f660d8a9b19722c1c1208c3317020f0c4388801182a309c61284fd09b230b2613cc27182b30bcb988b81997230cc1c58c07182a0e641cd8b81186a216c39380b30e0e28c2613cc31092e30ac6138a9a997325746194c2790b2309a619cc1b18622a6c6198cb9137a30ba65ccc331862306c54d8cc1184e21646614c33983632e46194cc3892e30aa660cc3118362a6c6128c330dde32e61a68c06900f111c4034c6996ca60845f44c45988a2cac19f8b16988b0d2c1a28c4493ab27546404319962e327418c8c4498c3326c7f98daa98bf15d40c84c5d8b664ea412f45e78e461d44a114461a84e179c230491d99f22b3448e8d5298b70ba41818030804f009c0418c5585ea00c2013c2f7004d314e00b813492e731945558c9b162e25cc6224c51a5e20dc40cf8be6989b586c84291f32c39163e5558c9b18ca5dc4645400b8016163a230c00b08c1044600581108303002c0c046ad80161ab2199c00b0665187e005861e9893002ca1c4133801604ca61fc00b1f5922e600588b8836f002c0db47ff80161ffa4f7c00b13dd258600589608d87002c3614c21801654121dfc00b077d25fe005897e8353002c0d442f180160bc24a0c00b12810bce00582f29813002c7b24a0d801628325fdc00b21252fb60059176977f002c62a4bb780162eda12bc00b04ad2ec6005906686fb002c1be4aad80162ab25d4c00b17d9296e0058a5a937f002c4df42a580160a92286c00b0a192e7e00591be970b002c62e41e78016079a5b5c00b27452ca600592e6962b002cb614ab980162ec255bc00b175114be005852e9567002c6bd44b5801612d2550c00b2af506f600581bc943b002c50e4a9f8016517a54ec00b28e12a660058f7e94fb002ca584a798016507a087c00b021d07be00581ee8c43002c310475580161d522adc00b0ab5064600581908ec7002c3b14977801625da50cc00b143127fe00589fe94bf002c52f4a65801633fa37bc00b0ded294e0058a529417002c5054a1580162852035c00b00d501b6005806c8bbb002c2ee49678016259a4afc00b12bd1856005861492b7002c4ad471b80161c6a4a2c00b1289250e00589428a97002c2a5493d801624f249dc00b127524e60058938926f002c49b468980161a2252ac00b1e2524860058920949b002ca2d48c180162302453c00b114d20be005882e9013002c40447f980161fe23d2c00b0f491d2e005874a846b002c11a4a1180162992084c00b021107f655a892903fa290a502c2e90602427484a841d212d27ee52e83010b2927e617483012139278618090cc93970c0c041499780164dbc01091a6922b08bcb6c48e1801625fc14c48d584824fba089c11326b1228e531849e90cf002c7cb8d7a90cb088cbb64859848e193c0709227138120a6005956701d250e23d1d72b23891e7e6bf8cc9122a32123cdc23b047a2b023cacb15067e2ca2398d1c9129d1826005824d13f1170e147802a8b5306fc09a84592f5e1adc041445996aa0484640441196d24f2c668440d890a10421ddd6e517fd0ee61b082ef0b661d0c30783a310ca21a49408823052600041314377860e00f443342d385de4b12167d2692d32552a165c2cb216a0b3c21d90be859f0b2c85a82cf21820b4c7c983b9217a0eec8079761041620741bb90b90f8e204485b83bda5ae408a1ddc3b9217a0b4c7c98033059e43042d982cb216a3e2c40e882106ee1f1c47a928f299e1624041873d251242e44089305291e42da1dccdd506ef0b2c21a90b485a70b2ca5290b485975cac1658f9305a60a1485f42d3883a42dc16992b285970b2c85f8423059e4304a9994d728060b4c85b42e780164982165c2e7059e43042d883df0506110485182cb0b7a1c0c13c86072102176402a90b7083e0f849f1859f10f60d04c24431babba2072173c2cf218211dc3e490bc85a70b3c86082d3216a204485c84751f72403a169c2cf218211dc23690bd020242e2165c2cb21690b3e16790bf05a63e4ca99882511062a3c9de892321690b4e1f982ab201e2a3c85a8dd5217a11e439842cf850a170c85a82ab201e2a3c16784791baa42f2168c00b0e0627bc2ab42cf9f26535c20d841f216e1764a8687030e1a0b2e16e9640851f021c0cc423987660ee460d4233807216cc92d422b844e0dda112ca551ff906762e6882882db1b94041400b82da002a0b2caa12c29012e02a85cd0339002e025816524f6002a0dcc47d17a5012e0dc800b02ca4ef400883bb07da162414c856b0f461e54005804d00961e6c112822b0f3e07fc4e582ae83730594250416d82ca60440054165886a002a05cc2392e46) (ReplayFast.packedGroup 6 0x2a5c25e857500d924b6315857d1e6a03ac2da81ef2fde3d2445781011102258c7b1457d8c5624b47b5857d083e2c1a2bec62b125a3dac01d80eb0b6a0fec4e193351e923d5c2be8f6312c621ec3e384b5160f0a146fe457d8aa2153c2be492d8076007c075457d8ad6140c6ad43fb8c560fec21a8f1d088230947b543fb886a0fea2a4c47d2fd510ae79282d51e590fee07585af083615542a98b7f088a10ac1fd8de51e12015c1fe90d311210fee5bf842b01d616bc20d85510a9e00ec583847b03c2270c44088c907f63c9458697eb092e3cb42818d7887f7106c01d81e110fe23d443d87c701d616bc4e1847b160e2dfc22285550aa60ff41fd84b5000a15f46f6920b18de24b40df87351bea2c3424b854896ff03ac2d7841b0aaa15442a9854f186a3c6401d8b07085211ec0f089c31e6221ec43f8f450f8e23d41fd857d125a3d7c2818b7f161930d66128c350886379261ad533083620743e3951d08523c22619c42508563c62618c8cf03c130962148b07083603ac01d862b184a007c79a4c258b6a270c01d847b03c221ec44087c7119254747928ba92fd63cb25d4c5510a9e140c2b58d7896ff125c6bc4b0d8aaa358a583c41b01d600ec99a862b1eae078443d87c7160e10a47944b078836547425a8f53088a37c2579ce8f2ffe3c3254fce6f04fe379254dcf190842379253bc5530a9e4cd4bfc8d58945315442a784732fc107be23781ef2fc9242ebf786731152242c6f749558852131c206401f883a007c467d2d12a3918ae31586e3951e3752315ca8f055603ac51493bd05520a7c3158e1b0072233a315c29f0552003431586e312aa073c71183092f6d18ae7158f3f08de18aa514c2a9151e0aac07593bd093600342428a291c563be416d8f151e5a25ac40e87c7096a37d4ba5841d14b30a147af4a29801a0aa414f86e312aa073c70d8e1f06125d2c20e841f1c5e0a146e549559dd2385c761847928351b8e4aa8ee91c2e3a2c2da84790dc525562a8854f0e8214d44668827061225ac9f08e1a923b209c466462b8072233c48e8f3f1d2e18ac77c48cf9d1e3c34774862b8c56233a48ec96310f6590444383092fca3bc23bfc5510a9e005c9dc8d9e87e71074a8e40eb81d63dcc1f9877e8e0312647db856f14bd0fce48e8f4d07e638044aa8f210e023ce425a89df96fe2242380c3f31c021c040758f732f7a121400c901d0bea3dba4aac70101d64ef47b947cfafbe03fc3e7491d8e0203ac7b9891d277a3c8248ec46f2fca2dfc44e43f3923a0fcc71b491d81d60aac7b943f381d63dcc380891d12aa3d341f98f210b7201942aa8551013e11bc22a889d0502209cbf98ee52bf6020a4aac91d01d63dcc380893daf7a121405880b518be126248ed7d31e7203ac7b983f31e421074a8e87c710f62c323bfc2ab1c6d1c060758a8f1ee518ae95297fe87c300ec0f0c5b12b6103ae0758f2103c20f8440e87c7110e10fc7a684b51e721214315841b093518ae0758f2128760f8225ac5550aa6015c20f83fc887f11b4bf343e1ab260782075c1e1006616cc1f08e37254e4df47b785550f8e408c0758f3887c30f8421d8f6e87c307842aa9533103a1f1c443902308ae3ce44088f4c83df221c43d95b683c33804be98e0103c238dc0f78f2108f65d8440e8825110e220cbf283e11e9a106c20e8f3913ee0efe05883be83df078471b80390b6610fc7b781ef1e9a204479c839504ee3a1a1cac5cb0aaa154c02e825f2bea100a0f7c1e11c6e078e2aa84572fee22720f0c1e1294a3c820f0c1e31e9a02b40f084771ece277c95781111e0a020c7ad944f103a22a4bef41e183c63d3405689f71e720a9c14e8f051d42078430780410b6615542a983e527c631bc43d839525021f1c90c800507f9078e2aa85510c1a11b422994ed113907862aa8553083a3dbc13f8e8700ba174c20194ed1121064601c932082b31e5c1bf8336829b01fc46a93e702e1046632880df0c5618c42a7948520fa4e1401788d1261a217499582b9296639c402a94e10fd25f443bf4071951e0a5c157405385be55041704029849a05342b584e500e2014c7dc962b03220fb4a528199067a08141c5858b29fa604426d84e7002e00a44aa97bb03c101c6029807102320d54add81510ad612d4613411980e209342b5805303fe08a41aa815100a6309cadd4071849a136c2b981910ad6014c273807103fe2ea46688159046200341ed40719862093426d84e50ae60644207856b00a6007406a80d3144a01c408c8a29184d046606a81ef03c60e9c58a811880e30a9c02980d301aa00740a68a250ad609341008a2917b25db40384513a5f6164497d870115410786bd981e0872333c46328c590722327a25ac2a71451103e49e84b5091e126a0f0c91d1a9506462b580532d6e0a9cc14414d8ad6139426d824d029a08a42468b06829b139426d840d0ae6014c00b824d03c208d40c8806d040205342458a990a260e9c54f41e180a6089c12684e50ae6136c00b81af03622a7c0328199067a10340ac84e5001e49ec00688bf06aa136c272800f24f60cf4273801703de29dc4ea8149153651f46788c9d0dde326a0acc4e509ce3092029c4e509b6139c126801d031e04bcbb78c33045206c45ec893d00a643ac0ef81b1035e07740f080170ae6103424d848b081e2acc0ac8a59117e)))) (q (q (ReplayFast.packedGroup 6 0x38bc6e597f1103a1f1c45490231c3e109493d83ed001e161c20b9295098e389a150d37f003d058e7dc801e81ef035c0be8189126d01462aa85532fa9007e00f81630c5603ac07b803508720c14218805108663d2423582a0886718ac07585510a9e268c0df81f51e021d041848535123a4f82218c16301ee007c01a8439060a18ac0758f6306c23cfc4d181f51df24c94184881d2e96221c454841f08610a8607585b5257e2204464887b110e18ac2a8854f00a214c47a487412ffe3c041508e9c860b058c07b801f006a03ac1828433096e221c454843188625fbc21c862b01d612f40288f5712aa3d24bff829d1d3912f63158f631e9e0d844aa8f3e8867058c07b801f006a03ac2da862b10f64afc1f3841b083e10c42198f6306c219b479f4433803e03dc01a862b01d60144235866d1e9110c631580eb1e5a014479a43058c5603ac72c80511cc103de0b181ef0c5603ac2a8854f1c363c7478a873d060a3c3407b881d118a14d40df89a311b6392a07bc1ef1c3603ac3158f1d02c63c541828f0d0e7a15442a784310a6a06fc4d18e4b01ee2d24488443181d618ac78e81631e2a0c1478681ef1c36007c46688cb104e243c07b89a303ea5fd207bc0eb0f8e18ac78e81631e2a0c14786873d003e15542a8854f1c9603dc78484851b12361c5778d8c81ef15542a98057080615fc1868930803f00740b181ef0c5603ac2a8854f003e386c78e8f151bca1cf41828f0d142606fc07b8535115a392a182c4712fb503de2a8854f037e07740f485351012231444388a906ea5fbc07b8f10850f018402f894c803f12f40b1862b01d60a1c7b18df5003e396402083611e7e268c0fa87731df21cfc5eb401f8c56058c7b180eb007e0d8479f80ad13ee3cb400f8f5f04fe39ec4968b4911210a1e25e862b01d6161401f80511bfa18ac075803f00a20c147b5827f1d06010c2da82871dc210c479a892d12d22242218c445003a058c2a8854f2cae10c403284332486025426d8d9e860b010c075803f00a20074315801f1e6a110c032809502c2060c0cb8193126e3b840158305121603e47ab851f082615f22c2c4bd0c5603ac02080511cc237f410fd369031a087a2bec46b1e9112f60b18041087101462da8050896f107c25a92d1132910e607585b503de18ac7198e2b00a311dc02897ea885737d423b8dfc86eb02b40558af282c70dd40b18bfd1c9603ac2a8842b103a221c45492951e22044478697ff053a3a3a215c8db01d50dd60b18bfd02c612dcad084bd02020dd46e7841f1c9d0dd6215856b01d615441ba8439083e2f446f84439820203ac2a88bd1087112f60b195a1096e15ac0758551097a15f46f68e53083e3c942c28bd11e7516162a9854f098e366a2bec42b06c112f6ad084b70836534c3158e611bfa107c2118f351ed612342ec9673143a18ac07585512a5617cc5e88f56896f56842b5862b01d6154c2a7842b266a12dc21c8429020234ec6ac8a77098e11b47ab44b781d610ac99a856b096e12f40888e56897b26541ba84bd10f515263e384b4896f10ac2b584b6897b1f1c25a8df0896f18ac075854f003e353c6b6844102463daa21cc56b0c563ca479a837506c23c92215c035007e373a1fdc961142622e4014848909310e0621f88932c45058e0f78e1b02c638140f7862b1c6600fc07583611c4615442b5837517a2389a1bac5510a9e140c6cf4361887e224cb40416383de18ac71981631c4e15ac1b08e230c1a11b421f889d110e209c478837486c3140cada836082c701040f7862b1c6603acbf7816306120c0c70b869f1c250d860f78e170aa2153c281869129b238248fb8e0b0702383c34483610ade33ca1bac1ef0c5638cc07592cf1c2e1a7c0fc8e13098610e46e541ef86ea03ac0f7803b0b5e12da1bac4bd10be28a40f783fb01d610acbb7857d1cb21cf42a488cd1192232c41388f7121e25acacb8585059638fc1ba8e428afb03ac0f78a2910be0fec25e842b152e0c342be4a9783de03ac2a488ad923a236a215c5550a365dbc16a8e5329fa0fb4a26927b11b63d142c58ded0026207499b87c72046131c21544bd90be28a41fd80eb097a3cecbf788b3104e5dbc46d8e52897b217c1fd80eb102222b42a994fd289a011c7a984bd1be122b6448888d104e22bcbf788db2ede395a42fca291e1a07bc075885f08fa3c544568f110a062a5cb8a8eaa952f03ac0f78a291e1a217c4568f1108fa3c5454b882311ce140c2a885850c6a368254bd38305ee536475548adafde5fdc459485f807216bc54b8f112fde22cc456883f0fde209c47a938312d60bdc7748d0305363a3cc168e6710be39c254bcba91e2a1cf4bf588cd1192232c41388f7121e25acacb85851dd23a3c1ba8eaa9453078c0f7492d8aaa154cb41489988ea11ec786457d8aaa4e0c40e87c7110e115c79f8811087652947968f5f204637d225ed26d1e511156ac48de483df18ac0f78f1d07f6154c2a7857d1e6a20447a484551ec615ac6cd8047098e3d5a22ac09f0c5603ac2aa855108e612f422a8e611132013445792792fde162c6e1457d8c5615f47b581ef1e3a03ac2aa937f1cc20c34a528dfd204657d413044bd813e15542a884bc8afb18ac0f7843b1e3912f623997dd145107be07585b507f618ac2be8f35125a3d5c20981ef1e91104e26384850826) (ReplayFast.packedGroup 6 0x2a3c78e86b708fa1cd429b4305893a0b4e050802302c60a8c15085550aa2125c00b8a8f1e3a0b4c6ca8d670c6a365a150ce4b0aaa0a8424b8d630aaa15441828bdf17c62a3c78e847d0c6a3c5429d8be4860b007c2aa81cb0392031c78a8ee915ba1da454786d515bd0a8600f854f05422f540e581c91e2a537c77442a1803e153c1508bf5151e3c7423e86351e2a2fe43b48ee9060e2e52150c01f0a9e072c0e480c71e2a3ba45768769151e1b5457841ff854602842a9854f03fe0a845f98d77018e2baa150c5550aa6125c5ee8d65018e2b6a0ffc2a302c615542a8855303fe0a8424b853d1b1d0a862a885530a9e36c429f8d771b6a2a3c36a8db283ff0a8c0b180231e2a0a8410285550aa6125c1278a8f1aca26340ff42a3804602842a885530a9e0a8c6ab8d591a6e2b3c0638bcb05a714f40d882c9849e07fa151c2a3014234d456680c717910b162a78d4e8547153c1518d4f0aa214f46a642a382c602842aa854f1e2a0a8c1628d47090a3c342398d3a858b058c78a8023014215542a8824f03fe06c46a284851a7211cc78642a382c63c5401180a1003e15542a882a3002e093c0ff82290362351469c862f08fa3c72151c1631e12008cb1580a1003e15542a8854f1ab6351c511868303625adc0ff8223058a17042de82a2858b39ac32c8591092a36e4279850912cd0a8628d8205071602843c485530a9e35dc23e8db315d65e3c6914191b022007a04fc4732fc9008e05080230322027c2aa85510a9e35146a3853d1a662f1c0638aca813f007c04f82a1090a0b1425e8f1c858b226469a41918142008c00f809f05420b2478e85b31e2a11f408d86950aaa083c3be9761041620744128f0d11961214aae8109143e33dc6118d491cde3ba41e49207053621c445d85cd18ea3a3c428834d2a8a0644162830e859300e400f809f05423c5415fc2bf0cda3c3215fc4732fca22743f793232ff5008e050809f0046007c150842d1bca54cc6194023803e0a8440e8887057e3c3424282d311524a04a908e8f00460c1473382c91e390c1600f835f2b863aac17782c505863ba42588769282e3c42011c01f0542207444382bf1e1a5484747809d186610b46f285ad104a1fb49408821005e3c540118f1d08fa183c90c8c5d072e39c41af873529d23ba2011c485003e1704bde94f12282008c9b2874d0eb250cc34284d315590b4e2aa85510a9e32446478aa918fe031c5c78a8f0a7a3c7423e8f14854310941f8409f803e027c9bd8f08821315442a781cf0e8614da04fc01f02120a842de82d31122209cbb08f1d013e3c3430c94f12b0e1d343b38759034a229cb4e98031306121c50542d3925a014454f42a182120a84151c3051e390a8615081091e32547404f84531e19027e00f888b112e224441385550aa2027cbf297ff08b611cc74785791e2a0a8caea8ee905a63aaa229c619003e17042a994f12b0e1d343b387591e2a069477481cf0942126c00b84870ab62f2a150c10905420c1678c951d1122209c2d395c6857f155422b82a1951e3c72084d37b003d02d6a8e80511bf1028600f80b51c0a02849bd8e1a8143042471980a108ee38ac4c98e1f060a372c01a84b5083e22443f392db021238cc05084771c5615ac00f82a11c5e110458742a1803e02840848e3308ee38ac4c98e1f060a372c25a888d115e15ac2d880b51c0a0a8471382bf09de52a44198e0f020b19fc08284b0857f154c37082be860b02840848e3308ee38ac2368e2308860c12050c4530142372a229c01f016a114c88b8e2f021238cc34a95db0ba221ec70387c7110e12d421f8e1f01da388a050c0b501423812229c0b51c0a154c2a78d6d1ad2136c6294109803e170405a8e050aaa153c22994330d0a13242a487650e9a1d9c3ac84b71c561d2c0d2846b0cb2388c31d8d8908c615d40844549816a381400f9433098e387c2a7911729fe38bc26c84dd083a353a25bc453096e02d4702801f2866131c70f85510a9e1cd43b2877f1c56130c2988dcb0a92231225bc0b51c0a007ca1984c929ce155428f85091ac61d64243874a88a7007c2e080b51c0a15542a885531c4e12dc4d4887b0f8e221c45484a90c3612ac2c0857f0cde383c003845304b25244ae184031c46600c35d86ff0e4e177470f44b7803e170425b8e23097a147c3a687670eb2260c0d2848705e1147e00f85c129e112f6396801e896f007c235872d1c5510c630c89ef25fd02d600f80b51c5e07be2209078816b02d470f81630872386a05ac0b51b9610a40f78e2b003e10c4c088e1a8863108c21840b583de38ac00f855302d2386c05a852110f622a4bef8e27098e35a205ac01f02d2386c21485550a9e11ac71189f7090a02c405a8c5f1b1110c62aa8d351a8211ac2428e22854315ac00f86851326387c20e951d1116225c3968e33087e388c7dd85031bce00842a184c90eb629e20f7c01f02c6386c01f81ef1b96264c70f84311c661d941508e2f0873107421942a18b821114b9082a08867233caa644318b620d847118305083611141f388cf1c5d0c1600f85510a9e15aca698d9f0912141c28289ff09e6121c4b342a18aae4bfc30b87f883df07bc4c98e1e83df058c70d854f083e12d43e3887b0ad655346a784411c5d058e00f80eb886a604200fc5550aa203ac0f7801f02c60a84702843b294a)) (q (ReplayFast.packedGroup 6 0x146c0df80230142007c34a87890f06154c2a7853f025205946bb8d7d1b0210140ab8f49268e16ac4e141578142008c01d85550aa616c40f089c310f6482c0c88f24825314fcc02841b0a3606fc07280a1004600ec2aa8553090a140c09485b108f6078443d87c7241600141fe8e4f2fc63ca2094c0e50046007c34a87890f061df42a78e611e6a10cc6d286651b51039601180a101ca04a40ff846f08f63d240ab8a8f0931055e09480e503fe078c00f80a1004611bc23d8f490eca12bc2a68157054607e40d285c11cd257a4205844c843328540978c1283ff04a41824157b01204a6094815703fe039401180a1003e11bc23d81e31e9214ec7858dc083ff04a401480a109b607fa0f1c023014211bc23c8f3e82cb008c050846f08f62a3c7a4412981ca008c050812908de11e42b58f3e825304a40f180e5003e04d4b47868302ca4cf20f1c53d026905969dc84d90d6d04a62a88d6a81cb05940f183ab01ca04a424b81570236007c10782190436154c11380170d6e136469b8b57029a2b52113c16503c60eac072813502af154c26d8d68825303942aa8553025204d426d8d848253007c072820702ae04a401183df0aaa154c00b80290d6e136427188eb222e2d846a18c8d28e62b6c2ca807f05d23762103d2730052559a0abc1572d7e1ada0abc017026a139c272841481cb15542a78d8902ca078c1d582070252007c2a8854f090e122424280e502ae539ca548cd482af081c08d801f0d2a1e1c10782190efa153c66494a925521424285896714320cf46bf8f3716b10396244848702ca078c1d5801f01ca539c284850b0236007c34a820f0efa153c4b38a191afe2e945ac40e5890a121c0b281e30756081c08d801f0d2a083c3be854f301203940ab84d50da235fc5d280fb16b1055e0b281e30756153c51a811b040e0c4401183df003e1a54107877d044e08840a98157105e04ec5ac9117174a35fc26e87071a7613ec2ca42078aa6153c6bb41e3803e186415085c102ca081c342933d29ce078c284850b034a156c24396e10c765c840088a1910b608da103c01f0c32081c150c5c10eb2191a103c01f02ca0a842438207054618642e0851f0ece1d340d2855a854318642e089830c8d081e30c801f0b82604c00e87bf0e9a081c3a541658ad60c941508489090e059408d8a19059e12f415f42cf803e1a542a8820f0efa153c6bc8b59199214145d289671afd0afe00f82a1090a566c0948023014211ec79a8f571d7204144558889096a24b46fe82771d050a862b5980482cb007cacd816505420404a5442a18aaa154c6c24165803e0a840b242a38aa6153c6cd42a18836566c24282a082cb0afc00f959b090a52a42a9854f092e366a094c01f0aa6153c12c88330d0e570c15181652b3604a400882bf059e121424b94a91b350b3e64184650c8216241ff872e857f534c00f959b0aa2154c2a78489090a52a46ab8d590a0e15c429e89b30269059600f88332b860a8c2a88553059e00440b2830f29920f5c15f8d56861f0e5c00f4165803e20ccae182cf00221a1c187933d0dba05941ca980502cb007c41986872b860b3c008830f267a046c10c877d0a9e125c26f84dd151e2dc41d58b5902ca340a1d5c023014211ec23c8f62861f15442a9854f29920f5c242849707e10a8e187801f00460f7c15195c30d0e20cc167800f002201141d586d308a61aec39387bd174e1884243846488a7007c2e085bd1ed6108c6fe43ab88361a1ca4894450d5617048b18a42859f570c3439269059e552c1d5895d0d6d0c3e20d801f00460a8c050847b061d0fc6a548db087af007c2aa85510aa6153c2348d931b1e1364a23430f803e570c419830f072f0e5c00880b1161249a21cbc687021620cc99e93110dba05741cb84870912256c11a857303161bfc279439789320e5623292550c410c3e2aa8551299214046b382bf890a52a2151c8332b36264c20d82a1a95225620f1c6852ac9064600297e8813f0284011803b083a30c2011c09f0046106c0c8409f8046106c050801f05463c540f18f190b7a09e473782bf1e1a11cc04f889d112a1fbc444892d1e121764303861f00720a8474783d71e390afe78a82bf061e0aa478e430f861e09e473785d91e1245d4496430f803e16f420d957c857f007c20d81a51dd20c3c78e847d057d0c3e2de8619086253c437e8a3f0e9a229a15fc1092fee23320f1c2bf1e3a02840f188232ec1078e46488af03c63c3415f8f1d05463c5401180a1072e37941878f090b96169c23e85550aa600e47c58395103a209473787c70fda562420194071c950c3e15f830e872f17a420d801f00e61084784955d08263c44bef8e4b11d60a220f1c0a1057e078c78e42bf85463c54011841b01420e5c6f2802f08420afc78443d7abca5fea1cbc0a100460e5c78480390b5a0e54bfe43978836007c032947927fa1d643a68bbf099a1d2a187c2a31e2a028400f8f1d08fa0424774839707ae0c3c3a8875d0bb90e5e05082a11e390c3e00f8e3907ad0b4e24280650e010a8eace80228543078c78641ff8aa2154c5f88501018e2ba2011c16305462a3c78e80a102c6008c15182a105a607fc18285510a9e367c6d2853f28690c162a78d6c83ff058c0ff82a3060a101478480a100460a840df8f1509ba007c2a8854f0886110405a888d1192) (q (ReplayFast.packedGroup 6 0x400f85510a9e048c01582811bd2058c4c98df51352220446485310e6a398a015c001000a00ac6ee80951d9900ae09180650b5600ac0ab8825110626a40b1c0011bd2264c6fa8005085611ac59a8dec82af00149f095fb05d20bec6e78dd925be3782015c001000a055c015821f1c9d00ae032800102ae001422180b512ae0c0440e88a92fbe3ca40008005003a010c09180650b56007c06b81bf1d1203e407e802b2b0a3abc0319215053a0a9c4d74157800a0256221815680cb048c00080051e6237e42148065008616e49b48095003a02d472e8161032e00ac76e80f91435048e0008005003e058c0b48f0908860194028812326d2065c44e8e4b1d92209c4ab8f1882c70004002801f1bd202846f24157816a042600e8051085a010c0844129815a27da091c005003a01440218375021328949708029182a1262050c5c5084a4a3a04dd669112610fa028c42d1ee1000e3ef89ad25c20a1ca394001803e000c34291eb000100fe00f8685000a15ac0fd94d30e9e1d6c27581a502110006028800500020aac0b18156800300fc0b1809b1e1a04a4448888b104e225c00097e6813700140288165007e10742d881231e8a5f9c44e8895104e2224050892d1cfe09ecafd8edc807f000c028803f013605960b2841d083e37e20b2c1631535026e00f868523d500fe002801f0006014420d81631426059401f809b02af055c78e409b800a007c50986392c9654c430c8f230a120a8424489670e9627fc268403f8006058c01f800502223c5450981bf003a0a7415382811d1e3ba41dc8eab022e26640318e8c807f001400f8003142605942238051083a16c401f829d054e0a0474d8efd1dba183cc2092d50135000e028841b02c6000c002801f1e22107420f8f531be2027c13f8f571cee24b44458897087e3cec0b28a1281cb110c1fd40518006058c0288f1101ca3cec1c081c5800a0aac7ab40e58006058c0288f11000a03946f8844305560fec15382811eae3d3c77a8ed508ee28ba072c00302c6014478880410b721a6425a405182c65cac0e28de500a2224441381e12b263c72000c005003e15542a8860d08e2116c78a800103f62ff47748e4b060e039413141098cb204220f0c2ab000907160028443016a010c00f868501ae07142ba80292e1e3a7cb5c8808838b110c162416592a6445a05ac0a7015230fa01fc0051e8a04447af4003800a000ca83801e8007000c05a803f1c9502d600180ff2fbe22ac44481650836110422180b482cb24b4737812904fe027c13e8de51e3a3b240b585b3143504a64968e6f0aaa3c6481182771bc903962d985ad1e3a3c64547809e807f000c25183f7000a2ff401f8105115622244968e6f08aa007c2aa855300ae0144936840308363c642e484ca807f0014024811b003e15442a9854f1d5620cc08595c324d252a401f94c9005236c201fc0052bd6001400f95071c95000e001887b110a1f1c45488272fbe0282001c01f0aaa15442a9803f2fbe12ac25480090006001c07c85810af615fc33783e70806106c20e841f1116225c22d80e523d637e2072c0052c723974729809f07f639847228e58807f22cc4558827111200fc050c3f3125a02841428e5d2b1239fa050c4b51b9e02846fc841d0169028600f85bd08821c0c04f88eb292237f46ee8dd900820ba4ba0403f9156222449684b5003e10e401f8df91ba616f422087030bb6181a01fc03f087222ac444892d1166209c0508e7f04f63b742dc95fa8143110c496800504fe027c74183611c8a39cc1fd81e2813f0b4400f4005813e15ac0024023868a0712002c1290142008c01d801f0aa2153c0ff8479000a03940e58533118a232445488812fbe249429083e30836059449e8f310e0610c20b2c1291e6a104c7ab40e582520394011801f0d2a393c214955d127a083c71d8e611b9e174427f8e5c800b028401184790252039400f8165000a397422087030862398449281e110f50016050802308f215542a885530a9e072c29988c5119a23243e387ef110254ec2bb8403000a50320ffc0e5004639640ff820f1e5a10e452c420f8886027c2b98129003e12140329627259a5afc52f8a55300e1c9435941ff9bea039472c80230b72083c0ff95fb1db1083e0728e590252008c40e87c7115212d4bef8f2d12aa3d3a0ffd53305063d7a0f1c4b5125a37d413f8e7a83c31f1c25a892d1b9e09fc71d4165804616ac050803b083a233c1f24129814204a40f181652fca221c43d89a90045059609481e301ca008c05085510a9e3cfc72981cb0a66232444089a8825315ac04fc5510a9e367c18280a1013e031c2a78ae0813f04a42a78a950142008c2a7812917aa11ec2aa8be10aa62fcc04f80e500760f3c05f84a102ca106c54784050a0639847ab8f350f9e10cc02b8f6b088a37f2084c4c90e95027e09480e50142008c01d87890aa6153c250849d08362a3c1d58d7717aa35f4681840503fe078444088c9041e39647278109013d083e050878903960724796809f813e4ac20ffc0e5014239840e58f628253039400f86950f0e1544107821b0efa154c2a78129040a0e2c0ff83ab1af235dcb5b8b5915ae340c1e488750fee235469d84dd1afe424470141ff81ca04a41548204825304a40c8ca8f094104a609484a082af10747b541298aa2153c6cf98050836) (ReplayFast.packedGroup 6 0x161c93d800f082e131c18f847f07020974823881127060c6c8e7425d884e4fa4023976f07da161c93d800f082e131c18f847f0b4a1cfc12e901724e2204486e425db046109c9f480472ede0fb42c3927b001e105c263923f2712207444380130b161694408825d00f200f46ea906a84bb1cfc83081c906ee0d7c1ca921b0ad609743fd80fd072d09760b084f30dc209741cbc2e522d50e56314851b08fa1dccb53403d807a0c1ca974381861a0c2485d41ffa0e2405c7c088110e7a0c34bf890611046183447381ff0d4e17c4639437586ea11c423e881120c10dd683584751022486a1b3cb1f0c6a2c8a1b0d66f25790ca62d9925c864b11cc92e430f886a0c3ca528fd2861f10ec8dc927b2a32011c009858b2a6646bc99b881d097e131c3e3926d23490c1618790a5060a0c8c8584305864a0c3c85283051f724032182d0af060a0c3c85294a51f2254cc21a881d110e01e485482d5008e42aa192c30f08764292187c30517ee3752169c42d05a50c168568305201a0c3c2e790a4861f0c948588305201a42b4187820b215220448539761103a1f1c21d90af294a0ef47c84325a77a0c3e187843521490c3e20d8305201a4d84856430585563ee485290b119de42b2178c7590e950b3e00e85870b22281a162d45714e50afe0d5953c854712945e942a18ad6129a032c01d00c90a1e3a7875b0e9509f60a2824100fe0fe213dd3db257109b625c921525d906be02781af0269098650c813284b325cc63b42538ce251ca11bca8f055d01860c6805f00c22e7a113c76300c9087e4618a5314da0a2210ec0a7000e263a10dd2ab1ae5083e4ea8391029107fe2d988db0e7a18da0f9c74b0e5229e207bc04901ee55d20f1c8230b021f420f0c0332e85071626a848d122906ae18089ca83270124085808f2bbd05ae09083990595055686590cf08fa4042087c48b2de5001614d87670d0e0ea417287693076027c0b5875d0ea209640aa81b5021e512c1d8819301ae2fb4313832f0db600141444193891e265a0aac7670d0e0ea417280210ed260ecae18155054e05ac80d875d0ea20e2c12c8355032656ec0d588bf2315064e4ae8355088627fc0c982851812122445f8d3509fa35bc6b8826d15a506d62ba8252835f28644ff804e8357119c8fb858905e105ae1d48e8482ab1a1c1d482e5002649aa050caff15f20d3457a409f875a028405980a1013e01a434382e106520b9494b801702aa2c72050c687013e0b8417281550356570c034824d1366219400b835503c24854afc409fa85606bc04f80a106aa20cc0b540a1836a01a404f835d05ae1a1c25d80a106524bbc00b833d28561e9c53a828b038a13f45708da5291634620e2d2f30ad223449868c1b1a364cac56141b5813e01a41ae8329064e005c58e409f835e50ac04f85bd01661a1c12c824d02d6042c0da812f015e1f644178067051105ae14e8a46813f01a4a48409581be2762034c85b075a01a439381a5002e05ac4ae80b280d3025403481c5013e02cc6718c27225d071637a80950166093403482af0f7a05fc4bf96f70bce1d2a034c095034a1abc35887bd038a07dc0ee91bd12a602cc06989dd143229440348460838b071413b809503c1071604a81c503c3069462080b2838b02543de9301034a010c05980d3049a50142708a251d0a5ddc42b85c2812b09d40d28017012a1d3c0b5c6f714c6127204ac6af0d62005c04a849c8003000432f416980020d9a0b2c00129c1058e000881482af000410e412380021f5a08ac0010f15041600088de81af1d743a8874a81431574b389296813f07cc3b4962a81371e841838148812b1ef44a983ad003a005c8de84610942101c3ff40858fb21bb2032c7bd076900fe0978608806b0544304402b83ea231a00fd1b505ee4522004c0912a29001e0be81890e3100162de8a550b4500060038001085e13fc00f400180020014003937d1e12007c38184410b7a002479681fb17fa15ac88b8eed1c9e13cc01f830702c204ac79440098002001c00f87030b7a00243788f28801300040038441013e3cd4002937d1e1211dc00f87030b7a26a443d88a9020a524475740078002001400f80070012541c78440098002001c04a8f30800f035c0508065005601cc2148993000e3d7c7a98009006a04547a24035800a00ac76e860b1cba012401a8073003e56a41b08eb508a6552c4ae94908013001c01580a100ca264c7af80730852045469a846b1e89001e21480d7014201940158073022a108c01a85550aa2154c04d8923133e21ec442887d110e22a43f387cb095612a400480070b0215fc042845b20a60d3c7684115aaba0a2204dcf3b0136071206bc065005601cc08a40a180ca00ac03980a101ae3c4408ac9a50511035e0508f19005616b40328ec901ae392c08a810b1d560ba408288b104c104560508e4b00ca3b24002811505f64b7477441158142392c00280491e3200ac032807304c2207444383751e79035e180816b2bf90196015801f01ae1c1c0508f19085223ac72580651e225f7cbe288b281430014050801e81af007c2aa85530e0e10a44c988eb012a3d7c72e80d71ea6131c4508d8509e20454246854a81af00ac01a80052fbe22bc44089a91c8a11ac7b58b351e8902562fa802a80cb10a4002801f098e228427584f10026008401480d68057))))) (q (q (q (ReplayFast.packedGroup 6 0xa2408c82710036087c3e1801f09f24bac097929f26b6340a00fc2a9009a1adc2e3829b067a01140248015002208fc0b0812f0a9a22fc61d849d03e61214197845d07ba30bc00f8eea847f04d49bb88bf093a12240f983310769087e0ec82a902320cf4022801b009a012400781fd034604d49bb824f03be0e9c45f821f090a252a10fc8bf067a004400793730cc62d2c24b80e92dc225bc87b8a1083471adc19e8045009a0124007816109ca136c61c81a304865ecc2b58c2f187507f635b833d09f25ebc27284db18721f3469f41d985360aa41c5801b067a01140268049001e1cd41d483ad026a034427284db187207640fe8d3e83b30e2c08d81a3047e090c6b0821f047a0f2443a880f03b24d740638aba848715ac331423f83460e2c2b58663176a198c66c8c17168a2afa0d1c51b0cc6068c67c421f97160d345e741a398ee0d346a940d18236068c06885611931068e0d180d12df6087c12187b3047e336a121d35b1771087e29597311771068e68184151ae10466668801b867a0114007811900360a24139821f03461f042f1421f801e011414482730d9e1644b69804900221ef4a0e82f101ae29b439394228347003c08c833d008a006c14482730b0e164c35d86bd144e087c1c58243075e10940df8a750b3a5cc40d14243874e107210fc00f008a0a2413985930d7a161c2c886472da6012400882af28464ec41c282290db1006e30284a10df21c2430085fb0232013402480150022139c15681f3003505662938d6a803704d4216801b153a08c208cc11904f217ec3008605067a4854a0284ed0e1217a4369804d0092046c00a8011055a15ac0f98135003624fc54e838b04622b4c2178243048e0c94903834b16b50466369833d008a0134024811b001e0a2413281190e1e0a8427184e709b2056410f8649026a101400d9813170a15ac243843304620abc499842f0716090c569961f2f1105660078045067a0a8427184d918721b4c08c870f051209c4132804d009200b400980110f3220142b586d3067a1c3c9fe97490e22136427384e30d2a046c09a8405037e0564499842f048610cc157838b15a64f24bc480df10da4c3415c82b51b06321c5ad83610e8d10ce14d931c84872cec5608d0519ea090406f81450299056624d85750ad61e6419e8231091229e4929815925de4a6c09e82430cc6305c67e8abf1a0218d43d58f2e848713f4121834b08662d3c5a987b90c6a3cbc5404433956a4bf452142438866090c5898367148510ce5528aaf0e662ac2121c24301be053463d904d0f723cba150c6d3067a04643878695008a0a241388265009a012400a80130022003c4ae84a1151e1374ac282a1100a087c3888405086610e4977854314f222fa21cc0490022508c1c584fd14ea10e4423930d11b221b447e843f16da158c69580f51a4d10feb9893a51b4910e653a84392e62369415c865101be3e1431a8af088732db421c9467158a5e7c693443995925e7c69744339266257453a84a10da60cf4684842f0ad2234498684330db229e497796a7231510ce06c822f056a0b34433828b046d0a864ae8a75093a19243cc8a63090e0a8445f8d09126615a4468930d085e247c5608a8306962a9a217cc0318320d2c5824119867a011414487c1094213749e88a8f12ba29d43de86ff0f221e343d3804d0092004409a81bf02324cf491c84b90b325274a11838b03465cc462d8c9883470e2c5b68c5b231636ec5ff8b0b034631aa08cc135094204649bb82a1095e07b411b84892a9e2524a914119826a06fc2508429151e0994b17843316da10bc36c8989117e03649268d091a1e342c5608c192f020e2c08c442f891216fc1da832d085d10ce09a84a1151e29d421984890b7e0ed4157832d07165cc41e48d0910de23ec21c8775069646b221ccc5b1b76329c8348caa88671b6445f924d1a1212049f64431847a091c545442f98b63192216c94f0e621e52215caff06962f02212c12f075d10764ae8134882b0d3464044138f8228ca203c797188e2acc19b41f3890e07ca202c13500d24cba00fcc5b003d100e3698b3087ff067ca3543fd8c82189429743f985960c04b8f43f786061b94b4642f18e9a0bc21f9c20526a62f4a18fc18f063d0fc6302861c87cf04d4a0c830487af04d4b088304879f0da44a88bbc877b1e3c3cb879d293624ea17fc2ff05fa020a1dac94d055e0ec60ef81eb04690eae1a68c9a872f46cc9898386872b2c841ae830487035a7c09a82ca86eb031ca6d4325990e318c9038c02861f0c340d5830e863f042ca4a431b976e29f2184c70b0f850b7e16f8a3905c509763a5837912750956907922f08423fe20a5c42727d2052c2b58427094107fe40891d683cf0c1c18480828297109c9de84272ede052c0f3982303fe095491985b720de43a40e58811064a487a12ac427008d07fe0a581e7084e011c916414b884e131c0a541e7884e513412e9823084e4fa4023843b063e11fc1f6858724f6003c20b84c706361334b39976f247e2044246848b03ce0dd40ff8255243a3fd486e89db243627aca9941ff86ea41b40ff8a4483cf15ac3b181e684ab115c44e882704aa236c873425d884e0fb42c3927b001e105c263831f08fe10ec02393e93046097418dd23120e23feca998811103a5774910425d884e4fa4023976f07da) (ReplayFast.packedGroup 6 0x247c07197691086211c38a871308ea245c45288170dd10cce7738c99069a369a0a9c6b7068600a40b0815319323574862862920be41ec7c480570b4e10d482d88130b3d054e1a1802902c232fc0a9823795562b941a68ac282a71adc12484fd02a61cfc39e856511ba21dcbc48d1d0d3a31920a9c35320be41ec7c480570b4e054c29487430b3e4f2482d843519f1054e02b902720ee52140fc958d209e0e441af88ec807f021c1a1803f09be054a01fc219007e04bc12681510bca00740378bd9124108660438236807f04b4097801d00de00fc20c417b810e0d0c20d821902a70a24875815302f5086620d976f010e0d0c20d812d005200742ca84eb19a2375c10c417b825a04bc00e806f2f7200fe609803e810f00a4049801d010e29444d8817a80cf04b40978029003a019c049808711de05ea11bc3430511019e03383328433086424f406786860a244ee817f049a2a3c1d6823704ae019c0358793288e4eca1a1c441066700a42504329a92607647979538864b50144c542ff880a511a178c39307fd0bae1cf845085cf11d419442b186ae0fc2147c14f051d047608e82b0854b1e5c152424585fe0912167c85b013d078602081e0836f06dc19542c38faa28f2116d1c1289108a6114822c8003198400042b186aa2a8a156cc5b2a6d05be1a5816e854b1e3c4a042a18f7a49d211fc645137d08ae2868a10843f08bc199421380921b0a0c4c189176107f616f83bd298900c6041803105d6009a0f9c2a905b906be07a89ed11fa02ec98693fb055d068e2918bee82b32f4c0ac8d7283034f1c078821301ba036c019837329860a44161945481532f4c09a80a8824b21244ff40aba61e5e22054c4590609029e242849919063edc2b8856f00da297a052d3f716ea0d34591405194260a141558051294a4b84055804305025d248d491b7232e449c0928e7517a62074410928111ea0a9cad1918880a3014420d80b525c10146a5285ad25c202ac05380a900a226b40498181060a05e440e92812e5646448919331054e0d7c5d0917e80a309dca5292e124562a3c02880ab012e0a0415380b903465c94892972b0b5a46448cc9103231e173402e81af103a4a043e39267121a029499884012e520ac41b283b6835f05e4aba8304834716b45e994d72a2e46448919199226654fc1af8293106a4a041cf881d13890466402941c8227037c12387b92f12481c43685e9261a1c7c144401b8ca21fc43fb930d120e006c15c40d196ce0d2c64d4071acee4fdc58f834d16e5006e13282890bd219aa00ac01b002a04bc5b4402d8ca2037c4f680f30fee241c4f1866b0f6234c200ac015003e09e419e813502324efc9ab86d72b81005600f8279003601140268049002a0aa414d83a9026a334419e802d0022003c90a822b133a01c420d843d035e13ac07486b7091215ac11893cd17a65ebc8028b2d06a6056462e40718022003c0d780e900e2139469f8489046101c619e84f71c31005600f827900360cf40268049002a01c409a80d102260a7c14b8c4b0b7e19049d88489037609b4a648cd1277e56944d9878f0b7a094483a4113855e08dc0d193f12a5a0b3c08940d180e2007c13c801b067a012406893bf059e1e3c3cb879d0dae0b9c3ed931683470abc11b950c81a317a4a4981d901a20a2c15782372a1a4fc4a96811281a303440d1823b200507660ec9679182232720eccc0f17fe0d0c60f41a381be034480180c727ba32ec63683431a5903461e0928719ae27c2038c01f04f2006c19e8049002a2f4c09a81d90f36034469f823700e2180c14595a519661b9ca4987b926564c3443683c9073252fc64e40d197a6006c00f8279026a1e6c0ec85e9067a01140268015001e106c1b1903301a2068c90a95a5277e10f42dd93950a825eba0d1ccb3240e1b9a068c41b04f203443c790d91f550346a96903312ea1c9c45387da803f006c19e8045009a00540078289023209c400f81a301a207cc09784e509b607f469f8c390f7e15ac01282a1284254fa0f9c1a3003613e2068c1a3003613e40d1801f02320cf402282890036013402480150026003c097815103e651d410f854d0dc60abc0688297293a12b419785c70eb62e1415284a0843f07cc0d1801f0036128417880d1825e54fc06841f38036068c0ec92eb003e0cf4250812f22e615141b4804505120994026804908362a3c11b828b0b7e07cc3b98975185507ce35b91bd0ac61b6446880d9164d07666148c19069a300a0d1c01f047e04bc0d181f30a8a07620f9c33d0036046400f823f034607cc0228289043e2a3c24e82ad054a0bc626f9142855b012400894230b32511cae0854127950a960248237151e013400a8013001e0a5ca4e832f095a137c2e398190eb6121c977421f834612820f9c151008a0a24138804d0092004c008800f23f21adc3e181d928ea1284547823703e622fc2e3976314ae450a0ecc04d009212845478a67046d068e08c823f02a204bc00f833d008a0a24138801b009a0124009800f09ca094426d8c39054a068c35b829f1e16076488a821f055a4c5c01242ad8d6e51ecbd9875283b30cf448d9121004a32745c581d915490a960268049002a1efc15082af126a16fc11842a18dc61a4c5c6423f80362da210fc2a5170107ce547850f046d076606389fc803f07641c5833d008a)) (q (ReplayFast.packedGroup 6 0x4f4a082c7230e42151a062d0590189040e3de8caf3079031603492f6814704d44fa830480eb1ee40828345014621ccbc48145048e0ecc06f816306ca01d2051c0df0f72497c422890311aa1f7415c94e513c618cc0ce4075820a0d2c0ab80a3116a1fcc03a40a3820a1ee440088b700ea497c3fb8873120e049cbc440758766091c06f81450696055c09180a3261a0ae444f834511aa50043ee80c500ea05a4a408831105a499414993310b064e6c3e98b51020613020b4c6c90ba61312093c3b3048e037c0a281050696055c09180a3261a0ae41a287b929ca03d44f19219107620dc434882b0746049c0e1817082af1ee43f8886d11fa5004bc494e501ea031c0d98e66820b037c3dc8651048e27049cb948b185a51fc0b9887110da18cc03f8855261a0ae42e6819d0bee518447481690ca501ee10c833d1a060ecc56982471ade13f43dc89c101be1944a45887110ea21b41458855190201ec1ad835716aa33140a18157033605bc36594612dae041415d821519c905be56984fd01be35bc10c833d1a062704436930d057201ec1ab8cc504d2099c370887312061ee40b7821b08021f1c47494e513c6169c2fb421b82de34d410c8ad31ade0cf468189c110ea229446c960b1ac6125cbce8d6c80f7320456984fd01be35bc10c833d1a062704436930d057221d4452816f1a6a28b46b8821d198a0d545aa89bd1ada01ec7638497043501ee427807a843b0864188835d04320cf45698d031ade05bc69a89bd09ca35b210dd60b1ac5086610c8b551a06086c10e887511b208ac6b68ad32f3a35ba115c16f09ca34d210ecad3048e4e946b7421b82de34d410c8b550126340c515838b012e2f4c1cc8c808433340c10c834b19010866b02816f1a6a058410c8d7106a2135c6b4836b015202ccbd7421982de138c69a416f82de35bc6b885f115a6340c64089d70ca213f20b7c3d909ce35bc5698d030f722d5403f821917a6086c19e947f1902085c0b7421b96aa08646818c81069602a210cc3d9002e35cc569807f1a063204107c34b00926152057c0af016e1252101c2031f6a3ef2101c41f0846459a0fcca8f05a107d600385ea83d3055c43141dd86a2344200dc7b901be006cbd241d390ea044c3fb9458805b08ec063802c835b4c344cd82b680c30184bf941a5831a094a0d1c6450c8608fc4208980831349a4003954a82fb166416c829882633a7ca398c21026105ee2d9923a82cb2e1c64c4153add6068a09cc5d92a1904be0859495000e04e2096c7bd00d24d7a018c2832cc1009e01383030061045612282ec81c708ac207879919450366003824d0401034ec0893bd15dd025e0038c40810f238c043404981be13f2006c09703d2001c024800d09e213bc10e8007092e20a2006c04903d2001c624800d015710a4246849a801b001c0ee81f703ea025c00687070e1a00ac0698049062a07a46248275026e0d5c7dc85c70df61c2c72481a5067a5a949d78a5b130229e4395820e801b0fd40064097800e02ac04b80d909b209d41c440d9894202ae0248e4909ba135c0038275089d025e00395ec810f3e0cab78ffe806b470c883804b1fa9001e003812f025a00d40be802916d600740e94007806a2b1c043803502fa0d541ad812d025e00a4126801d012e074c0034097867a418c9268203055e06b404b92930f25025e0d885bf035a0a642c49387117e1e7cbd78c811a06086c6b54087806a04b40978189003a304c0a94067985e48da01ac95d006900fe01282fb0b2900d6033817b043200fc04380350156045463292f300525c2c132812d025e00741a380d9182608dc27e8097191503660bf812f0052093400e8a190c1221ac0d8826f187a1dd448240ab806a00a403380872e1605fc10c8265025a04bc00e8cab18e202ac60992f30c1209bc669403580ce00d468f802900ce021c01a824b1b5100d601a817b022900d6043802900ce05ec01f80d909be07e40148067010e5c2c10c817b025a04bc00e80e3047213f468a8ac319a21b04124826f006a2f645288257182602c468888ff0cae2344082868f02ca1c4468b8cdb2d62491c7cf40d9866603640fc8cf8866734046af824b869a4bca0fcc24b1231036667d94fb15a1021e0bd8d53151e093464e817f0432019c35b812d025e007406c81531826021a0a9c029093903664ee812f0052093400e838b03f2077c4a2806b14a202c421a88bf1afe5cc4686403f81b205ec01f81158052353c64c8da71a322b8426f9600807f036401f817b25e6038e5618c651a3a33e4124869d09be4c2c68a40d980ce347c03380291b5200fc97940878c1221ac1378a36807f019c01f80868157325455880971819021e64f8daf069a347a01fc21919a2019c014803f197e021c64e8d1d07365cc2043c01d025a04bc13780351826021c688826509fa2b0c04bd6172971021e1a68c8b046e0994a5c88d1261a4e2c27e403f803a04b40978cd1043209bc01a8c1304ca05ec0338029293e00fc64e8c79192231ac605970b09be195c9c583b319424c3442286c110da045439d9788807f00a4199949f00ce021c0bd803f0432099466889dd04de095c00e8a51012e04b40978035182602c40a980d90d6e357426f80e31b3234a461b938b07361ebc05540e3ae160d3450b8c1d1a26348c36080e30c62349a071c3530cae) (q (ReplayFast.packedGroup 6 0x11e402f40c9a36609ac1ed91b3090a0a1402f80c9128e11e4948919e819346cc15483db2366186454784a1077e119c65e8285090a121c00e8073053e445409681a5019104b60d19813058e3faa064c205094a2a445da8bcf09062df2030c3db1f8a465c24d97c70191017e1559035053e448c154917f151e017c7e2813f103a20943e387ed025a0184099919680c307bc8cd82ab206a0aa48bf8a8f053e448c09f88250fda04b4030882311ce375424d84a1232a0f6c24384890aea15ccba387a51572464a09fc96b2bae466c0f7919680c3017c7e282ab151e01840f791972a6620743e381339baa126c1ed80c988fe1214811918e80c30aa48bf82ab206a0c140e48307053e448c04e8a8f23361c1446d80c91046239c6ea9195040a1d045cb8b8b17121bbc353405f855245fc1559035053e448c547828504ee465caeb881d104a212c3fe87ed025a017c18280612336404c8c9899911ca4512030c2a922fe0aac81a829f151e0a148cb91232bae20943f6812d00be0c140e488cb0b821cb48ca83db094218641df94f10abe119c39a84f50a69017e0228061031a5fcc1ed922b00be128430c84670aea32f4099412d807257946ea9194824716b4362857f0d51047e1b38b5481432904050834f0855046606f89e5185a06b443640f584764f3a078d1a10411036632780d881c73e5417a8fb281bb46cc15140db8ca203663d8866a81a3110421d8fc50e06132c1b185930b2e17540fc82f31fa2030e6778fcc817f0fac7e540bd87525082019cc99017a33ac0618d9f006602fc0628069009234645708247071a4e94436885d28da0ac466640c3817e1ef40198069018a02f46758ae11a32091c024812d0a7e1c941c5876b274a0ac43028c99158e21c466697bf10aa0cfcb6b8d9a817f25745b28c991a322b8405e8ceb1b524a84524804900f626ec439890310da217443a87f70e2e1ee4123863501ea188c7c286a10d36192c3268181103202fc41f829106e60dbc10882f9264d00ce5f48ae1009202f46758cdd0366326468c939110ea203c4388855033e2b8412381d102422d940198ccd067e5b5c2708d9a80674e44436885d193221d4407819f048e07440908b65023e1fdc524936305760dc41b6871d0f72536c9e480f101b60374148803328a902f664c804915c234643dc80bd02c20d2c1e5886d261a13f4995828b178a21d440780c317d204d4090830505960ea46d482eb1b3e3e7c1ab8be9009234643dc816119320d2c1e58875101e36a41758d9f026a048416592ed3039030e0248ae11a321ee405e816119320d2c1e5886d261a13f4995828b10e6240ca158da901ea01ea05ec95d16c901f6939828e8093346c024817315c6326c19f80d1199d012605e8dab01b221d446c81c3009201f45f58c9b0732067205ec07d17d6326c1cc80bd29ba369205ec4e7009301f45f58ae316ce01246d581630232326c0b48dac80932d9c0248d9d00fa2fac4278c9a8093038c0b780490e6a01f463086b7026a3714041404982de36ac06c8871100221b43da80e316ce0ecc571807d17d608ec5278dad02c62b1c64d81351b8a0e64b938049070235441d48ced033e5b9c09180c7017a030c09f81410f8a21ec47883e30c7a10d4867416f81c601f40b78dad028604665b3807d17d60d5c64d81351b8a333c1cc811905960ea4676416f96ce01f45f58ae3193605a60ed807a82c701f40a140e389c2038a09dc52b00f5038e6d580d910ea23643da80e309b63692071d4b915c5036603e865b17d501f606c8b67005236945718d1b048e038c6d687af00fa146c2b288dd10ee04ec27e978913ca0e2c0b1413b95c6346c12380e31b5a1ebc06c8b670052369403e851b0aca235c92f8007049a0a54024945881b3326c68d80d91aa22b8c03f80e3041e36b2071c0d9002e03146d28d1b1b560eac97940d981b22d9c12680070052369409d8dad1a365cc41c580e319da50ac14e936a8277346c06c8b67027613a46d5413b95c603645b380291b4a092403e851b0f5a159446e887710f2326a06ccae301b2369400b8dad1a36326c09d8dab09ae529c6ce413b81b2138c6d240d99a36326c1a592f280fb346c57180291b4a0924003824d0f7601ec03e8da10a3a159446e887701b236b457187bb2f120e6c64d40d995c6264467680e32f1101f603d80291b4a001c12681b1040201f46d680d9277101f61c5807c81c70e3464d40d980f603640d881bb17d633b410a821b1b4a067468d40d980f604ec06c8da504a213943df84db0936122407140d982de2fac0b480d882df2b8c12480c70a56346c0b7856511ae497ca0084fc84372b8c0cf821512561eec68d4215871e346a0e1c96d1b490676571802917d606740d9c0c700f50676571816f279213f20b9c3ab1b5505be3dd87b51b4a139c6d5416987165cc468d4143826a37141824119833e0d2c11e839902860af43d483c70eee1de443082f081a3034419e8a4f02a2501427e826504ee09e406f84e71b4a1eec08c8dad02de2fac9dd839d290e326c436886f0d6a4c3447d87810caa05a415a416f800e4cfa0b4c52d0b1a1d2491e869b11790466273940504e21b4c00e81190c3a13a445141639a36007419e8b2f0052025c6d280730895055ebc684fc824f005ca2b40c5824e2b1c062412780d2007482c8105075a) (ReplayFast.packedGroup 6 0x1c9c3a887110f2e0964383813505960a34628826904de5b34595428d966e04845d5426f857609c419a42578e4a1c9c388806904ae440466d8d1704d24bc43798cb482d734646cf8ceb19ba2fa4a3692f1199a0aec9b1813502d62d92134c2f128da2f9a12bc96d11ba21dc468930d00d21eecb9892f304ae05f212dc7b300f509661c683991755095e19e8a8d067e2e6c36993bf16f20994bcf8bae82fb2e440be8c58833b035c0ce41b1847606c2088c111090105b63c6816c849b2a3c2eb422b958e08aa00ec3ad0039034614180d08057216c0154213800e084a113c85b25f1087e110821e844b2a3c336420f8842096a0a6c241029907ce3a685e683c70a7421941c5858a476a0cec755044d05b63cc840682a708bc0e241198b664e0c0f193ac811b25441b48119079d01f6547801f8322093411293f12a1a3c2c78385750ad62b1c03e8b4b02da067415581f3003e0aa4b32868a80fb2b1c2ba802900fa0934135822519a205440a986190912083c4d9808d002a4d120a9c323044a2b1c0148219049a0aac15493171e0e1d4c1818152849b0c8c2b58ac70556017c03092b282a7089464e86e50c5200a46328049262e10c40a9422583221f0412b8f0b049a2b1c209822509ce1f04154825884cf0aa456387c109ce09e47fe841304b3156412c42578dfe1bd430a981284a72a24051424d8df22a720fbd2b3232d05b664e8ac709222a24038876d02ee2c420adc1f70939025653a89f518d2584427e85630f76235cb9892f3012a497c17e81c902b61f720aac16d060901de39b824d00ee11ec17a8154849b40bc17a901882931dcc49a87bf0ee21c8c0a4846700224fe4a1080212ac24bec00b8ba1209209343b993f920922f4c6398511059505263b998110291093600b9421049a31cc3b995c3126a049c9c68986829301eca10801717420522126cbd318e60e4c6704119848e2a5207dc6510231027e04f82a701f60b3c14e91152a161a1c171815d0fc22b1c12691bd2d96264c26a424d84ea0a9c04f80fb059e542c3f0868705c6436414e87270dee1d2c3df82a709e652f492540fb8e4e0a741c1409f813e03ec26d950b2ac209d4ab68dd08497584488082ca81f7027ca859561081203ec2504169974205a207dc4df1ba103be1779094813f01a400b809f01f60d7204fcac7013e102204bcaa7155e17c4077401d803a025a046c01d011904b600e812c811700740454105803a0412113c01d044d091600e912c847f00745a64225803a089211cc01d058508de00e89f284570074349421d803a517210dc01d0a29085600e823e84230074609420f803a2ca2106c01d18cd082600e855a840b00744244203803a3a9a100c01d0bf107e600e86cc83ef007453141f5803a19620eec01d147504e6186919a8257362c0ee8b5e822326e45a340a7821a01140fa8314808301047ea80a706463f82053c12b1ef6029c7ee847d0c5201047ea83f326f63f8c3b995cc814f01041858fd4808304ac02080e503ee20944418f7b014e08347ee40a78256010407281f7104e3dec01d83df0ad604e47f086770222106c0538024827301040728ac71baa3f0c396841b08523f8c1fb8fd681ef003407b412b9f723f545fb8fb91faa0aac7f08dd519de3f72020c441008210ec7ea4041808207bc7f1812b1ef61c347e1830327c2209444189630f923f72095c2ab1fc207bc7f180410e1a37547e18fdd060646aa020c1f908763f5402081ef1fc60c0c9f08825110604ac2ec81390c0e3f84ad796811fb104ae21d8fd503de3f8c18193e1103a499c0958fd72e5209e47d1412b83de04ac7f140a7814e3f62095c31108763f54020952d060632741a4812b1f6219d410083131fc23e8c2ed85ee84030a346ea8fdc82571af497682cb02563f6a0fcc2831f8507de2d695332b8e3dea04bc0970165076e101915d22b210847d94169826a05a20e9c1ef0511074653484f28387311459e8cb5068231920ddc1f700a106e623a807a820311f403d40e581ca462456391e3020206e40e94101a09603948c481c31f72470c56391e300f611dc8ee810103765caa0e1c0e523122b1c8f180ef00f50446442889d07c2106c89c40e583a2076c0dc91c303860b2c23d847701de412c8ee811101ca47643058fde83b7076c8f141d18372470c0e185a1059506e60dc832323c506e67dc84351baa47740e182cb209619f410281b88387070c0e881db8dc6477419181db2385070e15591e303f2070c67791dc83f32ff40e841dba56633bc23c91e30556412a0e8d04b03a2478a0e9c9c9238507464e481c3a6fe470a0ddc41b07f60092097c04d025d06c6063943c82fb08f42cd4125848e037c0be40a1818e0282046c08d024906b67f79211084618420d2c59304e21af20d1cac70511067656382a923b506061fc82fb060e0c120bec1d32f1105ee3b592830ee505ce187830482df16dc0bd4169a8320b2a0b1cb83077505661d4902a82a75c0c3334141881a22fa09fce390e1d04ce0a98158825b05f4a9a82e481930d5c38d4061a3660f6c06480610836126c2428a4b025a4812030d1b3151e46cc1ed8619093611fc242806125fe12843df8487003a28344538727055204fc4a98ba080c30324030813308f240dc81e8f792bee39d209fc9e7230d04ce81d919f23623f344ef9022825b)))) (q (q (ReplayFast.packedGroup 6 0x3f340618fd10322157c1ef8735002e03447bc806112c622044648539060a03b60b58134807700ec7e680c30dc63f4201dc03b01a3030c1558fd08077030c7e8829f01863f440688fcf0b563de4a9d88850fde00ec1ef851b00c23e94af282a90081030e06180ed1f9211b495940ed87be03b478f8629173a01ea076c3df1f8a03b44e48f7881db3f14182817501863f140768fd32b3a25ea076cfc501a201ec2368fc901da07ec2ca8da3008105d614480d11fa63f1418282bf12f646ac20d8dd51f9905c60a880f5033105ae27280f5831e03d2090c2350912145a07ac4db04a200a424d84e702fe5dbc109856b00f6018407a816b00fa04820b5c56b2ede018424d81690c8a190c00a8cd10312435a0b4c56b0ae65b8c118934f2c0e1034244816881eb15acbb7821300f60184273849b04a200a435b80f5024308c4244812081eb08ac66840c780922e4427e8aab01be5e3406380f482d308a411a415b85d2076a0acca7914e2119a0a6ccd100c1040e45f807a81e3038478740c58486297455a856b17a6072c0d640c180c20862046c08d06b60234563810308360314015806901822bbc1c58b3d16aa02e419e8afb01e214945b140c18836040c0ac808d067a00ac1c594dd16c9023620d808d09ce0564015838b2e6200ca046c103011a17a437c841b018a00ac1c58afb167a0124958864903390236046856b0f7a01a438786cf1ffa08549a7408d8206106c015838b00d202340ac80c103a217a40a6851b0ec619240ad92b116dd056e20d815927da00aa0a6c191028b01a40324121802a2302081c41b018a5c8c08184d90242056c5dd814502c258440a680df16f5056e03f841b018a00ac1c5815b10ea1fdc46a87dd042e28045bb415b87864e941a58b968243040c015838b02fa040c2b5841b09b201fc015838b00d204840ad8169067a0d040b5814d027a051465b86eb04ce01920b5c0c52e46085c06f81711006497cb2e8c1882d301fc9ff880324be597403d415b80fe28041a582172859040e03f841b018a5c8c015838b011a040c0ac834b2eb24ffa0accd19011a00ac1c5815900921edc2ff807a82b301fc0248103032200ac1c580690f7a5e74468885d02b21dac03287270e4a0d5c1ad8b3f164a51b45994159832201a40ad815919b5056e28d979d11a6202c046802b0716075a046c0c5177202340d3802a811b0314046810300560e2c5e68bbd152a056c062802b071605a4429886d274a2fd20b4c0c5020601a40b4833d067e2e8c70c82790c3905a606284e117e600ac1d48bad020601a4b6b8ba30da60d6470c82792839056e57e807f06960f0c438880118d205d2081c1030941041603487bd0ed60804150410389d201a4158810303862612081c19100560e2c034851b00ca0cf4821402b80d2040c19e8ac706ae1dcc28d810529562614081815b00d20d5c5638a310e461c9c5fd835b14e600ac4c7942282b701a40818ac7020a0d5ca5587730a362fec19e81c5130904160818069158e03141ab8bfb038a040c0348ac706b628c439380c502d20d5c4b9410380d21ef408181050dc61dba07dc7b901f504065a18b4114fe2c0c4bc8b330f6e051a034c16b12ce1abc35881f502b6139c0808ac31a222cf40348cf904fa136468a40698d5e1ac40248101158607d468880691772066c28d819f0fe2227c9cd844702d6137403d96950a4a345a0cfcac3036201ea080c06902b6139c0ee8101150a0d2c38380a28203066c28d86b10d5e07d4135816b0f7a1dc41c5804909fa037c080837500f5040635886af03ea09ac0b587bd0336146c3b8838b009201a45ed970102025dc20cdc6af0d62012427e81f50c9201a4370873503f206e40cd808d00664d6c4d383170e720f149cc93931a224e6cb0585a70c1a3ebc479863e833706e40fc86af0d62012427e81f503362b0c688823b01be06cc079880d0fe2067c0d0889f19b6345c9cd853b100d06ce0cd8ac3036606e20cdc1b903f21abc358804909fa07d4034823d274e21d4436880f261a092c56c94150516139c09a89f5059607549ae800503365e9c55e424b837207e402493a710ea06cc98141b983f21abc358804903ea01a45498bb917b65c0412387b907925dc443a88a503724e6a0fcc6af0d62012427e81f503ba01a41c581f9152626845dc8bdb048e09643dc814717d201ec42c834b09ce2bea0a3c1470ac907e61c586af0d62012427e81f504d6077403483992202283c5618d1103f20acc01941f9958624d403d82571a2d07760b586af0d6201a43de8b91155631940ee838b071e31640fc81f504d6322c02487710a36092c49a807b192e095e22481b083f3230c3a589b5052e07e2125cc9913a22aac27e82b30091077663280691722077412d8c9883bb01a45c8817d80f6319402493a710ea1fdc2738b171556031cb2e858f00fe125c63b416b80d21c9c392816b17222aac62c8c6500921ee40be8875101e5c741c781d7833e075c03d416b8e4e01a40b58259220105ae03481dd011a05ac42e886d10c62364392804900664e94561975d270907760b5885d10da1c9c3a8806909ce02e4125804904b24e920b5c7250e4e1d44388806903ba05ac273813504960964165828d18a20aec38384e7026a06020eec7270ea201a412b81dd049704d412541dd80d2095c35881dd0e4a) (q (ReplayFast.packedGroup 6 0x1ec022814100a1011603d83df0296011c93d801108ce25f49b696a12e3900663df803b008a139421a84290882135c2ba849700a20a9cb7194e301ae006408140518b8e08fa022c0450076126c1ae80bd09e21efcab68ce90aea4a5c18d848d2951011624d87bf09b601143b596ed2c0e4d3c01d818504a25b8c1c582a700c649ec009877b00f6052c21d804715de065c3df80170452152c244805126da5eec12a8c9d18ca301c23e87b52792025a031c16900f501163df803b032e136c128812703de011415398110116013c031408b89160a540d440638f7e065cb718127002e031469a88bf0912152c5ae8204808b00ec26d835529c6028201dc03b00c601149ab93bf000a4d3a022c017008a018c12887bf030602fc272849b00e2136c273810309120efc0ac8a4d0115011603184e5093601c42738045014602a42438cd1015b0e1c03d40a98f7e136c272804509ce06a2051c06309ca011403884e715de01ec0518cd1070d028e27280450f7e136c273851319a20302038c4e50f7e136c27394a52ede03ac0a5927b01a6126c02289b72c0e00440ac849480c705145b4803b002e01ec0318497020a02b4038843b051101c600b807115de0e5a031c38b0286028c1eb80b9078621cc4818135060a0f9c04684fd2f1a03ca01dc063020a139424b803b002e02a421a8b2100e102a63df803b02f6018c08284e5002e04d41328027026a0e2c1ca83192c21018e037827900c501be00b806581ea04d2031c03b00c61efc3b587270e4201bc05485e505c201940138c9d0716005c63287b5019609dc15380c4819701246008125154901beaa383ec80c7604401d806912ee03b43df87512236005c06580f900c601bc2ca83e704a239e207cc03b0f7e1d4453640f3ad363272076c7bf0ea2446c00b927304e5032e01d806919a100ee01d815d02a2032c0a284f0819700ec2208435020a125c19882710152538c06b40a98f7e171c11b403b84ca0e2c3df801700760cdc002876b02da02a406584e3009213f4328825316d258841eb40cb80760cdc00280cb0f7e09c411b82790b8d032e3df80052c0e49ec009825c81531efc3b587210e460944272819904fe0474a2685c680e3511c0548387260a018201dc6d304ca005c06580ed04a602e4248807101be194448f88470fee03cc01d807a81db0344128976c81970e2c06580d1802e03b2067c0c307ca03363f5918e81971b4c00b82772b76094c0a183d7022613f2061c88510fe209c47a80c3305a54cc8db40c3aa66449a05fc93725c102c603082a2815b01cc5fb8002814f10dc86640a18eba06a204ec673041d02662de89388123572c24e405f8b96169ca9986c72ad62072012c02514ba06b44948a4303b607341dc405d995618d4654405b8dba0df4ab6405988460392028c43507be136c2b5927b008e004c54c897c80430eb4015401988ca39f400c80210162057c11a404584a205c201ed02105ea402201dc0a1151100e68cb91b70cee40f2001c003050a00da001c03b006e017c8cc8679000606fc0289035007200f418281c90396071c8bf829b22460274022914501fa0bd49c1881d104a208444387ed11ea016c8c896850bda115c961805926820174754405ba32a0b4c8c783d10fa601740614045807600dc02f9199000606fc0289035008a464c01e8305039245fc14d91230c1e072c02d892f189d016e8c99195107a4a0444d881d27060bd48a2971529b213d405f4045807600dc33c805f2332000c0df8051206a00f418281c90382071c8cb80ff0089016604e881d104a4a0444387ed2c7e115c065865704f6247a022c3d522fe0a6c891860f00723b1413b95c72206020440e85cd1036504433d805900b607a201ec03b006e19e402f9199000606fc0289035008a4654030803c808b014481a80910536448c02284c32325011602f91990c1e465c02280990cf20f54ae3881d103619fc934914481331734061409180be46640289035232e0abc13b91030b9a45fc01c80450bd604d40c4810d020e061c8a2919307fa0bbc33f924f232100f60e7917f0536448c30795c71786207439e8527250222a48cd8c4f06be029cae191930c364512001c03b006e19e404c9035054e45fc00181bb00a20c140f881e5060e202412280f91d11000e153917f053a448c02f91990cf2465c8ca87430772451413b91030b9a00f409480ad231e000c182830706ee5aa40bc835f232620744f494f28007042c0488002807b45fc8cc91950e8646441c383d3007a4a2441a9339060a23e41af866f2b86209c3af89c4813300ec01b80bb2b42465403080d1053645fc01d805f23321d0c01c8679232e571c0668825104620843f6886911ea033c4e680990cc251fc1d283a1060e1464177835f060a570c8a240d181765684030803900be4664bc39122818709dc88140bf8186464203cc30d060900eea52803780763f1401b83231fa100de01d8fc5006e3ee47bc403780763f141f79761104a1fb405f8fa500763f14026830500f23f3423e803680f300ec7e29761103a221c1f5843500f23f2a05fc03b1f8a0a6c020829d1ef20344026830503920b9c7e481751f9a0b5405f41758a3611f41f940d180760fbc7e2407985aa01e47e440c388ea401a01bc1cb006e39c201dc0c31fa21b8c01d80c300fa3f4201dc03b1fa6) (ReplayFast.packedGroup 6 0x18e626800080bb332cbce405194ea2a1c97981008037006c279404586020b2a01dc1ab00f246ea017c01709c61ada016c01709ce1ada012c1810001008e18082e92135008616e80008037005c35b400198ca00040248aab0046008400d89c109c64fda000c8750fee2aac00080210036005c0128b99191206c402240258042006c4398903009200040128bd3249200b2012c049155644ec03d40238036005c0118c9d004a139c5914025804a008c64e8001155600bc57a913b16a900be273801a804b008c64e895d163d008e00080211556006c00b8023195a2e5c24b93bb192621d43fb81b1190d008e010801b002e008c2728b2280470094011402d892e2e3a012c02109ca006a011c6e10036005c0008aab15ea44ec2d440018042006c24b801b0052005c0008b23004a3252000cc8b005a32743d78023037e008420d8aab048e0ecc070804913a65dc4bc4863510ea21b443987f7114a240c95c93b72c16036401780570fc654442e587e90f8e1004360800106d500b600d84e30041008e00d80290042005c0118c93192a31fc31a84e31556324c123812b272e19446024023803600a400b802316460096644801b002e32b401080251555008e1c58022804b46142718c9c8047006c01084e315560124011885900f5008e5558c9d003600a412393f709f25ab40788745017632f458d40218036008464e8049002e00942738023181900960108c9d0092006c00b8aab004a00ec5558c0322762dda012c021193a012400d802909fa008e5558023003500863708aab0092006c00b80211aaa49042f88b2300522e640128163005a3222012c01b002e00840248aab1aaa17c412392071819008602487b915560084bc488731206055c63b40218dc22aac02482470036005c1ce8021171600a45a5904d2d2e3002010c39d0dc22aac024801b002e49042f880210052058c06d8901122e136c5c996d1124d00865558049004a2c0200dcaab1932092402484fd0ca2006c64f8fa700f5006e02484fd0ca2319464c82490042327458c973718ee024c00d8b91003a0cf44de401b8042327458c804909fa194464c82492e6e31dc4e88c650f6e0144b98838f18b2006c0e781468037024c06f87b7185a0cf400d40519932069c632402198ca3264015802107162e449a4813b1931011eab39472808b125c64a403b98ca1ee486f80df0ca20114011803b209a4c5402e8c848077319412080472f1e31e4639838b1f4e00ac6aa4023808a090406f8651002e01f46328023008e31f401d8c72808f235495d9652804731943dc8017008a1b8406f8651209a01fc46a802328fe25c43f8925f067a0994986887309b24cacbc4838b008e25d4621950f127d011e31a8075194901165898b550ca23194046824700fa2c8c08f803b808a5e3a012c4a1002e01f43288c9d0f6200ec334890910ee31944f296f92f12009427c80a5008b0e2c0d7403b823e05dc82640258862091c0148a7a8033123c32e40178ad61efc00b8019005600ec3b989350ee250843918721008a0a0c06886b90d561714023950b013e55a4140956100a209442728149037a0092028c03b00321efc3b8804700561dcc39086b90b8a034400b8045126a509c55080bb067a01ec04d87a1193a37144fa84fd0f62037c6168c64808f006401d877300561efc3b887210d721714a1081f3055e02dc0814045803200eca1087bf0ee21dcc00b804509b6011caf192ad03e5011e3df804509b6006401d9421002e011c3b887210ee600ac35c81f3055e171405b911301b9011e3df804509b6006401d9421284e24d43b9802b002e542ca838aa12ac201ec954868c808b011401d8071002e011ca858019126a509c3df8aa1015a50843b9802b2ac21042023c045007613943df80190ee21c8ca1091bd055e126c12888e12816053c0c18c39015d01160228019007624d401584f100f6125c21a8396808b00640158b6880771efc02280190c8600ec2338011138e022424d8489111e4ef4563802b002e15d41df82610162011c27895bb19a1011e022803b00320894563802b09b62824590403b8c8a0064044849b007607d402293bd158e00ac3df8017008e1e5c031849500a208bc3fa8285067201bc278824d06420434a858b21016101be0b589b680c71c9c3a687970032022424d803b04062b1c0158017091a102c031857509e21ab40b58115193a01ec0638c7680c70064044849b0076080c20585e5158e00ac9df84f080a3011c3a686450032022424d803b03ea080c3df8239092a088c13887bf04ca1c9c3a68019011200ac00b806f01124ef45638629162a04546328c9d0f6a0ca415580b0808f191400c8089093600ec0fa8203277a190c563802b0f7e005c3b7809922361774106849501ce0aac0d1936919a202c201dc045003202249de8ac700561efc00b85930e4254b45c686810d0e01bc55b804709e2282401d4047845600ee563802b055600ec058818103b2524ca9c8c650eda3272022c0190112126c322872508be011424396d503e901163df80190056117c044872501324ef43228643158e005c3a5820d14aa082436f85e122860aac01d8045003200ac668404580c254fc8c0403b958e053418e4019855200ec13a801900d21efc00b803b024e2bbc27184d900d25e64b76870d0e46581c15382810016))) (q (ReplayFast.packedGroup 6 0x6ac03c97d88063007c00181e100563e7412f881f0f96208c473881d083610a400e9199233640d48c781f70232048c1e8862d0b961a5c510401d9046239c41287e5003a4334abc91ec8057106c00180371fda3fa41fb84291fc9007e00081ab003e0c1401d830d02722724820401d9d22020c0aa812280334acc6ea8086802b0c3462a4003888651340014009a03243b4040908a8007001c004800100e6065c1428015054e02d40198003060a0c1cb9581092301005600f82852e92479412f8825110600240cb8019005a1282004d4a5008e3a7c14082850012005414e82a71e965c3c0fe8024802b007cba491e504be2094441801b0031002613b922b1d3e0a040048043053a0a9c7a5840305be0092004c01f050a5d2413b922b1d3e0a0403991e504be2094441801900d238e401586eb19be00c425084d90012007400a4031885a00c2015c01f2e92479412f882511060064034932f1c72207c3e586e124563a7c110822f043e59cc015984b064a558403d823108ce15aca644019a3ca007c00080730356006400ac015000500ce17d8044806301cc9598002805f27e48a5402b800201cca17801d00060c148a582f52862451a00ec001140a2ce200cc00100e606ac01d83e9000500566ea903e801b0034165401180220c1c5d9401181de0b2a006c2f521f1001e006856b000d003e246849e801b25940064007801a2594006842900ca001c2ba8573002e003403786b700fa000410384f12c4e133c26684c70e96126c0558485129a0ec41bf968f055e476c13a805b06b9003600c813526fe0064ab3898f001a0eb40088e6304ea0a0c1d381df037e003c154937705360a9c000811b00fe0054085929728d24a6c1ab94a9064e50fc27883b1092e03a200ac84d000200540438d90802b3e7419e8001002a30ec02590fd05ee059c8874015867a000400a94d7003a0bdc88e9785205900567ce94d701124822008c00d074e077c0f583ad0032003c1549377054e046c00881d30d2a07bc35b8e392b8601ac4c786f504e61bb400a804d006e01842ca805680234dfc008401d82de097a008c00d074e06fc00c800f05524ddc14d82a700023e74426801100c200fc00e95c10cde478401792b30056466481a869d24b500be959912280574acc8cc86a32069007603092b30559004600c8015031204dc08381c3059a2da2007c44302610036000800d0056476c0859639001a000401591db0216006408d801d001e09e40458011131e062400a8031005e54b427892150bf900be00091db00fa09e4017807106be09b4145851b0ad63e6409e805126ea00ca01fd19b208201d423d91ba806309e427b4011801a000401591db0216006400e807d001e09e4045802f05b600440189183022100c6085807d04f200bc0088019006224fc277402f855e0b7c1de95708023093c14e81e30b325992007c00d000200ac8ed8289034a04bc085801900fa171c008868b2d76003c1574011801a000401591db025e01f42e38289034a042c04782af0312003e0078011025a09ca015c00d0032000408d869503de0bfc09a898f2ace02cc35b8e3900fa1bd49b481d304e600ac042832d025e064c00a803f055e00dc02b80612d0a07b41fe402b82361bb406a8015009a0abca1180370b2a5274ac08056801b006413a808b001a398c4758707005e0b3c227400d811609d400c800d002e00ac1138ce706b900369bf808b001a0a0c140808d158e0abc145833d009213f42b58af701f6017468c408d958e0cf40008613055e0a2c02484fd011a33c4831824f02ca017457b408d809208b43d190492d8a1cf468f80fb15cd022e00c8134803b007409a401f8322005c00f408982ce535c8f8407f835a290c30987cd0cc62ad414d873d046624a202bd7490072535c0b3918e807f00fc80a809080330064046818f09ed006613c808d0426006414d818f0316025c00384e909ca2a3c20d818d02c2015c0448103093a1224460801500fe024c03097ac8113063404680970426006414d818f0316001c93984e5151e106c0bf81610116153404c8735011102662a680150a8a1d5c931821c81132134044808b2d09015e0b0818f031a025c046841b0426006414d8a8f031629ac39a876901261d4426f94332e922134003927309ca127400a8945043612248b988bf1fce535c02b4019831e062c0468097000e13940c6817f02c209e400c8a8f055e106c000809901360ff462b830305f65b1204cc41b000200dc01c809f07fa315c04c409f8002026e16d8773258100660468097000e49cc547818f03160abc27484df09ca106c0bf8a6b288e1aaca1988e104e6026c0c4837b12920cbcb6e848900320a1c1e6801522e6273a04dca8f293a4f2c2a294268133535c0664097886a0232049c84d00c20222048c15b0b29023607a84a081171274048852e81135d2401b8089019e244c8cb405784be454c410805711ea44c49aa91ee8113030c01b407fa08246ec33b919a80eb5c4419d40718532502cb7b894306c501be27384d900de138c3e08017040e10f420b8cb1027d01be037856b09c601d42ba810f00e2294a03ac00d026901c600b8135040e418c65e8839082d01be09a8207049e077cb5f848d0191004e21a801324f5018e0d5817280274dfc00986e1086a03ac1f6843b0b16018c17183570825) (q (ReplayFast.packedGroup 5 0x586c04182f720fe402c02596a110220c2c84c820b213500160028fb900121a1c002916500d250a2004c009003209d45638001000a10ec001831f03ce0b2c501804101ca479c186910900960c2c2109635239a082c0ff4009853600645638005063e002c1aa8185032a5b6c9418235001e005c01483af06be004c24680030052005c0b0843b00120c2c090813300cd0026014801700020c34185812102660022009d6a52dba0b8c2c59498801f0064005835506b6001421a80050032003c9768161063e0a6c56380010876000cba2878f0f3a257c1af83a9074e1534c0e83dd00ce0c34004400f830a5b6c0ca82352506109c152806d09d6003c18483a9091a12ca007ca5f09261d2a005c019000a09d4007800b06ba004c21a8327000a13c4a5496bd022e4a5cb8a967f0ef60e9c18581b50242126a009c14b0009002e002800300161364271810f0025003e00c80050536003c5308ac7000a0c7c00583572c0e460c00d83a700a5006e56383af07ba0d7c04a800880330004002812f00c5003e1858005803200140078007050609d400080032e56006c1839083219a012c7ca401b800600d2007c00700320a0c00080050006106c942801d00361a1c0ca8355005a003c195401b803200140008283000e0074383841b0035007600181e7238e01640204019800e001401081ef000600040198037060a0c1c8bf80e5084653da002c00700320014731801f003a5caa00fc2a700560064a2081ef003a001453584290006074c000801f00621adc00181e10dc2504c2e595c5018100c600181e1003251040f7974904be2074443804f0d0e406c996856b0ada1b8424e806b036e504c23f84890b9641448f7845723d100ae00c800303a6013c343901b000a3754250849b059215cc2ba83af00d60de40db8a6505ae084200fc9e10071007600c81ef0d0e406c000841b003a007c00181d2803f26ac87585e52ce613340a982350aea128200ec00313f5006615380190836007200cc019003b5cac00f4019803a007c1418ac70032108c9598dd5187500660018018803f0074000801f0506029c015804b04ea443418690828057007400080a7000607845638f9d04be2074933801f04ea00ac186905b221a01547d4831125da47fc14d83d501fe504489b402b800209d4053800303c22b1c7ce825f103a007c53780832106499c02a85cd1f520c4497690c905361afc844401f80063e541868fec803b00745fb801e803b007c547801f08823e7400181e10076098c00f841b005600c4214801d1f3a098c40f87cb104a1f9440e87c72332466c81a918f2e0a11d41e8805f013a4b92018c0310077) (ReplayFast.packedGroup 4 0x10012000c0038005004e07bc01740038012001400880070002002400780030bd20a2400582a70019003e0078005000600dc1808f8e801b000c0f08f8b104a220c000800f000a009c009932d0dc247cc2b3800c8027003c00181e10b5a001400983010046177c84a4013a28a0184aca4011800e0092005c0070015003e17482f50609003600290970602451a005c435000a00240009811004d0026004827505060004007800d0026004407b800a80230004002801101ee4552008c001002203dc00c80008023001420d842311d60042009c2a7001b003c13a82830002004c0068007001500360038001000a00448aa800d0846012a009c283001e09d40048007158e000400280030036004c00e80170cee005200ec0050006038a00dc003109a2b1cba48001000a55dc00b825f104a220c00d804b21f600f4a6b97ab00ed006e00294651876535a00bc3d9002e398a00cc04b001b001400683070f090036002800c802b3dd417a8f76802700140018fbe801f03ac004400b800a000c020830705de3e3a004c009000e000400282a714e500260008ac7050600240038005002a000c16080830d4a1d8417b8677201500267dc828304ea001c0008005002a2b1c00190850582)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36399 : (runProg 6 (evenMask 217) (s36399,get4 s36399 0) p36399).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1_H3_R1_H1_R1_H2_R1.H3 := by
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
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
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
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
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
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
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
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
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
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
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
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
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
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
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
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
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
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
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
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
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
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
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
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2519 := (m.upC 48 0 [52, 32] (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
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
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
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
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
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
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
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
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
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
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3903 := (m.poolC true [13] [16, 32] 1 0 (by decide))
  have Z3931 := (m.poolC true [31] [16, 32] 1 0 (by decide))
  have Z3939 := (m.poolC true [37] [16, 32] 1 0 (by decide))
  have Z3943 := (m.poolC true [38] [16, 32] 1 0 (by decide))
  have Z3955 := (m.poolC true [44] [16, 32] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [16, 32] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4371 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4375 := (m.poolC true [25, 28] [32] 0 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4394 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4395 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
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
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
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
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5891 := (m.poolC false [18] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5979 := (m.poolC false [3, 24] [46] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6111 := (m.poolC false [9, 20] [46] 0 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6251 := (m.poolC false [18, 29] [46] 0 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6263 := (m.poolC false [18, 36] [46] 0 0 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6271 := (m.poolC false [18, 40] [46] 0 0 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6279 := (m.poolC false [18, 45] [46] 0 0 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6307 := (m.poolC false [20, 29] [46] 0 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6407 := (m.poolC false [24, 29] [46] 0 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6415 := (m.poolC false [24, 34] [46] 0 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6443 := (m.poolC false [24, 53] [46] 0 0 (by decide))
  have Z6445 := (m.poolC false [24, 57] [30] 0 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6451 := (m.poolC false [27, 29] [46] 0 0 (by decide))
  have Z6453 := (m.poolC false [27, 33] [30] 0 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6463 := (m.poolC false [27, 36] [46] 0 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6471 := (m.poolC false [27, 40] [46] 0 0 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6502 := (m.poolC false [29, 36] [30] 1 0 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6511 := (m.poolC false [29, 40] [46] 0 0 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6614 := (m.poolC false [36, 45] [30] 1 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6617 := (m.poolC false [36, 51] [30] 0 0 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h18 h42 h82 h84 h86 h88 h90 h102 h104 h106 h108
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u22 := (R u86 Z1076 86)
  have u24 := (R u88 Z1182 88)
  have u87 := (R u88 (R u86 (R u84 Z1209 84) 86) 88)
  have u96 := (R u88 (R u86 (R u84 Z1219 84) 86) 88)
  have u72 := (R u88 (R u86 (R u84 Z1220 84) 86) 88)
  have u120 := (R u88 (R u86 (R u84 Z1221 84) 86) 88)
  have u40 := (R u104 Z2030 104)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R u49 (R u18 (R u1 Z821 1) 18) 49)
  have good : Claims4 f s36399 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3434,Z6880,(R u1 Z4 1)⟩,⟨Z720,(R Z4502 u120 120),Z7763,Z720⟩,⟨Z1789,(R (R Z5421 u87 87) u90 90),Z1789,Z1789⟩,⟨(R u84 Z2688 84),Z6027,(R u84 Z2688 84),(R u84 Z2688 84)⟩⟩,⟨⟨(R Z162 u20 20),Z3637,Z7057,(R Z162 u20 20)⟩,⟨(R u88 (R u84 Z1013 84) 88),(R Z4741 u72 72),(R u88 (R u84 Z1013 84) 88),(R u88 (R u84 Z1013 84) 88)⟩,⟨(R Z2001 u40 40),(R (R (R (R Z5552 u42 42) u90 90) u102 102) u106 106),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u113 Z2940 113),Z6286,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u1 Z420 1),Z3828,Z7332,(R u1 Z420 1)⟩,⟨(R u18 Z1302 18),(R (R Z4952 u87 87) u90 90),(R u18 Z1302 18),(R u18 Z1302 18)⟩,⟨Z2319,(R Z5716 u96 96),Z2319,Z2319⟩,⟨Z3110,Z6527,Z3110,Z3110⟩⟩,⟨⟨Z599,Z4108,Z7634,Z599⟩,⟨Z1494,(R (R (R Z5095 u42 42) u87 87) u106 106),Z1494,Z1494⟩,⟨(R u49 Z2518 49),(R Z5813 u102 102),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u63 Z3238 63),Z6725,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3491,Z6919,(R u65 Z28 65)⟩,⟨(R u79 Z743 79),(R (R Z4564 u42 42) u106 106),Z7807,(R u79 Z743 79)⟩,⟨Z1828,(R (R Z5464 u87 87) u102 102),Z1828,Z1828⟩,⟨(R u113 Z2743 113),Z6070,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u1 Z207 1),Z3682,Z7106,(R u1 Z207 1)⟩,⟨(R u86 Z1110 86),(R (R Z4814 u72 72) u90 90),(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨(R (R u104 (R (R Z2082 u72 72) u102 102) 104) u120 120),(R Z5573 u90 90),(R (R u104 (R (R Z2082 u72 72) u102 102) 104) u120 120),(R (R u104 (R (R Z2082 u72 72) u102 102) 104) u120 120)⟩,⟨Z2983,Z6347,Z2983,Z2983⟩⟩,⟨⟨Z471,Z3868,Z7423,Z471⟩,⟨Z1364,(R Z4977 u90 90),Z1364,Z1364⟩,⟨Z2352,(R Z5738 u96 96),Z2352,Z2352⟩,⟨(R u127 Z3151 127),Z6567,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z4163 u42 42) u106 106),Z7657,(R u15 Z622 15)⟩,⟨(R Z1524 u22 22),(R (R Z5120 u42 42) u106 106),(R Z1524 u22 22),(R Z1524 u22 22)⟩,⟨(R u113 Z2538 113),(R (R (R Z5844 u42 42) u106 106) u120 120),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u127 Z3260 127),Z6747,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z45 1) 18),Z3536,Z6981,(R u18 (R u1 Z45 1) 18)⟩,⟨(R u15 Z763 15),Z4646,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u108 (R u104 Z1861 104) 108),(R Z5511 u90 90),(R u108 (R u104 Z1861 104) 108),(R u108 (R u104 Z1861 104) 108)⟩,⟨(R Z2779 u22 22),Z6118,(R Z2779 u22 22),(R Z2779 u22 22)⟩⟩,⟨⟨Z256,Z3739,Z7126,Z256⟩,⟨Z1239,(R (R (R Z4850 u72 72) u96 96) u102 102),Z1239,Z1239⟩,⟨(R Z2211 u44 44),Z5611,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R u63 Z3024 63),Z6450,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u15 Z517 15),(R Z3963 u120 120),Z7488,(R u15 Z517 15)⟩,⟨Z1397,(R Z5008 u96 96),Z1397,Z1397⟩,⟨Z2390,(R (R Z5761 u42 42) u106 106),Z2390,Z2390⟩,⟨Z3196,Z6617,Z3196,Z3196⟩⟩,⟨⟨Z676,(R Z4372 u90 90),Z7693,Z676⟩,⟨Z1619,(R Z5146 u96 96),Z1619,Z1619⟩,⟨(R u113 Z2572 113),Z5879,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨(R u127 Z3296 127),Z6817,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3593,Z7010,(R u65 Z116 65)⟩,⟨(R (R u18 (R Z888 u17 17) 18) u20 20),Z4690,(R (R u18 (R Z888 u17 17) 18) u20 20),(R (R u18 (R Z888 u17 17) 18) u20 20)⟩,⟨(R Z1918 u102 102),(R (R Z5532 u90 90) u96 96),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨Z2870,Z6163,Z2870,Z2870⟩⟩,⟨⟨(R u15 Z309 15),Z3767,Z7149,(R u15 Z309 15)⟩,⟨(R Z1283 u90 90),(R (R (R Z4885 u42 42) u72 72) u106 106),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨(R u108 Z2278 108),(R Z5663 u102 102),(R u108 Z2278 108),(R u108 Z2278 108)⟩,⟨Z3071,Z6487,Z3071,Z3071⟩⟩,⟨⟨Z565,(R (R (R Z4024 u42 42) u72 72) u106 106),Z7597,Z565⟩,⟨Z1452,Z5030,Z1452,Z1452⟩,⟨(R (R Z2475 u40 40) u44 44),(R Z5786 u120 120),(R (R Z2475 u40 40) u44 44),(R (R Z2475 u40 40) u44 44)⟩,⟨Z3218,Z6694,Z3218,Z3218⟩⟩,⟨⟨Z704,(R Z4418 u90 90),Z7729,Z704⟩,⟨(R Z1733 u42 42),Z5168,(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨(R u113 Z2634 113),Z5987,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3352,Z6837,Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3445,Z6885,(R u1 Z12 1)⟩,⟨(R u15 Z726 15),(R (R Z4520 u96 96) u102 102),Z7767,(R u15 Z726 15)⟩,⟨Z1798,(R (R Z5425 u87 87) u90 90),Z1798,Z1798⟩,⟨Z2700,Z6042,Z2700,Z2700⟩⟩,⟨⟨Z176,Z3644,Z7072,Z176⟩,⟨(R u84 (R Z1020 u82 82) 84),(R Z4749 u72 72),(R u84 (R Z1020 u82 82) 84),(R u84 (R Z1020 u82 82) 84)⟩,⟨(R u104 Z2007 104),(R (R Z5558 u90 90) u102 102),(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u113 Z2952 113),Z6306,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u65 Z437 65),Z3832,Z7352,(R u65 Z437 65)⟩,⟨(R u18 Z1306 18),(R Z4962 u87 87),(R u18 Z1306 18),(R u18 Z1306 18)⟩,⟨Z2338,(R (R Z5721 u96 96) u102 102),Z2338,Z2338⟩,⟨(R u108 Z3114 108),Z6535,(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨Z603,Z4118,Z7640,Z603⟩,⟨Z1499,(R (R Z5104 u90 90) u96 96),Z1499,Z1499⟩,⟨(R u113 Z2526 113),(R (R Z5819 u42 42) u106 106),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u63 Z3244 63),Z6730,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3498,Z6959,(R u65 Z32 65)⟩,⟨(R u79 Z748 79),(R Z4590 u102 102),Z7816,(R u79 Z748 79)⟩,⟨(R u108 (R u104 Z1849 104) 108),(R (R Z5479 u87 87) u102 102),(R u108 (R u104 Z1849 104) 108),(R u108 (R u104 Z1849 104) 108)⟩,⟨Z2753,Z6086,Z2753,Z2753⟩⟩,⟨⟨(R u65 Z225 65),Z3697,Z7110,(R u65 Z225 65)⟩,⟨(R u88 (R u86 Z1117 86) 88),(R (R Z4818 u72 72) u90 90),(R u88 (R u86 Z1117 86) 88),(R u88 (R u86 Z1117 86) 88)⟩,⟨(R Z2104 u42 42),(R (R Z5581 u90 90) u120 120),(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R Z2989 u42 42),Z6410,(R Z2989 u42 42),(R Z2989 u42 42)⟩⟩,⟨⟨(R Z484 u42 42),Z3879,Z7432,(R Z484 u42 42)⟩,⟨Z1371,(R Z4982 u102 102),Z1371,Z1371⟩,⟨Z2362,(R Z5748 u96 96),Z2362,Z2362⟩,⟨(R u127 Z3162 127),Z6579,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z643,Z4174,Z7664,Z643⟩,⟨(R u86 Z1535 86),Z5128,(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R u49 Z2543 49),(R (R Z5849 u42 42) u106 106),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u63 Z3265 63),Z6783,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3543,Z6988,(R u65 Z66 65)⟩,⟨(R u15 Z767 15),(R (R Z4659 u42 42) u106 106),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1873,(R Z5516 u90 90),Z1873,Z1873⟩,⟨Z2806,Z6130,Z2806,Z2806⟩⟩,⟨⟨(R Z268 u22 22),Z3746,Z7131,(R Z268 u22 22)⟩,⟨Z1247,(R (R Z4858 u72 72) u96 96),Z1247,Z1247⟩,⟨(R u108 Z2218 108),(R Z5621 u102 102),(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨(R u63 Z3035 63),Z6455,(R u63 Z3035 63),(R u63 Z3035 63)⟩⟩,⟨⟨(R u15 Z525 15),(R Z3978 u72 72),Z7574,(R u15 Z525 15)⟩,⟨Z1404,(R Z5012 u102 102),Z1404,Z1404⟩,⟨(R Z2398 u102 102),(R Z5765 u120 120),(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨Z3200,Z6623,Z3200,Z3200⟩⟩,⟨⟨Z688,(R (R Z4379 u90 90) u96 96),Z7701,Z688⟩,⟨(R Z1630 u24 24),(R (R Z5150 u42 42) u106 106),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨Z2594,Z5954,Z2594,Z2594⟩,⟨Z3319,Z6821,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3602,Z7015,(R u65 Z127 65)⟩,⟨Z935,(R Z4710 u120 120),Z935,Z935⟩,⟨Z1923,(R (R Z5537 u90 90) u96 96),Z1923,Z1923⟩,⟨(R (R Z2883 u24 24) u40 40),Z6246,(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨(R (R Z349 u72 72) u87 87),Z3793,Z7161,(R (R Z349 u72 72) u87 87)⟩,⟨(R u18 Z1290 18),(R Z4889 u72 72),(R u18 Z1290 18),(R u18 Z1290 18)⟩,⟨(R u108 Z2288 108),(R Z5678 u102 102),(R u108 Z2288 108),(R u108 Z2288 108)⟩,⟨(R Z3092 u44 44),Z6495,(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨Z577,(R Z4034 u72 72),Z7604,Z577⟩,⟨Z1465,(R (R Z5040 u42 42) u106 106),Z1465,Z1465⟩,⟨(R (R Z2479 u40 40) u44 44),(R (R (R Z5796 u42 42) u102 102) u106 106),(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,⟨Z3222,Z6702,Z3222,Z3222⟩⟩,⟨⟨Z708,(R Z4434 u102 102),Z7733,Z708⟩,⟨(R Z1737 u42 42),(R (R Z5174 u42 42) u106 106),(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨Z2647,Z5995,Z2647,Z2647⟩,⟨Z3372,Z6845,Z3372,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3458,Z6891,(R u65 Z20 65)⟩,⟨(R u15 Z731 15),(R (R (R Z4528 u42 42) u96 96) u106 106),Z7791,(R u15 Z731 15)⟩,⟨Z1812,(R Z5441 u87 87),Z1812,Z1812⟩,⟨(R u49 Z2718 49),Z6054,(R u49 Z2718 49),(R u49 Z2718 49)⟩⟩,⟨⟨(R u84 Z183 84),Z3651,Z7095,(R u84 Z183 84)⟩,⟨(R (R Z1046 u17 17) u22 22),(R Z4758 u72 72),(R (R Z1046 u17 17) u22 22),(R (R Z1046 u17 17) u22 22)⟩,⟨Z2019,(R Z5562 u90 90),Z2019,Z2019⟩,⟨(R u113 Z2958 113),Z6314,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u65 Z447 65),Z3849,Z7374,(R u65 Z447 65)⟩,⟨Z1341,(R (R Z4968 u90 90) u96 96),Z1341,Z1341⟩,⟨Z2342,(R (R (R Z5725 u42 42) u96 96) u106 106),Z2342,Z2342⟩,⟨Z3124,Z6547,Z3124,Z3124⟩⟩,⟨⟨Z608,Z4140,Z7644,Z608⟩,⟨Z1504,(R (R (R Z5108 u42 42) u90 90) u106 106),Z1504,Z1504⟩,⟨(R u113 Z2530 113),Z5824,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3250 127),Z6736,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3505,Z6970,(R u1 Z37 1)⟩,⟨(R u79 Z752 79),(R Z4602 u102 102),Z7841,(R u79 Z752 79)⟩,⟨(R u108 Z1853 108),(R (R (R (R Z5491 u42 42) u87 87) u106 106) u120 120),(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨Z2764,Z6094,Z2764,Z2764⟩⟩,⟨⟨(R u65 Z233 65),Z3704,Z7116,(R u65 Z233 65)⟩,⟨Z1141,(R (R Z4825 u72 72) u90 90),Z1141,Z1141⟩,⟨Z2109,(R Z5598 u96 96),Z2109,Z2109⟩,⟨Z3002,Z6426,Z3002,Z3002⟩⟩,⟨⟨(R Z506 u90 90),Z3885,Z7444,(R Z506 u90 90)⟩,⟨Z1387,Z4989,Z1387,Z1387⟩,⟨(R Z2369 u42 42),(R Z5752 u96 96),(R Z2369 u42 42),(R Z2369 u42 42)⟩,⟨(R u127 Z3166 127),Z6591,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z648 79),Z4186,Z7682,(R u79 Z648 79)⟩,⟨Z1553,Z5136,Z1553,Z1553⟩,⟨(R u49 Z2547 49),Z5853,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨(R u63 Z3269 63),Z6807,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨Z88,Z3566,Z6992,Z88⟩,⟨(R u79 Z791 79),(R (R (R Z4664 u42 42) u106 106) u120 120),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨Z1886,(R Z5520 u90 90),Z1886,Z1886⟩,⟨(R u63 Z2815 63),Z6138,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R Z273 u22 22),Z3758,Z7136,(R Z273 u22 22)⟩,⟨(R Z1257 u17 17),(R Z4864 u72 72),(R Z1257 u17 17),(R Z1257 u17 17)⟩,⟨(R u108 Z2225 108),(R (R Z5636 u42 42) u106 106),(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨(R u127 Z3050 127),Z6463,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u79 Z544 79),(R (R Z3996 u72 72) u90 90),Z7578,(R u79 Z544 79)⟩,⟨Z1413,Z5019,Z1413,Z1413⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R (R Z5771 u42 42) u106 106) u120 120),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3210,Z6662,Z3210,Z3210⟩⟩,⟨⟨Z692,(R (R (R Z4395 u42 42) u90 90) u106 106),Z7708,Z692⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5156,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2609 49),Z5966,(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3324,Z6827,Z3324,Z3324⟩⟩⟩,⟨⟨⟨Z139,Z3616,Z7026,Z139⟩,⟨(R u84 Z952 84),(R Z4722 u120 120),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1932,(R (R Z5541 u90 90) u96 96),Z1932,Z1932⟩,⟨(R u49 Z2914 49),Z6258,(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z3810,Z7170,(R (R Z376 u24 24) u40 40)⟩,⟨Z1294,(R Z4900 u72 72),Z1294,Z1294⟩,⟨(R u108 (R Z2292 u106 106) 108),(R (R Z5692 u42 42) u106 106),(R u108 (R Z2292 u106 106) 108),(R u108 (R Z2292 u106 106) 108)⟩,⟨(R Z3097 u44 44),Z6503,(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R Z587 u44 44),Z4052,Z7620,(R Z587 u44 44)⟩,⟨Z1470,Z5052,Z1470,Z1470⟩,⟨(R u104 Z2495 104),(R (R (R Z5800 u42 42) u102 102) u106 106),(R u104 Z2495 104),(R u104 Z2495 104)⟩,⟨Z3227,Z6710,Z3227,Z3227⟩⟩,⟨⟨Z712,(R Z4458 u120 120),Z7740,Z712⟩,⟨(R Z1761 u102 102),Z5178,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2664,Z6007,Z2664,Z2664⟩,⟨Z3392,Z6854,Z3392,Z3392⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3465,Z6897,(R u65 Z24 65)⟩,⟨(R u15 Z737 15),(R (R Z4542 u96 96) u120 120),Z7796,(R u15 Z737 15)⟩,⟨Z1817,(R (R (R Z5455 u87 87) u96 96) u102 102),Z1817,Z1817⟩,⟨(R u113 Z2732 113),Z6062,(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3666,Z7099,(R u1 Z195 1)⟩,⟨(R Z1075 u87 87),(R (R Z4800 u72 72) u87 87),(R Z1075 u87 87),(R Z1075 u87 87)⟩,⟨(R u104 (R (R Z2078 u72 72) u102 102) 104),(R (R (R Z5568 u42 42) u90 90) u106 106),(R u104 (R (R Z2078 u72 72) u102 102) 104),(R u104 (R (R Z2078 u72 72) u102 102) 104)⟩,⟨Z2969,Z6338,Z2969,Z2969⟩⟩,⟨⟨Z455,Z3861,Z7411,Z455⟩,⟨Z1350,(R Z4973 u90 90),Z1350,Z1350⟩,⟨Z2347,(R (R (R Z5734 u42 42) u96 96) u106 106),Z2347,Z2347⟩,⟨(R u63 Z3136 63),Z6559,(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨Z612,(R Z4154 u102 102),Z7650,Z612⟩,⟨Z1512,(R Z5114 u90 90),Z1512,Z1512⟩,⟨(R u113 Z2534 113),Z5833,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u127 Z3254 127),Z6740,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z41 1) 18),Z3521,Z6974,(R u18 (R u1 Z41 1) 18)⟩,⟨(R u15 Z759 15),(R Z4618 u102 102),Z7851,(R u15 Z759 15)⟩,⟨(R u104 Z1857 104),(R Z5505 u87 87),(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R Z2775 u22 22),Z6106,(R Z2775 u22 22),(R Z2775 u22 22)⟩⟩,⟨⟨Z244,Z3721,Z7120,Z244⟩,⟨(R Z1154 u24 24),(R Z4836 u72 72),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R Z2133 u106 106),(R Z5604 u96 96),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R (R Z3015 u90 90) u106 106),Z6443,(R (R Z3015 u90 90) u106 106),(R (R Z3015 u90 90) u106 106)⟩⟩,⟨⟨(R (R Z510 u90 90) u106 106),(R Z3931 u96 96),Z7458,(R (R Z510 u90 90) u106 106)⟩,⟨Z1392,(R Z5002 u96 96),Z1392,Z1392⟩,⟨(R Z2374 u42 42),(R Z5756 u102 102),(R Z2374 u42 42),(R Z2374 u42 42)⟩,⟨Z3185,Z6599,Z3185,Z3185⟩⟩,⟨⟨(R u79 Z659 79),(R (R (R Z4344 u42 42) u87 87) u106 106),Z7686,(R u79 Z659 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R (R Z5141 u42 42) u96 96) u106 106),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 (R u18 Z2551 18) 49),Z5868,(R u49 (R u18 Z2551 18) 49),(R u49 (R u18 Z2551 18) 49)⟩,⟨(R u63 Z3273 63),Z6812,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3582,Z6999,(R u1 Z100 1)⟩,⟨(R u113 (R u65 Z857 65) 113),(R (R Z4672 u42 42) u106 106),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1896,(R (R (R Z5525 u42 42) u90 90) u106 106),Z1896,Z1896⟩,⟨(R u127 Z2846 127),Z6155,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨Z300,Z3762,Z7143,Z300⟩,⟨Z1274,(R (R (R Z4876 u42 42) u72 72) u106 106),Z1274,Z1274⟩,⟨(R u108 Z2274 108),(R Z5653 u96 96),(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R u127 Z3061 127),Z6479,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u79 Z555 79),(R (R Z4006 u72 72) u96 96),Z7588,(R u79 Z555 79)⟩,⟨Z1430,(R Z5025 u102 102),Z1430,Z1430⟩,⟨(R u127 (R u79 Z2443 79) 127),Z5775,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3214,Z6670,Z3214,Z3214⟩⟩,⟨⟨Z696,(R Z4402 u90 90),Z7720,Z696⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5164 u102 102),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2623 113),Z5979,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3328,Z6831,Z3328,Z3328⟩⟩⟩,⟨⟨⟨Z150,Z3620,Z7034,Z150⟩,⟨(R u88 (R u84 Z1003 84) 88),(R Z4733 u72 72),(R u88 (R u84 Z1003 84) 88),(R u88 (R u84 Z1003 84) 88)⟩,⟨Z1942,(R Z5547 u90 90),Z1942,Z1942⟩,⟨(R u49 Z2927 49),Z6278,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨Z406,Z3817,Z7321,Z406⟩,⟨Z1298,(R Z4910 u96 96),Z1298,Z1298⟩,⟨Z2303,(R (R (R Z5710 u42 42) u96 96) u106 106),Z2303,Z2303⟩,⟨(R u108 Z3105 108),Z6519,(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨(R Z591 u44 44),(R Z4079 u96 96),Z7629,(R Z591 u44 44)⟩,⟨Z1480,(R Z5090 u87 87),Z1480,Z1480⟩,⟨(R u49 Z2510 49),(R Z5807 u102 102),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u63 Z3233 63),Z6719,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z716,(R Z4478 u102 102),Z7747,Z716⟩,⟨Z1770,Z5189,Z1770,Z1770⟩,⟨Z2681,Z6019,Z2681,Z2681⟩,⟨Z3399,Z6872,Z3399,Z3399⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3436,Z6881,(R u1 Z5 1)⟩,⟨Z721,Z4506,Z7764,Z721⟩,⟨Z1791,(R (R (R Z5422 u87 87) u90 90) u102 102),Z1791,Z1791⟩,⟨(R u84 Z2689 84),Z6030,(R u84 Z2689 84),(R u84 Z2689 84)⟩⟩,⟨⟨(R Z164 u20 20),Z3639,Z7058,(R Z164 u20 20)⟩,⟨(R u88 (R u84 Z1014 84) 88),(R (R Z4742 u72 72) u102 102),(R u88 (R u84 Z1014 84) 88),(R u88 (R u84 Z1014 84) 88)⟩,⟨(R Z2002 u40 40),(R (R Z5554 u90 90) u102 102),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u113 Z2943 113),Z6287,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u1 Z424 1),Z3829,Z7333,(R u1 Z424 1)⟩,⟨(R u18 Z1303 18),(R (R Z4955 u87 87) u96 96),(R u18 Z1303 18),(R u18 Z1303 18)⟩,⟨Z2326,(R (R (R (R Z5718 u42 42) u96 96) u102 102) u106 106),Z2326,Z2326⟩,⟨(R u108 Z3111 108),Z6530,(R u108 Z3111 108),(R u108 Z3111 108)⟩⟩,⟨⟨(R u108 Z600 108),(R Z4110 u120 120),Z7635,(R u108 Z600 108)⟩,⟨Z1495,(R Z5101 u87 87),Z1495,Z1495⟩,⟨(R u49 Z2519 49),(R (R Z5815 u102 102) u120 120),(R u49 Z2519 49),(R u49 Z2519 49)⟩,⟨(R u63 Z3239 63),Z6727,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3493,Z6931,(R u65 Z29 65)⟩,⟨(R u79 Z744 79),Z4574,Z7812,(R u79 Z744 79)⟩,⟨Z1834,(R Z5465 u87 87),Z1834,Z1834⟩,⟨(R u113 Z2744 113),Z6071,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u1 Z211 1),Z3684,Z7107,(R u1 Z211 1)⟩,⟨(R u86 Z1111 86),(R (R (R Z4815 u72 72) u90 90) u96 96),(R u86 Z1111 86),(R u86 Z1111 86)⟩,⟨Z2083,(R (R Z5574 u90 90) u120 120),Z2083,Z2083⟩,⟨(R Z2986 u42 42),Z6402,(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨Z480,Z3874,Z7424,Z480⟩,⟨Z1366,(R Z4978 u90 90),Z1366,Z1366⟩,⟨Z2356,(R Z5739 u96 96),Z2356,Z2356⟩,⟨(R u127 Z3152 127),Z6570,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u15 Z630 15),(R (R Z4164 u42 42) u106 106),Z7658,(R u15 Z630 15)⟩,⟨(R Z1525 u22 22),Z5123,(R Z1525 u22 22),(R Z1525 u22 22)⟩,⟨(R u113 Z2540 113),(R (R Z5846 u42 42) u106 106),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u127 Z3261 127),Z6768,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3539,Z6982,(R u65 Z62 65)⟩,⟨(R u15 Z764 15),(R (R Z4650 u42 42) u106 106),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u108 (R u104 Z1862 104) 108),(R (R Z5512 u90 90) u102 102),(R u108 (R u104 Z1862 104) 108),(R u108 (R u104 Z1862 104) 108)⟩,⟨(R u86 Z2788 86),Z6119,(R u86 Z2788 86),(R u86 Z2788 86)⟩⟩,⟨⟨Z258,Z3741,Z7127,Z258⟩,⟨Z1241,(R (R (R (R Z4852 u42 42) u72 72) u96 96) u106 106),Z1241,Z1241⟩,⟨(R Z2212 u44 44),Z5615,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u63 Z3025 63),Z6451,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u15 Z518 15),Z3967,Z7567,(R u15 Z518 15)⟩,⟨Z1398,(R (R Z5009 u96 96) u120 120),Z1398,Z1398⟩,⟨(R (R Z2395 u102 102) u106 106),Z5762,(R (R Z2395 u102 102) u106 106),(R (R Z2395 u102 102) u106 106)⟩,⟨Z3197,Z6618,Z3197,Z3197⟩⟩,⟨⟨Z677,(R Z4374 u90 90),Z7694,Z677⟩,⟨(R Z1627 u24 24),(R Z5147 u96 96),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u113 Z2573 113),Z5891,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨(R (R Z3316 u96 96) u120 120),Z6818,(R (R Z3316 u96 96) u120 120),(R (R Z3316 u96 96) u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3595,Z7012,(R u65 Z117 65)⟩,⟨(R (R u18 (R Z889 u17 17) 18) u22 22),(R Z4698 u120 120),(R (R u18 (R Z889 u17 17) 18) u22 22),(R (R u18 (R Z889 u17 17) 18) u22 22)⟩,⟨(R Z1919 u102 102),(R (R (R Z5533 u90 90) u96 96) u102 102),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R Z2880 u40 40),Z6166,(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨(R u15 Z320 15),Z3769,Z7150,(R u15 Z320 15)⟩,⟨(R Z1285 u90 90),(R (R (R (R Z4886 u42 42) u72 72) u106 106) u120 120),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨(R u108 Z2285 108),Z5671,(R u108 Z2285 108),(R u108 Z2285 108)⟩,⟨Z3082,Z6490,Z3082,Z3082⟩⟩,⟨⟨Z567,(R Z4026 u72 72),Z7599,Z567⟩,⟨Z1454,(R (R Z5037 u42 42) u106 106),Z1454,Z1454⟩,⟨(R (R Z2476 u40 40) u44 44),(R (R (R Z5789 u42 42) u102 102) u106 106),(R (R Z2476 u40 40) u44 44),(R (R Z2476 u40 40) u44 44)⟩,⟨Z3219,Z6695,Z3219,Z3219⟩⟩,⟨⟨Z705,Z4422,Z7730,Z705⟩,⟨(R Z1734 u42 42),(R Z5169 u120 120),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u113 Z2635 113),Z5990,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3353,Z6838,Z3353,Z3353⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3452,Z6888,(R u1 Z16 1)⟩,⟨(R u15 Z727 15),(R Z4522 u96 96),Z7768,(R u15 Z727 15)⟩,⟨Z1808,(R (R Z5427 u87 87) u90 90),Z1808,Z1808⟩,⟨(R u49 Z2705 49),Z6043,(R u49 Z2705 49),(R u49 Z2705 49)⟩⟩,⟨⟨(R u84 Z177 84),Z3645,Z7078,(R u84 Z177 84)⟩,⟨Z1023,(R (R Z4754 u72 72) u90 90),Z1023,Z1023⟩,⟨(R u104 Z2009 104),(R (R (R Z5559 u42 42) u90 90) u106 106),(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u113 Z2953 113),Z6307,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u65 Z440 65),Z3842,Z7359,(R u65 Z440 65)⟩,⟨Z1307,(R Z4964 u87 87),Z1307,Z1307⟩,⟨Z2339,(R (R (R Z5722 u96 96) u102 102) u120 120),Z2339,Z2339⟩,⟨(R u108 Z3116 108),Z6538,(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨(R u108 Z604 108),(R Z4132 u87 87),Z7641,(R u108 Z604 108)⟩,⟨Z1500,(R Z5105 u90 90),Z1500,Z1500⟩,⟨(R u113 Z2527 113),(R (R Z5821 u42 42) u106 106),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u63 Z3247 63),Z6732,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3500,Z6960,(R u65 Z34 65)⟩,⟨(R u79 Z749 79),(R (R (R Z4594 u42 42) u102 102) u106 106),Z7817,(R u79 Z749 79)⟩,⟨(R u104 Z1850 104),(R (R (R Z5481 u42 42) u87 87) u106 106),(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨Z2755,Z6087,Z2755,Z2755⟩⟩,⟨⟨(R u65 Z226 65),Z3699,Z7112,(R u65 Z226 65)⟩,⟨(R u88 (R u86 Z1118 86) 88),(R (R (R (R Z4819 u42 42) u72 72) u90 90) u106 106),(R u88 (R u86 Z1118 86) 88),(R u88 (R u86 Z1118 86) 88)⟩,⟨(R Z2105 u42 42),(R Z5583 u90 90),(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R Z2990 u42 42),Z6411,(R Z2990 u42 42),(R Z2990 u42 42)⟩⟩,⟨⟨(R Z485 u42 42),Z3880,Z7433,(R Z485 u42 42)⟩,⟨Z1377,(R (R Z4984 u42 42) u106 106),Z1377,Z1377⟩,⟨Z2363,(R Z5749 u96 96),Z2363,Z2363⟩,⟨(R u127 Z3163 127),Z6586,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z645 79),Z4176,Z7665,(R u79 Z645 79)⟩,⟨Z1536,(R (R Z5131 u42 42) u106 106),Z1536,Z1536⟩,⟨(R u49 Z2544 49),(R (R (R Z5850 u42 42) u106 106) u120 120),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u63 Z3266 63),Z6784,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3553,Z6989,(R u65 Z68 65)⟩,⟨(R u15 Z768 15),(R (R Z4660 u42 42) u106 106),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1874,(R Z5517 u90 90),Z1874,Z1874⟩,⟨(R u63 Z2808 63),Z6131,(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R Z270 u22 22),Z3747,Z7133,(R Z270 u22 22)⟩,⟨Z1248,(R Z4860 u72 72),Z1248,Z1248⟩,⟨(R u108 Z2219 108),(R Z5623 u102 102),(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R u63 Z3037 63),Z6458,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u15 Z531 15),(R Z3980 u72 72),Z7575,(R u15 Z531 15)⟩,⟨Z1406,(R (R Z5014 u42 42) u106 106),Z1406,Z1406⟩,⟨(R (R Z2399 u102 102) u106 106),(R (R Z5768 u42 42) u106 106),(R (R Z2399 u102 102) u106 106),(R (R Z2399 u102 102) u106 106)⟩,⟨Z3201,Z6626,Z3201,Z3201⟩⟩,⟨⟨Z689,(R Z4384 u90 90),Z7702,Z689⟩,⟨(R Z1631 u24 24),Z5151,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u49 Z2597 49),Z5955,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3320,Z6823,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3613,Z7023,(R u65 Z128 65)⟩,⟨(R (R Z940 u17 17) u20 20),(R Z4712 u120 120),(R (R Z940 u17 17) u20 20),(R (R Z940 u17 17) u20 20)⟩,⟨Z1929,(R (R Z5538 u90 90) u96 96),Z1929,Z1929⟩,⟨(R (R Z2884 u24 24) u40 40),Z6251,(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨Z354,Z3794,Z7167,Z354⟩,⟨Z1291,(R Z4890 u72 72),Z1291,Z1291⟩,⟨(R u108 (R Z2289 u106 106) 108),(R (R Z5689 u42 42) u106 106),(R u108 (R Z2289 u106 106) 108),(R u108 (R Z2289 u106 106) 108)⟩,⟨(R Z3094 u44 44),Z6498,(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨Z579,(R (R Z4038 u72 72) u120 120),Z7606,Z579⟩,⟨Z1467,(R (R Z5041 u42 42) u106 106),Z1467,Z1467⟩,⟨(R u108 (R u104 Z2491 104) 108),(R (R (R Z5797 u42 42) u102 102) u106 106),(R u108 (R u104 Z2491 104) 108),(R u108 (R u104 Z2491 104) 108)⟩,⟨Z3224,Z6703,Z3224,Z3224⟩⟩,⟨⟨Z709,(R (R Z4442 u42 42) u106 106),Z7737,Z709⟩,⟨Z1754,(R (R (R Z5175 u42 42) u106 106) u120 120),Z1754,Z1754⟩,⟨Z2652,Z5998,Z2652,Z2652⟩,⟨Z3375,Z6846,Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3460,Z6892,(R u65 Z21 65)⟩,⟨(R u15 Z732 15),(R Z4534 u96 96),Z7793,(R u15 Z732 15)⟩,⟨Z1813,(R (R Z5443 u87 87) u96 96),Z1813,Z1813⟩,⟨(R u49 Z2719 49),Z6055,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u84 Z187 84),Z3661,Z7096,(R u84 Z187 84)⟩,⟨(R (R Z1048 u17 17) u22 22),(R (R (R Z4761 u42 42) u72 72) u106 106),(R (R Z1048 u17 17) u22 22),(R (R Z1048 u17 17) u22 22)⟩,⟨Z2022,(R (R Z5563 u90 90) u120 120),Z2022,Z2022⟩,⟨Z2961,Z6326,Z2961,Z2961⟩⟩,⟨⟨(R u65 Z449 65),Z3854,Z7376,(R u65 Z449 65)⟩,⟨Z1343,(R Z4969 u90 90),Z1343,Z1343⟩,⟨Z2343,(R Z5728 u96 96),Z2343,Z2343⟩,⟨(R u63 Z3125 63),Z6554,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u108 Z609 108),Z4142,Z7646,(R u108 Z609 108)⟩,⟨Z1506,(R Z5109 u90 90),Z1506,Z1506⟩,⟨(R u113 Z2531 113),Z5828,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 Z3251 127),Z6737,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z38 1) 18),Z3506,Z6971,(R u18 (R u1 Z38 1) 18)⟩,⟨(R u79 Z754 79),(R Z4604 u102 102),Z7842,(R u79 Z754 79)⟩,⟨Z1854,(R (R (R Z5492 u42 42) u87 87) u106 106),Z1854,Z1854⟩,⟨Z2765,Z6095,Z2765,Z2765⟩⟩,⟨⟨(R u65 Z237 65),Z3706,Z7117,(R u65 Z237 65)⟩,⟨Z1142,(R (R Z4827 u72 72) u96 96),Z1142,Z1142⟩,⟨Z2125,(R (R Z5599 u96 96) u102 102),Z2125,Z2125⟩,⟨(R Z3012 u106 106),Z6438,(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨(R Z507 u106 106),Z3886,Z7445,(R Z507 u106 106)⟩,⟨Z1388,(R Z4991 u96 96),Z1388,Z1388⟩,⟨(R Z2370 u42 42),(R Z5753 u102 102),(R Z2370 u42 42),(R Z2370 u42 42)⟩,⟨Z3175,Z6594,Z3175,Z3175⟩⟩,⟨⟨(R u79 Z656 79),(R (R Z4316 u87 87) u90 90),Z7683,(R u79 Z656 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5137,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 (R u18 Z2548 18) 49),(R Z5857 u120 120),(R u49 (R u18 Z2548 18) 49),(R u49 (R u18 Z2548 18) 49)⟩,⟨(R u63 Z3270 63),Z6808,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3572,Z6993,(R u1 Z90 1)⟩,⟨(R (R Z810 u72 72) u96 96),(R (R Z4666 u42 42) u106 106),(R (R Z810 u72 72) u96 96),(R (R Z810 u72 72) u96 96)⟩,⟨Z1892,(R (R Z5521 u90 90) u96 96),Z1892,Z1892⟩,⟨(R u63 Z2820 63),Z6139,(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨(R u86 Z281 86),Z3759,Z7137,(R u86 Z281 86)⟩,⟨(R Z1259 u17 17),(R (R (R (R Z4869 u42 42) u72 72) u102 102) u106 106),(R Z1259 u17 17),(R Z1259 u17 17)⟩,⟨Z2229,(R (R Z5637 u42 42) u106 106),Z2229,Z2229⟩,⟨(R u127 Z3051 127),Z6470,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u79 Z545 79),(R Z3998 u72 72),Z7584,(R u79 Z545 79)⟩,⟨(R Z1418 u20 20),Z5020,(R Z1418 u20 20),(R Z1418 u20 20)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R Z5772 u42 42) u106 106),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3211,Z6663,Z3211,Z3211⟩⟩,⟨⟨Z693,(R (R (R Z4396 u42 42) u90 90) u106 106),Z7709,Z693⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R (R Z5158 u42 42) u102 102) u106 106),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2610 49),Z5967,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3325,Z6828,Z3325,Z3325⟩⟩⟩,⟨⟨⟨Z141,Z3617,Z7031,Z141⟩,⟨(R Z969 u87 87),(R Z4724 u120 120),(R Z969 u87 87),(R Z969 u87 87)⟩,⟨Z1933,(R (R Z5542 u90 90) u102 102),Z1933,Z1933⟩,⟨(R u49 Z2920 49),Z6263,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z3811,Z7171,(R (R Z377 u24 24) u40 40)⟩,⟨Z1295,(R (R Z4901 u72 72) u120 120),Z1295,Z1295⟩,⟨(R u108 (R Z2294 u106 106) 108),Z5698,(R u108 (R Z2294 u106 106) 108),(R u108 (R Z2294 u106 106) 108)⟩,⟨Z3099,Z6510,Z3099,Z3099⟩⟩,⟨⟨(R Z588 u44 44),(R Z4064 u87 87),Z7622,(R Z588 u44 44)⟩,⟨Z1471,(R Z5054 u120 120),Z1471,Z1471⟩,⟨(R u108 (R u104 Z2497 104) 108),(R (R (R Z5801 u42 42) u102 102) u106 106),(R u108 (R u104 Z2497 104) 108),(R u108 (R u104 Z2497 104) 108)⟩,⟨Z3228,Z6711,Z3228,Z3228⟩⟩,⟨⟨Z713,Z4462,Z7744,Z713⟩,⟨(R Z1762 u106 106),Z5179,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R Z2669 u20 20),Z6014,(R Z2669 u20 20),(R Z2669 u20 20)⟩,⟨Z3394,Z6855,Z3394,Z3394⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3467,Z6898,(R u65 Z25 65)⟩,⟨(R u15 Z739 15),(R Z4546 u96 96),Z7804,(R u15 Z739 15)⟩,⟨Z1818,(R (R (R (R Z5457 u42 42) u87 87) u96 96) u106 106),Z1818,Z1818⟩,⟨(R u113 Z2733 113),Z6063,(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R u1 Z199 1),Z3668,Z7103,(R u1 Z199 1)⟩,⟨(R u88 (R u86 Z1104 86) 88),(R (R (R (R Z4806 u42 42) u72 72) u87 87) u106 106),(R u88 (R u86 Z1104 86) 88),(R u88 (R u86 Z1104 86) 88)⟩,⟨(R (R u104 (R (R Z2079 u72 72) u102 102) 104) u120 120),(R (R (R (R Z5569 u42 42) u90 90) u106 106) u120 120),(R (R u104 (R (R Z2079 u72 72) u102 102) 104) u120 120),(R (R u104 (R (R Z2079 u72 72) u102 102) 104) u120 120)⟩,⟨Z2972,Z6339,Z2972,Z2972⟩⟩,⟨⟨Z459,Z3863,Z7412,Z459⟩,⟨Z1355,(R Z4974 u90 90),Z1355,Z1355⟩,⟨Z2348,(R (R (R (R Z5735 u42 42) u96 96) u106 106) u120 120),Z2348,Z2348⟩,⟨(R u63 Z3137 63),Z6562,(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨Z618,(R Z4156 u102 102),Z7651,Z618⟩,⟨Z1513,Z5115,Z1513,Z1513⟩,⟨(R u113 Z2535 113),(R (R Z5839 u42 42) u106 106),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u127 Z3256 127),Z6744,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3522,Z6978,(R u1 Z42 1)⟩,⟨(R u15 Z760 15),(R (R Z4624 u42 42) u106 106),Z7852,(R u15 Z760 15)⟩,⟨(R u108 Z1858 108),(R Z5508 u87 87),(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨(R Z2776 u22 22),Z6107,(R Z2776 u22 22),(R Z2776 u22 22)⟩⟩,⟨⟨Z247,Z3722,Z7122,Z247⟩,⟨Z1235,(R Z4839 u72 72),Z1235,Z1235⟩,⟨(R Z2134 u106 106),(R (R Z5605 u96 96) u120 120),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R (R Z3016 u90 90) u106 106),Z6445,(R (R Z3016 u90 90) u106 106),(R (R Z3016 u90 90) u106 106)⟩⟩,⟨⟨(R (R Z511 u90 90) u106 106),(R Z3939 u102 102),Z7460,(R (R Z511 u90 90) u106 106)⟩,⟨Z1393,(R (R Z5003 u96 96) u102 102),Z1393,Z1393⟩,⟨Z2377,(R Z5757 u102 102),Z2377,Z2377⟩,⟨Z3186,Z6607,Z3186,Z3186⟩⟩,⟨⟨(R u79 Z660 79),(R Z4348 u87 87),Z7687,(R u79 Z660 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5142 u96 96),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2568 113),(R Z5869 u120 120),(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨(R u63 Z3274 63),Z6814,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3585,Z7000,(R u1 Z102 1)⟩,⟨(R (R (R u18 (R Z885 u17 17) 18) u20 20) u22 22),Z4674,(R (R (R u18 (R Z885 u17 17) 18) u20 20) u22 22),(R (R (R u18 (R Z885 u17 17) 18) u20 20) u22 22)⟩,⟨Z1897,(R Z5528 u90 90),Z1897,Z1897⟩,⟨(R u127 Z2849 127),Z6158,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u15 Z302 15),Z3763,Z7144,(R u15 Z302 15)⟩,⟨Z1277,(R Z4877 u72 72),Z1277,Z1277⟩,⟨(R u108 Z2275 108),(R (R (R Z5656 u42 42) u96 96) u106 106),(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨(R u127 Z3062 127),Z6482,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 Z556 79),(R (R Z4014 u72 72) u102 102),Z7593,(R u79 Z556 79)⟩,⟨(R u84 Z1440 84),(R (R Z5026 u102 102) u120 120),(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z5779,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3215,Z6671,Z3215,Z3215⟩⟩,⟨⟨Z697,(R Z4408 u90 90),Z7722,Z697⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5165 u42 42) u106 106),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2624 113),Z5982,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3335,Z6833,Z3335,Z3335⟩⟩⟩,⟨⟨⟨Z152,Z3632,Z7035,Z152⟩,⟨(R u84 Z1004 84),(R (R Z4737 u72 72) u90 90),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1943,(R (R Z5548 u90 90) u120 120),Z1943,Z1943⟩,⟨(R u49 Z2929 49),Z6279,(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u1 Z411 1),Z3823,Z7322,(R u1 Z411 1)⟩,⟨(R u18 Z1299 18),(R (R Z4914 u42 42) u106 106),(R u18 Z1299 18),(R u18 Z1299 18)⟩,⟨Z2304,(R Z5713 u96 96),Z2304,Z2304⟩,⟨(R u108 Z3107 108),Z6522,(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨Z593,(R (R Z4094 u42 42) u106 106),Z7631,Z593⟩,⟨Z1490,(R (R Z5091 u87 87) u96 96),Z1490,Z1490⟩,⟨(R u49 Z2511 49),(R Z5810 u102 102),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u63 Z3234 63),Z6720,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z717,Z4482,Z7755,Z717⟩,⟨Z1786,(R (R Z5418 u87 87) u90 90),Z1786,Z1786⟩,⟨(R u84 Z2682 84),Z6022,(R u84 Z2682 84),(R u84 Z2682 84)⟩,⟨Z3417,Z6873,Z3417,Z3417⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3437,Z6882,(R u1 Z8 1)⟩,⟨Z722,Z4510,Z7765,Z722⟩,⟨Z1796,(R (R Z5423 u87 87) u90 90),Z1796,Z1796⟩,⟨(R u84 Z2693 84),Z6031,(R u84 Z2693 84),(R u84 Z2693 84)⟩⟩,⟨⟨(R Z165 u20 20),Z3641,Z7066,(R Z165 u20 20)⟩,⟨(R u88 (R u84 Z1015 84) 88),(R (R (R Z4744 u42 42) u72 72) u106 106),(R u88 (R u84 Z1015 84) 88),(R u88 (R u84 Z1015 84) 88)⟩,⟨(R u104 Z2004 104),(R (R Z5555 u90 90) u102 102),(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u113 Z2946 113),Z6290,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u1 Z426 1),Z3830,Z7342,(R u1 Z426 1)⟩,⟨Z1304,(R (R Z4957 u87 87) u102 102),Z1304,Z1304⟩,⟨Z2329,(R (R Z5719 u96 96) u102 102),Z2329,Z2329⟩,⟨Z3112,Z6531,Z3112,Z3112⟩⟩,⟨⟨(R u108 Z601 108),(R Z4112 u120 120),Z7637,(R u108 Z601 108)⟩,⟨Z1496,(R Z5102 u90 90),Z1496,Z1496⟩,⟨(R u49 (R Z2524 u17 17) 49),(R (R Z5817 u42 42) u106 106),(R u49 (R Z2524 u17 17) 49),(R u49 (R Z2524 u17 17) 49)⟩,⟨(R u63 Z3241 63),Z6728,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3495,Z6934,(R u65 Z30 65)⟩,⟨(R u79 Z745 79),(R Z4578 u120 120),Z7813,(R u79 Z745 79)⟩,⟨(R u104 Z1845 104),(R (R (R Z5466 u42 42) u87 87) u106 106),(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R u113 Z2745 113),Z6078,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u1 Z213 1),Z3686,Z7108,(R u1 Z213 1)⟩,⟨(R u86 Z1112 86),(R (R Z4816 u72 72) u90 90),(R u86 Z1112 86),(R u86 Z1112 86)⟩,⟨Z2099,(R Z5576 u90 90),Z2099,Z2099⟩,⟨Z2987,Z6406,Z2987,Z2987⟩⟩,⟨⟨(R Z482 u42 42),Z3875,Z7426,(R Z482 u42 42)⟩,⟨Z1369,(R Z4980 u96 96),Z1369,Z1369⟩,⟨Z2357,(R Z5746 u96 96),Z2357,Z2357⟩,⟨(R u127 Z3153 127),Z6571,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u15 Z632 15),Z4168,Z7659,(R u15 Z632 15)⟩,⟨(R Z1526 u22 22),Z5125,(R Z1526 u22 22),(R Z1526 u22 22)⟩,⟨Z2541,(R (R (R Z5847 u42 42) u106 106) u120 120),Z2541,Z2541⟩,⟨(R u127 Z3263 127),Z6781,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3540,Z6984,(R u65 Z63 65)⟩,⟨(R u15 Z765 15),(R (R Z4652 u42 42) u106 106),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u104 Z1863 104),(R (R (R Z5514 u42 42) u90 90) u106 106),(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨(R u86 Z2797 86),Z6122,(R u86 Z2797 86),(R u86 Z2797 86)⟩⟩,⟨⟨Z260,Z3742,Z7128,Z260⟩,⟨Z1242,(R (R Z4855 u72 72) u96 96),Z1242,Z1242⟩,⟨(R Z2214 u44 44),(R (R (R Z5618 u42 42) u102 102) u106 106),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u63 Z3030 63),Z6453,(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨(R u15 Z519 15),(R Z3974 u72 72),Z7568,(R u15 Z519 15)⟩,⟨Z1400,(R Z5010 u96 96),Z1400,Z1400⟩,⟨(R (R Z2396 u102 102) u106 106),Z5763,(R (R Z2396 u102 102) u106 106),(R (R Z2396 u102 102) u106 106)⟩,⟨Z3198,Z6619,Z3198,Z3198⟩⟩,⟨⟨Z680,(R Z4375 u90 90),Z7695,Z680⟩,⟨(R Z1628 u24 24),(R Z5148 u102 102),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u113 Z2575 113),Z5915,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3317,Z6819,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3598,Z7013,(R u65 Z118 65)⟩,⟨Z917,Z4702,Z917,Z917⟩,⟨(R Z1920 u102 102),(R (R (R (R Z5535 u42 42) u90 90) u96 96) u106 106),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R Z2881 u24 24),Z6167,(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R u79 Z341 79),Z3773,Z7151,(R u79 Z341 79)⟩,⟨(R Z1286 u90 90),(R (R (R Z4887 u42 42) u72 72) u106 106),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R u108 Z2286 108),(R (R (R Z5673 u42 42) u102 102) u106 106),(R u108 Z2286 108),(R u108 Z2286 108)⟩,⟨Z3086,Z6491,Z3086,Z3086⟩⟩,⟨⟨Z568,(R Z4028 u72 72),Z7601,Z568⟩,⟨Z1455,(R (R Z5038 u42 42) u106 106),Z1455,Z1455⟩,⟨(R Z2477 u44 44),(R Z5790 u102 102),(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨Z3220,Z6698,Z3220,Z3220⟩⟩,⟨⟨Z706,Z4424,Z7731,Z706⟩,⟨Z1735,Z5171,Z1735,Z1735⟩,⟨(R u113 Z2636 113),Z5991,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3357,Z6839,Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u17 17),Z3455,Z6889,(R (R u1 Z18 1) u17 17)⟩,⟨(R u15 Z728 15),(R (R (R Z4526 u42 42) u96 96) u106 106),Z7773,(R u15 Z728 15)⟩,⟨Z1809,(R (R Z5430 u87 87) u90 90),Z1809,Z1809⟩,⟨(R u49 Z2706 49),Z6050,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u84 Z181 84),Z3647,Z7079,(R u84 Z181 84)⟩,⟨Z1037,(R Z4756 u72 72),Z1037,Z1037⟩,⟨(R u104 Z2010 104),(R Z5560 u90 90),(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u113 Z2955 113),Z6310,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u65 Z441 65),Z3847,Z7361,(R u65 Z441 65)⟩,⟨(R u18 Z1308 18),(R Z4966 u90 90),(R u18 Z1308 18),(R u18 Z1308 18)⟩,⟨Z2340,(R (R Z5723 u96 96) u102 102),Z2340,Z2340⟩,⟨(R u108 Z3117 108),Z6539,(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨(R u108 Z606 108),(R Z4134 u90 90),Z7642,(R u108 Z606 108)⟩,⟨Z1501,(R (R Z5106 u90 90) u102 102),Z1501,Z1501⟩,⟨(R u113 Z2528 113),(R (R Z5822 u42 42) u106 106),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 Z3248 127),Z6733,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩,⟨⟨⟨Z35,Z3501,Z6961,Z35⟩,⟨(R u79 Z750 79),(R (R (R Z4595 u42 42) u102 102) u106 106),Z7838,(R u79 Z750 79)⟩,⟨(R u104 Z1851 104),(R (R (R Z5488 u42 42) u87 87) u106 106),(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨Z2756,Z6090,Z2756,Z2756⟩⟩,⟨⟨(R u65 Z227 65),Z3701,Z7114,(R u65 Z227 65)⟩,⟨(R u86 Z1122 86),(R (R Z4822 u72 72) u90 90),(R u86 Z1122 86),(R u86 Z1122 86)⟩,⟨(R Z2107 u42 42),(R (R Z5585 u90 90) u120 120),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R Z2991 u42 42),Z6414,(R Z2991 u42 42),(R Z2991 u42 42)⟩⟩,⟨⟨Z486,Z3881,Z7434,Z486⟩,⟨Z1381,Z4987,Z1381,Z1381⟩,⟨Z2364,(R (R Z5750 u96 96) u120 120),Z2364,Z2364⟩,⟨(R u127 Z3164 127),Z6587,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z646 79),(R Z4178 u120 120),Z7666,(R u79 Z646 79)⟩,⟨(R u86 Z1546 86),Z5134,(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨(R u49 (R u18 Z2545 18) 49),(R (R (R Z5851 u42 42) u106 106) u120 120),(R u49 (R u18 Z2545 18) 49),(R u49 (R u18 Z2545 18) 49)⟩,⟨(R u63 Z3267 63),Z6790,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3557,Z6990,(R u65 Z70 65)⟩,⟨(R u79 Z785 79),(R (R (R Z4662 u42 42) u106 106) u120 120),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z1879,(R (R Z5518 u90 90) u120 120),Z1879,Z1879⟩,⟨(R u63 Z2811 63),Z6134,(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R Z271 u22 22),Z3749,Z7134,(R Z271 u22 22)⟩,⟨Z1254,(R (R (R Z4861 u42 42) u72 72) u106 106),Z1254,Z1254⟩,⟨(R u108 Z2223 108),(R (R Z5634 u42 42) u106 106),(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R u127 Z3045 127),Z6459,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u79 Z539 79),(R (R Z3994 u72 72) u90 90),Z7576,(R u79 Z539 79)⟩,⟨Z1407,Z5015,Z1407,Z1407⟩,⟨(R (R Z2400 u102 102) u106 106),(R (R Z5769 u42 42) u106 106),(R (R Z2400 u102 102) u106 106),(R (R Z2400 u102 102) u106 106)⟩,⟨Z3208,Z6627,Z3208,Z3208⟩⟩,⟨⟨Z690,(R Z4390 u90 90),Z7704,Z690⟩,⟨Z1659,Z5153,Z1659,Z1659⟩,⟨(R u49 Z2598 49),Z5958,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3321,Z6825,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3614,Z7024,(R u65 Z129 65)⟩,⟨(R (R Z941 u17 17) u20 20),Z4716,(R (R Z941 u17 17) u20 20),(R (R Z941 u17 17) u20 20)⟩,⟨Z1930,(R (R (R Z5539 u90 90) u96 96) u120 120),Z1930,Z1930⟩,⟨(R (R Z2885 u24 24) u40 40),Z6254,(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨Z364,Z3799,Z7168,Z364⟩,⟨Z1292,(R (R Z4898 u72 72) u120 120),Z1292,Z1292⟩,⟨(R u108 (R Z2290 u106 106) 108),(R (R (R Z5690 u42 42) u106 106) u120 120),(R u108 (R Z2290 u106 106) 108),(R u108 (R Z2290 u106 106) 108)⟩,⟨(R Z3095 u44 44),Z6499,(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨Z582,(R Z4042 u72 72),Z7609,Z582⟩,⟨Z1468,Z5050,Z1468,Z1468⟩,⟨(R u108 Z2493 108),(R (R (R Z5798 u42 42) u102 102) u106 106),(R u108 Z2493 108),(R u108 Z2493 108)⟩,⟨Z3225,Z6706,Z3225,Z3225⟩⟩,⟨⟨Z710,(R (R Z4444 u42 42) u106 106),Z7738,Z710⟩,⟨(R (R Z1759 u102 102) u106 106),(R (R Z5176 u42 42) u106 106),(R (R Z1759 u102 102) u106 106),(R (R Z1759 u102 102) u106 106)⟩,⟨Z2653,Z5999,Z2653,Z2653⟩,⟨Z3378,Z6847,Z3378,Z3378⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3463,Z6893,(R u65 Z22 65)⟩,⟨(R u15 Z734 15),(R Z4538 u96 96),Z7794,(R u15 Z734 15)⟩,⟨Z1814,(R (R (R Z5447 u42 42) u87 87) u106 106),Z1814,Z1814⟩,⟨(R u113 Z2727 113),Z6058,(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R Z189 u72 72),Z3663,Z7097,(R Z189 u72 72)⟩,⟨(R u86 Z1057 86),(R Z4764 u72 72),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨Z2029,(R Z5565 u90 90),Z2029,Z2029⟩,⟨Z2965,Z6334,Z2965,Z2965⟩⟩,⟨⟨(R u65 Z450 65),Z3858,Z7396,(R u65 Z450 65)⟩,⟨Z1344,(R (R Z4970 u90 90) u102 102),Z1344,Z1344⟩,⟨Z2344,(R (R (R Z5732 u42 42) u96 96) u106 106),Z2344,Z2344⟩,⟨(R u63 Z3127 63),Z6555,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u108 Z610 108),(R Z4146 u96 96),Z7648,(R u108 Z610 108)⟩,⟨Z1507,(R Z5111 u90 90),Z1507,Z1507⟩,⟨(R u113 Z2532 113),(R Z5829 u120 120),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u127 Z3252 127),Z6738,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3517,Z6972,(R u1 Z39 1)⟩,⟨(R u79 Z757 79),(R Z4606 u102 102),Z7849,(R u79 Z757 79)⟩,⟨(R u108 (R u104 Z1855 104) 108),(R (R (R Z5493 u42 42) u87 87) u106 106),(R u108 (R u104 Z1855 104) 108),(R u108 (R u104 Z1855 104) 108)⟩,⟨Z2767,Z6098,Z2767,Z2767⟩⟩,⟨⟨(R u65 Z238 65),Z3716,Z7118,(R u65 Z238 65)⟩,⟨(R Z1150 u24 24),(R (R (R Z4831 u42 42) u72 72) u106 106),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨(R Z2130 u106 106),(R (R (R Z5601 u42 42) u96 96) u106 106),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R Z3013 u90 90),Z6439,(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨(R (R Z508 u90 90) u106 106),(R Z3895 u72 72),Z7450,(R (R Z508 u90 90) u106 106)⟩,⟨Z1389,(R Z4993 u102 102),Z1389,Z1389⟩,⟨(R Z2371 u42 42),(R (R (R Z5754 u42 42) u102 102) u106 106),(R Z2371 u42 42),(R Z2371 u42 42)⟩,⟨Z3177,Z6595,Z3177,Z3177⟩⟩,⟨⟨(R u79 Z657 79),(R Z4320 u87 87),Z7684,(R u79 Z657 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5138 u96 96),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2549 49),Z5859,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨(R u63 Z3271 63),Z6809,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3575,Z6997,(R u1 Z91 1)⟩,⟨(R u113 (R u65 Z853 65) 113),(R (R Z4668 u42 42) u106 106),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1893,(R Z5522 u90 90),Z1893,Z1893⟩,⟨(R u63 Z2824 63),Z6146,(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R u86 Z290 86),Z3760,Z7141,(R u86 Z290 86)⟩,⟨(R Z1260 u17 17),(R (R Z4870 u72 72) u102 102),(R Z1260 u17 17),(R Z1260 u17 17)⟩,⟨Z2241,Z5643,Z2241,Z2241⟩,⟨(R u127 Z3056 127),Z6471,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4000 u72 72),Z7585,(R u79 Z550 79)⟩,⟨(R u84 Z1428 84),(R (R (R Z5022 u42 42) u102 102) u106 106),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R Z5773 u42 42) u106 106),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3212,Z6666,Z3212,Z3212⟩⟩,⟨⟨Z694,(R Z4398 u90 90),Z7710,Z694⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5161 u102 102),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2621 113),Z5970,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3326,Z6829,Z3326,Z3326⟩⟩⟩,⟨⟨⟨Z146,Z3618,Z7032,Z146⟩,⟨(R u88 (R u84 Z1001 84) 88),(R Z4726 u120 120),(R u88 (R u84 Z1001 84) 88),(R u88 (R u84 Z1001 84) 88)⟩,⟨Z1934,(R Z5543 u90 90),Z1934,Z1934⟩,⟨(R u49 Z2921 49),Z6270,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z3813,Z7172,(R (R Z378 u24 24) u40 40)⟩,⟨(R u18 Z1296 18),(R Z4907 u90 90),(R u18 Z1296 18),(R u18 Z1296 18)⟩,⟨Z2295,(R (R Z5708 u96 96) u102 102),Z2295,Z2295⟩,⟨(R u108 Z3100 108),Z6511,(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨(R Z589 u44 44),(R Z4068 u90 90),Z7627,(R Z589 u44 44)⟩,⟨Z1478,Z5056,Z1478,Z1478⟩,⟨(R u108 (R u104 Z2498 104) 108),(R Z5802 u102 102),(R u108 (R u104 Z2498 104) 108),(R u108 (R u104 Z2498 104) 108)⟩,⟨Z3229,Z6713,Z3229,Z3229⟩⟩,⟨⟨Z714,Z4466,Z7745,Z714⟩,⟨(R (R Z1763 u102 102) u106 106),(R Z5187 u120 120),(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨(R Z2670 u20 20),Z6015,(R Z2670 u20 20),(R Z2670 u20 20)⟩,⟨Z3395,Z6857,Z3395,Z3395⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3488,Z6899,(R u65 Z26 65)⟩,⟨(R u15 Z741 15),(R Z4550 u96 96),Z7805,(R u15 Z741 15)⟩,⟨Z1821,(R (R Z5460 u87 87) u96 96),Z1821,Z1821⟩,⟨(R u113 Z2738 113),Z6066,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3670,Z7104,(R u1 Z200 1)⟩,⟨(R u88 (R u86 Z1105 86) 88),(R (R Z4811 u72 72) u87 87),(R u88 (R u86 Z1105 86) 88),(R u88 (R u86 Z1105 86) 88)⟩,⟨(R (R u104 (R (R Z2080 u72 72) u102 102) 104) u120 120),(R (R (R Z5570 u42 42) u90 90) u106 106),(R (R u104 (R (R Z2080 u72 72) u102 102) 104) u120 120),(R (R u104 (R (R Z2080 u72 72) u102 102) 104) u120 120)⟩,⟨Z2978,Z6343,Z2978,Z2978⟩⟩,⟨⟨Z462,Z3864,Z7413,Z462⟩,⟨Z1356,(R Z4975 u90 90),Z1356,Z1356⟩,⟨Z2350,(R (R (R Z5736 u42 42) u96 96) u106 106),Z2350,Z2350⟩,⟨(R u63 Z3139 63),Z6563,(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨(R u15 Z619 15),Z4158,Z7652,(R u15 Z619 15)⟩,⟨Z1516,(R Z5116 u96 96),Z1516,Z1516⟩,⟨(R u113 Z2536 113),(R (R (R Z5840 u42 42) u106 106) u120 120),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u127 Z3257 127),Z6745,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z43 1) 18),Z3524,Z6979,(R u18 (R u1 Z43 1) 18)⟩,⟨(R u15 Z761 15),Z4630,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u108 Z1859 108),(R Z5509 u90 90),(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R Z2777 u22 22),Z6110,(R Z2777 u22 22),(R Z2777 u22 22)⟩⟩,⟨⟨Z249,Z3733,Z7124,Z249⟩,⟨Z1236,(R (R (R Z4842 u42 42) u72 72) u106 106),Z1236,Z1236⟩,⟨Z2135,(R Z5606 u96 96),Z2135,Z2135⟩,⟨(R (R Z3017 u90 90) u106 106),Z6446,(R (R Z3017 u90 90) u106 106),(R (R Z3017 u90 90) u106 106)⟩⟩,⟨⟨Z512,Z3943,Z7467,Z512⟩,⟨Z1394,(R (R (R Z5005 u42 42) u96 96) u106 106),Z1394,Z1394⟩,⟨Z2378,(R (R Z5758 u102 102) u120 120),Z2378,Z2378⟩,⟨Z3194,Z6614,Z3194,Z3194⟩⟩,⟨⟨Z669,(R Z4370 u90 90),Z7688,Z669⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5144 u96 96),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2569 113),(R Z5870 u120 120),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨(R u127 Z3291 127),Z6815,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3589,Z7006,(R u1 Z104 1)⟩,⟨(R (R (R u18 (R Z886 u17 17) 18) u20 20) u22 22),(R Z4682 u120 120),(R (R (R u18 (R Z886 u17 17) 18) u20 20) u22 22),(R (R (R u18 (R Z886 u17 17) 18) u20 20) u22 22)⟩,⟨Z1911,(R (R Z5529 u90 90) u120 120),Z1911,Z1911⟩,⟨(R (R Z2855 u87 87) u120 120),Z6159,(R (R Z2855 u87 87) u120 120),(R (R Z2855 u87 87) u120 120)⟩⟩,⟨⟨(R u15 Z305 15),Z3764,Z7146,(R u15 Z305 15)⟩,⟨Z1280,(R (R Z4880 u72 72) u120 120),Z1280,Z1280⟩,⟨(R u108 Z2276 108),(R Z5659 u96 96),(R u108 Z2276 108),(R u108 Z2276 108)⟩,⟨(R u127 Z3063 127),Z6483,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4018 u72 72),Z7594,(R u79 Z557 79)⟩,⟨(R (R Z1443 u90 90) u96 96),(R Z5027 u102 102),(R (R Z1443 u90 90) u96 96),(R (R Z1443 u90 90) u96 96)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z5784,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3216,Z6690,Z3216,Z3216⟩⟩,⟨⟨Z702,(R (R Z4410 u90 90) u120 120),Z7727,Z702⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5166,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2632 113),Z5983,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3341,Z6835,Z3341,Z3341⟩⟩⟩,⟨⟨⟨Z154,Z3633,Z7036,Z154⟩,⟨(R u84 Z1005 84),(R Z4738 u72 72),(R u84 Z1005 84),(R u84 Z1005 84)⟩,⟨Z1944,(R Z5550 u90 90),Z1944,Z1944⟩,⟨(R u49 Z2930 49),Z6282,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u1 Z414 1),Z3826,Z7330,(R u1 Z414 1)⟩,⟨Z1300,Z4917,Z1300,Z1300⟩,⟨Z2314,(R (R Z5714 u96 96) u120 120),Z2314,Z2314⟩,⟨Z3108,Z6523,Z3108,Z3108⟩⟩,⟨⟨Z594,(R (R Z4096 u42 42) u106 106),Z7632,Z594⟩,⟨Z1491,(R Z5092 u87 87),Z1491,Z1491⟩,⟨(R u49 Z2514 49),(R (R Z5811 u102 102) u120 120),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u63 Z3235 63),Z6721,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z718,(R (R Z4486 u42 42) u106 106),Z7756,Z718⟩,⟨Z1787,(R (R Z5419 u87 87) u90 90),Z1787,Z1787⟩,⟨(R u84 Z2683 84),Z6023,(R u84 Z2683 84),(R u84 Z2683 84)⟩,⟨Z3418,Z6878,Z3418,Z3418⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3439,Z6883,(R u1 Z9 1)⟩,⟨Z723,(R (R Z4518 u96 96) u102 102),Z7766,Z723⟩,⟨Z1797,(R (R (R (R Z5424 u42 42) u87 87) u90 90) u106 106),Z1797,Z1797⟩,⟨(R Z2694 u120 120),Z6039,(R Z2694 u120 120),(R Z2694 u120 120)⟩⟩,⟨⟨(R u84 Z175 84),Z3642,Z7067,(R u84 Z175 84)⟩,⟨(R u84 Z1016 84),(R Z4747 u72 72),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R u104 Z2006 104),(R (R (R Z5556 u90 90) u102 102) u120 120),(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R u113 Z2947 113),Z6291,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u65 Z434 65),Z3831,Z7343,(R u65 Z434 65)⟩,⟨(R u18 Z1305 18),(R (R (R Z4959 u42 42) u87 87) u106 106),(R u18 Z1305 18),(R u18 Z1305 18)⟩,⟨Z2330,(R (R Z5720 u96 96) u102 102),Z2330,Z2330⟩,⟨(R u108 Z3113 108),Z6534,(R u108 Z3113 108),(R u108 Z3113 108)⟩⟩,⟨⟨Z602,Z4114,Z7639,Z602⟩,⟨Z1497,(R Z5103 u90 90),Z1497,Z1497⟩,⟨(R u113 Z2525 113),(R (R Z5818 u42 42) u106 106),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u63 Z3242 63),Z6729,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3496,Z6945,(R u65 Z31 65)⟩,⟨(R u79 Z747 79),Z4582,Z7815,(R u79 Z747 79)⟩,⟨(R u108 Z1846 108),(R (R (R (R Z5474 u42 42) u87 87) u102 102) u106 106),(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨Z2750,Z6079,Z2750,Z2750⟩⟩,⟨⟨(R u65 Z221 65),Z3688,Z7109,(R u65 Z221 65)⟩,⟨(R u88 (R u86 Z1116 86) 88),(R (R (R Z4817 u72 72) u90 90) u102 102),(R u88 (R u86 Z1116 86) 88),(R u88 (R u86 Z1116 86) 88)⟩,⟨Z2102,(R Z5577 u90 90),Z2102,Z2102⟩,⟨(R Z2988 u42 42),Z6407,(R Z2988 u42 42),(R Z2988 u42 42)⟩⟩,⟨⟨(R Z483 u42 42),Z3878,Z7431,(R Z483 u42 42)⟩,⟨Z1370,Z4981,Z1370,Z1370⟩,⟨Z2358,(R (R Z5747 u96 96) u120 120),Z2358,Z2358⟩,⟨(R u127 Z3154 127),Z6578,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u15 Z634 15),Z4170,Z7663,(R u15 Z634 15)⟩,⟨(R u86 Z1534 86),(R Z5127 u96 96),(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨(R u49 Z2542 49),(R (R Z5848 u42 42) u106 106),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3264,Z6782,Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3542,Z6986,(R u65 Z65 65)⟩,⟨(R u15 Z766 15),(R (R Z4656 u42 42) u106 106),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1871,(R Z5515 u90 90),Z1871,Z1871⟩,⟨(R (R Z2800 u102 102) u120 120),Z6126,(R (R Z2800 u102 102) u120 120),(R (R Z2800 u102 102) u120 120)⟩⟩,⟨⟨Z262,Z3745,Z7129,Z262⟩,⟨Z1245,(R (R Z4857 u72 72) u96 96),Z1245,Z1245⟩,⟨(R u108 Z2217 108),(R Z5619 u102 102),(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u63 Z3031 63),Z6454,(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u15 Z524 15),(R Z3976 u72 72),Z7569,(R u15 Z524 15)⟩,⟨Z1401,(R Z5011 u96 96),Z1401,Z1401⟩,⟨(R Z2397 u106 106),Z5764,(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨Z3199,Z6622,Z3199,Z3199⟩⟩,⟨⟨Z682,(R (R Z4378 u90 90) u96 96),Z7696,Z682⟩,⟨Z1629,Z5149,Z1629,Z1629⟩,⟨(R Z2593 u82 82),Z5943,(R Z2593 u82 82),(R Z2593 u82 82)⟩,⟨Z3318,Z6820,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3601,Z7014,(R u65 Z126 65)⟩,⟨Z934,Z4706,Z934,Z934⟩,⟨(R Z1922 u102 102),(R (R Z5536 u90 90) u96 96),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R (R Z2882 u24 24) u40 40),Z6242,(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩⟩,⟨⟨(R u79 Z344 79),Z3774,Z7160,(R u79 Z344 79)⟩,⟨Z1287,(R (R (R Z4888 u42 42) u72 72) u106 106),Z1287,Z1287⟩,⟨(R u108 Z2287 108),(R Z5676 u102 102),(R u108 Z2287 108),(R u108 Z2287 108)⟩,⟨Z3089,Z6494,Z3089,Z3089⟩⟩,⟨⟨Z573,(R Z4030 u72 72),Z7602,Z573⟩,⟨Z1464,(R (R (R Z5039 u42 42) u106 106) u120 120),Z1464,Z1464⟩,⟨(R Z2478 u40 40),(R Z5791 u102 102),(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨Z3221,Z6699,Z3221,Z3221⟩⟩,⟨⟨Z707,(R Z4426 u96 96),Z7732,Z707⟩,⟨(R Z1736 u42 42),(R (R Z5173 u42 42) u106 106),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2645,Z5994,Z2645,Z2645⟩,⟨Z3359,Z6844,Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3456,Z6890,(R u65 Z19 65)⟩,⟨(R u15 Z730 15),(R (R (R Z4527 u42 42) u96 96) u106 106),Z7785,(R u15 Z730 15)⟩,⟨Z1810,(R (R Z5432 u87 87) u96 96),Z1810,Z1810⟩,⟨(R u49 Z2707 49),Z6051,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨Z182,Z3649,Z7081,Z182⟩,⟨Z1038,(R (R Z4757 u72 72) u96 96),Z1038,Z1038⟩,⟨(R u104 Z2013 104),(R Z5561 u90 90),(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨(R u113 Z2956 113),Z6311,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u65 Z446 65),Z3848,Z7369,(R u65 Z446 65)⟩,⟨Z1311,(R Z4967 u90 90),Z1311,Z1311⟩,⟨Z2341,(R (R Z5724 u96 96) u102 102),Z2341,Z2341⟩,⟨Z3119,Z6546,Z3119,Z3119⟩⟩,⟨⟨(R u108 Z607 108),Z4138,Z7643,(R u108 Z607 108)⟩,⟨Z1503,(R Z5107 u90 90),Z1503,Z1503⟩,⟨(R u113 Z2529 113),Z5823,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u127 Z3249 127),Z6735,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3503,Z6967,(R u1 Z36 1)⟩,⟨(R u79 Z751 79),(R (R (R Z4596 u42 42) u102 102) u106 106),Z7840,(R u79 Z751 79)⟩,⟨(R u108 Z1852 108),(R (R (R Z5490 u42 42) u87 87) u106 106),(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨Z2761,Z6091,Z2761,Z2761⟩⟩,⟨⟨(R u65 Z232 65),Z3703,Z7115,(R u65 Z232 65)⟩,⟨(R u86 (R Z1127 u82 82) 86),(R (R (R Z4823 u72 72) u90 90) u120 120),(R u86 (R Z1127 u82 82) 86),(R u86 (R Z1127 u82 82) 86)⟩,⟨(R Z2108 u42 42),(R Z5589 u102 102),(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨Z2992,Z6415,Z2992,Z2992⟩⟩,⟨⟨Z496,Z3884,Z7443,Z496⟩,⟨Z1382,(R Z4988 u120 120),Z1382,Z1382⟩,⟨Z2368,(R (R Z5751 u96 96) u120 120),Z2368,Z2368⟩,⟨(R u127 Z3165 127),Z6590,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z647 79),Z4182,Z7677,(R u79 Z647 79)⟩,⟨(R (R Z1549 u90 90) u96 96),(R Z5135 u120 120),(R (R Z1549 u90 90) u96 96),(R (R Z1549 u90 90) u96 96)⟩,⟨(R u49 Z2546 49),(R (R Z5852 u42 42) u106 106),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u63 Z3268 63),Z6792,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3559,Z6991,(R Z87 u82 82)⟩,⟨(R u79 Z788 79),(R (R (R Z4663 u42 42) u106 106) u120 120),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1885,(R Z5519 u90 90),Z1885,Z1885⟩,⟨(R u63 Z2814 63),Z6135,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R Z272 u22 22),Z3756,Z7135,(R Z272 u22 22)⟩,⟨(R Z1256 u17 17),(R Z4862 u72 72),(R Z1256 u17 17),(R Z1256 u17 17)⟩,⟨(R u108 Z2224 108),(R (R (R Z5635 u42 42) u106 106) u120 120),(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R u127 Z3049 127),Z6462,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u79 Z543 79),(R (R Z3995 u72 72) u90 90),Z7577,(R u79 Z543 79)⟩,⟨Z1410,(R Z5018 u120 120),Z1410,Z1410⟩,⟨(R u63 (R u15 Z2411 15) 63),(R (R Z5770 u42 42) u106 106),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3209,Z6659,Z3209,Z3209⟩⟩,⟨⟨Z691,(R (R (R Z4394 u42 42) u90 90) u106 106),Z7706,Z691⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5155,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2608 49),Z5959,(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3323,Z6826,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3615,Z7025,(R u65 Z130 65)⟩,⟨(R u84 Z951 84),Z4718,(R u84 Z951 84),(R u84 Z951 84)⟩,⟨Z1931,(R (R Z5540 u90 90) u96 96),Z1931,Z1931⟩,⟨Z2912,Z6255,Z2912,Z2912⟩⟩,⟨⟨(R Z375 u40 40),Z3800,Z7169,(R Z375 u40 40)⟩,⟨(R u18 Z1293 18),(R Z4899 u72 72),(R u18 Z1293 18),(R u18 Z1293 18)⟩,⟨(R u108 (R Z2291 u106 106) 108),(R (R Z5691 u42 42) u106 106),(R u108 (R Z2291 u106 106) 108),(R u108 (R Z2291 u106 106) 108)⟩,⟨(R Z3096 u44 44),Z6502,(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨Z586,(R Z4046 u72 72),Z7611,Z586⟩,⟨Z1469,(R Z5051 u120 120),Z1469,Z1469⟩,⟨(R u104 Z2494 104),(R (R (R (R Z5799 u42 42) u102 102) u106 106) u120 120),(R u104 Z2494 104),(R u104 Z2494 104)⟩,⟨Z3226,Z6707,Z3226,Z3226⟩⟩,⟨⟨Z711,Z4450,Z7739,Z711⟩,⟨(R (R Z1760 u102 102) u106 106),(R (R Z5177 u42 42) u106 106),(R (R Z1760 u102 102) u106 106),(R (R Z1760 u102 102) u106 106)⟩,⟨Z2659,Z6006,Z2659,Z2659⟩,⟨Z3380,Z6852,Z3380,Z3380⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3464,Z6895,(R u65 Z23 65)⟩,⟨(R u15 Z735 15),(R Z4539 u96 96),Z7795,(R u15 Z735 15)⟩,⟨Z1815,(R (R Z5454 u87 87) u96 96),Z1815,Z1815⟩,⟨(R u113 Z2731 113),Z6059,(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨Z194,Z3665,Z7098,Z194⟩,⟨(R u86 Z1058 86),(R Z4766 u72 72),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨(R u104 Z2061 104),(R (R (R Z5567 u42 42) u90 90) u106 106),(R u104 Z2061 104),(R u104 Z2061 104)⟩,⟨Z2966,Z6335,Z2966,Z2966⟩⟩,⟨⟨(R u65 Z452 65),Z3860,Z7397,(R u65 Z452 65)⟩,⟨Z1349,(R (R (R Z4972 u42 42) u90 90) u106 106),Z1349,Z1349⟩,⟨Z2345,(R (R (R Z5733 u42 42) u96 96) u106 106),Z2345,Z2345⟩,⟨(R u63 Z3128 63),Z6558,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u108 Z611 108),Z4152,Z7649,(R u108 Z611 108)⟩,⟨Z1510,(R (R Z5112 u90 90) u120 120),Z1510,Z1510⟩,⟨(R u113 Z2533 113),Z5831,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u127 Z3253 127),Z6739,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3519,Z6973,(R u1 Z40 1)⟩,⟨Z758,(R Z4614 u102 102),Z7850,Z758⟩,⟨(R u104 Z1856 104),(R Z5504 u87 87),(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨Z2774,Z6099,Z2774,Z2774⟩⟩,⟨⟨(R u65 Z239 65),Z3719,Z7119,(R u65 Z239 65)⟩,⟨(R Z1153 u24 24),(R (R Z4835 u72 72) u120 120),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R Z2131 u106 106),(R Z5602 u96 96),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R (R Z3014 u90 90) u106 106),Z6442,(R (R Z3014 u90 90) u106 106),(R (R Z3014 u90 90) u106 106)⟩⟩,⟨⟨(R (R Z509 u90 90) u106 106),Z3903,Z7452,(R (R Z509 u90 90) u106 106)⟩,⟨Z1390,(R (R Z4995 u42 42) u106 106),Z1390,Z1390⟩,⟨Z2372,(R Z5755 u102 102),Z2372,Z2372⟩,⟨Z3182,Z6598,Z3182,Z3182⟩⟩,⟨⟨(R u79 Z658 79),(R (R (R Z4342 u42 42) u87 87) u106 106),Z7685,(R u79 Z658 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5139 u96 96) u102 102),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 (R u18 Z2550 18) 49),Z5865,(R u49 (R u18 Z2550 18) 49),(R u49 (R u18 Z2550 18) 49)⟩,⟨(R u63 Z3272 63),Z6810,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3578,Z6998,(R u1 Z92 1)⟩,⟨(R u113 (R u65 Z856 65) 113),(R (R Z4670 u42 42) u106 106),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1894,(R (R Z5523 u90 90) u102 102),Z1894,Z1894⟩,⟨(R u63 Z2826 63),Z6147,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R (R Z295 u72 72) u102 102),Z3761,Z7142,(R (R Z295 u72 72) u102 102)⟩,⟨Z1273,(R (R Z4872 u72 72) u102 102),Z1273,Z1273⟩,⟨(R u108 Z2273 108),(R Z5650 u120 120),(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨(R u127 Z3057 127),Z6478,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4002 u72 72),Z7587,(R u79 Z551 79)⟩,⟨(R u84 Z1429 84),(R Z5023 u102 102),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u127 (R u79 Z2437 79) 127),Z5774,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3213,Z6667,Z3213,Z3213⟩⟩,⟨⟨Z695,(R Z4400 u90 90),Z7711,Z695⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5163 u102 102),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2622 113),Z5978,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3327,Z6830,Z3327,Z3327⟩⟩⟩,⟨⟨⟨Z148,Z3619,Z7033,Z148⟩,⟨(R u88 (R u84 Z1002 84) 88),Z4730,(R u88 (R u84 Z1002 84) 88),(R u88 (R u84 Z1002 84) 88)⟩,⟨Z1941,(R (R (R Z5544 u42 42) u90 90) u106 106),Z1941,Z1941⟩,⟨(R u49 Z2926 49),Z6271,(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z3814,Z7297,(R (R Z379 u24 24) u40 40)⟩,⟨(R u18 Z1297 18),Z4908,(R u18 Z1297 18),(R u18 Z1297 18)⟩,⟨Z2300,(R Z5709 u96 96),Z2300,Z2300⟩,⟨Z3101,Z6518,Z3101,Z3101⟩⟩,⟨⟨(R Z590 u44 44),(R Z4078 u96 96),Z7628,(R Z590 u44 44)⟩,⟨Z1479,(R (R Z5088 u87 87) u90 90),Z1479,Z1479⟩,⟨(R u49 Z2509 49),(R Z5803 u102 102),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u63 Z3232 63),Z6718,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z715,(R Z4470 u96 96),Z7746,Z715⟩,⟨Z1765,Z5188,Z1765,Z1765⟩,⟨(R Z2671 u20 20),Z6018,(R Z2671 u20 20),(R Z2671 u20 20)⟩,⟨Z3397,Z6860,Z3397,Z3397⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3489,Z6900,(R u65 Z27 65)⟩,⟨(R u79 Z742 79),Z4559,Z7806,(R u79 Z742 79)⟩,⟨Z1822,(R (R Z5462 u87 87) u96 96),Z1822,Z1822⟩,⟨(R u113 Z2739 113),Z6067,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u1 Z201 1),Z3680,Z7105,(R u1 Z201 1)⟩,⟨(R u88 (R u86 Z1106 86) 88),(R (R Z4813 u72 72) u90 90),(R u88 (R u86 Z1106 86) 88),(R u88 (R u86 Z1106 86) 88)⟩,⟨(R (R u104 (R Z2081 u72 72) 104) u120 120),(R (R (R Z5571 u42 42) u90 90) u106 106),(R (R u104 (R Z2081 u72 72) 104) u120 120),(R (R u104 (R Z2081 u72 72) 104) u120 120)⟩,⟨Z2980,Z6346,Z2980,Z2980⟩⟩,⟨⟨Z465,Z3866,Z7422,Z465⟩,⟨Z1361,(R (R Z4976 u90 90) u120 120),Z1361,Z1361⟩,⟨Z2351,(R (R (R Z5737 u42 42) u96 96) u106 106),Z2351,Z2351⟩,⟨(R u63 Z3140 63),Z6566,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z4162 u42 42) u106 106),Z7656,(R u15 Z621 15)⟩,⟨Z1519,Z5117,Z1519,Z1519⟩,⟨(R u113 Z2537 113),(R (R Z5843 u42 42) u106 106),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u127 Z3259 127),Z6746,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3525,Z6980,(R u1 Z44 1)⟩,⟨(R u15 Z762 15),(R Z4638 u120 120),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1860,(R (R Z5510 u90 90) u96 96),Z1860,Z1860⟩,⟨(R Z2778 u22 22),Z6111,(R Z2778 u22 22),(R Z2778 u22 22)⟩⟩,⟨⟨Z251,Z3735,Z7125,Z251⟩,⟨Z1238,(R (R Z4849 u72 72) u96 96),Z1238,Z1238⟩,⟨Z2189,(R (R Z5610 u42 42) u106 106),Z2189,Z2189⟩,⟨Z3018,Z6447,Z3018,Z3018⟩⟩,⟨⟨(R u15 Z513 15),Z3955,Z7487,(R u15 Z513 15)⟩,⟨Z1395,(R Z5007 u96 96),Z1395,Z1395⟩,⟨Z2384,(R Z5759 u102 102),Z2384,Z2384⟩,⟨Z3195,Z6615,Z3195,Z3195⟩⟩,⟨⟨Z671,(R Z4371 u90 90),Z7689,Z671⟩,⟨Z1618,(R (R Z5145 u96 96) u120 120),Z1618,Z1618⟩,⟨(R u113 Z2570 113),(R Z5872 u120 120),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨(R u127 Z3293 127),Z6816,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3591,Z7008,(R u65 Z115 65)⟩,⟨(R (R (R u18 (R Z887 u17 17) 18) u20 20) u22 22),Z4686,(R (R (R u18 (R Z887 u17 17) 18) u20 20) u22 22),(R (R (R u18 (R Z887 u17 17) 18) u20 20) u22 22)⟩,⟨Z1912,(R Z5531 u90 90),Z1912,Z1912⟩,⟨Z2860,Z6162,Z2860,Z2860⟩⟩,⟨⟨(R u15 Z308 15),Z3765,Z7148,(R u15 Z308 15)⟩,⟨(R Z1282 u90 90),(R Z4882 u72 72),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u108 Z2277 108),(R (R Z5660 u96 96) u120 120),(R u108 Z2277 108),(R u108 Z2277 108)⟩,⟨Z3068,Z6486,Z3068,Z3068⟩⟩,⟨⟨Z562,(R (R (R Z4022 u42 42) u72 72) u106 106),Z7596,Z562⟩,⟨Z1447,(R (R Z5029 u42 42) u106 106),Z1447,Z1447⟩,⟨Z2454,Z5785,Z2454,Z2454⟩,⟨Z3217,Z6691,Z3217,Z3217⟩⟩,⟨⟨Z703,(R (R Z4411 u90 90) u120 120),Z7728,Z703⟩,⟨Z1712,Z5167,Z1712,Z1712⟩,⟨(R u113 Z2633 113),Z5986,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3351,Z6836,Z3351,Z3351⟩⟩⟩,⟨⟨⟨Z159,Z3635,Z7055,Z159⟩,⟨(R u84 Z1006 84),(R (R Z4740 u72 72) u96 96),(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨Z1977,(R (R Z5551 u90 90) u102 102),Z1977,Z1977⟩,⟨(R u49 Z2932 49),Z6283,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u1 Z415 1),Z3827,Z7331,(R u1 Z415 1)⟩,⟨Z1301,Z4919,Z1301,Z1301⟩,⟨Z2318,(R Z5715 u96 96),Z2318,Z2318⟩,⟨(R u108 Z3109 108),Z6526,(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩,⟨⟨(R u108 Z595 108),Z4102,Z7633,(R u108 Z595 108)⟩,⟨Z1492,(R Z5094 u87 87),Z1492,Z1492⟩,⟨(R u49 Z2515 49),(R Z5812 u102 102),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u63 Z3237 63),Z6722,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z719,(R (R Z4488 u42 42) u106 106),Z7758,Z719⟩,⟨Z1788,(R (R (R Z5420 u87 87) u90 90) u96 96),Z1788,Z1788⟩,⟨Z2687,Z6026,Z2687,Z2687⟩,⟨Z3420,Z6879,Z3420,Z3420⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36399 ok36399)
