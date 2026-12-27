import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H3_R1_H1_R1_H3_R1_H2_R1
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
private def s23535 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 864791194952532022) (lf 90117) (lf 90117)) (node (lf 1433745) (lf 9150593952646429409308) (lf 1433745) (lf 1433745)) (node (lf 138003407790235) (lf 12818677796) (lf 138003407790235) (lf 138003407790235)) (node (lf 1056887) (lf 801731997700866086) (lf 1056887) (lf 1056887))) (node (node (lf 1171595) (lf 1135030262339436640) (lf 1171595) (lf 1171595)) (node (lf 32439015923739) (lf 7600923349557583544374) (lf 32439015923739) (lf 32439015923739)) (node (lf 1876069) (lf 122609640030276) (lf 1876069) (lf 1876069)) (node (lf 3375389) (lf 1044956066809086012) (lf 3375389) (lf 3375389))) (node (node (lf 963870385950048390) (lf 9150512881256066826256) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 4899528713) (lf 9298167925027583557696) (lf 4899528713) (lf 4899528713)) (node (lf 16175194319) (lf 1044909887320260616) (lf 16175194319) (lf 16175194319)) (lf 3211609)) (node (node (lf 6509830173) (lf 1080973869248479256) (lf 6509830173) (lf 6509830173)) (node (lf 794641) (lf 860268901815189512) (lf 794641) (lf 794641)) (node (lf 16577880247) (lf 990873288056537108) (lf 16577880247) (lf 16577880247)) (lf 927831143100301328))) (node (node (node (lf 1335435) (lf 927847087293972544) (lf 1335435) (lf 1335435)) (node (lf 16308953267) (lf 900825483422728232) (lf 16308953267) (lf 16308953267)) (node (lf 15101305051) (lf 91266713640998) (lf 15101305051) (lf 15101305051)) (node (lf 2056431) (lf 91266713354278) (lf 2056431) (lf 2056431))) (node (node (lf 9731956871) (lf 1080943082922508304) (lf 9731956871) (lf 9731956871)) (node (lf 516155) (lf 9150593966940080570422) (lf 516155) (lf 516155)) (node (lf 6912794663) (lf 108858027212870) (lf 6912794663) (lf 6912794663)) (node (lf 3375401) (lf 1044943972449714246) (lf 3375401) (lf 3375401))) (node (node (lf 10537361547) (lf 819740897712504856) (lf 10537361547) (lf 10537361547)) (node (lf 13490503816) (lf 9150566955237920948296) (lf 13490503816) (lf 13490503816)) (node (lf 1990771) (lf 801715505026449416) (lf 1990771) (lf 1990771)) (lf 3309923)) (node (node (lf 319523) (lf 1080987063388209176) (lf 319523) (lf 319523)) (node (lf 133605361377491) (lf 909832137216704520) (lf 133605361377491) (lf 133605361377491)) (node (lf 136905775554793) (lf 1098969576328445988) (lf 136905775554793) (lf 136905775554793)) (lf 113262784528408))) (node (node (node (lf 4765048839) (lf 1008916280780783688) (lf 4765048839) (lf 4765048839)) (node (lf 101717107957927) (lf 1117005965339246632) (lf 101717107957927) (lf 101717107957927)) (node (lf 1827035) (lf 105015306715186) (lf 1827035) (lf 1827035)) (node (lf 8657838145) (lf 4563894314) (lf 8657838145) (lf 8657838145))) (node (node (lf 5570207763) (lf 1080943082922639376) (lf 5570207763) (lf 5570207763)) (node (lf 565315) (lf 8265105217603160948794) (lf 565315) (lf 565315)) (node (lf 66527500509225) (lf 1044950575089516626) (lf 66527500509225) (lf 66527500509225)) (lf 3359035)) (node (node (lf 10537361557) (lf 123151745089560) (lf 10537361557) (lf 10537361557)) (node (lf 8634058124478159274122) (lf 9298140911126400680014) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16846315699) (lf 74774038937608) (lf 16846315699) (lf 16846315699)) (lf 3277173)) (node (node (lf 1035927981531652258) (lf 7379535384781250838556) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 135804116164807) (lf 1004400583371014164) (lf 135804116164807) (lf 135804116164807)) (node (lf 8389615675) (lf 120952453562404) (lf 8389615675) (lf 8389615675)) (lf 864780749122306076))) (node (node (node (lf 40134926082057) (lf 1080981569252753494) (lf 40134926082057) (lf 40134926082057)) (node (lf 66524816023607) (lf 7600923345159537033262) (lf 66524816023607) (lf 66524816023607)) (node (lf 1892581) (lf 1099000916973879352) (lf 1892581) (lf 1892581)) (node (lf 3211529) (lf 1098979471933341752) (lf 3211529) (lf 3211529))) (node (node (lf 1243008891726479364) (lf 7600923328666862616592) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 118210990497927) (lf 7896134310629814681664) (lf 118210990497927) (lf 118210990497927)) (node (lf 1117024664621449416) (lf 134153237332076) (lf 1117024664621449416) (lf 1117024664621449416)) (lf 3260741)) (node (node (lf 1319055) (lf 900822184887795736) (lf 1319055) (lf 1319055)) (node (lf 1071978770998051014) (lf 8855446081551400173658) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 16712114405) (lf 74774039166984) (lf 16712114405) (lf 16712114405)) (lf 3506557)) (node (node (lf 10920940896786378424328) (lf 8855337961075482624028) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 66526426767385) (lf 122607492284452) (lf 66526426767385) (lf 66526426767385)) (node (lf 68726792364093) (lf 111057922768932) (lf 68726792364093) (lf 68726792364093)) (lf 105564055535656)))) (node (node (node (node (lf 155659) (lf 1080963977066709046) (lf 155659) (lf 155659)) (node (lf 1974465) (lf 9298275991627431346204) (lf 1974465) (lf 1974465)) (node (lf 9224371956382669815962) (lf 134155384815652) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1007727) (lf 828753594928267302) (lf 1007727) (lf 1007727))) (node (node (lf 1187979) (lf 1135039058432458864) (lf 1187979) (lf 1187979)) (node (lf 104466155454618) (lf 9298023804341949300790) (lf 104466155454618) (lf 104466155454618)) (node (lf 7047258149) (lf 120952655151172) (lf 7047258149) (lf 7047258149)) (node (lf 3359007) (lf 1044943972181000260) (lf 3359007) (lf 3359007))) (node (node (lf 48932092846101) (lf 8855401004873196158992) (lf 48932092846101) (lf 48932092846101)) (node (lf 5973286981) (lf 7896134315027861192776) (lf 5973286981) (lf 5973286981)) (node (lf 16040911055) (lf 6789149491433807593480) (lf 16040911055) (lf 16040911055)) (lf 3391835)) (node (node (lf 4362346513) (lf 981897974504865816) (lf 4362346513) (lf 4362346513)) (node (lf 7583899665) (lf 1004393985495842824) (lf 7583899665) (lf 7583899665)) (node (lf 9150697582724241866934) (lf 990873289130475540) (lf 9150697582724241866934) (lf 9150697582724241866934)) (lf 1080953530431176720))) (node (node (node (lf 2483101701) (lf 1008911880586788928) (lf 2483101701) (lf 2483101701)) (node (lf 12416606357) (lf 1116998268757737512) (lf 12416606357) (lf 12416606357)) (node (lf 139103053766813) (lf 12818513962) (lf 139103053766813) (lf 139103053766813)) (node (lf 2023647) (lf 1044926379994939430) (lf 2023647) (lf 2023647))) (node (node (lf 11745222791) (lf 6862891436130552741904) (lf 11745222791) (lf 11745222791)) (node (lf 1564859) (lf 7600923351756606799930) (lf 1564859) (lf 1564859)) (node (lf 15638257863) (lf 122608834936902) (lf 15638257863) (lf 15638257863)) (lf 3260715)) (node (node (lf 14698111123) (lf 927827290380009496) (lf 14698111123) (lf 14698111123)) (node (lf 15570903176) (lf 9298167929425630068808) (lf 15570903176) (lf 15570903176)) (node (lf 7852679219) (lf 828737102253850632) (lf 7852679219) (lf 7852679219)) (lf 3309929)) (node (node (lf 1466531) (lf 1135039055815114776) (lf 1466531) (lf 1466531)) (node (lf 16443400341) (lf 105012487979016) (lf 16443400341) (lf 16443400341)) (node (lf 136905641238713) (lf 97861098684452) (lf 136905641238713) (lf 136905641238713)) (lf 123156241842200))) (node (node (node (lf 13355786375) (lf 1117002671837872200) (lf 13355786375) (lf 13355786375)) (node (lf 135802102669479) (lf 1135024762163740712) (lf 135802102669479) (lf 135802102669479)) (node (lf 6510321753) (lf 101161445654584) (lf 6510321753) (lf 6510321753)) (node (lf 17249050817) (lf 1098989367538040874) (lf 17249050817) (lf 17249050817))) (node (node (lf 12013707411) (lf 8855220860888101011472) (lf 12013707411) (lf 12013707411)) (node (lf 1663171) (lf 9150566947541339553850) (lf 1663171) (lf 1663171)) (node (lf 136905372803303) (lf 1099000918718709842) (lf 136905372803303) (lf 136905372803303)) (lf 3277117)) (node (node (lf 14832345237) (lf 900815587817930776) (lf 14832345237) (lf 14832345237)) (node (lf 6241738821) (lf 9150666037728258162766) (lf 6241738821) (lf 6241738821)) (node (lf 68727597867123) (lf 74772696825864) (lf 68727597867123) (lf 68727597867123)) (lf 3375481)) (node (node (lf 31338833174565) (lf 8855274910680699322396) (lf 31338833174565) (lf 31338833174565)) (node (lf 1108007568553951382) (lf 81370236354580) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16980599019) (lf 108856349327396) (lf 16980599019) (lf 16980599019)) (lf 963859940924637212))) (node (node (node (lf 79791760605869319544422404) (lf 1135024764781297750) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 35737953443865) (lf 9298059828740921819182) (lf 35737953443865) (lf 35737953443865)) (node (lf 1876131) (lf 122609640030268) (lf 1876131) (lf 1876131)) (node (lf 3522827) (lf 1044936275599753272) (lf 3522827) (lf 3522827))) (node (node (lf 1286293) (lf 9150449830861283524624) (lf 1286293) (lf 1286293)) (node (lf 8486466157489772093634) (lf 9150512907644345892928) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 16040943819) (lf 8559955857719852957704) (lf 16040943819) (lf 16040943819)) (lf 3211591)) (node (node (lf 1269903) (lf 1135009369000722456) (lf 1269903) (lf 1269903)) (node (lf 8781650092016033906830) (lf 9150666047623862812768) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 2072821) (lf 747678904554389524) (lf 2072821) (lf 2072821)) (lf 3506559)) (node (node (lf 10994736874783047434250) (lf 8043708243428550230044) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 1794139) (lf 14965768228) (lf 1794139) (lf 1794139)) (node (lf 114852675792889672121417788) (lf 1044956066809085988) (lf 114852675792889672121417788) (lf 114852675792889672121417788)) (lf 131952334995496)))) (node (node (node (node (lf 1204357) (lf 864793393975787578) (lf 1204357) (lf 1204357)) (node (lf 32439284424723) (lf 1080963973643681832) (lf 32439284424723) (lf 32439284424723)) (node (lf 53332555816989) (lf 91265841004582) (lf 53332555816989) (lf 53332555816989)) (node (lf 909407) (lf 8560118003799113007142) (lf 909407) (lf 909407))) (node (node (lf 1286277) (lf 819734300642705424) (lf 1286277) (lf 1286277)) (node (lf 35738222026781) (lf 9150485880549023481910) (lf 35738222026781) (lf 35738222026781)) (node (lf 7852564549) (lf 127558314950724) (lf 7852564549) (lf 7852564549)) (node (lf 3522847) (lf 115455969345604) (lf 3522847) (lf 3522847))) (node (node (lf 84628054252200188107210760) (lf 8855419019271705673744) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 48933166948361) (lf 9298086864632337252424) (lf 48933166948361) (lf 48933166948361)) (node (lf 1974385) (lf 8117315064743311228936) (lf 1974385) (lf 1974385)) (lf 3318163)) (node (node (lf 12953329821) (lf 1135020364117164056) (lf 12953329821) (lf 12953329821)) (node (lf 12470404365078690807826) (lf 1004403881100640264) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 66528306077785) (lf 91263491948580) (lf 66528306077785) (lf 66528306077785)) (lf 95668450738200))) (node (node (node (lf 4630814725) (lf 1116998271643877440) (lf 4630814725) (lf 4630814725)) (node (lf 12349489300) (lf 981894675969933352) (lf 12349489300) (lf 12349489300)) (node (lf 16980353181) (lf 105015306321970) (lf 16980353181) (lf 16980353181)) (node (lf 8658067577) (lf 8117477210822571278374) (lf 8658067577) (lf 8658067577))) (node (node (lf 1187857) (lf 7895909104260166680592) (lf 1187857) (lf 1187857)) (node (lf 11806208975238779568160) (lf 9150449853951027707962) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 16577781959) (lf 1004423676739420234) (lf 16577781959) (lf 16577781959)) (lf 3522863)) (node (node (lf 8043618171440365453450) (lf 1116978477548142616) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 129207314800843) (lf 8043744299713359953998) (lf 129207314800843) (lf 129207314800843)) (node (lf 7718199347) (lf 828737105475076104) (lf 7718199347) (lf 7718199347)) (lf 3260781)) (node (node (lf 10773348921001831055364) (lf 900805692213231644) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 134155184259220) (lf 1004423672310235144) (lf 134155184259220) (lf 134155184259220)) (node (lf 1153058410315284664) (lf 101160975794212) (lf 1153058410315284664) (lf 1153058410315284664)) (lf 131954482479128))) (node (node (node (lf 13355901063) (lf 1008919577168183374) (lf 13355901063) (lf 13355901063)) (node (lf 7010591510958326464662) (lf 1135026961187029032) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1153045214564941984) (lf 105015709204536) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 17248952545) (lf 990893079265771576) (lf 17248952545) (lf 17248952545))) (node (node (lf 12013756563) (lf 8264961079325340647440) (lf 12013756563) (lf 12013756563)) (node (lf 47834057990151) (lf 9298239979323086733370) (lf 47834057990151) (lf 47834057990151)) (node (lf 132506789388489) (lf 12818677848) (lf 132506789388489) (lf 132506789388489)) (lf 3408193)) (node (node (lf 778273) (lf 864791188308672536) (lf 778273) (lf 778273)) (node (lf 892997) (lf 9150566962934502342742) (lf 892997) (lf 892997)) (node (lf 1675407239156768868) (lf 1098953083654275080) (lf 1675407239156768868) (lf 1675407239156768868)) (lf 3473785)) (node (node (lf 57728185999399) (lf 7896071240443822080028) (lf 57728185999399) (lf 57728185999399)) (node (lf 66526963769431) (lf 105013293285396) (lf 66526963769431) (lf 66526963769431)) (node (lf 16846315707) (lf 127550328700964) (lf 16846315707) (lf 16846315707)) (lf 1008895937198424092))) (node (node (node (lf 900799099506311300) (lf 1080983768276009050) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 12953526455) (lf 8265123225404600696878) (lf 12953526455) (lf 12953526455)) (node (lf 1892515) (lf 7248535612) (lf 1892515) (lf 1892515)) (node (lf 3490065) (lf 111055641018428) (lf 3490065) (lf 3490065))) (node (node (lf 3691192343) (lf 8265042144118633463824) (lf 3691192343) (lf 3691192343)) (node (lf 8486466157489704943750) (lf 8855401031261475225664) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 13429788193594314408036) (lf 828737101985251336) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3162451)) (node (node (lf 1564823) (lf 1008911876090232856) (lf 1564823) (lf 1564823)) (node (lf 647185) (lf 105012488036360) (lf 647185) (lf 647185)) (node (lf 8121147447) (lf 8117315071340380995604) (lf 8121147447) (lf 8121147447)) (lf 734172510832263184)) (node (node (lf 61026049810471) (lf 9298086840443081441308) (lf 61026049810471) (lf 61026049810471)) (node (lf 104576584825607806998102042) (lf 108864469516324) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 141304224719069) (lf 134148204101668) (lf 141304224719069) (lf 141304224719069)) (lf 837765199141748782)))) (node (node (node (node (lf 1204359) (lf 1008908582051905594) (lf 1204359) (lf 1204359)) (node (lf 11289920813158002606098) (lf 900822184887795752) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 8389402717) (lf 122606687289382) (lf 8389402717) (lf 8389402717)) (node (lf 2105583) (lf 909818389160493094) (lf 2105583) (lf 2105583))) (node (node (lf 5301723147) (lf 927820693310210064) (lf 5301723147) (lf 5301723147)) (node (lf 1423205656265465914) (lf 9150512902146787754038) (lf 1423205656265465914) (lf 1423205656265465914)) (node (lf 16376463589) (lf 134153237332036) (lf 16376463589) (lf 16376463589)) (node (lf 3260709) (lf 127550597431364) (lf 3260709) (lf 3260709))) (node (node (lf 3959660571) (lf 9150666003643397701648) (lf 3959660571) (lf 3959660571)) (node (lf 7047028745) (lf 9150548940839411433544) (lf 7047028745) (lf 7047028745)) (node (lf 13577380161132323242088) (lf 74770817564680) (lf 13577380161132323242088) (lf 13577380161132323242088)) (lf 3490145)) (node (node (lf 15101075617) (lf 1117010363385823256) (lf 15101075617) (lf 15101075617)) (node (lf 16309215443) (lf 74773166587912) (lf 16309215443) (lf 16309215443)) (node (lf 113643749955258445950812216) (lf 91265370996772) (lf 113643749955258445950812216) (lf 113643749955258445950812216)) (lf 105564055535640))) (node (node (node (lf 1105927) (lf 963880277192015907) (lf 1105927) (lf 1105927)) (node (lf 1499191) (lf 1135017065582231592) (lf 1499191) (lf 1499191)) (node (lf 778331) (lf 945860937054306354) (lf 778331) (lf 778331)) (node (lf 8658034801) (lf 8560280133385698639910) (lf 8658034801) (lf 8658034801))) (node (node (lf 1187977) (lf 900799095143464976) (lf 1187977) (lf 1187977)) (node (lf 11806492703664705568800) (lf 8855337977568157040698) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 62129454243881) (lf 111057922941002) (lf 62129454243881) (lf 62129454243881)) (lf 3309875)) (node (node (lf 85837127663781805736280084) (lf 109955994943512) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1053962173398212802) (lf 9298122896727891165262) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 16443662515) (lf 909801896486076424) (lf 16443662515) (lf 16443662515)) (lf 3482023)) (node (node (lf 88859811120685952352403462) (lf 1116978477548240924) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 48934106587207) (lf 1098983321566609416) (lf 48934106587207) (lf 48934106587207)) (node (lf 2056315) (lf 1098979471933243428) (lf 2056315) (lf 2056315)) (lf 89620666974236))) (node (node (node (lf 22541666164743) (lf 981902377450422358) (lf 22541666164743) (lf 22541666164743)) (node (lf 9076653868811560468630) (lf 1117024657037197352) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 942181) (lf 1044936275599810616) (lf 942181) (lf 942181)) (node (lf 3162371) (lf 101160975892536) (lf 3162371) (lf 3162371))) (node (node (lf 1220629) (lf 7084387473004291375120) (lf 1220629) (lf 1220629)) (node (lf 118211393167559) (lf 8265042170506912530496) (lf 118211393167559) (lf 118211393167559)) (node (lf 1117024664621465828) (lf 120953527591004) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3522881)) (node (node (lf 778263) (lf 1080963973643681816) (lf 778263) (lf 778263)) (node (lf 5302214727) (lf 9298167937122211463254) (lf 5302214727) (lf 5302214727)) (node (lf 2007283) (lf 909801898767892488) (lf 2007283) (lf 2007283)) (lf 3219847)) (node (node (lf 57727112224777) (lf 9298023790048298139676) (lf 57727112224777) (lf 57727112224777)) (node (lf 66526426882073) (lf 122605479493652) (lf 66526426882073) (lf 66526426882073)) (node (lf 9298289549712696230074) (lf 1044943972181000228) (lf 9298289549712696230074) (lf 9298289549712696230074)) (lf 1134996726765027356))) (node (node (node (lf 1138699) (lf 1080987066810892384) (lf 1138699) (lf 1138699)) (node (lf 136352328261814) (lf 9298239972726016966702) (lf 136352328261814) (lf 136352328261814)) (node (lf 1990851) (lf 111057050353732) (lf 1990851) (lf 1990851)) (node (lf 3326229) (lf 108857557303356) (lf 3326229) (lf 3326229))) (node (node (lf 14429642899) (lf 7896134284241535614992) (lf 14429642899) (lf 14429642899)) (node (lf 57729259987013) (lf 9150566950839874437184) (lf 57729259987013) (lf 57729259987013)) (node (lf 7449927727) (lf 909801896485879816) (lf 7449927727) (lf 7449927727)) (lf 3424599)) (node (node (lf 8191210140627507527822) (lf 927851479636181016) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 794697) (lf 122609640030271) (lf 794697) (lf 794697)) (node (lf 16712130791) (lf 81368424349716) (lf 16712130791) (lf 16712130791)) (lf 837759150552727568)) (node (node (lf 11745419407) (lf 9298122869240100470812) (lf 11745419407) (lf 11745419407)) (node (lf 138003542139083) (lf 122609640030244) (lf 138003542139083) (lf 138003542139083)) (node (lf 140754468946140) (lf 990883183660974118) (lf 140754468946140) (lf 140754468946140)) (lf 1080959579020197934))))) (node (node (node (node (node (lf 155653) (lf 878307492667850806) (lf 155653) (lf 155653)) (node (lf 1974447) (lf 9298167905236374257692) (lf 1974447) (lf 1974447)) (node (lf 9224371956933029675210) (lf 7248535588) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 1056879) (lf 7453286337776762372134) (lf 1056879) (lf 1056879))) (node (node (lf 1269899) (lf 1135030264486920288) (lf 1269899) (lf 1269899)) (node (lf 67623924949035) (lf 8265006136212335362102) (lf 67623924949035) (lf 67623924949035)) (node (lf 7315726437) (lf 12818513988) (lf 7315726437) (lf 7315726437)) (node (lf 3391773) (lf 120953527566396) (lf 3391773) (lf 3391773))) (node (node (lf 31338296188949) (lf 9298086833846011674640) (lf 31338296188949) (lf 31338296188949)) (node (lf 57730333745223) (lf 9150666030031676768320) (lf 57730333745223) (lf 57730333745223)) (node (lf 16175194287) (lf 74774038741000) (lf 16175194287) (lf 16175194287)) (lf 3277145)) (node (node (lf 2214797329) (lf 1117002666804314136) (lf 2214797329) (lf 2214797329)) (node (lf 925713) (lf 1004384089891045384) (lf 925713) (lf 925713)) (node (lf 16577781975) (lf 81371108769812) (lf 16577781975) (lf 16577781975)) (lf 963877532305375248))) (node (node (node (lf 1597579) (lf 927848738507571264) (lf 1597579) (lf 1597579)) (node (lf 12550824083) (lf 927847081589604392) (lf 12550824083) (lf 12550824083)) (node (lf 123709890977949) (lf 1099000915765919782) (lf 123709890977949) (lf 123709890977949)) (node (lf 2056415) (lf 909818389160558630) (lf 2056415) (lf 2056415))) (node (node (lf 13892722831) (lf 1116971880478343184) (lf 13892722831) (lf 13892722831)) (node (lf 516151) (lf 9150666024534118629430) (lf 516151) (lf 516151)) (node (lf 108203214782563847118569510) (lf 122608834773062) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (node (lf 3424553) (lf 120953527566424) (lf 3424553) (lf 3424553))) (node (node (lf 12550643867) (lf 837755296490422296) (lf 12550643867) (lf 12550643867)) (node (lf 127556839325832) (lf 9298140907827865796680) (lf 127556839325832) (lf 127556839325832)) (node (lf 7986913395) (lf 8117369107938839773192) (lf 7986913395) (lf 7986913395)) (lf 3539303)) (node (node (lf 352291) (lf 1117015860944044056) (lf 352291) (lf 352291)) (node (lf 8929206034056095482002) (lf 909801897895477256) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 136905775456441) (lf 4026875940) (lf 136905775456441) (lf 136905775456441)) (lf 117658683621400))) (node (node (node (lf 9597689991) (lf 1080973869248479267) (lf 9597689991) (lf 9597689991)) (node (lf 101717107957911) (lf 1008923970718318632) (lf 101717107957911) (lf 101717107957911)) (node (lf 1827031) (lf 1099000916571226162) (lf 1827031) (lf 1827031)) (node (lf 17249050873) (lf 111055640952874) (lf 17249050873) (lf 17249050873))) (node (node (lf 5570453523) (lf 1116971880478474256) (lf 5570453523) (lf 5570453523)) (node (lf 581699) (lf 9150548933142830039098) (lf 581699) (lf 581699)) (node (lf 108807751488355205487820872) (lf 115461539594322) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (lf 3391803)) (node (node (lf 14832345243) (lf 131948911853592) (lf 14832345243) (lf 14832345243)) (node (lf 614469) (lf 8855446074954330406990) (lf 614469) (lf 614469)) (node (lf 16309182643) (lf 891787497708224520) (lf 16309182643) (lf 16309182643)) (lf 3309941)) (node (node (lf 1035923583015338118) (lf 7600896313666168111132) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 135804116066455) (lf 1004403881905946644) (lf 135804116066455) (lf 135804116066455)) (node (lf 8255332443) (lf 127550328635428) (lf 8255332443) (lf 8255332443)) (lf 900809546141335580))) (node (node (node (lf 79790579942186610048679940) (lf 1080981571400237142) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 31339772715033) (lf 7896107279136445759534) (lf 31339772715033) (lf 31339772715033)) (node (lf 1925349) (lf 12818350140) (lf 1925349) (lf 1925349)) (node (lf 3260681) (lf 891813887195267128) (lf 3260681) (lf 3260681))) (node (node (lf 1243008891927830532) (lf 7896071233846752313360) (lf 1243008891927830532) (lf 1243008891927830532)) (node (lf 127008023109831) (lf 8043708263219759530048) (lf 127008023109831) (lf 127008023109831)) (node (lf 7315742795) (lf 134148204101727) (lf 7315742795) (lf 7315742795)) (lf 3293509)) (node (node (lf 1564833) (lf 963872580610506776) (lf 1564833) (lf 1564833)) (node (lf 999912930287337614) (lf 9150593986731289870426) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 16712114405) (lf 8560280116893024223240) (lf 16712114405) (lf 16712114405)) (lf 3539325)) (node (node (lf 32438747488267) (lf 9150485866255372320796) (lf 32438747488267) (lf 32438747488267)) (node (lf 12691900407449987498056) (lf 105015708942372) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 114852675792889672658419804) (lf 1044950569250865188) (lf 114852675792889672658419804) (lf 114852675792889672658419804)) (lf 109964249595944)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1116992774085738550) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1974417) (lf 864791188308672552) (lf 1974417) (lf 1974417)) (node (lf 1810525) (lf 801731999512805414) (lf 1810525) (lf 1810525)) (node (lf 1007711) (lf 828753595465138214) (lf 1007711) (lf 1007711))) (node (node (lf 1286283) (lf 1135043458626453624) (lf 1286283) (lf 1286283)) (node (lf 137451705688242) (lf 7896107283534492270646) (lf 137451705688242) (lf 137451705688242)) (node (lf 7852630117) (lf 122610311200836) (lf 7852630117) (lf 7852630117)) (node (lf 3408159) (lf 108858899480644) (lf 3408159) (lf 3408159))) (node (node (lf 48932092846089) (lf 9150548910053085855760) (lf 48932092846089) (lf 48932092846089)) (node (lf 7047028805) (lf 8043708267617806041160) (lf 7047028805) (lf 7047028805)) (node (lf 16040911023) (lf 747672308961034248) (lf 16040911023) (lf 16040911023)) (lf 3473755)) (node (node (lf 6509830161) (lf 1008919572671741976) (lf 6509830161) (lf 6509830161)) (node (lf 7584096273) (lf 105012487602184) (lf 7584096273) (lf 7584096273)) (node (lf 2039929) (lf 91262283989028) (lf 2039929) (lf 2039929)) (lf 1116982327450206224))) (node (node (node (lf 4630585349) (lf 1008913531800387648) (lf 4630585349) (lf 4630585349)) (node (lf 16443187379) (lf 1135012667535654952) (lf 16443187379) (lf 16443187379)) (node (lf 16980386013) (lf 134153237332010) (lf 16980386013) (lf 16980386013)) (node (lf 2023615) (lf 91266713419814) (lf 2023615) (lf 2023615))) (node (node (lf 13892706439) (lf 7084252365015470014480) (lf 13892706439) (lf 13892706439)) (node (lf 1564855) (lf 8043645209526441345082) (lf 1564855) (lf 1564855)) (node (lf 15638257831) (lf 1098987173548294214) (lf 15638257831) (lf 15638257831)) (lf 3359023)) (node (node (lf 12550627467) (lf 981870486713761816) (lf 12550627467) (lf 12550627467)) (node (lf 1663051) (lf 9150666034429723279432) (lf 1663051) (lf 1663051)) (node (lf 7986896979) (lf 828737102790721544) (lf 7986896979) (lf 7986896979)) (lf 3342697)) (node (node (lf 1315073083908046852) (lf 1135043453861691416) (lf 1315073083908046852) (lf 1315073083908046852)) (node (lf 16443482261) (lf 74773166751752) (lf 16443482261) (lf 16443482261)) (node (lf 141303956185273) (lf 1044932977064558628) (lf 141303956185273) (lf 141303956185273)) (lf 123151745310744))) (node (node (node (lf 11208351879) (lf 1135017068199903304) (lf 11208351879) (lf 11208351879)) (node (lf 135802102669463) (lf 1008926169741606952) (lf 135802102669463) (lf 135802102669463)) (node (lf 106390194929471084095537184) (lf 122607895085112) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 17249018097) (lf 1044932977064706098) (lf 17249018097) (lf 17249018097))) (node (node (lf 14161191059) (lf 9150368766067990708240) (lf 14161191059) (lf 14161191059)) (node (lf 1728707) (lf 9298140900131284402234) (lf 1728707) (lf 1728707)) (node (lf 132506789404873) (lf 120959097602136) (lf 132506789404873) (lf 132506789404873)) (lf 3326269)) (node (node (lf 990879889489084564) (lf 963865983540641816) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 7315480645) (lf 9298276019115222040654) (lf 7315480645) (lf 7315480645)) (node (lf 1675407239156768882) (lf 990866690986770440) (lf 1675407239156768882) (lf 1675407239156768882)) (lf 3408249)) (node (node (lf 22542605918217) (lf 9150422815860589019164) (lf 22542605918217) (lf 22542605918217)) (node (lf 1108007568553853078) (lf 122605479165972) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 16980599003) (lf 111055641018404) (lf 16980599003) (lf 16980599003)) (lf 963877533110681628))) (node (node (node (lf 110510650499207) (lf 1135024766928781398) (lf 110510650499207) (lf 110510650499207)) (node (lf 66524816023593) (lf 8265069182209072152622) (lf 66524816023593) (lf 66524816023593)) (node (lf 1925351) (lf 12818513980) (lf 1925351) (lf 1925351)) (node (lf 3375377) (lf 101162318233656) (lf 3375377) (lf 3375377))) (node (node (lf 1220741) (lf 9298023783451228373008) (lf 1220741) (lf 1220741)) (node (lf 7896134315035445444742) (lf 9298086860234290741312) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 16846250187) (lf 747672307484622856) (lf 16846250187) (lf 16846250187)) (lf 3260743)) (node (node (lf 1564827) (lf 900825483422728216) (lf 1564827) (lf 1564827)) (node (lf 647241) (lf 9298240000213807661152) (lf 647241) (lf 647241)) (node (lf 2007269) (lf 828743699055018004) (lf 2007269) (lf 2007269)) (lf 3539327)) (node (node (lf 10994736881380117200906) (lf 8265069172313467502620) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 104575551798932480008470554) (lf 12818350116) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 114852565098911132447113276) (lf 120953527566372) (lf 114852565098911132447113276) (lf 114852565098911132447113276)) (lf 136350381572136)))) (node (node (node (node (lf 1335429) (lf 878307492936286266) (lf 1335429) (lf 1335429)) (node (lf 63225878470707) (lf 1116992771199516712) (lf 63225878470707) (lf 63225878470707)) (node (lf 8389369947) (lf 122606687125542) (lf 8389369947) (lf 8389369947)) (node (lf 115457138689183988937637950) (lf 828753598149492774) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 85771571773572) (lf 837748699420622864) (lf 85771571773572) (lf 85771571773572)) (node (lf 68723839311931) (lf 9298059833138968330294) (lf 68723839311931) (lf 68723839311931)) (node (lf 7852564517) (lf 12818677828) (lf 7852564517) (lf 7852564517)) (node (lf 3178789) (lf 120952453791812) (lf 3178789) (lf 3178789))) (node (node (lf 84628054252200188107194376) (lf 8855446040869469945872) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 57729259970569) (lf 8043744296414825070664) (lf 57729259970569) (lf 57729259970569)) (node (lf 7584211053) (lf 8560036922513145774088) (lf 7584211053) (lf 7584211053)) (lf 3375457)) (node (node (lf 15100813469) (lf 981902372551442456) (lf 15100813469) (lf 15100813469)) (node (lf 12470512451469747699730) (lf 105012487749640) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 66528305946681) (lf 91264028819492) (lf 66528305946681) (lf 66528305946681)) (lf 100066497314840))) (node (node (node (lf 1122437) (lf 1116999922857476160) (lf 1122437) (lf 1122437)) (node (lf 16376070322) (lf 1008916274136809512) (lf 16376070322) (lf 16376070322)) (node (lf 1135030266232520860) (lf 105015306387506) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 8658067569) (lf 909818391442309158) (lf 8658067569) (lf 8658067569))) (node (node (lf 1140973577) (lf 9297861653864642740240) (lf 1140973577) (lf 1140973577)) (node (lf 11806492703664705601592) (lf 9298023806540972556346) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 16577781927) (lf 1044946177043005514) (lf 16577781927) (lf 16577781927)) (lf 3162419)) (node (node (lf 1286173) (lf 1134992876326060056) (lf 1286173) (lf 1286173)) (node (lf 120410416439435) (lf 8265105228598277226574) (lf 120410416439435) (lf 120410416439435)) (node (lf 16577896691) (lf 9002839845076273135624) (lf 16577896691) (lf 16577896691)) (lf 3285391)) (node (node (lf 1315106069256880132) (lf 981870486713860124) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 16376283284) (lf 1044940126038065160) (lf 16376283284) (lf 16376283284)) (node (lf 1121531563521933496) (lf 990893079265738788) (lf 1121531563521933496) (lf 1121531563521933496)) (lf 136347495194648))) (node (node (node (lf 13356032135) (lf 1008919579315667022) (lf 13356032135) (lf 13356032135)) (node (lf 9076653869361651925158) (lf 1080987063388209192) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1153045214564941984) (lf 101161445818424) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 17248952513) (lf 1044936275599523896) (lf 17248952513) (lf 17248952513))) (node (node (lf 14161240211) (lf 8855256889685120040976) (lf 14161240211) (lf 14161240211)) (node (lf 98531217821735768226848834) (lf 9298276008120105762874) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 136904835899593) (lf 7248535640) (lf 136904835899593) (lf 136904835899593)) (lf 3440961)) (node (node (lf 221199) (lf 900819985864507416) (lf 221199) (lf 221199)) (node (lf 893021) (lf 9298140915524447191126) (lf 893021) (lf 893021)) (node (lf 139104933028083) (lf 891787498916200456) (lf 139104933028083) (lf 139104933028083)) (lf 3506553)) (node (node (lf 57727112241161) (lf 8265006121918684200988) (lf 57727112241161) (lf 57727112241161)) (node (lf 53332287348761) (lf 81370236518420) (lf 53332287348761) (lf 53332287348761)) (node (lf 16846250203) (lf 7248314404) (lf 16846250203) (lf 16846250203)) (lf 1008913529384468508))) (node (node (node (lf 109960357789828) (lf 1117012567442522202) (lf 109960357789828) (lf 109960357789828)) (node (lf 16711622839) (lf 8855446057362144362542) (lf 16711622839) (lf 16711622839)) (node (lf 1990891) (lf 108864469516356) (lf 1990891) (lf 1990891)) (node (lf 3178773) (lf 5906137148) (lf 3178773) (lf 3178773))) (node (node (lf 5838675991) (lf 8855337954478412857360) (lf 5838675991) (lf 5838675991)) (node (lf 1646665) (lf 9150548936441364922432) (lf 1646665) (lf 1646665)) (node (lf 7584211023) (lf 74770817515528) (lf 7584211023) (lf 7584211023)) (lf 3277139)) (node (node (lf 1826967) (lf 1080969471201902616) (lf 1826967) (lf 1826967)) (node (lf 7584096335) (lf 122606687084582) (lf 7584096335) (lf 7584096335)) (node (lf 7986798647) (lf 8560036929110215540756) (lf 7986798647) (lf 7986798647)) (lf 89619861667856)) (node (node (lf 11142112669538808283150) (lf 8043744272225569259548) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 121510733439179) (lf 122608834625572) (lf 121510733439179) (lf 121510733439179)) (node (lf 1153060609606975708) (lf 91263491981350) (lf 1153060609606975708) (lf 1153060609606975708)) (lf 864786796906020910)))) (node (node (node (node (lf 1335431) (lf 1080966176089964602) (lf 1335431) (lf 1335431)) (node (lf 11289920815357025861650) (lf 1008908577555300392) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 6510321693) (lf 1004423674323501094) (lf 6510321693) (lf 6510321693)) (node (lf 2105567) (lf 91265371176998) (lf 2105567) (lf 2105567))) (node (node (lf 3154239495) (lf 963849490866044944) (lf 3154239495) (lf 3154239495)) (node (lf 1423205656064114716) (lf 8265105215404137693238) (lf 1423205656064114716) (lf 1423205656064114716)) (node (lf 1892455) (lf 134148203995204) (lf 1892455) (lf 1892455)) (node (lf 3309861) (lf 1099005860212703300) (lf 3309861) (lf 3309861))) (node (node (lf 6107144219) (lf 9298239956233342550032) (lf 6107144219) (lf 6107144219)) (node (lf 57730333745161) (lf 9298122893429356281928) (lf 57730333745161) (lf 57730333745161)) (node (lf 16175194345) (lf 74771354435592) (lf 16175194345) (lf 16175194345)) (lf 3514795)) (node (node (lf 1008911880453062800) (lf 1135024762163740696) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 14430134419) (lf 122604673859592) (lf 14430134419) (lf 14430134419)) (node (lf 113643491687329514818043960) (lf 990883183660941348) (lf 113643491687329514818043960) (lf 113643491687329514818043960)) (lf 107215269134360))) (node (node (node (lf 2617319431) (lf 963880284506996808) (lf 2617319431) (lf 2617319431)) (node (lf 31339772796967) (lf 963883575726948392) (lf 31339772796967) (lf 31339772796967)) (node (lf 778327) (lf 1004418177570586674) (lf 778327) (lf 778327)) (node (lf 8658034785) (lf 9003001991155533185062) (lf 8658034785) (lf 8658034785))) (node (node (lf 1319057) (lf 927820693310341136) (lf 1319057) (lf 1319057)) (node (lf 12953526433) (lf 9298059835337991585850) (lf 12953526433) (lf 12953526433)) (node (lf 66528037642313) (lf 122609103372362) (lf 66528037642313) (lf 66528037642313)) (lf 3359031)) (node (node (lf 10478164998020239958042) (lf 113254932480024) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 981897982089117834) (lf 8265123242996786741326) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16577880275) (lf 74772696760328) (lf 16577880275) (lf 16577880275)) (lf 3539313)) (node (node (lf 100617059360903) (lf 1134992876326158364) (lf 100617059360903) (lf 100617059360903)) (node (lf 48934106488855) (lf 1099000913752653832) (lf 48934106488855) (lf 48934106488855)) (node (lf 8389615731) (lf 4563894308) (lf 8389615731) (lf 8389615731)) (lf 783715955829489692))) (node (node (node (lf 22541666230281) (lf 981902379597906006) (lf 22541666230281) (lf 22541666230281)) (node (lf 1515577) (lf 1135039055815114792) (lf 1515577) (lf 1515577)) (node (lf 876647) (lf 105015709368376) (lf 876647) (lf 876647)) (node (lf 3187075) (lf 990893079265837112) (lf 3187075) (lf 3187075))) (node (node (lf 10182728842672787832836) (lf 7379535378184181071888) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 127007486189767) (lf 8855337980866691924032) (lf 127007486189767) (lf 127007486189767)) (node (lf 1080992019110461640) (lf 127556167499880) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3547567)) (node (node (lf 86441664369572614215221262) (lf 1116992771199516696) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 7449731143) (lf 9150666042126304673878) (lf 7449731143) (lf 7449731143)) (node (lf 139104933028069) (lf 945830695786921992) (lf 139104933028069) (lf 139104933028069)) (lf 3391869)) (node (node (lf 57728185999369) (lf 7600959364060951412764) (lf 57728185999369) (lf 57728185999369)) (node (lf 66526963769417) (lf 1099000914557960212) (lf 66526963769417) (lf 66526963769417)) (node (lf 2072701) (lf 111056580591652) (lf 2072701) (lf 2072701)) (lf 1135014318951071772))) (node (node (node (lf 5033287691) (lf 1080987068958376032) (lf 5033287691) (lf 5033287691)) (node (lf 1531963) (lf 7084387493895012302902) (lf 1531963) (lf 1531963)) (node (lf 1990819) (lf 122609103093828) (lf 1990819) (lf 1990819)) (node (lf 3375385) (lf 990902974870536252) (lf 3375385) (lf 3375385))) (node (node (lf 12282159239) (lf 8043708236831480463376) (lf 12282159239) (lf 12282159239)) (node (lf 40136939708425) (lf 9298140903429819285568) (lf 40136939708425) (lf 40136939708425)) (node (lf 7449731119) (lf 945830694041714696) (lf 7449731119) (lf 7449731119)) (lf 3490135)) (node (node (lf 2214830105) (lf 963880277192015896) (lf 2214830105) (lf 2214830105)) (node (lf 925769) (lf 127556167467103) (lf 925769) (lf 925769)) (node (lf 16712130775) (lf 81369766526996) (lf 16712130775) (lf 16712130775)) (lf 864780748316999696)) (node (node (lf 16040452263) (lf 8265123215508996046876) (lf 16040452263) (lf 16040452263)) (node (lf 121510733373595) (lf 14965997604) (lf 121510733373595) (lf 121510733373595)) (node (lf 139105000128732) (lf 1044926379994726438) (lf 139105000128732) (lf 139105000128732)) (lf 1116988376039227438))))) (node (node (node (node (node (lf 286725) (lf 981884785264377910) (lf 286725) (lf 286725)) (node (lf 16174669969) (lf 9150666010240467468316) (lf 16174669969) (lf 16174669969)) (node (lf 9224371956933029675162) (lf 14966161444) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1056863) (lf 8117369124431514189862) (lf 1056863) (lf 1056863))) (node (node (lf 1663115) (lf 1117024659922944112) (lf 1663115) (lf 1663115)) (node (lf 94905178124558541550665754) (lf 8855301946572114755638) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 7852597349) (lf 6376063044) (lf 7852597349) (lf 7852597349)) (node (lf 3490077) (lf 127550597431356) (lf 3490077) (lf 3490077))) (node (node (lf 31337759285257) (lf 8043744265628499492880) (lf 31337759285257) (lf 31337759285257)) (node (lf 48933166964745) (lf 9298239982621621616704) (lf 48933166964745) (lf 48933166964745)) (node (lf 16040943823) (lf 1098953083654012936) (lf 16040943823) (lf 16040943823)) (lf 3342681)) (node (node (lf 4362346521) (lf 1135017065582231576) (lf 4362346521) (lf 4362346521)) (node (lf 7584096329) (lf 105012487553032) (lf 7584096329) (lf 7584096329)) (node (lf 16577781943) (lf 8117477200926966628372) (lf 16577781943) (lf 16577781943)) (lf 981874338628845584))) (node (node (node (lf 7158066364012550996100) (lf 963875884313002048) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 16308986035) (lf 1008911876090232872) (lf 16308986035) (lf 16308986035)) (node (lf 16980353243) (lf 12818350122) (lf 16980353243) (lf 16980353243)) (node (lf 2056383) (lf 945847186716393510) (lf 2056383) (lf 2056383))) (node (node (lf 11745222795) (lf 1134986279256260624) (lf 11745222795) (lf 11745222795)) (node (lf 516143) (lf 9298239977124063477814) (lf 516143) (lf 516143)) (node (lf 16040927463) (lf 1044943978019749958) (lf 16040927463) (lf 16040927463)) (node (lf 3162411) (lf 1044956067077619804) (lf 3162411) (lf 3162411))) (node (node (lf 14698127515) (lf 864776894657298456) (lf 14698127515) (lf 14698127515)) (node (lf 127556839325832) (lf 8855446071655795523656) (lf 127556839325832) (lf 127556839325832)) (node (lf 8255348851) (lf 8560090965708674318344) (lf 8255348851) (lf 8255348851)) (lf 3178857)) (node (node (lf 417827) (lf 1135030259721961496) (lf 417827) (lf 417827)) (node (lf 16443482323) (lf 945860934235734024) (lf 16443482323) (lf 16443482323)) (node (lf 141303956283625) (lf 127550328487972) (lf 141303956283625) (lf 141303956283625)) (lf 117660831105048))) (node (node (node (lf 10134560903) (lf 1080973869248479299) (lf 10134560903) (lf 10134560903)) (node (lf 135802102669491) (lf 1080981565829988392) (lf 135802102669491) (lf 135802102669491)) (node (lf 1827023) (lf 105015708975160) (lf 1827023) (lf 1827023)) (node (lf 17249050865) (lf 120952453562410) (lf 17249050865) (lf 17249050865))) (node (node (lf 10134659219) (lf 1134986279256391696) (lf 10134659219) (lf 10134659219)) (node (lf 680003) (lf 9298122885732774887482) (lf 680003) (lf 680003)) (node (lf 108807456308923179341512744) (lf 115455969452114) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3506491)) (node (node (lf 10805813397) (lf 136347495235608) (lf 10805813397) (lf 10805813397)) (node (lf 761931) (lf 9150593980134220103758) (lf 761931) (lf 761931)) (node (lf 9224480056519836713138) (lf 909801896486141960) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 3342709)) (node (node (lf 1035927981061849222) (lf 7896044218846057807900) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1108007568553951430) (lf 122605479100436) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 8255135803) (lf 7248248868) (lf 8255135803) (lf 8255135803)) (lf 900827138327379996))) (node (node (node (lf 79791760533807327459983364) (lf 1117010366271782998) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 66524279136297) (lf 8265042160611307880494) (lf 66524279136297) (lf 66524279136297)) (node (lf 1990885) (lf 6375899196) (lf 1990885) (lf 1990885)) (node (lf 3293449) (lf 909828285704781880) (lf 3293449) (lf 3293449))) (node (node (lf 10537312403) (lf 8265006115321614434320) (lf 10537312403) (lf 10537312403)) (node (lf 118211393151111) (lf 8265069192104676802624) (lf 118211393151111) (lf 118211393151111)) (node (lf 7315742763) (lf 666607514057605128) (lf 7315742763) (lf 7315742763)) (lf 3342661)) (node (node (lf 1826977) (lf 1008908577555300376) (lf 1826977) (lf 1826977)) (node (lf 1071978770998050958) (lf 9298167939321234718810) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 2040053) (lf 1044909887589253128) (lf 2040053) (lf 2040053)) (lf 3359103)) (node (node (lf 58827831894059) (lf 9298059818845317169180) (lf 58827831894059) (lf 58827831894059)) (node (lf 12691900403601495359512) (lf 122607894986788) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 114852675792889672658419772) (lf 127550328864804) (lf 114852675792889672658419772) (lf 114852675792889672658419772)) (lf 119857706909736)))) (node (node (node (node (lf 1106053) (lf 1116999922186387510) (lf 1106053) (lf 1106053)) (node (lf 131954281660560) (lf 900819985864507432) (lf 131954281660560) (lf 131954281660560)) (node (lf 6510321755) (lf 1004400584578973734) (lf 6510321755) (lf 6510321755)) (node (lf 974959) (lf 828753596807315494) (lf 974959) (lf 974959))) (node (node (lf 1187973) (lf 702640708586242064) (lf 1187973) (lf 1187973)) (node (lf 1126004372998078618) (lf 8265042165009354391606) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 7315693637) (lf 127556167467076) (lf 7315693637) (lf 7315693637)) (node (lf 3440927) (lf 111056580591684) (lf 3440927) (lf 3440927))) (node (node (lf 84628054252200188107210772) (lf 9298122862643030704144) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 4899512329) (lf 8265069196502723313736) (lf 4899512329) (lf 4899512329)) (node (lf 16040714415) (lf 747672309497905160) (lf 16040714415) (lf 16040714415)) (lf 3490139)) (node (node (lf 6510092321) (lf 1080977167783411736) (lf 6510092321) (lf 6510092321)) (node (lf 1728595) (lf 1004400582565707784) (lf 1728595) (lf 1728595)) (node (lf 66528440393817) (lf 801731996492808228) (lf 66528440393817) (lf 66528440393817)) (lf 1134996725959720976))) (node (node (node (lf 2483200005) (lf 1080969474624847936) (lf 2483200005) (lf 2483200005)) (node (lf 16443138197) (lf 927851479636181032) (lf 16443138197) (lf 16443138197)) (node (lf 15101304989) (lf 860288695843356722) (lf 15101304989) (lf 15101304989)) (node (lf 1958079) (lf 1098969576328691750) (lf 1958079) (lf 1958079))) (node (node (lf 13892968591) (lf 7379400270195359711248) (lf 13892968591) (lf 13892968591)) (node (lf 1564847) (lf 8265006138411358617658) (lf 1564847) (lf 1564847)) (node (lf 16040911047) (lf 1099000917913403462) (lf 16040911047) (lf 16040911047)) (lf 3457327)) (node (node (lf 14698111115) (lf 1008892084880637976) (lf 14698111115) (lf 14698111115)) (node (lf 6107553867) (lf 9298239987019668127816) (lf 6107553867) (lf 6107553867)) (node (lf 7986896947) (lf 828737104132898824) (lf 7986896947) (lf 7986896947)) (lf 3178861)) (node (node (lf 1315106069458231330) (lf 837755296490520604) (lf 1315106069458231330) (lf 1315106069458231330)) (node (lf 16376365266) (lf 122604674023432) (lf 16376365266) (lf 16376365266)) (node (lf 1153058410315284712) (lf 101159096746020) (lf 1153058410315284712) (lf 1153058410315284712)) (lf 123158389325848))) (node (node (node (lf 13355835527) (lf 1135017070347386952) (lf 13355835527) (lf 13355835527)) (node (lf 100617327796375) (lf 1080983764853276712) (lf 100617327796375) (lf 100617327796375)) (node (lf 140752589668572) (lf 1004411580903374904) (lf 140752589668572) (lf 140752589668572)) (node (lf 17249018081) (lf 101159633649720) (lf 17249018081) (lf 17249018081))) (node (node (lf 12013723795) (lf 9297942718657935556624) (lf 12013723795) (lf 12013723795)) (node (lf 11953940559313576148996) (lf 9298167921729048674362) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 136904835915977) (lf 122610311200856) (lf 136904835915977) (lf 136904835915977)) (lf 3350935)) (node (node (lf 270363) (lf 1008901980485435416) (lf 270363) (lf 270363)) (node (lf 7315628107) (lf 8265123247394833252438) (lf 7315628107) (lf 7315628107)) (node (lf 1675405039932162148) (lf 1044909887320522760) (lf 1675405039932162148) (lf 1675405039932162148)) (lf 3424633)) (node (node (lf 57727112241189) (lf 7379562406379015110684) (lf 57727112241189) (lf 57727112241189)) (node (lf 9076798001593970114710) (lf 1004413777510744084) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16980598971) (lf 5906137124) (lf 16980598971) (lf 16980598971)) (lf 981874339434151964))) (node (node (node (lf 79174032212100) (lf 1008926174237950042) (lf 79174032212100) (lf 79174032212100)) (node (lf 66524816023577) (lf 8265105211006091182126) (lf 66524816023577) (lf 66524816023577)) (node (lf 1990887) (lf 120952655151164) (lf 1990887) (lf 1990887)) (node (lf 3440913) (lf 990893080339775544) (lf 3440913) (lf 3440913))) (node (node (lf 1237015) (lf 7600959357463881646096) (lf 1237015) (lf 1237015)) (node (lf 8486430125394151096454) (lf 8043744292016778559552) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 137454927306954) (lf 74769609555976) (lf 137454927306954) (lf 137454927306954)) (lf 3293511)) (node (node (lf 1826971) (lf 927847081589604376) (lf 1826971) (lf 1826971)) (node (lf 794703) (lf 9298276029010826690656) (lf 794703) (lf 794703)) (node (lf 8121147495) (lf 81368424153108) (lf 8121147495) (lf 8121147495)) (lf 123156241842243)) (node (node (lf 1433647) (lf 8855364982673246896156) (lf 1433647) (lf 1433647)) (node (lf 104576584825608357357961242) (lf 6375899172) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 114852675792886373586534460) (lf 127550597431332) (lf 114852675792886373586534460) (lf 114852675792886373586534460)) (lf 138549404860456)))) (node (node (node (node (lf 1597573) (lf 900822190994817082) (lf 1597573) (lf 1597573)) (node (lf 11289668611578869858322) (lf 1135007169977434152) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 6241869853) (lf 1004413778718703654) (lf 6241869853) (lf 6241869853)) (node (lf 2105595) (lf 9002839861568947552294) (lf 2105595) (lf 2105595))) (node (node (lf 3154255887) (lf 864770297587499024) (lf 3154255887) (lf 3154255887)) (node (lf 68723570860061) (lf 8043708257722201391158) (lf 68723570860061) (lf 68723570860061)) (node (lf 6778560549) (lf 7248535620) (lf 6778560549) (lf 6778560549)) (node (lf 3195173) (lf 127550328864836) (lf 3195173) (lf 3195173))) (node (node (lf 1269787) (lf 9150593946049359642640) (lf 1269787) (lf 1269787)) (node (lf 7047159881) (lf 8265105225299742343240) (lf 7047159881) (lf 7047159881)) (node (lf 7584211049) (lf 747672312182259720) (lf 7584211049) (lf 7584211049)) (lf 3408225)) (node (node (lf 12953329809) (lf 1008923970718318616) (lf 12953329809) (lf 12953329809)) (node (lf 12470512453668770955282) (lf 122604673794056) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 70926621024345) (lf 909818389160312868) (lf 70926621024345) (lf 70926621024345)) (lf 107214597963800))) (node (node (node (lf 10000343173) (lf 1135012670153392192) (lf 10000343173) (lf 10000343173)) (node (lf 16376021140) (lf 1080973869248479272) (lf 16376021140) (lf 16376021140)) (node (lf 1826911) (lf 97862910771250) (lf 1826911) (lf 1826911)) (node (lf 8658067553) (lf 9002920926362240368678) (lf 8658067553) (lf 8658067553))) (node (node (lf 1224996691971784712) (lf 837748699420753936) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 96718788228421268288241696) (lf 7896107285733515526202) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 15503777959) (lf 1044946171204460618) (lf 15503777959) (lf 15503777959)) (lf 3227955)) (node (node (lf 51131384569877) (lf 100059182333976) (lf 51131384569877) (lf 51131384569877)) (node (lf 129206509461643) (lf 8855401038958056620110) (lf 129206509461643) (lf 129206509461643)) (node (lf 16846332147) (lf 74771354583048) (lf 16846332147) (lf 16846332147)) (lf 3441009)) (node (node (lf 1368103) (lf 1008892084880736284) (lf 1368103) (lf 1368103)) (node (lf 134155184259220) (lf 105012488142856) (lf 134155184259220) (lf 134155184259220)) (node (lf 1153058410315186360) (lf 1044936275599491108) (lf 1153058410315186360) (lf 1153058410315186360)) (lf 136350381572120))) (node (node (node (lf 7305658333200028598407) (lf 1080977171206242382) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 9076653869361651925142) (lf 1117015860944044072) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 140752589668512) (lf 122607895248952) (lf 140752589668512) (lf 140752589668512)) (node (lf 17248821441) (lf 101162318004280) (lf 17248821441) (lf 17248821441))) (node (node (lf 14161436819) (lf 9150404794865009737744) (lf 14161436819) (lf 14161436819)) (node (lf 98531217785703672605851654) (lf 7600959383852160712768) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 136905372803273) (lf 14966161496) (lf 136905372803273) (lf 136905372803273)) (lf 3473729)) (node (node (lf 778267) (lf 927841584031383576) (lf 778267) (lf 778267)) (node (lf 7315628101) (lf 8855446079352376918102) (lf 7315628101) (lf 7315628101)) (node (lf 16712114419) (lf 8560181037701221892104) (lf 16712114419) (lf 16712114419)) (lf 3539321)) (node (node (lf 31338833158153) (lf 8855301932278463594524) (lf 31338833158153) (lf 31338833158153)) (node (lf 66526426882121) (lf 105013293449236) (lf 66526426882121) (lf 66526426882121)) (node (lf 16846250171) (lf 134148203773988) (lf 16846250171) (lf 16846250171)) (lf 1080953531236483100))) (node (node (node (lf 109960827576454) (lf 1135026963804553306) (lf 109960827576454) (lf 109960827576454)) (node (lf 136902151184567) (lf 9150593962542034059310) (lf 136902151184567) (lf 136902151184567)) (node (lf 1925315) (lf 108858027065412) (lf 1925315) (lf 1925315)) (node (lf 3277077) (lf 127550328700988) (lf 3277077) (lf 3277077))) (node (node (lf 5838921751) (lf 9150485859658302554128) (lf 5838921751) (lf 5838921751)) (node (lf 4899528773) (lf 9298122889031309770816) (lf 4899528773) (lf 4899528773)) (node (lf 7584210991) (lf 74771354386440) (lf 7584210991) (lf 7584210991)) (lf 3293523)) (node (node (lf 1564815) (lf 1116998268757737496) (lf 1564815) (lf 1564815)) (node (lf 6510206993) (lf 105015709261880) (lf 6510206993) (lf 6510206993)) (node (lf 7986667575) (lf 828743699860488212) (lf 7986667575) (lf 7986667575)) (lf 783715955024183312)) (node (node (lf 11142328850567594852366) (lf 8265105201110486532124) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 138003542139091) (lf 111063492804644) (lf 138003542139091) (lf 138003542139091)) (node (lf 140754468946164) (lf 91264028852262) (lf 140754468946164) (lf 140754468946164)) (lf 981880387217866798)))) (node (node (node (node (lf 1597575) (lf 1116994973108994106) (lf 1597575) (lf 1597575)) (node (lf 12550856883) (lf 1080966172666970152) (lf 12550856883) (lf 12550856883)) (node (lf 68725987057693) (lf 1044957720237375526) (lf 68725987057693) (lf 68725987057693)) (node (lf 2105535) (lf 990883183661121574) (lf 2105535) (lf 2105535))) (node (node (lf 5301723143) (lf 981863889643962384) (lf 5301723143) (lf 5301723143)) (node (lf 1564735) (lf 8265123229802647207990) (lf 1564735) (lf 1564735)) (node (lf 7047274567) (lf 134155384815684) (lf 7047274567) (lf 7047274567)) (node (lf 3326245) (lf 134148204101700) (lf 3326245) (lf 3326245))) (node (node (lf 6107389979) (lf 9298275985030361579536) (lf 6107389979) (lf 6107389979)) (node (lf 128106595147913) (lf 8265123239698251857992) (lf 128106595147913) (lf 128106595147913)) (node (lf 17248952553) (lf 990866690986557448) (lf 17248952553) (lf 17248952553)) (lf 3162467)) (node (node (lf 1335331) (lf 1008926169741606936) (lf 1335331) (lf 1335331)) (node (lf 16309248211) (lf 891817738707189768) (lf 16309248211) (lf 16309248211)) (node (lf 113643749955258445145505848) (lf 1044926379994693668) (lf 113643749955258445145505848) (lf 113643749955258445145505848)) (lf 109955994902552))) (node (node (node (lf 4764803079) (lf 981894683016511560) (lf 4764803079) (lf 4764803079)) (node (lf 93696104730989123407855638) (lf 1008919572671741992) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 778319) (lf 105015306551346) (lf 778319) (lf 778319)) (node (lf 8658034753) (lf 1044926380263669798) (lf 8658034753) (lf 8658034753))) (node (node (lf 1204243) (lf 981863889644093456) (lf 1204243) (lf 1204243)) (node (lf 17248559289) (lf 8265069188806141919290) (lf 17248559289) (lf 17248559289)) (node (lf 66528037642281) (lf 115461539430482) (lf 66528037642281) (lf 66528037642281)) (lf 3424567)) (node (node (lf 10478164998020038606868) (lf 117653515862040) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 1053955576127045770) (lf 8855419053356566134862) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16577880243) (lf 990866690986704904) (lf 16577880243) (lf 16577880243)) (lf 3178869)) (node (node (lf 127005875364007) (lf 7084333436405832597532) (lf 127005875364007) (lf 127005875364007)) (node (lf 103367511432038939215151126) (lf 122605478903828) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 8389615723) (lf 111055640952868) (lf 8389615723) (lf 8389615723)) (lf 819744752848519196))) (node (node (node (lf 40133852274697) (lf 1008923975214694486) (lf 40133852274697) (lf 40133852274697)) (node (lf 35737953558569) (lf 1135043453861691432) (lf 35737953558569) (lf 35737953558569)) (node (lf 942187) (lf 101162318291000) (lf 942187) (lf 942187)) (node (lf 3219847) (lf 1044936275599589432) (lf 3219847) (lf 3219847))) (node (node (lf 1243008891927830546) (lf 9297996761853464100880) (lf 1243008891927830546) (lf 1243008891927830546)) (node (lf 113812943986823) (lf 9150485886046581620800) (lf 113812943986823) (lf 113812943986823)) (node (lf 1117020816129425608) (lf 127550597431391) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3178821)) (node (node (lf 1319067) (lf 1135007169977434136) (lf 1319067) (lf 1319067)) (node (lf 131405532717255) (lf 9298239994716249522262) (lf 131405532717255) (lf 131405532717255)) (node (lf 16980582645) (lf 990866690986934280) (lf 16980582645) (lf 16980582645)) (lf 3416479)) (node (node (lf 10920940896786378440740) (lf 8043681221830785957916) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 53332287234073) (lf 122606686879780) (lf 53332287234073) (lf 53332287234073)) (node (lf 68727329366109) (lf 990902974870536228) (lf 68727329366109) (lf 68727329366109)) (lf 100066497314856))) (node (node (node (lf 5033517067) (lf 1117015863829921888) (lf 5033517067) (lf 5033517067)) (node (lf 33539064487979) (lf 7379535399074901999670) (lf 33539064487979) (lf 33539064487979)) (node (lf 1597603) (lf 115461539381316) (lf 1597603) (lf 1597603)) (node (lf 3424537) (lf 111057922768956) (lf 3424537) (lf 3424537))) (node (node (lf 14429642887) (lf 8265069165716397735952) (lf 14429642887) (lf 14429642887)) (node (lf 5973286983) (lf 8855446067257749012544) (lf 5973286983) (lf 5973286983)) (node (lf 16175194347) (lf 74772696563720) (lf 16175194347) (lf 16175194347)) (lf 3539287)) (node (node (lf 2214830097) (lf 981894675969933336) (lf 2214830097) (lf 2214830097)) (node (lf 598033) (lf 12818677855) (lf 598033) (lf 598033)) (node (lf 16712130743) (lf 81371108704276) (lf 16712130743) (lf 16712130743)) (lf 878307490117713936)) (node (node (lf 1071961176664227982) (lf 9298140883638609985564) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 138003407855819) (lf 120959097602084) (lf 138003407855819) (lf 138003407855819)) (node (lf 140754468896988) (lf 91266713206822) (lf 140754468896988) (lf 140754468896988)) (lf 1135002774548742190))))) (node (node (node (node (node (lf 155655) (lf 1008906383028650038) (lf 155655) (lf 155655)) (node (lf 1581201) (lf 9298239962830412316700) (lf 1581201) (lf 1581201)) (node (lf 9224371956933029609626) (lf 134153237332004) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 1007735) (lf 801732000385220646) (lf 1007735) (lf 1007735))) (node (node (lf 13624369291) (lf 1117024662070427760) (lf 13624369291) (lf 13624369291)) (node (lf 138001260109979) (lf 9150449851752004452406) (lf 138001260109979) (lf 138001260109979)) (node (lf 7047258181) (lf 14965997636) (lf 7047258181) (lf 7047258181)) (node (lf 3522845) (lf 108857557303364) (lf 3522845) (lf 3522845))) (node (node (lf 48929945329673) (lf 8265105194513416765456) (lf 48929945329673) (lf 48929945329673)) (node (lf 57729259986953) (lf 9298276011418640646208) (lf 57729259986953) (lf 57729259986953)) (node (lf 16040943791) (lf 747672307753074696) (lf 16040943791) (lf 16040943791)) (lf 3359067)) (node (node (lf 6509830169) (lf 963883575726948376) (lf 6509830169) (lf 6509830169)) (node (lf 6510157841) (lf 122604673597448) (lf 6510157841) (lf 6510157841)) (node (lf 16577650871) (lf 909808495837659156) (lf 16577650871) (lf 16577650871)) (lf 1008895936393117712))) (node (node (node (lf 1409359877) (lf 981890282822516800) (lf 1409359877) (lf 1409359877)) (node (lf 8929061901273685835922) (lf 1080969471201902632) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 14832853149) (lf 108864469516330) (lf 14832853149) (lf 14832853149)) (node (lf 2023663) (lf 91265371242534) (lf 2023663) (lf 2023663))) (node (node (lf 13892706443) (lf 702640709391581200) (lf 13892706443) (lf 13892706443)) (node (lf 1581247) (lf 7379562422871689527354) (lf 1581247) (lf 1581247)) (node (lf 16577798375) (lf 108864469827654) (lf 16577798375) (lf 16577798375)) (lf 3244331)) (node (node (lf 12550627475) (lf 900805692213133336) (lf 12550627475) (lf 12550627475)) (node (lf 127556839325832) (lf 9150593976835685220424) (lf 127556839325832) (lf 127556839325832)) (node (lf 7852679251) (lf 801715507710803976) (lf 7852679251) (lf 7852679251)) (lf 3211625)) (node (node (lf 1368227) (lf 1117024657037197336) (lf 1368227) (lf 1368227)) (node (lf 14832787605) (lf 1004418174752014344) (lf 14832787605) (lf 14832787605)) (node (lf 141303956283577) (lf 97860561813540) (lf 141303956283577) (lf 141303956283577)) (lf 123151745048600))) (node (node (node (lf 11208302727) (lf 1080973874818842696) (lf 11208302727) (lf 11208302727)) (node (lf 101717107859607) (lf 1117010363385823272) (lf 101717107859607) (lf 101717107859607)) (node (lf 1843297) (lf 105015709040696) (lf 1843297) (lf 1843297)) (node (lf 17249050849) (lf 127550328700970) (lf 17249050849) (lf 17249050849))) (node (node (lf 10403094675) (lf 8264925050528321617936) (lf 10403094675) (lf 10403094675)) (node (lf 1630403) (lf 8265123232001670463546) (lf 1630403) (lf 1630403)) (node (lf 108807751456828358694338600) (lf 1098993770618060882) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3178813)) (node (node (lf 14832378013) (lf 138546786926616) (lf 14832378013) (lf 14832378013)) (node (lf 893003) (lf 9298167932724164952142) (lf 893003) (lf 893003)) (node (lf 2007157) (lf 945830694041976840) (lf 2007157) (lf 2007157)) (lf 3252619)) (node (node (lf 8486322024707295297670) (lf 8264979100320919928860) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 999917328870719638) (lf 105013293121556) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 16980599027) (lf 134148203708452) (lf 16980599027) (lf 16980599027)) (lf 927831143905607708))) (node (node (node (lf 79791760605864921497911300) (lf 1117010368419266646) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 66524279136281) (lf 8855337970971087274030) (lf 66524279136281) (lf 66524279136281)) (node (lf 1876163) (lf 14965833788) (lf 1876163) (lf 1876163)) (node (lf 3326217) (lf 909828287046959160) (lf 3326217) (lf 3326217))) (node (node (lf 1220755) (lf 8855301925681393827856) (lf 1220755) (lf 1220755)) (node (lf 127008023044231) (lf 8855365002464456196160) (lf 127008023044231) (lf 127008023044231)) (node (lf 7181262891) (lf 666607516205088776) (lf 7181262891) (lf 7181262891)) (lf 3162439)) (node (node (lf 1269911) (lf 1116994970222805016) (lf 1269911) (lf 1269911)) (node (lf 1071978770998018190) (lf 9150666044325327929434) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 16980549861) (lf 9003056017858387312648) (lf 16980549861) (lf 16980549861)) (lf 3383707)) (node (node (lf 10994736881380318601250) (lf 7896134290838605381660) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 12691900407449987383320) (lf 12818284580) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 114852675792889672658288700) (lf 7248478244) (lf 114852675792889672658288700) (lf 114852675792889672658288700)) (lf 123156241842216)))) (node (node (node (node (lf 1138821) (lf 1135007172595253302) (lf 1138821) (lf 1138821)) (node (lf 1466419) (lf 1008906378532012072) (lf 1466419) (lf 1466419)) (node (lf 68725987057755) (lf 105014501081126) (lf 68725987057755) (lf 68725987057755)) (node (lf 974943) (lf 8117396146029278461990) (lf 974943) (lf 974943))) (node (node (lf 1286289) (lf 79167521751056) (lf 1286289) (lf 1286289)) (node (lf 137451705688218) (lf 8855337975369133785142) (lf 137451705688218) (lf 137451705688218)) (node (lf 7315693605) (lf 127550328922180) (lf 7315693605) (lf 7315693605)) (node (lf 3490079) (lf 1044946171204288580) (lf 3490079) (lf 3490079))) (node (node (lf 84628054252196339615170568) (lf 8265123208911926280208) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 57730333745221) (lf 8855365006862502707272) (lf 57730333745221) (lf 57730333745221)) (node (lf 8855513644349823500462) (lf 747672310840082440) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3539291)) (node (node (lf 10805813393) (lf 1117005965339246616) (lf 10805813393) (lf 10805813393)) (node (lf 12470512453668972421186) (lf 860288693024784392) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 70926621122649) (lf 828753594659684388) (lf 70926621122649) (lf 70926621122649)) (lf 10939072536))) (node (node (node (lf 4630683653) (lf 1080971125838446656) (lf 4630683653) (lf 4630683653)) (node (lf 16443187349) (lf 963880277192015912) (lf 16443187349) (lf 16443187349)) (node (lf 139103322218653) (lf 1004403883919212594) (lf 139103322218653) (lf 139103322218653)) (node (lf 9445859000902036996286) (lf 7748542329347709157414) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 7600842263877932630150) (lf 7600761199080276983824) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 1581121) (lf 8855301948771138011194) (lf 1581121) (lf 1581121)) (node (lf 16040911015) (lf 122609103208522) (lf 16040911015) (lf 16040911015)) (lf 3506479)) (node (node (lf 14698373275) (lf 1080949679992307736) (lf 14698373275) (lf 14698373275)) (node (lf 50033081278475) (lf 9298276015816687157320) (lf 50033081278475) (lf 50033081278475)) (node (lf 8255332403) (lf 8560117987306438590472) (lf 8255332403) (lf 8255332403)) (lf 3244397)) (node (node (lf 10773348921001831055364) (lf 864776894657396764) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 14765670548) (lf 990896930509520904) (lf 14765670548) (lf 14765670548)) (node (lf 9445854497302812360888) (lf 101159633616932) (lf 9445854497302812360888) (lf 9445854497302812360888)) (lf 131952334995480))) (node (node (node (lf 11208417415) (lf 963883583041880142) (lf 11208417415) (lf 11208417415)) (node (lf 135801968418983) (lf 1117012562409111592) (lf 135801968418983) (lf 135801968418983)) (node (lf 123709958095008) (lf 1004418177973239864) (lf 123709958095008) (lf 123709958095008)) (node (lf 17249018049) (lf 909828284765143096) (lf 17249018049) (lf 17249018049))) (node (node (lf 14161207443) (lf 7084369458605781860368) (lf 14161207443) (lf 14161207443)) (node (lf 1630279) (lf 9150666026733141884986) (lf 1630279) (lf 1630279)) (node (lf 136905372803301) (lf 127550328922200) (lf 136905372803301) (lf 136905372803301)) (lf 3375425)) (node (node (lf 270359) (lf 1116988373152940056) (lf 270359) (lf 270359)) (node (lf 761925) (lf 8855419057754612645974) (lf 761925) (lf 761925)) (node (lf 1675407238955417700) (lf 74774039003144) (lf 1675407238955417700) (lf 1675407238955417700)) (lf 3449251)) (node (node (lf 31338833174537) (lf 7600923335263932383260) (lf 31338833174537) (lf 31338833174537)) (node (lf 53332287348809) (lf 1004418175557320724) (lf 53332287348809) (lf 53332287348809)) (node (lf 16846315739) (lf 120952453627940) (lf 16846315739) (lf 16846315739)) (lf 981891931620196380))) (node (node (node (lf 900799099506311300) (lf 1008926176385433690) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 66524279021593) (lf 9150548926545760272430) (lf 66524279021593) (lf 66524279021593)) (node (lf 1892547) (lf 127556167467068) (lf 1892547) (lf 1892547)) (node (lf 3457297) (lf 108856349327420) (lf 3457297) (lf 3457297))) (node (node (lf 1677910023) (lf 8043681215233716191248) (lf 1677910023) (lf 1677910023)) (node (lf 8486466154191170060422) (lf 8265105220901695832128) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 8389533805) (lf 801715503818375176) (lf 8389533805) (lf 8389533805)) (lf 3342663)) (node (node (lf 1237135) (lf 963875879145439256) (lf 1237135) (lf 1237135)) (node (lf 925775) (lf 9298276037806919712880) (lf 925775) (lf 925775)) (node (lf 8121147479) (lf 1044916484390027284) (lf 8121147479) (lf 8121147479)) (lf 89619861536784)) (node (node (lf 25841409253391) (lf 9150512887853136592924) (lf 25841409253391) (lf 25841409253391)) (node (lf 104576584825608357357895706) (lf 14965833764) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 139105067245789) (lf 1099005860212703268) (lf 139105067245789) (lf 139105067245789)) (lf 819750800632234030)))) (node (node (node (node (lf 1138823) (lf 927843788759089210) (lf 1138823) (lf 1138823)) (node (lf 11289920815357227327522) (lf 864793387331960872) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 68725718605853) (lf 1004418176765280294) (lf 68725718605853) (lf 68725718605853)) (node (lf 2105591) (lf 91264028999718) (lf 2105591) (lf 2105591))) (node (node (lf 3154239499) (lf 900799095143333904) (lf 3154239499) (lf 3154239499)) (node (lf 68723839311901) (lf 8265069186607118663734) (lf 68723839311901) (lf 68723839311901)) (node (lf 16443580645) (lf 14966161476) (lf 16443580645) (lf 16443580645)) (node (lf 3227941) (lf 7248478276) (lf 3227941) (lf 3227941))) (node (node (lf 1946378259) (lf 9298167898639304491024) (lf 1946378259) (lf 1946378259)) (node (lf 5973286921) (lf 8855401035659521736776) (lf 5973286921) (lf 5973286921)) (node (lf 7584194665) (lf 9002758780282980319240) (lf 7584194665) (lf 7584194665)) (lf 3440993)) (node (node (lf 15100813457) (lf 1080981565829988376) (lf 15100813457) (lf 15100813457)) (node (lf 14698602707) (lf 105012487815176) (lf 14698602707) (lf 14698602707)) (node (lf 113643749955258445950943288) (lf 945847186716147748) (lf 113643749955258445950943288) (lf 113643749955258445950943288)) (lf 102265520603160))) (node (node (node (lf 1220741) (lf 927851487487967304) (lf 1220741) (lf 1220741)) (node (lf 16376070292) (lf 1117002666804314152) (lf 16376070292) (lf 16376070292)) (node (lf 794719) (lf 122607492431922) (lf 794719) (lf 794719)) (node (lf 8658067521) (lf 1044926379995103270) (lf 8658067521) (lf 8658067521))) (node (node (lf 1187983) (lf 864770297587630096) (lf 1187983) (lf 1187983)) (node (lf 11806492703664705601568) (lf 8265042167208377647162) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 1908841) (lf 1044957722653294666) (lf 1908841) (lf 1908841)) (lf 3277107)) (node (node (lf 10478164982626875818004) (lf 105557411561496) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 129207314768011) (lf 9150548944137946316878) (lf 129207314768011) (lf 129207314768011)) (node (lf 16443662547) (lf 891787497708158984) (lf 16443662547) (lf 16443662547)) (lf 3457393)) (node (node (lf 30239724216359) (lf 1080949679992406044) (lf 30239724216359) (lf 30239724216359)) (node (lf 16376365204) (lf 122604674187272) (lf 16376365204) (lf 16376365204)) (node (lf 1153058410180968632) (lf 101162317971492) (lf 1153058410180968632) (lf 1153058410180968632)) (lf 136352529055768))) (node (node (node (lf 1122313) (lf 1117005970372755534) (lf 1122313) (lf 1122313)) (node (lf 9076653869361651826838) (lf 1135030259721961512) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 876645) (lf 1044940129259290680) (lf 876645) (lf 876645)) (node (lf 9482761497348356702400) (lf 909828284765208632) (lf 9482761497348356702400) (lf 9482761497348356702400))) (node (node (lf 7748434236364146507923) (lf 9297978747454954586128) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 98531217821732469624815622) (lf 8043681241621995257920) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 9150666052579048063176) (lf 134153237332056) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3506497)) (node (node (lf 188431) (lf 1008906378532012056) (lf 188431) (lf 188431)) (node (lf 1695823) (lf 9150593984532266614870) (lf 1695823) (lf 1695823)) (node (lf 16980549875) (lf 909801897425715208) (lf 16980549875) (lf 16980549875)) (lf 3187075)) (node (node (lf 57728185999397) (lf 9150449837458353291292) (lf 57728185999397) (lf 57728185999397)) (node (lf 48934106505241) (lf 81371108990996) (lf 48934106505241) (lf 48934106505241)) (node (lf 16846119099) (lf 108857557303332) (lf 16846119099) (lf 16846119099)) (lf 1116982328255512604))) (node (node (node (lf 109960827576452) (lf 1135026965952036954) (lf 109960827576452) (lf 109960827576452)) (node (lf 16711688377) (lf 9150666020136072118318) (lf 16711688377) (lf 16711688377)) (node (lf 1925283) (lf 122608834625604) (lf 1925283) (lf 1925283)) (node (lf 3293461) (lf 7248314428) (lf 3293461) (lf 3293461))) (node (node (lf 12282159251) (lf 9298059812248247402512) (lf 12282159251) (lf 12282159251)) (node (lf 48933166964805) (lf 8265123235300205346880) (lf 48933166964805) (lf 48933166964805)) (node (lf 7449960527) (lf 891787497707962376) (lf 7449960527) (lf 7449960527)) (lf 3359063)) (node (node (lf 1826959) (lf 1135012667535654936) (lf 1826959) (lf 1826959)) (node (lf 7583948817) (lf 12818571332) (lf 7583948817) (lf 7583948817)) (node (lf 16712130803) (lf 828743702544842772) (lf 16712130803) (lf 16712130803)) (lf 819744752043212816)) (node (node (lf 11142328850567594819598) (lf 8855401011470265925660) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 121510733439131) (lf 115461539381284) (lf 121510733439131) (lf 121510733439131)) (node (lf 1153060609606975708) (lf 909818389160345638) (lf 1153060609606975708) (lf 1153060609606975708)) (lf 1008901984982138926)))) (node (node (node (node (lf 1204363) (lf 1135009371618508858) (lf 1204363) (lf 1204363)) (node (lf 12282388627) (lf 1135009369000722472) (lf 12282388627) (lf 12282388627)) (node (lf 8389369885) (lf 105014501408806) (lf 8389369885) (lf 8389369885)) (node (lf 2056439) (lf 1044926379994873894) (lf 2056439) (lf 2056439))) (node (node (lf 5301985295) (lf 1008885487810838544) (lf 5301985295) (lf 5301985295)) (node (lf 532543) (lf 8855446061760190873654) (lf 532543) (lf 532543)) (node (lf 7047274535) (lf 1004413780866187334) (lf 7047274535) (lf 7047274535)) (node (lf 3162407) (lf 1044943972181147718) (lf 3162407) (lf 3162407))) (node (node (lf 10537361555) (lf 85764591550488) (lf 10537361555) (lf 10537361555)) (node (lf 15570903238) (lf 8855419050058031251528) (lf 15570903238) (lf 15570903238)) (node (lf 140753663541480) (lf 1044909887320309768) (lf 140753663541480) (lf 140753663541480)) (lf 3195235)) (node (node (lf 303139) (lf 1117012562409111576) (lf 303139) (lf 303139)) (node (lf 14698569875) (lf 1004411577682149384) (lf 14698569875) (lf 14698569875)) (node (lf 113643749955257345633878072) (lf 91266713174052) (lf 113643749955257345633878072) (lf 113643749955257345633878072)) (lf 109964249595928))) (node (node (node (lf 4764917767) (lf 1008916278633300040) (lf 4764917767) (lf 4764917767)) (node (lf 93696104730989123407757334) (lf 1080977167783411752) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1843423) (lf 990896933328093234) (lf 1843423) (lf 1843423)) (node (lf 8657969217) (lf 9003056034351061729318) (lf 8657969217) (lf 8657969217))) (node (node (lf 3422724115) (lf 1008885487810969616) (lf 3422724115) (lf 3422724115)) (node (lf 1153027620231119008) (lf 9298086856935755857978) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 62129453998121) (lf 122609640079442) (lf 62129453998121) (lf 62129453998121)) (lf 3522871)) (node (node (lf 10478164998020239958036) (lf 119852807553048) (lf 10478164998020239958036) (lf 10478164998020239958036)) (node (lf 1053962173196812426) (lf 9150566958536455831630) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16846315731) (lf 1044909887320457224) (lf 16846315731) (lf 16846315731)) (lf 3195253)) (node (node (lf 819750800901554310) (lf 7084387479601361141788) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 103367511432038939215052822) (lf 860285395295158292) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 8389615707) (lf 5906071588) (lf 8389615707) (lf 8389615707)) (lf 837759151358033948))) (node (node (node (lf 40134926016521) (lf 1008923977362178134) (lf 40134926016521) (lf 40134926016521)) (node (lf 35737953558553) (lf 7084387489496965791790) (lf 35737953558553) (lf 35737953558553)) (node (lf 106994141370981130044981282) (lf 1098983324787834936) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3285391) (lf 101162318069816) (lf 3285391) (lf 3285391))) (node (node (lf 1243006692703223812) (lf 7379562399781945344016) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 127008023060679) (lf 9298059838636526469184) (lf 127008023060679) (lf 127008023060679)) (node (lf 1117024664621465800) (lf 1099005865245966440) (lf 1117024664621465800) (lf 1117024664621465800)) (lf 3195205)) (node (node (lf 1319063) (lf 864793387331960856) (lf 1319063) (lf 1319063)) (node (lf 113813078204559) (lf 9298276023513268551766) (lf 113813078204559) (lf 113813078204559)) (node (lf 16980582645) (lf 1044909887320686600) (lf 16980582645) (lf 16980582645)) (lf 3473789)) (node (node (lf 10920940896786378440712) (lf 8265042150715703230492) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 66526963769369) (lf 12818137124) (lf 66526963769369) (lf 66526963769369)) (node (lf 68727329366077) (lf 1044946171204288548) (lf 68727329366077) (lf 68727329366077)) (lf 102265520603176))) (node (node (node (lf 9814001136677396004875) (lf 1117015865977405536) (lf 9814001136677396004875) (lf 9814001136677396004875)) (node (lf 33539064422427) (lf 7379562420672666271798) (lf 33539064422427) (lf 33539064422427)) (node (lf 8929278100447367282850) (lf 115455096930372) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3490073) (lf 7248478268) (lf 3490073) (lf 3490073))) (node (node (lf 14429905047) (lf 8855364976076177129488) (lf 14429905047) (lf 14429905047)) (node (lf 7047028807) (lf 9150593972437638709312) (lf 7047028807) (lf 7047028807)) (node (lf 16175194343) (lf 990866690986508296) (lf 16175194343) (lf 16175194343)) (lf 3178841)) (node (node (lf 4362346525) (lf 1008916274136809496) (lf 4362346525) (lf 4362346525)) (node (lf 925793) (lf 134153237332063) (lf 925793) (lf 925793)) (node (lf 16577880279) (lf 909808493555908628) (lf 16577880279) (lf 16577880279)) (lf 900827137522073616)) (node (node (lf 1581231) (lf 8855446047466539712540) (lf 1581231) (lf 1581231)) (node (lf 120410684874907) (lf 127556167467044) (lf 120410684874907) (lf 120410684874907)) (node (lf 1056891) (lf 801731997163995174) (lf 1056891) (lf 1056891)) (lf 837769597188259894))))))
set_option maxRecDepth 524288 in
private def p23535 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1c4437a47238e721cda356c7390d591be63a786f88e431d743ad46c38eba1b0a348c7670d2119663b386588e0f1d9c38346f78ece1bda360c7670d811aee3b386ba8e3f1ccc3a047038e661c0a364c7330d911c063ac87008d1f1d5c347400b8eae002a378c7570de1184e3b586128e3b1da430946918eca184a251c7230945117e38f845e8d1f1c7422f468d8e42117a0adc68f02b51a26348815a8cd31a340ad46598d12056a03fc66900fd002e32c800a8367067c24581b2850b0a8414243f188720fc21f6c43907d90ef621d83bc877f10ec1df4395858a0e52225c43708953cb60c68f2c9e670aa47a44077888201da22ac43f08a93cbe0d38f329e2f0aa47974efb896a3bea770c6411dc1139e2738f169def0b2477b4ef985923be277fc5431dfd3ba61648ee89eb3064c76e4ef185923bc2773c4411dcd031e15480c683fb0ab40fe4369888a0da2201c44108050d06164834086770b2419d433985920ce21b1c44506c50d86222836086cf11141b342538556094a12bc2ab04ad096615582589e9b0aa4145428985520a220e2c1a7038907060d381c0838f069c0e343a385960e8a0dfc1a7037d0bbe16382ee879b110c1e643cb88860f2a1e4c44307910946155825084ab0aac12a42278352089a178c2c705e10bb616382ec85d30b1c17442eb858e0baa19ec2c906790cfe164833e878b110c1e243c788860f1a15fc2a7057d10262208408880b110420244078882101a75bc2c91d6d113e21f844e889b10fc2264453887e114a543c2c71e9911f623e8a869d97110c7654727834e1c9a33ec74f0cf93d5e75c81c509560c92789cf1305993d560608a128d471d3c35146fb8e361bea35ec74f0d793d4e2a682cd0dc61d0a7a8c0bf14253d3e25984ab0b5d3d3602984b505e1029605480a500490b3616082cc803b11bc00e81c29e5b10dc320844a88a310ac2284eb382563aca53fca7f1e5a24e412f8a0c9e5b09a4796492184d209744904a7f92d629fc1318a209e9705fc148811902711a1e36d86869e73063479c4f498b9a0a2a7a3c4ab09b9282e27f84fd08fd254638b874d8e9e1d3249ac951141624dc1308934941709b41338a0a92a309bc132826b12a13d1625584d89e87011c01a806c94270b0401780df1e260b324adca1312b53d0616583b29e7f19142fa4f3d8886160c16f83ca91eb260c02d88f495872bcc1488ac29e770a444b34f39886e19042258ee3056d2a1e237801d03890a36154828c94272a1c134825f14252a1e5148263150d256e4ad894504ba25d279bc015003a01b279ac01900d93cce02381c49e6312cc257862e8433069410c4f2f8b9a0a3276fc6451dbd3cb64a9825d12d53cae39486658e221992794c1a709560702793c09503ed0a3e154828e9e4b0aa42e6828e9e47121c263450b8a16141c23f43e587720f9222ac65108a93c867908e95060e3a1a790c31305f63a7a78fc3e116293c761ec83d307ae2c9a78dc313090e0b3278cc61f0c2a16d278bc1a300fa07aa371c7110dc519de38886769e2b147428d862e9e271b9433cc6cd0cf13c46235846d0bb13ae625a8eb89e1f188431182d906c1189631286210c3e06f412c816f03f90d9621f80a306c93c36153865503320afa785c637056917f6047808b0bfa012c0124f09858e111422182f09e0f19547814f058b4616ac31746b38eae1aca781c43f03321152780cf0103aa073c6c94f019c16072c6d74e9d9e02124c2478e9c9e03374c2458dd49dff03541d1423d854608f2330c6610dbd3b8614f8ee09dfb0b1c02680ad05e13bee1208eb89df3021419d4ef7824a048419d4ef58d9e1aae3b386aa8d071d7434141578ae2055a779c5c90b8e11fa287c4e90a1d070e0d381c29de3021419e4eb9834e3ae2777c4eb067a0ce401085cf08fd10a62e584290bf13bb608d83ee9dd713d40db81f69d7f11140568ebe9dd3021419f4ee78b9e0e742024ee589d611fa771c6d70e331c6c38c4ee1831a0ae20abc2a3036e13d40fb8157047d3b7e27e862e9dbb10fc21684509db715742fb41b1891206c276cc1cb035e3b5e0338ed58d2a19863ac86608b6f173431745b38b6e185c2d94ed383b206ba0d6c19f03591d1e0cf81b28e5f1d1c3974ed18bbe153a735ce6b06a23962767c0c101c13b3624981b29d97161c07f83c88e1306040ad844b0d121d9c389468b8d3219d639986748b4b056c384875d0d1516862d085a50c5d3b26079856f02221674763c67f0e361d4a762c2a301e215c411f859d0d761d9c3a440778b96101203ac077001a01d2761c43f08a91c9e2558247009e0712063c5d50515001600280030e4d031606380c502f13b061e185889d7f14341b24ea9888a14341b445fd828205140458179018a3aa22fdc5fb0c2a17f2754c1a7012600940a081451d511c9e29482188ddb11141b246e78e221bb232dc65b0dcd1a963ab86a48de7001400084e503d1197e32f86f28dd3127416a465d8cba1c9a35bc65f0d6d1ad632e86e88d3f1d5c34f46a78d6a1d1c353466f8e7219ba75ec0f901fa009275dc0fb01ee009275cc05303890ade14f82b69d6f0484092833e9d6b0be4189830f1aa506be0cf81ae9d67187430a828e9d63187430a812305193abe592838111e53ab61bc837d06d623f2755c37b06fe0dbc5864ea9809e05e2753c18d0569) (q (ReplayFast.packedGroup 6 0x126c160831317be13941a58bf5067a0d5c37486b514be117a263d02509e6131c6398bf117ef0c4c5bfc0310a5b3e840d744c7898e2fac600849d058606945ef84e50a5a1a3452fc53117ee0d541d28bfc8a5b00ac18386e30599131e24e8307007a00a429681af0d261a6c34a865b0cca197416b8069098e0f64641452f8052297a296c0290586297c3ac44f3853a32646558b7f180e33841608031062630ac24e803d034a13940d786930d361a5432d868f0cca197437482d70a6214bc2968069098a131c27983bd0c721bec38e502d89ca1a3a756c4851d593e662448f99036140ae1ec83df120d40a648588a307a62452813c43d013e056a809c89104c22252756c529202523b64768ead161a0dc4478502585560ab425a8053038d408e15582ad1e51408626a85aca03f01bc60fc0170125303e6078351183d40760858068a0371224018830f1f421d1a80cc49d05a5405e1f98ee8a02b012417750138b221532808c2a90556403e06a8543044d403639784f0a017000400181eb0d4e086a35fc5711fc218e435f500986220b32803c02d01be1a2c0d74f2385f2127479150058a62030c1c950018212037a7ffc54d1ffb1d147d1c69d0e8d3e1e0588fa295570aac1568047037d0ef61ec83bc95531aec3674a5f9f0e06ba29ec5410a7926fe2e085e8902700b40d5473782fa04ea196c547081640044df856515623ff4556842b08422acc55586310b7e15642b5881311b2065c7db8aaf09de178c3b086cd0e6e0cac1968aa906ca1864761481388562acc2108aab0b7e102c408881302fa0e0c5578a0b200a1cdc385866f12be297c7ff80b4a00b1944195832d15523b0c0b086eca007059c2044a5f812a080c52f5001885a2ab47fecffd070223627ffc05b142d3ff61bf820b155d3fee01481d509263fe60348ed5035d3fde09785d708093fd6321855d0b613fce32685b09ddf10b43268eee9e4f3c9c15c4ff1823217041424f9d83323e727f7c58504b115d63268ec281eb15d407a823e9fdb107409d43bd81e615bc1de4feb883e3dea7f4c20f0a8e08d27f3c49505993dee14a8f7a96bf0f7c1e98b5e9fcb15c413385969fc70f6c1ef83d1078a25ea7f0c26701e215c411f4fd99e3e268c4bf83d513293c7e78e8f1f16ad034e0698fd89fbf0f741ed89309fbb12ec52e40d387ba034a7edc0ff07993f667eb8b1907be25ea7ebc3d107a6260a069c3db079e2662067c0d3019e05e24fec419083610344fe4fd5872e0f127e9c0e700493f467e8891506da24027e8c38106e22d127c6c6370b7e104c7c64fcf8552048c0bc4faf815614047d74fcd82460a3a7e5c50d015a0d9a361c6c30da13c6e0c68f1a91db0db41c0837911d91386270891506fe2462270c38107062da226fc4df08c213827e4c39707913f1e2df85e88d8b1b1409c4fc581fe0f2a35fc6bf0c253f0e30a86191f83101c0b486ec959317042df8ac89ef33de409d46c58d0a1b127bdc1190b823dec09d4fbf872e3b2a035c06b00493e460c98f909db700d476d80249f7b3b6c0364fbb9a7a38740e58dc09f7319f436982b89f6f065c22a4fb58ca211327d9cd411f6338840e58dc49e17191c7854faf85ba0d9a7d6c2d9063d3b760c986511db93eae36683ee9f530adc7d3c13b1f4b1a1436b4fa38a2208327d0cf87059910be323842e8243047c09080249f3f03c40884f9d8caa114a7cdc6170c3e17e229ec53d0c5d3e66263865d0d293e5e0cc84518c8e11427cac119052204ea7b5c2971ed53e4e31381fc9f2319442294f8f8c6e3e3615b8f8b8bd23e2639086d09f0f1a74372467f856a19fc0884f859d76095a7c1c5d708113e06046808900493dfe1cb84089efb00dc0494f7b8bd23de634387629eef155c2f94f75823a0fba7b9c2db08fd3dc602381c29edf12ac0e14f6d81e604427b5c637056d10be0c9842f08a53c0e3288f029ed304942034f67896a0bba7b2c193089d3d8e0cb844e9ec316fc1f74f5f8816113a7aec193085a113a7adc12f0bae101a7abc2d906ce189c1e54f5382fe3d2631f82b69e5f065c7614f278ce21b5a78dc641056d1cee36c873a9e17065c2284eef8326114a33fc67f0dad3bb6103807489f713ec0fb4edf89563cba32fc65f0dc13b6e021804502f13b660ad871c9d9b14041b34ec989223d4a762c5010a3d3a9e16c83ca92b716fc39b49358c6a1dae20e844a8bfb00dc2fe4709886e1c223b4c1a71ead055e13281568ecf00a476c476587b23b223aec2671d891d6e2498ed088a310fc228475980563c6a3abc5c91dbd1d3e1528f2685170ab41454741926a256a39cc29f1e151cde21c8eec8dd30b0c3744733805a3b3238dc4930e8d06c60cf81b08e230b24777470d8c863b6a10ac1a5042906ae0cf81aa85730a7c15c41f5854a07d20f3c1a303cd07ae0d181ea83d3068c0f442d385860b4a16bc2c305ad08fe151823e837306840dc41f7854a07da0f9c2a503e5086e0d2821a842f069410b46db853e3a9a15ac29f05690ace14f82b285630a7c1584393858a0e4a16ac2c305a90e3e162838e87230b141c843eb88720faa1f7c43907dd1a2636d868880ff1b6c03f46d98db61b6235fc6db0d7d1ac636d86b082b71c6c0ad46858e361a12366c71b0e1919c638d86708cff1c6c33f46cb8d9a1b2a34ec6cd0d39199e36686668deb) (ReplayFast.packedGroup 6 0x1a6c34c86770dc61b2416685650ad20cb45bd8135052a0a4461f8b07074a0f2461e83d515e92dee5df861d02c605ac07080e3018230e41d2814b187a114c7ef8a0187c22802196cc31177e0aa430e816302d60cb4070829b018230e41d2814b187e114c20c89c6865b05c4154862b054e04d461f83a5065a30e41e48c3d052e030456283d701bd2dc614a854e94f712540188746902718f415a829d0b311cc60378063186600e45e387310476311c15582a704f2159411a4731817e00b4649848f18c630943a3827d0d261acc10a46e78d661a4a35ac17f1f510e5606185310729126e004821a853b1b643aa41b18e3e1cc20d0c63d020716643aa86d9057101ee31e82b880c7018c037cbeb06a23002031c03900c612542498c99045608b46238bc7039200b437388130d3619dc06f81091905018e0d8849b053a018c01890110072068408186b516f63304037807b03922ee203dc0c116f600c40d7807b0d3619dc37180df01c20b34082813305e62ea45d9406fa0223304060803100720aa41558cdf0a7208ac1138c57002200640e481af0d3619dc37180df059a0414179806f17651ad6018803914f6162c5c586b50392072c5b88b810e8d1ad6373803105520aac0d786930d361bc433b86e301be03841668133174a089c35a85210a720e4c1eb8cd69717404401c81a10e661a6438f854d0a4e0d446614a7b971629ec2a3823694f729ec01882a905561b9c0d7869b0cee1b8c07082cd02660bcc5d2822717ab11b423284dc975300cc80f4ba58022007c0494b818d361b8c16682f300e929ee01c81c90ea70d4462d42858cbe0e4a081c35117a9018e14e849b00721d4c0e48b8100721d4c0e480b1053a00c424d81af0d361a6433b86650e3e018c08186e7007200c405881c9035e1a6c33280630cee0a1406f46e7817a1b9a142c0b902122ea2081d01105520aac15380b9174a03042938ecf01be15342a7810304ce09b4142829514f50a162a39011041e0aa415582a704ce09b453d8119076a102c09d86810d820a147f885250a9d1d4e14e849b03621d4c0188bf5035e1a6c37182cd061231425fad01104560eca03dc07b035d2e06058803901722e0401d830d0a5d1d4e01c81cb0ea602e45c04bb980f61cca3a9c03903961d4c05c8b71971e08ac5dc47538072072c01890110e8e02e45b8807b17490a7624d81b1202200e45bb8c7d178e00b45fa8c2b184e01ec0d781cb181d01ee29380c1058a00e40d0829d0d261a6c34c86f10cee1c7c1c983951d9e037c2a6854f07b215bc07985bf082e046c0bd86310b3a1d943a9803b0d9a056c005807b07dd309e058802d184e00e2615c0b1005a00e464c822b188e309e0e481af0d3619940318c0f81722e5a031c03b020a018a5facc9318c600b48088c7d05520aac3a3869b0d3219dc38f8a5f193214e41138011003e3b3c099809294bf149c768449b836200e4116849b0a4208a452f8c47039206b434c871f18c632643ad8c9297e3082c26d4a5f80623ff4114849b08ca11b4116820f17ea162c52f8bf1188a164c6354bf18a42162c018871b0eb61a6c37182cd05e6119423684dd19b5297e018803919be297c0e481af0d361b8c5f882cc97eb08b4018849b0a4200e45fa81c9035e1a6c37182cd0a9a0c2466b4bf58452126c290820f0a9a297a5f8c2f309b906c65f88031007207340d8869b0dc60c2c1664bf1807207340d682ad054e1a6434a871f0cba2fc45cb8bf50a22301e05c820c97eb324c01c849f039a0aa415584c505e62fd464c8539044e2ff600c803317ef02e40374bf1992600e40e6849f06322fc25fad01118fa149c3ad8c6297e31a5432e85170989019e18c849d007a1314033837705a92f7e15682a704192ebe0338f2b09892e8613e900a973b12742624b8b85560a9c13c4aab8182037a52fcc5f045a30b201ccc0f204600e2373c0c10d6b0aa41559011044e14e4663468d8cc20b32297c02b059a19840334039807213ce2798489090e2faa279cc8d092a2ffa01cc039181d131e35e866889370aa415583578192089a17dcec70219069601e80688073409415682a7007231cc6468beb093a2aac5cb803d060e076401481af0d361a54332865d00ce3e1c262403989364094263852905f606945f8803903b22fda01cd025194e00e42728c26834b0bec0d28c010d6a00c417c81d90a5e0b320d2c2fb05f2127429481a505820aac15684f315562e1401e81bf0382005c2358bdf09ca0d2c3468bf50dce0d5c19e44f38a5213cc0ec8aab007213945c544c7898e1bbe15482ab055a1bbc0df44f380620be4296449b85520aac156849b098e13cc377c019044e11b40e044f385560ab40df44c798660d44620449b898e323417dcbff19b62aac5d982fb069632ca17dd025194a0bec01e8031204a329415582ad0382126c7d186ee893711ac24d8ef106af0d5c16a44c7898e13cc5558b9689e713cc35acaab176913ce35a84e509e51ad61a58a5f007214c435a4a5f95562e8235ac2ab055a06fc0e08aab002e11ac5d2833f07e60d545d7403986960b0452f81a508be1ad481282ab055a06fc0e08aab0072005c2358b9d17420cf417c83570dd1297e81282ab055a126c24e81c7008e2e72279caab1715131e0d2902505560ab426381d9037e07045f58bf1180e300401c801708d6))) (q (ReplayFast.packedGroup 6 0x1c0c3ce86f705fe35323cec79d0e070c34381479d8dee350a3acc27303811ca61808dd88e070c641808e888def0c2c17a8d548dbf00e40e681c918ad19e60c2810c8b871e8c3d2847e8b4b05fc0c481851119165643283d310f914ae21b843b16ad130e282847e88b718843764449810e0fec19f43eb8c3218842f943e58c8616b21d4c4130b7e3f1c7c68761029a3eaa1c8c191057d0b4e2b285b285a305fc7ca42c384c2097c4d142858a520862033c441088a0f940338cd506963be4657406785a212dc0338bcd07522e241f282cf063e2f341698b8919ae00fc1618ca707d62f845fc8391077214c4061828487271bc41c943eb890e00c416686dd0dca1bc43338cab174e2e341ddc3b920090b4e2438b8919ae00fc1618ccb1862329c16987290dc60e4401882cc87231d645c342d3890e32dc79184c30a2e0e42168c067045a2f3209ac0c1017e30ea06dc5370745019e22483e51712335c243802f059a1b9434e867901b2036c033840b075e04d45d68ed317f504d6220853708860e8c05e810701c204d45ca406781b6019c1d28ccd020e2ec2033c0db17120b3c25b832507ca335c243802f059a1b7c32e86e50cce1b7432d843f0886019c0838ba707720b4458a40678cb600bc2438b89175a019c0ec8bfa85a30b3c65b86291fc60f4c261837305a5036e5c482cf096e0c941f28cd7090e00bc16686e50cce19e436e843f08861104222897b12fa25e44bf879d05a2116c2ca80db018232fc2b28fd681b70b4416180db0132002c0c0811b065e0eec2958bac877710d41dd83b916f216941f54595887e25fc2228979005e0b343728667074a2ec4295c37500c9116e06c84430882102c20883af01b614dc05e83a287cb2e2466b82cf087e110c22084b7190e0f942248b9b064a041c4bd897d12fe0ee47eb8c810aba0e944c2840f1915112601f80470066332c5fb43e5990e2e2466b803f059e12dc5e683a919020ee41d58c8b07ca0b5c19243e5887e110c2248b14872330140ec8bb686b71bdc3a442d78066011c661403f9832304c6658b89060632dc30d8629096e121c768803f179a2f740cf82d7182e0ea42d68cb316310b5e16183b9059a1b7432d86f108b61a3c2938531184608b4606403f9da2121c6658b8906062dcc1618cb7087e110c21a8445059a1b7437286e10dbe196c37886790e3e1c0c32e8f1f18363cac6608c1707720e4c1c8883916122c5416b852b0b86026401f8f1d0606036c1f28595023606040ad835b0e393306221844105963bfc1d28cc09e57110c22080c1017e305c6168c0c9e3b332c5c48303196e10fc2218445096e30c42618f1d16120dcc58a4f1d8c3610fc31483b91e3a305c1d285ac9e3f2e241818ccb087e110c2208f1f1626103458a4f1f88162e24181848701b2332c21f844308820ee460b82cb1dfe30341db80bf1426159478e4ed180622f72665cb89059e3b42660cc0d1d5a308a659cc230b223062656c36f14792e265c48bce99530a440704bcf888611146604b89979e2e240ec8489195a14b464fc443088a32ca641c02919951a2e34580de982b15942d64bcf982a320c2358bcf193e0d1c6544c15888a110c5438c13190611ac5e783431829320e6418c77190611042228ef90686327a784c0c120013b4625b831e996f127424f8cb71959037e01680de998702e40364cb7996e406c661452d80620c3c2964b89888611145cf8a871711330e221844519853b3e221844505d5337e01d8ff899b702e47a14bcd979a2f625e7c441088a0ce25e6cbcb088211141a58ef917992f065e78c2d1781335e18182f9190d068e0d1848320591d9e01d8766842f1acc10b4ccb89123b4a663c3590772261a661c49f093a33065ee8a8717e532f60c6864105722ee67718f2c963310fc2218b271fae2c6222dc45d08b62ee265bc443088a127c24e8cb398262a1c63b4cad8886111460c8a87194532ae0ec81a4994f00d402380728943110c2228c23150e32b216ac43f08862c541b98b168083010425082d4992332446208343196d2cde1ef8b36994b061c31d844b12a21672646c26f0ec91c2631d8708990701247844c7d88e60e8a639c3ab0be931ae2a3898d81b20eca04ec37f1319026604c809d0015317e22184411859316e2b485f6988b1c0436f4c418882111477c4c3f8c7e0aca61ecf890bcd30e61ea83db148530c62c5843f08860f7c78f4c2d85963bfa175c04905d530ae1df83070b3930a62eb812f051d309e14b829512bd0016248873d0e861acc37180050599303e0298f669803192c2da45b78c8a16da5fad02b20512f462558b808deb12a417646b98dea1ae25e3c64b0b5a2efe313851e97730e4c00382d6976716441f14ba98b96100a5c5c59109852e0612081c496f717342fa4ac38b0e3f6a398c12b05111b9e061821b0dce1d1a35bc6b708b206b434986a50d661cc235bc21720161adc34c81aa8d5300b413e80bf03d61aa435286b70d26086c22c87468e63085c10a845d001207aa196c06f00c61cc411a849500620cb43a3869b0dc60b341848c6a865b00c424a87470d361b8c16686770d260cb4561830917a12b0e05f80e101be04d4561830919952b0e2b286b302e218ac1d283c9158632f4298821b04fa30a2561c2a9054e0f841eb8ac2865b125401881710c560a9c5df8c310e8e) (q (ReplayFast.packedGroup 6 0x74c6ca509b9b3e074c6f64c238056308a84cc237212f090411a4ceba12e34246808ceb03a233c2684cd0903ae07246894d099a1234ba84bd09703b6073c0ea8d9ca12f38446c781d31b6938460ec81cb1c2135661a183511ab1425624684871bd9424e1a183511bc14246244848f092a3a62847c3431c65423625781c29a130734684508b839a3e62844c02b1d91001e0038a12a10f37446c981d319e9421668f81cd1a0d34fe8428d3f19e607346855085a10a370c0e98d90a10b072c0ec8e1ea107287414889b6a10334b46d881cb1c1941fe1489036a0fb0de41bd8878987328dc51983d1145d291e61c8a46a0f71414774903ea0f3383473481d31a592c3e1b68b0ea0ef28dc51983df127137ee6fd83db07ba25126fdc94107c229526d2ca3506fe28ca6c5cda503a607646c54da59b4a072c6fd5075a0ea34fc1858d34a0eb0c641868e7492ab09844aa450f86ba143a839c02d19cd40c62468e9c959b2b348185069a0d241c61bf837b15b141be1bd836b13d940de08c86b49503099c5405031a06e40c2755ceab164941764ef82d1156d20360c287a885870b0c82e826d12ad1e563ca880c906f0d6441b506d8c7e0ae23cdcaef07b225c23cac79504da1e6a835c0e9046d41a656d837915f91cd639a8518a0cf18fc28c4f498c7e146439d8f48a0cb277c1ef8926a0c712ec28c5061858e0c82566d037030a05fc49649c7959a0a4c14b89c6959b2b341488a02a0bf03541d9505d85862a82820c1292081416e1bf8b48901b20343db4ad395a60a4c14b89ca95a728241488ad2a0b322a447548d9884a17ca3b5c63107be1daa454c8a911560a5446c505788423e7282ac4ef137d414e019809291530a4c14b88a8a0a30dc45a1504f830a05ec455504d86fe239a815cfa51559404e10e902b05193b6676c8ec2999b15c41308ccc919f4134809826d04ce233a826c8e91146097c46a405585ca0152825c3d111353fb63138fed098529be1e98a6e94db0f7c1ec8a6c8197032c1d6504980260084049504785ba015260fc00d183d3dde31086191eed3e4631086271f2120ce14b813c8f2b1e6c1308794901b20cc12f880ca08b087439850438c7e0ad2580c3df07c220fa556c63d0569274e4e98aad052a2c02769c291157d270614989c0932f3b4c82189971341410e1ef83d916a9265e1e88996a0830e7c204503f81460d8a81ec63b0c7a2bf281dc36f13d5333631e8ccc8143028402a503987360f2281bc18d0302061c4925035a06a0c3c18d8d34a06b39d41888d3ea0672de40694fd9814203ec02a4aaf960a275414a8aae81a7034c7ec4fab9fb63eaa818c97102f6274a812c539204935566aa837f06de2b921f5c56707d50cf6274833ca05f020c040817891770e041b688baa05b01341764a4794aa0f3c5234f17843a3c5c815c16704a9409e16583aca04b150c1d94ddd8596377280fc82b06da208a80dcffd100119fe136867ea0231bec36b42fb85f61672401c42502611e6e3cd8267100530ae2b485f4894b129426d467f81e615bc1f081850c7a0a5c39c867f0da61be43a68c2aa01b057c1e4500b84aa094c07d81c28e2f1c5c225407782ce01da804c123200308741464ffd834e06a41294ff9894a1362362cbdd052a04643624ff1894a135a76bc0291dae320a7f6c2d90731130e28484c29fc7151c1d94fdb85960b1c1e2454383520b2c2a1847e995709846554fd785e2014412c4fc5820e35a27d5cebd0795167e10785448b37167c300859a87330e641e24fa987323b2a7cac0af02f13e46204816707993e1e079867e9ef303fc12c4f6d8c32189c2d645af84ea16ba7b5c3d3148d3d9e02483629e5b087411a4f2b82ba1012660ccc1164a0f845b446db883a0a5c36d4ec781e2099c7638caa9e47059c12c4f2181e208f25a4cb4906da2da278fc56f077d332e7908cca8ebb12ec1f0875c9b930c4c1838dc8820303140804f1d8ad61262181c3031d153b1e76381109dff03fc12b475d8c721d72775c031035d3b8e80686969db3057c1e5414f82be3b0a0a6c17f027f0a5c39c413d82363de47e34113827a053409f410f8226053c0874ed396d2269c1e98b5a9da32b6c547825f13013ad613789729bd7013c0e24a119286289c12f8a108cff061433f4ddd873600926e7cdcf1bb30c5c1848cf49b9f33f41868dcc9aab2bf41b68ae6994f329c6f08dd3069237aa66ac0530385244e47f836d1225333615a829d0b39332e6af8eb51a9133061ee83df165532fe0788ed899670f647b64caf804e33d236dcf2d1dc61b6a655c5710b39329e6538dcf069a372a653c34b06aa3772618c31d00921bd239ac74d0e69308e2948ec8983b01241764285817e0a1260dc46508c209045c08019044d17f60d385fc875318dc1d446e78a621b9a296c4870a5930660c08fec982f00b40d745b7855216da606c2a5204d2fde1528eea97bb0a547f8473382fe3daa0cfc19f0e651b6e32086da976f028c766403f807e30725d3cba71762207c14887d897630a4c14b87be974f204441a82950f812e562489008971b0fcc19f4b89814e0d8a5bcc5871f892dce25284a70c5d21962138864847b15c411e4b1988463e42432c3971073049420247a588de119c26b47a38f460c341808e868f47354c17a8d488f3b01340bc470386f20df41bd89128def) (ReplayFast.packedGroup 6 0x3fc21c81c707963c1c5768451887610e47ae89f3052e19445a7860b02a213bc7c743cb9e0e10ec21c8aed089a3cbc7ac840b120a27cc14b83cb0d061b4439943cb82aa1cda07fcb130902071c07f83cb05b210f421c845116822a5632390e088a310f45898481038e03fc1e582d908723d744f48f0715c60a5c0aa8605083e1ad21e5c3cb08aa15d426c831e87973d74783843d087205540a8815f02c2065c1e590d50c2e189c22690e106ce102c5a08ae3167e26244f488fb052e09b4815873681ff32d476186190aea1154783843d087211445988f3d05be05bc07f8367152a2b8c5a08989167a097c13c84ef18b92cc6236846b087a10e421d8b3107460b6c00f833f06c132d621e84390876057c0b08f3d1662308616d850906cd2c4e0e38c21071e120421e8439087632d430c864d0ca2191c6628b1316162c7c591836709de0b8c26b8cdc998b120421e843918fe135c254836706f62cf263fc38f18fd32d60e38c211e0e120421c844d1e5e3d6476190e1081630440b189dd196a1404376836706fa10d429d82cb087210ec3c2890507820b8c772862e93bb10e40aa860515ae2c8c86989dc996b10f421c837d11f5304665a8c11163d32d61be837b122131fe6678309191d30860b08ec30ca229c621e843914e20dec58580a318230e0c4774a71887a10e459e8b1f01460df448841c7887210dc0e38b1d06f60df45b0820b121d071e21b843910da10f459d843b169a0b2c240870116f23f2c54e8a711fda0d9c0b780ab1ffe071c52581b718220d4461043cd86c20d8c313816f079931960978f82989332d41a18c8e986b3e441b045d38b9e174c23f4bed8a021bb25ebc37b06fa2d545e4c20b120d2ece483838316a90bee307815102b2181417d470581460d9a37fd07d107d197e253857f08fd0f8e10084b4871f326c32f83510dfe10ec21b8c8518fe0c542c8838f07c51bfe32f8705062a326c1a8835319120e9c5e486ff17d91c1632f835119090e3e878838e8cbf43dc64a8c9b090a1c1432f803118051c161a78cc5090a33641d38bd7005e31946694701887a10e421d8437169a0b6459d46ff890a00b45d986ff0e0a1c0432d869d0e7e372467181af1d5a31d462481cd186943de18590f6a05b193486f4a5f86be40b2240c463193612048808c95068e297a5d9c43b086e2eca882c00f00d9440e16c8320a203120464490ff86a6325287ec35119b1319621d84370b220b3462283e28903326c6328480a02f012418f448186a2120460180310cbe0d3c1a190168cbf0b3432f838ea02f118c66c8cb9202e331287dc30b0612333a87ccc8f21ef0c546424c6588c643cc64a8353068e322452fcc79202e31fc1c786f10e7a297c632438f8a4e10e421d838e986b30d477d8c10a1eb02140124073806a01ca879c30906a2334a878c6f10dfd406604080850dd9372621e843b2031338e0eb8c169937326c1a88ce2843314c410c42178bbe122c27841ab839208ec0d586b70d26117410b4cf7855615f43174c8d8306016c6464729899e132423f42f985f2372439442f99a0233d417c8cf69fff160c1e54d8988d6118c26e4d8789263ffa493c9b100b6249a6c1cd891b060d246c350ef883e104c4f9453b8a7e14ec31750ed89560712875c5350a6618ba874cee921cf17541474c5589aa147a27dc05b1329027e04f84fa98a3315462881788af315e42bb847ea1cb193c13b8390877f0b3c1df50e38ade0f642ce50e18856113286fc57b0b5943762bd90db85b23a9c86cc16f06cd3c7e07983d91e3d435e26684d31de50086010833ea1ab15ec1e550d3852e1ad2868c64d0899433e258862ea19b193422950cb834e07f27c9cf9304b1036e1db80db075d43260c482b6a18f0bbc02686eca18b13ac19c50c38c2a187c2d850c1886217ea85fc4cb09a23bca85ec5690bf5038e26784c91de5019e0338c9081bb038c00180dc935b0a4c4d64a1784d209744ab4a07935e28ac14a8a1693a70a4c50349c7938e274a52fc48b14bd425624a9094a09f060c827503d8c7240f2790c2671e410e662bf8398972b00ac5ca4eff8c9a3cba66ac5871dfd12d625a8cd4987315a411b4a47948e30e2706ce691b62073470650bba176075c0e88d98a17737940e48e36a17318ec2254e57868e395a2cad0b90b2a1ed285cd0b90f520f6442e50b987be0f442e150b783be42d635186d2a167295452183d9128142c616c8b788ebb06dc3ae50af86f6294a83bc37b06f20dac5a1506f82ce10126f4d06f1bd132b6095828e947f28fc1bf8cac9bf737ec83b4e3984d6268a6f4c9db06de2782688cd111bd207640e58e389857188430c8c2a895f12bc0e050ad9506098c4b84a85950a098c4b94e1b9c3634ec0e58dbea1570dfc4164d299c1234a40e58dac8f371e6c57f4f6b944228dc1368938928b3dac4a283d112793dae1ef8f6aa15308747995083a106289a709c22b04b1345668a8db72152340a68ace132152072468a4e139a62072c70950a983aa073c6cf50a79abe343c0e68cfc947f28fc1b68a52a14b0dbc5a250a3a14638f46f681cb1ac9428e8518d03039a3452851c1d92135428603081109ac7130425f89a69a23344467f81cd1ac538560ea81cb1c29427e0e78da09bd337a40e98d9a9f4329ec24a80311f4142760dd8278a12f425c13c4ddf9bbe)))) (q (q (ReplayFast.packedGroup 6 0x12dc22840ff80d605c429b8155086a0e841ae80fe82e301ac2b5815502e2160c4588435086e0f041cb80ff05b214aa2c1c2cb05920b1c61a43c189860cdc4c485d308fe0cc43768175078218ba0b8c4fb02aa22c40358439086a10dc437886d074a03fc16c82e3163a0ffc2a284c308fe05c42bd8d8882e30f240b781710dda13ac317454580d6125c1ff452b8dfe082c2c1415582aa13ea28cc437087614241bd8383162a241c16d8704831f140421b843b02c2063c1b3890705b60df458a44078ba611fc198840682ab22c421b843b08722d34212842716b227d428c8155052e0824577415580d622c421b843b08722d3421284270a3227d45ac840b0a8e182c0aa86050bce1d84342873717911466458843b086e10e45a6842516b201ac205885d10be151c305860516aa13bc2f1875f0e4601cc1988a430a3214ac2aa85610af2130c2a245198c22181425e8518916311344588421152a0f2a458c44d08163b0c7838f5902be05844588f5708422a544ee48b186fa11340358439074a108407f8f2f05b223bc03a83c290c310e421d8aed04da264a362c2711e1917762eb828c8aff1c042bf83fe853b0ae414e85968b9f23c41c18b248783187c1e081c68b0720fc1be878689f713ec2c1459f917e0e0c5294545886a13ec2a2862f07f2160e87e8c888a8b2ddc1a88b7c89f70d3c87f44818a120b8c1b343ffa1f643e21d0d0eb0a6e14cc0b883c886670d4428b8c8e80e70ffc65c8343192901ae039806b05f60ccc03580730c2e0e821ffc34706a231e21d0c4211f92057c227439d8c32185c86d433788da11c41718988866701ac039843b06660cdc326865116b60e0c485838f832e1084227433780d60bec039433380d63c1c039838f1936184421e815502a2181421d833315c2108454a844d1eca2ce44c3865113ce09b459a8297056a1b5c7a486850bba04e406c83b686670ccc03580730902108454a9027089a3d942278fc30ca205740b0819706623b9c1b3843b066e0df41c18b1710c23dca19bc43b121a242445884ef083e3362199c06b00e6186417dc421089901ae19b82fb00e6120421d8437073a01ac16382d905ba0b6c42e85d3075a0ecc0e3840b084a109c06c8b5913ea0e8419980eb1fa50e8621d843710ba054463286ed1582189c261859f0d8901ae1ce833700e601ac1998b8880d701cc24082fb066e0c8421b843b01fe217c42e83b307fe173c01a83a106ce3b343138b550a8a0e0c064806b120d0e8601a83a087ff00d426183670743028c055806c873b0cdc17d8073090210d421d843705960e84190839710ba0e7c1ce84c306c20d9c19983ff07e605840ba8edb076d0e86165833705f601cc1c78481087610dc16c82db10ba0e74261847f06621bb405183a118920c7452184fb17460d0c5cc43a1887610dc3c3890705b20e844c4445b8252009219bc45b087610dc21e8b3305f601cc2408329064212a41708437087a214442985d308762ccc1cb83ad07660cdc2049041025a03ac0124337887a10dc2128b4708160cdc075843d086e214c4288fd2866f10dc21e885110a6174c21d8b3310ca27ac06c839702a20cdc23f865f0a8a083c11286c51579116e21e843710a6214421d8b3305f601cc1c78481072e0ecc01a8399063a323c1a88cdc87330e5c1cc8fd5078e187c2c181671d7a11fc19b840885f710f421b82fb161a1c0421b843d05f62c3422d84a918fd116e21b843d05f62c3460e83c285f701cc17d839708b52626261836106ce0cc40b78fff08fd1c063808c8505ea3282380c2fd061231d22bfc4a9202a0f0a22dc43b086e116a17dc43b086e0bec22dcbd716290f0e1e18c85061a2eaa1e1c31706122e621afc16702de116c20442fb80e603fc17d86270c420d7480183c885f701cc17d816f0dda0d7c1fc83ac86bf03fc17d83c3086a05c4317807302de1bb419980f905ca0b1c1af802501d60eca1afc437107e1bfc3d4864b10fa43cc5808c8485f703fc17182c700e6120421b83c90c3e15fc0e386ed066211fc41f8c7f01fe0b8c24083c90af613720e3c16906be102207fc3c7078a05bc313836680e710dc21c82fb10da10f459d843b169a21bc07f848100e61c047f690d9078d01ce07f82fb087210dc21d8b4d1d962a741c78b1d00e62d8c0e383b288a310e421b8b63163a10f459d85011fe226741f08cce838f10e421b80d9133a099c0e3407381fe2634228843705f610e458e8309062e03fc21d8b4d0af60f2407e83b300e62e62228c2fb087210dc07f843b169a15ec1e480fd163a2f4c642830d00e62eaa17dca9505f60f2e21d843916a60f2c7838aed1eba43bc22848fb8aea15ec80642fb952a3c1c07f860b087a10e40a8860505f60f240af844f0aea3b0c2058651085a23ec57189e913122cfc5a08b3d04da0a5c27789059f160ad247dc2fb01fe0f240af8ec30ca215d41e2838f09020b6417184d719ba0e3c1a88c8e85f703fc30b8ec302be0f1c226840b1eb23cbc2c1857b0c4e2a547838481087223ec16c82fb182123ee21e843902aa05443028ae313d223ec4c48b3f168209b414b87371f4a0ad2010c02108fd0bee26e851e838f0f8417d40ff887210ec0e380ff120a2a545a94905838e3c1c21d843901fe2bb41c78c9b0c2205441e58651169e3d744f98297120a17747a449058876) (q (ReplayFast.packedGroup 6 0x3e41e445a78c922dea2c3c78906e221522c1c351068e3a3a2bfc43307e60eca2acd041086515161b88ae485bf0b1c16f8fa908fd14de1b88a3c8a6707b425a449b84fa126c0f54335866a1bb2297c49516fd14b62bd83c88a5703fc86f40dd9e26037228cc5871ef1069608581a489f700ec27d423d847a2a1a27dc1cf2039135e27583f9067d131e07884c71e4113161488f52827b105c09e448184be3e7a22dc00306a2334222bc53d044d11461db8b8d076510f6042843586ca18647974423854603c4344409d813a26841b7898a813b0db404e440582ce0a321ffc6370236105c35a43cd8c6641521e5c03b090e0c4c29743c384d63b821e0c27119a90e862be85b4873312f40ef410f821e06147dc421981860862080c10102f10d7624a84891cb90cde1358eb48667269c1348b0285d311ac23184d885c711bc23384d8853b11c423484d8847b3b2c75c423b96f212d466a41ad8afa09520d5c21f04a1000e6318c25000609f40d54003800606ae0318c3280072fac01c81ab0006311c0e4823b035a115c35b400383562fac15682a700061cb411e8029065a2e5c05c822f1926083464c84e50a22085a11ecbeb05560a9c3a3871b09e632640acc5a904f1000e5f586b302b2115c22e87470006086a0d5cbeb00721a4c35981ab047a311a0d5c23b0356000c10a423d8d2608f40acc6b30d4a07ac1968009045e056410d423d89ca324a0b8c49f098905662948c9882ab06140c4889e82a3322c222844106863be4658412d802e4412094c6a503d1040e09281930846052a07fc5610aaa11fa039c4a905d101ae03580ff1df201ca035c15901fe01ac21e843b086e2ccc14e810313d605c40a882e105be04a421e84371316156421b843d10a2214c23f843b166610e459d83971d962a5c25b85d30a8e182c3028155047a2d147f287490e961aec3908f21041e0b8c097812d157a15a40758b47075e0a5420585e685c7214c42885d3080a102c212828d168e2af414a85e6847b0e5c21a857b0b523f245ba81670b4213a4204412d825a116a094c43b086e10f407f8b3302a210e459d817105c2214c4288329047a04b40948033004908f621d8437087a03fc599815108722cec1718fc90c4e185c1cb829d10a621440b882df0ba6040c4f58405084a2d1c28f8b4318520ccc11e8abc85c710dc21e80ff08762ccc0a8843916760e5c14e885310a205c416f85d305c2059c07c8409031e0ca211ec29518e1063e01990f482a310dc21e80ff02a105c621e843701fe05c40a8c151161905c614e80ff087a10e421b8b3b10a62144190843b166600cc1cc415584c628f20a8c0ff07860ffc6188700820703fc21e8439086e2cec21384fa81ff0a7407f8617031e3f6c1ce823d020605c430c8437066e054437f847f06621bb405187030b9d054617180ff0c2e063c7ed8103066e0e7411e81710c3218540a884370c96194c1cb88651f7e3f240aa8167066211fc0d4887d10521ea4580883f100e0ffc1468bb1096e3332171c0ff0c2e063c7ed8103066e08f40b886190c2a10dc171864511020e5c23f833102a90b8e07f8617031e3f6c0818337073a08f40b8861900d610dc37f847f06623f0c37685f101461c0c594418f887610dc11e829d10ba217c081817101fe0b8c7e1833108fe14645aa864501fe08f421d843705c60a740b8885d10be040c7e1833108fe14645aa835d031e0d7e09280e902950d7614e817101fe08f421d843705c6217442f81031f860cc423f851916aa2d643298aef13ea107c14b8c6c85c70a7421d823d086e217442f810302e203fc30c861500d60e940aa833108fe0b8c2bf8b1485c708f407f8619087610dc16d8367063e028c2658bb2853b15ac035423d8206056621084fa820703fc21c835d0b16040c0ac86510caa21841ce823d09be0ffa11ec655073a25f41368ad682b310dc21c835d0206267421b843904de292a081c0ff087210ec21b8103169a05641ce8b1c82b3040c1ae80ff087210dc171815916ca19243228af7053a2d820acc35d06be1d5436c87490d76040c07f8615087205440ac843707422bdc11e8aac874303fc21c84370ca62d841c48207121d0b8e1ae835f0ea21c8c08180ff00d6151c308860b08720564302843705c6418c5b042e38c8a194c5b282e315ed0d7e03585470c1e18142cc83150b2d0b8e30a87490e961aec39085e5047b0a5c14989fb158e3ac4804820f047a2a72081c10301fe191c1e5410381fe194421c810305c60e7458f42e381fe19441ae858b05e6151438083ff05c6135a081c0ff0caa0d740358439073a0dec56b83a1092e040c1af829d80d6151c30781510c0a145c14e43a181fe191c1ae858b08720e741bd8b230caa2b5c3288a7109de120426b810306bf337425e8c950a5a300a1aec0ff06be19541d0835c86bf03fc1af8619087210dc5b1864b21ba2d841bd8b1c874310e43268af9133e09a4527435d81fe0d741afc439087610dc5a6864d16a10d761ae80ff0c3a186430a806b087210d421b8b6321ba16842d38b1d18b20c54629435d81fe10e4326865116ce0e741bd8b20838f179c7c48aac820701ac2a3860f02a2181408141718ab201aa0aac361038e1bb207fc06b116205540b885370a6603fc1e682d906ba0d7c1e4435d80d6119421c8435086e2c742aa83a107fe) (ReplayFast.packedGroup 6 0x1fc2011c7f90ad21ff42a387a30fe618fc01187bb0f6e1fc427785c10bca1d8c36c8c3f0352096c07482308b7f20dc3f740238ad21ff42a387a30fe6008c3fa87c50b7d008e3d187f30ff215a43fe85470c7e11d43f885c1083e008a3e2c7630db21cca2dfc4170b7d1ede0d487e28f6301b469f47ad9a3e09f469247a581d208d23d1c20704121dd43fc838b1e0e1fda23ac12f08e91e860d48f328bff065c7af45ed883641fa283c50703f917ae2f685ff0bd51e7e13883908b33187c30b890f051904362b880f10cfa1af43a6810d1e42166406c8fe88f07143419e40058a5200142a643e5802a157430f90d707c90d6e871835b1e3d1dfe0a4877d810a3df22eec637187a0aca23cc4790f45170e0e98d968b7b00542e885d50e5116ee3ef877900be205223cc309062e0bf46a1447583521772237c17f02fa1dea233c3810ee5117e20e85e888070e043bd43d587021e321a4c64b20410c0e2be825685c716f42dd845e8597173479f42618ae209842cc42c9830a41b2163c6f1200904f620e8f38804730f4399401d8ca60e4200ac01d058e0b24165801500462b0c7ed83c710c2185c30f815f08a6100c55e83ad075e04f42b4822f0f9e1dfc72d8fa11b65008e00a8883002a008c171885f1f3a1df423a846f08ce11e42e182c905961f2c1d683af120e219c2b4822f04da21ac14b8e4d1c9e0d2472842e3802a241c43f830307b20f5c171884886071edc1ea879f05c7274c171413d802a220a011c0150046241c3d04023802a11e4233847508de170c1ef890710cd00563c1813d00462b4401180150f061eb409e4023804600543d289dd10560c0c3c1813d07a60dcc3d847a593ba0054011887b10560dbc1814023802a1e0c09e802310fe1e861e88aae8607214c42b87a080470b1c411401586063edc0118015109d0c0e3c1813d058e20ec42d87a508561f141ea8887111613bc563830305ee3a823e2c85b085620f42058847109a1f14277883313d5216e41d82e2907b20ec171883c909f10b4049483d8f0604f4210887307aa20f2419c17f0c7e20ca41dc42d0046005477f80928fb70a5c1ff47838fb610b43ed8783058e0c840478f368fb70b1c01180150126272441d8783957a2184560879e827b04f43be8783004600543ed483b81720c823edc20701251e0e2168147029204f43be847908ce11d4237885f1e821e0c4f388668f0711e4233847508de0b1c32785c3057e0f742d4831f107504f64f489f3027a21ac3c1842b10bd1e0e0118015012620ac54e413d93d211d4237846708f2170c163813d10be0f743c1883b0fb6213a09ec7cb052e18dc23a846f08ce11e42e181850f96008c00a84210126216c7db8863027927a623a846f08ce11e42e1886707be217c215842d13d221aa557c3d30f6d27a623c846708ea11bc2e187cb155e219a43fc9e910fd2b461e783d30f3d210618a8e888f5b21041eb87ac958f0b1c1658e9107723a2a181c2c7061e0c0a4e9c2c71f6e274a560c84107be212255ec861157a0f741f0887e957b21843d683db0f6d1f1621687c490c713bc4314aaf852e05fc20583df04da217c0a684210dae216c342811b02752a761b6884e94e316a418f49f381d215947a049eb9e0e1df24f4c3d107b21eb24f3c3df0b851f6e1b9831f09aa218a3c1c2c705921f6c81f87828fb70e2c3ed886293bb0b1c4e9cf37064127267ed8617058e0b2c0a783c68eff096c3bf49938afa16c209cc17f023604e22dfc5bf0c6e179a361c6c317b926360b6862e92fb125477548378afa094a3f1c12305111e5617a830b1d3d1dfe15f8794803b007405c8f36803b0b1c3d1801c88fb087412982510c3e101200ed061003a11f441b897d08ce418423788370efe1f8a4bec97d0fc6262671b81cb1bc925f63f1885583b2074c6cc4837a0c21f8c41b90a6803b00744be48378592355c1638d5320c2119c2378988803b418416382cb158620ec4c6801d04e209cc3be879f10920614079863d0ade0ae4369867d0e9a19e46358598803b41844c687e3058e0b247328e632102007442a8836931b1f8c233846f058e0b240ea81db1bb6375c6f2898989b61f6c41b477f97e21dfc02d879e92fb0b246a48d570696358243bc18504d241b2417c61f0be920ae16382c9207d208e26a831e8efb0b1c411877d203e21dc5db882e8efb208c41583810ef921de16382c912f9208e16382c910ee208c3ed882f12fb0e0c81f877c90ef0dc41b7877d1f6e20ba3edc2c705921d7a3e7c7cf10ee1f6a4a2c2490389215e1ef83d310ae2184427490f82ba0afa486d0a31a22178469f4883859603a41d7487790ee220a483c2cb0aca0eb243bc41110ed21be13b8f0c8fa718e425e8c8c8f9f1f3c20b841d10dd1f3e3e9840f0f9d22c610e823290c315ec7ed42e3858e0b8c18f48558a1a0b1c16480ad06d120fe0b3815f02951d7e28083608ea302b475441ad843a06b23a5c19102951b6e36d89b08e930a4c4df43b587fa0ed239bc6db114d1cb68178f948e47190c2da45638ac6126238dcaaf0e36272414b8ad08e370a444e947018e02374c1a18de08e030d441a38dca8c1703e422180cf0c163b0a37fc51901aa3b2a35bc57b2071184631386190b690cd605383348c1f424484a8dd3090637422adc5530ab611fa305c617079118164a290b28b9f))) (q (ReplayFast.packedGroup 6 0x82c09b82930565105e086802303da0834086808f174d100e3f682930fbd0fbe0868ba707de20a21eac097021a0f543e08829021a0fbe047840287ab025c1f787d91102023c1ea43ef812e18dc1ff86d70da219c439083ef082e112c047841908bf008c3c38095031202d41a9844f834e3ec2225c4190fa1108e134825d0f25105e20c87e687ff0adc78d880c87df18dc04b807d021a06a41ff85e70a8e0fbc3d287d087df18dc0c68f391e361b5c36786710d9a0fbc7ba8071081f412410581f186fe1f52038c437004607b4047820d03e201c423341f18702109c3c2407180460a9400d81a7002638746e08e4503e207bc0e581cd0d2234f405a8e810b1a01c426a878a87ff17041f8c81907df1efc04782b387021de204bc07d021a008c0998ba7012e0acc1f78153023220443ef88190e66107479c86d70d9e1b4434286ab0e420fc430481f7036e16543ff43f18c6e06a42f3854707fe044a1f7c10d00fa04cc5d3809705660fbc36b87610e661f84408882907e2170431a8181083a1a0c22f87150896008c0d38595100206dc1a88e1687ff036411a43ef8d0a043403e8133174e025c15983ef07e3306441443ef8d0a0fbc60c88188567025c086807d02662e9c15983ed0fc21f7c1f7c41f05610fb623481a708e2412405c8d3f1dfe1362159c133027d0ac631b9036812f043403e8133174e025c40f413784160f5204bc097026641241058119021a20d4444863f0d69025e2058097101e04dc20d8880826f06a40d3844f02be096430b844c812f0464086883502fe1fb401181a9034e08e40db825d1be637fc70482b105061b4c36b86bd0d9a03d44348097026e21d420883f111020e3447d8278826f057c1cb852d04f1025e205841b089e220203ec10d035211d47a682890f9616e430a811502ba048c03e88350fda203c43a87d904ba05fc09b82b3012e0fba159c70f0db23b84836888108aa222209bc02300fa1fb43e5880f036e0d1c20b409788161044229888080fb06a414481230f96043401182b307fe17a40db80970f82097409b81a91e9a18841448123021a1f0431b832b084611d43e687cb0bd2059c0ae81150c2a16e430f840f00fa0fb41c6843308de0ae436986bd01ea0f243e4446f83123cbc3b8442380461c2c38786ad0db2027c77082b90f8e1f440c483650ee101f60d481a71c0a37e46cd8e0f082e139403e85df0d5238ec1178d70826f008c23a81b7026e09ec0d481a71c6636546fb8e030bc2177c24784e51c6238d434083a51c5d103e20787cc812f008c08681a90512048c15983ff0f9617a40db8097082f11d413d81a71b3e37f409b8e3309ce1a943498a7b1c55025e23a810d052e209c20b87cb03520a2409185e90846025c237820b09de20b2211c475034e04dc6fa834b1bed025e23a81a7012e364c09b834b1b2904de00a847b08d211dc2388020812f0054272847504f611ec0d4846908ee069c238848f012e380453d86930d4a139c0108e02812f11d40868827087206a414481151e9a16e413d80230d020fb43878687026e1aa401680bf012e1d1c211868a8d0314c45d086e68bd3200414b87bc87ff1f8414b87b88567043401183ff056606dc2f443ff83520a2409187cb08ea200440283ff0f790ace08682b30bd306a4144812308ea1f843f283ff0f710ace086847503523d342dc82890246069c0ae81150c2a1a043e087cd0c6e097415986d70da21b34390840f0bd23d841a58e16881f102c20784530fa11a060d4828902ba3d3430a84750d02102c20e841708a621b2340c10d08ea06a414481150d02209c31b90d28d0304340d48f4d051205a4310802307fe1f3c34086ab0e0e027c4ad882106561bb23e7c115027605ec3cc410d840e04323ddc1a9034e1eea3e5c1a9034e1ec67a682890c3e3c8a3b2c15f057d04363d88765041204343c6838b111104363e587b504121ec43b281a70f9e1e240c585f7053a1e0408685e121451c5e2fb84d8821b18d40d38ceb04b617dc13888850f5e20241ef810d0e2d1f3e3d8837f0ec91f2e10487b10eca1f163b9838b0fd11eee13a88368f6f069c6f981cb1b451ed600d801300d91ec632a8f5920911eb60d487ac8ecb1e1c3f387a900b6082444085f710fa1f9c3c3801b002621e4319806d0f52060c14e81a719d6096c01181a9097a1d94689885d036e146440347a380b61ea23d0d0bb1c191e460e78d988f03069c69f45f7835209dc2fb459588f606a42348477034e11c428c878104e616523c0c1a9034e146423d846908ee11c441b85948eeb20dc3da473b803611a40d384710026439426c87b08c8f192c62a45f78aca08ca2dfc7d1052220622c3c77b0ef20a443b842b5a0ce1cec61f4139831241b2011c0230406080409c858706de0e0c3c04139815a14348654023804604e409fc20b209104e6011820b0eea3b741c087f6804706a401181390f4a1eea09cc1390f421fc401187a30fe61fe431f81a902fe0a4411a823301b2096c15a86d70d0a3d2c205813900461fe41bf84150fee1fd432385cb0bed04e63fe87a30fe61edc3dd829702fe008c0d485bf027e1b5c342823501b21e443f884750fea105c09c47918f461fcc20f8f4a8b7f1e8c3f981a9034e096c3c8826d04be16fc3fd47b7804606a43d240238f461fcc2b487fd00460a5c14987bb0f6e) (q (ReplayFast.packedGroup 6 0x10342ca8cbc83e309a43b741ef8352069c0f7827d1c0e0d1c70141ef834e37dc1a38dfc83cb025c09981a900e23ccc21783f083c70824009410d80b602d2076c20904f1004e00981a900e23ccc3bc83831035004e0388097033a1924214801b00261e7c2fb806d053a03b40f187770f261f74086880a83c7008c27a82a503c61dcc3f587e50f1e025431c857100d604742e28183197d078e01184f5054a06dc1c187850ede1e2c21c85c50d7d03b600d801300da008c15287890fd221c43d78809110a025421c811d0306131c13e80ec827f10bc4034137885e1f9a04bc02303da025c09f81370419025e0388f0b012d067601181ed0419043602d810c826f01c47cb8096821b12f43d640ed8046069c0db805b1a0d025e0d480711e66008c15281a7026e03b404b810d040e067440c87d10fce1e1c13f827d02fa06dc04a8c0b0bee21f426387a8833b0dfc0f18437021a081c09f809701da04dc0d480711e66008c152881b0f1209fc13e80950bee221426387ae821b04fc086882d06fe20a2086c1a900e23ccc07685bf027e04340d480711e6603b420785be812f06a40388f3300460a940d3819d012e0794104820b10021f0420b877b0a32025441283ff0b2a07bc1398799106203cc38441ef80e206a480d823104660eac7cd4097833a201c04b882883cb06741bf8809105a025e1388096833b06a40388f3301da06742df410d852204320cec1a9034e06743de87b907fe165465e825b04d620dc3eb419d80e203b40d48f3305221ffc3ef83ff07da16545dc40ed835201c479980ed033a07943ff87bd03de200432081f10c8a41fc20584110bf2172c40241f186fe20220f7c20704121ddc1c5880883cb06740d480711e6607940f881ef1022081c10482b083df06a40388f33004607bc0db87de83df06a40388f33021a06a40388f330046082c3bc809503dd07c60d480711e66008c27a813f103507960f2819d2092081c20141e58352069c0f28dff026e0a040ce86411c424124105835306fe1ad43ea41ef9e363bd40fb41e5833a07bc0f28023036e19042f687b883df008c0db820704121f120f2c023036e1f820f1c18d031606043e082070ee106760768807026e008c0d480711e6620640f181e50eda176c00d81a700261f9c0db8dff1b2238841098211033a330c685419d891e008c0db819d03b200a43a386930d2e002c347872f013600f427c857309e22fdc35884a281db04dc0d480711e66008c0f981f1105220643e881f50f0e082c43c84f50c7e131436b86d90352069c28c885d087605fc0388f331032046401182a520fe102c20a886d0b961c3443e856f0c260a0c6ff81ef01d907d6058904881db01c401182a50352069c342815b027603b40fa4417902204643e04403841642aa0f8c1f120910ffe03883c3881642f20f8c1f3041642ac1e1841b03e10f0e2ca8f3883eb09642058f9a83e7006c00987bb040e0824036829d0f021f143f3409780e206a404b4137826e082409b81f30fce1fa4103838b0ee507ce09b801b0026081c0fa88790bee01b40f9887d053a12f468f41f5826e06a40388f33040e07d4158c81b07161de20fac01b002601b423481a708e207cc6838ced1a32073438b87ac83e711a40d384710e2e362a09bc137105204fc8554137826e06a40388f3300460ac414887d10f72190420186450416161c04a83750f8e140428f84b7070e1f0c62a87d7078609ac36986cf0e9a1aac0fa81f30c1a06dc1ff859c880704dc158829103e21f421ffc5950f790ac601181ed05621f9c3db8d19027e301a158c02303da04fc10682b10f6e02e468c42b186fe1fa209bc1a900e23ccc40c81a900e23ccc09b8811004607b410681a900e23ccc3ef80230ef202543df81810c8a0dd440b8501056207cc0db87ff07da1b5c33880b500b61e5a1f6c1a9034e3b841e1825b106e2072158c7df00461de404a86af0d5619c436780b5078616ec62a881c826f06a40388f33041604361bf881a812f15a4119407d887610e442c4071812e01f40868071026e1f843f687df0fca100c20982b10f72023c3b98189068e3e3209bc09700fa0fb4105813687db043401181ed041a0fb43c6838107aa220476e8ba687db04341ea8ba707da0a4c3bd83811eba20a21f6c77907023d7440c43d5868e0ace1a18e7680e301f4038810d004607b4159877b041a0e044148b1920910ace08687e1041620b41bf8829011e2e9c1f64071812e01f4086802303da01c4106808f174e04dc3f687df0f720d141584137821a008c0f6820d011e2e9c05c8347089e3502038c07104161e348248b1907022202038c07d012e082c09b83e9021a18dc824813316320fc414983ff0dae1b3c36886710e4201c422f8347137d01c62e082930c6e063420c85e700e23ce209bc77320922c641c087e6812f01f4086802303da025c09b82b3082e1f02159c2b3021a2e9c047802303da0fba159c44b05661f7c3df83d5002a043401181ed08f611a423b81a708e208343da8b19004238646de81cb1a71112e086802303da1f6420bc08f07df3b7410642b385660f56047820b07da1ee2159c10d004607b41069049002a1ed42e0863708f611a423b81a708e22c640108e191b7a34e40e587e50ee6432420986d70d9a3dd209bc07d07aa0fbc09b88810526206209bc3ef082e) (ReplayFast.packedGroup 6 0x332460483b900d10b1e18b843f08860b1c4ca81070daa163e38a8bbc858f0f7c18b8305068a054436a86af0b1e30241d2822b17f21ab45f082c70ce5163e1a281510c4610fc221816d0a420e942b4822b0dce266c14689630c0a072c2c782930e1225ba2c7cc6718d22f1424a8f548a4332745ed83b3092a284c62f85e8877732041dc8c9e82ef0c8425484d882e705940bb8717045203642908317087e03a40b986b117c22fbc5f480c300562e5476484910dba1b842c8858f0d661bc438f821b077640145b8835b07a224b20b9c317005205cc6488cb70b2207647cc41738e2e110c21f830504520c5c30281cb02e61c2613887091f42304a384c1ff1e5105ce22181730c52111413c870904b11c5e7f18547068a05441d38c5f04691c2e5f08bbd17de041c38547159f422f2a294c46509b1148618b84430882116429085290a4e1c5438b81070e520e8c05e8a1307f11ca638a8fe28e2f110c2208bc08e2b0d140a883a7045230ea36ac22f0daa3022358c34502a22fe41d38bbc860b162c18b83050b521ac401486d51f420fe46c346d59f423272358c317181217b4338d08917dd0c1618b861b0c5216b436a8107068a05441d28c910dce2fbc5fc86d5090e3d520bbc61b0c5205dc60a867082ef0c5c2a78177060a16fe1ac8441088a3be463d454f887e110c222854f16190c160b283170ce216a42c5802b060a30242f68ec8860b0c5c7d041778cbe0c5c5f98fa118ed05960bb81730c3610fc221816502da18a45c885bf05e6314406983050b6a197c62645bf8d622f9438a85bf02da05dc0b9816518a11c56625834502a212547aa8c4f074a317c630870b185d1ac63588bc28e1f00a40e58cde8dcf324403386e719051ac61a2815117ca0eac3588c4b05e63e82385c4911ea11ac60bb81730c3610fc221816502da18a42d886b08e132a1c190466789f6198c33386750dca3c24166848d17b1068e29381a28e0f3d1412c46fd985a0eca250c20909bd01a664e8bbb00d21282330c2f30c8e324432f8b9f062231da034c02900d23f9a323c2f3061e191a034c66100d11b9e76a80688dbf07342974069805200ec0e580688dab0d140a883ab17991b3644f889b07a2228a35fcbf907722f3a35ac34507560542358c0d318a11abe357802f00562e0a357cbcb004e2e6a356cbf915562ef2354c443088a1a2e25482f08d13082c03a46878aca16c2341ccb717151a0613e86808ce310fc22180d28cdf0bf463b465f8886111403945d386320bfc2e98bac8c8f335c2218445190e31dc18d82eb1735037601780dc8c0307f410645fd859e0c822fbc2f506022e6a2f6c5270a522fe462f8be08bd712ec25f89b88b7316e44f245e9817e310a2f3c3d307ba2c6a2e9cecf194516fe0838109172116ee016908a868b31041a243f98a4e14a46408c5f186d0d161a9834519750ed61fc83b4856b09ac25e82b483ef1b7c0fb45b9938227322cccc2712460a4c492459584e2166480982550c2a1d922c6c0331f79161e25a8b788af315cc4c783d1130d15ce1e98b368a9f2c241e98978893714a424585df09ca153c39e86a50d66126a2adcc29044d14fe31b907e8a5b15ec2d8452b87b23e1a285c1611d8513e61cb83c6898f01443ce44c589a6133415244c3825e175c80044a38c92316a23fc33f09d617e223dc0ab004911de048808b056101de1cb8fc9084a01da23acd61061a3a5a238c63309de3f1a237c42108a6057c7e44467895a433a00ac0150ab5117e00a852a81ff005407f418f802a063a203c015080d113e00a85d28897005432f4121802a048221dc01521ad038e00a80e2887300542bc4437802a3e12211c015217d105e00a8728882300547f6440f802a130a201c0150a150ffe00a8eda87e300547c043ed802a282a1eac0150bf90efe00a8ef2866b005475d42b1802a3af2012c01500490a9600a847e853b0a5c0a68f890bd50a0e29f83f507450a060d481a704e620da13fc6171e5d084e28086468423362c8428cec83ef00e45ff81d117c507d626a857b180105ae0b5898c83cb11940f241f38c6e1d220d6c5cb11b1025e04b8d08831b09cc0d64155831a05520d5c0f7035507c62828334814b00540f68023014907be223905a83cb11b481241e3a0ee3aaa0ced07b0e0904fe0ec8ed6812f0754708407d82f61daa038c0ab208d008631e8caa802701c404b8431002a01f4038809708f611c423484770c8a10a4010801307aa004c73e83531cf501f604b808f00fa025c0ce80130e761fa203ec383012e0674009873b0ee5004e03e8012826f028c376407d811e025a009c1ef0026025c0388381026d004e0f781e300e2025c0098381085e20a2009c1a9034e004c12d826904d61dd4211401380260e040f7401383de06240118095002601f40db81f1027e1e8c05a413f831219ac33786ab0daa1d3c30182b880fb025c09f80708027004c0f281ef012e01c421780710c8a025c214807d023a21b203ec0150352069c28c807d08f611a423b8471004206a40d385190312008c04a82a503e2165442e81f30cb21a241b886cf0dfa214415c850106c218041df41f38352069c28c885d01e61ea20f8c097085e01c20f7c01503c6079403880130c8a025c011847b08d211dc238877b085200843c2877303de06dc3bb81f103e610bc3c341f3888e))))) (q (q (q (ReplayFast.packedGroup 6 0xa942c2820520151afe71c89708d6b28cc49c83d3145d1ac611d80d28d5f37940ed8cfc85070a0c1d946ad894e1622354c599126512964a084a512791a562ea85d109891a0e4a68a6d14e919d650d85c114ad19ce31c859c8ce3124424a90311be119be17582f70765199e31386190b61198e2548ffe889713b4225447588ea0c5c1848d4e8cc31ae4802465f862e0c2469546478c3e13b42c243db9982269c4c083db13410fe632783f88c6b193c7a7462f80160bba21cc439037d18a65238a2114721b6c519462384be285230dc1790389092612481508bef035c01245bd950616f457f45ed830e22522f4c35905d916162c285810549179e5fa86cc8ba70dfc2e945e389d605422e9c381122516fe6078cca860315042ec42f5860234dc17a8d3486030c041868e6e8b7b099c4b845bb80062e4c1898c6e8b6f34741a78d1a8b6b165c30f87228b5f004c32284230be916862598944820b34ec0828d7a8b2f157c2cac6430be9163e0e28121066a04722c6c16902c2052a2bcc57919ea0c646e8457986160c346804573828e050c08e454f8446009224fc19b023900ee01d849f175d153605d80b7023914f60218f668683113c1a0453b810e0472222c445201d14c6574825f153114862d484dd04f2129c70944c785620f1a060c0ff01810f3e26383d7079e24b44d2829712e1131e2638521052e266c2f38b588a432bc41c28aee898f27d41c289f6894b0f3c1e98938890f146c252434189d60d02233d0b70571115e15485bd02a111167ad8c2c825704ac221c1270049110610e8594887f02940fe4439809e012c08e43ff82d23bdc75b850506cd0fe62be85ae87ab15ec2da43bb8776042c0838d6a877733c40848ce48017002c26343b980163ef21c9c00b0b190d660058466868b002c396410180160402197c00b08ad0c16005902e85ef002c29d42eb801643aa16ac00b19ed0b1e0058b728583002c78a421b801616da102c00b0a7907be0058fce819f002c06741af80160ffa0d2c00b0ead05e60058f3082e7002c1ea416d80163c120b2c00b0b41031600580c482a3002c317411d801605e2060c4390b6101060198cc2807f002c26382ec80170474648815100820c2c060803f05ae002a08ec04100161114618811d05ea0c24651411d823a05460208351180904767d0804081831b7c0204047808e3dba03fc1ef214901060208c8680cf082c476404180821114221800b05e60bac337404180ce002c30d843f088618a4220844500820bac63b80d30b6216b403a8bfd04e63b7c609811d00fe25ec4a98939077206dc64080c11291047630d80670c52110c21f804101a616b400585b104e63b7c6098bfd00ea11141758c7708822c545468a33077206dc6408a6501830e8c102809988da119426d407f84e6153c22183d3145e2a2c0db8a63040a0b52020c07f00ce32741fc800b00ae186c21f84430c52111404c8b3313160f645a285b10b5a0d24139827704b612dc6188b43147a3b7c5728c77182618fc0c282b900821b4c37586a30e3e0784249854c8133019c64e83f9001616fc63b80490d52324424285910a9a1cfc32e86830a2e325a03fc07f06da1114005861b00ce18a42d68c3118ee16c42c58c9d07f209cc76f8c1300821bac38f854d0916325a03fc43f088601fc1b98375132e082c8148bf5209501fe22184450af1019e6208c7b068a05441d28c81001610fc2218445190e01fc0338c31013231dc1dc83590ae62cca033c443087e0474643807f01a60bcc5f7834502a20eac5e5802d074a32040608c9100ce32dc24481cd0b7606bc803869307b208ac3789005186d01fe1a28151023a0eac5e585a900fd04766438c4b068a054421f84430aca0eac5e581090132324403381d10c0902666208c7b068a05441d28c810016110c2228c31198e31da03fcc871922191c65b80670b1616ec5f7400b80162e6c005807f1759002e0058165023a075404c810b062e14bc64e800b023a075429784931ff61c3c01e8c9e8133002c08e81d5013214bc643416582ca0264005811d03aa14bc6438165868a05441d2800b023a075401483170d6a14bc64081651796198c33a8f0882cb13ec0d28c9e823b0d140a8811d177a0eac5c38bfb062e002c60485ed0b2619c208ecb8717f60c5c1a2815101b204741d28c5f0e16302208ecb8700162fec0858bef004e036418b8bf90d5a03047aa86670ce6116435f83928017002c08e41358d2a19745ce411d97f6047434d8a7b190d04765fd8bad013200a43718fe7190d026617980990ba6324204cc2f30cbe17dc651400b80162e6c03fc07f05ee198203fcfa1170d01a6298821a80170c5c0b2817300d21b5418b83050886002c4cc81070b1d002e18b8305068a0544311843f02da110422286af058e30245de8bef074a15a41158107026a0b0435f86ad13562fa41468be1131e267c4d187b3142600ec33986351592259c13e848d0016026408e85e3065e01fc3b142c78776041c38a406982ca0c5c0b98305058e0f64034843f07a21e9c220899d088a262c3d5856f068a0544311816d0d5e0eec6048bbd17de0e942b4822b026a1afc35689a517d20a345f08a13007619cc318896504fa121c0058099023a165c197807f0ea90eee1a28151087e110c29083a50c0a072c7d083ba80d30d140a883a7045e) (q (ReplayFast.packedGroup 6 0xf7c15645998b321aa44bb829112d10ab656982ac8c471d5c3e7862290431bb434546ad854a1ab42f1462f895218ba40fc1c91a192076254847890370d9c0558f6e903334541a8876c87db0b1c15241db87da42020e7d079039e076c68740ad8a1a02b240bc8b9070228ca18cc57d0d0d0c2e18c8d5f0616352218cc319061a3a520e7c1d1039e357a0edc1db039e38da408c81112711e46131826f15211abe35781d70f2102b605681fc902b223c461826d116d20465068267146d1ad60098faf220607c41ac81ab00490eee0858109077614bc67344a58d6a12941ee83d7148516264a9826513050d660a883590b11203e8058f2880cb00ac032480d930212f44c1480b892e1362404c16903f9201e3ce8226900b12d4190455184ca255a2a5cb6d07b22d6222cc55108b2152a3d7c7af150d1e460ea8d5e87db0fb43c848019c2a36e2259ceb91bd643521e3cecb1d720f141e384b31bd51ffe11d81bf096a070407e8ffe89b712a426d47918f2233f23fecc291dd11fee3278390832b065432782be8feb1e5c38d87f5097a0ab23fcd06d057240f45b447e588660eda1a4c6951e990ab63f28ab1052a2c1a06ac0d5055609e42b280d5055609e405c862b055a01d41a4820c8f5b157c2d685968f272b7425e8ada81ab0354378c0b900e918c614b879281ab0354378863114e208ac13c820b05e600cc16b806d0a323ebc3d68fb50f561fde35c8fa106a2379a3fac7970e3612f45694631817203543788013025a1ee41068a71045609e401982d70dd61fd206ac6f101aa18c45bc82788fa30e0c828463181aa02e409680130de215ec0198faa81ab02e43dc80d504f218c43f887f7006604b43e880928fef08d41228283058115162a2838106da23822a2c54511c91eb6019812d0f5a024a3d5c7ab0bcd18c606a827901721ee4096820d0fe214a401987f70c62024a3fbc7b9025a004c01a8f4304520cd43fac0a51f25035605c80d5025a08d43f9c0e91ef90356114827303ca03523f8c6f1063d1fbe14b8ed28fdb08a40f247eb938e0dfc38d47e595a6275a378c0b900921f92202c21d080a1bc23f4c96f07a225d23f2c03300d91f861bc90ae88930d8c382850508911f7e31386468f3b03343ce47d1806605040a283b8874319341d047bd8f7a1f42228c5e306710fce1d983b708a20fcc63e47dd8bc60cfa3e0c451076611cc19883a289d313a4275816d05d1178e27485e2867b0cf43e047d9881e1c122cfc59f07020dfc46047d78192417a3eac41b13c91ef626087bd16051f463de8a268f9f09a412e895c8f831c440a846238c461d5a19bc12d1f550cce19989430f82289a199c33706651f364d1826315411f2e80b806c8b5b187c30a85ac8a5311b429447c98526286a3e3c28302d91f1614b8aa68bd717ac50284c1136d1f0e20783668f8309b452c47bf8db63daa3dec4bf097628a2146c21d051a1eee30f86f08a5718f429547b980223cd23dbc3b7076610841d140d5876608d406a855b07451ed610e8f4c8a5709b4295479989623b02238c41308e1098631e826083cb11cc0f245d18ba21e622a0c18112690a1e2a082868d6f03e435b4179836a05e23d9c4b302a11ebe75f84b48f5b051c0a183928f570dc41c08fd113161ea61ec8b328f4f09bc474479f86a20d0c73346bf8d7e1e7a3d2d00f07651ae674b83531d2518c61d983b7084e0e8a1cac3950d7208622dec6310b791afe1a783531cbd18a613689ae85eb0bd431446318d7e09a41378afe8b7b289452a826d12810fde21983f70765071e31881c68353094412b81a90b0910de7fe843685870b0c2de47a39caa0d44726479f9cda0d4472d479d81a204723c3c2690b321e1a3ccc2251e991e5e3cc87968eaf1d5c4bb478784d21e1c4b446238c46251a3ccca07052e0a4450f4797937626b44d7479584460a223c9c17f0c6e24123c7c32d0cdd0f2615883c88f1b0a4455d40db81c63cfa067c3af019e036a141c283076d1e2e1fa83b28f132ed45ca8ce08f0f0a4435447858c8a17e23c0c2e11bba3b2a3bdc3471a891de60bf82b88eef12d41914775896a33aa3b9c6210bf11dc6853885513111d963b281d5039e36423b2ccf30392342a27fc4ff1b5a36440e88dc289ff1d940eb81c91c3d112e30f844a89fb147c27e84ff01fd1dbe01c876f039e07245c2476f80722e3c0e58be28edb3c0469545d99dc61d1a1f6c1d50392343a1f5c3eb07d9115e0da81c102f300e40bc43ed9eee0fb21dac64b0a36168c22b42f782a20bdc1da85d88b0f161c28c476b8c2a188428f46db8db625ac13589828077121401d43418386005c1a047659c1207347294763881a106c4d942ff88320bfa143c28701a2089a3b0c2ab066a009408e80d104b11d5e515826315111d564a08a2504be283a3a4ca2514aa286c4da873f8c7a41fa39dca4b082a26d2396c32720650bc600b82f085ff107c4da42fd85fa1e5474382ff1d290bf618482fd10811ca67058daf039a397238bc1d103ae364a00ac013002a17d238ac91f128e24dc3ed893e8e131c2418c830d1cb91c2e30b8bbe8e1334ac1858d2e8de3087412c46eb866a09e201dc1d300751b9e6ef8cf88dc7423c71543fb84de09a44eb433b810a0fec19d46e185c2009236fc3df19491b6e137826915b9176627585d88dab004c01246cd8556) (ReplayFast.packedGroup 6 0xc82298c8290a61078e83b81e28b1f106c34141c3884e070a1eac64d07a90f3e17983ce8a43069c2c74491892e1482225c627089511fe042847e800b124400240158c860052414c26d1501060616e87f68297060485c411f8296047c09283a284cf295450782671281209e1c0904c8303061c0c0458188da16048054173836a00e40b947758eea0c923e5c0eb0f960ca2412c95707b22a6a0bbc1770651208e6d68fa11c9919ce25e86728d07107c3414821a0b222a446e8291116520664d4892f052e25ca40acefd150e07f23ffcb5d052e27da3e0c58d012502ae75f84b501551c0e38187c08fa31f442dc447b88f60dfc1c0891a8fef029c1b34363814e063c1b147bb843a1eec7a643ad875a032c1d147d18b320f8415647cf9af2041c69a47c98a5e0d0a341c41516c90f4634187c907a2253a3e4c68314da29ba065c0cb076d1f1652e8a55083a26e23e0ceaf07060dfc47847b59a963e8467f43d187a20f7c4a54343868636f23cccdbf1f4239ca3abc02b005e33920f1c1e306fe2c3a1b0c08b01220092055c36306c202ac84645d38ba61d5a35ac7310d691a1e3eb82588b7316e434387990f891e9e14b8b6e8f3309ec14a85b88f1b2b6c596829713c11d8e6b381cb1c7d07360ec81cd1a2d0c566e18dbf0b22371a185c31506151d5e3e888fd06de244a23dc91707062daa053c0a708f51d4613b820c8e77385c0e58d348e6f1d8c39d47359b5636340e98cee862b0c5c18483151a991c466908e01039636a2383cd0d039a3532377c37b06fa2302339c6390e6a19ca366c1cb1c2d1ae60e58d1a8bbb0a4c2ee46b5866a0962358d0111e3d1ab67ee8a5a8d0f1e3456f45858b0a1c1a337c54f0419197e52b87c9144905e637781788c8f37546a881cb1c590a1e6a48e27039637320bcc1c108720a1c0bc46119a0a37bc0e98da08b9f3f2c75c80ac8aaf09c406a454f815a3ae43a8453784d624c227ec5d50f6913ae2758ef0868b051c0a1834489930d441a38e70894b13942718e42807f002c08e803f014e0092178c1f105e1115e29b8814886f004c27e405581fa01521ddc8b7117e1cdc4624055815601521cfc8b7114e0a5c462434186fa0de445f42d58d720d3c1a88ea283870e7c41c4181831606044464163933626941e889aa821732b42a78f4c809b042c02681c304060b5425a820902c60bf43df410b821639aa18dce5d1a5607646d7410b809a070c10182d50ffe058c0698651089a3b14210810a85ab192c3088f1905aa115a18cc20309690bbe2ab856705490946113900f0b9d070e0e1804d039f192c308851e8387070c026832904121efc185820903861d0402681cf065219447ac8ceb0f7e11f481a8a950f2d070e0e78651009a0ca467581c319d609420e1c20b038622e41b88ec51459073e026820304120bbc0b181cf0f7e37ec185430f8122022c21b41cf839e1ac43a042ef809a082c0b18ceb04a2070c40b42519cd234b472c8db1062614ba0e1c1c31cba0c6c69541c3861e0c446974163809a0ca2082c3050125014600983bf1e7d01360b1810500a2135402686510406082425a84790631058e028804d0ca23b0c0af830300a21354082804d041229fc23c86511eb213241058647183e0bba082c0510992133c02686510026080c28d8ec302c2041425a8f2906ce0b541a0879e820b014402686511eb2113410484d5152a10840828819146226c451087db1471042e77c879e820b197c7354051809a19447ac8203041601442558c1f038501460268651089a108454a8ec302be3d64104820b02c6094410e810500a212943cb88150e2a0d5c085805d1ce614bc6df43579a820d4469a405184160142082c163009a1944761815f04a2087422684210412095c54a8f5906ae0eec25287150f2e04121ddc21d094e33541dd45378a6e09a43d34537912a09ac45143bb8dfa125c26e82f3094a0eec38a44a58eca0ab4137859886af0d5c0b1449f87b228ea1abc04d0ca23b0c0af8251043a2a547ac820910321e5c3d1416384121d04105805102c6125c11b4163841201343a08651089a1084761816302c2146c009866f06ae137425482c70f8643143cf43578026132c3cf86ad22063be20a4c23306ae08da060c08509d901ce029843680a301440a486be80a31df43cf404d8416004c101820900a2127c26784c90a3a0304239851b094a116c73583190c8e11e403982ef03e2006402686ed09d60cc40b283a3183e1f040a483ac894b080c1048051093e147429b831908f212d432384a51bb207540e483091a19191e2bd868686330c6453f45378416004c101820900a2127c26784c90a3a030432f88171032408c794857d0bc61e7a24fc49f1cd616f41bc87be893f034c3ff823b0e8220646fd433da18e01ca057c8bb0a6e22fa028c4d505e60824101820b064212d405785bd0e8208ec19e86050fee082c009851b09a20c8410184b509aa082405787410476147426586cd00a20aac3bf823709d611cc26a851b0a3a082c2b4849f0d6a0cc40488432893f1a2c77c8427183d0146323825702de0144410433d83b60e042f340af8d7e0c8426584d509a2146c28e82090406082c3ab8e6b0c0a0b6411d82e10f3e1dfc0428ef906761c44196866f067a02bc4328799093d1e7e3cf8e571cbd1d5e1018321096a2062354c9c70b32))) (q (ReplayFast.packedGroup 6 0x1b1c36486a50d3207ac00087468c5b004c01984288c5714047e5881a8c5335e41a88d7c8c3b1594835433d8a020cf43af45838b063a622fbc84d1fbe280449645318a6217dc4c745a5891e1c3a189c313209e1692196c20b009a135403a400380060cb22fcc4ab101d17c631f87788773035415d83b88bdf082c4a145ed907a34822ddc6ad147116c64f88293138506c60d884588aa7249c45643e58aba0f920abc6ab0d76055a0efc263036e077a27dc273060513ce38f875a89d3123c34044958bbe11621cdc01309f50606008839a8037006c0c0448d8172440a093c1270f290d161a284470bd9116e77087f886c700cc1b143f580261ad2085c01302150d261578786830300340c0433d89520cf2015c0130691001e246800700550c4e0bd817d02fe2252183c7651a510aae4bf889707162602154c2a90c7618f456c42a9964e190456e42a78f9637420fbc821138e0e1c2dc41759dce101a0acc3f509d1013e027841f0832277a027c7d5165100e60da8039183e012c027857280df18a44dc40638c9616c2001c15908b6000c031806f0ce208cc01881751f461b920bac2a701aa0d443c4415982ea08bc0ac85ee82eb08bc0ba81598556215411781590c561c8c0fb80b100720aa4153808f0f2e02e45f385bb09e62e4a155c159045e02c462b80030172154c1898b8e82b30aac15381590be202e4058845b00721dbc047800300de00c44be869b0cca12545c7830710a9125624a83110ecd0c1e01c82a9054e0c1c2af8797172517c62f8822f0bdd17c61178175807206d43168175054e013430045ef806e17bc036cc1f00d917be05c8075028a05041c982a7055618743168bdf0006147c26a87410ea516d6206841314ad160638b8728879716046788db51b5e0f2c6c7458186ba14bc69587671c15154e01c8be3171e13ce27987668a8b16f41bf833286db1f841b6837f13d914ee35c8df4849b069c3ce824d0a76009227dc12b1e49138e20f83cc894f08842c0448990ae28fa13ac64f04ea264a23fc3e11abd11be2af83ed0b6910ee7e8854504d602ba217c36f12750c1e18884fa826b12240ec8c83060e04d2214c51b0fed0efe3a580d4875f13942718e4886d310c485e41af9f560e6c370415582aa0ae2072c08b011e0da400990c1092e2f7c1d781450282157426f80e5035e05da1d7c369011e43045ef8497002610bc1d785a90aa60efc201846e877f004c0b2843b0e050ebe1b4808f21822f7c24b801305d214a47fc84d91e8a0efc25384a90122004c0458fab0852047e08f83ae8853023c0b081910c01108e30b882e87db004c42943bf8be217bc17583ec86d3108c43084310a02191421480130bf617e424b83bf08fe12a42c6836890c3191421480132182125c21887730bf20efc2548423012211fc1b480e5014d108e218820b002619142fc8423085e23b242fc20b00ea013241cc6450a3d0d366c188391b020d346bf485b882e16b2162cc231b4d068e16281a28a17216c2854051841601420d0c18507b215bc13681a087af03cc1eb90a090bb09d411d450b85b20e74285836690b70b6430c86271db121665928cbd15b520ce419832890af082c04e82691aa9215615382ab0e81214e21d85948d871b0c39947738c321dca428c39d21ba1424208850508bf134c22f446f8ff60832229c421072e11bc229861f1e55035e0b480d683a7074c7e2484f944e32f4529484da0ca278a424c4bf16dd0b86105898106fe25fa01dc2e10075143e68081071add12b6256850e9083278c56e8b210fb62cba402cadb13c22c7c3ed8b2c814303c4606403b85620282013c0270075100630c86210be901fe03f8b4882d7075c0ea8d4c810f021c200816a8ce319c474e4053834e014c012440188020cfa124c1fb04911fce1b78b048fc340ec4ff47df841628fa346c9e106fe277a2e8c0c70ba1019670d8309062e34d2015c06500561a32273cd1b09ce35123e5c1c91c511f2627a8672875b10cc1d643e587ca16523e3c6170c3e31cc7cd448b8b521f1a241c4831bda122c6f74483891212142418df08d03139434047938fc236922e8c5d105491c563de87928d9b3bfc2194449814611222f6c1550bd90d160aa83450306239206bc16f01ae029a345c2030b0d1a1e023880487eb14742f142f791aa0bdc465434582aa17b44b842f7836e230a028c01300a208a4104820301aa1f2c19084d50996134428e851b063209e42c387f30fbe09640b780fb17da1a2a028c20304120ecc1db82f301aa0ca419084d50996134428e851b063209e402882ab1e5a08d4122824305ee0b0434383f51e1e0b841a286cd0f2e1c543cc87c90f9d1b36420877b10621b346dd477b8ef6353a423c31906411fce1558013010a1fcc3c78235054a09142f148419f42424a41dc83b1ce920f669383551a4520ee74d8e4b1c8e126c74c483986aa0d2c6c2439b803e0e6c1e446878556054414180f70d0d17b60c585ec8b87378c2e18cfa8b4b169449245f792aa25b2281c5032119048609085f6906f3b2c7eb42ff85fe20dc4dd4731874a035a2c7c58f13fa280c20989fa816b062479380b488870a2439884428f6707042578f110f6520de20d8a56906b03940b948338d160c82418c59900b62082416c0d5065120ae50b90ac9053271c1c0882085b70b6c3e146839d72) (q (ReplayFast.packedGroup 6 0x3da40c7832885373d7400b415b802e3d7408c815a842f06441af415b918a0e0452b4119811e005a059c37308e21b4c36886f90e420e5c7fb86750bca151c07483b0802f102c00b82ff1ec6005c08c89bb082602cc4d94119802e107c20a8a510167005c17f80b3114e0e0c10b89b68167005c17f9057002e107c17f8a2b118a0fa42f1840b128e0a6c059815b0232287c26182c28167251c51588c5058602cc0e38372816702cc29542c3928e188c868837304f20f64735415b81e60a7c0be815b0dae11c48688372853730a43cb4017952a106c2f9840b0e6e005c2e587850b3d005e103894102f6181c3ef80170b7a0dcc512894104161f9c05182c307d61b4c37c839717520cc414d4397871a0e5c1de8a428c0f082c3c945f388362a544da441b8836181c10585f28c0f0dfc4db45f38702229a2f1ca51077229221ddc2bd01a9071e2be856504e63fca0c4c5690aca0dcc10585470776178c4da8a2514ae05fc14b81890c0e107c0e345e384160e041dd45e190922cba2e8c41f029a0a5c7d345858e8209e473542f188d60bc2251c2e90b0910de3258437178d11a61908066800334d467a8d4f0002352a222c4450761118637e8234821f11a408743e580260f92043c5e3010d0b0e23082c2835b18fc32b40178aba06b2006c00d002d00c6018868088e306142f0445b817204b200dc0190035110e42f84de8077003401d41d383b2074a1f5c2af08b50b9e00985d085b7004c22142c388da0b6a0ebc8cf05ce0b0a0e8c37507d6075c0e88d6887d735bc0e48d7285df1b1c11a42c7888e0b1c10582ef06f2106c34642ef811e0b1e238844700ce102c38184a30b9614047e085f30662004c17782c707d517ce32285f289470e0420c837911ed11c61bc838106fe1034477820b163d0dce1b984a308e229541b9819908aa0e0c52c43738eae11c452a875f152a0dca3afc4711eba29523abc757137211c476e8a548eaf1d5c52e8a2908e229543ed8217149d1d5e2388a9514a9128e10388c2891b172c21284a288e311c41c088c288e3082c1bf8a5886e70dcc52c8a5d137211c41c188c288e328a414b87330da21c847b184710842293a1b9ca5914ba28a44dc829714aa1f141c588c31e7237ec3028373091a29022b0cd631019103e2b0840f065103e60518f5701f203f41f8475588424342091c123043a0a2203bc57b00ed0fae1f588388ea7019c38287028dc313bc370412982521a4a3a5c0b90c751426468838511a50bae28d82ea8a0b3db4282850901fd0c3618b830d1d251cc67b7908d0a3d190e2be821d08fa404c10085f91e31157e404828e8aab3fd4321855f105d103e2aa840f02c91ca6381875f11d91ae625a84af06cd1ab6595837f164d19fe547837f1519040e0818ef88cc300c43ab402f805e00b465743b988420ee20d6c6430359195e31e863716dd0e4e05c83928b6b16d432b8ad506e2237a32bc65711de23dc3ed88ac8caf0dc44ed8b0b0fb62c422dac37d06d6240447088f91132240c33f88ae836316d40d88a50816f02dc04087c08c5b0af432b460d846e08d43568243044d14c625a8d1086830d0440b442f885e250a225c7eb1d060d1c73d443b88963eaa10cc66104310e4621c81250d710dd66ba83511aed08fe0db874f0c1a08fa173c3750a6101d628e825b072201d47ac87290e8206ac10582e70de20c74316843a8e53147412d839100ea080c18c8047096211e43df44b18406011c423445f90561d5203ac20b09aa01d4173c25b0099036e00980da842f10847da410f88c2118c22f40738c7a0f840874017802e01ca0c4c189102506c620c8a4a8303177c0d88216804b12c4173818100491c7600986ed067a060405347178262047238ac151089e1ad2348c73104691a060149072879733ac1e5440380320cba011c1ed0046100a334c79b0fd20f4c1ef8af280d701ac334415b80d6056a32cc06b0cb1184e03586128a5b01ac38e445380d61a42124c24904f10bae24b82eb05490ee622986170c2a1a02196c64d0a59092e125804c803b0ee4047825b065a1c5400e8191057e14a430b86150f72096c18783931f9a089c0a082308e2b096c047832d07de115c1c085bc865b1fec196820c8773096c1dc82a687df3c1c1f7470f930a09a456f46e584162a14105826904ba25622bbc62109ae1bb2031c0990aee018a370c6331fd516062d484de854f1ca42c082a687730d441dc81c903ae38f21dccded03a2367a001c00307711b1e0018806849b000c126415980060562124c0030491122e001848a8d73000c3d94105800604122b9c0030ae500fe001803e86b3000c1ac462f800618ba35ac0030fb91ab6001879c8bc7000c2f1445180061142067c003019d17a600185e88c37000c30d4439800610e2290c0030a411536001854c8017000c005439380060e4a305c0030c1504060018100865f000c197430580060c12175c00305d50b0600182c0840b000c10241a5800606920b6c00302d905960018164818b000c06241518006054208ec00302390b1e00186450b960b1a340cfc9072e41ba240c1850901199625a908d0e091226105848889b70c2c26d84788c831c543de8a2080cf019c0f1463b825a414a003c107000d14be7d98dc50a5e39da2f0c26d15590a6e17785fa83d715ec7e4400184fa123c2f084e50536) (ReplayFast.packedGroup 6 0x2d7c2a54191897612fc1b940c3874215f40138ff280d3030c03441898482100c5c0417984820aec15e8178829f145429640d784ee009c06b8236829700c43a3412da13e200206bc02704ee082432782bf02ba08cc064819510de004c13a8667065e081487384c50e0501d63c184ac804f009c0238565092e05dc26f402781ae0004026831d04161ee409680130aca125c8298033008201d476e8429008a39ac01384f91df210ea06bc5650002110a005c6ed10650006005814b029e3c0c06a832108aa0574265820b01ae0bcc009800105d60c6487385690f321e5c14388311f4233f20a5c0130b52125c0a5820b017208ac7a284d90952081c13c84a31fb205be07b83f08297002c0a784cb00260bac28e822b0002035c2d4825b096e1d2c60f8209018e080c398814b034a06244148e1a8297151c205814b0ad21d244e38e1a829732f40a5838111d1052e2cd89510295035e06b8209029f16a424b804702ee002a08fc48f0bb1035e00580d7096216a406b8279047208ac24b800b09960b9c2b4801305d608bc10580d5000214640a78605023e086a0a7c20b05e63ed41d2814f0f2e0ab42cc883107b205bc6ad82191a4d05be1a88d1b0e2233d42748d46829f14bc1a887cf1a6a36ec2d28e16823f18143548fb30f560d4c19884331f75035e06b822b092e16a40098279094609e407b80fb00260fc206bc4970b523d14106827910163fe41158fef02de07f2067c20901a9002e2d484971e8e033c00585810ca2053c248400b8016019a067c5a90941002e2c085a9092e1374254846d1e8e004c10487c302de1242000c5a9092e00046c484dd0952002c10580cf085a109c7748728819f00042d484971e8e1374117883f0b1a198c2488191042e033a005c5a909be00062d484970002011c0bb40018ad200042d4822b04121a2c13c40019dba08bc099800b02ba05840c88147077e0002013c20b0f5500062d484970996004c17584730a36082c179822b04b6151c00087ab05a900061058013080e1bb487482d50c0a179c3348381004e016c2db85ed0f6a0d3c000402792ca26944ce8413004d002e2d484cb00260bac239822f0456047c0a183a507260c84178800b106608f404880d6847b146c28e85770ae60b041258358823f132c00982eb08e608bc08f402f805e35b210dc151106202ba0d2cf9b034905961a88d2a81a3200c2fd4015802a08cc393823501ca17ec0688037020a10ac1af40d1895608043ac8164802b005460d84231fea005460d84650292426406881658416080434384de81a317ec20080e51efa307c80c8f6f040603440238321074e08f200ac463059612ac5bd85cd002a137c75980e50d0e08048298c1f1efa42643b440d181a2137a071c0e30956080c25a8f7108f105466ac877a81c7146c171816501c60bcc23c8dcf08ea108c32285fb009a2f546c4820b0bb6086c0a885cb01ca082413c830502c2307c7748bed0de90c162548671009a1444182816f14be096411480310e8e1a6434b871f0e5e13c4057845d0eb60eba182c4a904160c1401b83a70efe08a438e8836860b08d4306821f060a1c5a177c27105dd0946128823485c7059417980e31b12004c40e82ea82cb0bcc34440e381c60bcc267848681c7004c07186450bea004c071816483433ba4057403d852a32cc01e81a0821b025408641a18c6e0a7c8718f1f034215bc2428b9d093a1524392865d0cb61a3c17186e909ee184a1b1c78b07ee15fc7bf435f8576066a1a0c60706810bae28e82ea81a3430c2ca40c582d2057406280d104690cde1be85b8809706fc02586b88587194c76242b3817200cc19b429b83da08ea053c9250a6e247a023c033008e3c1c05c87b9025a330c10680a5012601142b98f64808f0a6c05c85d30e060c747e580470066174c009859f0f7204b466180a720a6011400e85730d7d0a6e05c85d30e060c7400980d50f720aec1b18c1f07260ffc29e41df83be1a8435586bb047d04f614d813d0b3d0a6e00b829b1eba26da14dca9514b63c1c159829b14990ace51387db14b50a6e7838a270a7e30a450e413d85860acc7b1808f136e294c14d835f14b60a5c09e435f94a60a6c159808f06be005c79c435f855e420c2e6870d0666005c42742b3811e26dc157840b0566294c14d884f1e72096c1998a1121060a5c23e857d043a080452d85f90e450ace215842114b61f6c526429b8bde0f7c1b98eff0bde294c1af829b1cd60f4c522857b05650d7e15785ef04b628442be82b39fea0acc52d42c3840e289a159c0170566004c16183d3148a111c07c8a3e85870abc7358f3914220a4c3218a1c85670abc51a83dd1cd628443218a1d05260b1c79c429b85660a6c5228eff0026214451f42b39dfe1e4a14dc25b0bde3bfc52983d3002e32f214ac1850d6201ea130c26111ee2ca4105837f165909861c08b28842712d431541c3925a259414a89a4836306c41c38389134106c64508385113d063e105897306de25b20bacb2b04da2b6a0adc20b07b5009e2e085dc804309b4078802104c212047f080270cf104663b18610816705f437040af89920acc73e40178786102c0578f9d002e02bc2058217036102be20580170232056c20c829b0362167c0928013015e0d041a982131f5e02cc26584d102e902ce4a08a250c6e02cc32f85d70386)))) (q (q (ReplayFast.packedGroup 6 0x2b1206dcf2f0c2e3bfc00980cd06de003412d80b91696023404481af167217f414a40cd9e5e186409380fc8143003405c817f0816096c82183570dae1a14168813b0226045408d8107084239fc565834706a243a4746409b859e0a5202ccc290b71013e027838f00b1013e04d804f019a0284105836f16161f6c0478de8819b0dbc588404f819a13bc02740cd80b2026c77f800d033a0b3c05180a1032e096c4258985165e0a5458d82e50c160fc2027c0591dfe17fc105800d09be081c0ce80a10136096c066808f0172013c4d840cd82660a5c3ed8631108228c430482b48143026c02c800d040e082c4b58adf06de13bc3198ad5011e273420f817b1ef62a9c77f843509be028477484fd04f1028677f8207041610843208ea481373c2c02cc05900cd01fe2c380d280b3004c044808d001a081c838825b05c20b2436986bd06fe082c047807f0136080453284f50a9a1e4c02c812b025e0b940ce405984161a34103907105c20dfc05c8ab701420a4402c83568137023c1bf8b1501360804532409b89ea0b84079820b0d1a0034103907104b60b2436986bd0d9e0a7c0c2837f0a9a1e4c08a86590ba2026c59481550cfe42a4050c20b0d1a0034103907104b60b8416486d70d0a06141bf80b901622adc82e829106a60d5c7a4813f1b8901fe10582b1066a080458a8a8d14ca05543c9400d840e003403f820b040e00341bd80e306f22684179815320d101fe735830905c50036006807f011e038c10586bf086630a43f587a2809f0f8c851400d809e028416980e30912033414080db09a600343ec40db8402129a066c20b08be0dfc3728a1080ff013c03f846f0143038c105854480ff0da4027846f185615a421180a1002639ac1bf836f01c62b34105820101b619a41e8860507d61b4c36786bd00fe006c33280cd01f2268c5ab8aa102ab06dc07a40f982ae209203fc20b013a1ea403f40db84020dfc1b780e3041603e411d836d1aaa01fc51e8a6b152e036c2f840a1a17a1094009846f01c60da4566820b040239ac0aa8997134227fc57e8b6114e603e411d83eb02362d0c54f80a10dad0556071820b1cd6265c07c809d07be01fa027c04f0416038c05c8c2b0ea60d041f18ceb0aaa137a0a9c2690f25013e071820b004241a4170834110ee1b5c342820b01c60084047868d06fe013c594905d0fb630a458e4015804e0052096c4210601038e07180b907c608040968687064d04b610080e31dfe082c26f816f1dfe080407181a7011a02240d2820707c61efc7b1844906761e7a07ec089011a006c36a40e381c63bfc10387411e5e185c066cffd0199038e07180b901620b52071ceff01c6082c009808d011204f41b984df05d23cbc7b18e6b0c2e186421081af1dd20d941b7849f085d038e00981970aea3d8c79782070c2e1084066874101c50336129825701f603341f840e3817233ac105852905d2009c0a48eb3067e1e7a06dc1570d9d02d610587f280ef33ac01380771a66072468240779c2a04b201ec03d065901b617984da80d70aec173404b80d60824025406b804e01b2025c04b085601b407185af01b61efc15482cb00d6012c205820b00ee055436b868520ba32f42fb907f0702236a03bcad90702237a036c077006601ac105806c80ef0ca4025842b00ed01f64d8837314421cfc50c40778c8a06ca035c431009717ec3b98027107100f601383d4804301ac01e8adb1302023c0108b2d217a012c596803d130201ac03b8ada80d7081c01ec03d0e05012e01e806b11e6019c4c0843113c2102c59280130ad230ac025875302b60f4c58b86b705ca0fc2035c03d00f9012e02582af1e7232f4148825b1da22ae42118f16807b03f401e8adb1eba054a01ec06b007a2c7c77789e121a210ac59687db1e0e2b6a01ec03d016a03f654a8b2c816b02d407e8adb02a700844c040fd807a10840cc90cd00d502d67ae803d807a01f61c08b24807b23cc1038adb00fa2cb4785803c80fb23cc4c08077811e008201ecb25084a172c01e82070e1a1efc1638858807b2604592815b07a601dc58b4021830a18dc2ed82af0f1a0adc36b86850e322784009880500422c9403e8541083a306459583d30226054c58b8109020e1adc0f580b501fa0fc4479402193c21f6c15785db100a061431b878d056e1b3c36086d30e9a1af437c867d0db2210c42283b908422c5c8688b2b02ea14ac01e83bd07b2016c1c680211fee0e545ee8ab885cf09c421c42e3817239ac18b8d2a85ab1c241e542bf8b1e112a155c0b9064e019a0b7c4b505f900362be800d1ffa0f8c0b78302854720443c88588850f03a43be4275820e18a2125ce7506a23a120e7c4d5039d08f616b80e9046e009c11e870b061d08f611b82310a72082c3dc8227004e1dac7e641b39d8a019a0bec6511eb2082c31d414586c610ca0a0cc291f9a10ca053c14502820e4a037c0a707f601ba08fc1b3023e1a6422e84f2812b009c18f406b8caa01ac7ac89e080d72cac51a820711e605f411e86c5130207fc5478a67054603c40db8fe1012a01aa11ec11b20ae2c7a10dc1b105550866284838707122a7a07ac25f01e9012e1038ada803f3f2c025400f803e003c21f420591be22e4134889680d71af4035411f8bbe047a0e4c1c91a2d069605d854d066a10e20cac197041615d426f416382c6) (q (ReplayFast.packedGroup 6 0x80c11d81f5058601340be845b063a00d4104820703ae0e9c35f42c385ca0bac161882c85d7014417242e7804e0eda172c501003601040264051804e0142143c6e306a20d1c711421b930a28e402d8106837f07ec0ba403184e207fc0df402f8cc200c4017400d801a0a1a102c00d0435048600682048027004c09041af802606ba159c01305650b8e006835e83af00340eb41b1801a06c2170c00d0e510b7e009840e8433003410c42dd8026141216ac00d0b690096009802485a3004c38a42cf80260d82165c00d07dd0b2600683128007003400142c7801a154a01cc00d007107de00681f6857f00343a842b7801a180215ac01310b50ac60068344855b003441842ab801a0bda154c00d104d04160068104854b003438142a180261fda14ec00d20a50a56006847a852300343774281801a19ba01fc013007d09fe006839e84af00347e84253801a23d210bc00d08ad08360068820841700342e942078026131a100c00d0b3d07ce00986ea83d7004c1da41c9801a179a0d9c0130d29069e00984c4834b004c23b41a1801a1dfa0cec00d1ef9066e00982de81ff004c07f41998026105a0cbc00d183d06560098410831f004c7d5417f801a2e920bdc00d09c1024e006809282eb0034106415b801a066a0abc00d1141055600688a682a7003445b414f801a236a0a6c00d116904fe0068892826f004c1524131801a2332097c00d118d04ae00688fe823700344704115801a2292089c00d1229042e00688de820f003447b40fd801a23c207cc00d121503ce006890881c7003447340db801a22fa06cc00d113d03460068890819b003445140cb801a2312062c00d11ad02ee006891c8173003445540b5801a2232058c00d11a9028e006891881430034469409b801a246a047c00d119102360068894811300344714087801a239203ac00d11d101c600688ea80cb00344884055801a22f2027c89d001b023c006403b884e085a006c04f0076082c26f82010d0e0154009800d040e00ec0278001011a0224375854d018a0fc410582e909be09e405c87bb00e202ec77880ae80ab00ec0278089011a003400982070dd600042a680c504f242a4068404f80260034103803b04f202c405c808d01121bac2a6804f214634fc3dd80bb06a6344421281310ad20312027c201001a081c01d8279013602e425a83270556028c7df819c8077026c04480a1019a003413980b51d72023410380b90416004c043862100ea013c0338065015e015405d803b0215019604d820b040e022405080b5010e01d40668065017602ba032c6210281015604d820b00ce02240068001016a01d406680af017600ac1128f5b0759013e044800d0142000405a820b010e01d431080130136033402782dd07e21564065404f810e188404d8089014203340068273016a3ae40468207016202e4105804f00ca02ec614810b0282163c02a830d079e357205dc09b04161faa032c0b900c9021e00980a1001a02d425485a30b560224046816d01b204dc04387150d6a134c1fe83c9017618ba06cc0890142003405a84a90136033400980d902da081c105806709d6134c34a844f057d0366006816d013610cc26b844f026e134c03340cd801a000461585fb07da165c26b813700cd02863d680b1001a09cc0508eb9019a080405c90a3040e026c10583530fd614c46148432819b02e469f8eb9014102d605c84790642013a058c017041604f41bf820b013628fc103808d068204f40588a2514ae18fc615801b136a41fc1cd8a1a8163176c04d82ff040e026c006825b159a02c451289b5052e1ce436b868505a204ec50d811b1852292a058c20b06fe04f2051c04f0172034c2df40a181720bf4191804e81373c2c103809a809f082c027409b81363d8a027c04f0041026e105809b0142008477f80a30e36108405c820b06520ba40d040a3801a3bfc13c821d1e5e18547a640a181360bcc0ca80a101463bfc006825b041620640c281ad05721b4c33e871b027a09e403083d7043a1ffc28c81b508ce17ac26087a68147026c10582f3032a02841b5871b001a2b9c051843d0aee02c204dc09b06f602d204dc37b013502c67a68c29043a1b3413c40a1817241d204dc40b001a096c05c80b1009e3bfc050809b029a0a5c36b83570d0a044c06c84ef053a37142a384930ece425c71040b5809e0284277836f001a3bfc009808d011202d40c7820114c213d413c80db15d2033457040db8f022de2066c56f07b2003412d8673144502d6044808d1dfe065c00680a304f21bac2a6844905ba0f8c13f8760813702840068eff04b6026c49289d706de13bc4e7850b13a20f642b78201137a1f244d7409b814213bc04d80a106de24a47978421019a1864495859906ca0cac1d4409b81420034205825b030a0dbc277906d0da21c840f98421016a036c4e1850b033a026c4e240db9e5e185c00680b91dfe004c066808d011206bc13c8321043a2a1c1fa40b59dfe27bc06689ca814302844ec8eff141224cc006825b06de27c428589f9052a0b3c210819c8143108477f80a1160e18e405a8aeb0a162bd42b78977001a096c57d819d019a0b3c5598f1f06b60a842e286fb029d0286050863f08160dbc4c880cd20fe25a2050c00d01420a4477f801304b63cbc30b861901b60ab41b7808d01122afc0d787050136) (ReplayFast.packedGroup 6 0x3bbc0cb803d01aa15ec038864d0a16114408981c70aca1da4059902c80e30ee403840b3808e054438081cb050d022626981a7004613b203ac383023501c63aa8f5d152a108403a811300e2038c1038101033202dc076805b083e0f641408d5d0aae1612038c11300e2044c6148089009e257c0598924811302e41c18088817313bc3e983d90172107c7514115a12e08da038c97700e21f4c57a4113827a0e0c0a940d98b16058a05ac11302320e1c051408d81ae0b4a027c15701b22a5408a8f07027e013c15280b50fb6023209fc13f1e0e0a5209fc2a9185204fa154c2a9022a0a9405a808d0e661b44390829709c6055a154ca9505290a960ab8f5d01b10a8605482ce852b055c06cc37f01b10a3678c802721850a0601a8164832b059401a86f0821f43741ce810f0329099e06b81d682c7130414a407580ea0e0c0b1403580ae099c1798057006a3e846db426786a200d2068c14707160342131c58b04ce09bc2a840cd820a098c0d240b1819a098c05841cd839a0dc4071423f820e0a04260828c820f041c4c2421b83da05d2083c107054a0a84594810704b63c32083c10700420adc56f81390da61a8c51c821b06ee2c4411f8b2f073206d40568174847f0aa4139810700420adc56f813906ee2c4451c86cf0d561b4c35e8a9301e208fc2e78a68856f0a847838b2885531bc410d8164854b1c3c51c42a1820e0e2c010411387120e140894295832204f20dfcd010a2e340a012c025037d06f601281bc831f00940c74021804a0082102c02504090a4601286ac808f0094023413d804a04f20d8c02503610a3601285e08433009410c41ad804a06b2141c0250c5901b6012806c850300942dd4261804a0afa12cc025055105de012817684a3009414a409d804a0272126c0250521091e0128280847b00942b04213804a0faa105c0250fe902660128098841300941054207804a0cca101c0250a510806012820083ef009417441eb804a1c6a0bdc02502f5078e0128f4483af009426f4175804a05d20abc02502ad073e0128ace839b0094573412b804a04aa0d2c025134d068601289a081e7009407940e3804a038a0ccc02513a9058e0128b0282b7009457e4147804a25620a1c02514ed028e01280a281430094050409b804a026a047c025011d04d60128b5a825b00945394119804a2da2082c02515450406012897281db009457840d3804a2812067c025135102de0128b04812700945524081804a29e203fc02516dd01960128064809b09ec807403f804a035c0ba401180661d2c0a1800280172a54008800b084a42f2008c0250549002e005803718720094005803700222a540fa804d08ca159c1d983a3007e09e4858820a807f10040058037002219242d3803f016d0136012800b006607d40bb400b8ad2009454a840100fe42f421880930102065c1cd817f02c6013411b8233074e033c00582a4819f00941e38ecb056e1924197407f804a42f42188093010602040cb8a9500fe0eac3e383a708020b8c08280cf02020f14152802505b2082a067c02504e2091c15b407fa17a10c454a807f016f15a411a407f8126020c0408197073607d41718105048615a408e8279080219243c7404d86d2013203ed0330d5d014685185df009718440e68118804b0094019804b047a013622d80928097033c01240398f1e0bba012c02500720144026403f84e20cba01cc203004a00fc1098067004a00fc7b780391f6900fe104804d004a012c0f580250096013428d864b04e601f40cc878f01d200fa03ec025009a0004025827300fa146c2d1864b08e60564033803f03c603a4128404b809a09e401280010096411410e8235006e07cc3dd404b804a0134000827900fa012c05b823500fe00dc074815d02ce041205bcd890002091410f822905820c047df828280ff000413c825b0a3208d406980e902b607dc3178e1b05e901f602680250002012c3288fb51d863d640ae815f02c201f46c48279051a01fc28c8259046a187c1d381a108122fb416a407f848a04b4160407d809a00943288f590a3607ac139803f809a0094000804b040e05fc1978235001a02ba012c4370412009401f86511f6a093428f403f809a009407682410652091c01f80e9040612d4048806705c2075c1b383ff05421a4405b403f8ed6013401280ed04820ca41858f4d009614442dc83570496080c25a807f1cf204d46df4025841203b4185876b0e160ca40258405040600947da82cb0816073c69f807c804b012c194830b01da08243b5870b080a09841a08d3f0ee224340fb80d30e5a050c0d281470122022c37f8025007d03b6076804c849b00e428141cf8fa21dc43cb417d86ae0764125417182b609320b1c085012500d60b2817102fa1bc40238e6b1cbe073c0258027006a398472685df02c505f60b8816502fa011a0b8c1650de20b5c72e8e5f0a2e0bcc6d7835d1c160a9c0b8872b0d3a305c3cf86bf03420dd20b2c1651a610b0e0ec8e28856b16445ca8c4507cd08ee336866b0d7a1aac11f4207866e08320faca950aba0f942ca85c90b8e0ad415241e385860cf2039c26d00e5018e0318bd4800f0c4400341d78a02019a0dec1bd02e9063e2e781e2803f3ae400f41458af6063a08ec60d023904de29a85d5026d046e1b7811a806b013401a817d004e08f40a282e6806b))) (q (q (ReplayFast.packedGroup 6 0x21c016829f1f42015c323805b023e1d6c31f85250a46014c54a82b104261b3c289845280a7015c001864700b6177c0fb81d704a2014c1508193023a3adc059405380663a9c3db40458072009c11b804500a60bcc0748055032e43b2029c045002e010400181ff010e00e401381d700c607d414681491f9a018453f810702ca0b1c14b8822808b010400b81ff0072009c11b821d00ca0bcc00780e9008a00540294045810e000c02281d500e1019610e80170082000c0ff80870072009c11b81d703ea019402281d500be01c6156882280cb03240b9807509f501860fa80870006017c1ab81650c460a5c30e8920808b0d5c1a48164807f000c0be4039802e00e401f822b008207fc13c801b8b5a3db40ff822904561f5c1d981e5201e30a4147801b0746059c77d90d4807300fc12082730072012201fc0450b6600fa024c04903960b0a024c0030e0d01060208261045608a40168175055e09c40bc8017000619c40a586990d923e84323805700b6177c024829880b7000c6a781cb1c55015e001873a809309ec3d2404182ea010402482671e520bcc02a40498082012411681750006005c04b81c10c6a00fa020c1750092015c13382f3002e3e84343804080af08b41fc803f805a005c7d0803e80ab005c029cfa10081012611b8027008b005c021c03f0aca00e2020c0030eda3c0440f403f8172000e0018016807300b47d04033810e004610681eb06ee014a001c6f10082012404a803f00ae1bc4140845b006603541dd804100060aec022804300921d2c053801103de049401c862705661ad42ab8445046900fe01f86f0809f01cc04087cd071602c201fc25b05ae011c1798fa1054d007e0ba801f009e0e0405180ab007e09dc735403f84b6023200fc03f009e023c2238017003e095c05a80a30522016c8588fad00e6041425b80f103bd007e01f808f088e005c02a86f100ce008403083dd02ea217410c801f036e343a02ac447021e082201fc04f088e0694102809d007e3eb2027c0550702013a02ac37f002e01542608021096e0f7c00b87f10eee1dc202ac17507020dfc02a8419081a026c246806480ab0f7c00b826f06fe023c03890b90dbe1c4c2b8856f0d5602840798271078206540da805f013e0084858812a802f080478380c5002e08047778087040203440658155002e193417d87db00a9005e06280d1019a0dcc1008f5d010e09b40c2813d20da1b4439080cb04fe055400b87db079a0154614814c81b308740c681670511034e00782d281a32a5410040cf83fe023a066c04f018b0e0c09e40c38de225fc07e8a3300b609a40b240c1823209bc0d0409384be03d45548138811f023c1c181751e0e024a047c1751e0e04bc1bf808e81270e04096408184c609bc13280d080e3062c0c3804e801f011c007832080a71fbc2d8401b80e205a4147400f8126020405d80c9004e199c06b817501d60294007805303f9003e04080eb0176009c333828d01ae1334269800f003612cc060819a8177009c119409381d2020601382368037011c1908175004e199c2668efd102a1bb40fe85cf0036030c0b8407f92ea24c44d586c312cd003e007817480f7013c4ab838b028d01ce09e80cd04de09940a3405d852e2482028c0511a7d00f625e8252805b036c02e803d1e1a00f40ff82f30de200f403d81d704e200b403982ab02de344a039c03d00ba00b41c48373014606940c181ff1e1a1b140a1825b00e501ee01e802d06e60bcc02e8191047a07fc786814301461b1412d818300e70414078823b021900f6016837305e61bc402e8a95010e00f4134816504f201cc0c8823f06ae0a5c14980d30246073a039c2f30de200b41b9808700ba00f4134816504f2061454a81ad03ae119c0da807b00e601fa03dc269030a0ae4369867d07ae03e41c4813480e7359428c822b06ae177c6b3403d809e0e240d2402d85e61bc402e81d701b200b46b3803d02ca3594680808102ea021c13c81ed00e601ec2ef824a80f7013c54a80ba80e708e431e816507c201cc0c2819f00f61a4c369869f0d6619f43a682850222167469280ef0ada09040dc8d128103036417981d70de200f40b28d65005a359c02e8a9504e20d5c2ef81ff018a024c04081830136032c3ae8130818b013c05dc389019d020606c83e1012603c476381110c0618e433d808101361aac3a781b70279024e0498389018900f602e825b007a0abc1038389042d00b602e802d0176013c12d8f0d0712081a05dc25b04da00f6786803c805b036417986f103ae0594117822b1aca34046748d25091e00b405f87470d3619dc23f80de80ff01fc1c480ba81b7093402fc05f00c2013a02ec2f30de202d406c81d703620f846af806100ba04f41c280da817305ac18d40b781d2096c3a0807502ea02dc0d582a10a0e08dc2b581a8816f05d40748075016e093c11840b78376095410f82ce8157013c1e980f2810f096401e815b0706021a03ac0f701f60b3a00ac01503c501c60fe8174807b00f4038837b0706042a038c03d00420df4071403d9eba01c401e8075203214340ba407582fe142c0ce829d065205dc10184970f6d00f6089864d007a3bbc0bf819700e211342ba804102c201d4055819d06520c841f987af016502ae80c808505ba02ac059407598420b7c07f81f10aed01c603a81cc807b) (ReplayFast.packedGroup 6 0x6c000800b07da162c043821b00120bcc1148013009600ac0088357004a008c6118028802709cc341400b843600740048279002608a407380eb0092002c0198043004600640f9401d8036021c12d84b7036a00541648017008a42d40174009803a006c0008009046a086c13c821f00ea01642b983b68013002400ec0530036000411a827309a613342d183b3000e1fb42a181b302b2016a004c2790036000411a821f212e3cb400b82c90ce2021c12d84b705e60edc205801f04261b4c36b86a3006e002400582ac80131a1431480090046007406e81170275007e1db8017040607dc21087b70a160ce4059401d8c52284c011401b8036007c0268329000a00d4067801719b60072026c01f0652116c0ce401f8036001400f80cf002e013401a82d700390136002801b019e013400b401f8036001403082d31e1a018c2b4801700ca00d400f804f08820a6c16b81d109fe1e8408481c90716070a027c04f002d019600280630ad60b4c0bb401f802e007c0604063800a08da030c0cf0035007e0f6801e80b7022404740598542023a001c0030e01015e0c7808e803b07b400e405383da0982028c1ed0d0d01360f68774809702b40474049814a023a021cf93011d01060018dae807f000c6da403780060782018c0031b6d00be00181dc8053000c6d340258006371a011c0031b7500660428018803700140698329000a00d41038383042d00660018342802708743d84005800a005a004c003008236fa002c00500121fc4776400981aa0012003c7a5046900160018007045e08a400290a31a7e084439a849b0095001600281ff04e201ac25a84af02d23c1c1b38468800b000c00380e9045e08a40ba80050b1609cc0fa85ad1d720a2c17c80091b760d5c1628dc68013000c00d4005800e00dc074822f045200b413c806104720b6c002800b0031001600183151b76371c0028da6800f000c0098271057a0aec0ff80070456183c2bc80090ad200943f18391004500960018007002608ac30785790012065c0188023a10e084439a827d0046428c1d283551a21008e0019087005e15e416686dd0d6601a42e1401b855a06fc0f5401980060ab41058d008027001c2b28003000e08ac0ba81ed0c1e15e400482790472004c6818cef19ca33b405f827d09ca079c3538214802708ac2b4827902ea0064048808b00ea006c00980ad1f26146402980668027000c141817503f201842d082490ae6004c65383fd0d69006e00181750326006c843909b015a0d2c08186e6803709e40ba81f900c206f42904019855a0a2c3128f1d026d00260018dbb1b7e18a46d380411ea1001e003800906ad001e003823503fe09dc138808f02f20062003c00b02ea08d40038133004609cc00d4023800615e42418115004a421c3b88d6f0a1e0372003c00302ea12642bc81970046001c1568c290fc9001e00185791b7637146df862900520e040034023846a111c01482ad1e5a089413c80230b5a193430d855e8053000c6dd8dbf0496371c02082b48013000c11a8d031a0233f46728d0519da16442ef84e50302116425c873d0e861d1435281a30cee1b2c67d800903da05d41578271009a0a62004c4e5011e07a40f386f303fe0024654808680331dc4028804b001600640018d9d0a1e06dc4ae4025822a1dc4028804b0033074c2c889aa8007009400180190175009600b80250006010a012c003003208ca001c01700320094130803f005200042d5823501d2006411a8037015a000c0cb817f087e188402482f30bd211e2014c0030ac601b4014403f84ee021c0fa826104e6006400181b51d72015c074809101161f8c11a814500021bdc01f83250042041c1498a7d12c2053c0498ab480af021c0018197038a43b43b4846b007e1bdc010810700b20a5c1b78ee90a9e276a012c017005a00940148001009300640018fa100ae1c4402d8647093614ea019c175015a00ca014cfa10091009600c802901d21f8c11a8569004a07fc15d82bd04e20e42012c003005203a400c82350002183c0a5869b0cee15a4017808b012204cc0ba802500c209e40f981f9059e16840de85730a4202f40c982831e3a0384168834c805306d4016801704b600640cb8031010e05d403181ed096e000400a82350ce206b401b800d033a0b2416d807908ce3e8401482ad1cee1d1c72084a50251018e001860f002e00fc031822f02961a4c3528569005a3e8401f80190006019413d80c70ffa139c0ec858280cb000c10582ad1a99018e0cb802d003208d401b819d05b6002c0418fa11076082c0ff806a80c342740ba4053815220ca022c1ad0571010613a8356807309a4135807e803300e402280030032075c0208efb0641010601c8027008a08a400b8019005a3e8402980030ce2052c34c871f0d261a9402081ed00ae191c02d875b08ba149c030900f04f6079c29d40618006351c0e58e248033000c01c8027008a19c4114814b0d321c7c00b80410b1616ac00c82f3099a3e8403081fb02da06cc0c440618006015c323849500b500660228053007208a4020806103f612ac87684b30032122a030c039013201140298027045201043d28223015a063c02aceef0f6e15d40af819721aa198c1764053800600e401380450ce208a40a586990e3e005c017825b0082087c110821d048a090c120827104e6)) (q (ReplayFast.packedGroup 4 0x140eb802d19d6001c36d82a31e1a033c299807c800f00840eb8017032a00f401f4005800602340fa80030002021c0038107000a00240ca87a3052e3bbc1634009800a000400381c714fd001600081f5000e041c01080870006030c00284ef006100160008004800f021c0fa801700021bc4001805f032a0d5c00381c71dde01743114007802e021c001805f032a09a412e80010de20d5c30e81f50b32036403d400580420e2c0904003800e000c0748003000a00040eb8273045207d4133800d001215d40ae82888013021c1238011015d000e0018007800a00040eb827304ce086c02b4003800a00040eb85ab1eb2001401382350002075c1398267043602640018007024e012c02a4003800a065c5e840018036011c00b8009019e000c0008f0d0036003c028807703b6164c0bd40038002000a004c009008e006a004c0090036009c000800f0006021c00b80b70e8201bc134830704d622c479d40098012006c0138001001e005404380170466083c41a80030e8222c401c40098036009c0008236800700c41a880408003002400d80d700020034001400180360024000800b01ca02440458271057a00ec1db8f59000e11840a0861f035d002e00d8009000208d4138820302fe089c2ad85a7076e3c1c219400981aa002c07480088017) (ReplayFast.packedGroup 0 0x5c00086f10006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23535 : (runProg 6 (evenMask 217) (s23535,get4 s23535 0) p23535).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H3_R1_H1_R1_H3_R1_H2_R1.H4 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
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
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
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
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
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
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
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
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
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
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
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
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2539 := (m.upC 48 1 [32, 16] (by decide))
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
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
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
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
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
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3083 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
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
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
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
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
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
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3370 := (m.bitC 4 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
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
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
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
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3959 := (m.poolC true [47] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4081 := (m.poolC true [11, 35] [16] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4105 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4113 := (m.poolC true [11, 59] [16] 0 0 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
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
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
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
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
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
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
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
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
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
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [30, 46] 1 0 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5907 := (m.poolC false [27] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5930 := (m.poolC false [40] [30, 46] 0 1 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5947 := (m.poolC false [53] [30, 46] 1 0 (by decide))
  have Z5951 := (m.poolC false [57] [30, 46] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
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
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6243 := (m.poolC false [18, 24] [46] 0 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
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
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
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
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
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
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [18, 20, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [18, 24, 45] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [18, 36, 45] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  intro h38 h40 h70 h76 h84 h86 h88 h90 h98 h104 h106 h108
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u85 := (R u88 (R u86 (R u70 Z1105 70) 86) 88)
  have u82 := (R u88 (R u86 (R u70 Z1114 70) 86) 88)
  have u94 := (R u88 (R u86 (R u70 Z1116 70) 86) 88)
  have u118 := (R u88 (R u86 (R u70 Z1118 70) 86) 88)
  have u24 := (R u88 Z1182 88)
  have u26 := (R u90 Z1288 90)
  have u102 := (R u38 Z1924 38)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s23535 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4426,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u88 (R u86 Z1211 86) 88),Z5188,(R u88 (R u86 Z1211 86) 88),(R u88 (R u86 Z1211 86) 88)⟩,⟨Z2341,(R (R Z6226 u82 82) u118 118),Z2341,Z2341⟩,⟨(R u63 Z3233 63),(R Z7322 u98 98),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u70 (R u65 Z221 65) 70),Z4718,(R u70 (R u65 Z221 65) 70),(R u70 (R u65 Z221 65) 70)⟩,⟨Z1464,Z5600,Z1464,Z1464⟩,⟨Z2541,(R Z6548 u98 98),Z2541,Z2541⟩,⟨Z3451,(R Z7727 u94 94),Z3451,Z3451⟩⟩,⟨⟨(R Z562 u76 76),Z4881,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u40 Z1825 40),Z5749,(R u40 Z1825 40),(R u40 Z1825 40)⟩,⟨(R u127 Z2840 127),(R Z6761 u82 82),(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3726⟩,⟨⟨(R u15 Z762 15),(R Z5018 u76 76),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u40 (R u38 Z2045 38) 40),Z5958,(R u40 (R u38 Z2045 38) 40),(R u40 (R u38 Z2045 38) 40)⟩,⟨(R u127 Z3057 127),(R Z7133 u98 98),(R u127 Z3057 127),(R u127 Z3057 127)⟩,Z4018⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4522,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u90 Z1265 90),(R Z5258 u84 84),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨(R u106 Z2375 106),(R Z6287 u118 118),(R u106 Z2375 106),(R u106 Z2375 106)⟩,⟨(R u127 Z3254 127),(R (R Z7351 u94 94) u118 118),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z331 79),(R Z4748 u76 76),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5648,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2610 49),(R Z6583 u108 108),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3508,(R Z7794 u118 118),Z3508,Z3508⟩⟩,⟨⟨(R u79 Z646 79),(R Z4908 u76 76),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R (R (R Z1866 u98 98) u104 104) u108 108),Z5781,(R (R (R Z1866 u98 98) u104 104) u108 108),(R (R (R Z1866 u98 98) u104 104) u108 108)⟩,⟨Z2912,(R Z6808 u98 98),Z2912,Z2912⟩,Z3773⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z5051 u76 76),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2121,Z5998,Z2121,Z2121⟩,⟨Z3099,(R Z7187 u82 82),Z3099,Z3099⟩,(R Z4092 u76 76)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4576,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1369,(R Z5290 u84 84),Z1369,Z1369⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6442 u118 118),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3274 63),(R (R (R Z7434 u85 85) u94 94) u98 98),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4781 u84 84),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5694,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2667,Z6662,Z2667,Z2667⟩,Z3589⟩,⟨⟨(R u70 Z702 70),(R (R Z4933 u76 76) u84 84),(R u70 Z702 70),(R u70 Z702 70)⟩,⟨Z1923,Z5831,Z1923,Z1923⟩,⟨(R u113 Z2956 113),(R (R Z6837 u94 94) u118 118),(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z3847⟩,⟨⟨(R Z965 u84 84),Z5128,(R Z965 u84 84),(R Z965 u84 84)⟩,⟨Z2229,Z6120,Z2229,Z2229⟩,⟨(R u63 Z3128 63),(R (R Z7244 u82 82) u94 94),(R u63 Z3128 63),(R u63 Z3128 63)⟩,Z4146⟩⟩,⟨⟨⟨Z161,Z4682,Z161,Z161⟩,⟨Z1401,Z5456,Z1401,Z1401⟩,⟨(R u113 Z2525 113),Z6492,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3352,(R Z7651 u98 98),Z3352,Z3352⟩⟩,⟨⟨(R (R Z484 u26 26) u42 42),Z4851,(R (R Z484 u26 26) u42 42),(R (R Z484 u26 26) u42 42)⟩,⟨Z1800,Z5726,Z1800,Z1800⟩,⟨(R Z2699 u84 84),(R Z6710 u118 118),(R Z2699 u84 84),(R Z2699 u84 84)⟩,Z3637⟩,⟨⟨(R u79 Z744 79),(R Z4992 u76 76),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R Z2024 u104 104),Z5863,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u106 Z3005 106),(R (R Z6876 u108 108) u118 118),(R u106 Z3005 106),(R u106 Z3005 106)⟩,Z3878⟩,⟨⟨(R Z996 u24 24),Z5154,(R Z996 u24 24),(R Z996 u24 24)⟩,⟨Z2262,(R Z6184 u82 82),Z2262,Z2262⟩,⟨Z3197,(R (R Z7270 u82 82) u118 118),Z3197,Z3197⟩,(R Z4210 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4458,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u88 (R u86 Z1223 86) 88),Z5192,(R u88 (R u86 Z1223 86) 88),(R u88 (R u86 Z1223 86) 88)⟩,⟨Z2347,(R Z6232 u82 82),Z2347,Z2347⟩,⟨(R u63 Z3238 63),(R Z7332 u94 94),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u86 (R u70 Z276 70) 86),Z4726,(R u86 (R u70 Z276 70) 86),(R u86 (R u70 Z276 70) 86)⟩,⟨(R (R Z1494 u85 85) u94 94),Z5607,(R (R Z1494 u85 85) u94 94),(R (R Z1494 u85 85) u94 94)⟩,⟨(R u49 Z2545 49),(R Z6555 u98 98),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3460,(R Z7738 u98 98),Z3460,Z3460⟩⟩,⟨⟨Z581,Z4891,Z581,Z581⟩,⟨(R u40 Z1829 40),Z5762,(R u40 Z1829 40),(R u40 Z1829 40)⟩,⟨(R u127 Z2849 127),Z6767,(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3735⟩,⟨⟨(R u15 Z766 15),(R Z5031 u76 76),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u40 Z2049 40),Z5968,(R u40 Z2049 40),(R u40 Z2049 40)⟩,⟨Z3068,(R Z7168 u118 118),Z3068,Z3068⟩,Z4038⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4538,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u90 Z1317 90),(R Z5266 u84 84),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨Z2384,(R (R Z6330 u85 85) u108 108),Z2384,Z2384⟩,⟨(R u127 Z3258 127),(R Z7359 u98 98),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u79 Z343 79),Z4756,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5655,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2623 113),(R Z6596 u118 118),(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3522⟩,⟨⟨(R u79 Z657 79),(R Z4913 u76 76),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R (R (R Z1870 u98 98) u104 104) u108 108),Z5785,(R (R (R Z1870 u98 98) u104 104) u108 108),(R (R (R Z1870 u98 98) u104 104) u108 108)⟩,⟨(R u49 Z2921 49),(R Z6818 u94 94),(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3799⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z5055 u76 76),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u106 Z2172 106),(R Z6010 u108 108),(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨Z3112,(R (R Z7217 u82 82) u98 98),Z3112,Z3112⟩,(R Z4106 u76 76)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4584,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1376,(R Z5302 u84 84),Z1376,Z1376⟩,⟨(R u40 Z2465 40),(R Z6455 u98 98),(R u40 Z2465 40),(R u40 Z2465 40)⟩,⟨(R u127 Z3294 127),(R Z7467 u85 85),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u65 Z440 65),Z4810,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5700,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2678,Z6672,Z2678,Z2678⟩,Z3602⟩,⟨⟨(R u70 Z715 70),(R Z4956 u76 76),(R u70 Z715 70),(R u70 Z715 70)⟩,⟨(R u38 Z1929 38),Z5835,(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨Z2966,(R (R Z6843 u98 98) u108 108),Z2966,Z2966⟩,Z3858⟩,⟨⟨Z972,Z5135,Z972,Z972⟩,⟨(R Z2238 u108 108),(R Z6131 u98 98),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u127 Z3152 127),(R (R Z7248 u82 82) u98 98),(R u127 Z3152 127),(R u127 Z3152 127)⟩,Z4166⟩⟩,⟨⟨⟨Z165,Z4690,Z165,Z165⟩,⟨Z1411,Z5472,Z1411,Z1411⟩,⟨(R u113 Z2529 113),(R Z6512 u94 94),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3370,(R Z7679 u108 108),Z3370,Z3370⟩⟩,⟨⟨(R u106 (R u90 Z504 90) 106),Z4857,(R u106 (R u90 Z504 90) 106),(R u106 (R u90 Z504 90) 106)⟩,⟨Z1812,Z5730,Z1812,Z1812⟩,⟨(R u113 Z2738 113),Z6745,(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3644⟩,⟨⟨(R u79 Z748 79),(R Z5001 u76 76),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z2029,Z5869,Z2029,Z2029⟩,⟨(R u106 (R u90 Z3010 90) 106),(R Z7037 u82 82),(R u106 (R u90 Z3010 90) 106),(R u106 (R u90 Z3010 90) 106)⟩,Z3885⟩,⟨⟨(R Z1046 u22 22),Z5167,(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2295,(R (R Z6192 u82 82) u94 94),Z2295,Z2295⟩,⟨Z3201,(R Z7287 u82 82),Z3201,Z3201⟩,(R Z4242 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4470,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1247,(R Z5244 u84 84),Z1247,Z1247⟩,⟨Z2352,(R Z6255 u98 98),Z2352,Z2352⟩,⟨(R u63 Z3244 63),Z7340,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u86 (R u70 Z290 70) 86),(R Z4738 u76 76),(R u86 (R u70 Z290 70) 86),(R u86 (R u70 Z290 70) 86)⟩,⟨Z1503,Z5615,Z1503,Z1503⟩,⟨(R u49 Z2549 49),(R Z6560 u98 98),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3467,(R (R Z7757 u98 98) u118 118),Z3467,Z3467⟩⟩,⟨⟨Z590,Z4895,Z590,Z590⟩,⟨Z1833,Z5767,Z1833,Z1833⟩,⟨Z2859,Z6775,Z2859,Z2859⟩,Z3756⟩,⟨⟨(R u79 Z787 79),(R Z5035 u76 76),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R Z2105 u42 42),Z5984,(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨Z3085,(R (R Z7177 u82 82) u94 94),Z3085,Z3085⟩,(R Z4062 u76 76)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4546,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R u90 (R Z1335 u82 82) 90) u94 94),(R Z5272 u84 84),(R (R u90 (R Z1335 u82 82) 90) u94 94),(R (R u90 (R Z1335 u82 82) 90) u94 94)⟩,⟨(R u106 Z2393 106),(R Z6406 u94 94),(R u106 Z2393 106),(R u106 Z2393 106)⟩,⟨(R u63 Z3265 63),Z7373,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z353,Z4762,Z353,Z353⟩,⟨(R Z1627 u24 24),Z5661,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u113 Z2634 113),Z6616,(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3543⟩,⟨⟨Z669,(R Z4919 u76 76),Z669,Z669⟩,⟨Z1911,Z5823,Z1911,Z1911⟩,⟨(R u49 Z2932 49),(R Z6827 u118 118),(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3814⟩,⟨⟨(R Z888 u26 26),(R Z5063 u84 84),(R Z888 u26 26),(R Z888 u26 26)⟩,⟨(R (R u106 Z2185 106) u108 108),Z6016,(R (R u106 Z2185 106) u108 108),(R (R u106 Z2185 106) u108 108)⟩,⟨(R Z3120 u108 108),(R (R Z7233 u82 82) u108 108),(R Z3120 u108 108),(R Z3120 u108 108)⟩,(R Z4112 u76 76)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4634,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1388,(R Z5306 u84 84),Z1388,Z1388⟩,⟨(R Z2503 u108 108),(R Z6474 u108 108),(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨(R u127 Z3298 127),(R Z7639 u94 94),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u65 Z449 65),Z4834,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1783,Z5706,Z1783,Z1783⟩,⟨Z2685,(R (R Z6682 u108 108) u118 118),Z2685,Z2685⟩,Z3615⟩,⟨⟨(R u15 Z730 15),(R Z4980 u76 76),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u40 (R u38 Z1936 38) 40),Z5855,(R u40 (R u38 Z1936 38) 40),(R u40 (R u38 Z1936 38) 40)⟩,⟨(R (R Z2991 u26 26) u42 42),(R Z6847 u98 98),(R (R Z2991 u26 26) u42 42),(R (R Z2991 u26 26) u42 42)⟩,Z3862⟩,⟨⟨Z979,Z5142,Z979,Z979⟩,⟨Z2248,(R Z6150 u108 108),Z2248,Z2248⟩,⟨(R u127 Z3163 127),(R (R Z7254 u82 82) u98 98),(R u127 Z3163 127),(R u127 Z3163 127)⟩,Z4174⟩⟩,⟨⟨⟨(R Z190 u84 84),Z4698,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u90 Z1421 90),Z5499,(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨(R u113 Z2533 113),(R (R Z6527 u94 94) u118 118),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3397,(R (R Z7689 u94 94) u98 98),Z3397,Z3397⟩⟩,⟨⟨(R u15 Z518 15),Z4864,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1817,Z5740,Z1817,Z1817⟩,⟨(R Z2775 u22 22),(R Z6752 u82 82),(R Z2775 u22 22),(R Z2775 u22 22)⟩,Z3697⟩,⟨⟨(R u79 Z752 79),(R Z5008 u76 76),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u40 (R u38 Z2034 38) 40),Z5875,(R u40 (R u38 Z2034 38) 40),(R u40 (R u38 Z2034 38) 40)⟩,⟨(R u63 Z3025 63),Z7064,(R u63 Z3025 63),(R u63 Z3025 63)⟩,Z3978⟩,⟨⟨Z1142,Z5171,Z1142,Z1142⟩,⟨Z2321,(R Z6198 u82 82),Z2321,Z2321⟩,⟨Z3215,(R (R Z7292 u82 82) u118 118),Z3215,Z3215⟩,Z4322⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4498,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1259 u26 26),(R Z5248 u84 84),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨(R u38 Z2362 38),(R Z6276 u108 108),(R u38 Z2362 38),(R u38 Z2362 38)⟩,⟨(R u127 Z3250 127),(R Z7345 u94 94),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u15 Z315 15),(R Z4743 u76 76),(R u15 Z315 15),(R u15 Z315 15)⟩,⟨(R (R Z1522 u22 22) u26 26),Z5630,(R (R Z1522 u22 22) u26 26),(R (R Z1522 u22 22) u26 26)⟩,⟨(R (R (R Z2593 u82 82) u98 98) u118 118),(R Z6566 u98 98),(R (R (R Z2593 u82 82) u98 98) u118 118),(R (R (R Z2593 u82 82) u98 98) u118 118)⟩,⟨Z3493,(R (R Z7766 u98 98) u118 118),Z3493,Z3493⟩⟩,⟨⟨(R u15 Z621 15),Z4901,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u40 Z1837 40),Z5777,(R u40 Z1837 40),(R u40 Z1837 40)⟩,⟨(R Z2881 u24 24),(R (R Z6782 u85 85) u94 94),(R Z2881 u24 24),(R Z2881 u24 24)⟩,Z3762⟩,⟨⟨(R u79 Z794 79),(R Z5045 u76 76),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R u106 Z2112 106),(R Z5991 u98 98),(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨Z3094,(R (R Z7183 u82 82) u108 108),Z3094,Z3094⟩,(R Z4078 u76 76)⟩⟩,⟨⟨⟨Z88,Z4565,Z88,Z88⟩,⟨Z1341,(R Z5276 u84 84),Z1341,Z1341⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6426,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3269 63),Z7392,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u88 (R u70 Z391 70) 88),(R Z4774 u84 84),(R u88 (R u70 Z391 70) 88),(R u88 (R u70 Z391 70) 88)⟩,⟨(R Z1631 u24 24),Z5669,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨Z2654,(R Z6623 u118 118),Z2654,Z2654⟩,Z3560⟩,⟨⟨Z694,(R (R Z4927 u76 76) u84 84),Z694,Z694⟩,⟨(R Z1918 u102 102),Z5827,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u113 Z2947 113),(R Z6831 u94 94),(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z3830⟩,⟨⟨Z943,(R Z5071 u84 84),Z943,Z943⟩,⟨Z2191,Z6026,Z2191,Z2191⟩,⟨Z3124,(R Z7237 u82 82),Z3124,Z3124⟩,(R Z4122 u84 84)⟩⟩,⟨⟨⟨Z149,Z4674,Z149,Z149⟩,⟨Z1393,(R Z5310 u84 84),Z1393,Z1393⟩,⟨(R u49 Z2511 49),Z6483,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3317,(R (R Z7647 u98 98) u108 108),Z3317,Z3317⟩⟩,⟨⟨Z459,Z4838,Z459,Z459⟩,⟨Z1796,Z5713,Z1796,Z1796⟩,⟨(R Z2695 u84 84),(R Z6695 u118 118),(R Z2695 u84 84),(R Z2695 u84 84)⟩,Z3619⟩,⟨⟨(R u15 Z737 15),(R Z4988 u76 76),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R u40 Z1978 40),Z5859,(R u40 Z1978 40),(R u40 Z1978 40)⟩,⟨(R u106 (R u90 Z3001 90) 106),(R Z6861 u118 118),(R u106 (R u90 Z3001 90) 106),(R u106 (R u90 Z3001 90) 106)⟩,Z3868⟩,⟨⟨Z986,Z5147,Z986,Z986⟩,⟨Z2252,(R Z6164 u118 118),Z2252,Z2252⟩,⟨Z3175,(R Z7262 u82 82),Z3175,Z3175⟩,Z4186⟩⟩,⟨⟨⟨Z194,Z4710,Z194,Z194⟩,⟨(R (R Z1445 u76 76) u84 84),Z5507,(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R u113 Z2537 113),(R Z6539 u98 98),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3420,(R (R Z7700 u94 94) u108 108),Z3420,Z3420⟩⟩,⟨⟨(R u79 Z551 79),Z4877,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1821,Z5745,Z1821,Z1821⟩,⟨(R u63 Z2824 63),(R Z6756 u82 82),(R u63 Z2824 63),(R u63 Z2824 63)⟩,Z3719⟩,⟨⟨(R u79 Z757 79),(R Z5013 u76 76),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u40 (R u38 Z2041 38) 40),Z5930,(R u40 (R u38 Z2041 38) 40),(R u40 (R u38 Z2041 38) 40)⟩,⟨(R u127 Z3049 127),(R (R Z7118 u94 94) u98 98),(R u127 Z3049 127),(R u127 Z3049 127)⟩,Z4002⟩,⟨⟨(R u88 Z1161 88),Z5182,(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2329,(R Z6212 u82 82),Z2329,Z2329⟩,⟨(R (R Z3227 u94 94) u118 118),(R Z7303 u85 85),(R (R Z3227 u94 94) u118 118),(R (R Z3227 u94 94) u118 118)⟩,Z4358⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4428,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u88 (R u86 Z1212 86) 88),Z5189,(R u88 (R u86 Z1212 86) 88),(R u88 (R u86 Z1212 86) 88)⟩,⟨Z2342,(R (R Z6227 u82 82) u118 118),Z2342,Z2342⟩,⟨(R u63 Z3234 63),Z7324,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u70 (R u65 Z225 65) 70),Z4720,(R u70 (R u65 Z225 65) 70),(R u70 (R u65 Z225 65) 70)⟩,⟨Z1465,Z5604,Z1465,Z1465⟩,⟨(R u49 Z2542 49),(R (R Z6550 u98 98) u108 108),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3452,(R (R Z7728 u94 94) u118 118),Z3452,Z3452⟩⟩,⟨⟨Z577,Z4882,Z577,Z577⟩,⟨Z1826,Z5750,Z1826,Z1826⟩,⟨(R u127 Z2841 127),(R (R Z6762 u82 82) u118 118),(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3729⟩,⟨⟨(R u15 Z763 15),(R Z5019 u76 76),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u40 (R u38 Z2046 38) 40),Z5960,(R u40 (R u38 Z2046 38) 40),(R u40 (R u38 Z2046 38) 40)⟩,⟨(R u127 Z3061 127),(R (R Z7135 u98 98) u118 118),(R u127 Z3061 127),(R u127 Z3061 127)⟩,Z4028⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4524,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u90 Z1267 90),(R Z5260 u84 84),(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨Z2378,Z6292,Z2378,Z2378⟩,⟨(R u127 Z3255 127),(R Z7354 u98 98),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u79 Z335 79),(R Z4749 u76 76),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5650,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2619,(R Z6584 u108 108),Z2619,Z2619⟩,⟨Z3510,(R (R Z7844 u108 108) u118 118),Z3510,Z3510⟩⟩,⟨⟨(R u79 Z647 79),(R Z4909 u76 76),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R (R Z1867 u98 98) u104 104),Z5782,(R (R Z1867 u98 98) u104 104),(R (R Z1867 u98 98) u104 104)⟩,⟨(R u49 Z2914 49),Z6814,(R u49 Z2914 49),(R u49 Z2914 49)⟩,Z3792⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z5052 u76 76),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2135,Z5999,Z2135,Z2135⟩,⟨Z3106,(R (R (R Z7191 u82 82) u85 85) u94 94),Z3106,Z3106⟩,(R Z4098 u76 76)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4577,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1370,(R Z5299 u84 84),Z1370,Z1370⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6448,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3291 127),(R (R Z7436 u85 85) u94 94),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4782 u84 84),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5696,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2668,(R Z6666 u118 118),Z2668,Z2668⟩,Z3591⟩,⟨⟨(R u70 Z706 70),(R (R Z4934 u76 76) u84 84),(R u70 Z706 70),(R u70 Z706 70)⟩,⟨(R u40 (R u38 Z1925 38) 40),Z5832,(R u40 (R u38 Z1925 38) 40),(R u40 (R u38 Z1925 38) 40)⟩,⟨(R u113 Z2958 113),(R Z6839 u98 98),(R u113 Z2958 113),(R u113 Z2958 113)⟩,Z3848⟩,⟨⟨(R Z966 u84 84),Z5130,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z2235,Z6124,Z2235,Z2235⟩,⟨(R u63 Z3136 63),(R (R Z7245 u82 82) u94 94),(R u63 Z3136 63),(R u63 Z3136 63)⟩,Z4150⟩⟩,⟨⟨⟨Z162,Z4684,Z162,Z162⟩,⟨Z1402,Z5467,Z1402,Z1402⟩,⟨(R u113 Z2526 113),(R (R Z6494 u94 94) u98 98),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3355,(R Z7655 u108 108),Z3355,Z3355⟩⟩,⟨⟨(R (R Z485 u26 26) u42 42),Z4853,(R (R Z485 u26 26) u42 42),(R (R Z485 u26 26) u42 42)⟩,⟨Z1808,Z5727,Z1808,Z1808⟩,⟨(R u49 Z2706 49),(R Z6711 u118 118),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3639⟩,⟨⟨(R u79 Z745 79),(R Z4996 u76 76),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R Z2025 u104 104),Z5864,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u90 Z3006 90),Z6878,(R u90 Z3006 90),(R u90 Z3006 90)⟩,Z3879⟩,⟨⟨Z1037,Z5155,Z1037,Z1037⟩,⟨(R Z2263 u42 42),(R Z6186 u82 82),(R Z2263 u42 42),(R Z2263 u42 42)⟩,⟨Z3198,(R Z7280 u82 82),Z3198,Z3198⟩,(R Z4216 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4462,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u88 (R u86 Z1224 86) 88),(R Z5236 u84 84),(R u88 (R u86 Z1224 86) 88),(R u88 (R u86 Z1224 86) 88)⟩,⟨Z2348,Z6243,Z2348,Z2348⟩,⟨(R u63 Z3239 63),(R Z7333 u98 98),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u86 (R u70 Z281 70) 86),Z4732,(R u86 (R u70 Z281 70) 86),(R u86 (R u70 Z281 70) 86)⟩,⟨(R (R Z1495 u85 85) u94 94),Z5611,(R (R Z1495 u85 85) u94 94),(R (R Z1495 u85 85) u94 94)⟩,⟨(R u49 Z2546 49),(R Z6556 u98 98),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3462,(R (R Z7739 u98 98) u118 118),Z3462,Z3462⟩⟩,⟨⟨Z585,Z4892,Z585,Z585⟩,⟨(R u40 Z1830 40),Z5763,(R u40 Z1830 40),(R u40 Z1830 40)⟩,⟨(R u127 Z2850 127),(R Z6768 u94 94),(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3738⟩,⟨⟨(R u15 Z767 15),(R Z5032 u76 76),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u40 Z2050 40),(R Z5970 u85 85),(R u40 Z2050 40),(R u40 Z2050 40)⟩,⟨Z3071,(R (R Z7173 u82 82) u85 85),Z3071,Z3071⟩,Z4042⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4540,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u90 Z1318 90),(R Z5267 u84 84),(R u90 Z1318 90),(R u90 Z1318 90)⟩,⟨(R u106 Z2386 106),(R Z6346 u85 85),(R u106 Z2386 106),(R u106 Z2386 106)⟩,⟨(R u127 Z3259 127),(R (R Z7360 u98 98) u118 118),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 Z344 79),Z4757,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5658,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2624 113),Z6598,(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3536⟩,⟨⟨(R u79 Z658 79),(R Z4916 u76 76),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1871,Z5786,Z1871,Z1871⟩,⟨(R u49 Z2926 49),(R Z6819 u98 98),(R u49 Z2926 49),(R u49 Z2926 49)⟩,Z3800⟩,⟨⟨(R (R Z885 u22 22) u26 26),(R Z5056 u76 76),(R (R Z885 u22 22) u26 26),(R (R Z885 u22 22) u26 26)⟩,⟨(R u106 Z2181 106),(R Z6011 u108 108),(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨Z3115,(R Z7224 u82 82),Z3115,Z3115⟩,(R Z4107 u76 76)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4586,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1377,(R Z5303 u84 84),Z1377,Z1377⟩,⟨Z2477,(R Z6456 u98 98),Z2477,Z2477⟩,⟨(R u127 Z3295 127),(R Z7594 u98 98),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u65 Z441 65),Z4811,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5701,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2679,(R Z6674 u108 108),Z2679,Z2679⟩,Z3604⟩,⟨⟨(R Z720 u94 94),(R Z4960 u76 76),(R Z720 u94 94),(R Z720 u94 94)⟩,⟨(R u38 Z1930 38),Z5837,(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨(R (R Z2988 u26 26) u42 42),(R Z6844 u98 98),(R (R Z2988 u26 26) u42 42),(R (R Z2988 u26 26) u42 42)⟩,Z3859⟩,⟨⟨Z973,Z5136,Z973,Z973⟩,⟨(R Z2240 u108 108),(R Z6132 u98 98),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u127 Z3153 127),(R (R Z7249 u82 82) u98 98),(R u127 Z3153 127),(R u127 Z3153 127)⟩,Z4168⟩⟩,⟨⟨⟨Z174,Z4692,Z174,Z174⟩,⟨Z1412,Z5484,Z1412,Z1412⟩,⟨(R u113 Z2530 113),(R (R Z6514 u94 94) u108 108),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3392,(R (R Z7680 u108 108) u118 118),Z3392,Z3392⟩⟩,⟨⟨(R u106 (R u90 Z505 90) 106),Z4858,(R u106 (R u90 Z505 90) 106),(R u106 (R u90 Z505 90) 106)⟩,⟨Z1813,Z5731,Z1813,Z1813⟩,⟨(R u113 Z2743 113),(R Z6748 u82 82),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3647⟩,⟨⟨(R u79 Z749 79),(R Z5002 u76 76),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u40 (R u38 Z2031 38) 40),Z5870,(R u40 (R u38 Z2031 38) 40),(R u40 (R u38 Z2031 38) 40)⟩,⟨(R u106 (R u90 Z3011 90) 106),(R Z7041 u82 82),(R u106 (R u90 Z3011 90) 106),(R u106 (R u90 Z3011 90) 106)⟩,Z3886⟩,⟨⟨(R Z1048 u22 22),Z5168,(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2317,(R (R Z6194 u82 82) u98 98),Z2317,Z2317⟩,⟨Z3202,(R (R Z7288 u82 82) u118 118),Z3202,Z3202⟩,(R Z4246 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4472,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1248,(R Z5245 u84 84),Z1248,Z1248⟩,⟨(R u38 Z2356 38),(R Z6256 u98 98),(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨(R u63 Z3247 63),(R Z7341 u118 118),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R (R u70 Z295 70) u102 102),(R Z4739 u76 76),(R (R u70 Z295 70) u102 102),(R (R u70 Z295 70) u102 102)⟩,⟨Z1504,Z5616,Z1504,Z1504⟩,⟨(R u49 Z2550 49),(R (R Z6562 u98 98) u118 118),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3488,(R (R Z7759 u98 98) u108 108),Z3488,Z3488⟩⟩,⟨⟨Z591,Z4898,Z591,Z591⟩,⟨Z1834,Z5774,Z1834,Z1834⟩,⟨(R u40 Z2862 40),Z6776,(R u40 Z2862 40),(R u40 Z2862 40)⟩,Z3758⟩,⟨⟨(R u79 Z788 79),(R Z5042 u76 76),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R Z2107 u42 42),(R Z5986 u94 94),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨Z3087,(R (R Z7178 u82 82) u98 98),Z3087,Z3087⟩,(R Z4070 u76 76)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z4548,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R (R u90 (R Z1336 u82 82) 90) u94 94),(R Z5273 u84 84),(R (R u90 (R Z1336 u82 82) 90) u94 94),(R (R u90 (R Z1336 u82 82) 90) u94 94)⟩,⟨(R Z2398 u102 102),(R Z6410 u98 98),(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨(R u63 Z3266 63),(R Z7375 u118 118),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u40 Z360 40),Z4767,(R u40 Z360 40),(R u40 Z360 40)⟩,⟨(R Z1628 u24 24),Z5662,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u113 Z2635 113),Z6618,(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3553⟩,⟨⟨Z671,(R Z4920 u76 76),Z671,Z671⟩,⟨Z1912,Z5824,Z1912,Z1912⟩,⟨(R u113 Z2940 113),Z6828,(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z3823⟩,⟨⟨(R (R Z889 u22 22) u26 26),(R Z5068 u84 84),(R (R Z889 u22 22) u26 26),(R (R Z889 u22 22) u26 26)⟩,⟨(R (R u106 (R Z2186 u98 98) 106) u108 108),Z6018,(R (R u106 (R Z2186 u98 98) 106) u108 108),(R (R u106 (R Z2186 u98 98) 106) u108 108)⟩,⟨(R Z3121 u108 108),(R Z7234 u82 82),(R Z3121 u108 108),(R Z3121 u108 108)⟩,(R Z4113 u76 76)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4636,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1389,(R Z5307 u84 84),Z1389,Z1389⟩,⟨(R Z2504 u104 104),(R Z6475 u108 108),(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨(R u127 Z3299 127),(R Z7640 u94 94),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u65 Z450 65),Z4835,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1786,Z5707,Z1786,Z1786⟩,⟨Z2687,(R (R Z6683 u108 108) u118 118),Z2687,Z2687⟩,Z3616⟩,⟨⟨(R u15 Z732 15),(R Z4981 u76 76),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u40 (R u38 Z1938 38) 40),Z5856,(R u40 (R u38 Z1938 38) 40),(R u40 (R u38 Z1938 38) 40)⟩,⟨Z2992,(R Z6851 u108 108),Z2992,Z2992⟩,Z3863⟩,⟨⟨Z980,Z5144,Z980,Z980⟩,⟨Z2249,(R Z6151 u108 108),Z2249,Z2249⟩,⟨(R u127 Z3164 127),(R (R (R Z7255 u82 82) u98 98) u118 118),(R u127 Z3164 127),(R u127 Z3164 127)⟩,Z4176⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),Z4704,(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨(R u90 Z1424 90),Z5503,(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R u113 Z2534 113),(R Z6534 u98 98),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3412,(R (R (R Z7692 u94 94) u98 98) u108 108),Z3412,Z3412⟩⟩,⟨⟨(R u15 Z519 15),Z4865,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1818,Z5741,Z1818,Z1818⟩,⟨(R u63 Z2814 63),(R (R Z6753 u82 82) u94 94),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3703⟩,⟨⟨(R u79 Z753 79),(R Z5009 u76 76),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u40 Z2038 40),Z5890,(R u40 Z2038 40),(R u40 Z2038 40)⟩,⟨(R u63 Z3036 63),Z7065,(R u63 Z3036 63),(R u63 Z3036 63)⟩,(R Z3982 u84 84)⟩,⟨⟨(R Z1150 u24 24),Z5178,(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨Z2326,(R Z6200 u82 82),Z2326,Z2326⟩,⟨(R Z3224 u118 118),(R (R Z7296 u85 85) u94 94),(R Z3224 u118 118),(R Z3224 u118 118)⟩,Z4326⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4502,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1260 u26 26),(R Z5254 u84 84),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨(R u38 Z2363 38),Z6280,(R u38 Z2363 38),(R u38 Z2363 38)⟩,⟨(R u127 Z3251 127),(R (R Z7348 u94 94) u108 108),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u15 Z317 15),(R Z4745 u76 76),(R u15 Z317 15),(R u15 Z317 15)⟩,⟨(R (R Z1525 u22 22) u26 26),Z5639,(R (R Z1525 u22 22) u26 26),(R (R Z1525 u22 22) u26 26)⟩,⟨Z2594,(R Z6567 u98 98),Z2594,Z2594⟩,⟨Z3495,(R Z7767 u98 98),Z3495,Z3495⟩⟩,⟨⟨(R u15 Z622 15),Z4902,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1838,Z5778,Z1838,Z1838⟩,⟨(R u88 Z2892 88),(R (R Z6783 u85 85) u98 98),(R u88 Z2892 88),(R u88 Z2892 88)⟩,Z3763⟩,⟨⟨(R Z810 u76 76),(R Z5046 u76 76),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R u106 Z2113 106),(R Z5992 u98 98),(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨Z3095,(R Z7184 u82 82),Z3095,Z3095⟩,(R Z4080 u76 76)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4568,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1343,(R Z5286 u84 84),Z1343,Z1343⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6428,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3270 63),Z7394,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u88 (R u70 Z393 70) 88),(R Z4776 u84 84),(R u88 (R u70 Z393 70) 88),(R u88 (R u70 Z393 70) 88)⟩,⟨(R u88 Z1649 88),Z5671,(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨Z2664,(R Z6624 u118 118),Z2664,Z2664⟩,Z3572⟩,⟨⟨(R Z695 u6 6),(R (R Z4929 u76 76) u84 84),(R Z695 u6 6),(R Z695 u6 6)⟩,⟨(R Z1919 u102 102),Z5828,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u113 Z2952 113),(R (R Z6834 u94 94) u108 108),(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z3832⟩,⟨⟨Z960,(R Z5072 u84 84),Z960,Z960⟩,⟨Z2198,Z6028,Z2198,Z2198⟩,⟨(R u63 Z3125 63),(R (R (R Z7238 u82 82) u94 94) u98 98),(R u63 Z3125 63),(R u63 Z3125 63)⟩,Z4130⟩⟩,⟨⟨⟨Z158,Z4676,Z158,Z158⟩,⟨Z1394,(R Z5311 u84 84),Z1394,Z1394⟩,⟨(R u49 Z2514 49),(R Z6486 u118 118),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3318,(R Z7648 u98 98),Z3318,Z3318⟩⟩,⟨⟨(R Z481 u42 42),Z4839,(R Z481 u42 42),(R Z481 u42 42)⟩,⟨Z1797,Z5714,Z1797,Z1797⟩,⟨(R Z2696 u84 84),(R Z6702 u118 118),(R Z2696 u84 84),(R Z2696 u84 84)⟩,Z3620⟩,⟨⟨(R u15 Z741 15),(R Z4989 u76 76),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u40 Z1983 40),Z5860,(R u40 Z1983 40),(R u40 Z1983 40)⟩,⟨Z3002,(R Z6872 u118 118),Z3002,Z3002⟩,Z3874⟩,⟨⟨Z990,Z5149,Z990,Z990⟩,⟨Z2259,Z6168,Z2259,Z2259⟩,⟨Z3177,(R (R Z7267 u82 82) u108 108),Z3177,Z3177⟩,Z4188⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4712,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1447,Z5587,Z1447,Z1447⟩,⟨(R u113 Z2538 113),(R Z6540 u98 98),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3432,(R Z7708 u94 94),Z3432,Z3432⟩⟩,⟨⟨(R u79 Z555 79),Z4878,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1822,Z5746,Z1822,Z1822⟩,⟨(R u63 Z2826 63),(R Z6758 u82 82),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3722⟩,⟨⟨(R u15 Z759 15),(R Z5015 u76 76),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u40 (R u38 Z2042 38) 40),Z5943,(R u40 (R u38 Z2042 38) 40),(R u40 (R u38 Z2042 38) 40)⟩,⟨(R u127 Z3050 127),(R (R Z7123 u94 94) u108 108),(R u127 Z3050 127),(R u127 Z3050 127)⟩,Z4006⟩,⟨⟨(R u88 Z1162 88),Z5183,(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2330,(R (R Z6216 u82 82) u108 108),Z2330,Z2330⟩,⟨(R (R Z3228 u94 94) u118 118),(R Z7304 u85 85),(R (R Z3228 u94 94) u118 118),(R (R Z3228 u94 94) u118 118)⟩,Z4362⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4450,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u88 Z1218 88),Z5190,(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨Z2344,(R (R Z6228 u82 82) u118 118),Z2344,Z2344⟩,⟨(R u63 Z3235 63),Z7328,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u70 (R u65 Z227 65) 70),Z4722,(R u70 (R u65 Z227 65) 70),(R u70 (R u65 Z227 65) 70)⟩,⟨Z1470,Z5605,Z1470,Z1470⟩,⟨(R u49 Z2543 49),(R (R Z6551 u98 98) u108 108),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3456,(R (R Z7730 u94 94) u118 118),Z3456,Z3456⟩⟩,⟨⟨Z579,Z4889,Z579,Z579⟩,⟨Z1827,Z5751,Z1827,Z1827⟩,⟨(R u127 Z2846 127),(R Z6763 u82 82),(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3732⟩,⟨⟨(R u15 Z764 15),(R Z5020 u76 76),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u40 Z2047 40),(R Z5962 u82 82),(R u40 Z2047 40),(R u40 Z2047 40)⟩,⟨(R u127 Z3062 127),Z7148,(R u127 Z3062 127),(R u127 Z3062 127)⟩,Z4030⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4530,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u90 Z1268 90),(R Z5264 u84 84),(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨(R u106 Z2380 106),(R (R Z6310 u85 85) u98 98),(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨(R u127 Z3256 127),(R Z7356 u98 98),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u79 Z340 79),(R Z4750 u76 76),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5651,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2621 113),Z6590,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3517,(R Z7849 u118 118),Z3517,Z3517⟩⟩,⟨⟨(R u79 Z648 79),(R Z4910 u76 76),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R (R Z1868 u98 98) u108 108),Z5783,(R (R Z1868 u98 98) u108 108),(R (R Z1868 u98 98) u108 108)⟩,⟨(R u49 Z2917 49),Z6815,(R u49 Z2917 49),(R u49 Z2917 49)⟩,Z3793⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z5053 u76 76),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u106 Z2168 106),Z6006,(R u106 Z2168 106),(R u106 Z2168 106)⟩,⟨Z3108,(R (R Z7199 u82 82) u85 85),Z3108,Z3108⟩,(R Z4100 u76 76)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4579,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1371,(R Z5300 u84 84),Z1371,Z1371⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6450 u94 94),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3292 127),(R (R Z7440 u85 85) u94 94),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4783 u84 84),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5697,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2670,(R Z6667 u118 118),Z2670,Z2670⟩,Z3595⟩,⟨⟨(R u70 Z708 70),(R (R Z4935 u76 76) u84 84),(R u70 Z708 70),(R u70 Z708 70)⟩,⟨(R u40 (R u38 Z1926 38) 40),Z5833,(R u40 (R u38 Z1926 38) 40),(R u40 (R u38 Z1926 38) 40)⟩,⟨Z2961,(R Z6840 u98 98),Z2961,Z2961⟩,Z3849⟩,⟨⟨(R Z967 u84 84),Z5132,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R Z2236 u108 108),(R Z6128 u94 94),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u63 Z3140 63),(R (R (R Z7246 u82 82) u94 94) u118 118),(R u63 Z3140 63),(R u63 Z3140 63)⟩,Z4152⟩⟩,⟨⟨⟨Z163,Z4686,Z163,Z163⟩,⟨Z1403,Z5469,Z1403,Z1403⟩,⟨(R u113 Z2527 113),(R (R Z6495 u94 94) u98 98),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3357,(R Z7662 u108 108),Z3357,Z3357⟩⟩,⟨⟨(R u106 Z492 106),Z4855,(R u106 Z492 106),(R u106 Z492 106)⟩,⟨Z1809,Z5728,Z1809,Z1809⟩,⟨(R u49 Z2707 49),(R Z6731 u82 82),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3641⟩,⟨⟨(R u79 Z746 79),(R Z4998 u76 76),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R Z2027 u104 104),Z5865,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u106 (R u90 Z3007 90) 106),(R Z6881 u118 118),(R u106 (R u90 Z3007 90) 106),(R u106 (R u90 Z3007 90) 106)⟩,Z3880⟩,⟨⟨Z1038,Z5156,Z1038,Z1038⟩,⟨(R Z2266 u42 42),(R Z6188 u82 82),(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨Z3199,(R (R Z7284 u82 82) u108 108),Z3199,Z3199⟩,(R Z4234 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4464,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u88 (R Z1233 u84 84) 88),(R Z5237 u84 84),(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨(R u38 Z2350 38),Z6244,(R u38 Z2350 38),(R u38 Z2350 38)⟩,⟨(R u63 Z3241 63),(R Z7338 u108 108),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u86 (R u70 Z285 70) 86),(R Z4733 u76 76),(R u86 (R u70 Z285 70) 86),(R u86 (R u70 Z285 70) 86)⟩,⟨(R Z1496 u94 94),Z5613,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u49 Z2547 49),(R Z6558 u98 98),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3463,(R (R Z7743 u98 98) u108 108),Z3463,Z3463⟩⟩,⟨⟨Z588,Z4893,Z588,Z588⟩,⟨(R u40 Z1831 40),Z5764,(R u40 Z1831 40),(R u40 Z1831 40)⟩,⟨(R u127 Z2852 127),(R Z6769 u98 98),(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3739⟩,⟨⟨(R u15 Z768 15),(R Z5033 u76 76),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z2083,Z5980,Z2083,Z2083⟩,⟨Z3074,(R Z7175 u82 82),Z3074,Z3074⟩,Z4046⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4542,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u90 Z1324 90),(R Z5269 u84 84),(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨(R u106 Z2387 106),Z6402,(R u106 Z2387 106),(R u106 Z2387 106)⟩,⟨(R u127 Z3261 127),(R Z7361 u98 98),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 Z346 79),Z4758,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5659,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2632 113),Z6600,(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3540⟩,⟨⟨(R u79 Z659 79),(R Z4917 u76 76),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u38 Z1873 38),Z5787,(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R u49 Z2927 49),(R Z6824 u108 108),(R u49 Z2927 49),(R u49 Z2927 49)⟩,Z3810⟩,⟨⟨(R (R Z886 u22 22) u26 26),(R Z5061 u84 84),(R (R Z886 u22 22) u26 26),(R (R Z886 u22 22) u26 26)⟩,⟨(R (R u106 (R Z2183 u98 98) 106) u108 108),(R Z6012 u108 108),(R (R u106 (R Z2183 u98 98) 106) u108 108),(R (R u106 (R Z2183 u98 98) 106) u108 108)⟩,⟨(R Z3118 u108 108),(R (R Z7227 u82 82) u94 94),(R Z3118 u108 108),(R Z3118 u108 108)⟩,(R Z4108 u76 76)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4588,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1381,(R Z5304 u84 84),Z1381,Z1381⟩,⟨(R (R Z2501 u104 104) u108 108),Z6460,(R (R Z2501 u104 104) u108 108),(R (R Z2501 u104 104) u108 108)⟩,⟨(R u127 Z3296 127),(R (R Z7633 u94 94) u98 98),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u65 Z446 65),Z4812,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R Z1736 u42 42),Z5704,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2681,(R Z6676 u108 108),Z2681,Z2681⟩,Z3613⟩,⟨⟨(R u15 Z726 15),(R Z4962 u76 76),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u38 Z1932 38),Z5853,(R u38 Z1932 38),(R u38 Z1932 38)⟩,⟨(R (R Z2989 u26 26) u42 42),(R Z6845 u98 98),(R (R Z2989 u26 26) u42 42),(R (R Z2989 u26 26) u42 42)⟩,Z3860⟩,⟨⟨Z974,Z5138,Z974,Z974⟩,⟨Z2241,Z6140,Z2241,Z2241⟩,⟨(R u127 Z3154 127),(R (R (R Z7252 u82 82) u98 98) u108 108),(R u127 Z3154 127),(R u127 Z3154 127)⟩,Z4170⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z4694,(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨Z1413,Z5495,Z1413,Z1413⟩,⟨(R u113 Z2531 113),(R Z6519 u94 94),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3394,(R Z7683 u118 118),Z3394,Z3394⟩⟩,⟨⟨Z512,Z4860,Z512,Z512⟩,⟨Z1814,Z5738,Z1814,Z1814⟩,⟨(R (R Z2750 u85 85) u118 118),(R (R Z6749 u82 82) u85 85),(R (R Z2750 u85 85) u118 118),(R (R Z2750 u85 85) u118 118)⟩,Z3649⟩,⟨⟨(R u79 Z750 79),(R Z5004 u76 76),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u40 (R u38 Z2032 38) 40),Z5871,(R u40 (R u38 Z2032 38) 40),(R u40 (R u38 Z2032 38) 40)⟩,⟨(R u63 Z3023 63),(R (R Z7043 u82 82) u98 98),(R u63 Z3023 63),(R u63 Z3023 63)⟩,Z3959⟩,⟨⟨Z1129,Z5169,Z1129,Z1129⟩,⟨Z2318,(R (R Z6195 u82 82) u98 98),Z2318,Z2318⟩,⟨Z3203,(R (R Z7290 u82 82) u118 118),Z3203,Z3203⟩,(R Z4250 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4474,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1256 u26 26),(R Z5246 u84 84),(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨(R u38 Z2357 38),Z6264,(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨(R u127 Z3248 127),Z7342,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u15 Z308 15),(R Z4740 u76 76),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1510,Z5627,Z1510,Z1510⟩,⟨(R u49 Z2551 49),(R (R Z6563 u98 98) u118 118),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3489,(R (R Z7760 u98 98) u108 108),Z3489,Z3489⟩⟩,⟨⟨Z618,Z4899,Z618,Z618⟩,⟨(R u40 Z1835 40),Z5775,(R u40 Z1835 40),(R u40 Z1835 40)⟩,⟨(R u40 Z2865 40),(R Z6777 u118 118),(R u40 Z2865 40),(R u40 Z2865 40)⟩,Z3759⟩,⟨⟨(R u79 Z792 79),(R Z5043 u76 76),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R Z2108 u42 42),(R Z5988 u94 94),(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨Z3088,(R Z7180 u82 82),Z3088,Z3088⟩,(R Z4072 u76 76)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4550,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R u90 (R Z1339 u82 82) 90) u94 94),(R Z5274 u84 84),(R (R u90 (R Z1339 u82 82) 90) u94 94),(R (R u90 (R Z1339 u82 82) 90) u94 94)⟩,⟨Z2401,(R Z6411 u98 98),Z2401,Z2401⟩,⟨(R u63 Z3267 63),Z7376,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R (R Z374 u6 6) u24 24),(R Z4772 u84 84),(R (R Z374 u6 6) u24 24),(R (R Z374 u6 6) u24 24)⟩,⟨Z1629,Z5666,Z1629,Z1629⟩,⟨(R u113 Z2636 113),Z6619,(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3557⟩,⟨⟨Z690,(R (R Z4924 u76 76) u84 84),Z690,Z690⟩,⟨Z1913,Z5825,Z1913,Z1913⟩,⟨(R u113 Z2943 113),(R (R Z6829 u94 94) u98 98),(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z3828⟩,⟨⟨Z917,(R Z5069 u84 84),Z917,Z917⟩,⟨(R u106 (R Z2187 u98 98) 106),(R Z6022 u118 118),(R u106 (R Z2187 u98 98) 106),(R u106 (R Z2187 u98 98) 106)⟩,⟨(R Z3122 u108 108),(R Z7235 u82 82),(R Z3122 u108 108),(R Z3122 u108 108)⟩,(R Z4114 u76 76)⟩⟩,⟨⟨⟨Z139,Z4638,Z139,Z139⟩,⟨Z1390,(R Z5308 u84 84),Z1390,Z1390⟩,⟨(R (R Z2505 u104 104) u108 108),(R Z6476 u108 108),(R (R Z2505 u104 104) u108 108),(R (R Z2505 u104 104) u108 108)⟩,⟨(R u127 Z3300 127),(R (R Z7641 u94 94) u118 118),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨(R u65 Z452 65),Z4836,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1788,Z5709,Z1788,Z1788⟩,⟨Z2690,(R (R Z6684 u108 108) u118 118),Z2690,Z2690⟩,Z3617⟩,⟨⟨(R u15 Z734 15),(R Z4983 u76 76),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u38 Z1941 38),Z5857,(R u38 Z1941 38),(R u38 Z1941 38)⟩,⟨(R u106 Z2994 106),Z6853,(R u106 Z2994 106),(R u106 Z2994 106)⟩,Z3864⟩,⟨⟨Z984,Z5145,Z984,Z984⟩,⟨Z2250,(R Z6162 u118 118),Z2250,Z2250⟩,⟨(R u127 Z3165 127),(R (R Z7256 u82 82) u98 98),(R u127 Z3165 127),(R u127 Z3165 127)⟩,Z4178⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),Z4706,(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨Z1427,Z5504,Z1427,Z1427⟩,⟨(R u113 Z2535 113),(R Z6535 u98 98),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3417,(R (R Z7694 u94 94) u98 98),Z3417,Z3417⟩⟩,⟨⟨(R u15 Z531 15),Z4866,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u40 Z1819 40),Z5742,(R u40 Z1819 40),(R u40 Z1819 40)⟩,⟨(R u63 Z2815 63),(R (R Z6754 u82 82) u98 98),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3704⟩,⟨⟨(R u79 Z754 79),(R Z5010 u76 76),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u40 Z2039 40),Z5907,(R u40 Z2039 40),(R u40 Z2039 40)⟩,⟨(R u63 Z3037 63),(R Z7108 u98 98),(R u63 Z3037 63),(R u63 Z3037 63)⟩,Z3990⟩,⟨⟨(R Z1153 u24 24),Z5179,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2327,(R Z6202 u82 82),Z2327,Z2327⟩,⟨(R (R Z3225 u94 94) u118 118),(R (R Z7297 u85 85) u98 98),(R (R Z3225 u94 94) u118 118),(R (R Z3225 u94 94) u118 118)⟩,Z4350⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4506,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u90 Z1262 90),(R Z5255 u84 84),(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨Z2364,Z6284,Z2364,Z2364⟩,⟨(R u127 Z3252 127),(R Z7349 u94 94),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u15 Z318 15),(R Z4746 u76 76),(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1553,Z5643,Z1553,Z1553⟩,⟨(R u49 Z2597 49),(R Z6568 u98 98),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3496,(R (R Z7768 u98 98) u118 118),Z3496,Z3496⟩⟩,⟨⟨(R u15 Z634 15),Z4903,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1854,Z5779,Z1854,Z1854⟩,⟨(R u88 Z2903 88),(R Z6789 u85 85),(R u88 Z2903 88),(R u88 Z2903 88)⟩,Z3765⟩,⟨⟨Z811,(R Z5047 u76 76),Z811,Z811⟩,⟨(R u106 Z2115 106),Z5994,(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨Z3096,(R Z7185 u82 82),Z3096,Z3096⟩,(R Z4081 u76 76)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4572,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1364,(R Z5288 u84 84),Z1364,Z1364⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6430 u108 108),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3271 63),(R Z7395 u118 118),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z406,(R Z4779 u84 84),Z406,Z406⟩,⟨(R u88 Z1650 88),Z5683,(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨Z2665,(R Z6654 u108 108),Z2665,Z2665⟩,Z3575⟩,⟨⟨(R Z696 u6 6),(R (R Z4931 u76 76) u84 84),(R Z696 u6 6),(R Z696 u6 6)⟩,⟨(R Z1920 u102 102),Z5829,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u113 Z2953 113),(R Z6835 u94 94),(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z3842⟩,⟨⟨Z961,Z5091,Z961,Z961⟩,⟨Z2212,(R Z6104 u82 82),Z2212,Z2212⟩,⟨(R u63 Z3126 63),(R (R Z7240 u82 82) u94 94),(R u63 Z3126 63),(R u63 Z3126 63)⟩,Z4138⟩⟩,⟨⟨⟨Z159,Z4678,Z159,Z159⟩,⟨Z1399,(R Z5312 u84 84),Z1399,Z1399⟩,⟨(R u49 Z2518 49),(R Z6487 u118 118),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3320,(R Z7649 u98 98),Z3320,Z3320⟩⟩,⟨⟨(R (R Z482 u26 26) u42 42),Z4848,(R (R Z482 u26 26) u42 42),(R (R Z482 u26 26) u42 42)⟩,⟨Z1798,Z5715,Z1798,Z1798⟩,⟨(R Z2697 u84 84),(R Z6703 u118 118),(R Z2697 u84 84),(R Z2697 u84 84)⟩,Z3632⟩,⟨⟨(R u79 Z742 79),(R Z4990 u76 76),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z2015,Z5861,Z2015,Z2015⟩,⟨(R u106 Z3003 106),(R Z6874 u108 108),(R u106 Z3003 106),(R u106 Z3003 106)⟩,Z3875⟩,⟨⟨(R Z992 u24 24),Z5152,(R Z992 u24 24),(R Z992 u24 24)⟩,⟨Z2260,(R Z6172 u82 82),Z2260,Z2260⟩,⟨Z3194,(R Z7268 u82 82),Z3194,Z3194⟩,(R Z4202 u84 84)⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4714,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1452,Z5588,Z1452,Z1452⟩,⟨(R u113 Z2539 113),(R Z6546 u98 98),(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3434,(R (R Z7710 u94 94) u118 118),Z3434,Z3434⟩⟩,⟨⟨(R u79 Z556 79),Z4879,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u40 Z1823 40),Z5747,(R u40 Z1823 40),(R u40 Z1823 40)⟩,⟨(R u127 Z2834 127),(R (R Z6759 u82 82) u108 108),(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3724⟩,⟨⟨(R u15 Z760 15),(R Z5016 u76 76),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u40 (R u38 Z2043 38) 40),(R Z5947 u118 118),(R u40 (R u38 Z2043 38) 40),(R u40 (R u38 Z2043 38) 40)⟩,⟨(R u127 Z3051 127),(R (R Z7126 u94 94) u118 118),(R u127 Z3051 127),(R u127 Z3051 127)⟩,Z4008⟩,⟨⟨(R Z1181 u85 85),Z5186,(R Z1181 u85 85),(R Z1181 u85 85)⟩,⟨Z2338,(R Z6218 u82 82),Z2338,Z2338⟩,⟨(R (R Z3229 u94 94) u118 118),(R (R Z7305 u85 85) u118 118),(R (R Z3229 u94 94) u118 118),(R (R Z3229 u94 94) u118 118)⟩,Z4366⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4454,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u88 (R u86 Z1222 86) 88),Z5191,(R u88 (R u86 Z1222 86) 88),(R u88 (R u86 Z1222 86) 88)⟩,⟨Z2345,(R Z6230 u82 82),Z2345,Z2345⟩,⟨(R u63 Z3237 63),(R Z7330 u118 118),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u65 Z238 65),Z4724,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1492,Z5606,Z1492,Z1492⟩,⟨(R u49 Z2544 49),(R (R Z6552 u98 98) u108 108),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3458,(R (R Z7736 u98 98) u108 108),Z3458,Z3458⟩⟩,⟨⟨Z580,Z4890,Z580,Z580⟩,⟨Z1828,Z5752,Z1828,Z1828⟩,⟨(R u127 Z2847 127),(R Z6764 u85 85),(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3733⟩,⟨⟨(R u15 Z765 15),(R Z5030 u76 76),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u40 Z2048 40),(R Z5964 u82 82),(R u40 Z2048 40),(R u40 Z2048 40)⟩,⟨(R u127 Z3063 127),(R Z7150 u118 118),(R u127 Z3063 127),(R u127 Z3063 127)⟩,Z4034⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4534,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1287,(R Z5265 u84 84),Z1287,Z1287⟩,⟨(R u106 Z2381 106),(R Z6314 u85 85),(R u106 Z2381 106),(R u106 Z2381 106)⟩,⟨(R u127 Z3257 127),(R (R Z7357 u98 98) u108 108),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z341 79),(R Z4751 u84 84),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5653,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2622 113),(R Z6594 u118 118),(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3521⟩,⟨⟨(R u79 Z656 79),(R Z4911 u76 76),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R (R Z1869 u104 104) u108 108),Z5784,(R (R Z1869 u104 104) u108 108),(R (R Z1869 u104 104) u108 108)⟩,⟨(R u49 Z2920 49),(R Z6816 u118 118),(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3794⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z5054 u76 76),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u106 Z2169 106),Z6008,(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨Z3110,(R (R Z7216 u82 82) u94 94),Z3110,Z3110⟩,(R Z4105 u76 76)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4580,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1375,(R Z5301 u84 84),Z1375,Z1375⟩,⟨Z2454,(R Z6454 u98 98),Z2454,Z2454⟩,⟨(R u127 Z3293 127),(R (R Z7450 u85 85) u98 98),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u65 Z437 65),Z4809,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5698,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2671,Z6670,Z2671,Z2671⟩,Z3598⟩,⟨⟨(R u70 Z712 70),(R (R Z4936 u76 76) u84 84),(R u70 Z712 70),(R u70 Z712 70)⟩,⟨(R u40 (R u38 Z1927 38) 40),Z5834,(R u40 (R u38 Z1927 38) 40),(R u40 (R u38 Z1927 38) 40)⟩,⟨Z2965,(R Z6842 u98 98),Z2965,Z2965⟩,Z3854⟩,⟨⟨Z969,Z5134,Z969,Z969⟩,⟨(R Z2237 u108 108),(R Z6130 u98 98),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u127 Z3151 127),(R (R Z7247 u82 82) u94 94),(R u127 Z3151 127),(R u127 Z3151 127)⟩,Z4158⟩⟩,⟨⟨⟨Z164,Z4688,Z164,Z164⟩,⟨Z1404,Z5470,Z1404,Z1404⟩,⟨(R u113 Z2528 113),(R (R Z6496 u94 94) u98 98),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3359,(R Z7665 u118 118),Z3359,Z3359⟩⟩,⟨⟨(R u106 (R u90 Z495 90) 106),Z4856,(R u106 (R u90 Z495 90) 106),(R u106 (R u90 Z495 90) 106)⟩,⟨Z1811,Z5729,Z1811,Z1811⟩,⟨(R u49 Z2719 49),(R Z6738 u98 98),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3642⟩,⟨⟨(R u79 Z747 79),(R Z5000 u76 76),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R Z2028 u104 104),Z5866,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u106 Z3008 106),Z6882,(R u106 Z3008 106),(R u106 Z3008 106)⟩,Z3881⟩,⟨⟨(R Z1045 u22 22),Z5166,(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨(R Z2268 u42 42),(R (R Z6190 u82 82) u94 94),(R Z2268 u42 42),(R Z2268 u42 42)⟩,⟨Z3200,(R (R (R Z7285 u82 82) u108 108) u118 118),Z3200,Z3200⟩,(R Z4238 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4466,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1235,(R Z5243 u84 84),Z1235,Z1235⟩,⟨Z2351,(R Z6254 u98 98),Z2351,Z2351⟩,⟨(R u63 Z3242 63),Z7339,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u86 (R u70 Z287 70) 86),(R (R Z4734 u76 76) u84 84),(R u86 (R u70 Z287 70) 86),(R u86 (R u70 Z287 70) 86)⟩,⟨(R (R Z1497 u85 85) u94 94),Z5614,(R (R Z1497 u85 85) u94 94),(R (R Z1497 u85 85) u94 94)⟩,⟨(R u49 Z2548 49),(R Z6559 u98 98),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3465,(R Z7745 u98 98),Z3465,Z3465⟩⟩,⟨⟨Z589,Z4894,Z589,Z589⟩,⟨Z1832,Z5765,Z1832,Z1832⟩,⟨Z2855,(R Z6774 u108 108),Z2855,Z2855⟩,Z3741⟩,⟨⟨(R u79 Z786 79),(R Z5034 u76 76),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R Z2104 u42 42),Z5982,(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨Z3083,(R Z7176 u82 82),Z3083,Z3083⟩,(R (R Z4054 u76 76) u84 84)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4544,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u90 Z1330 90),(R Z5271 u84 84),(R u90 Z1330 90),(R u90 Z1330 90)⟩,⟨Z2390,Z6404,Z2390,Z2390⟩,⟨(R u127 Z3263 127),Z7371,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z349,Z4760,Z349,Z349⟩,⟨Z1606,Z5660,Z1606,Z1606⟩,⟨(R u113 Z2633 113),(R Z6612 u108 108),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3542⟩,⟨⟨(R u79 Z660 79),(R Z4918 u76 76),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1886,Z5788,Z1886,Z1886⟩,⟨(R u49 Z2930 49),Z6826,(R u49 Z2930 49),(R u49 Z2930 49)⟩,Z3813⟩,⟨⟨(R Z887 u22 22),(R Z5062 u84 84),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨(R (R u106 (R Z2184 u98 98) 106) u108 108),Z6014,(R (R u106 (R Z2184 u98 98) 106) u108 108),(R (R u106 (R Z2184 u98 98) 106) u108 108)⟩,⟨Z3119,(R (R Z7228 u82 82) u98 98),Z3119,Z3119⟩,(R Z4110 u76 76)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4628,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1382,(R Z5305 u84 84),Z1382,Z1382⟩,⟨(R (R Z2502 u104 104) u108 108),Z6472,(R (R Z2502 u104 104) u108 108),(R (R Z2502 u104 104) u108 108)⟩,⟨(R u127 Z3297 127),(R Z7635 u94 94),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R u65 Z447 65),Z4827,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1765,Z5705,Z1765,Z1765⟩,⟨Z2684,(R Z6679 u108 108),Z2684,Z2684⟩,Z3614⟩,⟨⟨(R u15 Z727 15),(R Z4964 u76 76),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u40 (R u38 Z1935 38) 40),Z5854,(R u40 (R u38 Z1935 38) 40),(R u40 (R u38 Z1935 38) 40)⟩,⟨(R (R Z2990 u26 26) u42 42),(R (R Z6846 u98 98) u118 118),(R (R Z2990 u26 26) u42 42),(R (R Z2990 u26 26) u42 42)⟩,Z3861⟩,⟨⟨Z978,Z5140,Z978,Z978⟩,⟨Z2247,Z6148,Z2247,Z2247⟩,⟨(R u127 Z3162 127),(R (R Z7253 u82 82) u98 98),(R u127 Z3162 127),(R u127 Z3162 127)⟩,Z4172⟩⟩,⟨⟨⟨(R Z189 u76 76),Z4696,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1414,Z5497,Z1414,Z1414⟩,⟨(R u113 Z2532 113),(R Z6522 u94 94),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3395,(R (R Z7688 u94 94) u98 98),Z3395,Z3395⟩⟩,⟨⟨(R u15 Z517 15),Z4863,(R u15 Z517 15),(R u15 Z517 15)⟩,⟨Z1815,Z5739,Z1815,Z1815⟩,⟨(R u38 Z2767 38),(R Z6751 u82 82),(R u38 Z2767 38),(R u38 Z2767 38)⟩,Z3651⟩,⟨⟨(R u79 Z751 79),(R Z5006 u76 76),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u40 (R u38 Z2033 38) 40),Z5872,(R u40 (R u38 Z2033 38) 40),(R u40 (R u38 Z2033 38) 40)⟩,⟨(R u63 Z3024 63),(R Z7050 u82 82),(R u63 Z3024 63),(R u63 Z3024 63)⟩,(R Z3974 u76 76)⟩,⟨⟨Z1141,Z5170,Z1141,Z1141⟩,⟨Z2319,(R (R Z6196 u82 82) u98 98),Z2319,Z2319⟩,⟨Z3209,(R Z7291 u82 82),Z3209,Z3209⟩,Z4318⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4482,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1257 u26 26),(R Z5247 u84 84),(R Z1257 u26 26),(R Z1257 u26 26)⟩,⟨Z2358,Z6272,Z2358,Z2358⟩,⟨(R u127 Z3249 127),(R (R Z7343 u94 94) u98 98),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u15 Z314 15),(R Z4741 u76 76),(R u15 Z314 15),(R u15 Z314 15)⟩,⟨Z1516,Z5628,Z1516,Z1516⟩,⟨(R u113 Z2569 113),(R (R Z6564 u98 98) u118 118),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3491,(R (R (R Z7761 u98 98) u108 108) u118 118),Z3491,Z3491⟩⟩,⟨⟨(R u15 Z619 15),Z4900,(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R u40 Z1836 40),Z5776,(R u40 Z1836 40),(R u40 Z1836 40)⟩,⟨(R u40 Z2871 40),Z6778,(R u40 Z2871 40),(R u40 Z2871 40)⟩,Z3760⟩,⟨⟨(R u79 Z793 79),(R Z5044 u76 76),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R u106 Z2110 106),(R Z5990 u98 98),(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨Z3093,(R Z7182 u82 82),Z3093,Z3093⟩,(R Z4074 u76 76)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z4560,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R (R u90 (R Z1340 u82 82) 90) u94 94),(R Z5275 u84 84),(R (R u90 (R Z1340 u82 82) 90) u94 94),(R (R u90 (R Z1340 u82 82) 90) u94 94)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6412 u98 98),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3268 63),(R Z7389 u108 108),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u88 (R u70 Z382 70) 88),(R Z4773 u84 84),(R u88 (R u70 Z382 70) 88),(R u88 (R u70 Z382 70) 88)⟩,⟨(R Z1630 u24 24),Z5668,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨Z2647,Z6620,Z2647,Z2647⟩,Z3559⟩,⟨⟨(R Z693 u6 6),(R (R Z4926 u76 76) u84 84),(R Z693 u6 6),(R Z693 u6 6)⟩,⟨Z1917,Z5826,Z1917,Z1917⟩,⟨(R u113 Z2946 113),(R Z6830 u94 94),(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z3829⟩,⟨⟨Z922,(R Z5070 u84 84),Z922,Z922⟩,⟨(R (R u106 (R Z2188 u98 98) 106) u108 108),(R Z6024 u118 118),(R (R u106 (R Z2188 u98 98) 106) u108 108),(R (R u106 (R Z2188 u98 98) 106) u108 108)⟩,⟨(R Z3123 u108 108),(R (R Z7236 u82 82) u118 118),(R Z3123 u108 108),(R Z3123 u108 108)⟩,(R Z4116 u76 76)⟩⟩,⟨⟨⟨Z141,Z4644,Z141,Z141⟩,⟨Z1392,(R Z5309 u84 84),Z1392,Z1392⟩,⟨(R u49 Z2510 49),Z6482,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3316,(R Z7644 u98 98),Z3316,Z3316⟩⟩,⟨⟨Z455,Z4837,Z455,Z455⟩,⟨Z1789,Z5712,Z1789,Z1789⟩,⟨Z2694,(R Z6686 u108 108),Z2694,Z2694⟩,Z3618⟩,⟨⟨(R u15 Z735 15),(R Z4987 u76 76),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1977,Z5858,Z1977,Z1977⟩,⟨(R u106 Z2997 106),(R Z6858 u108 108),(R u106 Z2997 106),(R u106 Z2997 106)⟩,Z3866⟩,⟨⟨Z985,Z5146,Z985,Z985⟩,⟨Z2251,(R Z6163 u118 118),Z2251,Z2251⟩,⟨(R u127 Z3166 127),(R (R Z7260 u82 82) u108 108),(R u127 Z3166 127),(R u127 Z3166 127)⟩,Z4182⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u84 84),Z4708,(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨(R u90 Z1433 90),Z5506,(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨(R u113 Z2536 113),(R Z6536 u98 98),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3418,(R (R (R Z7695 u94 94) u98 98) u118 118),Z3418,Z3418⟩⟩,⟨⟨(R u79 Z550 79),Z4867,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1820,Z5743,Z1820,Z1820⟩,⟨(R u63 Z2820 63),(R Z6755 u82 82),(R u63 Z2820 63),(R u63 Z2820 63)⟩,Z3716⟩,⟨⟨(R u79 Z755 79),(R Z5011 u76 76),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u40 Z2040 40),(R Z5915 u98 98),(R u40 Z2040 40),(R u40 Z2040 40)⟩,⟨(R u127 Z3045 127),(R Z7116 u118 118),(R u127 Z3045 127),(R u127 Z3045 127)⟩,Z3998⟩,⟨⟨(R Z1154 u24 24),Z5180,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2328,(R Z6210 u82 82),Z2328,Z2328⟩,⟨(R Z3226 u94 94),(R Z7299 u85 85),(R Z3226 u94 94),(R Z3226 u94 94)⟩,Z4354⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4510,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u90 Z1264 90),(R Z5257 u84 84),(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨(R u38 Z2368 38),(R Z6286 u118 118),(R u38 Z2368 38),(R u38 Z2368 38)⟩,⟨(R u127 Z3253 127),(R Z7350 u94 94),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u15 Z320 15),(R Z4747 u76 76),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5647,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2598 49),Z6572,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3498,(R Z7788 u108 108),Z3498,Z3498⟩⟩,⟨⟨(R u79 Z645 79),(R (R Z4904 u76 76) u84 84),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R (R (R Z1865 u98 98) u104 104) u108 108),Z5780,(R (R (R Z1865 u98 98) u104 104) u108 108),(R (R (R Z1865 u98 98) u104 104) u108 108)⟩,⟨(R (R Z2906 u104 104) u118 118),(R Z6790 u85 85),(R (R Z2906 u104 104) u118 118),(R (R Z2906 u104 104) u118 118)⟩,Z3767⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z5049 u76 76),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u106 Z2116 106),Z5996,(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨Z3097,(R (R Z7186 u82 82) u118 118),Z3097,Z3097⟩,(R Z4084 u76 76)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4574,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1366,(R Z5289 u84 84),Z1366,Z1366⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6434,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u63 Z3273 63),Z7396,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4780 u84 84),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R Z1655 u94 94),Z5686,(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨Z2666,(R Z6656 u108 108),Z2666,Z2666⟩,Z3579⟩,⟨⟨(R Z697 u6 6),(R (R Z4932 u76 76) u84 84),(R Z697 u6 6),(R Z697 u6 6)⟩,⟨(R Z1922 u102 102),Z5830,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u113 Z2955 113),(R Z6836 u94 94),(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z3843⟩,⟨⟨(R Z964 u84 84),Z5127,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z2214,Z6118,Z2214,Z2214⟩,⟨(R u63 Z3127 63),(R (R (R Z7243 u82 82) u94 94) u108 108),(R u63 Z3127 63),(R u63 Z3127 63)⟩,Z4142⟩⟩,⟨⟨⟨Z160,Z4680,Z160,Z160⟩,⟨Z1400,Z5443,Z1400,Z1400⟩,⟨(R u49 Z2524 49),Z6490,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3324,(R (R Z7650 u98 98) u118 118),Z3324,Z3324⟩⟩,⟨⟨(R (R Z483 u26 26) u42 42),Z4849,(R (R Z483 u26 26) u42 42),(R (R Z483 u26 26) u42 42)⟩,⟨Z1799,Z5716,Z1799,Z1799⟩,⟨(R Z2698 u84 84),Z6706,(R Z2698 u84 84),(R Z2698 u84 84)⟩,Z3633⟩,⟨⟨(R u79 Z743 79),(R Z4991 u76 76),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z2016,Z5862,Z2016,Z2016⟩,⟨(R u90 Z3004 90),(R Z6875 u108 108),(R u90 Z3004 90),(R u90 Z3004 90)⟩,Z3877⟩,⟨⟨(R Z995 u24 24),Z5153,(R Z995 u24 24),(R Z995 u24 24)⟩,⟨Z2261,(R (R Z6174 u82 82) u85 85),Z2261,Z2261⟩,⟨Z3195,(R Z7269 u82 82),Z3195,Z3195⟩,(R Z4206 u84 84)⟩⟩,⟨⟨⟨(R Z218 u6 6),Z4716,(R Z218 u6 6),(R Z218 u6 6)⟩,⟨Z1455,Z5598,Z1455,Z1455⟩,⟨(R u113 Z2540 113),(R Z6547 u98 98),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3437,(R (R (R Z7725 u94 94) u108 108) u118 118),Z3437,Z3437⟩⟩,⟨⟨(R u79 Z557 79),Z4880,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u40 Z1824 40),Z5748,(R u40 Z1824 40),(R u40 Z1824 40)⟩,⟨(R u127 Z2837 127),(R Z6760 u82 82),(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3725⟩,⟨⟨(R u15 Z761 15),(R Z5017 u76 76),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u40 (R u38 Z2044 38) 40),Z5951,(R u40 (R u38 Z2044 38) 40),(R u40 (R u38 Z2044 38) 40)⟩,⟨(R u127 Z3056 127),(R Z7129 u98 98),(R u127 Z3056 127),(R u127 Z3056 127)⟩,Z4012⟩,⟨⟨(R u88 (R u86 Z1210 86) 88),Z5187,(R u88 (R u86 Z1210 86) 88),(R u88 (R u86 Z1210 86) 88)⟩,⟨Z2339,(R Z6222 u82 82),Z2339,Z2339⟩,⟨(R u63 Z3232 63),(R Z7321 u94 94),(R u63 Z3232 63),(R u63 Z3232 63)⟩,Z4422⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23535 ok23535)
