import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1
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
private def s38294 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3424553) (lf 8707745983091911983112) (lf 57349)) (node (lf 121506840682637) (lf 1008922877850550356) (lf 1062964968028782640) (lf 121506840682637)) (node (lf 12953559227) (lf 100067235512366) (lf 12953559227) (lf 12953559227)) (node (lf 123709890896033) (lf 1004403882979688484) (lf 123709890896033) (lf 123709890896033))) (node (node (lf 13745036271621) (lf 3195219) (lf 8707628896098669903892) (lf 13745036271621)) (node (lf 10773348921001831055364) (lf 138548129792016) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 1712327) (lf 138546787516468) (lf 1712327) (lf 1712327)) (node (lf 70926084186161) (lf 105015708942384) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 26939175854093) (lf 89619861667856) (lf 936838887815643172) (lf 26939175854093)) (node (lf 26941189349415) (lf 14362001432) (lf 26941189349415) (lf 26941189349415)) (node (lf 133605092909203) (lf 9298113889528636407886) (lf 133605092909203) (lf 133605092909203)) (node (lf 16846315739) (lf 990896933999181884) (lf 16846315739) (lf 16846315739))) (node (node (lf 5838675991) (lf 10939662376) (lf 936842186350526506) (lf 5838675991)) (node (lf 93089501971846011145191444) (lf 8265123215508996046876) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 189122443116568) (lf 860288693293219852) (lf 189122443116568) (lf 189122443116568)) (node (lf 8658067553) (lf 630578717843881992) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 1597575) (lf 3227955) (lf 6789140486433576091660) (lf 1597575)) (node (lf 188431) (lf 79172353589264) (lf 8707746006181656166450) (lf 188431)) (node (lf 1581247) (lf 138550143057966) (lf 1581247) (lf 1581247)) (node (lf 1990851) (lf 1004423674189283364) (lf 1990851) (lf 1990851))) (node (node (lf 5033287691) (lf 3342685) (lf 7674647256766074994708) (lf 5033287691)) (node (lf 819750800901554310) (lf 85769423388696) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 129207314768011) (lf 123157785346106) (lf 129207314768011) (lf 129207314768011)) (node (lf 16577896691) (lf 122609640030256) (lf 16577896691) (lf 16577896691))) (node (node (lf 114908697043081) (lf 107212852920344) (lf 8117396144929766834212) (lf 114908697043081)) (node (lf 35737416622121) (lf 85765396955164) (lf 35737416622121) (lf 35737416622121)) (node (lf 46734814781461) (lf 122606687084582) (lf 46734814781461) (lf 46734814781461)) (node (lf 114852675792889672121417788) (lf 945863680263340100) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 2214797321) (lf 138551552344116) (lf 8707773023381373927466) (lf 2214797321)) (node (lf 7010591510958326464662) (lf 113254932578344) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9224371956933029675162) (lf 860277698713649172) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3285391) (lf 8707529810309797806088) (lf 3285391) (lf 3285391)))) (node (node (node (lf 4630683653) (lf 3375425) (lf 8707664920497642422284) (lf 4630683653)) (node (lf 1826959) (lf 95667175669776) (lf 9002956965054864048184) (lf 1826959)) (node (lf 1153027620231151776) (lf 864793387331960884) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 7315742795) (lf 1004410480183771174) (lf 7315742795) (lf 7315742795))) (node (node (lf 9887580933094851559428) (lf 3309933) (lf 8707709960891962720276) (lf 9887580933094851559428)) (node (lf 1400875) (lf 864786790262095896) (lf 1400875) (lf 1400875)) (node (lf 131405532717199) (lf 9298113881832055013440) (lf 131405532717199) (lf 131405532717199)) (node (lf 13724904574675183108148) (lf 882803389875388466) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 10403094675) (lf 123158389325848) (lf 9002947946860493013028) (lf 10403094675)) (node (lf 92487031301390908245950482) (lf 954848888547082268) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 117112149942421) (lf 1004400582565707784) (lf 117112149942421) (lf 117112149942421)) (node (lf 139104664395965) (lf 1004418178912763974) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 12550627467) (lf 927843788759089210) (lf 891813885987192880) (lf 12550627467)) (node (lf 11511056563710617616408) (lf 927847081589604392) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 105181121531399715726983196) (lf 846758100181942292) (lf 105181121531399715726983196) (lf 105181121531399715726983196)) (node (lf 3408145) (lf 8707610875103090622472) (lf 3408145) (lf 3408145)))) (node (node (node (lf 4764803079) (lf 3260743) (lf 6567779561946705330196) (lf 4764803079)) (node (lf 12953329809) (lf 100065222246416) (lf 8707854102468317904964) (lf 12953329809)) (node (lf 14295801989) (lf 15033172020) (lf 14295801989) (lf 14295801989)) (node (lf 1639371844329750628) (lf 1004406082405629994) (lf 1639371844329750628) (lf 1639371844329750628))) (node (node (lf 3154255887) (lf 3187075) (lf 9003074038853966594068) (lf 3154255887)) (node (lf 11476967565) (lf 954863182198259736) (lf 11476967565) (lf 11476967565)) (node (lf 123709085573265) (lf 123159530176596) (lf 123709085573265) (lf 123709085573265)) (node (lf 2023669) (lf 1004413779926663224) (lf 2023669) (lf 2023669))) (node (node (lf 46732801187861) (lf 981874339434151964) (lf 6936804525309719674918) (lf 46732801187861)) (node (lf 33538661834789) (lf 8265006121918684200988) (lf 33538661834789) (lf 33538661834789)) (node (lf 5839052823) (lf 1062924286098661384) (lf 5839052823) (lf 5839052823)) (node (lf 2105595) (lf 1004423677142073424) (lf 2105595) (lf 2105595))) (node (node (lf 51131384569869) (lf 14631329882) (lf 945863679390810160) (lf 51131384569869)) (node (lf 9224227824150620029082) (lf 1008922871206674472) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1135030266232520860) (lf 1004423673115541524) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 3522845) (lf 6789203534629336137736) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 90119) (lf 3244331) (lf 8707800026287440527368) (lf 90119)) (node (lf 121508719730829) (lf 1008926174237950042) (lf 1099008059235991600) (lf 121508719730829)) (node (lf 16980091067) (lf 105564793733166) (lf 16980091067) (lf 16980091067)) (node (lf 9445746397716005126304) (lf 882795693293994020) (lf 9445746397716005126304) (lf 9445746397716005126304))) (node (node (lf 9740061023700435124228) (lf 3178841) (lf 846758097833033748) (lf 9740061023700435124228)) (node (lf 1368103) (lf 963849492611383312) (lf 1368103) (lf 1368103)) (node (lf 14027366537) (lf 9298023804341949300790) (lf 14027366537) (lf 14027366537)) (node (lf 13577312605488510795824) (lf 103360468844592) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 26939175837705) (lf 864780748316999696) (lf 1098968476816900132) (lf 26939175837705)) (node (lf 91277957943850287122169894) (lf 16912449560) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 8929188018558074372242) (lf 8265123242996786741326) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16846119099) (lf 1098983325056270396) (lf 16846119099) (lf 16846119099))) (node (node (lf 14429642899) (lf 107214597963828) (lf 6936777505910978658346) (lf 14429642899)) (node (lf 31339772796967) (lf 95661001654312) (lf 31339772796967) (lf 31339772796967)) (node (lf 51133398212635) (lf 882810539720867852) (lf 51133398212635) (lf 51133398212635)) (node (lf 8657838145) (lf 7231754255613330292744) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 1335443) (lf 3506487) (lf 747674507178983436) (lf 1335443)) (node (lf 1319063) (lf 7822122127965194256400) (lf 8707800049377184710706) (lf 1319063)) (node (lf 1581121) (lf 954858786031042606) (lf 1581121) (lf 1581121)) (node (lf 7315693637) (lf 1098983323445657636) (lf 7315693637) (lf 7315693637))) (node (node (lf 10403029131) (lf 3440993) (lf 6936804515414115024916) (lf 10403029131)) (node (lf 26940786663461) (lf 100059182333976) (lf 26940786663461) (lf 26940786663461)) (node (lf 1053962173196812426) (lf 113262583201856) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16577880275) (lf 129749620351024) (lf 16577880275) (lf 16577880275))) (node (node (lf 936828446616682632) (lf 107214597963800) (lf 7674692301558441803812) (lf 936828446616682632)) (node (lf 62126769446959) (lf 85769423487004) (lf 62126769446959) (lf 62126769446959)) (node (lf 6241820693) (lf 630578720997998600) (lf 6241820693) (lf 6241820693)) (node (lf 139105067245757) (lf 1004423676336767044) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 1946378259) (lf 13087719478) (lf 9003074050948594499626) (lf 1946378259)) (node (lf 9076653868811560468630) (lf 7516618792) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 53332555817045) (lf 860280997248581652) (lf 53332555817045) (lf 53332555817045)) (node (lf 3178761) (lf 6567779555349635563528) (lf 3178761) (lf 3178761)))) (node (node (node (lf 11074084997) (lf 3506497) (lf 7674692288364302270476) (lf 11074084997)) (node (lf 2214830097) (lf 8264925050528321617936) (lf 8117450201319434911804) (lf 2214830097)) (node (lf 614467) (lf 102262098051124) (lf 614467) (lf 614467)) (node (lf 16846266603) (lf 1004418176765280294) (lf 16846266603) (lf 16846266603))) (node (node (lf 1206980094371930116) (lf 3408241) (lf 8117450179329202356244) (lf 1206980094371930116)) (node (lf 10994736881380318601250) (lf 100059182432280) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 8781650092566125265038) (lf 8265123235300205346880) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16443662549) (lf 936846585403932722) (lf 16443662549) (lf 16443662549))) (node (node (lf 14161207443) (lf 89620666974236) (lf 801731996492890150) (lf 14161207443)) (node (lf 133603213631667) (lf 1134992876326256668) (lf 133603213631667) (lf 133603213631667)) (node (lf 134705007206549) (lf 882810539452432392) (lf 134705007206549) (lf 134705007206549)) (node (lf 9445872513900345000124) (lf 1098987168514957382) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 1286173) (lf 12886237248) (lf 990893079265738800) (lf 1286173)) (node (lf 33539064487979) (lf 105560632983592) (lf 33539064487979) (lf 33539064487979)) (node (lf 139103322218715) (lf 1004410478975811604) (lf 139103322218715) (lf 139103322218715)) (node (lf 3522833) (lf 8707628889501600137224) (lf 3522833) (lf 3522833)))) (node (node (node (lf 10134560903) (lf 3195211) (lf 7305649324896429572116) (lf 10134560903)) (node (lf 1335331) (lf 105562780467216) (lf 8117513262709334491216) (lf 1335331)) (node (lf 12027736550504854511682) (lf 963883575726948404) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 1957999) (lf 1004413778987139114) (lf 1957999) (lf 1957999))) (node (node (lf 9731956875) (lf 3416479) (lf 7674593222366639472676) (lf 9731956875)) (node (lf 15906201741) (lf 864793387331960856) (lf 15906201741) (lf 15906201741)) (node (lf 102158438020456222141603906) (lf 123159664394326) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 17248985273) (lf 1062954527768805432) (lf 17248985273) (lf 17248985273))) (node (node (lf 83418980840616371454885892) (lf 1135014318951071772) (lf 8707709970787567370278) (lf 83418980840616371454885892)) (node (lf 64324987412517) (lf 116558702215196) (lf 64324987412517) (lf 64324987412517)) (node (lf 1108007568553951430) (lf 666609717040283660) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 2105535) (lf 1062964968028889170) (lf 2105535) (lf 2105535))) (node (node (lf 85837127663780156267462668) (lf 1597552) (lf 936857579513495600) (lf 85837127663780156267462668)) (node (lf 35738222026805) (lf 1135024762163740712) (lf 35738222026805) (lf 35738222026805)) (node (lf 794719) (lf 1098983322371915796) (lf 794719) (lf 794719)) (node (lf 3473695) (lf 8707664918298619166728) (lf 3473695) (lf 3473695))))) (node (node (node (node (lf 1106053) (lf 3359023) (lf 9003074032256896827400) (lf 1106053)) (node (lf 8117414157133615939724) (lf 79167521751056) (lf 8117396152626348228658) (lf 8117414157133615939724)) (node (lf 139101174472861) (lf 864786793483468846) (lf 139101174472861) (lf 139101174472861)) (node (lf 942181) (lf 1004413778584485924) (lf 942181) (lf 942181))) (node (node (lf 9731907717) (lf 3359067) (lf 945837291111579668) (lf 9731907717)) (node (lf 30239724199943) (lf 9298167898639304491024) (lf 30239724199943) (lf 30239724199943)) (node (lf 1663051) (lf 138550679928886) (lf 1663051) (lf 1663051)) (node (lf 1990771) (lf 122608700391472) (lf 1990771) (lf 1990771))) (node (node (lf 82208726765350394861289480) (lf 954852740864573456) (lf 7305712384087305895972) (lf 82208726765350394861289480)) (node (lf 131403384971431) (lf 1008919572671741976) (lf 131403384971431) (lf 131403384971431)) (node (lf 6241820755) (lf 1008922872280514644) (lf 6241820755) (lf 6241820755)) (node (lf 68727732019293) (lf 1004411581708681284) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 963870385950048390) (lf 1335348) (lf 7453331375972059414570) (lf 963870385950048390)) (node (lf 93696104730989123407855638) (lf 11677319208) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 121510733439179) (lf 945832893937762316) (lf 121510733439179) (lf 121510733439179)) (node (lf 2105569) (lf 6051198663690790535176) (lf 2105569) (lf 2105569)))) (node (node (node (lf 872488965) (lf 3391803) (lf 846753699786522636) (lf 872488965)) (node (lf 1269911) (lf 79168327188496) (lf 9003074055346641010738) (lf 1269911)) (node (lf 96718788228421268288241696) (lf 1135002771931398190) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 6778560549) (lf 105014500917286) (lf 6778560549) (lf 6778560549))) (node (node (lf 13624270987) (lf 3539297) (lf 8707691946493453205524) (lf 13624270987)) (node (lf 26940786663433) (lf 113254932480024) (lf 26940786663433) (lf 26940786663433)) (node (lf 100949364644900102929465358) (lf 123158187999296) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16309182643) (lf 134153237332016) (lf 16309182643) (lf 16309182643))) (node (node (lf 1204243) (lf 1335320) (lf 7674728330355460833316) (lf 1204243)) (node (lf 62125695639569) (lf 7084333436405832597532) (lf 62125695639569) (lf 62125695639569)) (node (lf 64327672045637) (lf 860277697908342792) (lf 64327672045637) (lf 64327672045637)) (node (lf 141304224719085) (lf 1098986074036666436) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 3959644171) (lf 963877534855512118) (lf 891810587452260400) (lf 3959644171)) (node (lf 31339772813337) (lf 927841584031383592) (lf 31339772813337) (lf 31339772813337)) (node (lf 51133398294557) (lf 122605479002132) (lf 51133398294557) (lf 51133398294557)) (node (lf 3293449) (lf 8117306057544056471560) (lf 3293449) (lf 3293449)))) (node (node (node (lf 13221601413) (lf 3195205) (lf 8707745985290935238668) (lf 13221601413)) (node (lf 4362346521) (lf 864770297587728400) (lf 9003002003250161090620) (lf 4362346521)) (node (lf 1663171) (lf 963875879145439284) (lf 1663171) (lf 1663171)) (node (lf 16040943787) (lf 1099000915765919782) (lf 16040943787) (lf 16040943787))) (node (node (lf 86321394720901) (lf 3539313) (lf 9002920916466635718676) (lf 86321394720901)) (node (lf 11745452171) (lf 113254932578328) (lf 11745452171) (lf 11745452171)) (node (lf 53331750412305) (lf 116562057658446) (lf 53331750412305) (lf 53331750412305)) (node (lf 2023543) (lf 1062972119552196658) (lf 2023543) (lf 2023543))) (node (node (lf 7748434236364146507923) (lf 878301993364799516) (lf 909818389160394790) (lf 7748434236364146507923)) (node (lf 1089973376620322978) (lf 102265050841116) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 1098999269653364884) (lf 1004411577682149384) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 1056891) (lf 1004418179181199434) (lf 1056891) (lf 1056891))) (node (node (lf 51129237069837) (lf 1008911880586788928) (lf 909830483788398640) (lf 51129237069837)) (node (lf 94905178124558541550600218) (lf 14362001448) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 139103053766813) (lf 1004413777510744084) (lf 139103053766813) (lf 139103053766813)) (node (lf 3293461) (lf 846751500763267080) (lf 3293461) (lf 3293461)))) (node (node (node (lf 13355835527) (lf 3359055) (lf 9002749779680795328532) (lf 13355835527)) (node (lf 417827) (lf 864770300809052176) (lf 417827) (lf 417827)) (node (lf 98531217821735768159698950) (lf 981901273039798324) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7584210991) (lf 1004423674591936554) (lf 7584210991) (lf 7584210991))) (node (node (lf 11745222795) (lf 3383707) (lf 7453250307880231714852) (lf 11745222795)) (node (lf 15906349197) (lf 927847081589604376) (lf 15906349197) (lf 15906349197)) (node (lf 102158438020456222074355730) (lf 14630649946) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 2056315) (lf 882810542942093372) (lf 2056315) (lf 2056315))) (node (node (lf 85771907383428) (lf 102265520603176) (lf 8707800042780114944038) (lf 85771907383428)) (node (lf 64325524332597) (lf 10469900316) (lf 64325524332597) (lf 64325524332597)) (node (lf 9076798001593970114710) (lf 1004392886252634124) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2056383) (lf 1062970465587028060) (lf 2056383) (lf 2056383))) (node (node (lf 121506572230805) (lf 1008919577168183374) (lf 990902974870536240) (lf 121506572230805)) (node (lf 68723570860085) (lf 837765192095268910) (lf 68723570860085) (lf 68723570860085)) (node (lf 1843423) (lf 860280998322323492) (lf 1843423) (lf 1843423)) (node (lf 3195173) (lf 7674674271766769500168) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 1597573) (lf 3211569) (lf 7674512144379207122956) (lf 1597573)) (node (lf 270351) (lf 864770297587499024) (lf 7674692309255023198258) (lf 270351)) (node (lf 532543) (lf 117659421818926) (lf 532543) (lf 532543)) (node (lf 106994141370981130044981282) (lf 945860936114782244) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 1812045835) (lf 3178845) (lf 6789203541226405904404) (lf 1812045835)) (node (lf 88859811120685952419553314) (lf 837755296490422296) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 12175328519691862294538) (lf 8265006138411358617658) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 7986896979) (lf 114354578513968) (lf 7986896979) (lf 7986896979))) (node (node (lf 82209907429036952849055752) (lf 1008895936393117712) (lf 6936804524210208047140) (lf 82209907429036952849055752)) (node (lf 1071961176664260774) (lf 117655261069336) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 51132995625029) (lf 1008923971792142422) (lf 51132995625029) (lf 51132995625029)) (node (lf 68727329235005) (lf 936856487451033668) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 31338296188949) (lf 119857706909748) (lf 7453376411968333201450) (lf 31338296188949)) (node (lf 101717107859607) (lf 100059182432296) (lf 101717107859607) (lf 101717107859607)) (node (lf 138003407855819) (lf 1062926485121916940) (lf 138003407855819) (lf 138003407855819)) (node (lf 3187075) (lf 6789068426640514777096) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1409392645) (lf 3522875) (lf 1062926485121531916) (lf 1409392645)) (node (lf 1237135) (lf 79172353720336) (lf 7674728341350577111096) (lf 1237135)) (node (lf 141300197728441) (lf 954863182198259764) (lf 141300197728441) (lf 141300197728441)) (node (lf 7986798631) (lf 860288695038050342) (lf 7986798631) (lf 7986798631))) (node (node (lf 7453250302387237781643) (lf 3178861) (lf 7453331363877431509012) (lf 7453250302387237781643)) (node (lf 31338833158153) (lf 7516520472) (lf 31338833158153) (lf 31338833158153)) (node (lf 131405666967755) (lf 9298086860234290741312) (lf 131405666967755) (lf 131405666967755)) (node (lf 68727329169461) (lf 1004403883919212594) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 5570207763) (lf 116561319460888) (lf 9002893903664964468772) (lf 5570207763)) (node (lf 32439284441139) (lf 819740897712701468) (lf 32439284441139) (lf 32439284441139)) (node (lf 121510330785989) (lf 74771018940424) (lf 121510330785989) (lf 121510330785989)) (node (lf 141304224653501) (lf 1004413780866187334) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 12550643867) (lf 1135014320695902262) (lf 1062947375842476080) (lf 12550643867)) (node (lf 35737953542185) (lf 864793387331960872) (lf 35737953542185) (lf 35737953542185)) (node (lf 68725987057693) (lf 828743701672427540) (lf 68725987057693) (lf 68725987057693)) (node (lf 3244301) (lf 6789149491433807593480) (lf 3244301) (lf 3244301)))) (node (node (node (lf 7231862348606289805445) (lf 3342661) (lf 9003001976861882023948) (lf 7231862348606289805445)) (node (lf 6510092321) (lf 1008885487811067920) (lf 9002947964452679057476) (lf 6510092321)) (node (lf 1459212463387459588) (lf 13825065012) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 1941613) (lf 1004400584847409194) (lf 1941613) (lf 1941613))) (node (node (lf 702640716170477700) (lf 3309941) (lf 8707809040083765051412) (lf 702640716170477700)) (node (lf 15771984011) (lf 7516618776) (lf 15771984011) (lf 15771984011)) (node (lf 1513262256791076880) (lf 13825343566) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 2023607) (lf 1004406083345154104) (lf 2023607) (lf 2023607))) (node (node (lf 29139004497941) (lf 13087506460) (lf 1062940778772693030) (lf 29139004497941)) (node (lf 33538930286643) (lf 105563585773596) (lf 33538930286643) (lf 33538930286643)) (node (lf 1761367) (lf 945830694914506760) (lf 1761367) (lf 1761367)) (node (lf 1007711) (lf 1099000918181838922) (lf 1007711) (lf 1007711))) (node (node (lf 51129505521677) (lf 14228414548) (lf 1098981670956531760) (lf 51129505521677)) (node (lf 138001394393259) (lf 16912449576) (lf 138001394393259) (lf 138001394393259)) (node (lf 139103053717661) (lf 945837291984273428) (lf 139103053717661) (lf 139103053717661)) (node (lf 3391773) (lf 945830694041813000) (lf 3391773) (lf 3391773)))) (node (node (node (lf 7305658333200028598407) (lf 3211601) (lf 9002758786880050085908) (lf 7305658333200028598407)) (node (lf 1466531) (lf 117657408552976) (lf 1466531) (lf 1466531)) (node (lf 963883583311200390) (lf 1008923970718318644) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 16040714415) (lf 1099000916034355242) (lf 16040714415) (lf 16040714415))) (node (node (lf 13892968591) (lf 113260637044803) (lf 846766893926055972) (lf 13892968591)) (node (lf 129754989936780) (lf 105560632983576) (lf 129754989936780) (lf 129754989936780)) (node (lf 133605361361107) (lf 16912449648) (lf 133605361361107) (lf 133605361361107)) (node (lf 16980599027) (lf 1004413780195098684) (lf 16980599027) (lf 16980599027))) (node (node (lf 954848892909928580) (lf 548904) (lf 828755793683021866) (lf 954848892909928580)) (node (lf 33538661720085) (lf 8265096193911231774748) (lf 33538661720085) (lf 33538661720085)) (node (lf 6510256153) (lf 76972189679628) (lf 6510256153) (lf 6510256153)) (node (lf 1958111) (lf 1099008059235991647) (lf 1958111) (lf 1958111))) (node (node (lf 88521223348365) (lf 1135020366734786638) (lf 990906273405468720) (lf 88521223348365)) (node (lf 68723839311901) (lf 1008901980485484590) (lf 68723839311901) (lf 68723839311901)) (node (lf 1843297) (lf 860285396368900132) (lf 1843297) (lf 1843297)) (node (lf 3326245) (lf 8117414143935113560072) (lf 3326245) (lf 3326245)))))) (node (node (node (node (node (lf 90117) (lf 3506473) (lf 9002893888271801679880) (lf 90117)) (node (lf 103914386137229) (lf 1008923975214694486) (lf 1098993765584617520) (lf 103914386137229)) (node (lf 106115557187741) (lf 7822239238048180518958) (lf 106115557187741) (lf 106115557187741)) (node (lf 1153045214564942032) (lf 860290893927120932) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 22541666230281) (lf 3277139) (lf 9002776801278559600660) (lf 22541666230281)) (node (lf 88255274414891845003001860) (lf 7896161305839299887120) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 14027382921) (lf 105565330604086) (lf 14027382921) (lf 14027382921)) (node (lf 62129722499121) (lf 122607894986800) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 44531361898509) (lf 89619861766160) (lf 945846087204601892) (lf 44531361898509)) (node (lf 26941189349391) (lf 14630469656) (lf 26941189349391) (lf 26941189349391)) (node (lf 133605361344659) (lf 8043744299713359953998) (lf 133605361344659) (lf 133605361344659)) (node (lf 16846315707) (lf 990895278490615868) (lf 16846315707) (lf 16846315707))) (node (node (lf 5838659591) (lf 138549404860456) (lf 990885382684278826) (lf 5838659591)) (node (lf 93091568025196665124454420) (lf 9298140883638609985564) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 1794139) (lf 1004403881369075724) (lf 1794139) (lf 1794139)) (node (lf 8658067521) (lf 6567671468958578475016) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 1204363) (lf 3309875) (lf 6936714439023520940044) (lf 1204363)) (node (lf 778255) (lf 702640710196887568) (lf 9002893911361545863218) (lf 778255)) (node (lf 1564859) (lf 9298086850338686091310) (lf 1564859) (lf 1564859)) (node (lf 1990819) (lf 1062954526426628132) (lf 1990819) (lf 1990819))) (node (node (lf 2885902347) (lf 3318163) (lf 7748434233061047418900) (lf 2885902347)) (node (lf 100067236438178) (lf 1134992876326060056) (lf 100067236438178) (lf 100067236438178)) (node (lf 1053962173398212802) (lf 12483166266) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 16846332147) (lf 120959097602096) (lf 16846332147) (lf 16846332147))) (node (node (lf 114909770817677) (lf 10939072536) (lf 8707691955289546227748) (lf 114909770817677)) (node (lf 26941189333009) (lf 864776894657396764) (lf 26941189333009) (lf 26941189333009)) (node (lf 64327135158293) (lf 122607492390962) (lf 64327135158293) (lf 64327135158293)) (node (lf 114852565098911132447113276) (lf 1004418178778546244) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 3825410057) (lf 878304194132918326) (lf 9002920928561263624234) (lf 3825410057)) (node (lf 9076653869361651925158) (lf 116553870114856) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 9224371956933029609626) (lf 1004392886789505044) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3293443) (lf 9002677715489687502856) (lf 3293443) (lf 3293443)))) (node (node (node (lf 4630814725) (lf 3408193) (lf 9002812825677532119052) (lf 4630814725)) (node (lf 8191210140627507527822) (lf 7600842263873569800208) (lf 9003002001051137835064) (lf 8191210140627507527822)) (node (lf 1153027620231119008) (lf 12482723892) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 7315742763) (lf 1004411579695415334) (lf 7315742763) (lf 7315742763))) (node (node (lf 1206973497100812292) (lf 3342701) (lf 9002857866071852417044) (lf 1206973497100812292)) (node (lf 32438747488267) (lf 11677319192) (lf 32438747488267) (lf 32438747488267)) (node (lf 8781650092566125297862) (lf 8265105220901695832128) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 112434676543674628493180980) (lf 1004410480989077554) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 12013707411) (lf 10939662360) (lf 9003001990056021557284) (lf 12013707411)) (node (lf 92487031319405306755432466) (lf 963856087936040988) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 134704470319253) (lf 860288693024784392) (lf 134704470319253) (lf 134704470319253)) (node (lf 139104127525053) (lf 990900776048754758) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 14698111115) (lf 1008908582051905594) (lf 909828284765110320) (lf 14698111115)) (node (lf 12953526455) (lf 954868679756480552) (lf 12953526455) (lf 12953526455)) (node (lf 12839492372788973043740) (lf 1004406080929234964) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 3440913) (lf 9002758780282980319240) (lf 3440913) (lf 3440913)))) (node (node (node (lf 4764852231) (lf 3293511) (lf 6789140490831622602772) (lf 4764852231)) (node (lf 15100813457) (lf 819734304535265296) (lf 9003002007648207601732) (lf 15100813457)) (node (lf 116561454579844) (lf 917556) (lf 116561454579844) (lf 116561454579844)) (node (lf 1639378441399517284) (lf 882810541734133802) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 5301739535) (lf 3219847) (lf 747687701318516772) (lf 5301739535)) (node (lf 15906201765) (lf 963870381587218456) (lf 15906201765) (lf 15906201765)) (node (lf 15101206673) (lf 14227996756) (lf 15101206673) (lf 15101206673)) (node (lf 16577896633) (lf 1004417078461595704) (lf 16577896633) (lf 16577896633))) (node (node (lf 83418980732527781374738436) (lf 1008895937198424092) (lf 7231952430489609371686) (lf 83418980732527781374738436)) (node (lf 33538661834773) (lf 864776897878818844) (lf 33538661834773) (lf 33538661834773)) (node (lf 65426780905495) (lf 1098953083654496264) (lf 65426780905495) (lf 65426780905495)) (node (lf 2105591) (lf 1062963868517261392) (lf 2105591) (lf 2105591))) (node (node (lf 85835946946058649289785356) (lf 15033720928) (lf 990899676335603760) (lf 85835946946058649289785356)) (node (lf 9224227824150619963546) (lf 116555749425192) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1135028616763703452) (lf 1062954525352886292) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 3359007) (lf 6936777487219280986120) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 155655) (lf 3260715) (lf 9002947931467330224136) (lf 155655)) (node (lf 6936696433977169445004) (lf 123156241973344) (lf 6936804531906789441586) (lf 6936696433977169445004)) (node (lf 139100906021021) (lf 7822284274044454305838) (lf 139100906021021) (lf 139100906021021)) (node (lf 1153045214564843680) (lf 1004410480049553444) (lf 1153045214564843680) (lf 1153045214564843680))) (node (node (lf 9740061028098481635332) (lf 3211609) (lf 882786895388868628) (lf 9740061028098481635332)) (node (lf 30239724216359) (lf 9298122862643030704144) (lf 30239724216359) (lf 30239724216359)) (node (lf 1613961) (lf 116560447045686) (lf 1613961) (lf 1613961)) (node (lf 111225898279995991998988336) (lf 122608163455024) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 44531361882121) (lf 10939924496) (lf 6789203550022498926628) (lf 44531361882121)) (node (lf 91277957943850287122169870) (lf 954876376337989656) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 8929206032956583854226) (lf 8265105231896812109908) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 9298289549712696230074) (lf 1099000917242314812) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 12282159239) (lf 102265520603188) (lf 8707664936990316838954) (lf 12282159239)) (node (lf 30239992635415) (lf 819750793317302312) (lf 30239992635415) (lf 30239992635415)) (node (lf 104576584825608357357961290) (lf 882782499154460684) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 2105597) (lf 8117197971152999383048) (lf 2105597) (lf 2105597)))) (node (node (node (lf 1597587) (lf 3522871) (lf 8707610877302113878028) (lf 1597587)) (node (lf 1319055) (lf 8264843985735028801552) (lf 9002947954557074407474) (lf 1319055)) (node (lf 35738222010417) (lf 8265105211006091182126) (lf 35738222010417) (lf 35738222010417)) (node (lf 7315693605) (lf 1098968476817285156) (lf 7315693605) (lf 7315693605))) (node (node (lf 11476770955) (lf 3473761) (lf 7231952420594004721684) (lf 11476770955)) (node (lf 31338833174565) (lf 102258474024984) (lf 31338833174565) (lf 31338833174565)) (node (lf 8634058124478159274122) (lf 116561118134336) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16577880243) (lf 129755190755376) (lf 16577880243) (lf 16577880243))) (node (node (lf 936836693155233932) (lf 107214866432024) (lf 8117414159328276348964) (lf 936836693155233932)) (node (lf 62125695688721) (lf 1134992876326158364) (lf 62125695688721) (lf 62125695688721)) (node (lf 7852433477) (lf 1004379691844468744) (lf 7852433477) (lf 7852433477)) (node (lf 139105067180253) (lf 1062957277017636932) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 3959660571) (lf 927841589735833654) (lf 828760191729549360) (lf 3959660571)) (node (lf 1515577) (lf 138546787024936) (lf 1515577) (lf 1515577)) (node (lf 68725987057755) (lf 1004396185324437524) (lf 68725987057755) (lf 68725987057755)) (node (lf 3211529) (lf 6789140484234552836104) (lf 3211529) (lf 3211529)))) (node (node (node (lf 13221568645) (lf 3522881) (lf 8707709956493916209164) (lf 13221568645)) (node (lf 4362346525) (lf 783705507516235792) (lf 8707746011679214305340) (lf 4362346525)) (node (lf 680003) (lf 1135009369000722484) (lf 680003) (lf 680003)) (node (lf 15906726091) (lf 1004423674323501094) (lf 15906726091) (lf 15906726091))) (node (node (lf 86321394720907) (lf 3457393) (lf 8707745989688981749780) (lf 86321394720907)) (node (lf 10994736874783047434250) (lf 102258474123288) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 8781650092016033906830) (lf 1008911877164236864) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 139104664576213) (lf 1004417078058942514) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 12013756563) (lf 107212853018652) (lf 828753594659766310) (lf 12013756563)) (node (lf 133602945163411) (lf 7084369465202851627036) (lf 133602945163411) (lf 133602945163411)) (node (lf 134704470204565) (lf 882780300131205128) (lf 134704470204565) (lf 134704470204565)) (node (lf 9445872513899808129212) (lf 1099000917913403462) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 15944730714125) (lf 13087801408) (lf 1062950674377408560) (lf 15944730714125)) (node (lf 32439015923739) (lf 1135012667535654952) (lf 32439015923739) (lf 32439015923739)) (node (lf 123709890977949) (lf 891794096455729172) (lf 123709890977949) (lf 123709890977949)) (node (lf 3178773) (lf 9002776794681489833992) (lf 3178773) (lf 3178773)))) (node (node (node (lf 11208302727) (lf 3244363) (lf 7674584206371291693076) (lf 11208302727)) (node (lf 303139) (lf 7822284257551779889168) (lf 9002956978249003581520) (lf 303139)) (node (lf 12027664488512300269574) (lf 1008919572671742004) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 7584211051) (lf 936842187357421610) (lf 7584211051) (lf 7584211051))) (node (node (lf 9731956871) (lf 3506557) (lf 8117315080136474017828) (lf 9731956871)) (node (lf 12684927117) (lf 12482723864) (lf 12684927117) (lf 12684927117)) (node (lf 102157552558725185994768402) (lf 14362214486) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 2007225) (lf 1062950674377728056) (lf 2007225) (lf 2007225))) (node (node (lf 83418980840616371656237060) (lf 95668450738216) (lf 9002857875967457067046) (lf 83418980840616371656237060)) (node (lf 64324987412501) (lf 117658213859356) (lf 64324987412501) (lf 64324987412501)) (node (lf 999917328870719638) (lf 1004384090159480844) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 2056439) (lf 1062972121699680338) (lf 2056439) (lf 2056439))) (node (node (lf 85837127663781805736230924) (lf 16912769148) (lf 1062958370958917680) (lf 85837127663781805736230924)) (node (lf 35738222026781) (lf 123152819290152) (lf 35738222026781) (lf 35738222026781)) (node (lf 778331) (lf 1099000914557960212) (lf 778331) (lf 778331)) (node (lf 3490079) (lf 9002812823478508863496) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 1138821) (lf 3408175) (lf 6051198665889813790732) (lf 1138821)) (node (lf 8117414155484147122316) (lf 783705503086870544) (lf 8707691962986127622194) (lf 8117414155484147122316)) (node (lf 16980091037) (lf 9298023799943902789678) (lf 16980091037) (lf 16980091037)) (node (lf 876647) (lf 936853736860024868) (lf 876647) (lf 876647))) (node (node (lf 79174032212100) (lf 3391835) (lf 990873288056373268) (lf 79174032212100)) (node (lf 56628540203047) (lf 1134986279256981520) (lf 56628540203047) (lf 56628540203047)) (node (lf 12175328519692063694914) (lf 105565599039546) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 7986913395) (lf 108864469516336) (lf 7986913395) (lf 7986913395))) (node (node (lf 82209907429028706310520840) (lf 954870333050617872) (lf 7674647265562168016932) (lf 82209907429028706310520840)) (node (lf 131403384971407) (lf 1008922871206674456) (lf 131403384971407) (lf 131403384971407)) (node (lf 5704933445) (lf 9298167936022699835476) (lf 5704933445) (lf 5704933445)) (node (lf 70926889558125) (lf 909834889686761540) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 13745439023113) (lf 548916) (lf 9002857878166480322602) (lf 13745439023113)) (node (lf 93696104730989123407757334) (lf 954858784151683112) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 121510733439131) (lf 1004418175020449804) (lf 121510733439131) (lf 121510733439131)) (node (lf 2105537) (lf 6124985639985762959368) (lf 2105537) (lf 2105537)))) (node (node (node (lf 1409359877) (lf 3440955) (lf 882782497342357516) (lf 1409359877)) (node (lf 1269903) (lf 864770297587630096) (lf 7674692312553558081592) (lf 1269903)) (node (lf 96718788228421268288176160) (lf 837769590141796404) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 7449927751) (lf 122606686961702) (lf 7449927751) (lf 7449927751))) (node (node (lf 11476885643) (lf 3162467) (lf 9002839851673342902292) (lf 11476885643)) (node (lf 31338833174537) (lf 116553870016536) (lf 31338833174537) (lf 31338833174537)) (node (lf 100949364644900102929432590) (lf 12885819456) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 9224480056519836713138) (lf 134148203995184) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1543675923) (lf 548888) (lf 7748515306650433257508) (lf 1543675923)) (node (lf 62126769446929) (lf 95667980976156) (lf 62126769446929) (lf 62126769446929)) (node (lf 51132995510293) (lf 1004392885984198664) (lf 51132995510293) (lf 51132995510293)) (node (lf 141304224719069) (lf 1098986069003329604) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 6107389979) (lf 1008906383028650038) (lf 909824986230177840) (lf 6107389979)) (node (lf 35737953558569) (lf 954863182198259752) (lf 35737953558569) (lf 35737953558569)) (node (lf 68725718605853) (lf 860285395295158292) (lf 68725718605853) (lf 68725718605853)) (node (lf 3326217) (lf 9002749773083725561864) (lf 3326217) (lf 3326217)))) (node (node (node (lf 11074183301) (lf 3227973) (lf 8117504218126684389388) (lf 11074183301)) (node (lf 6509830169) (lf 9664102416) (lf 9003074060844199149628) (lf 6509830169)) (node (lf 1728707) (lf 1008911876090232884) (lf 1728707) (lf 1728707)) (node (lf 16846250187) (lf 105014769352746) (lf 16846250187) (lf 16846250187))) (node (node (lf 9731940485) (lf 3178869) (lf 8117504222524730900500) (lf 9731940485)) (node (lf 15772016811) (lf 116553870114840) (lf 15772016811) (lf 15772016811)) (node (lf 62127843434513) (lf 117661569302606) (lf 62127843434513) (lf 62127843434513)) (node (lf 7986667575) (lf 1098983324385181746) (lf 7986667575) (lf 7986667575))) (node (node (lf 1220629) (lf 837759151358033948) (lf 936839987327270950) (lf 1220629)) (node (lf 1089971177395601554) (lf 8264979100320919928860) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 1098995421161226388) (lf 909801897895477256) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 1056879) (lf 990902975072010314) (lf 1056879) (lf 1056879))) (node (node (lf 18143888187405) (lf 105564055928896) (lf 936852081955274800) (lf 18143888187405)) (node (lf 103916399648939) (lf 14630469672) (lf 103916399648939) (lf 103916399648939)) (node (lf 139103322218709) (lf 936830092729516052) (lf 139103322218709) (lf 139103322218709)) (node (lf 3326229) (lf 882780298319101960) (lf 3326229) (lf 3326229)))) (node (node (node (lf 11208417415) (lf 3408207) (lf 747678905225494548) (lf 11208417415)) (node (lf 1351843) (lf 9298023783451228373008) (lf 1351843) (lf 1351843)) (node (lf 14430101703) (lf 1008922871206674484) (lf 14430101703) (lf 14430101703)) (node (lf 7449731119) (lf 1062942977796333610) (lf 7449731119) (lf 7449731119))) (node (node (lf 13892706443) (lf 3408255) (lf 9002776810074652622884) (lf 13892706443)) (node (lf 103365502861452) (lf 954868679756480536) (lf 103365502861452) (lf 103365502861452)) (node (lf 120410953392339) (lf 138553095848026) (lf 120410953392339) (lf 120410953392339)) (node (lf 8389615707) (lf 882808887433527356) (lf 8389615707) (lf 8389615707))) (node (node (lf 954848892909928580) (lf 105564055535656) (lf 9002947947960004640806) (lf 954848892909928580)) (node (lf 31339638464533) (lf 138548935098396) (lf 31339638464533) (lf 31339638464533)) (node (lf 6510272597) (lf 1004393985764278284) (lf 6510272597) (lf 6510272597)) (node (lf 2023663) (lf 1062972122370768988) (lf 2023663) (lf 2023663))) (node (node (lf 103914386186381) (lf 113257214492707) (lf 1062960569982206000) (lf 103914386186381)) (node (lf 68723570860061) (lf 864786790262145070) (lf 68723570860061) (lf 68723570860061)) (node (lf 1827035) (lf 1004396186398179364) (lf 1827035) (lf 1827035)) (node (lf 3227941) (lf 9002839845076273135624) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 1138823) (lf 3244337) (lf 8707529812508821061644) (lf 1138823)) (node (lf 778273) (lf 9663873040) (lf 8117414167024857743410) (lf 778273)) (node (lf 516155) (lf 119858445107246) (lf 516155) (lf 516155)) (node (lf 1990891) (lf 1004418176631062564) (lf 1990891) (lf 1990891))) (node (node (lf 2885787659) (lf 3244381) (lf 6936777493816350752788) (lf 2885787659)) (node (lf 88859811084653856798556166) (lf 864776894657298456) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 99740291233317385788735498) (lf 864793390553235514) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7986896947) (lf 114362027737136) (lf 7986896947) (lf 7986896947))) (node (node (lf 79724190736521) (lf 1008913528579162128) (lf 7231952429390097743908) (lf 79724190736521)) (node (lf 1071961176664260750) (lf 1008926169741606936) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 64327672045651) (lf 9298167937122211463254) (lf 64327672045651) (lf 64327672045651)) (node (lf 68726792364093) (lf 936856481008582724) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 31337759285257) (lf 123156241842228) (lf 7674755355251759988778) (lf 31337759285257)) (node (lf 135802102669479) (lf 102258474123304) (lf 135802102669479) (lf 135802102669479)) (node (lf 120410684874907) (lf 1098983321835044876) (lf 120410684874907) (lf 120410684874907)) (node (lf 3219847) (lf 6936642379230459625480) (lf 3219847) (lf 3219847)))) (node (node (node (lf 2483134469) (lf 3178813) (lf 1098955282677366796) (lf 2483134469)) (node (lf 1564823) (lf 783705503489703952) (lf 7748515317645549535288) (lf 1564823)) (node (lf 869299194305118368) (lf 1008906378532012084) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 6912794663) (lf 1004403883113906214) (lf 6912794663) (lf 6912794663))) (node (node (lf 1155085) (lf 3195245) (lf 7674692292762348781588) (lf 1155085)) (node (lf 31339370061833) (lf 138546786926616) (lf 31339370061833) (lf 31339370061833)) (node (lf 114912858300559) (lf 7896161332227578953792) (lf 114912858300559) (lf 114912858300559)) (node (lf 13724936101522781798484) (lf 860290894866645042) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 5570256915) (lf 117658683621400) (lf 9002902910864219226148) (lf 5570256915)) (node (lf 32439284424723) (lf 837755296490618908) (lf 32439284424723) (lf 32439284424723)) (node (lf 134705007206611) (lf 105012487651336) (lf 134705007206611) (lf 134705007206611)) (node (lf 141304224522429) (lf 936857580520210502) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 14698127515) (lf 864793393975787578) (lf 1098976173398310960) (lf 14698127515)) (node (lf 35737953542169) (lf 12482723880) (lf 35737953542169) (lf 35737953542169)) (node (lf 68725718556701) (lf 1004403881905946644) (lf 68725718556701) (lf 68725718556701)) (node (lf 3293453) (lf 7231871349203642138632) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1105927) (lf 3162439) (lf 9003074034455920082956) (lf 1105927)) (node (lf 10805813393) (lf 79172353818640) (lf 8117513256112264724548) (lf 10805813393)) (node (lf 1459221259480481796) (lf 14227767348) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 68727060930667) (lf 860288695306485802) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 1171471) (lf 3342709) (lf 9002956945263654748180) (lf 1171471)) (node (lf 102816082649227) (lf 138546787024920) (lf 102816082649227) (lf 102816082649227)) (node (lf 1513271052884099088) (lf 138552290541646) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 16577880279) (lf 882810542673657912) (lf 16577880279) (lf 16577880279))) (node (node (lf 46731190542357) (lf 927831143905607708) (lf 1098969576328527910) (lf 46731190542357)) (node (lf 31339638579237) (lf 7600923335263932383260) (lf 31339638579237) (lf 31339638579237)) (node (lf 5839151175) (lf 1004418174752014344) (lf 5839151175) (lf 5839151175)) (node (lf 974959) (lf 945870277333106768) (lf 974959) (lf 974959))) (node (node (lf 33537050976269) (lf 14228676692) (lf 891820483057057840) (lf 33537050976269)) (node (lf 138001394393243) (lf 954876376337989672) (lf 138001394393243) (lf 138001394393243)) (node (lf 1135030266232520916) (lf 1004418175557320724) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 3440925) (lf 990866690986606600) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1122313) (lf 3244369) (lf 765693303735009300) (lf 1122313)) (node (lf 1351717) (lf 119856431841296) (lf 1351717) (lf 1351717)) (node (lf 14027382981) (lf 117655261069364) (lf 14027382981) (lf 14027382981)) (node (lf 131407344681134) (lf 97860763140144) (lf 131407344681134) (lf 131407344681134))) (node (node (lf 7600842263877932630150) (lf 89619861536784) (lf 882795691481890852) (lf 7600842263877932630150)) (node (lf 1062952877562298508) (lf 1135012667535654936) (lf 1062952877562298508) (lf 1062952877562298508)) (node (lf 120410819158163) (lf 7896161339924160348238) (lf 120410819158163) (lf 120410819158163)) (node (lf 16980599019) (lf 936852082962071612) (lf 16980599019) (lf 16980599019))) (node (node (lf 116558702747780) (lf 1597480) (lf 846770192460939306) (lf 116558702747780)) (node (lf 64325524299813) (lf 954848890426392604) (lf 64325524299813) (lf 64325524299813)) (node (lf 189122443133012) (lf 122604942131212) (lf 189122443133012) (lf 189122443133012)) (node (lf 1958079) (lf 1099008066416705644) (lf 1958079) (lf 1958079))) (node (node (lf 103914654638229) (lf 1135020368882270286) (lf 1062963868517138480) (lf 103914654638229)) (node (lf 68723570810909) (lf 95665028235310) (lf 68723570810909) (lf 68723570810909)) (node (lf 6510321745) (lf 1004400584444756004) (lf 6510321745) (lf 6510321745)) (node (lf 3162407) (lf 8707709954294892953608) (lf 3162407) (lf 3162407)))))) (node (node (node (node (node (lf 155653) (lf 3162411) (lf 8707754990291166740488) (lf 155653)) (node (lf 121506572181645) (lf 1008923977362178134) (lf 1062970465587003440) (lf 121506572181645)) (node (lf 139101174472891) (lf 819750797209681966) (lf 139101174472891) (lf 139101174472891)) (node (lf 1013431976714698912) (lf 1004406082002976804) (lf 1013431976714698912) (lf 1013431976714698912))) (node (node (lf 79790579942186610048679940) (lf 3293523) (lf 801722100888240148) (lf 79790579942186610048679940)) (node (lf 10773348927598900822020) (lf 954842293356625936) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1630345) (lf 7822284278442500816950) (lf 1630345) (lf 1630345)) (node (lf 13577380161132323242064) (lf 103358321360944) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 26939175854089) (lf 819744752043212816) (lf 990882084149395492) (lf 26939175854089)) (node (lf 25841409253391) (lf 15033171992) (lf 25841409253391) (lf 25841409253391)) (node (lf 8929206034056162730178) (lf 8265105228598277226574) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 16846250203) (lf 1062954528037240892) (lf 16846250203) (lf 16846250203))) (node (node (lf 5838921751) (lf 11678277678) (lf 1062942977795948586) (lf 5838921751)) (node (lf 93091568025198314593222676) (lf 1008892085954936860) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 51133398278219) (lf 846753702135431180) (lf 51133398278219) (lf 51133398278219)) (node (lf 8657969249) (lf 6789032397843495747592) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 1335435) (lf 3424565) (lf 7231862344203410636812) (lf 1335435)) (node (lf 86441664369572614215221262) (lf 6862891436130552741904) (lf 8707755013380910923826) (lf 86441664369572614215221262)) (node (lf 1564855) (lf 7896161322331974303790) (lf 1564855) (lf 1564855)) (node (lf 133056612024482) (lf 1062939679261450276) (lf 133056612024482) (lf 133056612024482))) (node (node (lf 5033517067) (lf 3375457) (lf 8707664924895688933396) (lf 5033517067)) (node (lf 95668720124038) (lf 95660598951960) (lf 95668720124038) (lf 95668720124038)) (node (lf 981897982089117834) (lf 138550948364346) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16443662547) (lf 120952655151152) (lf 16443662547) (lf 16443662547))) (node (node (lf 720655664502898824) (lf 13086654488) (lf 9002839860469435924516) (lf 720655664502898824)) (node (lf 62125695688745) (lf 10469310492) (lf 62125695688745) (lf 62125695688745)) (node (lf 6241820741) (lf 107764958093380) (lf 6241820741) (lf 6241820741)) (node (lf 114852675792886373586534460) (lf 990899682979577924) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 84626873552489231146975240) (lf 864791194952532022) (lf 8117504234619358806058) (lf 84626873552489231146975240)) (node (lf 9076653869361651925142) (lf 117653515960360) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9224371956382669815962) (lf 860278798225293332) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3326211) (lf 6125057697579801018376) (lf 3326211) (lf 3326211)))) (node (node (node (lf 9463472261) (lf 3440961) (lf 7674674273965792755724) (lf 9463472261)) (node (lf 1318945) (lf 7822203192758487072784) (lf 9003074058645175894072) (lf 1318945)) (node (lf 565315) (lf 954865381221548084) (lf 565315) (lf 565315)) (node (lf 7181262891) (lf 1004413778718703654) (lf 7181262891) (lf 7181262891))) (node (node (lf 1206980094371930122) (lf 3285391) (lf 7674728321559367811092) (lf 1206980094371930122)) (node (lf 58827831894059) (lf 1008901980485435416) (lf 58827831894059) (lf 58827831894059)) (node (lf 8191291231262545068174) (lf 963875880890449984) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 13724936101521842143284) (lf 1004411580500721714) (lf 13724936101521842143284) (lf 13724936101521842143284))) (node (node (lf 14161191059) (lf 138549404860440) (lf 9003074047650059616292) (lf 14161191059)) (node (lf 92487031319406406267060242) (lf 1008892084880834588) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 134705007206597) (lf 1004403881100640264) (lf 134705007206597) (lf 134705007206597)) (node (lf 9445872513900345131228) (lf 1004423676470984774) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 14698373275) (lf 102265521045562) (lf 936849882931986480) (lf 14698373275)) (node (lf 12886417590) (lf 963875879145439272) (lf 12886417590) (lf 12886417590)) (node (lf 12839492374438441811996) (lf 882810540257738772) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 3457297) (lf 765686706665242632) (lf 3457297) (lf 3457297)))) (node (node (node (lf 4765048839) (lf 3342663) (lf 6936714443421567451156) (lf 4765048839)) (node (lf 15101075617) (lf 102264245534736) (lf 9003074065242245660740) (lf 15101075617)) (node (lf 1630279) (lf 16912449588) (lf 1630279) (lf 1630279)) (node (lf 16980484331) (lf 882798991828877354) (lf 16980484331) (lf 16980484331))) (node (node (lf 3154239499) (lf 3375485) (lf 6789149506826970382372) (lf 3154239499)) (node (lf 12684976269) (lf 1008906378532012056) (lf 12684976269) (lf 12684976269)) (node (lf 123159329751184) (lf 138552693194836) (lf 123159329751184) (lf 123159329751184)) (node (lf 2023609) (lf 1004418177973239864) (lf 2023609) (lf 2023609))) (node (node (lf 83418980840616371656237074) (lf 107212853608476) (lf 7674674288259443916838) (lf 83418980840616371656237074)) (node (lf 64325524299827) (lf 9298023790048298139676) (lf 64325524299827) (lf 64325524299827)) (node (lf 135804116164807) (lf 1099000913752653832) (lf 135804116164807) (lf 135804116164807)) (node (lf 2105583) (lf 1099000918584492112) (lf 2105583) (lf 2105583))) (node (node (lf 85837127663781805736280084) (lf 15033983072) (lf 1062957271447273520) (lf 85837127663781805736280084)) (node (lf 9224227823600260169882) (lf 1135023662652096552) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1135030266232471708) (lf 1062930883168428052) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 3408159) (lf 7231925392399170682888) (lf 3408159) (lf 3408159))))) (node (node (node (node (lf 155659) (lf 3309867) (lf 8707809033486695284744) (lf 155659)) (node (lf 8117288054694580748428) (lf 1135030262339436640) (lf 7231952437086679138354) (lf 8117288054694580748428)) (node (lf 12953559197) (lf 7896071250339426730030) (lf 12953559197) (lf 12953559197)) (node (lf 843877) (lf 891802892548751396) (lf 843877) (lf 843877))) (node (node (lf 9740061028098951421956) (lf 3277145) (lf 909808493555744788) (lf 9740061028098951421956)) (node (lf 56628003282983) (lf 8265123208911926280208) (lf 56628003282983) (lf 56628003282983)) (node (lf 1712265) (lf 123157516910646) (lf 1712265) (lf 1712265)) (node (lf 13577380161132323012656) (lf 107764957872176) (lf 13577380161132323012656) (lf 13577380161132323012656))) (node (node (lf 44533509398541) (lf 13087408144) (lf 6936777502612443775012) (lf 44533509398541)) (node (lf 91277957943850287122137102) (lf 963883575726948376) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 8929206034056095482002) (lf 963886876006727764) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 2072701) (lf 891820491177246788) (lf 2072701) (lf 2072701))) (node (node (lf 14429642887) (lf 105564055535668) (lf 9002812842170206535722) (lf 14429642887)) (node (lf 65424633258023) (lf 837765192095219752) (lf 65424633258023) (lf 65424633258023)) (node (lf 104576584825608357357961242) (lf 891789698409218060) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 17249050849) (lf 8707493781512778776584) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 7158066364012550996100) (lf 3326265) (lf 801717702841729036) (lf 7158066364012550996100)) (node (lf 1564833) (lf 702640714223419408) (lf 9002956961756329164850) (lf 1564833)) (node (lf 96716463925156082222497824) (lf 963865985285799982) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 7852564549) (lf 1099000915631702052) (lf 7852564549) (lf 7852564549))) (node (node (lf 13624254603) (lf 3490145) (lf 7674674278363839266836) (lf 13624254603)) (node (lf 22542605918217) (lf 105557411561496) (lf 22542605918217) (lf 22542605918217)) (node (lf 1695823) (lf 117660629778496) (lf 1695823) (lf 1695823)) (node (lf 16846315731) (lf 129749620613168) (lf 16846315731) (lf 16846315731))) (node (node (lf 936836693155233928) (lf 105564055535640) (lf 9002857874867945439268) (lf 936836693155233928)) (node (lf 35737416572945) (lf 783712100559470620) (lf 35737416572945) (lf 35737416572945)) (node (lf 5704818709) (lf 666607518017028104) (lf 5704818709) (lf 5704818709)) (node (lf 139105067180221) (lf 1062957271447494724) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 6107144219) (lf 927848737836482614) (lf 846774590507466800) (lf 6107144219)) (node (lf 35737953558581) (lf 864791188308672552) (lf 35737953558581) (lf 35737953558581)) (node (lf 53332555816989) (lf 105013292957716) (lf 53332555816989) (lf 53332555816989)) (node (lf 3227913) (lf 7231862342004387381256) (lf 3227913) (lf 3227913)))) (node (node (node (lf 10000375941) (lf 3547567) (lf 9002857861673805905932) (lf 10000375941)) (node (lf 6509830173) (lf 819734300642934800) (lf 9002893916859104002108) (lf 6509830173)) (node (lf 1614019) (lf 12885426228) (lf 1614019) (lf 1614019)) (node (lf 15906726059) (lf 1062972118746890278) (lf 15906726059) (lf 15906726059))) (node (node (lf 9731940491) (lf 3482023) (lf 9002893894868871446548) (lf 9731940491)) (node (lf 10994736881380117200906) (lf 105557411659800) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 1712209) (lf 9298167925027583557696) (lf 1712209) (lf 1712209)) (node (lf 16980549845) (lf 1004418177570586674) (lf 16980549845) (lf 16980549845))) (node (node (lf 14161240211) (lf 89620667072540) (lf 846767993437683750) (lf 14161240211)) (node (lf 133603213598867) (lf 100066027552796) (lf 133603213598867) (lf 133603213598867)) (node (lf 1098999269653364932) (lf 1004410478170505224) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 9335178535360133824700) (lf 936859779543466058) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 33537051025429) (lf 927847087293972544) (lf 1098979471933243440) (lf 33537051025429)) (node (lf 67623924949035) (lf 13825065000) (lf 67623924949035) (lf 67623924949035)) (node (lf 139103053766869) (lf 1004411578487455764) (lf 139103053766869) (lf 139103053766869)) (node (lf 3195157) (lf 801715503818473480) (lf 3195157) (lf 3195157)))) (node (node (node (lf 13355786375) (lf 3260747) (lf 7748371182666264117268) (lf 13355786375)) (node (lf 319523) (lf 7896071233846752313360) (lf 9003002014245277368400) (lf 319523)) (node (lf 12027736546106338197510) (lf 113257214492724) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 7584211047) (lf 945849386612178986) (lf 7584211047) (lf 7584211047))) (node (node (lf 11745239183) (lf 3539325) (lf 765702099828031524) (lf 11745239183)) (node (lf 15906349221) (lf 1135009369000722456) (lf 15906349221) (lf 15906349221)) (node (lf 102158438002440724053245970) (lf 138552827412566) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 2105529) (lf 1062972119954849848) (lf 2105529) (lf 2105529))) (node (node (lf 117108525670547) (lf 10939170856) (lf 8707745999584586399782) (lf 117108525670547)) (node (lf 33538930286629) (lf 119857237147676) (lf 33538930286629) (lf 33538930286629)) (node (lf 1108007568553951382) (lf 860277698176778252) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 2056431) (lf 1098993770618060882) (lf 2056431) (lf 2056431))) (node (node (lf 86322065875085) (lf 16913031292) (lf 1098987168514752560) (lf 86322065875085)) (node (lf 68723839311931) (lf 1135030259721961512) (lf 68723839311931) (lf 68723839311931)) (node (lf 778327) (lf 860278799299035172) (lf 778327) (lf 778327)) (node (lf 3522847) (lf 6936804508817045258248) (lf 3522847) (lf 3522847))))) (node (node (node (node (lf 1204357) (lf 3457327) (lf 666609713886167052) (lf 1204357)) (node (lf 8117414157133615890572) (lf 79168327057424) (lf 9002839868166017318962) (lf 8117414157133615890572)) (node (lf 1135012671898730652) (lf 113261375242286) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 942183) (lf 936838888822538276) (lf 942183) (lf 942183))) (node (node (lf 1138699) (lf 3440987) (lf 1062930883168043028) (lf 1138699)) (node (lf 56628540137479) (lf 85764591550488) (lf 56628540137479) (lf 56628540137479)) (node (lf 12175256455500754599946) (lf 7600923351756606799930) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 7852679251) (lf 111063492804656) (lf 7852679251) (lf 7852679251))) (node (node (lf 82209907429036952849072140) (lf 963859940119330832) (lf 8117369123332002562084) (lf 82209907429036952849072140)) (node (lf 131403384938639) (lf 116555749425176) (lf 131403384938639) (lf 131403384938639)) (node (lf 7852433491) (lf 1135023662652325972) (lf 7852433491) (lf 7852433491)) (node (lf 68727329366109) (lf 909834883244310596) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 1677910037) (lf 1597492) (lf 7453367404769078444074) (lf 1677910037)) (node (lf 101717107957927) (lf 1008901980485435432) (lf 101717107957927) (lf 101717107957927)) (node (lf 138003542139083) (lf 990868890211549196) (lf 138003542139083) (lf 138003542139083)) (node (lf 17248821441) (lf 666607514862911496) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 2483101701) (lf 3473723) (lf 936825693676109836) (lf 2483101701)) (node (lf 1564827) (lf 9664004112) (lf 8117414170323392626744) (lf 1564827)) (node (lf 96718788228421268019740704) (lf 864791188308672564) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 7449927719) (lf 860285396503117862) (lf 7449927719) (lf 7449927719))) (node (node (lf 13624369291) (lf 3309923) (lf 7231970434992514236436) (lf 13624369291)) (node (lf 31339370061861) (lf 117653515862040) (lf 31339370061861) (lf 31339370061861)) (node (lf 100949364644899552838074382) (lf 138551351017536) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 2007157) (lf 134155384815664) (lf 2007157) (lf 2007157))) (node (node (lf 1812111379) (lf 1597464) (lf 8117450188125295378468) (lf 1812111379)) (node (lf 11215908654132681310224) (lf 7600842270470639566876) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 64327672045589) (lf 1004393985495842824) (lf 64327672045589) (lf 64327672045589)) (node (lf 141304224719037) (lf 1099000917779185732) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 10537361555) (lf 100066497790006) (lf 936846584397054000) (lf 10537361555)) (node (lf 35737953558553) (lf 100063074762792) (lf 35737953558553) (lf 35737953558553)) (node (lf 68725987057749) (lf 1004400583371014164) (lf 68725987057749) (lf 68725987057749)) (node (lf 3178765) (lf 747672308155727880) (lf 3178765) (lf 3178765)))) (node (node (node (lf 13221666949) (lf 3260741) (lf 8707800028486463782924) (lf 13221666949)) (node (lf 4362346513) (lf 954842291477315600) (lf 8707773037675025088580) (lf 4362346513)) (node (lf 1613893) (lf 105560632983604) (lf 1613893) (lf 1613893)) (node (lf 16846250155) (lf 122606955397162) (lf 16846250155) (lf 16846250155))) (node (node (lf 10537279629) (lf 3195253) (lf 9002947938064399990804) (lf 10537279629)) (node (lf 12550758539) (lf 117653515960344) (lf 12550758539) (lf 12550758539)) (node (lf 62128917192721) (lf 119860592590926) (lf 62128917192721) (lf 62128917192721)) (node (lf 2023667) (lf 1099000916571226162) (lf 2023667) (lf 2023667))) (node (node (lf 29138736029715) (lf 864780749122306076) (lf 945847186716229670) (lf 29138736029715)) (node (lf 1089973376418857106) (lf 837755300114546716) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 9003002017000365523092) (lf 936823495659749384) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1056863) (lf 1004423676739420234) (lf 1056863) (lf 1056863))) (node (node (lf 33537319477269) (lf 13825761358) (lf 990895278289027120) (lf 33537319477269)) (node (lf 103916399648923) (lf 15033172008) (lf 103916399648923) (lf 103916399648923)) (node (lf 123709890928797) (lf 1004417076045676564) (lf 123709890928797) (lf 123709890928797)) (node (lf 3424537) (lf 891787497708060680) (lf 3424537) (lf 3424537)))) (node (node (node (lf 13355901063) (lf 3490127) (lf 6936723450620822208532) (lf 13355901063)) (node (lf 1368227) (lf 113259361976336) (lf 1368227) (lf 1368227)) (node (lf 13893165191) (lf 116555749425204) (lf 13893165191) (lf 13893165191)) (node (lf 16040943823) (lf 1098983323848310826) (lf 16040943823) (lf 16040943823))) (node (node (lf 11745222791) (lf 3506559) (lf 801730896981262372) (lf 11745222791)) (node (lf 129754989936804) (lf 963875879145439256) (lf 129754989936804) (lf 129754989936804)) (node (lf 133605092925651) (lf 15033303136) (lf 133605092925651) (lf 133605092925651)) (node (lf 8389615675) (lf 1004410481660166204) (lf 8389615675) (lf 8389615675))) (node (node (lf 116558702747794) (lf 327715) (lf 9003074048749571244070) (lf 116558702747794)) (node (lf 64325255864357) (lf 7822347314543632957468) (lf 64325255864357) (lf 64325255864357)) (node (lf 5839167513) (lf 860280996711710732) (lf 5839167513) (lf 5839167513)) (node (lf 2023647) (lf 1099000919389798492) (lf 2023647) (lf 2023647))) (node (node (lf 121506572230797) (lf 113260637323342) (lf 1098989367538040880) (lf 121506572230797)) (node (lf 35738221977629) (lf 11677368366) (lf 35738221977629) (lf 35738221977629)) (node (lf 1827031) (lf 90164181729316) (lf 1827031) (lf 1827031)) (node (lf 3260709) (lf 7231970428395444469768) (lf 3260709) (lf 3260709))))) (node (node (node (node (lf 1204359) (lf 3162419) (lf 9002677717688710758412) (lf 1204359)) (node (lf 221199) (lf 954842291477086224) (lf 8707709977384637136946) (lf 221199)) (node (lf 516151) (lf 123156980039726) (lf 516151) (lf 516151)) (node (lf 1925315) (lf 990896932388569124) (lf 1925315) (lf 1925315))) (node (node (lf 5033271307) (lf 3277149) (lf 7231925398996240449556) (lf 5033271307)) (node (lf 88859811120682653817520134) (lf 10469212184) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 129207314800843) (lf 9298023806540972556346) (lf 129207314800843) (lf 129207314800843)) (node (lf 8255332403) (lf 114355585286192) (lf 8255332403) (lf 8255332403))) (node (node (lf 114908697059469) (lf 89619862257680) (lf 7674674287159932289060) (lf 114908697059469)) (node (lf 1071961176664227982) (lf 123152819290136) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 51132995624981) (lf 1008926170815397978) (lf 51132995624981) (lf 51132995624981)) (node (lf 114852675792889672658419804) (lf 1004417079266902084) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 1677893641) (lf 10939662388) (lf 7748542331546732412970) (lf 1677893641)) (node (lf 100617327796375) (lf 105557411659816) (lf 100617327796375) (lf 100617327796375)) (node (lf 9224371956933029675210) (lf 1098955282677751820) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3227907) (lf 7231790284410349322248) (lf 3227907) (lf 3227907)))) (node (node (node (lf 4630618117) (lf 3277117) (lf 6789203536828359393292) (lf 4630618117)) (node (lf 1826967) (lf 6715398548333900709904) (lf 9002893914660080746552) (lf 1826967)) (node (lf 1153027620231151800) (lf 100063074762804) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1925227) (lf 1004406082137194534) (lf 1925227) (lf 1925227))) (node (node (lf 15944059559947) (lf 3244397) (lf 7748479269057321205780) (lf 15944059559947)) (node (lf 10920724719606218145828) (lf 95661001654296) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 131405532717255) (lf 8265096213702441074752) (lf 131405532717255) (lf 131405532717255)) (node (lf 13724936101522781798452) (lf 1004406082942500914) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 5570453523) (lf 117660831105048) (lf 9002920925262728740900) (lf 5570453523)) (node (lf 63225878470707) (lf 864776894657495068) (lf 63225878470707) (lf 63225878470707)) (node (lf 121510330785941) (lf 74773166424072) (lf 121510330785941) (lf 121510330785941)) (node (lf 139104664527069) (lf 1004417079401119814) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 12550627475) (lf 12483584058) (lf 846777889042399280) (lf 12550627475)) (node (lf 31339638497305) (lf 954865381221548072) (lf 31339638497305) (lf 31339638497305)) (node (lf 12839492374438441861204) (lf 846758098034458644) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 3326221) (lf 7674593206973476683784) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1543577607) (lf 3211591) (lf 6125057704176870785044) (lf 1543577607)) (node (lf 12953329821) (lf 1134986279256490000) (lf 8707809066472044118084) (lf 12953329821)) (node (lf 11953940565910645915652) (lf 14362001460) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 68727060930661) (lf 1004403883382341674) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 1140973579) (lf 3252619) (lf 8707854076080038838292) (lf 1140973579)) (node (lf 8633913991695749628042) (lf 864791188308672536) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 15101206735) (lf 117661971955796) (lf 15101206735) (lf 15101206735)) (node (lf 16577880247) (lf 1004410481391730744) (lf 16577880247) (lf 16577880247))) (node (node (lf 46732801155093) (lf 927848736091652124) (lf 6936777503711955402790) (lf 46732801155093)) (node (lf 31339638579221) (lf 7822284264148849655836) (lf 31339638579221) (lf 31339638579221)) (node (lf 7986667603) (lf 990866691188293640) (lf 7986667603) (lf 7986667603)) (node (lf 909407) (lf 1004418179583852624) (lf 909407) (lf 909407))) (node (node (lf 51129237020685) (lf 14362894422) (lf 909834881834975280) (lf 51129237020685)) (node (lf 7010609527555859234970) (lf 1008919572671741992) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1008927827197329564) (lf 990896931314827284) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 3473693) (lf 1062924286098276360) (lf 3473693) (lf 3473693)))) (node (node (node (lf 13745036271623) (lf 3342673) (lf 6936741465019331723284) (lf 13745036271623)) (node (lf 10773132748219717271556) (lf 123154966773776) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 1630405) (lf 123152819290164) (lf 1630405) (lf 1630405)) (node (lf 62129856946257) (lf 105015306240048) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 1187857) (lf 107212047581200) (lf 891802890870849572) (lf 1187857)) (node (lf 129754989887628) (lf 13825064984) (lf 129754989887628) (lf 129754989887628)) (node (lf 133604958691475) (lf 8043735292514105196622) (lf 133604958691475) (lf 133604958691475)) (node (lf 16980599003) (lf 1004417078730031164) (lf 16980599003) (lf 16980599003))) (node (node (lf 1237015) (lf 117658683621416) (lf 882798990016774186) (lf 1237015)) (node (lf 64325524299797) (lf 9298113862040845713436) (lf 64325524299797) (lf 64325524299797)) (node (lf 1549291054145634328) (lf 860285394758287372) (lf 1549291054145634328) (lf 1549291054145634328)) (node (lf 9445859000902036996286) (lf 5460866824533992112136) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 121506840682645) (lf 963886881576763476) (lf 1098992666072973360) (lf 121506840682645)) (node (lf 11658900736126696767540) (lf 1135002771930906670) (lf 11658900736126696767540) (lf 11658900736126696767540)) (node (lf 106390194929471084095471648) (lf 828752495617966116) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 3211559) (lf 9002857859474782650376) (lf 3211559) (lf 3211559)))))) (node (node (node (node (node (lf 286725) (lf 3195179) (lf 8117504215927661133832) (lf 286725)) (node (lf 121508719730837) (lf 117658683834454) (lf 1098999263142838320) (lf 121508719730837)) (node (lf 12685107357) (lf 102266258800686) (lf 12685107357) (lf 12685107357)) (node (lf 1153045214564941984) (lf 882810541331480612) (lf 1153045214564941984) (lf 1153045214564941984))) (node (node (lf 9739988966106397196292) (lf 3342675) (lf 828743699055116308) (lf 9739988966106397196292)) (node (lf 11074289796) (lf 9298113855443775946768) (lf 11074289796) (lf 11074289796)) (node (lf 1712325) (lf 864791191529979958) (lf 1712325) (lf 1712325)) (node (lf 13577380161132323242032) (lf 105015977410608) (lf 13577380161132323242032) (lf 13577380161132323242032))) (node (node (lf 18143082815497) (lf 837759150552727568) (lf 1062939679261065252) (lf 18143082815497)) (node (lf 61026049810471) (lf 917528) (lf 61026049810471) (lf 61026049810471)) (node (lf 8043744303020015894674) (lf 9298122896727891165262) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16846250171) (lf 1062952873400983612) (lf 16846250171) (lf 16846250171))) (node (node (lf 12282159251) (lf 13087653934) (lf 1098971775351783466) (lf 12282159251)) (node (lf 1499191) (lf 9298167905236374257692) (lf 1499191) (lf 1499191)) (node (lf 67626206978123) (lf 1004406080392364044) (lf 67626206978123) (lf 67626206978123)) (node (lf 8657969217) (lf 6936606350433440595976) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 1597579) (lf 3424567) (lf 7674584201973245181964) (lf 1597579)) (node (lf 1319067) (lf 85771570872336) (lf 9002902918560800620594) (lf 1319067)) (node (lf 1564847) (lf 8265096203806836424750) (lf 1564847) (lf 1564847)) (node (lf 7852630117) (lf 1062972118612672548) (lf 7852630117) (lf 7852630117))) (node (node (lf 9597722763) (lf 3408225) (lf 9002812830075578630164) (lf 9597722763)) (node (lf 100066766635142) (lf 3489988632) (lf 100066766635142) (lf 100066766635142)) (node (lf 1053955576127045770) (lf 9298167921729048674362) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16443662515) (lf 122610311200816) (lf 16443662515) (lf 16443662515))) (node (node (lf 7674566190327676371080) (lf 100066497314840) (lf 7231970443788607258660) (lf 7674566190327676371080)) (node (lf 35737416622097) (lf 954848888546983964) (lf 35737416622097) (lf 35737416622097)) (node (lf 7852499029) (lf 860264503768612872) (lf 7852499029) (lf 7852499029)) (node (lf 139105067245789) (lf 990899676537126980) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 1269787) (lf 12215148598) (lf 9003001993354556440618) (lf 1269787)) (node (lf 9076653869361651826838) (lf 123151745187880) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1810525) (lf 1004393986301149204) (lf 1810525) (lf 1810525)) (node (lf 3350935) (lf 738665108900970504) (lf 3350935) (lf 3350935)))) (node (node (node (lf 10000343173) (lf 3473729) (lf 9002839847275296391180) (lf 10000343173)) (node (lf 2214830105) (lf 7895990169053459496976) (lf 7674728343549600366652) (lf 2214830105)) (node (lf 581699) (lf 1008908577555300404) (lf 581699) (lf 581699)) (node (lf 16040960235) (lf 945860936248999974) (lf 16040960235) (lf 16040960235))) (node (node (lf 1206980094170578948) (lf 3375473) (lf 7748515297854340235284) (lf 1206980094170578948)) (node (lf 10994520702000933650442) (lf 95665028186136) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 8781650092566125297806) (lf 9298122889031309770816) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16980549875) (lf 1004413779524010034) (lf 16980549875) (lf 16980549875))) (node (node (lf 12013723795) (lf 138551552344088) (lf 8707628905994274553894) (lf 12013723795)) (node (lf 102816619585683) (lf 85769423585308) (lf 102816619585683) (lf 102816619585683)) (node (lf 121510330671253) (lf 1004406080123928584) (lf 121510330671253) (lf 121510330671253)) (node (lf 9445872513900345131196) (lf 1062958370959122502) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 8043618171440365453450) (lf 1135014320964337722) (lf 945857082320945200) (lf 8043618171440365453450)) (node (lf 1531963) (lf 1008911876090232872) (lf 1531963) (lf 1531963)) (node (lf 123709890978005) (lf 882786897200971796) (lf 123709890978005) (lf 123709890978005)) (node (lf 3490065) (lf 7453250292487068925960) (lf 3490065) (lf 3490065)))) (node (node (node (lf 9597689991) (lf 3162443) (lf 7231862348601457147924) (lf 9597689991)) (node (lf 1008911880453062800) (lf 837748703044780048) (lf 8117504252211544850506) (lf 1008911880453062800)) (node (lf 56630687948871) (lf 954876376337989684) (lf 56630687948871) (lf 56630687948871)) (node (lf 16913375466) (lf 1004410480452206634) (lf 16913375466) (lf 16913375466))) (node (node (lf 5301985295) (lf 3391869) (lf 7231871364596804927524) (lf 5301985295)) (node (lf 15906349227) (lf 1135007169977434136) (lf 15906349227) (lf 15906349227)) (node (lf 1728595) (lf 119861129461846) (lf 1728595) (lf 1728595)) (node (lf 2105589) (lf 1004423675531460664) (lf 2105589) (lf 2105589))) (node (node (lf 83418980840614172431630340) (lf 1134996726765027356) (lf 7231970444888118886438) (lf 83418980840614172431630340)) (node (lf 29140480991253) (lf 113260167282716) (lf 29140480991253) (lf 29140480991253)) (node (lf 118211661586583) (lf 860268902083624972) (lf 118211661586583) (lf 118211661586583)) (node (lf 2105567) (lf 1004423677276291154) (lf 2105567) (lf 2105567))) (node (node (lf 85837127663781805736280076) (lf 1335408) (lf 1098986069003108400) (lf 85837127663781805736280076)) (node (lf 1548349) (lf 1008923970718318632) (lf 1548349) (lf 1548349)) (node (lf 1826911) (lf 1062972117538930708) (lf 1826911) (lf 1826911)) (node (lf 3440927) (lf 7674647250169005228040) (lf 3440927) (lf 3440927))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3326251) (lf 9003001974662858768392) (lf 77978150488493595035746308)) (node (lf 8117414157133615939732) (lf 702640708586242064) (lf 7674674294856513683506) (lf 8117414157133615939732)) (node (lf 16980123837) (lf 8265006131814288850990) (lf 16980123837) (lf 16980123837)) (node (lf 876645) (lf 1004411579561197604) (lf 876645) (lf 876645))) (node (node (lf 9731907719) (lf 3293529) (lf 936830091722620948) (lf 9731907719)) (node (lf 30239321546759) (lf 1008885488885170192) (lf 30239321546759) (lf 30239321546759)) (node (lf 114362498449544) (lf 12214730806) (lf 114362498449544) (lf 114362498449544)) (node (lf 13577380161132188794928) (lf 107758515421232) (lf 13577380161132188794928) (lf 13577380161132188794928))) (node (node (lf 44533509398537) (lf 927831143100301328) (lf 7231925407792333471780) (lf 44533509398537)) (node (lf 96218744414351) (lf 981897974504865816) (lf 96218744414351) (lf 96218744414351)) (node (lf 1744981) (lf 8265123246295321624660) (lf 1744981) (lf 1744981)) (node (lf 68727732084845) (lf 891820484734795844) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 14429905047) (lf 426019) (lf 7453313361573549899818) (lf 14429905047)) (node (lf 65424633159703) (lf 864786790262095912) (lf 65424633159703) (lf 65424633159703)) (node (lf 104576584825608357357895706) (lf 1004413776973873164) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 17249050817) (lf 9002641686692668473352) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 1089541) (lf 3359035) (lf 828739301008605196) (lf 1089541)) (node (lf 1826977) (lf 783705503087001616) (lf 9003001997752602951730) (lf 1826977)) (node (lf 96718788228421268288241712) (lf 1008901981559586862) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 7852564517) (lf 1004396186532397094) (lf 7852564517) (lf 7852564517))) (node (node (lf 11476787339) (lf 3514795) (lf 7748461254658811691028) (lf 11476787339)) (node (lf 31339370061863) (lf 327704) (lf 31339370061863) (lf 31339370061863)) (node (lf 44535523139655) (lf 119859653066816) (lf 44535523139655) (lf 44535523139655)) (node (lf 16846315699) (lf 134148203733040) (lf 16846315699) (lf 16846315699))) (node (node (lf 936836693155217544) (lf 286744) (lf 7453367401470543560740) (lf 936836693155217544)) (node (lf 62126769446953) (lf 6862972507520915324956) (lf 62126769446953) (lf 62126769446953)) (node (lf 7852433429) (lf 1004384089891045384) (lf 7852433429) (lf 7852433429)) (node (lf 139105067049149) (lf 1062972120760156228) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 3959644179) (lf 963870386754863158) (lf 882803388063301680) (lf 3959644179)) (node (lf 31339772813353) (lf 12214255656) (lf 31339772813353) (lf 31339772813353)) (node (lf 68725718605909) (lf 81370236190740) (lf 68725718605909) (lf 68725718605909)) (node (lf 3260681) (lf 7674584199774221926408) (lf 3260681) (lf 3260681)))) (node (node (node (lf 11074117765) (lf 3178821) (lf 7674728317161321299980) (lf 11074117765)) (node (lf 2214797329) (lf 837748699420852240) (lf 9002947960054632546364) (lf 2214797329)) (node (lf 1630403) (lf 954868679756480564) (lf 1630403) (lf 1630403)) (node (lf 16040943819) (lf 1098983323579875366) (lf 16040943819) (lf 16040943819))) (node (node (lf 10537246859) (lf 3506545) (lf 9002902902068126203924) (lf 10537246859)) (node (lf 12550791339) (lf 426008) (lf 12550791339) (lf 12550791339)) (node (lf 62128917192783) (lf 1135012667536048192) (lf 62128917192783) (lf 62128917192783)) (node (lf 138554908754132) (lf 1004423675128807474) (lf 138554908754132) (lf 138554908754132))) (node (node (lf 14161436819) (lf 107212853116956) (lf 882796790993518630) (lf 14161436819)) (node (lf 837769598262853778) (lf 7084387479601361141788) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 990909030104334484) (lf 891787499385962504) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 9445872510601273245884) (lf 945866978798223434) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 51129237069845) (lf 963875884313002048) (lf 882808885621522480) (lf 51129237069845)) (node (lf 94905178124558541550665754) (lf 14227767336) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 121510733455517) (lf 909808494965243924) (lf 121510733455517) (lf 121510733455517)) (node (lf 3277077) (lf 828737101985349640) (lf 3277077) (lf 3277077)))) (node (node (node (lf 11208351879) (lf 3342667) (lf 8117306064141126238228) (lf 11208351879)) (node (lf 352291) (lf 8265006115321614434320) (lf 9003002015344788996178) (lf 352291)) (node (lf 12027736550504384708614) (lf 963886874261880884) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7584211023) (lf 1004418177033715754) (lf 7584211023) (lf 7584211023))) (node (node (lf 13892722831) (lf 3359103) (lf 7231889378995314442276) (lf 13892722831)) (node (lf 15906152589) (lf 12885426200) (lf 15906152589) (lf 15906152589)) (node (lf 102158438020455122562727954) (lf 123159932829786) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 140753999134904) (lf 1099000916973879352) (lf 140753999134904) (lf 140753999134904))) (node (node (lf 117108525670533) (lf 100066497314856) (lf 8707755006783841157158) (lf 117108525670533)) (node (lf 33538930286613) (lf 123155772080156) (lf 33538930286613) (lf 33538930286613)) (node (lf 1108007568553853078) (lf 738667311078342668) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 2056415) (lf 1099000918718709842) (lf 2056415) (lf 2056415))) (node (node (lf 103914386186389) (lf 981897979403911246) (lf 936859778536783920) (lf 103914386186389)) (node (lf 33539064504349) (lf 819750793317351470) (lf 33539064504349) (lf 33539064504349)) (node (lf 778319) (lf 1004393987374891044) (lf 778319) (lf 778319)) (node (lf 3178789) (lf 7231952413996934955016) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 1335429) (lf 3506479) (lf 6936642381429482881036) (lf 1335429)) (node (lf 270363) (lf 819734300642705424) (lf 7231970451485188653106) (lf 270363)) (node (lf 1564735) (lf 116559910174766) (lf 1564735) (lf 1564735)) (node (lf 942187) (lf 1004417077119418404) (lf 942187) (lf 942187))) (node (node (lf 1006739467) (lf 3490139) (lf 1098959680723877908) (lf 1006739467)) (node (lf 88858040197222780681601030) (lf 85765396856856) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 12175328513094792527882) (lf 8043645209526441345082) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 7852679219) (lf 122609103093808) (lf 7852679219) (lf 7852679219))) (node (node (lf 82209907429036952849072136) (lf 981874338628845584) (lf 9002812838871671652388) (lf 82209907429036952849072136)) (node (lf 855780147877691534) (lf 1008923970718318616) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 5704933397) (lf 8265123247394833252438) (lf 5704933397) (lf 5704933397)) (node (lf 68727329366077) (lf 1004413780731969604) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 1677910025) (lf 113260637044788) (lf 8707746001783609655338) (lf 1677910025)) (node (lf 101717107957911) (lf 95665028186152) (lf 101717107957911) (lf 101717107957911)) (node (lf 121510733373595) (lf 1004423672578670604) (lf 121510733373595) (lf 121510733373595)) (node (lf 3162371) (lf 6567707497755597504520) (lf 3162371) (lf 3162371)))) (node (node (node (lf 4630585349) (lf 3506491) (lf 990868890009862156) (lf 4630585349)) (node (lf 1826971) (lf 954842291477217296) (lf 9002857885863061717048) (lf 1826971)) (node (lf 106115557171361) (lf 12214255668) (lf 106115557171361) (lf 106115557171361)) (node (lf 7986798663) (lf 1004400584578973734) (lf 7986798663) (lf 7986798663))) (node (node (lf 13624500363) (lf 3342691) (lf 7305757411287486660628) (lf 13624500363)) (node (lf 26940786647049) (lf 123151745089560) (lf 26940786647049) (lf 26940786647049)) (node (lf 114912858300615) (lf 7896134310629814681664) (lf 114912858300615) (lf 114912858300615)) (node (lf 68727329415221) (lf 860288695843356722) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 3422724115) (lf 113262784528408) (lf 8707745998485074772004) (lf 3422724115)) (node (lf 1466419) (lf 783712104586002460) (lf 1466419) (lf 1466419)) (node (lf 64327135043605) (lf 1004396184519131144) (lf 64327135043605) (lf 64327135043605)) (node (lf 141304224653533) (lf 909835982755938374) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 10537361547) (lf 1135007172595253302) (lf 990889780730806320) (lf 10537361547)) (node (lf 31339772715033) (lf 1135007169977434152) (lf 31339772715033) (lf 31339772715033)) (node (lf 53332555767837) (lf 860288693830090772) (lf 53332555767837) (lf 53332555767837)) (node (lf 3195149) (lf 6567788562548890320904) (lf 3195149) (lf 3195149)))) (node (node (node (lf 13221798021) (lf 3293509) (lf 9002956940865608237068) (lf 13221798021)) (node (lf 6509830161) (lf 963849490866274320) (lf 8707800059272789360708) (lf 6509830161)) (node (lf 1459221260487139394) (lf 1135012667535654964) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 15772246187) (lf 860285396771553322) (lf 15772246187) (lf 15772246187))) (node (node (lf 10537246853) (lf 3277173) (lf 8117513229723985657876) (lf 10537246853)) (node (lf 15772115115) (lf 123151745187864) (lf 15772115115) (lf 15772115115)) (node (lf 1513271053890756686) (lf 123159127523406) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 2023639) (lf 860290895269298232) (lf 2023639) (lf 2023639))) (node (node (lf 29139004465171) (lf 10940022812) (lf 990883183661023270) (lf 29139004465171)) (node (lf 8929061901273685835922) (lf 9297996768450533867548) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1098999269653250196) (lf 945860934235734024) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 1007727) (lf 1062960569982378058) (lf 1007727) (lf 1007727))) (node (node (lf 51129505521685) (lf 13826023502) (lf 1062952873400696880) (lf 51129505521685)) (node (lf 138001394393267) (lf 917544) (lf 138001394393267) (lf 138001394393267)) (node (lf 139103322218653) (lf 945860935041040404) (lf 139103322218653) (lf 139103322218653)) (node (lf 3375389) (lf 936823494652854280) (lf 3375389) (lf 3375389)))) (node (node (node (lf 13356032135) (lf 3539279) (lf 8707610881700160389140) (lf 13356032135)) (node (lf 1400995) (lf 116557896908816) (lf 1400995) (lf 1400995)) (node (lf 14430036103) (lf 1135023662652096564) (lf 14430036103) (lf 14430036103)) (node (lf 16040943791) (lf 1098971775352168490) (lf 16040943791) (lf 16040943791))) (node (node (lf 13892706439) (lf 3539327) (lf 828752495148138532) (lf 13892706439)) (node (lf 129753781928076) (lf 1008911876090232856) (lf 129753781928076) (lf 129753781928076)) (node (lf 118211795902611) (lf 138553498501216) (lf 118211795902611) (lf 118211795902611)) (node (lf 8255135803) (lf 1004411581171810364) (lf 8255135803) (lf 8255135803))) (node (node (lf 116558232961156) (lf 1335336) (lf 801734195516145706) (lf 116558232961156)) (node (lf 64325255864341) (lf 8265069172313467502620) (lf 64325255864341) (lf 64325255864341)) (node (lf 6510272537) (lf 105012756086796) (lf 6510272537) (lf 6510272537)) (node (lf 2023615) (lf 1099008064269221996) (lf 2023615) (lf 2023615))) (node (node (lf 121508719730843) (lf 113257214492739) (lf 945870276460675120) (lf 121508719730843)) (node (lf 68723839311925) (lf 954858784151732270) (lf 68723839311925) (lf 68723839311925)) (node (lf 1827023) (lf 105014366699556) (lf 1827023) (lf 1827023)) (node (lf 3309861) (lf 7674692286165279014920) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 1335431) (lf 3195187) (lf 738667307924226060) (lf 1335431)) (node (lf 778267) (lf 1008885487810838544) (lf 9002857882564526833714) (lf 778267)) (node (lf 516143) (lf 11677859886) (lf 516143) (lf 516143)) (node (lf 1925283) (lf 990882084351082532) (lf 1925283) (lf 1925283))) (node (node (lf 2885804043) (lf 3293533) (lf 7305712375291212873748) (lf 2885804043)) (node (lf 100617059360903) (lf 1008892084880637976) (lf 100617059360903) (lf 100617059360903)) (node (lf 120410416439435) (lf 116560715481146) (lf 120410416439435) (lf 120410416439435)) (node (lf 7718199347) (lf 115461539381296) (lf 7718199347) (lf 7718199347))) (node (node (lf 88520417976457) (lf 1134996725959720976) (lf 7748461263454904713252) (lf 88520417976457)) (node (lf 8781505959233624260750) (lf 783712100156768284) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 64327135158341) (lf 9298167939321234718810) (lf 64327135158341) (lf 64327135158341)) (node (lf 114852675792889672658288700) (lf 945863686705791044) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 3825410069) (lf 138549404860468) (lf 8117477213021594533930) (lf 3825410069)) (node (lf 135801968320663) (lf 426024) (lf 135801968320663) (lf 135801968320663)) (node (lf 8191345281055680184474) (lf 1099000914021089292) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 3260675) (lf 8117233999950018412552) (lf 3260675) (lf 3260675)))) (node (node (node (lf 2483200005) (lf 3350935) (lf 6936777489418304241676) (lf 2483200005)) (node (lf 1564815) (lf 7084333429808762830864) (lf 9002947957855609290808) (lf 1564815)) (node (lf 9445602264933595545760) (lf 1135007169977434164) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 8255283307) (lf 882796792805621798) (lf 8255283307) (lf 8255283307))) (node (node (lf 15944059559941) (lf 3260781) (lf 8117414150532183326740) (lf 15944059559941)) (node (lf 10920724719606218145800) (lf 819750793317302296) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 113813078204559) (lf 954868681635692608) (lf 113813078204559) (lf 113813078204559)) (node (lf 13724936101522781667380) (lf 882810542271004722) (lf 13724936101522781667380) (lf 13724936101522781667380))) (node (node (lf 10134659219) (lf 123156241842200) (lf 8117504231320823922724) (lf 10134659219)) (node (lf 92484965266054652776169490) (lf 10469408796) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 134704470319301) (lf 122604673695752) (lf 134704470319301) (lf 134704470319301)) (node (lf 139104664527037) (lf 945864779774967878) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 14698111123) (lf 13087752250) (lf 882806686598234160) (lf 14698111123)) (node (lf 35737953443865) (lf 12885426216) (lf 35737953443865) (lf 35737953443865)) (node (lf 12839366271999406669852) (lf 860290892853379092) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 3375377) (lf 8117315064743311228936) (lf 3375377) (lf 3375377)))) (node (node (node (lf 2617319431) (lf 3227975) (lf 738671705970737172) (lf 2617319431)) (node (lf 15100813469) (lf 7084369458605781860368) (lf 9002956971651933814852) (lf 15100813469)) (node (lf 11953940565910645915652) (lf 14630469684) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 13429788193594314408036) (lf 860290894329774122) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 1140973575) (lf 3449251) (lf 9003001981259928535060) (lf 1140973575)) (node (lf 12684976293) (lf 12214255640) (lf 12684976293) (lf 12684976293)) (node (lf 14027448465) (lf 119860995244116) (lf 14027448465) (lf 14027448465)) (node (lf 16577650871) (lf 1004411580903374904) (lf 16577650871) (lf 16577650871))) (node (node (lf 29139004465157) (lf 963877533110681628) (lf 9002812839971183280166) (lf 29139004465157)) (node (lf 64325255864371) (lf 7896071240443822080028) (lf 64325255864371) (lf 64325255864371)) (node (lf 7986667591) (lf 1004423672310235144) (lf 7986667591) (lf 7986667591)) (node (lf 115457138689183988937637950) (lf 990906273606893648) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 51131384569877) (lf 14631067738) (lf 936856480001851440) (lf 51131384569877)) (node (lf 9224227824150620029098) (lf 963886874261880872) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 9298167940976811344028) (lf 990873288258060308) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 3490077) (lf 1098953083654111240) (lf 3490077) (lf 3490077)))) (node (node (node (lf 22541129293831) (lf 3162451) (lf 7453250299084138692628) (lf 22541129293831)) (node (lf 10773348927599102173218) (lf 9664593936) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 13356277897) (lf 1135030259721961524) (lf 13356277897) (lf 13356277897)) (node (lf 70926084186193) (lf 122607492284464) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 9346855575561) (lf 734172510832263184) (lf 909817289648767012) (lf 9346855575561)) (node (lf 1433647) (lf 14227767320) (lf 1433647) (lf 1433647)) (node (lf 133605361377491) (lf 8265096221399022469198) (lf 133605361377491) (lf 133605361377491)) (node (lf 16980598971) (lf 1004418178241675324) (lf 16980598971) (lf 16980598971))) (node (node (lf 3691192343) (lf 123156241842216) (lf 909820588183650346) (lf 3691192343)) (node (lf 64324987297813) (lf 8265105201110486532124) (lf 64324987297813) (lf 64324987297813)) (node (lf 189121772027928) (lf 1004400582834143244) (lf 189121772027928) (lf 189121772027928)) (node (lf 8658067569) (lf 6051162634893771505672) (lf 8658067569) (lf 8658067569))) (node (node (lf 103914654638221) (lf 1008922875703066708) (lf 990907372917112880) (lf 103914654638221)) (node (lf 11658900734477227950108) (lf 7084369475098456277038) (lf 11658900734477227950108) (lf 11658900734477227950108)) (node (lf 141302345474257) (lf 860288694903832612) (lf 141302345474257) (lf 141302345474257)) (node (lf 3309863) (lf 8117450172732132589576) (lf 3309863) (lf 3309863)))))))
set_option maxRecDepth 524288 in
private def p38294 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3fe29f1c06b008e024a9f0c12f109d4f7e866851724bd4f7686f92630a4249ba9edc4450082059c9cb845c8a131ac428453d9836e033c10553d79bd63dbc2908f34a7ab479c84b8521240514260a78508a7a7114432b862487c3108c1f053d1809201ac049480f907e203a02bc05708c54f3e0a2850aa79b00640108092a797007404953c980d60a9a9e3c5f30bea14129e2c2cf07bd0d061388340a787114c0a28508a7831bfc1f053bf88a614223d8c8a30f610a8e13a82a2a55f038420e86710f0a135498f868d10234abc40853bd81c20c321f1c42307c54eee21186ff07c54ee612d80d502550c76213831ca76f108412e843aa76b0c649d9c6770c4915fe2ad857e88b3111422c53b184de026c16644438f2a110a9d7c64304de026c9bb82cd275b220c3da4f859f0a3f3c085902e9f0b04340878f84a757421c0ce8fcea753014c0b853a78efe1c7a9d2c4230d461a9c1f253a3807a117a9d0c4230d461a9c1ef539f84de0294166445f8c52117a9cec6290c861114137809b007a0b34402845e90af228c42b428780ae0a1a9cdc139007e0dfc29192cb27334b1c0b347d191461f429cbc8590fa720fc3e9539582c207929c9c4210f2a099421f53918f1e1d2a9c7c4d50f0a19c49c6c8ab27172334465868ca7131e541328440a70f19c420f832b01c20c2a464c8e711d223229c2c0ed0255104620893838f1e11029c0c78308614dfe2f4878509aa17f29bec26108811d3e06a80cf0e9e01bc016537b888a18a422d53798c4e00d4970537781364ba29bac6270e2e198a9b9c8830fdd4dc634b852f026e059c1a0936f825e1f2a9b6d3370f161df2999c2632665182e3ca860aa6d71b94376877ca6d306742978166903b0294165412f91c22072094c12f045604a29b3c19d21154d961398053050d28fe192832f147d182e2f882650c15439e9b282b90566439a9b2d163055a446a89bd1370c5e18ac9325137a26e189c89c5363856e0ac48735361a1f60ab48a7535f8c4a1b1c333535d829e14321c8c41d07214d6e01b845b26b3021c9abc7ab10a14d562b993538aee2bfa987c419261d4d4601b845aa69f113c03880f908f14d361ca928ea69700b494a834b07494d2605684a4a68f06ec0db84a4a68b13542678a74a68723c44085341833a4cfe82f82ad20e54cf6453933b91d21f6299cc68d255e21c299bc6fb0df2189299ac261266703b40965331a202454c1568fd6854b09d4152532f815a129a947c275251d4cb621087930786110a995c653094e128c01287010c494ca62108442a64f087408a532584c204ba991c1ad0b1d4c8633883250d194c7e338828b0619131e2fb80f9098d4c7605684a8a6371c0427c85a0a63303b409453178bd2096498785fd262b2124456c8af11594c4e130812ca623103c3a3530f84b210d2986c6f703660f3a985c28700ae014c2ab53098d9a1d22983c6b1029e0d4a982c0ed042b098409242138426089c10a530386d614dc09b8168a6030efc1db8c82a5ff18ec032846ea5fb0ab497dc28125f3022497bc7f10f57238c3d552f5809a05c2979c14325dd4bc6131879509c64afa977c04d040605c2976c8bd0fe54bae38a8662a5d300c408580c2a5cf1e6442752e58e2a14d436152e384d600ec14252e184d64b7e1bd8284a5bb190c33052db88b64b6633192d790a622f646e88bca5ab0dec968c7170d85201696888048f431e8446b86c2a5a71b7c0c783a490cf219c968c8e1109d4b3e31680410a6e117a966c523027205a2965c62f06fe0a12964c6df031e15b23e0c11711ce23a43e052c78fea1f3e46287cea58b031c961c86711c21ed2960c6e10dce1df20bdc6fd0b4105d60bd801502e94afe2f8860aa573114495c4399873201cc15352bda56a05c295dc6410cc54ae632b80b7094d4ade312867b0d461df295ac141027e090a263c679098d0c6e213831aa4f717dc33c84ca8e9f07b40fc80cf048604fc93d474d8e9a1d843a7527b84ea036401681ed03f249ea945c27925154ace2fb84c690c7228c43152a9a5522012958c75f0d1a23bc957c8f1118d216e47088668f331e6442d52ad84e60a1a94fc44d253d4aae321864121e1220e470880490bb1e6c434482d8c864aaa003c0070006190c16547a78f4e20b240fc7a111051e6e3cd885c8ffb1ff4471881ea55722e433152a991c222e2953c47d23d14a963bf868ca547238c3fe52a1a0620bb481c529f8a96118a18bc427062d4a763fe88e3100d1fee47087faa5372084404c8dd10114a6645587c5919a1f1294bc189031a00b294ac18b030e00b2949c5f301de03ac01684fb0b42167c32984a688831084220529181c20c9c08b528f80ee0a9a472c82f11e22392219c41908654a360a18352a517050c3538352a51306dc0dd84a8a50b08ac1198210a4fb490c1bd9120850309ac140503fa5024a1493e5023a07e408c1b4904ca50b4a14896835b243d4a1e3b4876105aa0f8a940d28106e20d641b69116a4ff49fc1b8836d22114a161af837522194a0e87c8369235949f693e9281a5020d941bd910aa50344941b09214a4ff43dc1bd91cca4fb44649058369246d49ee0398242a4f301442315277809a05e293ac5130a4a435a939c4450a5a1162809d27324ea00c401a9012a4eb49cc7c8803b1ef949ce0198039007e3dfa938c2590861) (ReplayFast.packedGroup 6 0x2122a27c0ed063551362eb9438a8971e2421954498f1210cc98ad3150bf9511e07184b0a88b1bf42d1544390962342a20c797109d50fe29591bea87b138ca1dc263257d50e612f8606a86f19bc34654358bfa22b4467543390e21efaa18c679063550be339830ca7ab4fc49ea542d9fa614ac7ef542b822e50a69c0868ca84f207c42a54258de61632a11c721280f235c45353fba6fe4a6408b44438842110a9fac80f0fd94f7e8e59179237e4e7481753c580ce01a412153bd8f461faa9dac22511694e6e08a868b27031f2446853718036024a9b4c62d280d4d8e239856ea6c3038c08b535ba1f618b4884535180924ab241cc83911614d2e0a786b106a94cae38f86270e411d3e026874ea52703a49494315884e0c52991c42526954b6e22292daa63f109c9da531784e24dc2985c44526b54bf601a92fca61309cc985530384ea4fea975d3f127bd4abe19892aea5cb4d8c9b052e180664da296ac62725c94b2e31792d4a523189c9755273864a4c7a938c419262d28fe2f893f491ef107c9de48f5884e4f12479c331147d23c613a933691df10649c048e984d64e6a22fc44508bd239e2229350903b191440e48e38bd64c8a470c03f2595237e31792e091bb114499548cd80824c0a457c78b26110cfe138833e84fb09ac13e4435883210d2185c41f06150b2613782c8859b09bc16642cb84de0b2a24dc4490935228e12a92908bfb17a42fe4469888e11a2237c44708dd0e4e20e8392853b09b414e429984da0a6214dc26d05350a5e1368296861b107c18644978892125a184c41f06110a0e135828284ff09ac13f42c784de0b1a142c26b05090d161388344868709c41a14897883249c2218c419086110be20c842e885b1064216445b888a116a426c04124e5115e222845689db112c276446b888e11aa236c44708d911c6223847089d3112c27444f1889613c2275c44b09d5163e2f5858e896317bc258458b8bd6162a3f3c84d0fcd212e426884a9073213441c482b909a20aa3e4c84d0f91089645782248fbf22bc3ef4875915e21d241fc8af112d1f1e45787c6801f20fc00747f9907e1fe23dec83f0f791ece41f87b28f47228c3d1489f9146227a447c8a3111d1eee45187ba910b228c44248cb919a232a40ac8cd1029209646f882491af23a4473489391d2224a418c8e9106122ce47888b28f4b23c43d2489191e22242438c8f110e120be478882e918b231446b489d918a2272446c8c5111920f6462883c9137237444d487b91ba21ea435c8dd10d5206e46e881a8f7323743dc488b91c6222a43cc8e310f1206647188188c33238430c479791c21e5a43fc8e110fd1d7e47b875e916f23cc3af48b591ea1d7a459c8ef0ebd186645986188fdb22dc30c47eb916a1862112c7eb04491fa63f482248fcf1fb411247e38fce08923d2c7e30449003e3d2800e8f471e8c007479f8f3e003a3cec79d001d1e5e3cb800e8fb309342f485fd114e23a43ec81ab03ca239c37a871f114a23c4417836b079d4b7e135862725bd508602a854708c50f3e20d83ce87a3106c1e8458d8bd6163225ac5ef096912ce2f784b2892b112424a449988921262249c449092513be22584eea4eb14b493a41c38be6070a9f2c42327c905ee2f9817a8887099422153c984ea4f2293cc44d24f1015e2268056a7a709dc9e953c188464f029e7c453279d4dfe12b937ea61f1e24987539f8c8a4e7a9c2c26127094d1e2289346a69311449a4535d8d624d7298ec45126394b3e22292cea5c718ac971530d88364c32997c451265d4bfe22392fea63717cc98d4319884e0c6218fc427063d132e2fb84caa83f114493c459d8be61672231c44d08c512ae22884aa894b114425244a388a2128a946c279251913162fb84c4898717dc26144c98bee13221d1c42507450e9e21283a6875310941d4450588a614121f2c42307c90f7e21183de87bb108c1ee42a784ea0a9a1a7c279069d0d4e13c83528a1b114c286450788a6141a150c275054115c62fa85708adf17d42b7456d8bea15b21d0c42507410e9621283a486af09e41ab435184f20d421aac27906a90b7613b82dc88f3113c23c44a788a2129a254c4510951142e229850a8ad317d42b4456b8bea15aa21ec421087910fe210843e8877108421d46078be2181a2d2c5f30b4916862f985a08b3f17cc2cf45a38be6168a944c451251118162f886048c0717c430146098be218229fcc44f27f14f1e22993c6850f09cc143441184ba1042964c5f525914c1e13c9306a5a71094969439984ea0e62a0ec055253d506e02393cb02e14dbe09b834126de05a2a0cc12d00de0a923eac8df0fa9505e3eb81e4a82b442438a9104a82705140bc5411862e03d407680928fcb1f94112540fa72e1172400c8df1001209e46f8826a81b020c7e7540b8372082aa04c1db1f19501e360940588ba500e42b88d8a80304dc9ed53ff84ba11029fec7d111b14fee03793f70549070e0e1817a862b1df418a8242a7f301dc23c53f781ea03c4016445d888a11729fac5d30c0d4fce84991d503b640da943c1c1250d4fc628a852f0a56431a9f7c6fd0ba21d22284c4530a114fb612583eb27d706ac0f253e98a46496a9f3c24d116207943f0c84d0fc14f9637f83de9f1703541094f7da7ca3e2c0ef81e11ef93e2e7cf81db1f154f967cd8f8703ba)) (q (ReplayFast.packedGroup 6 0x1af2ae4c54524f1571e21184252b8b053c3588356ab87192c33355c1ab32030a3f4c8150fd156fe0cd8aacab7b059c9fe86c0ab7731541938bfaab731a9c1a84c4b87d6312aadbc09b018d56d60118176ab671c34367559d8792566e32193b0ab331ee43f952c7840a49da727c6a51c8f1cf43674b3b967a2cec1f68b489c7301842374e35807e059c96382829c631a7c09e84ec9bdb150c6d2c14502ed2e663b487770ddd23a62118425084238e4ace8ded1c6238d41a893072a5656643538e471b4a30d45cc8e4f11d20efcacd55b1850a56be360959f918a1fd2718d59d1bda1094210959f084a38e42108c351732109c71855ad8e1a072420a55ab884610941a795a9802a4ab2acece39084a109c210959d186a2e64718ce3117dd38e62128421078a38e2ad3c04b08c5569634b86c0ab431a949e74e39ab42108471c95a507660edc56655a5954e0ed45ce55a3884a10841e255a1ab4256746f655a1ab3238d421284212b3f0d6cacd559dab3238d4212842126ca36941ae959b878a38e2718c3211c615666211842506a20d3ca9586a7002a36949568e4f06fe37b2acbc425084e01ac15055338ce254caacac41b0dea22caa43c78704aa0ccca4355938086564622b94a1a9420a02ac7c27704ea0c62ac6c5010ae11aae35786aa8e431bd4390558ba15a48fc1bf911caa2700b49fb9512ab1300fc13e5587a57e08ac95944b181ce12c2a03c5ab0de61e0412694b507f6501aac2c035057218bc1ba92f781164bdc141558380be00dc0459581a6ae1162abfc1c50e121682abec78b0d9a1bbaabdc7910ddd55e607480eb005955de2ea95758f2250e2ab9d451086955c60d586f5079d55be20493ba8c130994304556d8f0216ac2fe556b881a1102a73c25709a2539aab4c6d3030a0e4aab3c82710655596318845caa871e4c99454ab83560fcca5548ed87e623b2a55d5432955558e66d84cf19f1558694b856e8fbb232c3ee555f831e15c20a6c6f3284505260a68149048555762798568aab72c242dc8a9caaaf0944aab555984be1754302555787ee1e0c1dd8430aaab06e41f155538cf203e42645403a8061aeaa92c1852a495546a95903eaa9f0f44aa58432aa9b0f44aa5c8311085512e12c944aa8ef1bdca3b554983724f02aa3c255270e1e1c9a18841086955160d685b12729550ea8d81e6a64f09243e387df264d52c626a87850b6e52c2aa0d2990229538e3c2825729c554fe07a829f06391f163e28114820b13cc2b641018356106c124810503c6040408487db8fc61f540d241058fb61f5c3ea87a5020a0692a93c6792a4d54f618b8239075154ee3ca8606aa7310349c4553791961a12a9ac159048e0792a99c32b0d150e463ad8390aa63546c0f2552f86d23f7a0dac1b502da0832a96c339261954ae0a1834eaa53063c2b75407a80e1c7a415c82b0ebd508e3c09422aa4f03e418e55258da60e42a91c8a50bf9548600e8170aa3f1ae40b090deaa3b061436993b48c131e543045433a866045aa8dc7df106d23b60d586f511da079aa8cc2a5074d545e3f0871e8fb316e43ec551385a20c6a2c7c3d12a26163aa8ac3370749544e41f8836aa2306b42c6550f8466168aa86c28b075e452aa59c401296550c607c9430aa17116ca84c0c32a0f1ef442c5505859a017ca81c7a31019524e0ab9492a9ff084c942821129fe049aa80c7710e9553fe023808f036d53f638394fb85ae0f8aa66c423299953e602393c5005953de02394f5a78a024aa79c2330259512612c9448a9e3050c0bb54db85aa536aa77d451261d53b60418116a9d710cc0f394e98fbe2122a73c0e302295396a50845ca9c719bc071939aa8e31e34a3854e184564afaa59d4b3059e1104113822b2959537e3b69480a9bb0a7ca6dc347005951363c6944ca95306aca5441b7836a06dc01654d98ce2535e3c2938d0bf95356338868ca9530fcca54538384c24e0aa69c1bb04211f163e287e890e7224c43954d1836a05b410754b1a9624dfaa67c6db0ef912c633984b0a99b1c0c1f086ab8d561df2a65c673061553269bf88ab298f232c34454c58eca0c72a57c1b9295d530e32a82dca9831c1c1f154bf8dfa17243a554bd81c219c49cd54bb859e520411993baa9730fe43c18432a96f03841938114a96b16e43c085fca9670b3c3b0876507c608cca4054b19156232c990538f86564e3aa57c2cf295b52043b683e2a95706aca54c6f507a1529e3c194a588661c84a51c8d710851a3e06d821d0d1d52863fc8858a93f4d0c3df549d8f1a50f2a4dd295074d526607384b2a92f133430154958e121692a49c1a903c952461788128a91f034c066802ca91b13541999448a88f19bca23548b864e0384a435489809a0362a43c43328a20452a42c0eb025951fe338832928fd520e0769481859e0c6aa3fd45528861a2aa3ec8910fad23b639087e18fc223b2a3dc0ef025951e60d986f707a151de0d9858ea8eb0b7417b53b981da4ee2a39c06b0549508ea1185fca64f4c9c0f3547184be175c304546f84be4afaa36c1bb0b4551ae33784b0a8d308cc0935467835a16cca32c6f30b1d518e39f8556a8c3233c346545f838a1c242d1545d88e61312a2dc15b03c9516623984c90ea71dcc2b7468f87a20b0418d46898d1e1d4c3445457849a17f2a2ac24b28a71e1c21954518f8e) (q (ReplayFast.packedGroup 6 0xb146d482e51cae0d9c34ec6310086574a162c2c50d3a36cc769837f1cfa23a4213830117ed0b1634e8add05890b0e161883c95bb0da41b38de8907b18c4021844504da0a2c14895f08d370d9c34d42c58c62010c22282c48d3b18c4021869d1b6653943f6433f827a0cfa3f6c63100860a141ad86eb1b6d1a763188043088a1a6c1b382c5850a0b143f7469b8c62010c22e88590ff20a141b986eb1d6d0ff6211842104121d0420a433f8d3e13ba0eacabf1b36075475d8ef11b7e010c3188367067e1fdc42b845d0a5a36fa162c8e904da108c2128427187231145fb833d05890cfe474828305523a1a0eacabf1b3608b411a81d51b1235f46b3820b008618c41b082850fde1fe419f429391d209b4211842705250cfe09b844515ba0cfc34d83c907fa35d234dc44511d209b4211842717e20a443cb80952c510ff6474826d0846109c210833d07d62fcc149c29305221fb43cb863d012a0b7219fc52d1681075655f8d9b180637146cd8ebf06c223a4211842703aa398c1e4963f17e1075609b803f06c257e4b1e96451e263cac31e861b089218ac14287ef0ff204bc19f870d03a90cfe474826d084e1b3c79886970e2e1fb41a0829317f9075601f83611a4a18ac14287ef0fea1fcc441812f107a22f40ea8e632c8a18f433141d5826e23a420b83c90c860b24166834307fa0ffc19f865f060e0c14051869b0d3a1e1c0ea838b276935b600683429807108c6018da11b660d8462283c91ad93686318804306f2574a601cc030a5a36ca601c361180614b46b6c631008636a4b1e96451bc618f430d82850fe622f49ba86632b6637a2601c3610792108c2128c3311d2109c5f8828b17352ce646288be907704bc41d4abf9b36381c55f95a31bfd2afe6b68abf18062ce421184210a4a10541048e1c9807300c6fc4b399bf22ce4601ce0306b223a41c48425084230d42158df6967337e44748389084a109c2928e1d0e8238a41af82e517de597c6f84add884610942108c33186a0fac59c4abf9bf223a41c48d6d157e18a47118add06ba300c6d04addac7a37c456e83c905e2380a56ec423084a30ca55fcdf911d20e246b68425157e36846018c391bf22afc6b68da118060eac3b487770dde23a41c485431c3204f456e4c0391d20e242118425084e10841ac835f1c0638a4101841505ca37c46fb83010d9a300a56ec5431c321a7c1a093e108ad2afe6fc8d6d1bae23a41c48df7033e1094213842115ba2afc1938a169baf37e44748389084a375c0908df71a620abc0cd8aa89c270a6430a83409baf37dc7098df911d20e242128dd71c461a0c6474dd79bf20d744748389084a109cb1e8df106022fba6cdcdd71b3656acb278d6cacc71e5c3e556618846109c2108c0907da301ab24c2af2c91593eae38e07084610942138421069e54ac1a880231b42186c35382dd1c5237c4b279663082a082417896611c3a1c5471156639c52381c6d0870d2cc30bc47118643118359844608662acc3215c967564f8846186c21382dd1be238a470c8e071b4214844748e0306fa593cb2fc3011bed593e211842708422fdc5f88bf30aaa0fb41f58bfd0bb22cb2adcc42708420dbcadc564d8ff60a6aadcc42b17e5366e6eb8d9b0c5a189c7038d8905de3caa6cdcdd708461094b2686292b7238a46cd82ef1eed375e19b8dd70c6218bcb024dd7ac9e592c6eb80432b8e23a4b2f853706fe4b3c42c88550ff2231414186c105521a5474f565f808623a4296845d10b21fe4af6828105523ac2b2ec34f2cb7005401180d8acb3117496b8660ab231174a1384ec9baf571c6eb95ed1bd2147c6d6804311d20aa4ac8565780460d3ab2ac425084259461e28e80ac9f592cae3833711d23c7c6e2803f2c9e5934b2882832ca70aa474656518d2a148cad7564f86fe5812968c5230d2a4b42b26c3372c09592e21184252a550b1614982c50c315926180842b0669591e14182a905563a02b22c423084e5802b21c61b06a15906731963f86023a32b1ec423084e1934b00563b8c864a42b1cc585093158de13f9635a5da1982b19c19f02cd349e693803700623622693cd49007a349ab18c85d092d58be40687bb2b6d58b61958333158158ae35293beac53108c213961aac4f1a94312562585061fdc3d896238346583ab10d35708b9587e04d809d1cc657e4789561d8c5a0dd4b04c0432c11586e17e82f30c9a0b729fac64527ea4e7a402c80508b5586644182ccac2f081c0b955338c36199a408c32b2a66204447b56158c964cbab09c8550d2e584646286c0a80314dca00560f80c2022ab06c1090111582e008801d02ed5826a728282ac0f01840cd808aac0b108c2128f312b723afab01c17908261b3ab00c0ab05b957fe10482f4abfb026c06155fb850a1fdc42b845aa943528422d55f98846109cafbc657016e0b72afac645092d57ce0088462abe31e5c3f7828291d323a4af7c425084e0a8aaf6c423084a56e2af5c46f0c2a13b2af4c81f10c1579e3178369050557962f780e70449578e04587f18f561fc414055e1833a022aaefc7a30fed5776315828525da4aeaaedc01b01b157663f787f70fe6216c3dd88bd092e030c2698660abaf53a40f255d58346022aae9d4e5050957462c8931cab9f02943228498ab9b027406355cb8846109c326846300260b7235ec7f5118a) (ReplayFast.packedGroup 6 0x14cb0b57418c46188494b802d08ee15baa7fc25b29fd54a636f9528aad70974ab5573b8b9e5ceab9fc407059e5912b9ec0ab014e0c6ab9dc4f32e6d5ce601180150246080406c573783761682b9ac25f0c095cce1b983771f655cc6118822904195cbe32784aaae5b191c312407180e2090ab95c25b01d6090ab94d72906ce0dfc9155729a1aa0da4850509fa13e0da41b390cea13f427c1bf9226ae4f23a415682a91a755c963558354927b17dc0778242927724ec49e8624ae47092c12a8251141d2bceb919725189e0564579572582c2056c566572395362cf40ae8b5cae430fa41f58b44ae3f434c89f837f24d95c762079382ae3719d431257198eda4acaaa0c32b01c21354aa0937ea4e31e24938571781c6134c33784b2aa770994a9d5715816a165c25457138eca1db43a2571184ba10fab87c66f27194f1e28b852f0a5a3cd49e38f22ae1706b4b85570d849a0792b85c24d03cd5c262578cd8ae0f00fc1bf93fcae0b3d64b498e78ae071a5c1a0570186fe0dac6fd559180865642b7fc55b1c615bf61988116adf717c42fb8bdb17c2133c5f155d9a72e05a2ae9c5852ba657629b9c00108b9238613588e126e62072b7cc3d30635581e0199606ad4317d42fb96a0ad6717d42fb96b2ac6704e428b9632adef148c360559fab3e0a0ab7ac03f02cd5bce10285dcade317d42fb8e4927f23d02b77c5f50bee3b7c9fc8e3aaddb080c93b56ebadd60d6c1b68ebcadd73b641b08eb8a7c314649f052f780be4bdab74c39506a15b9e6e896931b555b961778de6adc70bac3a356e18f324bfab6fc53b278d560e0d19582adbb03f427256db8e2a1aeab6cc4450a6258ec96b93a2adaf008c0bc56d58d2a1b02b69c02302e14bf602f92fcada32164b67c7bd2bf95b360a18170ad971d0c2f056c9895e5a6ab63c45d2d8b541c063550b8212542ab61c1c90e1a177ab60c047279605dab47c2070be217cc2a4968eaccf14f4b3356a19bde4fe4707565f8be217cc2a296a12cbd5afe3dc857714f95af63a086cead6739049fc8f108f3f1124b59813d0f3d5aee02a8462ad73392c9fc8f44ad6f4f1c2898f66ad6b17c42f985b10b6e33bab59c585067d5ac635396af82860d52622c631188937c63538df0ad5b004c01196ab839205c2b54d5b72a0e117ab53c5f30bee4d22b52c5f10be61cf42f047ad8f5a0222b2fd5c90be208bc11b85f3283a597ab51c57919f55a863a085daad3f1d9c117969d88820f12b4dc0650c7611b29fec69527fa4b323cfc81f0f3d5a660858a748f3b1e744358ddc80c7018c3cb52c5a58a12623d0c7a110a95a5e6308b3f0b5a317a6bacd7510b15a562f885f30bb55a4e2f985f72d2302dc32b84aaad1f1d042ef568d8d4e0d52b45c0390272112c290967b27455a262f885f30e1a1782b43c5f30bee12940098462ad0b133c58356838be217dc5898b0b099e2c52b40c8c50d7559d61999674acff17d42f9935ca7fb4ff436154eb828653aaa65c0e7299559f62fa85f319ce16ac676567ba72e058ab3cc57d2cef222c42847b98bea29e42fa85f70f72134466947b98be217d467447ad8f721eb2b3ac7870cde09542699673a71610d29c6c78509aa4e349bf5671aa0e384a217c787085d4e2e9c58846acdf528c38f47f18fe20232b36c301053559ae28785132cce364ab34c5f50be604c409c81371b2635fc358850caccf17d42f99658accb050c9d453c78d4a4f1ab2fc20b0bb959660a2850685871a5c09b845d109e216442a812f0fa60b0ab29cd931afe4d76229935cac9f17cc2fb96478c96128ab22c709038a0f8ab20c3f907e62ba2b1fc60d08b952963c186f3294958e632096298c525962a34c22728d157c6032829aabb30274b1c4f979f2e0da41b58f909f2f3e5c1bf8fa8aba7185c27755b3813a1904aec555f87a60e541a754eb880e0d52a72c6fd0b394f862c28cde9f13192c2534edb84d62382769c657095138a604b82249c47104c17e4e1d8c2e126a70cc1091c2702740614e038bb606ec2f24df9837616926f8c3d306a9377604e8641092d375e1be92d103b623643e892cc9b530e541534d7d872a0d4a6bac7d302cd359e36f955e988b010c1424c03807600d47c443fd827a0d841a183fd05092b76318804305011ff6a13845c8fdb0aa4140469b8c62010cafd42c580865592161c8c5068623341f986c2852718c4021964711d1075655f829303aa366c16282c315ba36cc1bf8ed2858b143c16186310086117442c87f90d361fb46d942c38c62010c28795d28527075455f8d9b1b123afc4748dc505260e24ad18eda852723a4b29813706ce00fc3fe8f3105263bc413e81370a1e1fbc3fb812f0fa20d040b4869f03be3c7c29d8f24852700fc1b3813711d20b1414c41d5957e075414982c28ffb18bc34b828306820ff609787ee85330ff43f782830c2218341a087fd05310ff63fd812f1c250b161729640858736246cd8ebf1b8a0d9c21382c317ee0b94731963f11d10b0e6e2852f0a523cc41fe8f248527075455f8d9b058a359c2968d9b1afa0b0c6ba813706ce18c4021844511d2108c2128427187231145fb833d05160a0c3f787f905250b0e09b83670a5a0b0a5fed4b90f4a2102161c8e9084610942138c39188a0b0c5fb42c5858a1494162852d1bba0ff42958de8907b092ca7542c585ca)))) (q (q (ReplayFast.packedGroup 6 0x615e26a8cb288e301942384a3d94be28f4531585586562ffa9c8c40f272158b648e8329121130161938c04947b0ca451e5311a62228eaaddd5bb06660cac5f9531194b60ca45284c0d8eda1d949884a47981a615c5234cc5ac5a6152606cc0d06560c9c662562dac5a0cccc2c4c0d981a0ccc6165855b0aa2a3ac2bca6d06522a22b16cccb064e30ba509d8572c5a28641948a12b0b30cac607585795f228841938ac6b0ab29241948a6eafb71dccbed971ab0a705142a65851802e009406c584f88ea01e2c26d32904520e9aaedc0112bb55f0e3b687732f85612e19c9530b0931dec3bc81472f49611e16a80b8b08b1e1c21857bfad1a5efac21c0b3305561065b08c9907e63332c1fc5ad195d60f69158361228160ee894921906d2493ac19d8330b4960e60ac8380b06f1a9c1a94c9b81de13125aacb5518aa326c1f78b62b06b18c497e58338b4613ec2f2583181d601e2bfec76d0ee613f4bfe582f8eda0b941f0982aa9d753acb3252fb806a4beab84c6832e114be601a92f904f9607e5aa981eb05b09641268253153560ae32882dcb053096c06a8124b04f154c2ee577d84525df2c12c0eb031601e2c11c65105e960861b19214b03f333c5b183f31935607691b90a906d6482aab0d7d52ac1606e13c86250696523a5abc3e907ea0fdc5ab57e984525fa2653d721194e2d4c1fd8c46b0332bdc1238b60b02f1a9cc02581584ee09cc17b57ef85de04a20f5c3f52fde53a40f55813996632c42678ca8b02318a4bb94c498eda1dcc31086b309fa00b25aacb55168e0fac6244b5587ea0fa45aa580f8c9e129ac06c0a9014e090aba5d74b14690f560a583d5069d602e54f816115ad53ce11394f2b01308c41d25807afa21532c02d7d10aa5600e11983e4b0035f7c4d257e784525f9a472c8e50e415ffe0be83a8affb1b2c35957fb8b56317abfcc15b17455cde2e79736afef15dc544553d84ee09d413c953cafeb0fd4aa257f38e7e1b3abf8cfbd056e43a2bf7c24b07ea10c2bf6c61b0cf520ee2e6931a87ff20ec1ff57eb874a0e8c0c582a4afd308e409657e7847204aa080c3ef02015f9627a856cafc7089c22047e18b761f829cac1ab07de4e52bf0c4730ad15f7e13a827907455f769a592c8aa6355c41f981ab2a615f6e23997c6afb3436428990caae6f13e4b9b57d7afa2359abeac453089e15a2be9c18f07524b24be8c27908a61ac431257cf84521d4abe6c6f703661632be5c27704ea54dabe4c3d3069d5f1e27a8568af8b13d496457ad8ade5eb42b457c38b4a08c42b84b2782ba2c9abe0cbcf02ba2e7a3f0c71f0fc20792a0cd47328315efe9a58552af7b056c0f457bb8ba251b2bdccc1d09a2305299ec159267903ee011801d01f55ede0c783a8a67b0fec99e574b8bf25d2abdad7b72f6a2d1abdbc15902b631d2bdac15d16f54f9e9f385fcae535ca48a0906b06d6444abc6cf972f1920ae20e86d3105655a2bd9c2270b415ec612d893caf5f174c2ab57ad8312142a98ac2310751427e3c49315112d41a684f9068af5717242d157a98aee34323f8c0350fe15e9e239867aaf4b052c12144718c7611c2bd1c1c5037a142abd0c4dd0c155e7e0c783a6ac9b59343f754a180865282003c8b91186220c3fc8007050157c631d95f0af17052cbc548ef84960fe4477579d9126210aaccc03b2b3257f2bcdc03b018a5666acc8280af3305640d24f9784f63e5c7d183671fd507a60f4821703d55e5e1bf9796a67b16e4a5a933d03d55e5e29b869c8fb31e043ec5795a7f24d3c18b513b8002116a636cc6d14b6134463e511180e60a9a5dacab917920ed45da4fa585760abc7d25069a27641a41b59110af274d2c1d45791838a0f92bc7c077054902369ab808caf1b3e5c7d9578b87aa0d52bc4c06b00d20ea294eca3f02e90a6e94e829a8fff1ffc43192fea75b4eb4afe5787909e5e163cc846eaeff1e1cbbf533389c64ccabc1c0331f595e061038174aeff1a14a218430aefb08e4092577b84c24ca2bbcc1490a195dde25c92b8aeeb1eec70940c98a1e177a062c0c900060312bb9c0372ee559c601e967127455dce0449771a6ae239abb7c095018554de0768316915754dc455576d862219eabb5c4df0cf55da6113823302495d9e12d820aaecb12e49975763808214dc34b9368aec31a5c09b8342aebf0034063575d84b60492badc1372e051d3e13a874ea52708cc949479f84e21e7a9fec52327f958de315963687fb1a7c1fe53f588924fd2a89d58f2a25537613c94dca97b0caca5e53238c424c8a96dc62925b55d0636d9740adb7189cb6d5759807a116a968c37d25a1375e3138dd6829b16ac0a655938c62564a408c6711021538e26994e2a8ff1e1ca3f548b84aa522aa8fc5bb2a3d1f661f887d8a62f0dac98b57578a565d12baac62908ad550612b9540ae1716b4b85575380760a02ba8c03d08b94aee31492baabcb107caf255478666551aa57c407295d52de12a94b6a91b095ca465273883e49caba7c6312e9d393e29d8e4ea78f143c9e34c038086300aac6c6db2b1955c61f99570a973092ca5c54b5849a52d251fc78d147d4e8e22293a2903b09bc40e48978f12225aad0c5432b415d3e021845aae9b089c119812aae0f148cb83574b979a13445ea57498136190c16557478a5a1172ba2c62d08b95d0e2c884a8ac2f) (q (ReplayFast.packedGroup 6 0x1a8c428887909b20cc4a5046a38bde17a4351487d90fa367475985ef0bd20b841778e771ef2190c34186290cc222ec26b487d9d66043401e85ef0bd2136443e88790f7a21449bd8f7905c657f473b594d821e3acaca5c10f25f9652644180a3059a06bc3cb59478d3e0d02ca2c78f0879650e32084988fdb18c43f6594180620222c9fc5b907f25232c9ec7850bf964ee26a84d318d5427e12c909eb2731b1cb8d5937884a1b643be4ed3816e3b4a887d10f06fe0da484e510fa0ce0dac88759358d560d42ad8c62f2b6103d607a82a6b2671ab4354877cb2631b6c3be86ad0ae164be078831a8d475d3c35184d6b25b0ce4a8d592b848e092450d46a390f6214a350c6a30d421df2c94c16d02de4fdaa17c0e7285d649e339828b11ed649636a8624b2471994312591784aa645aa15c25501c61e1c33784d32855204e36f8812b243174c301591f8dae6476239936304721322c8dce1325863772c8cc25501060cb4c8bd573022d6456199989caef71e4cbbd591397760cbc65159118f161d12c87c4732aa52f2629f8462972f1b5c2b745038a06169251cc79109ba180a519ca33172e28e41938bc8ab77481c29291e6a62347248e5871523992e3eadd9310946728cc1998329145d28ce5c7832b146564363c88606b217563c01693f700d60c72c84c275063d641e12a98d2b20b095421958ed8d4a1412beed8ed23c6481c29b9092af27134ca43566f881a4df2aa7c3f70f0659bcaab44a38ca6128a969c5d90e9920c6bee92d29027063ca9492c92f1e5e4a10bc7870ce2085c1858219043a553a10bc813268620c442083d1042e514a0b5c791257d05960b5800502c9640e63a8c4f14aa59d463359018c924daaaefc26b055a017caef827cb0830adcba94b1f963e2ca41948b22997307740f09088992b0efc1d98ae496b72d6c64a83f319712ee65918bcb07e62ee2653cca730812fae1889472972b2fac5ca574780665d1ab83c62f2e0d63fe3149758a5a3189c9684dd78072375abb6c6512ed962ce10298b2b14b1964c5257e58db65f92bd5c6fd2f555f1e36d97c6a93319cca4c5757806e5d5aba9c62b2ea55eee3c8943cae6f1c04b9b579f8dfa5eeabb2c6df2f3d56363279764aa930624ac6440b88165522c7ec32f06522e42c7dd2d708ad22ee43c88baada35b4422d58b5b16a14ac2969096b1f30afc4008844b1ef193c2514c2d958e15dc61653f1a2021a748ef52eba5d64fc4296851321b55ea6bd48d10b1eb0c8460f58f38eda1dcc2b898f184621682c77c5bd1137226c42956e1adc2213aa02c62d008214dca0286c4b1af635c5eb58edb1da425c298908ab1db14d429991e698530c841978c28b1d7092cc6758e989c604a2c73c0ed02496356c6a989cb1cb2bbcc71c57719595ea6bd48b15163315cc58c57a98af25ea28b0d1611fda0ab488c4beb97d60c841978c2ea86b1e14a1a868ab1c3194417c4b95972a2f1ac6fcab9155a0ca455258cfb19e6272c6ec57517cd22ae3c288ab0bf9636e5578bbf076a2ebac6ccbbf24e22f52c6bcbd5099e2f32c6ad443312d634ec679452b1a314c422e58cfa8866262afac0a52be94eb69d6881c8387070c7c453bd80ca4ef289ecce319c2133c66850f3a27a207487958cd97262f0c1948be2b1972f442bb8aaeb1930adc97c4a079286281c2bb8a0a92fb248c4be857712fd631e85590b30a3e42bac62c2b91f69630e09c852127b56306462880ab17f18bc90458bd806e4da29add35b0c5e18c48f35241b17a14dc2909240b17b48f4291923ab177018498558b98d2e1b0ac5bc00b27b562d68f3852f211562ce026853d28254f86846909321164f848484ccb8d2a1b0a607c867092d2b061928ac097d7332c1928c0e972b2fac1948b94b05b0facc164fbdb16662d47de8faeb16b0acc15c90e8b167459488e82ad1fe162c633a931d19353ef61558fbcb15f19048bf408d91ce00dc046586184f261828b7c06100be45bac56c0410a6e4da2c2cc6b130b162ae01f8f9cb15318ac14158a78c5e5662c52c629226d622e328867ab033622cc0c538b8f0e4e2ca2a58a38b5a337ac16c1ab10796066c169818b1430524283589f84b2094449f50d7a1ae147c864570d835a16b4b86589d8f0e10d2c4dc631294162663c3868ab12f1e1c3435895833a42a2c49c7870d0e6246a219452b11f08a411c8126b11b0b4406682f6b11760b4128824b153d62260a78552b10f0b3c0dc840707c5621605d82f2b1071bcc0d685b30b1962062298019089a00acc3fc1710a9d20e6a5a8839295161f608285e0b06706fcc19554589f21792a8dc3ef261a546caa2587b9fe6042482358438c9e12e42514c318ef61de432882dd308602bc1214c1398620ccc60958798b9a1d12c3bc3f1192561d682281091fe161ce13b827305e561c6032829ca8b716eca2d48e591ca52a2c37c2290c0d30162e98748947b301451e4b6587de0fc45b24a2587ea0fa4512586d8b9651b2c35c04501b107ae0ac81eab0d30bac1709644b0cf0de486a4c3198260c9c6185865848e618e0ac984aadc7191c333520ba152482c1b39118990f1db43b282ef2dc53016643833318096186c24802c91db1a0c476585facb64bd2c2ec1ff04cd616e2399528afaf19d423997d6b0b3053c28558558b921d12643d855190d304e667832b1825) (ReplayFast.packedGroup 6 0x96c06a8210893f3e0c7c783691efd1276cc084cd0ae2182c24e849f0d6a1d642f7821f04361d546878cb70c0a089c6838c51161a13cc63c4d078ae2127424f86b50eb217bc10f821b0eaa341a302ccb7093e13342b88d0f0c16127435a87590bde087c10d87550c0a341e2e38c78996f133424e85ef0ae2656c5b34b0d899a15c4687860b093a127c35a87590bde087c10d87550bda32dc6838b0d2a2e33ec2e399689a1f1e342e4860298f332a466d8afd2a2e3342628c5a10ec2180a5eec5ef0bd233fc5bb815b0dd62f746358175077a36e24ffc04532a5166e30d86ce8ae317bc2f48cd7093b1274c8e95b30f22127221dc261087513661318604897f528c219449d893e1334a4b849d0d4a12fc239997c8983056463944bf899a15c42608c51292d127626694970ae212fc2cd84d90bce17a424e89ff09e650ea25fc45308a2113ccbc449dae3666343828625093a4acc11f84bf0ef915c626094970b36136424f85eb0bd2133463c8d0e8983166ccbf9497099a1304239950e8983525c2cd84d90bd25c6411984c10ae21dacb8885a0ae331334a4b859b09b217a423984c931e65c462798ce0aa9f0f0cb885399ab1200fc09b9398a92f56cc2cdd4972a9e166c2e399848b37553c26c859aaa9f133495f82290456516263cc53b287531462c8943a96bf1794abf4b43838a1c241f044ff9ed2148479644d98bda13fc2f484d919d113fe26c85eb0bda1334305860328de13fc67341eb877607aa27fc5a709b217b42e48c791602136424f86b50eb2087c10d87550bda13fc5af954f168513fe35a84ff07f60fe4628551787f213fa26cc4d904724d8e36b9362897f1dac2b284be8ae308fc11c85e7099a1df423985710b32130a615c8b925b913fe2dd951728b5136624f84cd09b213fc61586a5287711cccc44c2b8ee6143c23997ac89ff133427f4a4788a2658a26cc4cd09b213fe23984c889b3127c26684ff0d4a1dccbea867509b2189227fc773331215b425e971889b317a426684d904524afc4f144d98ee64d8a24fc4cd09b2660424f8a4732ca4afc115943b09fe30aca2e44ffa876127c2669965257e08b411582293302180c2e38a470bce276c4ec996b0ee65c6c27f856cb2d71c143be92b30db6662aa1dc49f33021334cb286030b8e17bc668849f099a659495f82292876291c26c8b97090a11f42f78afd14ea2f34041852b1a9565963c8849eb23b133468dc7650ec66472523c49f0f2217bc2f68cd3093e660426686030b8e17b466e849f099a4afc115998128de50ec30584d90bda346ccb29991098e291c10f821b0bda32b45b58b0107f252e4a74945ab2cb659423e84c49a37127c26699810c06172463cc5ed19d930aecb299908b3717b466e449fb3021364266998f32d6127c2cd84730bda17a468c9991098e30ac5f38325316a17b42f48c790bda17a428786b91a36280ebcf81748b371334cc784d9330265ac24f99913329127ecc785ed0bd2665c24f84cd331e17a42f69998893f65accc799810bce17b42f484cd08a6666c247999d1406342c27d84f92e36130c264849f0b361644115823f29f2155accdd98f0bda17a4ccbc47319d165aecc799810bda17a4266844d332e666ccb5847308ea280c68584fb09f21184016971b093e03cc959596b889a17b42f4999d1406342c27d84f908c214e4b8d950f0992127ccb5599d89fe13cc4ff998cb33717b42f484cd331e11f4cccd98919d1665e26c9981331e6594266847d332b130c262877304724d8cad959658a1e118c02a852732ca164429785151bb1664e36b8568b32314ac29385151e4e164479056d380265b4acc7c5ef0bd2335abe3c4f32f8e55742b5876b04624a5c31284a10b496636b8d84c3331712743125719846208e4b8c85a4897f08cc25f85a4b31315ac2b482390ee61322cc1c5ef3305661ea748430b3036604cc2c5eb0bda339ac90c78d324166062f784cd32fe660423999838bd63352cc0c5ef0bd6660495f87630eca660c2b759818bde17ac114822b0ade1dcccc05983847266062648cd4b2ff17a42f58ceeb2fb130c262877332f708e42b855b38bda17a4674550f898613143b6950ea5c756cc9715495838a5252cbcd7c309851c1638087050c4965de317851b0e320dec665597581de1322a13c62d284d5b5e00996d6b2e71b6c312597180a202b406c596f809e4ab2001c5ef0bd6000acb6c5271e4d65ae07b802cb2d317bc2f685e91a0a659e3c88602b2cb14bc6ef59638c961892cb0c03d329e219c22d449b8bde17ac05286450935657e3c686029cef124c73b994cb2bb21e4434595b8b965cd29bcd3791de51256cac845c8007217c3cc886b109e1254001845ab2b359dc2bd594f8bde17acca7595790aa2234351594d8bd617a4ca654278a3e1174a1399558bd617b434a84e8b2a702b4016594d8e2a16f2799c79908d536762f685e9033a145c2be8f4910fe22226b1c88d10c121ee05380ad2565124e2f785eb0c82124a351c19d0af91366ca98d630bde17a4351885f10f6653426c46a3b2a6358c3518f330bde17b46ce59538d46122c7995951911a15f2ca7c09d09293de6020852108b2509c7a4c5eb0bda04e42754e7790b622626cec47d1b3938ae0a2802c9b3b3d2445dc06108d521f63cc884f11cd1a8e759887d1c5618c42f785e92e9e))) (q (ReplayFast.packedGroup 6 0x5faa63cc9cb139200b249ac935126200b25c6c13d328d2e2e3b99473074d2d2e32584a89037206c5df8c09064a32ca40dd8fd31ea2f5a403c33b30291d7e13d910f24460d9c8664681aa0e031232fc5130a56415a31ac03b25c5105e2578c0e8677187c333429b8c3a199a14bc277321109fe964928e84fb54a4bc79764814710940c397a5013f1b641d2400791d2108c2138e8d04fe398c710833b1b12366c75f88071a920ac440d8e8d11d2201c6a482b100be0cec6cd8ebf1b1209f4795827f1cc6190c7108d250846105c21384211c0e075417a862b000e00d4101829b050231e420a80a3013e1fbc31c86350e1a220c3fd865f05920a5c34083cd07160ce43af8b2d17e6092c3f34807900e3a3413f8e210846109c5c6827f0676366c75f8e8d1c4210942138b8b06722e2240dc2eb1de20f245c648079d1a23a4154881a867709fc13e8e8d11d202ec17b833b05624d446a4433b84fe398c13e8f2b1d1a3884ba4880d0f6202ec474833b1a92349c02f960c867709fc731827d1e563a347109749100e4a8c65b88e885230424061427f9d1a09fc6c482910212352440d8e8d04fe362414881091a922d2c19d827d1e5623a4ba987ef0ff632deaf88e7085230a445a5ce8d11d20ac4154881b1a910cee74688e9084a108419d83210516320a19dc27f1b123a34148832b02120cec6a44b2f8072076c063433b84fa3cac13f8d89084e108cafb8f130c820cec40dd3511c0d0cee31596352ea50a4613f8d89084e108cafb8f1304fa3cac1488e072ea600ec14cd7750fed0a4621384232bee3c4c13e8f2b04fe362432082df1de20a6475f93511a4e0a447098f310f7a230c9ba429988461094ae295ed2c963c7c7988dd71b890a4621384232bee3c4c13e8f2b04fe3624b0f844911d209b46a48d2700be384c3da885b0f2e650c09e81370b063c7cad08dc484ff09f47958427084657dc789864101760b941708ef11c0e07541488e8d11d20aa405d8d9b1d7e0d8413e8f2b0c5609fc3f988bd08461084b1b866306521c6c792820516b20fcc64942919d1a23a41708e0705520b9477880bb1b363afc1b0827d1e5618ac13f87f3117a109c21195f71e261904b30866284fb32dc1f38e8d045a08d4213827d05c60bbc7318e211b120a4475f95ed2c963cc46e2820b06fa076c59642919b120f9c211822d046a109c1e493651b8a082c0ed8b2e84fb32dc7468423084e381c14c8e210c9a0ba416e8d8904fa0dec1b0960484fb381c01d802311d20aa413e87ef0fee1eec40d8ebf05225ab4703803b084e108c71095f72b9a3c4a148c42708463884afb8f13013a11241f388e904da08b421284211b8a4f640ed813701821e5c193829116950a667038cb70846109c7538e632bee19341748f1305ba3624224809d1b1200ec0118e8d11d20aa440d8ebf06c20cec13e82990fde002c3fd82969037108c212834e867736247468423084e0d845f888e9055200ec1b0827d0fde1fecaf88f0d0676577c6a48ecf0fe6206c3fb87bb066a0fac0604ea79c0e0f9c211842705820bcc05d8d9b1d7e0f241b08bf0996f3a344748ef105ce398c7108ea71a92017c15882f105da36246938cb71c0d3a9e7468ef105ce23a417882ed1b12381cb0f803b1d4d3b3e08684831e313a9e14d80651ce31214786429b9cc623a471082a90535388647483011cc5378602381769b2f5f64296851724b9287e1288255143d32e6321866283bf32e480a81df2061357e5b48ce50b7233823d6c7ad1c42357c6cb8f291ce23e3c9de8de11d9e00dc426819d26b1357e9a88d5e9b2f39c42668241045e3d14b53964f1b2e3dcc753812b021a1a0c53f4f459eaa3d847b9847d1e8a39c42fb97091d4d3d863d68e2105de11f47a28e71095e1334120822f0bee365c095848b2d32357a738ce711ec13dd61378f6781361e5a738c4871e521eb471093511abe00dca508f731ce21164a4b88589ce3121c79494a11ee639c47aa87ad1c420bbc6cb809d1ece18b47ba850f2d6d525e3d68e2105de365c9a88d5f0f7a525cacf4f678f5a38841778d9726a2357c01b8f66a94339c47aa84871e521eb471093511abe4ab40278d97013a18a401b85f10bee5b74a8453bd8f5a4d947104f83876228f2738c4871e521eb471093511abe00dcb4996a72c9e39c46cb8f73013618a47b3d4972a113b9e3608b390cc1392e13693bc8f5b392c7948f831c963ca43d684871ec25a9c7aa85f724f211f47a284af1dce156c7b385411bc2067457e4ee78bea17dc6694ecf821e3a9a725ce4b1abe18c4a8794a09c9718c40218ea708b6528442c82b505521fe47738e4b188a01ac6d486eb1d9d1eb66cb803b0f5a357c2468f612b323ca4318951108ba21643de95172b3d3b3e7ba83691d9d567e06195fd013a39c4b498f54ab331eb47c15517821a3a9aa88c50f0a565adc7ba5509aa12239aa87c2b71d4d525e0848ea68f5b365c01d8ea7056e0424a4b8f55013a030c7c787aca92f17cc2fb96931ce2566431596471ee53e3e2fa85f700be0184b5c4c0f981e5d3a7c1c48b1abd36e6317959f199513be09c85230d2a13ba683c05101b132de04d829b996e183c306829b059532de1408c790fde184c44182ca98f359341404b2995722ca40ac8ba898a316c4a8847c581c21f12586c57517a1181636486248ae3) (q (ReplayFast.packedGroup 6 0x19bc45541019396040414d8e21124124aea4f9496924324344b2845112ba134c4a78621070e00ac1a9802100324ab4153894b06620ebc490914b238a43dc2468d489243252c00c92ad129e00ac49093cd02e2020c375978c9253093c04196fc8537040414d89ca924b0e6c15347e784ba0d5e3c984408537188401594b306aa668c71089508203272c14d890d0b4e1144310802b089e114c12487e729662494080835506ae24ac4d68989134617bc07183f102b2106c0d581e50fae1e940be81810ad626c21abd9a31371040649294b3121a11440158621070e0d5c0e4892913f6271c2f78100925326fc12485a730c62652492c90d08a224940718936924b52cc4868925125224ae310802b06aa668a492c451128e52cc49281ab1255251e2f78936924b52cc20e8249128e24ac4d08225106e55c419c89249343188430e844f08a605f40c2856b1275246e0e485e092274a649bf47e793960a6ca5988fd121a169c2288249005600840138019089e114c4f489d713ca26fc49a85ef01c64dfc0d58577116227743f38d67135123f620793888537272c14d953b12361e4cab588fd0af26204489429b939638844e580270032036414d497ba36e481c1b4910492d31bd4cc5429b92d20a6c4ac897b005600840138019081e4f3449a817101063df24b4c45113ae25644f484d3296625a44df89ed335a54ec4f249698032103c95682fc8203268419c8969005600644a3817102fe05641d88101210910163c784052fc64f02cd6c7d9132951ae82c900f0212481a439d46b10e6238acd5c1610d721f82390c3f30e41114633c844f08a203e426557d58dae5f52cd4c57733521b5c4fe59a98aee5f544fe527b81f249eacd3d68d2696052c0bd59a5878610f2cd1c3c30db20e94114932cb3434a3ca934c4b87f22cea5abcb3b16ae312accfc5bb16dd667691f914106da493accdd139247a0dcc86657d3afa62f5acccd99906f6525acccd99920e20d94830599986c60df488b59978e6e1cac3be587db0fa1792472c3f311c96656130932ca817101ca0558478382611acc6c24d0b5a4f9acc5c5b9049a508a887c65507b20b723afd10f0ebd6606cc08b9cb30b098c0b5496b930225ac1948972975b0eec1d88bacb3032ea41948b88ac4f113cb139684b2ff191c324877cb2f316d45ec57d398220ccc51a46df8dbe5f4a65fd979197d63d6c7a8331065e2862cbec6a50d9d32fe62a8cbf14b565e6cbc8a5106622e72cbcc32f066628c2535c32f14d565ae9d986250c9a0c6a550d7b51542058456c58fdb1fa2ae2663cccd15f615dc66359698ec21acacb2c1b704b6090c09580cb2529658e36c957cb2b7191c326944eb2a70c4417b5951840a5cd2ca2d527301e6512ca3c32f065a29fa608ca6918222efaca2d2b9063164763c8946e9a3315e468c590986e614b4b0458fd94420cb457c58f594222ab41998ab8b1e71a9428558c78d8e18929dbc40d276d631626a87d895d32bec1f88ae8b06715dc6754cbf865a2ea2542ca85197e2f8abecd7d9216a14ac86157d98a5a14bc92657c1aa4e4ae265fc32d197d5ede1988333178532761fd8c9caf5b5f0455757a580da024abc9d0cd0a4e43227c1cf8314255dd636c83a8985316442f04c0b9852302c1928cbeae3317942f085910aa5559ec1985e094e300f408695fc9497186cab348f391e629c45254c11866232ca538c323064229c2525ca4b065a3042b88c0ef01d2129a280c44f031215b42808624ae131a9452356dd85fa02ac17a4d6d879235b416656098c625822307c03d0136030c3da87bd11062164165860f08b55766aec845aad731cf433356b7a3fa14ac8ef56ad81da0c72b4cc17521255a1636b856cacc30cc49c6564d8e3a2324343540fa81e0592b1bc6df2f6d58be8dd8367212d1d7e3af9138ac3f58bcacd560d88e6581626f9974abe30b5caefc70707c9559e169931eaa4b0fc419c952d2ace5492aeac05f2b7909fe13f93f8ab93165c0e355bd85665752a64c53b2991567eaa782a4ab330bfcba445958ca61654254554f9da650c4252554db2a22182a8bc01b0949544605884bb0949543e2e581748947165425154cf854e0a8c037831a801f112c030855b001e221c27654c98d4a52862c8850aa93f0da41bd837f2135525ea4b836706f2487aa4bd0c306c2429aa28d2510a6e4922a19c1cb02214f66a288112a77b0ed419498cea553198c954939ea6b306ac1f981e6a5c70ccc52a52a386025d225a7c20f2b92082a59dcb3b16ae2d945a752418a625d4282bc5912b413e3e17081d4852b04bc1368697026e18643cb82952e053dce20784409ec3151cb6b4f558bea533a7a2c50f02ea5f72798c33309a6634a795c5572e86154a794c695027256f227dc1bf09f6167a792c54508c53c7e20583e10e061b3a715d17923560f248de421984b6083a08cc0471c55044e089821902311f9e20e817f0fcd3c662948527212d3c4e5828f0dad0a2bf2778c8e91a620ac46fb483d8f0606b42d9883c9d9f038cbc94ebf81c650ccb8b4ea787d651540d5954c9d1b103cca24e7186d64422731c78f04c210142204e218f2655aa703c0ed2a6e44441214dd789aa53226e2c7932a9d3626198828b01c219c447b949f022d352615582ad1f9d349ec62914a8c6b18ac31a4d25a482631a65bc61b06aa) (ReplayFast.packedGroup 6 0x17a406d841f04f209d43c4944b1092210411285631165238e2d688e2a9c71bc43a554b793de52dc9c189e4a96f2824a5b89c8a9a70fbc4c654b7a96e0fac4ab54b781b609dc8bd832913cd282613c827713de4f944de496192c216e4504496192c216ac4b14a098b662822a1bc5b32a690bee42388cb10921f1c06d827304ee626417d94b6a76b196c30c518981b609e413a8277231246b4180915c9df7127477d523bb13e2744129892c8ac71b44bff44b58bde21c4aca87a50ac612d2625c03d2b6d27d62d989de930b09e413a898493e319644a049ef84e609dc91d49c1835666aa4d5c25d29a50bee32c80bb05f526161e189b893070ab47e84971817659ea06dc98504ea09dca9b80da92930ee41f489708baf1964c6740db81b62614aff85d709c9036e4c297e301b65f2c4f889c109a2247206dc98501b65f2c48540db81b65f8c625898504f209d413b958f062e1d943b6823304560f944b88973088225b4ab5840f12921f644c142978ade26ba06dd7e30bd22614aff827504ee1e2414b89e7066627bca2594372b1e0c5c3b9866901b654f49da89aa93df0a5c4f3833304f209dc8da83c923010a5e4c297e3052e09e413a82772b1e0c5c3b6980313892706aff89f4852f1e24aff827906660a5ca24944b286e27043a889ef0b5a16ac4ad840b13f150de42388cb066650da14bd5ff04e609dc1f38297138261cc17a80bb0cb2538abf1c5d7189625fa9dac41d04f209d413b83330f0e09548da918122a60f2c7f3c3cd07160e349da4c4b930a57fcbe597e3189627c448e84d113e9312e13c89852b1e1db413b8275062e08cc1f287732a7a5f2c139801728224cc47f38331120e241448183391896444a7f3c279123a27144da89431fce2672bf1c9852f96175c139827504ee005c5058919066227c4a089330939f27444968577139d510e07199169fcf0ce40418fe693e3175c4c295ff13e2510c48c49f18bae2614aff84d509a627c2bead48d2892510e267890e885f625ca21842eafa709441df8958852f09e413b83dd07be08cc3b68296af6f1d84a1c402184aa0082bb8c3ed32095bf61df9918abff03e433c82968baf09dc13a8985062e563c11587652f96175cc2886072bfe174c40355ff930a5f2c13a82772b1e1d9418b822b0bae181cc2895ff0b92201aaffc9852f9609d413b958f0eca0c5c11585d70c0e61442f1981504e609dc3a182f28baf1d94a1c85d70676201c13982772bfd59ee32c9814acef4cec421842ca43749448958369243559ce13c827708124f92b37c0bb302958d606a9872ac3309cc13b94bd30a20bcaaebc275229952f613982772e3a48ee19d82f4a15f093c04181a4a1571e4cb3749ed855a3ff23a8c1c513d91c9639285130a2e42aa392d0af0a5a48ea391c7250ea21c8aa4fc15b02ba2cfaa4bd7c12a6d4fce1a383e4a7d719e4c07533780324cda9e6c259099e4e7e3378958a537081494cc0ad2911496e28b91029b1301046c450c998e6135452a4f319e32424a725c04102723626b3d845c9a4f08ac11980d70419347e1fb8b7298af4a0c8ec4c118c76392a5fec3692b612a1601b92da94d714ac28a925a9467149c292851124bd28162d885bb0b6e347a0efc1df27e527f61f98c5693db09e413b870907c927a6125824912112796c28987291e723cc51949e18b4a167c37e85e493bb27741fb83f516f9277663b83f91681276e54297b714d628da4ebcc11328e5f4a4afd723085925663c3967292a363d4c7e494784ae250626a94bc927716dc9ca49399a92349a49ac76d0e911f9634a851f2b61188620c81ad17f9187636c83a68bab00dc4a3445390fe234c665444d84b60354c73417387e64faa00cd7d5003100ae93a90c90a2e496a010c66f1e61006601087e50baa2814aba80210056113400c845330fe1f942ea895f0c3a188449d80210056113400c845313fa05cc0ad92752192243628890c68bab00842ea988113b517560109575127255dc4f2455da1ee626c8df44518b0259dc22c444f85fa0bdc20082dc85371e1c194868c8203093414d40218202008449a4101926a169cbdd844f09ba25440c089410baa174c2e389ed12b227a4486992b13c2275c3bf86f3035a1144071855d0832107c0804935afaa277214dc4cf0535009ea4a85e0804300ac0108027003227942bb89349403020c6c449db92a225062ba89da9273250450099a9127125062b9857512813ede1bd869c916b575cc8247e593ba15dc4a8444f889a113c9e6848e8abb17ac11287e5116a224c2ae4f7d8db21bba6b3c2ad05523f32625c2b705523eda0f2c24b035a0792615c6f30f061c7a5abc6312ea127ee04e803b0c62191422e9619109d272e15c9608938f552cab849bf846e1df24dcc6d9074526c61e4834325364e7a4d6c4af2eb226a64338ddc934720744418c2a81430db462240638142018a278c5ed0bd613c24d0c79326f926566258b56931300d431596350501261e084809d0c5254224b2c7930879153e2a987410a9d257631488e6820304044c3495180560084013801912691146338866f130e11444eb494fa5ce11724a5c6290cc24b5c4734947aee2022a49bc76b0ec21bba490c63b30e1163610385528abb15742c6435789aa1a32080c101139609841ab826100424cb4153953705ca4c1424693848537))))) (q (q (q (ReplayFast.packedGroup 6 0x9e413981591147425c842836920bd21ce4de80db0efe03841958671130a21cc34688cf118e1f1c9a189291ebe249a439c1c90052005c0b8827912da25bc491833902b242123d1c029003e009400b8c790d330bec4f383e701b60cac07086710cbb641c4b8948680eb01d4b3989ea80eb1974481865d0e1a072417d840100ea265a32ec9e70efe1d441e380db0ce20bec1f3841f08020c144f487a3121e245c48485ef01ce06b437985b3294a10cc439865d1092210441f8875268622cca129499299618dc34c47a38ea227d41e38029003e009400b87a318f11a6634c89c28f47036c070877f0ce20bec1f38269320e521cc82865b017a02fc42488410fbe1f1c43a93432926228c9c3830d00be4ec440687a3088e5c5c47c495385f60f9c06d895327ee1d44200896712aa25841939448a80f1d4448b85ad035a0bec1f384012ce6242448f89030f12427ca0383773319583e13a82792c6e273a4ccc7bd018d12c62589499299650bc7af95cf10de21a43d9879b2c1e15dc97f494d881e0bea349c0d9302901d606d86730bde2534124899f05f60f9c20f8415131a0f1c3a883270f0652e44cc88491082210c37985b3294a20fc43a93431166235c38f862728ce5264a6586370d26270a038c07500e1515e3c294568d971b2c27c854cb05f523c106581b8f163df2c01c355207d5ffebff944d17cd5ffe3668bdf0af22ad2bfad12d06d64432bf1c0f700594fee99b88ae93831bd44e048b789aa095c9fd4299821200d414c98408db715a4a9486db06a5224e379846f08d618cc25788b711265192bedc0010016059a1edc3db08295f1e026814103da05c2bcac5c70c0e08a408257758826084a490c055028a15040bb47ff8ffe2482bb8c6a50a7e4efab96c2750dce4b0435086550c49578601995e080330064cb5572780326592b8dc019318d59ee00c992294970064525411980320462302c0190c0927fe00c89fe8e0b0064382563580325f1ab16c01932e5586600c990aabff0064c9441b7803206daaebc0193249526e00c949aab1f0064c9c557980326182a6dc01929b5553e00c97daaa7b0064c0d551380325c6aa7fc01929fd53e600c972ca9bb0064a8954d3803255e29d9c0192765528e00c94dca91f0064a7c536d8032523a981c01926054c7e00c931e8e9f00643a748f1803223c29afc01926d94ade00c935ea52f006495b529580324a52949c019252523be00c9296805b0064016462580321892391c3f911de528c39154bf87e254b2a5dd2b92a9e63dcc9754b7ae9a02e2a2dc019258219543024e719ce243d2a20c69d229d50ae20682faa7ef0becb39841312a52ce6b1d8b392db54fd601f8bfd8d2e2ff29f9c52d0d394f9e2038170a7371114bac803d288126be1d98927135e15dc4d949bf846a26fa99ec27904ea5dd2991c7832ee124ee126893a94d7149c535429b8ce20a6a4d6c62913592656214899492d752dc4b55241881252ea8c4c3e7333145ee01e8458907b0fe441e4d49855235227f3c6fd30f11fb602187ec9ec70ccca154f5f8646649a4cec0ab305d188e311899c9eb706f49f94f4d8f266692778d7271de1237e01d88de9e7718b49204a1f84b2287a281c255322906fe0df85029ba712746e94e9d893a3a7278dc49d1e35355624e8d549d9312747af4e89893a3b22735c49d1cd5385624e8e14989312747b14b65893a3d32505c49d1eb5282624e8f3a93e3006417f80db27ed27be12693e693cb188c62449d3b16265d24e8c24728b507ae12881ea938b091c99e482b8bda20aa4e1c26f27e9267636e932293370fa45b2498b81ee613a2b1c24b2fe90f36a189794879724e487190f705663e9a183c2ad22110c0e20982fb93160c0c4f7841105f60c1606d8305064e0cac4e94305ac5a036a17dc27304ee0bd432c82f312160c0c4f782fb04ae09544f842fb84ea0bec8a6827722f6462474480bb060627bc18283070f0a1e1c4f84307860627bc4e98789289a282a182c0db060a28241e6830707960bec18189ef083e3f9c4cd89d3136a522c2b184cd28e2282a4cdc30313de036c4a0939b099a51c44f142fb85f6262eb1a8302929303bc95942fb860627bc208830313de51344e8827904ee27bc9f280db05fe23cc4cd8907138a262c4e182550ce2252426a82fb3139266e4e880db04e609dc1f4899b12062674ac789e493a30c0c13b89ef01b609cc48489d330e60bd405d8659289a27444a3c785128d27c6a2689d093cb0964c3982f5017627c2181c30313c952f6014801702e10c0e4f7949d060552de06d8321064a274a8aec78d297d26ee11483a886075864181827904ee27bc9f2915d12aa534c4dd515d860609e413b89ef27ca45744a983e91299457613c827713de4f9418183eb07ea262a181c303134e28248ae89e501fa2724a5e890aa2bb09e413a94b722ba0ce4aeb80db06522672a5bd4b72a7a57fc8c480db060a0c1c2f4841f07960ce4ac78fe6abff096412b824d12aa52f447f558f8f0a2672a9ec303296e09e413b89ef27ca036c20f827304ea270c4b189b3035646244f282f5297a19644e88a0b28fe092c3c38671065212748a683051fcd0c0e4f18303296e28241e59188860752dc06d82752a7a0c0c182914caa7b25dc2f4898504f209d406d841f13920c8412c944b109208940be97748ac7) (ReplayFast.packedGroup 6 0x1b3412587450cb20b9c67a831b0cde1e1cc228c1d108e0ca446586868d1f0fa420c85f10be633bc0d986f70bee335c2fa8ce90ef2179c582818104a2555c4248841044a5794417868f1839254e3b7823707c210242038918929b08f42f8877507560e9464683ad18c125162c28e9692874d7475049419c22161470d493f9ede0da4766492db07e2d62493ca810b5629ea491cbd90b562f4a48ec91d19de33dc2d78ce0923f4d54580857919b9247648e85b50b5233ca48ecce50b56337a48cc5f10be6245e4858cf719de16cc5b7490b92162dcc2d58b6c922b3b441b58f7a922359f42bb890f961216ac581490b8b5a16e4679435786ae3192484cf6f06fe386a483c9071bd6368c1b48db4920f5c0476a83671c5924162678b710b5a33c242ec5f310ba240e48185b73145240e5b685a916d124062f885f30bee335466b85ad16cd23fe2468f1c91f71ec4af048f98be217dc463c19d1e251e8603087a091131a5434b88739e4659fc761485d8be22dbc2f896b519c120b6b208a9907da2a6a40ac577099e5a8a408c01326e11e8e02294f48f43156c0ce81390afa22243cc887f2bd51e7e34b86270e2e190c36188d3110604bc6b646db8272148427646d18c5a14c438a87a108bd1a6632386d129f21a6417d46d18c8e1a6432386d12d72456a368d14d0d22438c1bd90e32842453c31880430c8e199c38682850fea231429586c28d331d0c333465d8db606242b544b1a60e52521abd7fb18c10c1642388cb0efe19c41ab400f801e2642181c37f21310a5e3da95b684d31b5c3774025835a50da007c00f11f6247418180db04f200a400f827304ea005c4808093064a1974012828b120a4d04b1b817102ee2454abb8577123102068da91fd06d2440203ad01f205a0da481d402584f209cc13a8074801f0a5c1828303004a007c00b80930cba12c449182fb04f200a4139826904ea09dc00b800f221243b487a836b0d2e417c0b88177040e143c8828b39220e0bec30f84130ccd003e040807d095a1a648dd91872c5e05c40bb8203040e143c81d92070216026c8fe959323ce1504901813d0f3e1a7c00791f5096e47b234cc08106d20dfc3179149210a05c40bb82030a1e40b408591b50502564c3f791af0f325a6c23d91b08963020c258465d84f209cc1c744b181b6250c496867104aa12c41dc83c512b24cf426684d5045205ac49f4297930a0c0c06d827904e609d44bb8323052e269a2c4d1cd21ee0da48d5430381b60c0c2c4832b064626022c4c0db123a0c94480430386061b442c48981120219744b945898da21a6417d87410606009406d827904ea1bac3708a39137216244d989b5120a600412b867107722562368c94d0d330c0c06d827904ea25dc37589b90b1226d448289b70ce203843bf868d119e1f1c49489268d27095c08a45618f0a1a32181c4cd0ac20bec3c88603323a1d0418145c38f22561a2b0c27904ea158437586e1074616244da890509aa26ca2c4c0db04ea54322b0c981120213544bf44b184e609d449c83b921ed0e3e7d3952f1f990a5e1458075a292438c1b4915a804b279c0128075121507463ef81e480eb134c4ea402585f60f9c06d89e7004a1a4c195829700ea074214bc32b0f0a19c499c41d193ce12c43498561004a511cb8b81d101b60cacb8785870b12095c06d80e1065611943c285e901b619c420f827904ea1a3495888cf118e1b442af95e5268605f4186838f07520a5a0e8c69313ce12c401280db06561e1433881d128c115862b082fa83a3036c17d81d10ac327e420789cc83a3095c070832b0f8e045408b80310f0a22b42fe85e9083e511cb8b809d0d3215842b9822503a2170c4cc88a08d33038419586710d32231c9a19387061a573c42e92fe8d330caca6a469389620bec48f8693081e2422349c02501b6279c17d83e7065201d2345d5cf10b620b2258c9e7004a1e142f480db0ce20bec1f3841f0962243c34583292faa512c12c98d30b6a16ac38888491082244448b88b310ea1b44a4c84650abe557448a468b921250ac47f940712061f6448344b193ce00943c280db0ce20bec1f3832b01c2095c34c87a30d1625040a688cf118e1f1c43a9343022e00c42588693125249cc4c28926896317e406d89cd2c1e12c44d24693804a279c34c82570f0a036c3d1894101c20cac338868b119e1f1c08b8031118e4d0c43a94350b720bec1f3814d102217e42f4840d12a61a4caca97170962157c3ff47a38f46196406d85b92cde55023d1c0db065619c407087850d26518432d8257115a1f1c43a956d022e04540189447013a4b12349c2fb12b610344e64075a896211c465829a804b279c0128075121600a400f80170cba31e203ac07505f61034181d851100d01d603a830312ad01d606d89e70ce201d4349890f120e039c3d1891f0efe20541828872902b036c4818985120a0ce4ab88835102a49cc48048738356036c07385ef05f60f9c13c827513d224242198849108257949a1959502fa0c34368838f075224123d1c0db0ce20bec1f3840f060a4e2c484469385f61e8c20780db13ce0cac0e4827904e6009400b865d131a52f4439908520be0da4b17873f0d2521ce0ac892c8cbb036c070832b0ce20bec1f3865c8f47279c03a87a313aa036c19581c90052005c4398a0d133e110c3758171128a)) (q (ReplayFast.packedGroup 6 0x18b401e8a17136a1ff47074a1780225482506c0e728421eb24f5c0e70f5a599c9b28e1b0a2a039c3d6820713d2389cb338e1b2f024bd42a3801d1c1626d470796ff103e2154baa493fa6ca38b2108c0e70f5a081cb479667066e0da449f97810a1e151c79a8631008627ac10892f5003a26d47a587fd8ffa5bfa4f5c0e70f5a5a3c2a38f350c62143c10385f10be6178438687431ef64e8c42988bd257632e4b8249e981ce1eb42f885f32d95256e6e189e912b64d9470249e9875a1bac76c43ad81ce1eb454c96df13d64d443bc8241075a34fc750844b13d239fc3538a171b620dbc01981391ac63a2c6bd8a0d075608f43ba83a71c660d44136805f2b7a0f4c3d48f671ca9285e029854929e127a61d68a9901ce1eb41ae83591b625a3c74543ad8ece08bc1d5932913d64d44120823d0eea31e46798d63024a35b41d289e91a5e35ac53681a302120eb450b49e9847a0eac3ba83a513d64d441ae89e91a8204240cd8d75942e0eb450c4d6d953227ac3bc82411ada4ab40088015054a5204b464d6d95321a9c4f5823d07561dd41d395a906a5358ecb789ea99e731e44f5935106de10accb78a6d9a5e08bc1d58767265209042f885f51ad604940848a6f14da15dc50c4c79a6ca27aa59cc0e70f5a050c10393a895371de41208da71b86283616f92ad063627e600882a493d7039c3d68a992dbe27e41d5823d0bea1dd42fb8b3918f22a6c506836d13d65a3c77f83a70ab64fe477b4a0d81ce1eb454c96df167227e463c8a9b06e617d42fb8a0d27f2376c2ad8dcc98f30acc1558e1b1a66156c2428e0e967327e41dc83bd07561d9c2fa822f26522bd254dce1b0ab65a824fcc9f915330eac3b387750ddd27e64fc80e70f5a5b7c2fa8a9b06e6386cb50819f15312a6e1d58775047a2a6cbef83a50d4e189407387ad0ede08dc59c8da32d1e53ecb584b398bea17dc1d58775047a2a6c1d393f9074a1a9c07387ad06da2ce4367850f0a921514ac98dc89673039c3d696df0bea1d044db8ef71dfe15242ad97ff02e92a6e4fc80e70f5a5b7c2fa85f713d628349fc93c91536376c6e68d2f0ab6068c55a4a9b93f227ac50693c901ce1eb41d596df0bea0dcc70d96a1115e2a662ad8ab4941b369c1b98dee93f30eac07387ad047a1dd414483a7141a26dc54c96df0e8227e41b9835b1bb636d435386cf06a6143c2a2801d1b9226d431880431b9a253c4b649f987561dd411e8289074e283407387ad15325b7c70d8da30a2e067c1ae8dfb0d4e0d4c00e89b513f2383a54cca991c5a0ddc6d14a9986e60dd46f54a0d87561dd411e8289074e27ac3b386ee93f325b46b1857e93eb039c3d6850f0a8e564c79a49eb8756039c3d6928b2d1e5bac6fd83591c0927a675e82eb1afd27561b59400939b216c43f95d2938700d415c8db8937b26f402080371a5d26f66e480331a9926de4db89bd1b760db46e149bd86e60de476c49b79c02368c1b78e04936b17d42fb84789367067c4d3c041134b35d442649a3833e4f6a4cfce5d1b064e7477649998ab625b4af48e30932f0bf417b82d70829262615b898893234d747a0498d808e05c24c2c3c302e20044153495b92b63c2c1b08ed493030104a07497f9c7a0ab46a349739b4e0ab46974971808205a49cb845892df34d46ad896d8ab64bfa4b3cdef1c4e383c7058d711c364e8c2ad96e092c300ecad8495b86d20dec75e4955821654224a9c5f30bea241c9ae89091bb5253631783693171250634a86971282386a4a2c5f50be63b1c9ae8f50928717d42f98ed126ba3daa4a0d67f1bf524664a18e7e92230c044d14905a59e01046ba49018dd622bc6dd81a31a5d22be0ce819f1a8921767638ecb095e3b12343c85b2b9d12d6766855b1d8908466cf83691afd039e2d380e7042212d43b785f5115e247a108c211082612d607385f3122108461f380e70b4e1de43b782410ece17cc480885d1232103c366892d0e8a096432c82e7120a0c6c10885ad16e22ccc337832931a508466788b6d28fe306a073c5f1129a32c410880e70be21a3a108c9410be225346588c61128a32841f486870be633bc2d3822f046e17dc1088eff2692254a073c9410be217cc6778945194206cc4a68cb108321a1c63085f719ae17d467487790482104c67b878312b60c6c60e80e70ce625842c284b512a925862f8877904820c6c60e8ea1065233d24adc5f1082633dc1f485f319de06cc37b82c107a220bc4aacb051082555a4a0c5f1129a32c434385f319de169c3bc876f04821d9c2fb885d12322554366874505ce33d418d8c1d0652591c4a085851d41250674b89550be2253465886870be633bc39f82f105da0b9c67a8f591b1e2504734832f0666629a4aac5f1129a32c4630894519420fa434385f319de169c3b787670bee3bfc3a585852c8e3be24a2c5f1129a32c43438c610be633bc11b894512322dbc204956f07ea5a4c77f89538b0a3be24a2c5f112a630744a68cb10d0e17cc67785a7045e08dc2fb84070ae2084453e9349064e251475049538ede08dcc4382cf2ade2462343c5f10d0e32c44a6c767045e1104ab5840f12311a3e1288b048d0f59fc2f88953194231842d3876f0ece17d42f9868f19ee1a1c3a488af31d91a1e2f88c612cfe254c650894d0d1e33dc1f485f719ae169c3bc876f04821d9c209885d16de) (q (ReplayFast.packedGroup 6 0x2ce6430881f0ab6112c14c877904820dfc31786950a2a34bc276813113f2369c1ca834f2df20a8a4fcc03510ca1fe44f449f590ca1fe44ad844b0532084407387ad040e5e0450b85471e6a3534761862f006a36a472089e9855a0a024c3c7fd12b6112c07387ad1c5a250470d855b0a2a261c70589e910c2207c27681391b4627ae2a3978093d31ff470d82111bf6112c14c8779048225b46f783951b520a8c00e97c90635261e25a8d330ffa386c2ad82111bf6256c716894108960a6407387ad2eae213c3cc887f12da1b6c6f78da31b52081c50b497f856e3a42484c9b51aa112d625a890912b60a644bf890712a637ac6d18515090a267c6e68da700ca18ec2458dc900865e1cab2497f8ffa256c225821101ce1eb410380472f0205c4b66850f0a8e04c476a8dfb1d9a3b0c34a862f2b2112d63fe844b0422039c3d6897f040e011cb668485096925fe484895b12a6156c2428dcc92131ff44ad815312121214245855312fe156c7a5837f1c1d25fe4ad87fd1212145c2f885f50bee33ec685848d1236133c686491b92b63d941bf8e168897256c225821101ce1eb448d897f1c5a3b5478583791bd6050c4f48de11aca261c4f594211e6927ae289959293d325fc2258e2d1e160de46f582111daa246c14c80e70f5a143c2a38f35008627d44c38d65090a3d2cab2884f0f3225b44cf8e50930f25fc2258e2d056e3ad24bfc98704223af42258e0506fe370c0a1891b0532039c3d6851512fe011c24296cd1dee05dc10285471b0e3bd401d9565109e1e644b68e3d133f01ac6d4497f923614544c3844b1c0a0dfc6e180e70f5a09042fa822f1a8e25fc77a854708fa49e42438ef71b0e3bf4093855b02162a0a4bfc9870896381448d851504223af414c899f072a25fcac9499fad3e0a62045c03500be0ab404549879236112c1bd89871c16147c1be8da3042237ec14c89eb109e1e644f48def072a36a49e48011133d27ae31682111bf6039c3d697571a66011cb6682052ea235c24f4c44b06f6246c4f5899f090a27a24f5c011136a27a64b68e0e933f0dec2258d331236261c705837d1b4608446fd829901ce1eb43b3822f2eae213c42c87990f665b34102899f1bde0e54b4e499f9ae234cc01b82410be208bc4b6899f1c1e120470b812702165afa4dbc57f2d41267e02f896d010e383c08584811c2d261e1bd837d141a368a48dc44b0ffa386c7b7837b1dfd1ff607387ad09ce5b7cb3389528897084407387ad0ffa112cb6f876facfe3b52225c2110ede3b3475e93511a824d941088db5006604e42258287255a3b0c008804f136a35fc76281db00c226dc72c969305c63b1c76889871cfd1dbe3fe93650ede08dc48d899f07c64d4414392ad137a004400a804f136a5a347a58deb1ede367c73c8d651e6a111c030813903b626de7ba87b51895267e17082c10ffa4d949a88287137a0b8c4ad97051b3e359479a8f7b130e3ad24adc6eb0531246e3fe8cf305311ff69b285f50be6246c9ae87fc9237084475e837d1b691ff69568011136a013c9a89365050e26f43fe837d1dfe351c77a8d871dee112c09c85230c5a018422e884f10b21ef47ba8e612d263be470c8e8a8ffb4ab4027935126ca0a1c4de85f30bee370c6978dc91ad6376c316851f08ba214c45e87fd1bce591c1718dd11b5636c4052950a8ffb18b438b92bb19725b9a14cc3ad12363bbc14c8ed906f60df44ad4299933e0a643fe82f7075a1ff470082111d72246c777837f25e636ea4cfc3ad01ce1eb448d8eef0ffa38041bf8dbb040e27a214cc3ad12363bbc3fe8e0106fe36ec1088eb907a61dd411e952b074e5a4c77081430ef23a0c17282e71b063bb414c8d45008e01aca6e94728ffb0b7c1d693511a8a084475c8b391b7600cc2f985f526ba3b9409c82eb1b06112c3bc82411cba0bb47768e8306361ff471d893f93f24ab23fec09b04de017c3fe491b875a17cc2fa82111d724d74772893f1b76145c09c80e70f5a1dd44db85452afa3b74020899f1c02246c2428edf0ab6559442788550f3221fc44684ed0af61854234848d1dc6133c675491b8c62145c07387ad0be217cc457891b1c95267e1d680e70f5a26dc2a28edd0be617d41088eb926ba3b9449f8dbb0a2e4d4445789eb078e358c17582df05da267a6b1c76f04821d9c1178237087e0f8c17082cf1d06049450949ebab525a324dbc3ad0be617d41088eb926ba3b9449f8dbb0a2e1a9c07387ad0d9e1d044db9351115e2bfa49fc3ad04223ae4353827901ce1eb43b782372d1e5ac42a483e30d9e0b5cb8d4211875a08441b2836306c224fc375895b93d636ea49fc93f1bd508461d6821106d6256c76c8cf38dd63c2a4adc21106ce0dac19b83ad01ce1eb411e877512b60e947778e012dbe3b9428b8d631c7633cc1534d63875a039c3d696df1dca358c4cc8ede9ac726d4679c0112559256e4ad821098f34d5caf04a9b81ce597c3d6495b86d60cdc4ad935105be0bac14382ed0dd6367c0a989bd122a39e475a8f351aca18a404d950a92b7054c19b8a9a84230cdc1d6895b042236ec5178a9b8dd6241a536c2b72b2528be3bc8241045e4d4416f8d2f05d62a6c18d8dab1ad636c409283010562042451749eba6ca38023fed5032545084607387ad2d1e084449f82072cce4d9470d851513d635c4bc085471c16) (ReplayFast.packedGroup 6 0x3cd247cc0e70f5a4f1c47c8f351bd6144cb338f6e91f34f1c07387ad0a5614546e496671e452056457848708fa20547b28a0d11f237aa40ac0e70f5a240440a8695141a241c29c8f5d11f2376a483c13b0be217d46398c6f0aee13b2480c0e70f5a143c29796872842143c2f885f50bee37346ea8dd109da12bc2bc85751a09205631780350276039c3d685f10bea17dc36088d311b2236c3cc87d10f62223c3fc8283056e283448089071baa376c29c8c7318ea205427649078276039c2f885f7033a5f6c5688ad715b25c3c0434901827624040ce8f28920304ec2fa8dcd1baa01842ad846b0af6133c63d48af82ca04ec07387ad1c5a25044578da32cce386c28a98bd141a382a457c165128204ec2f885f7033a62b45688ad715b2382c26784871c2d21ce09d846fac120adc2fa85f31d6a11bc34b86951231022e4398d4502ca380445780350276240476e808b0f5e1f3c3dc8ee50272145c0b347b981ce1eb43b387752dbe1bba045c03501ce1eb404596ef00c2021c07e84871dc6042c6c192790f7214e42ad8ee4920304ec07387ad0c62630c77296df2cfe3bbc1088eb890e721cc6dd4893806a0ab497b487381ce1eb4b338ee502ca38045068edd0a261ff609d869c842318b44ea41658eea08443b386ef02ca13b49b289008c6f068c276c13b0be217d45698ad70ae62b520b2c0e70f5a5b7c10885490a8a05946a28d2f1a9a13b46ad416581ce1eb42a28549137a143cb6f8211027605947728edd1b7622bc09c89a488972154426416581ce1eb42a28549137a143cb6f844b1bb63c8c0cd81652baa5bc4b0382bb1d41059607387ad2dbe04ec2f885f30f5e1ecc3e7885902ca5d1c0e486290bc21cf47b5444b81ce1eb42a28549137a143c22586370566560a31bc0e70f5a15242a289bd01ce1eb42a4844b027617d42fb81a309da369c9fc8dcd0ab62b52276c50f027604e44d9444b81ce1eb42a285490a1e04ec6e4819b2c661f343d5888b2baa15fcb5943ad8f66578211ec0e72d2a1eb211bc61b09550846956804f002a0a1c9b283ad046e08bc1208125047a1dd4375844b081a502c1e2821107521a441aa444b847a08bc12081250756039c3d685f10eea17cc225967f075218dc1e244b5827635349b48d6488df04ec74893691d69112e1f3813b01ce1eb42f885f30bee4bac2a985df14aa31cc633840f09a2427c6274237875a4ab4027828726ca039c3d6823d0ece17c42fa822f046e1dd42f9820b08820f1437584ed07510eb61178241255a013c0928011050e4d9413987790ece0a9418d82df05a6110431286910dd6084609d8cbf1d6a36c4c568e90827704ec1d6828704210eb69a8813a8423084422583e702764d94517877904820b7c17682eb06364ab400889b5054a38cc69a8e4d1c8235cc721819d0c520424c5d421182760eb410893511a7d08462f985f504220eb473f935d08960f9c09d9365145e256c75a852f033a12d42a98afe875b0a241208779063a04ec2378287075918de20785e0875b04ec9b282b108960f9c517819d075a04ec9b2895b0896084416f8ab3154a154c1808633acfe3962237c4b5075a12d409d846f26a204ec9b2895b0422039c3d685f10bea17cc6a084eda6ba609a25ac287027511be09d82870896039c3d68209027611bc9a88d2a88df112c09d846f05be04ec9a88d3688df112c1f3813b26ca28bc01c81c912b60844237855309ce59fc43996a905da2452237c0e70f5a17c42f984130bb50eb609d936512b608442fa85f3075a3b549ae93d6875b112c1f3813b26ca28bc10885230a6e21ca14cc5f50be635049ae8d5a8343039cb4487ac82771ff44ad84b5027606844a982991c5a383c6998da30a2a0674240847d1c2e154cb414299834204ec25a87fd12b617d42fb863305324fe4240847d075a4bac2a996832df606744b9429992b637341bf8f4a834304ec22580e70f5a081c50b81a1136a383a0d0c4b50276112c07387ad040e285c484813b0896039c3d697810a8e143c1038a17053208444da8ec51e2236a40d08e42827712d43fe895b08960a6410880e70f5a261c09d8ecd12a6356c1039781142e151c2878f231b5239240d0c2ad2b2504ee25a898713ea1ff409d855b12b6112c07387ad12da0684103890708de13b4319806108d612bc24383ac8c67256c6b2837f1a5d06864fa896d0ffa12d44c3813b08960a6410880e70f5a0684bc08a170a8e3b0c6d48e40834327d44b687fd096a261c09d855b12b60a64483846f090e0eb427684af08d6016c03081a089db0a642f985f709da0dfc6d38dd12a2e36a2276c95b0be617dc59c95171eb111be4ad8f3506fe37221d6c91b1ba904ee2ad846512b6112c1f383ad01ce1eb42f885f50be617dc22a85130276154c67d8d0b091e2f7cbd484cd0cde598484f8a8319761034b8e85de827725b422582990422039c3d68207142e2ce409d8d41034336a44b7413b8ab6144c0219565109e21fc34a84ed001604ec2748855111a23144b68631053208442bf81a119e636a4691846f0c6e18cc07385e7112533ce23786370c66039c2f38d21112715ec35d86f30f0222cc44995229673256c14c82111daa36a472849f5930e12d422580e70f5a1e644278b392f0227d428782c4967321844468987096a256c4838b391bd6359428b819d0afd)))) (q (q (ReplayFast.packedGroup 6 0x38b2147c08b090a5a9c02281a102ca01b409d8779051e4f24a3983870482383c7088da3102a115c257884f025e216c5c695f51bf637cc0a180ab2c31090604594730ef20904170831a851f022c24281a106860a3c6e693651c1d0d0e0d08da726ca37ba147d6a70c6e05940368e1108ae4b9cb64423d8116119c9a88d70834301b409d81a10a421a7431b806d03421484020823d08b2213c44196a72c9e5a4c273808b090a11546f989671c4e35c4ba482ff28e508f603681a10a42022c24280410276116442788590f3221fc3e9823d1e7258cc4b696ff1dc239144cf8ec6847b04ec03680410342148422c88590ff2022c242823d26a23114707423d80da0684290804108b2213c43f885b0f3205942ad84af07161b6a0d0c08b090a01b4020816508aa04ec07387ad047a18a49bd884f0f32216c1a181a12dbe3d047a884af2d9219041c584971c92107400693c91d9a0e5477293c7134506861a1806d008208f49bd884f03423d647b7828f0edd0d0e036804102ca08f49bd88590f7a068424896a706865c146cf8a711d690d0eb53969300da01040b2823d26f621643de80e70f5a5b7c7378d9314e23a8211ec1a101ce1eb411e877506865b7cb278f6a847b0684036823d1ede59fc76a828f109e2132147c13702ca068404584851e9612bc09d8799025e216cb64838b1ca2106c1a0423d811612140b280e70f5a5b7c7a08f6b095e08f4427879910b60e2c147841d1d990e2e30b8615071508f607387ad0e7a01b402084590a1e08f220ec137011612147a0816502761e6409796c90682392420dc38727910d0e07387ad0eea5b7c7a841a189da0684036862d008214dc22e88590ff2213c09d828f068618dc6228dfa851f1e642fb808b090a1d9c0b285f50be60cdc9ae89431e82591c4a296c91c9201ac6d48ee51d420ad49a88e1a834301b431680410a6e1174427885b011612142fa85f3051e13b40d0834308365a9cb29441b82ca13342fa85f3128a57d442e84af13210d0e036813b2ec50686147806d0c5a010429b845d10aa231442c87d3109e04bc09d80e703421a5c1088137119a0d0c361824729550686276806d0c5a010429b845d10aa2314427885b0f32022c2428165027618ccb4989450c8206843618615096a12bc1c5c497001211b20d0c4ed051e01b429b813b01ce1eb438b890103420724104966912e10a3e036862d008214dc22e88590ff23b6c20d846f051e13b4045848502ca01b41c59693128a26b49a88e0e8717022c9a88df2851f09b4036862d008214dc22e8855118a21643e9884f025e1d9c09d85e70d2e084409b9703119a0e2c1a186c3048e107414781cb29524e6c714883689db01b409d8695315911be20d806d0c5a010429b845d10aa231442c87d3109e04bc35a808b090a059409d846f096a26b427693c9070e5d6c4a296930c6718cc737441b80da18b4020853708ba214c45e88590f7a213c097879911061ad42fb808b090a1d9c0a9816508aa04ec07387ad0be217d42f385f30c86026c9ce92dd2e924b6c20d86f50cfa19fc06380c305fe038438681c903a6072cb3084d328e6177c682951d096a154cbad969b2cfe38da3bac5f30bee3decb238f588ecf17dc0b285f131ad18de9a8808a89db3914b498e2e896b01b431686b510aa231442c87d3027611bc7a0967f2ec63b12237c06d0a6e01040a984550276039c3d685f10be6139c9668ccb0aa65b0a21fc03d26d10596045848d087e05942ad8f5d00da04ec07387ad2dbe599cb3f8f651d965d8c6ea44678ffa01b221fc08b090a3cf4246808a85330fe484f4165827617d462e406d80da122c045406d853204ec2f885f718d6022c47f808b02ca3c4403689b482cb0a642578f172d26593c7338f2f0276059479a888911f209bc3138643088e1b0446988d90c32223c233857a8533059447c8f351112022c09d8485091a3c4478e8299099e12bc78b96932c9e399c79786270c863b9a14cc13b0bea17dc568857718d108be31d861882cb039c3d696df15363c8c045813b0bea05942a48dc9090a1bac7888edd0ab6067c56a4165953605946e48a9b01ce1eb4b6f8f2301161214788855b0dd63b743b3822f01ce1eb4b4786eb087e0a6427685f10bea15e466183bf17cd0a6609d85f518dd059609d8a9b278e17d407387ad2dbe3c8c04584851e22156c637408b8532022c2378d4c8117022c1d587670eea1bbc0b280430532022c09d80e70f5a5b7c6ad85132aca21643e996331a5e1524483446f81ce1eb4b2f846e85331dd404583ab0ece1bbc07387ad2dbe022c0b282b9006a04ec25a86370a1e1514b0482988c6f18dc045429982763c8c14c8dc90f5e1f3cb1944b58116068c07384b50f590a66aea96232d650596045816501ce1eb469981a30532368c23784b58a9213b2237ca9901150a660b28d330066022c0d183ab02761ee470d85172c661f343d5888b2baa26da045c08b08de24240b28d33096a34bc297803f122a1a5c34a8298922b0594699813b2b6112d635a80e70f5a599c6ad86950a2a28340b28d331a9a010c25a49098dd63592457c1ad331911be237808a90e70674108481581ce1eb470d96671b4511be09d86eb115e00d440a88f908de18bc43988890d82236c3fc897f050521ce375803510e5240677f967f1d7911be01a813b08de) (q (ReplayFast.packedGroup 6 0xaac6984e5d8c5263ec3304e5991d2350c1568dfe9cab439c7f74e51855a4532726c34907891f2e28e87ca9c9714249754e4987c606f44c383de9c8b00b47c481be97db2f2c1db8c8897672f0c1da8bb297d363946584aad955a2f1a572cbe9157615dc5f64ac5958a0a2c57245938aae154c0fb85930bc133ce2f38cf29207240c6778ce10b622dba36dc6db0c4916362f0858d0bb5390e87f91510556470a720d10123be423c8e299091c7b44048a982ab238938ee87d91e706d246ba71bc423048538ce9728fd29c6345e48e2914b238619148e04b839ffa3fd47cd97631fc516a62d48b829c5f10740a4855289b712bc26d995d2be938b623b802c8c8b191405284af2c625b22608c447182138a6929924b2182084490e4e27905a2a8a70dd08906fe476270cd74327a9064636b8190882f191420b4e178082417a708cce124e232aa707c62b317d33ee0cf81a31f29283667d8a0d06ea43521d2cd5b0749382e11c83990639381e0cd85370a6a3ffa299c19b201e14cc80149058a6e2412702c2b7056243aa5e2d7410a025522556caad0aee2f12700d5450bc137ee04794849be718b431898a5228937be1f287078e061c1a6f5cd6321bd379e02c94d29bb719fc35085529bab5ab46e8c7730eca1bba6e6d7130969372638183e49b871c24bc84dbb8d424efa6dac22d047e0492150c915054136c66d586ab038d1cee12d820c8e5f1cbc39d4dab824604741214da789c613626d1cd5b08350c6618c831b00de0a9a6cfcaaf164a05645cf4d93923e33826c7d12522160dac8314d4da24635348584d878f1618ca5d2caa7174e15dc5d24d83964a20e45dd4bb7876a2eda1cdc39b083535fe983865c9af714cc42e4d7390ba14dc9ee4d718c921c0c3124d6d9eaa1892661c5b9167d29465288a15076a293265ec241197732ec9a98cbc848309042bc8575198516be2d78cc89ad7094c50c47078e0e18926b2c149277d1cee39d841a9ac714b4297852924c5356e36e86249aa3194c20d4d4d86ce484a6a3c6e30dd2106a6a2c64d0c4935069a28a5882a305444f84aa1af6a2a8457f4d3f8e5a1ce420d470b8caa1c14357870a9a6f08b411f812c9a6b5da4bb34d33a09204340848ff69a5f62547f64d2b8f161d1a0dbc2a7036e4a541214d238f1207aa690c20103ea090a1d6c52d033a5d1c6c4885900160eb2686d0c918e933ee506906a99e706441214c6f8a6e0dfcb044c6ba46e0dfc854434d869a18924c4c989249d31a6aeb84b498cf1e2c37747318e6219fa5f3c4cb09c92f8600a898697bf09840954b39afda53e257ac37722592b560a1802c95a3441434e91e293ab27547384a1d8a7e65f2507ca1d15a228540b08a0e95a3056c0ae8a22943b287452a815914512ad63c58aa5a66e1d1254dc37306ee442254cc37322012a0e116823f025528be382859c941b0dcc1bb914093eb0ca4c4949d586fe58ba4e6c62b0c5e43824ded57f2bed26de477856a936b00ec70949a58c0a06824d1d11d238a0aa48b24991855e0ad4874498986fe42ea4c3c5f706a512ae32984aa92ff190c9544973b1f210d24b8c7050b451f2e09c81dd007227343e5816892df4d2ca2f935c92cf0de41bd909692b7106c3a28423082925564aa837306b642824aad0ad06ce483a4a9c36d06b646b24a2c2b7313502360cd82bb0119250eb229858928324ac832491b92565fd483242dbac5a55820e0c2db038252b248cc3d326952456039806f048524461199347251219d42644909829e1ac46be4907807a1a5c29b836b26d1240601b895491ff0dacbad48cd8a6e23349cb974491f315249634889808e119a42ec85d1112436c29890c69113146428d90cc90bb435c86f40b38166090a40ac8f10ccd1ff6188982a8f9b1f340d1819d20c51f367d5819f1f2101c626888cb0ac101b603680708f7301b4a7a47a380da1e8a3d6c06d2e591eae036982e8efb01b4c9a477980da65fa3bac06d332d1dbe03697268ecf01b470340a380da028a3a7c06d31411b6e03699308d8701b4b9246ab80da6032350c06d326519fe03686a08c6f01b4c80463380da64da30ac06d2e5517de03686aa829301b40a445f580da523a2f9c06d29ed17c603694cc8bcf01b49e2431580da0c522b1c06d0e9d13b6036936a896b01b49af449780da4b02237c06d252d119e03692bc883b01b495a441b80da1df2121c06d04850e2e12583eb330e4fb21a1c24b07ea59dc2b1428f80da64ccbbc424195ee15cc57a423d847a09045f0857717bd09062bc98dc847b2acc55a8573156d0686aeb86ee82cb1a0c4c4413b80da1944a2d40e7801a0014061408b826a072c0b4406d81ce1eb4045806d08aa05940d0823d017600f4242813b0482196431b8da31c1e599c4d6828f26f638444b3884f2d2651cc44195991be5090609d808b04824d447134241827617dc04581a1047a12140368165007a17ccb238637051e383c40a8e1108b2156c04e84af109e1e6442d84690c26125a09dc06d0c6208f401e813b2bf508f60d0806d047a0904b358d6a848301b409d838b0d365a9c0d08dd102ca01b46d182ef05c209046f38dab1b620d0c314868312210e2e07387ad0be617c428796f2851f06840368513102908f611e8467034201b414786290c5a0e2cb728da28717039c3d6820526ca039c3d68e272d4a) (ReplayFast.packedGroup 6 0x5f429a3c00f00d64f8c049802f268e3bbc20b93498c9a4ada9a3c6eb1b524d069ad98b511454ce621286d90ef14c7e26a8a790aee286a980d833160d4bfe6318a5309aa318297bd8b522c93b863748ee0a46f4d6c451d2370ea7275445146db8ea61b6a96ed95b28e51d5e3ab94a69b471e2c3a44ae7884a368a1d9c3bf07662b9a76fc78b03412d8eca28b629487290c76f8a7ea59b5c445ef52c595061b9431b84b50ccd2cde46e841a96636684aa94b1f966e2cc41978b1ea58324945f5841aa57b26446294bb7976e2fb295dc2d30c494ad6121830f0c393ff60218ffca5132f5c58383bf196515ce2b98ae0992b138c4eb424184824a22586cb0d155d2ed65da8ae323f640d48ef803d31fe21643de8e132bfa47bc95c9180976b472c81791bf1db200f4314845b170f4ae442c96cf22f12b8e7899813077e635a2b9ccbd047a32541df83b30ae62b8a558cb87146a2ed45df8f6315614aa6aa992b88483143c120823d065e2c6668c8b19163934662ba8d18a52f106cb56910ea5135ea465d832f0479302e60598cca4bf29f466b84d319e9496e8ec852f211148de6c1869d08ba4424b0990f4a3bb423c88091fd236a14bc9fa4effa11e14d48fe4b639da62d0cafb4b37966e2d8a642c4c917831dcc3b686b32a252ece8ec90890a6e473a5d8d2e72d352ac65588bb1076a2f02570cbb315c232141db8afe97cb2e445df8bd7155e3bfc5d745f584b617d25decbbd17860fb45f24521a37e421c29091c6a3b718744d7cb8731b525ae794896a92fb273c99e89af12f946c63c892bf0dc218941168778a2fb49ec272516599c229dc26a8ce2a22b4454add5163a87e47328a7c8f3276620447b7961911e5451667a832f19614456295852723c540ce819901f221210fc87d50338d3640cc4b091e6a1d7496c82f50e7a0e6145c8aa4f318d3614b482f4f199e323cc42979206a1cb08b410550db982e338c6558c8b1dfe2bfa7f7cfef23a52926884869b23cd291619283311489290e19283311486133c52450d7aa261322864d3b30639431e819803921154126880869b23bd3ff601e901e9fef2f5c51a84d517a93fc61918331183d3fbe81a908f03b63ee27f1cb7116ce133c5b74fbfaa7e537259bcb1f06422cda598cb1f064a2cc27dcd1df236a47f4466908e8c8b3b5434d91db23ba453c8ef864522f93ec601e96d09ef746fc34d90f69edf00549e54f6b8aae154c2e3850c9ecf19343334f65879a5e3a725c50f1c953d7e6c9891f19d215d45824f5d98ba31842bb8ace9dc31b8c3bc86048be73b840f785f29eb356dc063809d22fd3d561e1984c9ea30dec34d4f4b8452082a4a0d1891281270e1ba89c28f3f0d943cf49c187e22702182c33306093d0607494b680c7111c03146218496188200ccf2900313bfe1288efe919b010446648158c922052045c03901153cf63158cb88d9717343654f39af76003a79ac03d2d51326630d9816855f3ca498f41c1855e3262078c0f103813cbe2699446837f1c040df4f29af96003a45ac24911693c8eb138b969e3f1dfcb264f1d806e5422310c5eb0c413c5e3258f2a9297190c4a54f118a463ca2785c1b91e3d1d9e21387669dff19c49de4efd84de652277cc333320d18de32386369def09e4a6d4ef585f653fa777d087237e43dcbcb91cc9ddb131cbc74ee7ae962f52772cbbf155e0eec5cf4ee3840207d43d14ee1931a05042f94ed1a1fa438c76890fe9dbf0c8cbdc4417a1ee40bc8df91c1238a45e48e1809b082d3b761bc837b216536868de90f7237e3684843434d805a06f60de834c9bd714946f54d639ac65e4a76cd02f238a46fc8e091cb135a470a76ad0fd21fe438c8808ed18c8a43b2766d08b21f60d9c8d74deb8a5637aa765d1df23b6473c8ee8995095e2d6a763c5530aae173c2864dffa3ce43ec1bf908a9b07479c8d790fb27ea422a506ca0d2b15314e6c18bd4970f4c046ff4b61970e2d841fb83f916892f1e1bd836522292b5e56b8af718a60ef45e34ad795ae0eec1dc8ab695af2b5c1df8ba6874b32d42dc8b5887430e9413a83a09d8b16942d185390bc93b0e01694d3296d3af617b8eb505b935ee28e8d7b24bd3ae67f882b722393ad617b83d305f93a8695c82f694e314dc22b950714e12d8662983fb16c12e1e5c38ccd07ea31fa74bccc107f62d72748c6b12f464d2a745d7df29353a0e2d2853912e1153e204934b0a9d15b6350856c869b0bec1a683e29cff052c1214d839b062f6273ccb0515d62c2441c8a9c97672ecc5594dff95de0ecc56f42af91d20aac1578df695c30efc1d98ae0993337fc47449a3934646fa623c08f26d92f865f092ac97db2fb457d4bb7976e2aea5a9cb53188e314c1f78c98988f5c841fa8c4696a72d84b908b529ce339341ef4c9d8bca33dc670951f16dd310638286b2869b0b5c1a683e093fb27f4620499b93363272737c8ef0ad939a61298aee9ccf38147ed9157055a4412280c0290a0135ce9ee8d7327d22172730c5f91cc12ee64ca8bb89cc3357c2da85b716e527560a989d49cb361241a74d49927243dc7d582b121c9260e87c8983229924e649c8d49056e0ad47dc4dff9d020aa46ff49a3a2360aa48b140b5816a12924c8c9a3132238f2068c9150549032e06580d1005938167028fbf05523ec2698c3d70d850ace4748e590566))) (q (ReplayFast.packedGroup 6 0x5d34bf3933d2f76024404784852a52122c37586d9084a237407799752aa61dbca89947307525b347258c991b252376bdd8091011e1214a94848b0dd61bb436c842511ba2cdc276802301d2193cc7b876f0c4a263470d98b51076364a761c3c500c620447b78ec29bc33784b9b898c9d87003c242952909161bac37693510db2109459b955328e63b2cc5a8ec302d664743018245045208ac2d383a909920cdc33a95131e5612a41a48c5b15fe2da46878c9f02b254c46724ecb884a011c6f0898d005a244403397890bce13240fe8675300d3b0e5588d479e2e351a59bd80f166d393eaa9881a895712acb9786329c87012c7924e3da18e010401e90149c3762d4b8c855715fe2da46af8c5b1bab05648494cd9973e2fd41928c6289a34d1453f84d119b135365e68bd709a628d254dca9b20be0dd484b4d41a7c60e5484783672369346662c8c63099e3182636c37d22113156636993b1a812fee12d940a95071cac3a18a8305e52fae1b2837b22252ed662a832117f52e86c6b9813065e34647894a999532423a558d16525fe4f5428487528257166c333406380c666140954a8380d62fac51dc633054d1c2e60c85771839105e16784148257122c0318a8326a2105c095938504c21e4c5ef977b28e6110407485f58dca0bdc200982b252d04ae20b981526a2018cbf3812b090a2e5cba68a8310364ee417b82fd059e10541209351311a0bf436685f50ebe4cdc385475fa7920f146ea470b8db2361cca983a88beb1d7c2fa854e882f018c5418a3b082d04065908ba1175204045d34417882e018c2428c9b011e024455880630256105cb56881a882f018c04892dd025625ac312806b2fce12145cb82410c0a105c5f58dd11e8236a44f24417a5ba25ac5418c690ccd04ae242806319364d440958a83082e023c048870b270a09843c98bdf2ef6110407486e505ee622c94b470bafce605464d80fd0e161dcc17b8bb50ca20f1433d862507520b441a5802c8e175f9cc0a8c9b150603f417b8bb50dca0f1427684b507523bdc3854a0797fa46d24e7c0db247625f44e78a070ce2635220bc48500c6326c9a8812b1506023c0488ab1082e28eebbd863714752ac63b2876d0c8e5b8c33d8f292a6e4ee49d982d105ce4adc722802d0e9217743af97fc882f5f9c5cb83a115062ac43c58d3f0db21b9437089af22c6105c6c982770c9a269269fc4b51a7e0bea558cc9b0676199c962864d1c7a2b8c71845f5808e17d4b664a5b9c3643e2521d0ff23660da48fa412b80c651cc076812b04b64f2436c938526a209d45418a4305ee0bf45f582cf096a1052521c06301224f2436c947301da5f9c2428b9700d609d454192dd0cce205400c92b70f1631a437792c1072a3d0476186b313ca0514c5a8d9294775c74333475f82866222031c48b26a2018c3af860b13ad24ae4958ba914620cac5c4492b92560c8c1988bfa9257296c1928a3a920f41ac8a098ad22611d7e9a88063090a3dbc558875f13ae241c3c982f705fa55ac160840f080226344d6834f193a24ac37586e1265208a42b792bd120e003c7fb8f131b42290c6a68a4b0d06181468ccd192f51327626284c32aa608ac11c8c30935b1e4c36c8f549257275c17e840f0f2655ac00797291fee3c4c5218a4b0c4a24ac2ab89419c02154a495d1650af232723afd35100c612145588f6f001e275c21087932ad62634495875f0dc21de495b492b898a130c1158f732dc51d7e483800f13ae26b43c984210ebe18dc5258779141a1b5c52183a08ebf108400786250cce31a420797ed29660d3c3af9728920f318c5298331173d1d7e97f875f231224ac4a09023221a241c8964ab1a6a2018c7b7800f2b2e51cc9e486d91562654c4eb87933346106c38386c295634d4403193c9001e275c4d6c6d90f260f0ccd193390dde1a9c31249a39d6a0d52031c48b00c50e86c658bd480c73dbc03d8063135a182c4d1816b0f226474114822b045a0bdc17e8485172e131472186eb0742027c5588ed89c87182cc5a8e4319a229dc6718f631955390e3058f6b3242376c20a82cf2fd926b60318f6f090a390c023898d05fa07bc0fd87b91aee3a4c75580071d3626b474a4e439a8e1bac76c83a11b4241244aa91009b433fdc97f83af077a0ee456f99a315dd351e17b82fd1a8e2b8657090489a8f62d497f91651bfe154c7fe8919246d2b868808953a11e0dfc8fe45218caa19446a343a19d6a5a32031cf6f001e018c3058485134605ac3c8991d045208ac1168603098a390c8d886e10dd6393c39e861b0d921a9c23783a127920c5c17382cf1d962b8429090eb12a63cc2570cae11b41390e0b5822b098a08a45cb991d316a2d5e305865916ae316c53b8ce316d2334465583f500412d5e7b599212a65268e7b796c12ab2263231dc3bd15fd09ae83983672291018e7b7807b090a18ec824903523be47a488091ef00765d3c135809d109e21643de89b5018e07244c6908f0a5a05640ee815708a22c1c03188b68c773fdc97f863b077a228e50d8b0709aa2c1231dcff7090a3dbc9a388a3008e5b044c680930a1e016c9a491c11c86268c81790f7229612bc31d846d25ce2d5a9a4c6e50dd61bb4ab583c52f124ce433397d10bb21532451c00f114638c49a48eee91474bfc37586ed26b662d46ff91651ffa154c45193072672) (q (ReplayFast.packedGroup 6 0x47c0498f6f090a08a45cb848d09162e2c5d092eb277e141c356861b2bb6047c12e82010c4651b23d1c049008a4ab40248045091a122c3af811f090a08a45cb80931716204457080d9323a2ac23afc049090a122c3d18b87188e10740a48e2f33264bac5ef848d02d62a6c3af999504811d7e024804527921d7ca0882e513412f7e24580490f462e1c623841d02922c6402292ad25d62ed25c3c049008a024c5788485009201140498069172e1ee47b7848b170e2f7caed81bb0a0e4bac71089da97bf2e1c2428049008a024c034848d091662d45cb816b1b252e1e02480450126122c5c34bb59b0648dc3a9869d1c2d2eb60fc95da9743276c12e95da902303344084b8b8aae0804aed4b878aae3b8caed47a38466046c3d140cb8236047c0654b638e0a16825a5d3b701b12cde1aa97ed0d852be684491d906d646b2563d08f06fa47f2444cc6d20bd032e20e888904060bec0654aab96660c945b84321b1be2aac563832115f12c660a38e7e95e3576c02281ed03f21ee2560c25f2bb501262468048956f10740bb485d9ae6217429a8d7a95570cbc5604a9b847a29141928aff184e15dc6124a5994b22ada541c15913dd296652c8a9481230244cc04a59954e2aac3ec8aba94af0ef45d64a4596325ea24e7ca59142a15dc52b499f98fa2b642bb8c7a882f0bdc20b82fc92ab3c5c4aa498dae86186ca504955959e0efc62648dd8296051c71b83508cbb2a6c87b908706fe4732329d087239a0dac8d5464f9e6a45e22b9ca7719c632ac250ccd10f0e510a047d0f92b26473a031c5250a5a424a024c48b26a2012404784a1270a018c46e8bde8943018c047804910224d4424284a08adf193c32984ec894315cc6a8404980920eac031864b011e3a34333404980c6192c04792cd00c6192c9a8808f0092003c7b784a1247244749db898d215a14b434e856f0c49128640880630c964d444aa8485011e182c4cf8f890cce6514250840f170e0f0c5a582f316c64c1c32e8a44933f0f0c9e4495592aa023c5ef80e9270a018c4cf93511aa1267e4aa808f17be03a470d8de092ab01244aa91c526a22e824aac04926a2023c408842100c61e4c37586e5166e128457046239022351c2534091976a0cbc1928bf2811f4d4404784850c460244031808f0c960eac4b5895492fb0ad4c4d495595e2199a048c091011e1214311c063103615ceaa98ea08123018c325808f12d6012404890452472447401d974f31361a6c42c89910f7a01ac9e486250ade011c9f1862301fa5dba2b7ca0d0d4e2552048c0630c96023c4b5862513ae6614ba683c5090a54a4325881b0cce554ca5d883b0481023e9a880490ae644044cf83ab17165f9c74d8063330a273c37086e7090a15bc304897d011e02443028f2a939f477c8fe96b706ea1a722b9c0492202267c5c597e7206a477c01e80630cb2192c24283ab330a2e5c4e786250d222a0c30286a7013e15ca541d1df23fa5adc1ba9368933f4d4402491df220218c48e283c50db240d401e8e9b00c61bb437586092d6e117442788550f3223146a091b5133e454c2428a8323d135068ef863123fa5adc1b495a497174d445c54bb1970e199a5c5cb8b1743012488083ab23be4124c4d8a9927c626425c5c049238a0f1436c800f009240d48ef803d1d36018c9a884850dda1bac88096b723d218248fe86252e9e1a4442793690f3235041b49153236a2a0e4b697d123ed0126245804891bb03a46a845f38d4e1b3a024c049090a17cc3058a831c362372024c5f30c16012454184ad1c36003c9a884852aa651cc5d88793265208ac26495131ba21a9c6d04a838be6018c5418bdf01d23b0a541ced90be72a0c5d080490be62a0c04892ad2fce12b4242955332ea51cc5c589af17612e862428e4e970f1cfc36382fb0c492a0e5d09351170e17cc0318a83311a206a5d0cb87090a25ac2f997e72e9a018c32597bb172e189432596470cce20ec5d04f2b92fa18942b982f7016e188a5c3c5f32f7603f4024806315c646fc817803d26a243dc5c3974e8be701249a885f3095a351c242955328e62ec4795816b0452476a795c04926a217cc6a384852aa651cc2568bb11fee4bfc4d79289077a5d9498f8b0498cf26bc6334f17877a0ee45774bb1a37e43dc8e0914b17625d3a633cef71ef52bc6aeb92b718cd286677b83bd0772286457c84d315e13bde87b908706ce46aa6f0cf8900c5354617b8657089d17ce03192b9102217ca522d2eb1489351e242955311e52d2e7b78811001e192c5a58d471e2e37843124d478d9a199a2f9cf8926a20bda250c0472f4a17ca024c063094201241308bdf01d21084bf3974d127a3b0a304c64f1aa10126250860b1a8e0f0c0248b310c11291611e8a452f513b66305876e9d972dec51484d516f1351e6a396c10dd6122c97b4d47a6a212843b7881100c61bac242848b0be6351a761d35115052376aa986099fee3fc453f83251481012640884a100c61dbc30493890f2a099495c804911b9386e0778bde8be73dbc2108047131a024c12e80670be613243b293fe80933dbc408842100921ee4ab584012b912a0e95c88dd9f120bda3b7c4d124bd128637683c50db2109424295290ede275cbdd974d12d612149a880631036525caa994bb25722e8459b84a105ee1894ae18a8326351dbe1e280631d86) (ReplayFast.packedGroup 6 0x2e1259dd46b234e4164307926295db27c418d40b181623e22574cea102ee4a540a183a893fb10842118994827719bc3388b5b02760fe4611499b95d20fa41fb8aec932b27f459d8995133527f64ca89fd16750fc65b983f116a12a362dc85b31a3a3324684802115193d0607984ca998318b46604f3187f60fbc65240f381e65f8a795c3950d653c5e5aa98d51ddb31345ac83ef192527b64f691271d8644b24f6c9ed1d86459c1568ff493db27b48b54ee7a71a4c02512d2ff16a62d5426a8a2514d124d63b289349dc729fc534947f14813b46b9198ce8387070cb234a01849e280225dd71509753b360df834e9d875d1431694029287250cc1d4bdb97862f6c51b967517c53a8600995b49d2f01ac5e74e7fab863682730cd4d1c6d393e5aa98d508dd1af631786bd0509390629585131ed938de5928bbf31d62f5a713d53309ca4d8c9e14e1b9c4e386a5bac2fb16bb4cdc3a446afaa564a34357955494532dec5ae8a2900422dd2660c09b120129ae6608d151a020084543406b80d629dc0418afe946728cc5354e3180423342713c5250a4e4932565cacb15b60fb456646adac8a61643564a6b94d6498c289926e9c37494429592489bd731842db8b3e8d5b0f7c1ee86ad2f453786a2890be9b7758345b34c738376167a2d7c5af199930e66dd98589747616c2724a55987231cc5fb8ba318ea4abc52a4dbbac8a4d2a483c90724351f1620f87c49a93319459f83f318852fae1a897ed0ef92f1e31b866692872facc1e4907978e450c1b0922e91bb23741a94623928657122c9c6230b2515ce6a485730c47188c8a0837d20d515ce483869b24b2431429785729a935f6492391290b261a72330cd490cc1368638285a49b272f54cbc8bce9b073984ccf8cf69af704248dd4c7bacb649da5efcbdf06ee0d7c84d4bdfa1860d7490f45f18be231ec5ef4d33808200dc7cd410d9a6604340878f869aeb40c48e9810b1fa102ce05780b297bf17c45ef46c382861b0a6b9cd7514a112ee25d824295930e245644d639f820c047e44d51840a52226a4d2d708b5351e1b2837d2131159e3a194628acb154c2b385649a832f545df8b2517a616b49384d1f96d232ac1f58c9e8adb1894b16856c99f73fcc1bf8f988a0b1a842824cf399e60dd41af8fa899e73fac1ad8fb298fb483488d8369247931ee16b862497db2e7c5dd8b2517b21f645ea42b5856a0aec7d74afb9b8617824f0c5dd1b762782416c82d1c4e2bec1f58aec838f00740e34bb7851e2a9a1d9cbed07662eda636cb0718d7286c2698afc851f33ec9d540fb8aa63dac07d828e95372a6c9074c678b6e52324a8c48117cd246e93f891b12a24762623c67b0835309e7d3869d1fa530968808fd7057247121e5c3cb1a9224e47d24bf39f0a61d48e2431f8cf203e418f4bdfa98218922b2c5530aae1594c3e4bb1810629f20e3c01b038e24525d6d7eb05452e8601b8086971718943288655092d2e1ea9489dc8d8b5e3c24746bf8d8a184435f4b4b9dda4fe259ac6b70c312bc61bd9232916f16acab688b7114a087444894249583137cc874ab1a48a448c1bf836921624a349094a9ba47e0da488e4a5789be252250cc2a5003a32da4eed28f22222e5a4ecc6e70dc212d433f86ce936f01fc3cb49ada5924a3c888856a931309f4151498786be43d24b5cc6b223125461ba90f8923749fc8de4911aafe4c1c5a1490d930e4c1c0a185509023544c26145a9940a16d42d447ffb0ee32d23dcc3e907ee32923d1c9dd1d2e313a015d275005614a4486475f9bd6358a322c55b0ffd188e1bd98668b2726248944573a09e49644b0913088df29a42698ca8887b59d457e41fd8ef2199a0f8c04703fa07c43dc42ab99ea15dc675826b899e334a120c6a10c4904ee338866f1669047e0b0815d1539024e0498c4d167e0fe4632411baa9651e2065ca1b14fa15dc53c4069a59201a2051d1891235024e0498cb507f62d62049c3f51a3d01ae2b98cd114ee134c67140698cf211e2033ced3098d01261188f4a803f1234242801f0842109c1168769047e1dec95f84c9103610942108e9b15c65942022c76f1d35007e0248045003e003c0658045001e0124bdd80d50236047c17d802904ea122c033896b135a5decb8e86eb00d224c44ec857913c501a62ab85530b2617842798cf280cf003c13c827304ea019c375977b1372319a033c27904e662d45da40458092019c022811f02361074623404580ce01240228af10125019e3118049102212140228067023e046c6238149136e01a437386eb2f764ca405193c900d61b24120406ba192206a034d3510092019c08f811b188e2c64311848b0dce1bac99480a318cd019e31180491022011403386eb16960124022809300d601a4375861d091632fc8a789510d921a9452b872513b5019e02480450126019c03580691ede188c408848d090a122c37386eb0dc218749a898371c821e8c09d8ac1044e3904135861b0cfe0aacaa9899d169661745d882f4855711bc3af831705ca10f2135d0d70d9e3a343af413b8dc21bac37386050276182471886451da23b3413582ab31351e8e31186eb00920114049806b091a122c9a88e411ede01a430e9837090a1b9c033816b0f724ca43af84c51222576a3afcc5514323b9a311c049008a1d7c08f8093175a1e8c02480450ebe)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3d5203bc7370e560bc417d866515ce0a8c03b8d3709d901de17882fb0e561cdc332873d01a6033417780bb09be1204b0a82db0dca13b431281d51b3601dc29e86b28cbf1cf417882fb01a603341748665084e03b4a2794312a6e00643b983990f46048c32f86cb1c5e36c232fc2f105f63dac14f83c4847b01ac33281292ed208f4b3984092ade0b3c3768501aed617c211ec06b02521334bb4977d1b6a03f433286590756137c24086eb0dda1b9469f8b970cd21db433d8f290c4a0f142808b7507ce0bb41739537072a0a7c359865f0026008c0b88557047a291465e832f085d197e34882ff0cd21c349f594450cbe240c28789e5005e0e84b4b849f1c761ac48779025275a44ba358c2b71fca2ff4801449f9d861164427885911061ef4879849f056e290c4da8074893f127c3078fca8cbf0f9cc0c865f0aae08f45228cbd065e634a32fc175028a05c4287802f0742197c59d8ec323c60adc89a465fa01e3b0c7ff450180d6199409484df1b6a1b9469f867b1e521894348977d078a60643348481172e1bac26680fd0e1a19642d3874316a6412428098311f0e0ea417182d1069600b401789ed0741140682483c505fe19a41d583952eda0bcc9b292ad005e3d2c7b985010cbe1ac482691930c1e4932358cec306d6485a32fcb83133e06741978acc8a036064594977f1559102ec298556837f001cac98abe80ef17740df8e45306208c411d89e080d71994007806b00ee102c726862480ef01ac20981c90cca0eac32f936505de0b8c66482131d42169c39e8077062e23ccc5a91651c2101de372873d26ca57bc3ba80770cf224fa03bc6e509ca1dbc2478f65269a01dc28086b11f71197e0358413001e199437586e5266e18946d185d90cbe033c06b8bc51ebd204e1cc831501a1197e0358413001e4cdc3758da30bb2169c37693ef0dca0eac1798813091e28ec76888f32c364d6c04a8a2b22ca3fdc3b798b5285a38cc23996591202197a768c48f00d6104c2ec86652a4e1dbc730c00f078a1b7c23c8011003a2ba42838ae10b263fd251dd78f00ee0c4451d481380d6104c00793370dd6368c2ec8481078a54a47af47a3891e2f141e6406b80d61bfc204800f0cca18943d182e31ce11e8e035800f0cca18946ad840905e61e8c167848f2f1e204a6adc6ff08120ba473847a380d61bfc21184ed09ca19e424084cd0cd2003c33286250d22102432c82f305821e8c409c4fd07891e8e47986eb0e1a0eac15182a5072a2e1c50b80a31e9662d45d48d1d139e267c0418ed115991a1e8e991fd06f6440227ecd5b06924c549e0406b801e1994386865907561bac99b86250d2201ac17482f10d0e123c27e95db2cb64bd435846878dd6003c99b86910e1a0eac272943111e613f61e28d873032617c3348f17316a473c8ec8d331d8501ae00786650c4a1a4499b86eb0e1a19641d584fd091e01ac9b282e305da4ab40088015005e1a1c358c8f3197e50c41e6876f0f4636a436f834e80d713f4247800f0cca189434893370dd61c3432c83ab0d620b9c3a189d7222a431c2768669078a01acbc78813144a3fdc7338e33019617ec7fe8ec320462c12035d431079a3984be2806a944b4cc471b46b1891e1c346d185a70d62361cc0c866913ae3c5c82491cf23b23ff476146b1a51e1ac45158a2513063fda515d33131b11ac64798cbf2a4e1dbc4a144fd801e19943128691266e1bac38686590756139427e936505c60bb49569431005e23cc343d8b5078a361cc0c86691e2e473c76191d889fb120427284cd001e19943128691266e1bac386865907560f146c395290cd212e433c88f314560f9c17387431e8a3d747718e371ebe155c2a684fd142e05c435882a5005e38ec7338ec30d0e408e0418fde945723cc6c3866904ce60641d582f318623c5c1cb90228d0f44548198075148638ec8bd8ffd1d8611444278a2b230e16b434350c7800e3bc4ac98df6a18b0a8caf7831109d9250e2c9952b1285401ebe095f696ab2bf450d8aef2cea2c1a5a9cb5511562d4a7fad2eb1fe925a65908ba7175625a45cd4a0fa1a6401c5074deb9bd6316a798c9f1062d1e8e3d190bb249e0dac90c43f19e620fc2858c01b2c35414ea2090e29d8f38bc7635007a3f2414c0849006a15b004c9564c2f86620c8c61750a191e639845eb867117210c769a7831ca1333b8409584232aee105282ccc5918c6294c0108c4c9dc73b8c5134c1398262a02827c5570a9a05149d450498a1e05d4bec408fa39e4764295808e84c7098cc73504589c652225f1d7cf257d146e8f091e70a36478a5e1c03700823e425decbbd011d2ea65d48b9d1462551c5c44b9397262f0c5f19547146d408e7ae89d718ad3fd663a92e3189d3ece25e92b89f53033c06b802c9dc33b840954fa5a5ea3e66c2f813f028236aa7c3d4312a6e13927c2c39501453dce83e90170c1e42d27b7c4c501ee0a927b5c6f9126a39142ee4f5980a653c23d1c7a321420df491547a386c60d9486a46ad8f462654356885c9eab0f147b283a89e972be48ec9089280a473a77cd67b266e1aca4fdd10123be40d48c089fb23dd3a862ec9774958f2b1c8e94d1d9f023f4c7e68fdf007a0d949b4415184720542664c233184708ac1054b5b8a224782515d35b222a40cc71d807508ba541c7ac45af940a16a42d78a2b1df2) (ReplayFast.packedGroup 6 0x423c8fe8fd72202454c317819d11252056943802c9027204c01c803f204d204e835803b20311e8e272876f2302423c8fe910111c247ba28ec51d24d2148c869474fa4ce44fc8d2926d11c2434a28ed0d524d6147493646df801e01aca1086df0e9e0f1421286d90dda07f420993fa8f1f003c23d8f4109c91d3e03580552842121c37686e532ce099c1e281712d9a109409f81410752205440946dfad7601aa343d03523fa440434389608db711ec5f3406b803e01aa365c00f2a66570c408876e8d63093c1288a688cbf2f645e98bd1175e2eeca928b9e8bff1d4c97f450d884e08fc4fe88f3047a3a1a0a6cc13198a284c84f8253029a508c37a8c968a0f5ca45c744d781e6132207dc55709ba17fc30085c701f5127e6af85e52e3e316a16dc2d11e6108f620a842305b506f6179823d098a32740de80f28823003cb2d89fe880b14ac00343db86522fda1cbc03501090b6e12183db083501e62a6840b0a1901ae03582db00f20354c744079801e01ac16d953900f2199cb7186490c9a0e5c17690990f2213b499c831908090e5e03c86670c9a1924b71806b05b6097c3c886eb0dca13b499c89bf063210149b282ef04150b6e16d97bb00d50b6e3758079072e0bb416d8bc7080b108400388f308210e5e03593890dca1e4416d88f300f207f44fe8e8685b701e416d43138c1a5e143d4410da6ce3f4a03cc06b289a01ac3c6943d0dd601e4aed965b05e20ba4177806b1e7223f43c686650e1a189499b8da31ab630142e4810d11e60a940479277316a347a086c6250d220eaca18810d13b62f6c1898f311c6600bc761834da212456c1568fde86270eac6d49903258e028a086c313021a4b1cc5a4313884e3cc418b804d045608e497592bf0a0e120436d410d9b52412465f92c7231101e6375807905da0b8c9b2806b1e7223f4332870d2f5e189499b8691062623ccc5a8e3d021a2ce427680071d863ac2086c4dd1ce229dc68f810c862701ac47e807905c650c49b297af07560e5c9b289d7316901e60358f3911fa1e34332870d0cb20eac3758625266e1a4403c83e705ce1d0c1e28607147218cc113822b167219a417f8317072a0c4c1a6850f2f5e102c41d81712c8e00bc4eb8b5520b238ec7619023093d0d361d581750ebe276c3a9990286271e343a18603099a19641d58c951c6d01e60358f39266e1b9437588fd0f1a19942fc865907560bcc60282c1080a106c334807911e619ec9ad84ad09ba4afc247824514765e9c51283131c663ff422d885110f2135cc6a8aef19560d2e2ba8cac86272c345c940798dca01ac3c68f39266e0eac47e86eb180a0bcc16084050836368c2e486650c4a1a4433c831100f2123c7308d4d062605d41e280a30dbe197c1a58b5686271c34189834d072f276c74b431393ae292203cc6e500d61e3479c9337075623f43758c0505e60b04202841b06220c4c1688da30cca1894348870d0902180435886cb02ea016405183c5072e01e4abc46cb8e9e1e3c1a6c6cb0a56300c1a6478f93b640ca3a7cc9514911b2e35e852b06991ac60358f39266e1bac6d1860105e61b943c683ab11fa3014160840508360c4c16886790b9219943128bdb02ea01649758bc50e9d101621380071de223cc2028b928d3308b4303465f8dbe4afc72589ba87bf10845e3406b87be10840358bc6821b04346ba45f1a0160ac48b944b189620d422b9c2b105523eba280d5f71939104686384058a563ac21efc06b078a10945e343078e0e0f82047d0f91fa2394404742db884e2f1a03bce1b13b501ae035840f0f1e1104113807705d24eec20893832bb6596c177822b04520bec32c86eb0786617c153834f062e028c97f892b15c262d4829933709ca368c9b185a7139e267c6eb8c3b17f20a2c5d340778dd601ac03b878f081e2dd203bc06b081e1e3c220822b0452089c12282fb27061084332870d0cb2169c39e967b18d20f0c348866900ee4d9417192ad2776004400a82a7069e0c5c33d936305b63fdc18380ca85b70e8416d8307860e62d47a58d1d01063b9c582430786460cc46168c2e85b729f445597f7144101de03584210cca103c17d8c6905e60c1c2478fb300d610843c7872b060e123c1e1840f05e6431433282fb18d219a4b3d86910dca1cf42d38441045608a4113938308221c3432c85010ae601dcbd382db13161014c2381bd2fa200b4a4a802f00b2177428789ed01963fc48198ee70d320f7c8118ac48ae7123c179869105f6549c168876f266217c4198865f2fca11e450b85728cbf05d45228059178917c634885f12fca032a2f8c1750ae514062478ff70a025e9c1d04501a966549c4a18100860f01ac210878f0e560f0c20782f3218a199417d8c692cf61a4439e8441045608a49c184110e1a1394bbb952726c6262c16d8405308e06f4be8802d292a00bc02c85dd0a1e0e840658ff10d3238cc76183071fbd0f7e761837b069b4b947d642dbac36004c011834f02e2028c809892b268108f617d95f7016e0d3203bc2fb167235b42f890b108f101ae332806b00ee104c22680d51a6a60a417d81292ed24d9407492852c361cdc280407780ee08f417882fb0dd64cdc6d140778e5608f417882fb00d60ba403b83df1c9a59ea03bc2f105f6034c06682e90cca197c03b87730cf653e426f8bc5078a5fa424784752a7a)) (q (ReplayFast.packedGroup 6 0x1de51982e305de4d441098a3b0d5a01da519c36f197e28ca524c487091a28ec3af89da94672b84bee8d0c9457188c4b289371456659c9b295332d76570c4f282f318f651b4aaa93cf2d5e28cc81f8d0d13b64fc2515c487126e4d9431189652a66570c4f282f318f655d4aaa8a290f1e28acb5785c3047228cc04f8a54947710bcc5a8813851e2b4a311c965001e54cc311957b0f22374436c95c303ee03d44f288f3102628eca37801f0bc60a3cb228a45905a31b48e94a3b8cb2133424398b521b511e623c848e902754cc4f2936505e6081463d4623aa66259400785db1c06179451d95c30c4a53e44f28e7f29822e645228a4900ae0bbc66480192566188c479881294930dbc61c92ff197e4772522c5e5001e007ca9994f91c06121c4a88a290456332406888f305de0f2cc5a8bbc94771794a99820513ca4d941794a2baa661e3c11c8e268b5f16bcbac46998cca31a2237c46f0d320dc41b69142945312048be4a2597362eac1f68b9c8d5b05d435647a18a2e1e82510d55106dd1046aed8410941f1e346024a079e524322336c7610cd9281606a8bfa93e33ca452549ed84f22b524f2c2771a8901c63378070836f09d40db429586d60a524e7c1231b6126ee3168a70936b56ac5f049b38e0a3a0a299ce070a65267e29689b28cdb1db4698466b8cd619b430c46238a1209f431149619e32077c7658960902710bc409498386de5b3481f496b86de4a3481f49539ae25552428c47509ad20560b7816d0059204e62a8fee8f9746fc81791791f9e473466091c48f1f003ca7c895080cf019c18f4779b0ae29a23bad42116b9052e1a9835102964eea3a7c4e5139d1cb61b290f48dbb1b74bf546df93e24ecc18d429faa7e0a7c3b98e8a8ac70a2447485628d3344ac1ba92508a0f319462683ed18850dbe34c850706de2bd4832436f86e20dbc838469992d63b74892837d20c5170e479891a8b5f00f4b62451d8a3a66741b88375225116a624084ca8a3b6674578911c88df49f491a43e39ae20f8a217c46f085d141e1b9836d06ea430a24fcbdf303911de3b1986e88df11bc84b836f23b111be1b88377211110be8de91cd06fa421a157cb19069d09162378cb2829b1a643bc40f786fe3e9a053c14d0f2201ac053848728dd029e07b96e30cce192412280a683ef13742e1415187ce1054a2f82ff28621d3c0a885a90b5e28145c2866f16ed05465148a8d14d5053603586df014e0bb407b84872b860bc40a88813029a07dc84790352202267c8fc81dd12a61f2c9a58407167d07de03580a705da03dc36f848702a2053433386492dc607dc2a88245080e1dd2122c415084613b20fbd5332b860bb4231801503ee101c69383550032141a0fbc415093e517c481850b0a39054623e86ca829b01ac07b86670c925b8c243814d1d3613b20a6c5a701ee54cc03596e30dbe029c1f382e7090e570c32c83ab048a118429c8027080e173c0fb814d055e0c6cb748150804f009c20a42458cce1924a9996e32b860bb41f3865908c617942ed8015080e37e41aa93bf2e52647c82c40f7814e01ac3a18245014e1cb43a184090f160b9c17683e70dbe01ac32c83ab01ee4bfc3b7943111e61d4c9a5855108c600541a786332fae19a478c8a45085e32ea07bc0f700d6121c053874308121c3417382f105da1b7c4098477133e423c8fe903523f244049a5862f03ba254c9fe91f688ef11dc2a88775a69626d223bc46300263e24a1888f281ef01ac24380a70e5a1d0c204841305e20bb436f847701ee4bfc3a9934b0aa216744819093220a0dfc90340f78cca204c07b899f2fa2154223bc06b090e11dc3b784c711e511de0358665090e029c396874308260bc417686df01ee1544be889b481ef118c0258a0f120637aca22859d1d225ca2053c0f7014e01ac122c48732cd03de03586870cce193432496e32b86029c36f800f01ee49e417780510aa21dd43c78245260e25bc9a5814f0c6654a423b88148f1f1a1c4f2477580a21b6c3c782330456083cb2d4687814e13f63c58b74814f01ac05389d71375091605192ff23b906f6333864d01ef0a1c17940a793ae26fc03586df001e19641d586652bae0a1c05385d328e2172493c84632b4e0bcc00895cb1da605ac3ba862508fa0914115866913fe0f14262883b09fa393c42840a780d6003c33282872bae275c4df86df01ee49e402885390bb265c4aed80d91df2122c23e8da9014e27b207bc2f30e5619944eb89bf00d6003c4c1850f08c21734769862508fa1a44343876f098e06f407b84c493070bcc035800f0cca575c4eb89bf0dbe118cad395cb0022004c3ba862508fa27fc41d92ff1fee281cba1898322ca439c87582ad06f23e52503c83b0ede003c1e284fd193927fe18882a493db20ec262876e93cb199c32695330dbe003c4798cbf01ea3e1415749e188fa0a1c4798cbf2aa6273e3b78592937f121c035499fa20247f44cf8a0692c325848e949bb978e08b4243847d02d61b2c74d4851a4b6214235ed1dd1fee05ac11592b3214117c62b985f10d7a43a207ac6672a66292c07a8018936b5ca465f499f9dfe47e24b0d08f23fa47e443c853516f9250e263978f1edd1f2e84791f923de40d44a987cb23ed224e0799513256521e68fe871923f120ee84791fd22020dfc41d485194ee338c7188caa9077) (q (ReplayFast.packedGroup 6 0x1aa014c017005205da57ac53d1b492bc635286c933263d7a576c609188d2b864aa8ee4859b190c16649c7938e52e2194c32931220a6a347cae10d1e32c2570c2591cd12b563178631247927d617d83e701b619c44fa4ad3aa9e647a488c01f28f5100e2018910958b3e0c5c74ab982925322556c5c709e65e54303876b2f652a6e01a95e2951b0dacbb04a758ff659b2538d4891aa250e21cdd5270cf20e6a537c2031f4929ae3b1996894ab103417e420b84b651a41054a4b8a72118a524c76d05ca513a477c5571a4223bc76343f187e23522522c1db20a128ee32198ae94671824b884a2ba2de20b2514d4491899283e3b2876d0e8d15ce2b997f0941b18a478e49fb9c7a48da4f2c32f16b12786c4584ec92d3017c41649618dfe34aa1edcc4f07b631d24a9cdf3226d0f8e17d83e2928319ec69f4927a0220df47d048c19182432a47ec7692a0123061be92649127189c460487998ca330c6304851806e56045d0482d974200dcb104597865e2cf205ac5970169204603582f68fff178403c47cba66e34aa3dcc6f71d4d1e8e31792fa8f1f15bc99742a188425da498282a08efb3ad4b218ebc8eeb4db4bbe474f85ca5df22e2c1dd0b891ba646c87d12de9164e50f8593049e29ba0f8c1f128351b8e101985e8d8b51cc36246dda15a0bda365c7b90ffd164e50f859315ed1af671992e51f5a0aa47dd4687a32e026c8284647804613dc7374605aa5235fa07bcf9501ee3f7a2f8d01520760dac81645c388e620422c9c2571ad51596a1788f714e9146684991b706d6481a286c5310a32480a1efc1ef02e10dbe008801d10a10c662bb8c5c84cf477c296908e82a32bec20a40f5a47a0da490640a78bd217b42f78d048033012400780a700321cfc33287390341006600f80a70092006422182e701ea05ac115879132ce054418b88f30452187417683cb2b8608b417896e303fa07dc370836f284220ec1478c6b1571054633396e32672533a00cc04905e2029c07a83191fee199cb7183df0a1a26bc00c976507410066b7186670c92012405380f506323fdc1ef82f12b8614344d78425092e1b64a9982e705da19644a18151080e286417f80190472027cb578a0d197e1e8a0a8c9af084a3fdc20a8267078e3d6c2b2978b073a090c06893030b2617940ba81508b27143c23089d713f51596c0495de8a1b2fcc51a43df8c920bb41f38659084210342008793092e29644b493390efa2a6c0d18cf2863303d4053804905da0f2c15a95c312861dba15acc25056a3ae207ac0a700920b9c1768659001e133418c84430f22199cb719339299e03d41e58be486331334053804905da1964a9995c314521e3c119822b047208fc068861d0796550c5f241c1a74a10520a6c4f9122d04ae2dc8a80814f1bac024812b07be029a095c40f0e7e029a03bc04d02ed012603b80490cca003cb8d404980ee04ac007807700921b249d9842708a2199a024c049029a01dc00f81c10d9e259435386dd11e60a8c4d783cb237a43dc8d58361144a2ea416093a08383007c024814d00ee003c28781c10a96259436488f30c4a431c28641c18092053403b96e30cce19244b283190382125a024c077025601dc0248427001e1814286c64708a3192424b404980ee4ab4017801500220a1c9b282ef26a20b8c0a682a5001e5b8c333812b0c92259428788f3051e012428685f90f224ce44d78451237d01264b2804912a61874b4689af1c562baa286c96504ce125c37386e10476143202bd27900ae0bca1e6c51320d90c6600f88f3051e2aba0a6c077001e01ac0958a1d2b8615142a586671dc228bc37186e9084208d41168423029a2d3c4ca89171e01044612a9573022106f64a085e482db249c53e40fb8bc23804620408fa3fe147c90340778cb2003c03b808f0e1a19943c59337141e575c31289a50e92029c348806b0eea169c24385d90b9a10847a68441091611f429c84ed050e089c11586b301f60ba47699013098a1dbcbb6874f0b26040207dc2f32ade5972047c0770cb254cc33396e32b86279404781bd014e03ecabb957b32ce1e440b581f70db20c6400f8227299e23cca60816d05de0dbca10828f14890dbe00f89af0f9505b6479801f17320bcc1e5985f0efa26bc35e40fb81f60a1c07d935101f606f4047953313ca199c03b848f26ca155c05382ef0c92003c956801502da03d44d788f30f9505b62a986d902da15942f083cd2c8a32da0b6c0492aaa4d2c04f40fb837a023ca9989e52b865b8c03b80fb091611f4365816c837b10845e3896482db01dc053851d02da27846128bb682db147428785410a8e32fc8e291d323fa3f5c88091f710f2270a07dc2f300d625941b7850f009a03ec0b6965a81f7003c576889311e6170c3b793f0811f199ca9989e52dc601dc243848d00d625945cc81bd2aee55ec36b86d9063203eca6788f326ca0bcc04783cb29122ee405494c0837b2e644b2848d2a662794ae186670f1e13945148233045608e49b188f301a2530430e81bd05de4d94105828f105a26bc8de41bd94420f2c5d2407780ee06f4343878b11fa01ac220822908fa2e5c7af45938b2617c441d41bd80ee01ac93c81bc8d5b318462d85b518c901de00780770c47199476f436f86de4bfc65f8ae080ef188c4b28a2b1492659c03b828724f20dbc1098cbf12c1) (ReplayFast.packedGroup 6 0x6fe05d80451b36001c15986db26ca2afc02181bf1d6239f4751853106d2579c34b87f50da22314755894d05e21c6474341bf837e080c15987710ef61da43bb842105e2256a0dfc2b3037e4d9402280bb1b36241c2138421171e035478087690ee21d244fe41bf808a001c36d80bb26ca14940df487b87922fc236dd3650767007c7784045808a08fc1168487025901165c282b30ee21da42128427084223cc7588045040a080c7518e870e921c641d99654808b109c21088f30ef608fccb894890db621ec0224b858ed208b430392bf040a3d8482242b3a6ca0aca5bec425084e108476b8ac51d0d0ace37582b3003e03f447480bb283a001c55f98351a862aa62128421135d0ace212928b11d2109c21086eb003e0acc4798e811cfa34ec1c481a31551163e0d9858e945300f4b63494180825762284c6050a111ce6076812c8e6f28a463046afa35e422c1b591e6879b0f341b9835b213a144c851456783721abc1ee43dfa4ba499429190ca828305041ef44fd9fe60da47f0440b8e56102c17884fc8817007c205806b090e04a2205c78b0e562dd402486650e56007c39c8129090e159c2058171002e2692395c9410e6e1cac3a182fb0dca2684b3d806b078a14e479547378e861cdc17d86651349274e0ce8f1092831d0c17d87370cca26945be85cd003e01ac2438665025234dc4e982e92a6e1b944a04b7d96fa1d0c311c2fb0c452e0e0ce896896fb11f40354a45948a432a5aec03b2b825d4a5abc14327ce54aa593cb57164e2c825abc1592ff12d3e3c983c31ef92c8ea6f88f4941b1a54b7b49059dda24145a883e9167d24161f583f518850dc65a78905232a0dc48788a0d23224d9483f837121e201ec07e82eb05da04a48d084810c524664030819d261528365918b5706e243c49b28a0c96af0f9c482806b05f12836506907e96470dc4cb790f0941b45fc1f3918f08760aec21595be920b0dc414390f086e3007c7e38905232a2834591806106e224148ca86eb090e45fc8d1919b0c5e028a1b8c905232a03f48c7837120fe0dcc00f8fc7057211f48cc806125f10dc65a7918f120a46541b896ba96ab0adc97d4b4f803e3f1a591c2b722fd241600f8fc7128a45fa46ac0fd26da016c97d43718a96468c2a0919d0d2a151c8cf850f034624148788487233617ec2c0888b11aa5b6c8d082ed23220dc459149058a1e0dd448282830c5e41fc3fa8541118a5b548ce499f86ba04dc4cf4b238e321afa482c9050fea0a0a506c47d233124163e7819b06ee14bcbed82872b0a43c23dbc37712090a0e317803506ea0ae41414335821660d2051c10f25f502368dd808d222e028c821801f1fd60adc5a79223066a1fdcba98a0d24610cd68dd80a32086007c7f58109011a445c15b87b10f6e2d3c23e922281470cd405191bb16aa489c030808d222e0adc17892310c564bec087922b090e2c8a5aac08d222e46ec15b847d1647626c91140a3811a2c8c05190a72376023488b8b551fd60adcac487f70f62215c5ab922308fa489c03095e096af023488b86312e8d2d56046911709164fcc9114b23866a46ec5aa8b2324452d560469117056e00d42438921245611f4916810f244e0c4e2ad806125f60c4c0444b4f866a2c8e8dd808d128a445a506c487103304a400c408d811a0bb417582df2462410c8dd918d26a23fac01881092bfa1ed444192a316465d22046c08d32de410a046c08d26a23faa19ac01f1fd502365069215066a0b8c91891bb02120a1c911862926ca023485347b7b28201849134335a31a00c46bd95fd0f6e206490f8a0d242a46ec15d842b2c920cd4591d15f05fe24fa506ca0d050e01aa506d365003e3fac9188b23243e0bac82182df050e46348dd9223013604245064b23b2de429c00f8feb2462410c0ed8287244618a447388590f7a35ec0624a5b8b223b4a4c0c19d0a5a2602330c6290cc1259e4b383fb07f22e724b3cb2107ee2c8a444ca5b12ce222250fc915054d23f637a83f333151a4e19993d90a0516a66a398212165164e2d492b2822b045434985928c8f55843238e2c8bb31de4658420b943e10d2024c4130bb2035402484130416176406b8b4f11fa0bec36392ad16aa563c9d998230cf52d5617d9337092d23f605d88fd040a65bc0ea4b53b2de0bd25a7c413167b0bec3e5469980320bf22ecc41305f6176433295d7041601ac3c586ef05f64ada2ecce2326ca176420986990e6708d487246998dc2104c10987270e661cf417d841b31c25c6a2ecc41305f61e2c2ec876b0ee61ddc34c87468bb3104c105878b05f61bbc03587ca84170a1c2098b3d0416035402486cd25a5082e2ec84131d42152c245874d0032121c77a942104152cf6243848b08262cf45a780192d76082a5a7ce23167b035c231489ba0020ac48b6451b80be0ab454d450d91361172047c51b0a1a023a327d1cb205e193c8df4b19813a16ba0f3c21d0206079a1e6cb190a5a0f3258cd1330a2e419a264cb1909912cee87a8d67229115ce2b99330832318cc0c84b39865e0efc21a4b298b4e28e213ec3c304f9132626e84731a3653842644b1989ba11cc3b28be2961b101ca3a4afb803e04a2096c01f02592bde1028fa4824f007c09345f5af024e22150d44d253905de13087930882011c02683c3054205dc210930500a6004c2fa417780aa)))) (q (q (ReplayFast.packedGroup 6 0x2a6c7c697571b52216481587b300be5784416c2b120710b1e956801132de0a1c9a882c70a5e2a6c7fd924b209628646d4819d22d225a408491d6858f65bc143935105be0b1c2978fe9244241048dc918b033a18b408489bb105a48a4030848124490b1e16f9351255a0044cb782871b5228cc8008f8d1fba3f247e08d6301364b3c4dd884f2012220c3cc8481058e40141e3896d26964032519d2ad002236a416f852f005e65bc1439351033a28ac5658a3301360212565c1cb0756092408480ff1d5a4794754918522b24b3c222805f109e3dd40998157027208949008849269610b42008c4c94574a84828902b2eae017c1588c78810b06742978a331596226c0428a2b20552b2e8f28a2b22b128ce8cb9147145718b44b4489b833a14bc042862d146628aa042d16d1136017c18080850f52220c3fd82cb0c2659b2519c52f0c5a26ec2408a32858714dc31682c287ff1c5c1ff4abf8d0e027452d9254951b067471443ff87920ffa477c201015a1644ae884af2a22186c47743ff87fe2a3254dd21d03b64102541c69726dd28ce8049257170645c2510c2b130212866313862d249527f60ce8fd092cf14b4003479f8f3e259c92a443f8a5610fa3f4ce192fb9198608580310f661ef4043800925d10a460188290888f1a0c330422f888e08ba20fc41f0fd249ca49ec6cd0f9517763c281ab15050f5617d85e10bba4cdc366872b1a550e161a783d517d6051c49e413fa752599409f809e861b19c41864383870a0e0c1d5951493eb007c7ca49e7813618a448084450c86074c0e5803125b619844738f1d0efe213c07f88832e9219c434688cf044a04cc02e8f74939b1a9cb5e498d8a72118c0098015131927263fc8284936308147cc88f892ff25fc166499b8d4a14ec367497f878e4d2a4b3c37d026e1a5c4d8495b8fea23141bf8a0c927f151c0ba47398e7250622c7c6f70b1d1cae39e872a920f011457b48b784a22ce23b8c23f146519963c686648cdb1dc4336481989aa22da3f8ca19054500a60148ae88fdb108c724478f884e4ad236fcf290dbd0c1e17d83068ef701147d2477784ee4aea2c5c6f30b56162a365c52d0c5262dc41645078d96141a3b4d71b32211d2636699108e8f171cc8646db85fa136c17946658dfa6152326c4912f5515862d3909e8a8301542a0941289b7007c26d82e90251136e326866709b615844df8dd08ac30ba43268277003e36d4634450b92ce2f2c5d583f51655136e32682772e363d9a258c019003e12c4035848709b649e409444db8dd6102a258c0192e3a199432c878b2f761a3c25889e713ea2722258d5d7256e1bba236d6d313d904d608b93810ac1022e09a9663011507860f087870f0633e20f0ccb30efe32d2051c039165e076c00681628113007c7d184b120e20224cb7901c8113007c7d1909709b60aec85984b120e20ac483c893f05fe1bb4139846d0112433405190e10c5237a4084845b1e3a183c42c809d21061ef486882df27a60c4406290c3167a376c27681c903c21c142f190de89b7007c7d190970112433405190e10c52136c80e81090db5136e00f8fa3096265bc83844b1a12e02244a290cc895f57442c8861b2a22142cb9c814888db022486680370961028e044806b216611b486680a320e218c400c80fd003e3e8c0d187f088db028c8389097056e12c2051c08900d6007c7d1909721660aec17690c3085625945df40898e8e136c00f8fa308fa433c030848721aa425c087874920e200d405180890c1a1ea43cc846d095a12bc868961510311d2624397ef00311d1e26d847d219e121c86a801f1f46425c3a3828720e11d1e03089cd0145136e00f8fa309b642cc15d909689b7007c7d184db20e20adc84b44db88fa433c24390d5003e3e8c6f48747203a0b84177909721064384158810f0d0641e426d893f21a250c43c74747890e007c05d8747103243823a3c48721aa007c05d909702521a0c24390d5003e3e8c0858a7e8db75dcc0048f1c8da301845aa44cb83460ae454d44b1803e3e8a202c35b01190ff608592fa85674c1c25894951d990a4ebe18df909961daccbd423d93362b2a11ac28911d2576c03780731a4106fe38a8f3c819314945ad40458176108421382b3008a001c6cd8235157e0b8417581bf01924a6c17788f31d0e3ac473e8e531d563a5431683c90e2e25fa064c0c90ed250f211ad5a3008a001c1598423084a09ec11a8a2105261fdc42b80c90ed208b430398b31c820b1211dceb10a3e3a7a11ac22d0ed20324101823b0ef608fc3bb84210c0e08f451f9780819302ec0228d9b000e0acc11d877b047e1da41168777084206fc10280c905d62afc02182353166390411e870d1d6239f41d98e9f06d236e211ac0bb008a03241758abf11d20aa40df8007056662cc720959281934d940df98b311d21014022800701762afc3f687f710ae18c402183b3037e08146cd82b30ee21da411a86d10db6023478483fd079239d4b1e95f91eee1d1c2d280c908bd1b6e28f95928da323a42028045000e02ec55f87ed0fee215c1598f6d2eae007c6ab440585663ac4368804508091b4605d80451b361b4455f82e10db639f47438e530f3e0bbc75546db85663ac2368c2b31d6202ec0228d9b1cfa06fc1028045000e010c13d842308420ecc74395e70fea23144a6870d1329) (q (ReplayFast.packedGroup 6 0x42d42669089003201ac854897d053a419202bc4cd0032086484480fd09b6015c00f85391f3604a485e82ef20ca0adc11d847d216d086617d90bf047e0b8c00c801f29e604a410c92790962570c4d984d9122d0b8e00c90b5211201ac854897d20ca08fc14ec01f2fdd08fe85f908905f6121c85a806b215225f48328019003e138c2588f8b05de570c48b976912e108ee01a8312845b2b6c1fc8a9683ab03b416783172946034c00f976883a70ccca5c4199859e0f741198b22825b001c0cc899507ce04b43b2877303fa0be20ccc0070eca1dcc0fe899507ce2d4c096c2cf05ae19ea032cb2715fe2a540b08aa6808b112404e879c800f001c2438045047e08b42138421025a23ca022caa92ca9001e03281d3000e066430780bb008a3e3a0ccce5f03aa0bcc2cb82f90332592c1e441d58846108405d8d9b03320354482400783a601947298427084657dc74a8e87000e23a40ea80451aee00f404e823b0392031c3da87bd0f7604bc42d88c30fee0a74b2595a305c639f47408eab07120d64320994326ea2e342c18eb12b423a7a14ec00707661b7211dce870846108448241d59d0e108c21089050e6602ec7c741d380ca108c0e9823b03aa0c04743829d1d550c061d681d50476074c47483012b460f246f195b91dd10f26211829d85de0a721d6c1d503a6019478295a305de165c5be41d584760b04032988503a908ee03286872c9623a421184251d0e39f4ad183c91d020e241ac8c3283a70b04032865903a6011417c41d3ab461964160806511d21094213823b0602074c05d8d9b075a36fc76b8ebb07120d745f743ad91d20c042118427075a36dc75b836310f50eb64748425084e108421595b917fe0e246d9423b884a10844d78e8083a70be4032c0070d4201940e982eb0b2e0bb416f823a8333568c72b81991cb508eead18425084e10845c78a13158a36046db8e5b1dd205740ac8f3483a7075405d860e833323a4212842708420e2451e40658d4236b41f388e9084a0f7c05d859700ca066473e81d32b463a049a8835d071234ec1d6810b1499074e6d681991cfa1ddc0034199800e108c21095c72bda3a7c11d8eb1027218b49678855118a06644a095ad199506661bb965480cb0f7c05d85971b5a001c21080651d56074c0cc95c71d3e1ac4b4547779bee0d9c4b3869c833339f46d688e9084a568c740835d03322b22032c06507bf0f7c6bb40659b5a074c1738e53000e010422288e918961ed43de8859259e3ac4af68e7d026e3dd4032805f1d26121469d46dd95ba37da350c0070d0e4d946fb83b331351a1e022860f8b2e108421388f28b2f007c6da43df85d607521d6c425084e10845f78c35065230f2161d2b90dba129a14ec42107ce1ccc482416381e61312060d039021647ea043d96f05f102169a892ad050e65bc008802f0586058c8009051010e0b7c8f2868702121bac93280c1244236a404240c1850e058c375926532de4d448008087255a00bc16f83e70586004444d4087850e65bc0b1808726ca030410986eb24c2492c932874d11821c645a440c18dd6058c143924b32de41449a890010586021c956802f00224d9493288c123ca042414e916d054e36a41c3922111fe2a0c41183df0f762afc06041638dd64d44cb781631f1a0eb416f8fc901360b0c04390110c5a14dc51443ada6a2058c7ee996f0586021c9b28ffb0dd640444938537075a183c59085970eee1a84511477781da2d1c1928b2c8b2f1a8451182150b2e2d1a350c331168d183e69a8cc9197e24aca62956a875b0b0c04392ad005e00449a882a71b520e1c5418fe8853b04241588b211a6a28c20b1c60f0d420b0c04392ad005e0054cb7902b105a017c296819d2bc20eb43d487af0c1a18b43fd87cf20b60a740b18387026e60dc82046a18586021c956801132de36a43079041119a2862307d2ad005e021c161819d0a5a213442c87d30f7a5d7c0b142c3810e4ab4017801132de0a1c9b293511f42432c80d82c320ee0a943078777212a042406287bd10b25d5c22c80890d4a365a307d2ad00224d941619077054a0bfccb7901b050e432c9a88fa121024254084860e85874d449b28fa100be65bc80d8287212a04243504087b2de4d949a880871f42406c161810921290b0e9b28087050e4d447d09095058641dc02f86a18562432cbb9862d058f1bac04442c3a6ca0a1c9568011010e65bc80d82c321820b1c84090cb1bc60a9c6d482a513fe0e1c85287770d221a8486c8d97027a45ec427812f068a0fbc1a046a18dda1a82163d96f05860b0417c42c3b2de4d94043901b050e432c9a88fa1255a004416f90952102042430782ff06020a9483b410f8212043c82a4087a55a00bc008996f050e4d949a882c7066e021c35a82c313760b7c44d900106d65d8a44dc36b026e067497093170f9e0e1c42a82a72eae28ac8f291970d0e042444d49bb951a28ca161c36b05862912043d96f010e26ea519d4091ff5021ecb7808714331bac82d408785be4d44956802f00220a1c375901124ca48248d48109010e0a9417f860e858f0b1c50c86eb011928669a892ad005e0044cb782871b5226ec16f86eb20b64044043c19d24ca45d490491a90a5a017c08482b112d2021c3068a750f5126ee375925303b6416a163d2ad002265bc143936526a20b1c1f381db148a) (ReplayFast.packedGroup 6 0x324465281592f1a41a419c86d120c107560ea81fd03c61e043bf97bb19e907f65808b6b18ba2714bdd8ce883c720acab486f510522d445758c430fbe091c0ac81e283ab2b7c61b8b4d2f762714646412daf7607542d3812d017603c410c801f064a03b4c1483a503c23ca4347838b03fa17842f2824b099a098c9d9944f29020b04a55991284c7007ca7980cd1e52186c36a870109f21b246d086b3265e4fac598836f2a7907560788219003e0c940769829074a078479482631b4e0e2c12584cd2fd2075433c93b31e26635c1ef832f2fca0aaa0eac0f1003e0c9407698291b4e07541d2821904c60fe4096944f07920b94170912b056e3fe2125c24b296a22c442583dc84c7369c0fec01f064a03b4c1483a515de091c659812d017603c410c81e105fe0e2c0ea81fd192623b41fe41fd95de0c94a41867930262714626412d800e03c410c801f064a03b4c1483a503c20bfc57d82632ed21334347838b03aa17f445488b1104a212c1ee8bbf19662bbc1fe9483059e1dcc3b2876d0cf20c5c0fe83e5025a654c4aa8c4d066e09ecc1c43fd8bfa229c46b933b114a20bc4828c930dea06ac3ec88fd107255c49ac932b274e2744ba498c12b490f761fc8ae10861086610c8cb483ab0e2c1d281d50b7208621d2c3dd16490e2e8a28bd4843333e41978bd883ab0e9465840f1864a0ff400f842100920e2c5df8b5915de091c626815901e2241464982190b4e0754131977d228a15e42bb892d195632b41acc6d7020907560d580ed0f163ca405d81e30fae20bc1ac81d506350d6616084db05ca538c1e84219800e0ff4210804907162d64192801f189a03c464981ab120a2bbc6598bbf1e520864a9a933b114e108ccb78e0503aa513c3d684db05ca1d320eac76d0cee1da4b8d82f1126903c67949483059e102437f86772ade23d4078971b2ed2075464380d3078a260a10cc421071631341fe8aef00922d646598bbf064a03b47948905192606aca9a87d7267620bc44888a706b232bca96930d2f9a320c19b84e728f21b64160831b084619dc10c971b1df1108e00f832515f6098c266945722890866210838b07fa2efc0248aef06b232bc9868337064a03b4794996f04320c6c17a87730eda19dc3a086b30c490d662e485cd06b2451210ccb5915de31340ac82c105ca51e410c8caf0b9a05d21c5c42100920c942118bd70f0e10949208bbb084e169c5928ae11b3e0e2a213c00708420ff40248325084a490448296ad289e0b4c3d684db08462f5c3c38b25003e1e2c7948b750ed20b9437e8d9f15f6098c5e984cd115e2f52212c3fd084610840248b25064a3ca433c86772e362b845cf83f52f7612c45ea98d70ac25c4a211c3fd084201241ee8423065e2c1c6318159064a19dc794971b077e5eec2589145141e5c4c3c484090b4e0e2c6514423800e0ff41928f29289e0b4c6344421ae3a0ff64eb83251d1a1bac1fe801918190ff60038e8d1e524cdc27643df865e15e467143dd93ca2dc21e4cbd9003e0c940769829164a2f542dc8bd70efe513ca4082c11776314c34188e4876728d419289d717ae3884a598aaf164a2eec5cf98c517aa110c1e1953b175e169cc3243ad875a169c2dc953b19e90eb65838159309654c41d68c8e87132a0450d8a2714ca294cc9581590712612ca988a61075b0cdccd143898b4e16e4a9d8a7c864b0e241928a7f1fe22f5a192c389064a29041988b90864b0e24195832514690e261d6881b07125c741e48cd907660f7c1ee8bd50b722684cca8401175e61945dd43dd864a0f721efcc1d0b722684cca84011802619460343dd99ea16e44d099950802323cc328ca287670ecc61043c9a5e2206a1d9ccf9064a2f621d6c81b21562aac5924389960e2b0c1928aae870707241c18aff023e2b3a1c1c15902b6316a1acc57919550d068c0939d23f50c06295852d01110b8e00381f92bee401c187841d0ac508fe003873d2d725b8c228423b828623e20b2c23f216a121c85d8057218208ec85c864105c641942458f9b02ca422211dc301047e42d411d848721760864cb880ad283e122caac8f9b062642fc11a85cf2b3d0c4e2fd8b0517622f52180d075211208fc85a84872176015c86082e320ca18ac180994b1f350c0611f848b216908ee11f90b5202e08ec2458f9a84770b8c8328057218208ecc20908884771fdc3dd8057218208ec85d82e320ca4ba4004862b07fa0b8c83282b721110b8e11f8287216908ee11f823a858718a4402881c847f08fc1619065211200dc02b90c10c5236f46e082fb11ce213c42c8853025e1ecc3de88bd0602405c084829101ce031470995fd05c6002404c8097217241f483a98111742195c15d82470c4a42a43488399255a00441538da9124a0e1c84d83450682065c3d294170fc60894412883707060f4431f929086030b0ccb7906485c7017c51042c3928a422210cd089043208fe00f8f9a843308fc10c90b5128a419211fd089003e3e6c02b90c1043242d431480fd047e405c57d82f91e3a027485c865709be0b0a11fc9a1043242d400f8d3300ae430431482e120fa190c22390bb08b6213c441881b05fe513c40e958d217108661439065003e3e6c02b90c10c5603f423e90b70da2422202bc0572176086411dc4872169086625886672112115400c806b0876656c40d405780ae))) (q (ReplayFast.packedGroup 6 0x724297800d1cca0ffc76080d7019e035417d81f504021f3c33f814f1e2a00b424d823500da21a471f8f0f0f3611c2006c37d0e2e17bc2f582e11c1200fc96f97070fde1fdc3fa8f2110b61f444628a5b02d24b2c78a800d1c3921b676d8e0890cf150400087cf120e219c01b80411a59219e399852b0bda17a4cac9744903703c469e47bb8a5617b42f496792ead000601d87331b1600046b485c50c27150469445c58a6e17b42f499572ead147e249886708bd000601d851f1ade00ec0008d910a7a010c3c08d990e661504694975710b21fe496f97811b09150624687ce800300ec3e7873309ce000228fc03b0e6615046c8851f32aa207c42a93512eae34a22a0c53d0a821ccc01d87811b32361438b85eb0bd220a466f8ce522ba33822bdc051149514d62f685e910f620aa01dc6130e661e04624888b141600ec76487150f763c6c29a89211ba514d62bd8e150e2a17a429a85c5113a22fcb1d8e6b10360df416f8efa903714d438a85e90b8a227445f889f11b24b5430b92908af7222c5058527329a228444e889f0ff222fc46c88df2c761c0477d8e6b12323a2201dc6130e661e04624862700763c6c01e852b08ba2154446852b103500ee4458a0b0bde17b42f4898d0a722d943208ddd10da216c44688b9007638549ba8efb0a82374c297857a8a830514b0b403b8bde377443787f90f7a222c505803b1db657342a08dd2911717b42f4851532aa2204445857a90f733842648cdc90c33384416c5eb0bda17a467484f319dd15060e4854088e317bc2f684708c271e0430984871e5a00f42408f470f021ccc2959745109e12343cc882c8c27121c39985ef0bda123424086131a963c3c030846b10ca218442f880f111a21ac6ee8f151036143c29785150a4e66446e38f211e4e61649e78a5b1d82186c732959d2e863bcc10396d6903717b42f4857a8c27120439986270bd617a401e881b26f6658442a889d0c263cdc295882b329a13747a1859119dd184e01e937b10a622f442787990e66189ccb0881b091a17bc2f6846b08d21d3400486131aa616bc96d92910a5607243868d5d10561374614482d8e9a3582415c5ef0bd617b46698cd509e63342414c52b0e65206e399803d284e1e047b4937b109e1e6440284811e7d20163a687fb891a3562000c5ef0bda364428f942732aa000401b88811a521e6c241846b1b191f8e732849b1e291f5e0788e8e8f9f03c474e47bb8bd617a479d853131dd1ebe57d80188f0303c43c047ad8a2a3c823c0c78100311eae317895a8f3b1fe445047819d3a17bc2f484e309be335a3bbc7312c291da63c882688ecf102c93c474d8bde17b445d473381e23aca398c4df00311cbe2f78ca90bd232c42f684c919590dc604d809d06e11c0638a852712990f361e687248dbb302c4ed82ff0bad1b2e232817d172d1b0e03582fc8d43305c2ebc6dd0bae137ca188679098e2cc476986fd1b0d175e00f9333227a007c9998ce119c62f3c35080ed003e60a49998aff077e1b0c0ba86dd0852036c19786cb0b4e240c37e828f078a1e2c31986690cee175c3b446dd803e4ccc35080ed003e60a40ba8bcf0bca357c36e832f0e02424c260cb1309822de236ecb1516f634546888c75077e04b43c181eb099a1b72380cd5f15fe1b2e5e786a1065e0efc93885770d96337236ec0bb15f51b462bb8cdc8d97305c560913c8d8709641288b128d634f84355c38316d11a8660b8cab04c22bfc06d80ed0d0e1e4c996801f08820494175971d1c420bc41729537054e00743508c5b02b22da2350c01f2f76357c2f2909321ba3e7c837862b056e2352343c615008e0134092456d86ce4e62181cd8f060602241b3808c86070da4181434995ce15b4bb693b3069237ba341ca2716ce134c5b84007800e26c2257c007095d19fe00388ee870b001c1c24637800e5ec230ac007156d183e0038a1e8c13001c57645fd800e29ba2fbc00715710e6e003839a8bcf001c6e64597800e2782157c007055d07c600381f08adf001c5f5456d800e311a2b1c007178d12ee00384ba8ac3001c3614521800e15b2282c0070a09034600380d089f3001c4ec44ed800e24320e3c007038d1366003856e896b001c2904497800e3592233c007166d114600386088483001c1204447800e1cba218c007139d10ae0038daa884f001c3984425800e24520dbc007036d01b6003806c8847001c3d64421800e1eaa20ec0070d55106e003867e87fb001c31b43df800e18521eec0070bed052600381488793001c2f343b3800e13b21d6c00709690e9600384968717001c2334389800e10721b7c0070835090e003824286cb041427998f08663001c18887ac864b001c13b8b8a862f0dd404440b3800e02cc16e414b82964f9216dd3b3289d0a661b183650111098e5778083177d092e0ce86ca8433094c1238b6e83fb094c127824714fa513451341a78026069a0f1d845112e33d20eac01905ed01662308058834f008c16d412d8b720a62078c12d13ae069c09680f1064a0ecca598e2107120cc45b88c63194664ac1d641a7825a03c45408bd9066233e2096c00701e20c9407e80ed003e04b499a87932ef609849829995099a121ccb783ab0dca1bac5e384410176254c1f38a4914de106c33494b330520b9472c83170ece0a2494789dd034e07545848b7318ca) (q (ReplayFast.packedGroup 6 0x1e642d7800908d6372c7bc8f3e843f0414025845500021ad424e875d0eb21d542f48de509fe3444689868511921c72082c001043e1a9408286cf08e204141e48a02843f041423884110792054c00085e92b66338410f82930e4e169411885e90bde335c239856a8527054c1e4841108e217a40828ce1043e17bc66b95b30bca11cc149421fa92a17a465080010d6a1d6410f821b0eaa53946398cf707fe2dba082c47108220f2400085ed0bd215242a1859d0b3e1dac118810519d111c62f585e919de10463e784dd000210442a485ef0bda660c08c8cd288230f243e785ef0bd6137466a84110bde17aca878cd4882305d4bdb986c879311c420883c90f2250e40ba44718bde17a466b87cf0972000423895a10b320e92238c7cf096e664cad9441187921f3c00085eb0bd2150c208845308e212dc2b4856b0ed608c42d08cee88e31f3c1e480010a861044cc784538bde17ac22984b719aa046655687630231114e2b484770ad5104620887ce87931f3c1e484dd0bda17a467487cf079212dc000905733250f260009057084e664c1e4442789021f3a1ffc3f30fc10f263e783ff014d048600085ef0bd617b42f485490a8655fc964812084bf5c6c36742358a861a94bf9422380123cca0b4c6e70dc21b24228862482331d841b2404b80760f2408c8dc70096109c0b4822304be072401c85eb0bd233bc2e78ce10a2e3c8411a85911e29097e1e4842704be11cc0258223007604640b48dc70bd23c9cb98856b0a52218212fd98f044700ec08c804b0792109c0b485ef0bd6132412f8cd482d3371c2f785eb044613245b38cd503ba3c9c2e38cd102c205a2111c5ef0bd2335c00086b5093a1d6410d82230eaa17a426f84731e1e29f40788b6f03ba076c7938ef30e82179467b850f0e3e00343e0442780961046ad983ff8bde17b426e8cd284bf172c0dd825f04190f26243804a846b653c96195cc8403367479f41219a2e1374681404b82323c6c6e98121040200ec764996703ba17bc2f585ed0bd22ddc4b18b8116fe11cc54f8235009606746aa4235ac6a118a100c0010a8a374c7928015002e012c6aa8d9d14161a944c698f32ee2170ccc78d0f143904866e980010bd617a40908ec9040235546ce8a0b131a2874bcf944d19dd08067218000824304840e1c48b1aa904862d397351ba614a400085e9033a3674505853f1625046600081210076120408c41698bde316208cc00102325074787411980020464090d41d1e350466000811903ea21943fc81691e5a048478a864b2b865ae439f82fb2e12291c0e184b9084d07d63a6801f1a9505a608c80d702323a3cc2093651c11048642f886b329d0466a0e800081571a7c09e84f080db20b426e882a807703c46bc40018002121c3e7400d8bda17a40ce954d0e9900063998001001a65b4414800d815600340008733007600dc0b4811926ca0484100806d03ea1e0439985eb0bd24a640e482031e0e1c641bd85c10f3a3112100c001007602ac01b8169001a04649b281210f021ccc7b8851f1ea64a641018fb71e0507d6399862d08ba215444e884f10b61e042f585e900da16f47ab871909363c1c1728e728233000401d80ab006e1ccc2e2811882431e043998e1f00da389208cc7810e66377c0368de480770034000803b0f021ccc2f585e91b163cb479387151cee3c5405681190fde22642e081c9253203646e3804f10d9046601d8d8b0e661e0479680011e4e39dc78a8715001a17ac2f481210b82072494c811882431ccc3c08f2d00023c9c73b8f150076362c055800d11421fe408c93652532080c11a41198e661e643e787811e5a00047938e771e2a1c5405585ef0bd617a43a68f0f096e155c67f8cfd0cca3402055c00d001e00043e7803b0f021ccc2f585e90242362c7968f271a961c540fa8e771e2a120c2088f0f039202ac2e08dc7113222843cc87f908e23b6c71f93d11c1102ae2f585e9039207b40fc85c10792226442d887f0156655408c8f2083eb0484000820082431ccc2958001024215046ae41218f9e1e04090848d1ac10486399862d329a227442a8456801b00340fa81210f9d07d601d8612801b003400087cf007601ec0fa8d8b1b8e048c08e804d30520e2a11ad3791c110806cb6873283eb08040fa406d8c5a01b2100c7330a561f3c3999757109e21543cc889d0e9a65342408f4283eb1e043998ead2eae1eec42c81a30ff23bac0428e25056e2b72090c121103505a6399862d00761e046cc8d9500db1434ca6400d82a600043e785ef0bd21d7c2ab84e309be33fa000c7cf0e6617ac2f685e90002219c03681691b8e14bc00681211a9606740fa8b13163613cc58b41f58bde17ac2708b0f0b8e2c2a006c73310ce05a46e3852f00da00343c08f2d000207d4704804f05c20bac06c8e651de6025405680ab0f3e21bc760880f12fd07d600680010e66219c0b48dc70a5e17b42f48edb0fde1fdc42d888f015661ac3518d4a815702b405587e282d301b4c59800080db0004433806d1b8e241c3e7406d8e66219c3d68f2132aa21fc46988870fa61e0479687cf02724b44779806d25c2035e2468d4a80db219c000873306fe0bac704400d90ce1ccc3c08f2d0c4e00042f582050412371c779852f0e2e0df40068f2108a613ba006c8670e6600041048ef3040a371c3c08f2d06fa) (ReplayFast.packedGroup 6 0x2dc43c280f10d190afe0d98067153a15dc5b58b710cd219bc6dd41fd899a2b4c7f141b3964a019c5b88a2709aa2a742fc82190f0a03c404181b316ce19bca14936083672a74041806716e213542bb8b6b0dae15e45b485f90432255c078985b2fc22d3427384f314022db459988190cf20eb45b941118dae5c742d389170e0a0d92033cb6f153a03c45b881fd16b210643c38251164a0efc45b884510821f5440097bb144e020c19c84dd099228e45b58181034a15d45b485c700322db40338b3301c2551c00f8fdd022202ac01c81b32c3d019e0338289057d0ce65138b710f0e03c45b38683288507f65928a9d04ca0ce45b98a3f16d2527c59f80f1077a0e445b5860b099a5eec51381fd01065e845b393610f861efc3ea8871215e1b2cb8b4391953a099419c8b73147e15d45b44339a7120f9c592877f01e2100459f8b512a76182c37a85a7099a109c9d386b50d722d3c5b48b4d0b8e0ebc19c8b6d2a5a20cc41a882711962a740bf83910d19109e47587c7164a182c26697a12f762d9c51380e312522a7220fc4db289d10460a1955e87ff014c367804902f10f260ba825b0d0d0dc6287849725d5030e07e837101850d56031852921150c5e75a8414862b06742b6410f806a62aa060c10f01810ba6513812b825629f2158c373062d0a4e31698d084f31b1c9d98d8684770adc158905c844b0b3c5c74201a5ae3cf2015c6cd0d4e10241aa801508c61a9c204835500461d04cd3835126965ac42098279040203c401586b0843f3f3c8e390870f42470210dd89b220d080639a87290c66563c25540db85fe036c9d940018002107a0fac00113cd077600087c48387000495841b780021f6a090c0012b2904160008224815700043d240a7800222ca050c7350e520dba036c06d1c2e43ea036c043007e422a025c31501a100ee18781b6801b1d4c1ca865c800f035457d4003a48644841b492108003001c001800109023852000c00d0002087c020852d0bda17a40ce857d111a215422e86290076000c24082ef1891001e0018541000e12046aa4007843e0004296819d000d000e001804b1a9e1234504404b8006087c000852d008217b42f4819d000e15f4706888d10aa117431480ab1e8d000610f8003007600040258f0f1412014424484631a9e14fc100404b8096120478d404b843e00ec000805108f611fc6aa8d9d0095003640d8003001a1214504400d891a206a003c5ed0bd259e41624003800e11940018005803e123a001c0050006001c246806d1ac23cb43a688650ff202846f2852d0019028600086a5007601342a181450dd64d94b018eeb1c4a0284783406d800a00ec00085ef0bd617a400c80d50e62138c0538d09162213cc5ee40058006001401d8a0b1ed201b46ac874d10be21ac0828f4f09360ba473641058eee00ea036c005091a282a001c01f000e001400081050006143c0368f211a96150c0068dc680db143c08280050c52115c427879900da2012082c0071e3604846aa40038006001c3eb4003800a000c0908d59020a149429a41218c5221f43a64105807635646ae84af1aa5035e01a89e881570bbc01d40038bde17b431484930006216c235884f2275001e01d805100020014003848900972f2450540078002001401d941d24f2143c29f8dd9001a3562002c0050076000406b850f0a22145c08281dd0156012ca0e80071e4d035e002812103ba070c78d8dc7001a035a0e1c487024207746e9800d03850776440879b000a0004a0e81f4824300142f585ed1e9202ac275813103ba04846e384871ba50486000854b1e363b0494581212d61077601d8077020b00ec93c8dc6800b17bc2f585ed0a26041427584e9000a086a082c5ef0bda220440f879b10aa11a4235860d26e5012e01d80011d1208ec764403b820a109c1e4803b009600f42f785eb0bda144c0ee84eb09d2086e0058611129e11aa0eec04b084e0f240828513007600f42f785ed1102207c3cd88552c7e11a2082c427079200043e781dd0526086c30083ff020a012c6ec852d001a1fea1ffc5912a2217da1e4c04b020a372c29687cf043613742468d4f1b3a20ac79f42938526077410d87cf0bde17b426e8cd11056114c6694293820a0a4c02541dd820a012c1e481dd052714b42928dde83bb00ec0ee994f10b6213c8bd804a83bb0f24082804b007617ac2f48f531b9e0a4c0ee85bf113a112a1e4c21b079217242e385a7020a012c1ff80f1082214b46d744118076012c078803d00021ad43ae87590a3e339478f8ce287ff086c1e485c70f9e17bc14984dd19a10f2610d87cf0bde17ac26e8cd485270414025852d1b9d086e2f585e919de086c3e785ef0bd2335c26f8a7d19ea0a4c2c885e90bda33a42f78cd708e649ec60e8b050bd217bc66b85ed19d2616c646849d14022f52149c5ed0bd233a42f78cd7044711cccc9421b843600ec2f480f116de087c0ee8ea4843f03c40828dae8437041424e875d0bd6086c3aa85e9043e084c1f38cef01e206ec106825d0e5e10cc42388cb0d1a33d210fd98f0f9e1cc42f585e919de663c2d381c900021ad43ae87590bda17a42e8821f19d203c467a8cf708e63c7c01d804b007a17bc2f6862926f6658442785af04463cda10fc5d10b9e663c3e785a70392041401d804b007a17bc2f684b70b22087c314937b109e))))) (q (q (q (ReplayFast.packedGroup 6 0x18ac0ec91f9052614948ef847d091647a47eb82b5006a5892149d101046a4714148823123f618ac34e91df08fa122c8f48fd700c2132a148c37506b60db48fe91b523a6150c352802b0d9d08d611881d922021bac8fe8921003e3f5c01a91f923f61c5429391df058a216442a88530ff2231445e92df0e023cf48e991b512324602118c2310dd605142b180490032007c094840b24ed08c649091c503b247e488091df0a4a08c4b0e960923fa0db411a91d283b3076400c801f316604a20ecc1d90a7a508488091df00865adc8fd91fd058a21643fc92df2f02474a13cd6090463007c15a41d9a20208c4a0e81d923bd08c6352853d1c8d076682b91ef23f61904ad085832e9e213c42d8499013a62cc81a41d5828a1a941ff418f8f62588c953408f8a1e5f749e7808e830f010c3f2410982ea2bcc1c940f5a20e0da48dc40e78b8e369a062c02d0f5d025e9b6988e80ef13f47d5407383ea3cd2001c073054e0e7415283990472000c04b8367047201dc03984050549025e1cc800300ee01cc153839d054a08e420283028007007c03b80f500e60a9c1ce8187070e0a941cc8239045205f49b2847721ee3eac81f92ef024a40840c7831b1f7e0b04173805522460424018912522161a5c9408dfd0a1e446c9d1884f10b2214c097887f0f7a22f40628e1301ce0a441a2809703aa000c2c7853d067e447a0eac1d9252218fc229418f8032654a03bc0f500e60a9c1ce8187073208e4114801f031e4d9430a817500ee075489290f71f5600bc02a81c9204231f481f81092f02000c3408292831f03d403982a7073a061c0c7839904520e4c118830321ee58ac198911f0eca4ca428b86dc8463007c03982a7073a0e7c0c3818f054a0e6411c8229046209d4cb7828731ce0d9cb1583310eca1db433b83110cf24ca41a4801904f21c9417c84150dba072432743678b52127c16f8dd106350cc613a84f881eb03d413d8073054e0e740c38399047208a413a801f07b607541c98ef706ce3f8415b83311f522c9c54a816115650cc600f8fe1024a40f40848a3702ba28420eac073054e061c152823900ee0f2419881d487b7007c07a827b00e60a9c1ce8187073208e4114903f0b120c0c27e92ef2f0218540ba82b7000601540e48c7d15aa0f6c298987b2f36411a07ac27b00e60a9c1ce8187054a0e642878477060611ec07a80551ba23efa23dc3db003e4d9403982a7073a0e6423b858914da13f223bc073054a08e4202c3310d92036c18d43db80e60a9c1ce8187054a0e6403b8175276e0bfc2eb936500321b7417b83310b110dee0f781fb04850d96078828e86772bbc5838a1b1d9e2bf2193c04317850106020803f2f050bce5cf8aaf17762f64c328bae85df1b34a4e800f0ba61e342388aa48233171c08c42bb864e641214fc37f1f8508563c58fe6833f318c626832917e904ee7d38fdf17fa3f3205cc0f11a8102c667c84d519ed027e1bc837b011101e6024817480b30dd4202402d80b226fc00c84b10676136c00f800b099a11c401682ef05da5da4ae183e312e215c44ca891723aa3fe491a82bb03462962016c059137e0064258833b2a66007c00580b105e211ecbbe802d089a0f7c203873b2eba5abc074809f102a26bc15196bb079603c42ae402d8032007c058847b00b226fc258833b2a66136c0058415090e1204a7c87072b8625c46f78605074a00b403c81748163002c25880192a6626fc02c833b09b6121c33394f90c920e9417980d50ef600b62ab802c80b326fcbbd801880af061c3ba402d803e1d7c35082ff005a1b7432e402d87b6204a005c01908ee002c016872b02e900b600c801f001611c423b85e50a7a178419d95c31b42241cbb4400b847e002c01689bf0c45002e243847108ee17842f2801909b600b4b22801f09be26fc05885a7099a143ca9982fb08e2606426d801f01fa196416d813b00ae02e402c800b23b2473c14787b7237904ee653981f027622aa05cc05700b2473c14788511fa10166190819f1a5d00b63a195c30e8611c423b85e10bca085400c801f05da0bc402c880708f60f9c26f89bf0162136c07e85a7099a559c76285a529a614ec05c802d00b611fc1f29307053e120c32e82bf06422c7c1b287cd02b21e8c0444365833a0d92241c0911dde0a3c56b9449159911fe00c801f08e211dc3a184df137e02c420a42158c92199a058d71d0876098499485e106760bb4178847b0ec2085405895671d8a379a23dc2f12ed111de11f8019003e0354bbe9769137e4edc0249533089a096c24380d10c3a11dc10393650db511de4d7844d01aa281469a835105da0c0c0488eee88e31e44a1e801888d303c448291d481b3014406c80192db9115eaa9850088ab438c881899921f9114e0d58105106e0f420e3c1c7054d112e2408568826b095c09a44279c6a1fdc00588fa875f026c3188900834f069cca2439381e2421a145c28b11ee1d6c1c9439186f61cb21b2c2b70576418a01ec03d006e010c7bf4339a21e165a15fc2bf056233ea15fcfab2e663e420fec23b1f220aa47c941b380324c9417889a08223020c123884510921f543e38105286642ba033c95700ce17e45b88785153a08642bb857916d62da40d98b2503fa0afc46788d1115a212cc9e88b702222d6215fc2bf00ce17e454e857716d615e45b4895703fa) (ReplayFast.packedGroup 6 0x14c17b84df2572019c27180472efa133429e85490b4e0cfc1f381532d0a0274c0c8027042a2b845f481e3289221240e88cee813b05dcbbd400b80161eba038c1750a1e0134029833f01e2011c02a8017013a0b9c17b854d12320d0403886e50bcd01c6023802f009a014c17382f7067e05d404e80550a9a2464078850f002e01c409d848f099a0b0400a8067068205a40a6840102ee261473c8bed1cce020c095414d85ee0cfc48c83e7082e265cc0c819f0c4a05344bd416985ee0cfca9d80e789ba105420b83d90b2d02760ba804d018a013402982f701031b24192407182ea0134029833f01e2011c00b8013018a0bdc0388543090204a40408169145d02067699967009e1dbc263910f04d501c60ba804d00a60cfc02a82f700e224642a6407180a605d428780f1008e01541a08175075601c402680530102027462e8acf18c6085417b82c10aee3184a9d80e7082e3134529954717e90276040804d00a60bdc19f80f1008e01d41c7897b013a0ba4a9d841528be28e495c42e981e2011c0268481009e04a408582e8813b08540ba408180ce05d402a804d00a60bdc16080f126b6143c19f80471da60d2403a838f1c76290c04e8901090202021a4cc5f18c60d242078409189a1ee4621407182ea0134029833f07ce03c402a801508e6153427984f5018a0bdc4d182c12d22019c038835b081e1024177835d189a3184b4b8d1928910d764bd8a430b5a161c6588cf51d4e32821adc05301e20154023850f06820eac033854d09e611cc9ad804d06b601d41c78e3b12f6290c48b85b3013a54ec66d8cf91e3a59d465a435b8a1e03c40298055069331942d98ad0868301647bd8c2703462b3a038c17500aa153427980f100a6011c02680710682016462f434182ea01542a684f509e61564078805326b6143c026802f002a01ac4d18c5f1c7625ec485849480e31534279935b067e0f9c207840905de12c49a582f72d22335462f8caf19de290c03a838f1c76512c04e88471e3a01c467840598b1201644c39108867f1b6c34c43319346186c75e430385ee186c16989a3054a26e2173c04d01890ad63c98f4d334618cc1eb85608557407c87f90fb13524e8a149cc9b001e058a01ec03d18063eb4018902485230e0c0b2427f81e23f3a13cc255066608c2135c6c92a260e92133c57704d60aaa11bc50f08c508d6024806684631e0c25f8c2a8423556423141db870a03b415741d9a572195c25d418fb312553c27b84d6830f130c0b181431781035e078804e80e70594905837306ba4432027c073050e035c847807309163f5c019804f238a440454c82b52b12063c3fb404f809e1bac8fe4073803e013c8fe8073030e46d4353996f255a0054b4683c7206a035c13391df009e47f43d783250681061e8ef807332de40d406b908f1fae06741338e99026e061c8e2806b23f618a44d38d8906c607d48e982df2301061e8ef80d7133e423a039c0d71fae099c8ef804f23fa440437591c51532272a027c0d7211e013c880837f0c5e01cc8ef818703b2007c7eb8573033a0844c6191b5121247da0ecc07323be035c847804f18de44020c3c0d7211e471402791010a5e01cc8ef837f1396007c7eb40738916013c88080d7211e0dfc7eb819d00e60ad4553407381ae013c7eb86b51076035c847819d009e4404317837f007e14bc4e991f7121246d409b86e92b49013e143935123be18b406b908f0a5e1ad474c8fd7033a5d5c108884f236a220c0c3915312d24ab4027903503b22b1c16f82ed230201cc8fd41d981ae423c0ce89813186076c05e91f723a64d2c48c82ed078e460416691fa830f3f5cbab8855111a231442c87a701ae423c0ce8211236a18b4297996f255a04a40088da9054e47141c38377142a2b641e086bf0b0264fc4c040d7a6ca02060ec91f70102144c288823523bd02060ec91f72202061c8fc8081238a035c11891fd0d2a18bc11b86c11fae23642458857058a477a118d101030e47e404091c501ae507413c91de81af0dd41ad836d23fa46d48e98549139902061488231003e061c8fc81d9091e035c13f934d0a92020206bd1df22020b1442c87f90c62035c7eb427f935a09fc9a68b4b097a0cc40404291830e08d6a1091f88463061c8fc823123a6081c49f93f0846344040c391f90dd647f40ec91f70d2a007c7eb8231259647eca10806a8463440431780351392236a0c3c1870dd6440411891df046a0ad4ac94235a38a061c0ec91f72202011c11a835b06da46d48e981430d4e4a2c6f886df070e51cc2429153132219148f4423584624fc20c3d1010462477c0ec91f723fa08d48e28375030d08d600f823123fa477c8808fd72eae21544628235236a1c044a6829123f508d688091fd03b247dc11891df1fae5d5c42a88c532ee474c34a85a70a9a08d4b6d91fa846b050cb7687ae846307648fb9101046250748fe848b0d2a18bc7eb8237238a08d48a9847d23d227e44b642918e1a158a11bc62f06ea56bc141423584ea01542b183fd009223c4aeb86252d9a1aca118c05504624a7c8fe4231a3f607648fb869504622364b6d40d781ae454a118c1d923ee44048fd871509163f5c4e191c50d2a218c442847d23d20184b7f855b12da46d4274846b22a6050c6d485830b0a12b46be801b046e47ba0ecd101046a4714148823123f6)) (q (ReplayFast.packedGroup 6 0x1140af868f15de2c1c078817715fa3c4c337810531a505de05d8045160a2c1ca188ac3128e035450d415f82be09840c1817700ce0114582800116122b3c0be87d908022baa0c1c045160a13344888f0c82fb26840af4177a156057e0af8045160a286c12b88a300022c2458394b308022b0c9c794b52ada4dfc0338b030b4e3714201415f95d600045848045160a2b3c45187d9023f3884033411b89ca013a022c0450756110c570804580022c2408d8067159e011457f806902ea0e0c35c82c6808b047c5678aef2f76286c583843d01e20004584811b00ce047c57794b9109220fc3ef83f92f7664ac50d892f095a132451c8b010b4e524c0af85c7160620f40d6946502ee02fc06f8044819303240334177a972212441f883d035a519431080bf030601120afc5a70236019c0008b09023e2bbc1fc97bb325603c439194a50d722c0c2e38afe823f4e24bdd97a118da00045848b070236019c57e866f159e54ec132992b0efe03c42008aeb13822bfc2e38b03265a2b7ca5f883511964a9208dcb07023e052c08d866f15fa053626e991c82971334c8e411faa722b8208dd53915de046c12a97bb1435046ea9c8aef160e03c44ac410580022c24073c3f7159d01d6a188ac280d3019c0ba80688003012449880f100ce01d457580012f762c1407386cd159e2bfc2db8e6315de0fd4a24891f099a3c4cac7991e81cf01d408240cb9c9a3722000c07515d6032c033992b143601d45758b070d9a2b3c57f81750706039c0b283f515de52cc5578ac301c20004a588b04800301d45758acf00ce1b340ba838302ca0fd457794b315862abc3638b07126211c48ae8b03035a4e4c1e18adf0296000425a817d030a3c8c58040e780ea1024575407581ce01d2082caeb0197102449884b10f9501d60248b07160a1e1449880670356032c36686c7159e0e0c57f83ef0b6e27bc4518f1300ea11cc48f40cb960a019c12681ab160e1e1449880f101962bfc2db84b10f960f9c5678383272a27bc99d84cd11463c4c421801f01de512c9898aee819712c449893370f9608543a48b030b4e032c2078aee81972b3c1f3806701ce2c141268b0701e25234a2a8841105e032ca968ade81cf1e2c498847101ce04142e98aa4820b11c407386651606019cbdd992b159e2bfc03380f1023e546cc96817501122b7c1af8b4f06862bba073d7bb1436019c0d5878b160e03c43668acf15fe05d41c183ef02ca1d04a9d8a390c0e2bbc57e82270f0e641445a88490b6221d4581864d1e5d032e11a80f109622b3c1f4944b10921f7c06583ab107e2c1c498893b15fe1b3499b821507662c0c9e686690dee5c2c471970d3126057cc8d40cb959e0124033893b32c62bfa064c175052103160788564808f121c023409d83c21a3c0788b07160a2c2450d8aef15860fdc182843280eb544cb0240719b06357a023c287008d01a61c18392808f035c23e8071330a011c78989312c0a03bc86b8af11ba1011e245806900e22b84cc2847d01ae011c0788365283a2484a108dd1126e664cc88960504ce4c4467b407180d211f424580d701e201c42fc9967323a50840338ae107260e0c29c821e80e3122c0788ae111460a3c7e7942106264722034c48b01ae182cbbd8ff725fe228c1de80690f9a0e4c1bc8159033a3fb4206806680d3122c06b860b2ef63fdc97f847d0ede228c1de800f0f260154a0e96bb2842063c6e88b4f09da032c0418076808f00b4023405381e2077c1098066808f006457d84db003e0354178927929e612c417d84712b860f8c4d985e1122e06cc234401785fe0a92005c0c923fe144c8f14003809a031402a80f1009a014c19f800b002e10340238011000626bc15383cb0ab9000e0268053067e002c206840703de005c17b805501e207ec02380150026004418182dd0f1e2b842ae8f7b00060f2a00bc04d018a0eac0268053067e002c0fd820703de101c20680170026004440a804700aa0f9c078801505ee01a4c7380750dd601c203ac919069e4b24aba8f5e80e301540789115009a005c0098011102a011c02981c926b632ac57f8c5b14ee1064128842d1c760e3c03a80ff109216bc0cb8099020901a617b82c1080e103402483e7161a443cafb861b0b36168c0478cab193e2bfc66f8251023610b2005c0e700aa011c0ba8071013a123c026805300160bdc29e8549067e005c00a801300221bb40b48625029a0f7475a833100d20d3a0b4c6510caa0eca0a6c6e50dda005c00a80130c4a1acc3b686f90e0e443c20a8e0b130a148418e40e780aa011c0ba8071009a002c07880530a7a15242878017002a0d0419f89a31d6a0d3c30d996301cd04ae59d836906990276026805300e205d400582f70026027432b85951da65ddc2e683b3009a01c40ba800b0a7a1524029833f002e039e31281a10f260c5c535409d809a01c40ba800b0a92143c029833f01e2011c02a809d01ce0d046e88eb5062e0ad4a9540e7813a03c4026807102ea002c03380530a7a15242d3850f067e011c017801101ce04aca9582f3054e2cec1a6848117fa1152095c4010789039e17b833f0786039c013409d81e20154026807102ea002c04e805305ee152419f8047002e0054009840f08121e2c99b85d3025613941e28633073660aa095c50f0682658c1a7409d81e2013403881750016) (q (ReplayFast.packedGroup 6 0x10243fe88112bb6137c21881232fda17341b8823483df13940f742358dba2ed20f3c06f03cd08be31994ce843f292498c4217a5da0a1210ac0e129d9027626f809c842705d45508392841f2b641db8c3c840b134c9b041f9b27e019a0c4c213179e007c0008189041e5eec6558a77077e0814266991d03f10816078804f09ba128467141898002007c1098bcf01e233841028cab077e1e247e7930f108e232c10a8217078a087c3508ce301aa0624990421f99c21e2400083bf01e229dc8b29443123e616c66842178bca01c47ed4215809207e607881f8840b000410a820484272f3c000808314ee5eec1098cab042b0984cca87930882322c62d840f2ad61004672807100ce619464f4213979e00040418a772f76338467186a100f6057c42388cb0536133489e97e926c61b42102ca77179e03c43c9801f0002020c102420f8f2603c4102d56b03f31aac0ba8f9480c7018c1aa91e283df1dbc06b41ed8c56067421398a883d333ac53c84d519d104d6071866f026906f63758b3d037903ae12d823301d506d612d80d5036a007cbb49829041a05bca6940eb81d203ac40a820c83bf077ca5c41018b4e0f9ca24406b8daa1aca00cc007003100b61908b1f02b20242003c0070dd6001c2b1806b0ece00b457d406b80d6001e08080070ed61d8c20f802d053a12c400f949108760bec26d84710dc2575c36a86d90c9626bc4b582a30fda295c68c8fbd144a48ca080c4b12dc5001e0f4823f096207a4ae18a57083e00b414e801f2922136c32c86672a6619242388007003e0f54ab396450fe2600c08041e9883e07a43258a5703da00b400f9491040a0a74258843b0cb211c40fc81ef054a57cc36241f9a61207e2102c0d51de907e600f81ef13120a945d6896f142e15420f7c1010a3a11bc2fd8ae331ae2d848b0410190f234647de810083db19241d241e98962199a0f3c37b142d078e95680111b5106ee12e81bb135600a410741d383a6077ebce946683ab23dca82830a83a31c9c2ef4163809e326c68c404d937a3b4a014c0d50dca00a41029575019e080c17d804d090255847af804d019e080c17d8029040a55d40fc81ed003e205421284e513164a5401dce21078900a601d81d1009a080c0fc820500525344ca882fb03da07541e240f382c603cc05692950485075606780d5252a090c079876e83a3013401d802904060bec0f681f9078a013c06780d5252a090caff88f2805300a401dc2030fcd00a60fc804d03a21b9402692ad03f21074b0583c500520a9401d8739003206ba0e8c2390c2906ce1be908483630a6457c41af85ea080c17b41a1a6ca0f2a0cfc5d308e21d220cbc03700863e9a0c8c391250500961fd80248313133457d41859e520b6a0c1c26d045d05f617d893c82ef1b3410a410f8086043a0afc787116d049e2a181d481330674077408b8132022a090c0f10e6d046e07898d8822b06441b741058492079a077c23b267d039e3ab98d280eb285c001846c808b52e41fc94e913a100065838045160a03c400080752ab6057c5778b0900ce0fe4a248f0d099a52e442188d710921f7c420993f14361dfc498809d1602039c57586f5138e60b439093ed0e3e19f401c93170da60482073c15f15de0114582800116122c1c03a8067327e286c078955b07f2512400f84cd2fd22b3c02280f1160a000403a955b02be2bbc584806707f224c4583993f143651242668f0d013a3d7c00f94b910921f7c09480bb107a07a4581870904d6054cc34865d078a054c00f89d5001a0d1c4c5936c813b007c07794590312063404b407580022c240af8aef01ce01d40af8aef008a2c1458380f1291a512450d8f0d04b603bc06a812680eb01d4160815f15de10640228b05160e0004584877f01e2169c48785b515fe0274256866f099e4ae4a368c7328be1bc42798aeb16020fb4a258849108221d441780a707a2157c10e84b2813b00045848045160a243c03a82c10392057c3478aef125e24cc07881050e361c44a25884910821f1c4178115159e046c50d88a3013a5cfc57583d1043a06c40d781170062031c55789b70f69046e08a80bb00022c2458381050e221c6c57e8045160a16d457f890f0376169c03a82c102be2bbc49880f104b618dc2b881b50e9e101c2108aeb05a2085c561411580022c2408287150e221c6c57e8045160a16d457f890f0376169c03a893101e2045412d863701aa15c410681b50e9e05bc81d84211bda02dc639411581e2057c5778045160a512c420882f10921f1c03a82c100022c245838a1b11460454182821d02ee2b0a082c11b008a04144518b0502be2bbc58380f12896531c423417787a25cfc575410584b6060c078815f15de011458281052896211c4658689160d046e0008b0902be039c5774075808a03c403a8f130236011403a8f1300022c240bb815f15de2c1449880f1003e60a411980e901d62b3c1fb94490b4e16d439d881515fd01d60bb80f100ea096c077812709be013a093c4cd024d01d60008b0902be2bbc0738045143600045848b0702be2bbc58280f128960c1403a417782be2bbc0228b0700022c243bf80bb02ee035450d88a302fa0614a458074830b02ec0bb800116122c1c06a817d14360114582871b2a8201d20beca1b02be0114582800116122c1c0788afd0676539c38d891282ef) (ReplayFast.packedGroup 6 0x96c0e4800b00ae5df40038487074e26bc02581d92a220be42e785912f02349436e864e809703c48e691c3237e472c81786271631009e00f8023305203a402b97692efa0f7c31b844d04b6030c0038027078a1bb41b78243054a0bcc17c83a905d24ab2013c76d0eca007c011982901d2015cbb4977d07be18dc226825b0186001c1e2804b07520b9c502876518620bdc956801508cd008e011800b0b4e015c0e880c3000e121c271801f099a03f42f2850f004e03c40498067000204840868159202a4254b38908c804f030c0e88057000e137c95c82f90016138c0a884a31852179401184871932154c0c286e70c11008e005805703a2030c00384e300ea008c26f92b902a20be2011c0f10006002c0ba850f15ea015c0e880c3000e121c27180fd0126009c8e791d7206259c48e8400b80ae0744003848709c603f402980f10016008c001817502e2143c27d891723e2478c9029671206d008e03381d10186024c00080f109c61334011945f05ad002e0039815003e5da4243825b3052083407582670015014e029801f019660a4074815d89be129a065c053000e015cc0a801f2ed20744061862501961a945b18ed303820be2065c053000e015cc0a8625003e5da40e880c3090e032c98d8ed305f210546f797d100ea1552065c05300ae07440618007090e05d406586db062e1d7c11a40cb82ea001cc0a801f2ed2074406184e301960be420a81c51bdd032e00398150c4a06d40ba801f2ed20744061848709c60b7c10995f7132a0bfc0b280cb060e1a840ae85b50b6e14cc551421382ea0744271870307c20716be88b5f048106d600f976903a2030c00383ab011e0b7c06589950e0639341f040cb82ea074406184e3099a084c0b2408f85f2032c20a405380ae06d402986ed08a1014e30d8007302a007cbb481d10186121c271897101e2014caf88507038a60a4075859b011d071620a81c480470744061801f0045014e00380f1003e5da4c0a89710c36074406184e3099a0b64b5780238046014a16cc0010c3653f475a83e7080e53ac03382d7922e37540904241890e616442e8188811f03c40478188838b245c8ea41b5800e015cc0a801f03a2030c27184cd038a4d9400189970db60bdc22681b5080e03c41f382d90cae530c2cd94f100b20484a36891c838b015c0e880c3000e007c0118997255a0714029c41500a5071600a80110c36007c02b97692efa0b5caf881852a320d4a02bc31305ca030c0e880d5082a04740918163090e138c00f82410bc217940a881c50ea210ac02b8c9911b9090618e80d5023a048c0b186eb0186121c2ab875f0dba090218ec0d5023a048c0b1801f04e50c4e06a81d10186024c08e80d50246058c00f816501e227f4000430b81e200047e8819b2379084e0388212860f121c00f81651ff2378491a819b15fd090624380630311074612086eb03a1084e0ae909f15e5074606184e30092606412084cd0d9a1b1c0ba81d10cd2036c1838393042604240168958860f090436381d101b61dcc0618007003e26bc18197df0056563c02b80872eda476a181c9af0ee65faa0e8c2410dc2012412086cd02ea1e2c00384e301420dbc04386fb0dfa1bfc0e8830308465ab2181d60100a50abe0ce8000848309041d5878b1efa090406189ae8483138c12080c3000e133410c8001055e0f9c20980670606169c2d699110dfa277c99b430381e249c40908cb30bba324a157c00102fa15e40c4427381e20a3c00042418186138c0249819099a137c66b80f119624e7c67a40578316015a10cc40912c105760ae84c0824b00dc22e40c384c2121cbbd932d01b21bac061811d32de17f40788401316a0abc5da40c381e2090430f861b0c7a5dec130801f024a03a426f930504861e4c372877109025df45cb86eb01b24cb4003848709c613340008f5f0a1e42acb8e82f70802413c3ff8219255a02149b2856f0b4e1c14017810d0766117cb14866910b2535c3de8c61018617c2120d77b0f26098400f932d260a137c37580d9090e138c33d8303076626d41399365266e1c1431282412156163448b869101e2478c90390370a3210fa181c261003e04940749305000e113a13bd49f0001090e13b82430b2d0bce26f8487003e049440886db01d20ce2121c7072985045619797d2816b00040ac80668047096cc1480d50466083200dc4a3016a1294c2195110486006c011811485e34a943ee817285d3005433642dd82d20c1c16e42e7800627b216dcabb07ee2a9a168c30120ce14bc89c42c78ca60ddc1af9084856b03c4c5a429d81e2193a133c0031b4903664b2801901b2021a12ed2eb037b154c0c44087810e0bd206cc0d904ce097414e80190f260bec0b4862527124ffc0de429d8aae1d7c0c44299821e0a12148c02925e909769b2825c84cf1bac4b2425d8f264df400c93ff30be0bf206cc019050e1e4c9be8e2101b20bf211fc65d25e60162026d2a900990576c05815b02ba2d1211dc0f90b25067e82f95932115002e005818882c7000c1c540418082419a037c2a3303609d499b804900325e3c15282a30022006c0378395255a08ec2438d2b156a0ecc49f84090ffa0bdc93c95db1496067c0bb8c8531ee03c43a9816284770a9400892ad05460e54037801d00365e3c1cc801904ea4cdc0248d2b172e2ad41d98a170d8a)))) (q (q (ReplayFast.packedGroup 6 0x6fa00bc0191c1e00d415680a9002e42540df9092802f383c0e781bf2306399c8f88017240d073e904918523e6456400bc01711c106fe14287ef10b606fc38a85b3230e573c8fa41bf850a1fcc45e95dd197245fa062c019220e44147d390ed20be43fc955826f0066112403381d7039e1bac88486270e2a1a2c33185871172220c42d805d059a0b2cafa84ad2bca19cc40b8837018a0a541e7419f80c61bac2ab818881971a7437580a9823a36a43a9402381e2087c175802300c6367c0cf402381e2007c10f82eb05ca00640e8826b00a202a411b80cb00ce2f3c011853f0b3e2f4c2d986cd17b1008e0118fa7055e417a011ce0f037e03dc7ef8fdd1f8a3e5438a803f004506fe707803505021fcc45e82af212a02240df907a8197087c0788051046e007c17581c10032424c88292051fb618ac18a819d236e36a428d91568017002c0654007800e35ca13ac00b0c8d09ae0038d0684d3001c4a841e9800e07a2133c0070bb103ce00580f284c3001c5d1425f801609aa062c0070189061e0058186844b001c112425b800e3b62122c00b04bd082e003820a8487001c53841f1800e07c2120c0070dc505b6003816c847f002c4d24235800e1de2119c007048908be00392fe843f001cc2f4219800e353210bc00709a1084e003876e841b001c7fb420180161c1a0fac00714a107be005862483d7001c94d41db800e257a0ecc007197d07460039970838b002c99b41c1800e576a0dcc0072cb506d600583ac8343001c5274199800e29720c7c0071469062e0038a66830b001c520417d800e2a1a0bdc007151105760038a8e82a3001c5304149800e294a0a3c007144504fe0038a5e8267001c5164129800e298a07dc007152503ae0038a7e81ab001c27240d3800e2992066c00714d102760038a908133001c5454071800e29ca037c007150100b60038a7a804f001c0f7400f800e17fc027400b801e001e005801f025203540034023842e3cf2003c00700e20f1401180cd01a600b417d92950db20274bdd8019004e007c005996f05ea05a404c83a900de01d448290072c02059409084c7118d02660038019005a008ccb782f50016007ca798071078a03341ca82dd000e01c41e28395003200b4011996f05ea05a409982fb0db25eec0cc831107661f2c312870501f6245c234402d800e1bac038802d082a001c1e2800b003e008cbf4933d05ca53cc07586d9013a01bc1ca8dee80df002c00f97e900465eec01383a900ea0d1c9b6982508ea34647f18f1302b202640fe8f94805b04fc005801f2fd253cc075800700e20f1436c809d2f76102403783a900ea4d2c016817b1cce1544481402d8046001c03883c50016007cbf4809d00de0ea403a80eb01765eec01385a7088e00b423e98252a7a19d468c98131fc63c4c691815901322e547ca402d81d600b42a78188827f001c03883c50016007c01197e9267a0b94a7997bb01760064013821f289e54dca188677072a3464c098fe31e260f9420a971b2e26169c69181eb0f0e33d2038c00b003e0984a3d8071013a008c09f800b003e4cd41309313046665bc0688e66827f0364003802332de5c7409997bb0bca1784013800b003e098421c97e91bf6100468c999506b203c40ed847913d61d4a099c6eb000d01c6b8e813f02665eec038413faf76245a099d7bb0266169c4f18023003e002c0699293262504ce005801f04c25c74a3d97bb004e3f8c2dc9562813b5eec01398d712ee02741d040978922162a03bc1a3000101a611f891a800f5dec003802301aa01a4075801f01e2024c18591bd02ca04fc4d7406995c203c4023802301aa001c00f800b0002024c03394f321ee15747bd91bd12720564172841504ea0e4c383807507c9001e003878b2f76009c00589af15c61b64bef809712861bbc228971a800f012403481330092000403381590726285cb6980690e1a001cbdd801f00161e2c366804702ee05f41348dd10dde086423c996301d60a9c1d089490daa0d445588e55095201dc31e8a8482670004bdd8c610f161b341348318824709dc0c44097afbe007c00583a3074e062c0a38096819711cc0c7404380861c5429880ca824303c47e8411d869a03dc1bf80ee81fb0efca0640ed8b765ef2075c00b003e0bac09440e9813618a40fa85ae8197080422f40c384ae53bc9b0405d80ba04cc3cb40738602564a02dc53915fd015e3be82f705aa595a029c2cf080e06e4a5785671845012e28b8515011100b600f82d1005a0adcc5a402d8602400c2978f9c804f002c06b4023803e04a4005c4870016009c370802301aa1dec12e4023800e605400586e50dae1b6436a87730ed61d8c3128023045e0b4c151402780161aa40138123023a1b5c24b850f0db24c1c06a81630186121c1e289af0726012c01686e132de2ed2025c027023a048c0a480d502c6034c005877303a2030c00f80fd29060c6ca6e8415132a0b8402d8fed237a446403998c8804f002c3548773000e605401380ed25760c6a013c00b0db21b5c37282a30047138c00f83a101e200040d0828e80170744005804b1336001c02b8023003e1134c1480e90096009cbb4977d04b6072400598150186121c029850f01020a7406891da80a7074427185db0b361c140ae85a48097007c01180572ed2113412d80d10186009c00f80233052) (q (ReplayFast.packedGroup 6 0x2c67441199a16662489e405b82320214883805b0dd648248f297972129016e08c8085220e00ce84a801f1fba06740939205212a0464375920906fe383c00f8fdd006614bc788805b2401049e84a81190dd648241bf85a7090e013ccb3822e8233007c84a8fdd2396066c0004061a3ca0464904862d00c217540ce909526ca008a08cc061006e1bac8e581a32c4617543d487b30c1a18c43cc88591c72441c426855b212a049c900410fa3ca1bac0429209220e008c7a897970d360ab48eb909501ea10448ac406580ca2e7a084c3e700c6024a06fc0e12df9034e06f811680f300ac03c40cd803e09fa062c37f072502ae2bc80a0811f03c40ba89f480d70544c3280d2804b00040358135004a0314656406b80ce03340358ca901c600946568181177e020c12780f1003e34e45708fcf02121f0c3df808f0faa02ac7c090af006a07340904109819a2efc04180f100d632a4127813e811f093c3e187bf0faa02ac0e590ae80d703341278025195a04d426e879114720064c8e85a7257e019c1138229045601ac33a80d703de15d40c482ef0b8e08fc0878ed3263a023a035c135019a00946568bbf09ba64740338a390302020c0fb84910212062457082ef0b8e32d46579467112a1f540354109826a1374c8e8108818b55dc04ac575031101ae04a8c4c804b031409a92c909ce01ac0338001029e062408c82ef189a32bc65a802528fa620a0a7c135021201ae0628135019a03c4000824f2a52647423284cd00d6616c6548ebf196504fe1028cb281531f0c3df8827268602a2062c13500d626bc36b83c52af6007c062413988e6557209ac06b019a32c40788235027232a409a8cb2827332c4000813908e6638a09cccb10272302493d800131ca15e45cb86d730b606240c6955d1da60a9c18f4139829e32c40668cb331ca04fc43b9717195211cc09c414f80020334659826701c21f244948bbe824b3bf414b80e10249022e0ad819302b2022c055413f88ca04e60008cb304ce033465898e52a52320c5008bbe824b06ac0d481d4821f0784266850f095a4acc26384c512861dcc3b6867508fa097c00f8dd1075651740f78691021e4d941e28c990751043e00080f1021e03345df806b195e3024656834d0d7a34e47d381ad01c206040cb936906fe06da087c0f1086a21243ef8125005a043c0374125883203c40928ced17b230840c080e10221049642487df083203c41fc8105021e339c5e981810221043e1fc883d294a077c01280bb0c6a0aaa03cc01900f10426000834b0a1e043c092816b090254a44d783c502110496264823301e21804027410f8032019c0878c4d02c203c42879698821f16c42dd8caf196a00ac33240db838a1d22050c177031101e63c581c50e890196041814880c700ac00c8b3c80571e2c0928019005607143a5402b8dd61b8400f8125021e1b1c36680490056028406d813901e25fac151807900c6019414383ca82731bac746406580ca0c0c1c941258d8e1b3412281250e7a1d043288086826f0eec93841258e4e0e9203cc6cd00f1043e366818881e7006452a40cb8cf208ea062c6eb04fd02c6014821e815b00649c8408580320212054c3230515022e01c808a814b02c40374095848e5e62035c26301990176266825a80a34ebc8c3400783ea001c1dd83b1027d01061009886803b0d3c00e82a6807f0c9c0878040806b03c400bc0170052003c104819e801f005c0f98209005207fc02882eb0dd649e4243847d0aa20844027800f0426053c07993068047086c8f2401781e2008c0dc801703a2014423e8487009e0a4c10c40178046005c00c86eb1c1e087c175806d05021fdc42b801f006a62d41628fd30dd60064707806d05021fdc42b98b5058a37fc0f691e4806b00647ca909512ba422a00bc023002e007c10f82eb05ca07047d3905f0dd6442401a90fb007e438c6d4887321e900fe87d8fa700be1bac8848c79259d00d637581b903820744135847d090e15ec01f8ed480470bac01180350dd6442201ac2eb0032008c88386270d6a007c7d3821f20be00cc17290ed0c86005c0e0806b21c6029404a80ad21fe00d488180a902721a5423e8c1121f900d62248fa721c6017c82f80330c8609bc05d857b21f600d402e40a585d6007c0118fa70382005c17290ed043e417c03590e300be1ad40198019220e190c13780bb04d643ec01a84450152031487f80a500bb58e422f8067109e216c02e87972bea055c12582491dfa0b0c26981dc818b1364ae840a9a1f6111435a8fa7006a438c00c91070c4e190c13791030d2a02a440687eb051a207487f81a70aa6305a054d0fb1f4e215c092406b8032441c32185a707560a241528da9054e0af417f90f5070e200c47f883f104620844428809103a0b2c16490ff28ee0254acf84ef0b22440a011c017003e087c17582e503720704375802304d603140358f95015203ba062c34d015315ec01f406b9db615ec01f87ab22aa0ab47ec403f80a20a946d4973d0dbe1db4035402383820bac10f801f0dd6008a01ac0ef0d7a14dc1a64023b16a008c7e980f70d39008ec5a80230032383c05482990fee1f4403680cb033a1af40b38da9026e46ba011c0cb2115005e00f821f05d60b940e083e701e2008c0cf81d104d6025406286eb0032383c03380171fb63f747ca80f7007e) (ReplayFast.packedGroup 6 0xccca469271076a014499183e70032021c1678c4280a30f9c0318ada8083010400d8c648083388403394b318c2318c17f80070076310c9bf88a711ae4cec452882f04ae1e1437a93590e4220e4ab883f326564e9cba4833d2c22202a003c149012a3184631803b0136313412c993d1162212c0288007157a057c5c44007812a3184631803b0136313412c993d1162212c281948d000e01240208a25077e08f2003c09518c2318c01d809b189a0964c9e88b11096001c0a3948d07ce018c116815f1641026e63080071c4215e454b405180a202562d3850f00f21ab2028c14918c619c4630832b2719001e630824d18c600ec2db993d1162212c00c800701363134096930f112e140c04a8050800f001c04dc01b0392143c63085b70bca05d407881232125001e1d58c610b6e318c626809b00c61e2c01583e70dde523436c800681373134630824d18c600ec2db993d1162212c0e4809b291a15e4116409b989a06640ec94b880ff01fc0694099859e021a04ac09507d6068204bc17f015102562048225010d017e6268503108e232c01d829a806323dc02f809b00620492035d363287611cc11c84e7012e131201dc149045e133401d860b189900ee0a583330852134c266802d32ce169c0008c6518b2019c08484c92972317442481810fbe04143108c5f005f171c04a401b881e018a007c2650f2a4ca4a9d800f0bea5e840078189078600b4a9c85e3003603241f88b432c8a4ae4159401b8bc6000407883c3003200d401d806500360bdc95c82b30dd61d4a00dc2870dd662d2007c60b090e09943a3990d0f2a182cbd0801b2aee019c00085a70a1e03c41e18019075600b400781f10a7a152450b82a70dca03649b2844b001601d4200935b005e197c09d805b00ca020c035400f803e000407883c300321bac24080d904ba00d40058e3d021a1004983862908b6071c4fd884f001e0b7c61b8065188628ec7da8fd51f9a0cf40c1408f9b3e55dcbd6403b8076048c04740718cde2f32016c02d00f21804150802b00e202643c686ee80e302640388079005a121c2e482ef0f1a1dac3b983a525d61da42824099805a121c03886eb056901c61778188805f00bc01e803f037205c2016d921289a05d4caf8d0f0c16007c03380f1004a06240388001005a0264031402d81e2052401683bb0685026602783e70b4e3e5408581a32f7a53a40ed4089800619e407c952707121094a6e4085877a083a03dc08302b901c62e9812280df1bbc3648405140d01861d5805500924edc0308ccd077631fa030c3ab276e018402a804900de333c26a804f00e20984663407180de01241d593b719120ec403783ab276e3132037c04907760ed461f83bf00de013c02a804904c22b92030c05500920274030857902f901be02a8049014901860248055014a0124710807100aa013c0cc809d026e15dc04c86d701aa04e40b6405580920154000806f01062f6202ad91d09ba54e4024802500de33e47b18cda80a3018464040338be63c2a00ac37f0011004e01a80b1111100360078013085e0b7c17592ad05da005400698b5001200cc1e397bf031100ce9ef8377211640549ce907a802762d40de800f003200cc04380132696101c05a40338012004c1be800f03c6021416f91cf229a2ecc22292cf109e216401980511cba062431e980480a3002435b80850e1e1c4c136837d32de40c49a881211d0a189c32d866b0c3218e40e189fd0cc100ce00492cf10aa231431388930c2e1aea009c009010a189c956802f0026003ccb7833726a2422c7ca901531fe215442988c5117a007483d82df02ca4dd438b86170c7a190484680090fd21aea00ed8ff10a622f442c87bd109e220c31396d91f62566cadb8cb9020e54c2007d3510012015435782c705d60b7c222862d010a38f42f898ff109e216442988830f7a22f40078f95210a41ec4a582710d2e5b647d8959b2b6e32e49bb866b020e0bc2007c36b1f9a39ec07491768013007c7ef8009316a003c884865d0ea64d6c8f3808900f60674ba3959310aa0474446934d121247b42bf9202801f00248f38eaf01124d447ef996f20760034c7f80e910b2461cc5a87d30f7a0b7c0ce80a323b10036005808505da10ba004c2870916222432e9109003200cc243804f0012003c81d40098032442470788890ea63f7c044810b00120474006801d078e0f4c0284009aea62d74bcd87f7001205643d88396811b3ad403b405b869a1af422e805b10aa185cb404077872a0072030c3330331016e31492d908bd015657c81b103660232011c293028a061a008c27b0322315c1b0808c8017002c00f8fdc8017002c02d8023090247ac0308055239602c481c800b23ca008c24091eb00c201548e5805b010a441cba788590ff21bac90487bd055a456401b8c45021e03d48c281431b5256dc00896aa80ab0ae403b91068047002c02d9365220e01548e582b90045015602d80b10016479401b80550a1e116442c87f9009e016c81c80c10232472c04286eb220e48241d7833511be46148ac91d7082203d40a44119a072002c8f2803700aa143c22c88590ff2013c03b910705060ebc9048081230901de9b2805a80ab002c8f281890a56482437580772395002e02d9421090e4814cb3848708fa016c490804f0bf647ac02d8055240214442ad81190426))) (q (ReplayFast.packedGroup 6 0x25c647402d84fa02140104005899a17e410984730026001200dc6ed003609f4ab580d901f604a40998401000e05642dc984b0315009e00986c48043009c08f8020804f00b45ec802700422f5c1068bd5031e52d402f803b0065009e007802180022f5c0128251008203c4010802f0062514c42388cb01e22f5cc8e84cd09ba009a018c02500a200be0208055004300b45ec8bd7004a0004018818f0082019c01084cd0432131caa9849108e6659c0e98bd1005e2f4a010c02500020944078818f008e019c4bc897517ae514c42487df108a209442080310f0e10640108045264e02f405f804900fa03fc04588b503ca05cc0d48bd317761e5c1678dc30fde001c57083372ea60e02024c02500020944078818f17ae514c42487c700821e1c08b821d011e22d2022c02501e2011c03380410f22169ccb38bd709ba01c40224021804a000412880f1031e011c5eb80410042039c5948bcc808f00b42854031805a142c0168bd900ce010400c8017031e2f5c012800104a203c4a2988490fbe03843388791006201142d385c717a607940ca8620808b2f5c30184cd271500c60788bd7031e25e400b802500020944a29884126864e1c005864304de0b0442487df003e19c40c481230b76011403580ed02e62f4c05d803117760bdc7ca8f591b85009e0138bcc8083001c000802507760834012802d17ae063c5ec8bd5023607e46c9804f074100b6000802d00320834003801b004a01241dd8bd5015602e2019d38f002d00ae1298000802f00cc60e8c1f030a13540158067002e006c610805f0082301a019c00f002d00ae7108017803e00040788033183e00940c282551722057c04188490f8e08145c881850106009407880fd077e00ac01684191842019c60a83f909ba132409080d71832005c0c08f8102060442019cc1f005600940c28255172203c4000815f010621243e38205029a3052015cc1f01e200940c28b910056307426a80d701aa307426a803324e216d42d58c1718360004032870a80670efc000402b9842009407881850092307403384d500c600ac1f38c67182d00ae00c80630202036a013c66f2549008e00f80070046011c02582728047008c0788013004e0d9432e86c90d4a1a9c55783cd0c763bda013c02301e200640258069043e0904be386e700561b24353841b006606bc06782e30486267406580268097000c01180f10032004c17e8141009638840fd8207321a009c57080890aba03441e5404b80320bdc078807502ea020402c4047804609cc00380f1003201a410f8325035d008e9b28272801b00340034013808e121c06b80f1050e1bac00c847d090e012c230800700260bdc02e89210a8e0134cb380230425017600c82fd000e01bc3a9821300ba00b4c8e831680970a1c375818901e211f400396bb009600243a9852f0a124242037c2f708ae3ad43a9800680d752e4424883f0fbe0fe42dd86f3046207942918c50809f03c42fc806b13ba2e1cc2d848131ae013a035c06b155e5d942fc801901e2002c00f828f02de4d9436b806f135e09d487b81af2296033c31592fd015e02dc0408bf31ba209a2035c18f075617e4012833309aa49c4027806b2e7613cc3b597e101a901ae0248922807306240758001260200945eb832d0f1217e41df820b109220fc0248039099a085c67c822300d613cc6784039804a2f5c19687890bf20efc10588490f8e21143ea8083019a09640e496fd018601fc089822101ba069401c8007078a031c0aa985b0f6a27dc4f98796810f00042bb817a80df001c024802504fe01bc1dc83bb05b501be090827f080e20c44d740658dae04e2030c3bd000d017e3ec800680a30fdc003403ba9662eea003c0070076003c626403b8076318c3c381490666000402f8429000e00b4c82815f0a1500ee2148007005a017c0498007005a319402f80671086235c424883f0fbe318c3c38149066600ec4c7899300a2018462f86f30b6609e40f2988326561a54506938b0cd6234a028cc63000e00040c4805118b213242ba8c5c80c3318c00385c71472014462c405f800e053400380550f06001c0a4991d099a3164071805115b25bf45eb405188522b84b3a81488083100406c40078292001c0438041189a318c630801900c601240bb83e72d2e5232003c041189a31846318007327e3192003c00700820244630825718c600ec00c80650016014402f806f29b21c6c0308ada80df318c0208c4d18c2095c01d832880cb001c0208c4d18c2318c3c28b2d16920c1404982ba80bf318c02f80419c42318c028867101e231843c2803b00825182028c00717e901066318c61115a01449bf40078082001c2d38051276e103402481bb06ad01462d388792d2e1bf405640078082169c03c804106ae010443c8c4d000e318c199804118c2095c3c2803b15c2140c42287d500a2645c3498221017600042d38c610aee06940a9973106b23172028c0650001001e020800700a22d0402486ac80a3001c6318c61003264fc2d68c77014231c2020c01918c2318c0208c4d291a0f9c9bf88b11096014404c8c4d18c628940af823c8083010404387930db24cb41e1822b00dd021e0038c5a80a3318463180511d1a3134a4683e700c501466308c6326fe22c442583ab0a06006c6264041986e3184631937f1162212c01d8041189a) (q (ReplayFast.packedGroup 5 0x1c9b28026800f00049b286eb002600640038029040e06bc01e80f102d2002c01c801d222a07bc00486911d85001e0008003000e0f9c9b281530dd60eac009801901e2005c012803b001600e4017801d0cd2076c0cb97570a562114420884f10022094097802d0d2e3b0c38687130e1e002420a80a7078e008401a838d068a04c409e81790a7a005200bc6e5036a0ecc1008414800303c400680f1000e1bac009801912a6010c019802f002200ac0ce8855111a160402283950002005c0f78c9915fd01163758013260e06f2008c039003a00cc0188873005d0016010801105fe0012000c2ff0001002600494148087002416840418012115200bc9f1002d00fe9a78016807700246fa4039801243ea01ac009057900ce004905e8063002487a402f80123e9a016c0090701007600491088037002487140158012440a008c07b1639002600c802301e20084004827b000e005437580b10022006c17b8169073200740798437080202cc1878162803b0e64058827b0dca00740f382a4803b0bdc188830f06f606d420b401b8012007c13d812a802b1bac004801f04f61d4c15b8f968013004c01186eb0046001c004827b0042005400f827b013e222415b8120802b050c14886c280130074004801b2a5600541018052803b008c00d801904f600d402b401b8012006413d80230dd6254c1ca801f01e2002c00a8203040e008460191151cce0d3438a805a802b01d4004c0090dd6008a004c009006a00b2004c27b003e00fc0168007005e01cc00482b7003600c2004c00700320cdc00f827b0016005400480f7202a0074077907b07a601da018c01f04f603dc154829f03f900be003827b01e237fa016c02d003e09ec039869b057e0adc32e402d800e09ec15880c5333500ae0368dff316a1172013c0b1067d006e00c808c8003000400380230042006c14486eb01e200640058013001a629400f86bd002e00140cb845b109e11141a6828d04da15e402d865b16690036375801326ca003200dc01b01e20094015800500460eacc4e88451002008400c82bd04f61e144b9800b002e19c442093430612190c18680e5285e004c375802722b64b946079797075e010c8a89073205207ac8ab4027899a009a00dc017004a00143388115004100160008005010e006c00280f1002e00ac0108083006203341e1802d005d00c603080208037001400d8001005b17e42bb81e8803700940028017004200043c480df010d00160788017005600840008005003600943c483bf24e210d42d38579109200e43e38079042a03ec09681328037001400080f1002e00ac010827d005a008c00d802f842a) (ReplayFast.packedGroup 2 0x23003e00043758013003203640078b4f0dca03c47108401086e0084006802f001600e400e8953006e111429597570312213c003800316ae5b4c0a0816302e200c413a860f028a09c434b801b00823b0c01f8005051a4ed2003c25d26960042000c01f0002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38294 : (runProg 6 (evenMask 217) (s38294,get4 s38294 0) p38294).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1.H3 := by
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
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
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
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
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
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
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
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
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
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
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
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
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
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
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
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
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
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
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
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
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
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
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2148 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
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
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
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
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3943 := (m.poolC true [38] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4085 := (m.poolC true [11, 37] [16] 0 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4217 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [19, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4385 := (m.poolC true [25, 37] [16] 0 0 (by decide))
  have Z4386 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4387 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4637 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4639 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5902 := (m.poolC false [24] [30, 46] 0 1 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5973 := (m.poolC false [3, 23] [30] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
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
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6125 := (m.poolC false [9, 29] [30] 0 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6177 := (m.poolC false [17, 23] [30] 0 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6185 := (m.poolC false [17, 27] [30] 0 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6296 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6327 := (m.poolC false [20, 40] [46] 0 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6349 := (m.poolC false [23, 24] [30] 0 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6357 := (m.poolC false [23, 29] [30] 0 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6359 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6360 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6373 := (m.poolC false [23, 39] [30] 0 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6393 := (m.poolC false [23, 53] [30] 0 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6397 := (m.poolC false [23, 57] [30] 0 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [18, 23, 40] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [20, 36, 45] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [23, 24, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [23, 24, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  intro h38 h44 h76 h86 h88 h90 h100 h102 h108 h116 h124
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u36 := (R u100 Z1818 100)
  have u49 := Z2507
  have u113 := Z2508
  have u52 := (R u116 Z2647 116)
  have u115 := (R u124 (R u116 (R u100 Z2681 100) 116) 124)
  have u114 := (R u124 (R u116 (R u100 Z2687 100) 116) 124)
  have u120 := (R u124 (R u116 (R u100 Z2690 100) 116) 124)
  have u84 := (R u124 (R u116 (R u100 Z2693 100) 116) 124)
  have u60 := (R u124 Z3071 124)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s38294 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3510,Z6846,(R u1 Z3 1)⟩,⟨Z712,Z4660,(R Z7555 u88 88),Z712⟩,⟨(R u86 Z1528 86),(R (R Z5434 u38 38) u102 102),(R u86 Z1528 86),(R u86 Z1528 86)⟩,⟨Z2495,Z6188,Z2495,Z2495⟩⟩,⟨⟨Z152,Z3699,Z7080,Z152⟩,⟨(R Z887 u22 22),(R (R Z4875 u38 38) u102 102),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨(R u116 (R u100 Z1850 100) 116),(R (R Z5585 u90 90) u120 120),(R u116 (R u100 Z1850 100) 116),(R u116 (R u100 Z1850 100) 116)⟩,⟨Z2874,(R Z6354 u88 88),Z2874,Z2874⟩⟩,⟨⟨Z356,(R Z3982 u84 84),(R Z7208 u88 88),Z356⟩,⟨Z1130,(R (R (R Z5023 u38 38) u76 76) u102 102),Z1130,Z1130⟩,⟨Z2125,Z5822,Z2125,Z2125⟩,⟨(R u127 Z3162 127),Z6518,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u15 Z519 15),(R (R Z4242 u84 84) u120 120),(R Z7404 u88 88),(R u15 Z519 15)⟩,⟨Z1309,Z5183,Z1309,Z1309⟩,⟨(R (R u44 (R Z2268 u36 36) 44) u60 60),Z6054,(R (R u44 (R Z2268 u36 36) 44) u60 60),(R (R u44 (R Z2268 u36 36) 44) u60 60)⟩,⟨(R u63 Z3267 63),(R Z6717 u88 88),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3557,Z6905,(R u65 Z27 65)⟩,⟨(R u15 Z735 15),(R (R Z4748 u76 76) u120 120),Z7595,(R u15 Z735 15)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R Z5480 u38 38) u102 102),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2537 113),Z6220,(R u113 Z2537 113),(R u113 Z2537 113)⟩⟩,⟨⟨(R u1 Z207 1),Z3749,Z7100,(R u1 Z207 1)⟩,⟨(R Z964 u84 84),(R (R Z4918 u76 76) u120 120),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1917,(R (R Z5676 u38 38) u102 102),Z1917,Z1917⟩,⟨(R u113 Z2940 113),(R Z6380 u88 88),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z392,(R Z4052 u76 76),Z7234,Z392⟩,⟨Z1187,(R (R Z5059 u84 84) u90 90),Z1187,Z1187⟩,⟨Z2145,Z5890,Z2145,Z2145⟩,⟨Z3201,Z6547,Z3201,Z3201⟩⟩,⟨⟨(R u44 Z583 44),(R Z4420 u90 90),Z7466,(R u44 Z583 44)⟩,⟨Z1388,(R (R Z5227 u84 84) u90 90),Z1388,Z1388⟩,⟨Z2344,Z6102,Z2344,Z2344⟩,⟨Z3324,Z6746,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3614,Z6969,(R u1 Z44 1)⟩,⟨(R u79 Z755 79),(R (R Z4804 u38 38) u102 102),Z7677,(R u79 Z755 79)⟩,⟨(R Z1656 u88 88),(R Z5521 u90 90),(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u49 Z2706 49),Z6256,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R Z268 u22 22),Z3816,Z7126,(R Z268 u22 22)⟩,⟨Z1023,(R Z4955 u76 76),Z1023,Z1023⟩,⟨Z2019,Z5737,Z2019,Z2019⟩,⟨(R Z2989 u60 60),Z6411,(R Z2989 u60 60),(R Z2989 u60 60)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4108 u76 76),Z7277,(R u65 Z437 65)⟩,⟨Z1259,(R Z5108 u90 90),Z1259,Z1259⟩,⟨Z2171,Z5980,Z2171,Z2171⟩,⟨Z3222,Z6580,Z3222,Z3222⟩⟩,⟨⟨(R u79 Z658 79),Z4482,(R Z7503 u88 88),(R u79 Z658 79)⟩,⟨(R Z1417 u60 60),(R Z5260 u84 84),(R Z1417 u60 60),(R Z1417 u60 60)⟩,⟨Z2371,Z6127,Z2371,Z2371⟩,⟨Z3393,Z6777,Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3647,Z7040,(R u1 Z92 1)⟩,⟨(R u79 Z792 79),(R (R Z4829 u38 38) u102 102),Z7764,(R u79 Z792 79)⟩,⟨(R u100 Z1753 100),(R (R (R Z5555 u38 38) u90 90) u102 102),(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R (R Z2776 u22 22) u38 38),Z6308,(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩⟩,⟨⟨(R u15 Z308 15),Z3866,Z7172,(R u15 Z308 15)⟩,⟨(R u86 Z1108 86),(R Z4984 u76 76),(R u86 Z1108 86),(R u86 Z1108 86)⟩,⟨Z2065,(R (R Z5798 u38 38) u102 102),Z2065,Z2065⟩,⟨(R u124 (R u116 Z3099 116) 124),Z6464,(R u124 (R u116 Z3099 116) 124),(R u124 (R u116 Z3099 116) 124)⟩⟩,⟨⟨Z478,Z4170,Z7332,Z478⟩,⟨Z1293,Z5144,Z1293,Z1293⟩,⟨(R u44 Z2198 44),Z6023,(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨(R u127 Z3248 127),Z6640,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z691,(R (R Z4604 u38 38) u102 102),(R Z7525 u88 88),Z691⟩,⟨Z1496,(R Z5294 u84 84),Z1496,Z1496⟩,⟨(R Z2398 u102 102),Z6156,(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨Z3458,Z6806,Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3521,Z6867,(R u1 Z8 1)⟩,⟨Z717,Z4694,(R Z7566 u88 88),Z717⟩,⟨(R u86 Z1535 86),(R (R Z5455 u38 38) u102 102),(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨Z2504,Z6195,Z2504,Z2504⟩⟩,⟨⟨(R Z164 u36 36),Z3725,(R Z7084 u88 88),(R Z164 u36 36)⟩,⟨Z917,(R Z4891 u120 120),Z917,Z917⟩,⟨(R u100 Z1857 100),Z5607,(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨(R Z2882 u52 52),(R Z6359 u88 88),(R Z2882 u52 52),(R Z2882 u52 52)⟩⟩,⟨⟨Z365,Z4006,(R Z7214 u88 88),Z365⟩,⟨Z1151,(R (R (R Z5028 u38 38) u76 76) u102 102),Z1151,Z1151⟩,⟨Z2133,Z5828,Z2133,Z2133⟩,⟨(R u127 Z3166 127),Z6530,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4372 u90 90),Z7412,(R u79 Z551 79)⟩,⟨Z1343,(R (R Z5208 u84 84) u90 90),Z1343,Z1343⟩,⟨Z2304,Z6062,Z2304,Z2304⟩,⟨(R u63 Z3274 63),Z6721,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3578,(R Z6918 u88 88),(R u65 Z31 65)⟩,⟨(R u79 Z743 79),Z4761,Z7616,(R u79 Z743 79)⟩,⟨Z1606,(R Z5491 u120 120),Z1606,Z1606⟩,⟨(R u49 Z2547 49),Z6230,(R u49 Z2547 49),(R u49 Z2547 49)⟩⟩,⟨⟨(R u65 Z225 65),Z3760,Z7107,(R u65 Z225 65)⟩,⟨Z971,(R (R Z4924 u76 76) u84 84),Z971,Z971⟩,⟨(R Z1922 u102 102),(R (R Z5717 u38 38) u102 102),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u113 Z2952 113),(R Z6393 u88 88),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R Z402 u88 88),(R Z4072 u76 76),Z7241,(R Z402 u88 88)⟩,⟨Z1191,(R (R Z5070 u84 84) u120 120),Z1191,Z1191⟩,⟨(R u44 Z2149 44),Z5955,(R u44 Z2149 44),(R u44 Z2149 44)⟩,⟨Z3210,Z6556,Z3210,Z3210⟩⟩,⟨⟨(R u15 Z619 15),(R (R Z4436 u38 38) u102 102),Z7488,(R u15 Z619 15)⟩,⟨Z1393,(R (R (R Z5232 u84 84) u90 90) u120 120),Z1393,Z1393⟩,⟨Z2349,Z6110,Z2349,Z2349⟩,⟨Z3351,Z6751,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3618,Z6985,(R u65 Z64 65)⟩,⟨(R u15 Z760 15),Z4809,Z7693,(R u15 Z760 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5529 u90 90) u120 120),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2731 113),Z6272,(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),Z3827,Z7133,(R (R Z273 u22 22) u38 38)⟩,⟨(R Z1045 u22 22),(R (R Z4966 u76 76) u90 90),(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨Z2028,Z5743,Z2028,Z2028⟩,⟨(R u124 Z2994 124),Z6423,(R u124 Z2994 124),(R u124 Z2994 124)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4122 u84 84),(R Z7307 u88 88),(R u65 Z447 65)⟩,⟨Z1274,(R Z5114 u90 90),Z1274,Z1274⟩,⟨Z2181,Z5990,Z2181,Z2181⟩,⟨Z3226,Z6599,Z3226,Z3226⟩⟩,⟨⟨Z671,(R (R Z4518 u38 38) u102 102),(R Z7508 u88 88),Z671⟩,⟨Z1452,(R (R Z5265 u84 84) u120 120),Z1452,Z1452⟩,⟨Z2377,Z6132,Z2377,Z2377⟩,⟨Z3399,Z6791,Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3663,Z7044,(R u65 Z116 65)⟩,⟨Z811,(R (R Z4850 u38 38) u102 102),Z7819,Z811⟩,⟨(R Z1786 u36 36),(R Z5560 u90 90),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨Z2806,Z6320,Z2806,Z2806⟩⟩,⟨⟨(R u79 Z328 79),Z3875,Z7181,(R u79 Z328 79)⟩,⟨(R u86 Z1112 86),(R Z4991 u76 76),(R u86 Z1112 86),(R u86 Z1112 86)⟩,⟨Z2104,(R (R Z5803 u38 38) u102 102),Z2104,Z2104⟩,⟨(R u124 Z3110 124),Z6486,(R u124 Z3110 124),(R u124 Z3110 124)⟩⟩,⟨⟨Z484,Z4188,Z7351,Z484⟩,⟨Z1297,(R (R Z5158 u38 38) u102 102),Z1297,Z1297⟩,⟨(R Z2236 u108 108),Z6031,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u127 Z3252 127),Z6667,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z696,(R (R (R Z4612 u38 38) u102 102) u120 120),(R Z7532 u88 88),Z696⟩,⟨Z1501,(R Z5302 u84 84),Z1501,Z1501⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6166,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3464,Z6816,Z3464,Z3464⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3536,Z6883,(R u65 Z19 65)⟩,⟨Z721,(R (R Z4734 u76 76) u84 84),Z7574,Z721⟩,⟨Z1542,(R Z5461 u120 120),Z1542,Z1542⟩,⟨(R u49 Z2511 49),Z6204,(R u49 Z2511 49),(R u49 Z2511 49)⟩⟩,⟨⟨(R u100 Z180 100),Z3733,(R Z7089 u88 88),(R u100 Z180 100)⟩,⟨Z934,Z4900,Z934,Z934⟩,⟨Z1871,(R (R Z5624 u38 38) u102 102),Z1871,Z1871⟩,⟨Z2912,(R Z6364 u88 88),Z2912,Z2912⟩⟩,⟨⟨Z374,Z4022,Z7218,Z374⟩,⟨Z1168,(R Z5032 u76 76),Z1168,Z1168⟩,⟨(R u44 Z2137 44),(R Z5847 u120 120),(R u44 Z2137 44),(R u44 Z2137 44)⟩,⟨Z3185,Z6536,Z3185,Z3185⟩⟩,⟨⟨(R Z562 u76 76),(R (R (R Z4386 u38 38) u90 90) u102 102),Z7436,(R Z562 u76 76)⟩,⟨Z1364,(R (R (R Z5213 u38 38) u84 84) u102 102),Z1364,Z1364⟩,⟨Z2326,Z6079,Z2326,Z2326⟩,⟨(R u127 (R u124 Z3296 124) 127),Z6731,(R u127 (R u124 Z3296 124) 127),(R u127 (R u124 Z3296 124) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3591,(R Z6948 u88 88),(R u1 Z36 1)⟩,⟨(R u79 Z747 79),(R (R Z4770 u84 84) u90 90),Z7632,(R u79 Z747 79)⟩,⟨Z1629,(R Z5507 u120 120),Z1629,Z1629⟩,⟨(R u49 Z2551 49),(R Z6238 u88 88),(R u49 Z2551 49),(R u49 Z2551 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3764,Z7116,(R u65 Z233 65)⟩,⟨Z976,(R (R Z4929 u76 76) u84 84),Z976,Z976⟩,⟨Z2001,(R (R Z5721 u38 38) u102 102),Z2001,Z2001⟩,⟨(R u113 Z2958 113),(R Z6398 u88 88),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z406,(R (R (R Z4086 u38 38) u76 76) u102 102),Z7250,Z406⟩,⟨Z1201,Z5091,Z1201,Z1201⟩,⟨Z2153,Z5962,Z2153,Z2153⟩,⟨Z3214,Z6566,Z3214,Z3214⟩⟩,⟨⟨(R u15 Z632 15),Z4448,(R Z7492 u88 88),(R u15 Z632 15)⟩,⟨Z1397,(R Z5239 u84 84),Z1397,Z1397⟩,⟨Z2355,(R Z6116 u88 88),Z2355,Z2355⟩,⟨Z3357,Z6760,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3633,Z6999,(R u65 Z68 65)⟩,⟨(R u15 Z764 15),(R Z4815 u90 90),Z7729,(R u15 Z764 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5536 u90 90),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2739 113),Z6292,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨Z284,Z3832,Z7151,Z284⟩,⟨(R u86 Z1052 86),(R (R Z4971 u76 76) u90 90),(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨Z2039,(R (R Z5789 u38 38) u102 102),Z2039,Z2039⟩,⟨Z3018,Z6444,Z3018,Z3018⟩⟩,⟨⟨Z455,Z4140,(R Z7312 u88 88),Z455⟩,⟨(R Z1283 u90 90),(R (R Z5129 u38 38) u102 102),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨(R Z2185 u108 108),Z5996,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u63 Z3232 63),Z6608,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z680,Z4538,(R Z7514 u88 88),Z680⟩,⟨Z1471,(R (R (R Z5279 u38 38) u84 84) u102 102),Z1471,Z1471⟩,⟨Z2384,Z6140,Z2384,Z2384⟩,⟨Z3418,(R Z6795 u88 88),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3680,Z7052,(R u65 Z127 65)⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z4856 u120 120),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1791,(R Z5567 u90 90),Z1791,Z1791⟩,⟨(R u63 Z2815 63),Z6336,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u79 Z340 79),Z3881,Z7194,(R u79 Z340 79)⟩,⟨(R u86 Z1122 86),(R Z5004 u76 76),(R u86 Z1122 86),(R u86 Z1122 86)⟩,⟨Z2109,(R (R (R Z5808 u38 38) u102 102) u120 120),Z2109,Z2109⟩,⟨Z3124,Z6494,Z3124,Z3124⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),(R Z4206 u84 84),Z7381,(R (R Z506 u76 76) u90 90)⟩,⟨Z1301,(R (R (R Z5162 u38 38) u102 102) u120 120),Z1301,Z1301⟩,⟨Z2241,Z6036,Z2241,Z2241⟩,⟨(R u127 Z3256 127),Z6695,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z704,Z4634,(R Z7542 u88 88),Z704⟩,⟨Z1507,(R Z5419 u90 90),Z1507,Z1507⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6174,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3489,Z6822,Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3546,Z6894,(R u65 Z23 65)⟩,⟨(R u15 Z728 15),(R Z4740 u76 76),Z7581,(R u15 Z728 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z5475 u38 38) u102 102),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2524 49),Z6210,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u1 Z199 1),Z3742,Z7095,(R u1 Z199 1)⟩,⟨Z939,(R Z4909 u76 76),Z939,Z939⟩,⟨(R Z1896 u38 38),Z5659,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u49 Z2926 49),(R Z6373 u88 88),(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨Z379,Z4034,Z7227,Z379⟩,⟨(R Z1177 u88 88),(R (R Z5044 u76 76) u120 120),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2141,(R Z5857 u120 120),Z2141,Z2141⟩,⟨Z3196,Z6542,Z3196,Z3196⟩⟩,⟨⟨Z577,(R Z4402 u90 90),Z7453,Z577⟩,⟨Z1375,(R (R Z5222 u84 84) u90 90),Z1375,Z1375⟩,⟨Z2338,Z6095,Z2338,Z2338⟩,⟨Z3318,Z6736,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3596,(R Z6957 u88 88),(R u1 Z40 1)⟩,⟨(R u79 Z751 79),(R (R Z4781 u84 84) u120 120),Z7645,(R u79 Z751 79)⟩,⟨Z1645,(R Z5514 u90 90),Z1645,Z1645⟩,⟨(R u49 Z2609 49),Z6246,(R u49 Z2609 49),(R u49 Z2609 49)⟩⟩,⟨⟨Z244,Z3810,Z7120,Z244⟩,⟨Z984,(R (R (R Z4934 u76 76) u84 84) u120 120),Z984,Z984⟩,⟨Z2006,Z5731,Z2006,Z2006⟩,⟨Z2984,Z6404,Z2984,Z2984⟩⟩,⟨⟨(R u1 Z415 1),(R Z4096 u76 76),Z7256,(R u1 Z415 1)⟩,⟨Z1236,(R Z5102 u90 90),Z1236,Z1236⟩,⟨Z2167,(R Z5973 u88 88),Z2167,Z2167⟩,⟨Z3218,Z6572,Z3218,Z3218⟩⟩,⟨⟨(R u79 Z647 79),Z4468,(R Z7499 u88 88),(R u79 Z647 79)⟩,⟨Z1405,(R Z5247 u84 84),Z1405,Z1405⟩,⟨Z2364,Z6123,Z2364,Z2364⟩,⟨Z3375,Z6767,Z3375,Z3375⟩⟩⟩,⟨⟨⟨Z87,Z3641,Z7033,Z87⟩,⟨(R u15 Z768 15),(R Z4822 u90 90),Z7753,(R u15 Z768 15)⟩,⟨(R (R Z1734 u36 36) u38 38),(R (R (R Z5551 u38 38) u90 90) u102 102),(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨Z2753,Z6300,Z2753,Z2753⟩⟩,⟨⟨(R Z295 u102 102),Z3848,Z7161,(R Z295 u102 102)⟩,⟨(R u86 Z1059 86),(R (R (R Z4976 u76 76) u90 90) u120 120),(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨(R (R Z2052 u36 36) u38 38),(R (R (R Z5793 u38 38) u102 102) u120 120),(R (R Z2052 u36 36) u38 38),(R (R Z2052 u36 36) u38 38)⟩,⟨(R u127 (R u124 Z3051 124) 127),Z6452,(R u127 (R u124 Z3051 124) 127),(R u127 (R u124 Z3051 124) 127)⟩⟩,⟨⟨Z471,(R (R Z4156 u38 38) u102 102),(R Z7318 u88 88),Z471⟩,⟨Z1289,(R (R Z5139 u38 38) u102 102),Z1289,Z1289⟩,⟨Z2189,Z6007,Z2189,Z2189⟩,⟨(R u63 Z3239 63),Z6628,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨Z686,(R (R Z4594 u38 38) u102 102),(R Z7521 u88 88),Z686⟩,⟨Z1482,(R (R (R Z5284 u38 38) u84 84) u102 102),Z1482,Z1482⟩,⟨Z2393,Z6147,Z2393,Z2393⟩,⟨Z3452,(R Z6800 u88 88),Z3452,Z3452⟩⟩⟩,⟨⟨⟨Z139,Z3690,Z7067,Z139⟩,⟨(R u113 (R u65 Z857 65) 113),(R (R Z4870 u38 38) u102 102),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R Z1817 u115 115),(R Z5573 u90 90),(R Z1817 u115 115),(R Z1817 u115 115)⟩,⟨(R u127 Z2852 127),Z6348,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u79 Z346 79),Z3943,(R Z7204 u88 88),(R u79 Z346 79)⟩,⟨(R (R u86 Z1126 86) u88 88),(R (R Z5009 u76 76) u120 120),(R (R u86 Z1126 86) u88 88),(R (R u86 Z1126 86) u88 88)⟩,⟨Z2115,(R (R (R Z5815 u38 38) u102 102) u120 120),Z2115,Z2115⟩,⟨(R u127 Z3151 127),Z6504,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R Z510 u90 90),(R (R (R Z4219 u38 38) u84 84) u102 102),(R Z7399 u88 88),(R Z510 u90 90)⟩,⟨Z1305,Z5174,Z1305,Z1305⟩,⟨(R u44 Z2255 44),(R Z6047 u88 88),(R u44 Z2255 44),(R u44 Z2255 44)⟩,⟨(R u127 Z3260 127),Z6711,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z708,Z4646,(R Z7548 u88 88),Z708⟩,⟨Z1516,(R Z5427 u90 90),Z1516,Z1516⟩,⟨Z2454,Z6182,Z2454,Z2454⟩,⟨Z3496,Z6835,Z3496,Z3496⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3514,Z6847,(R u1 Z4 1)⟩,⟨Z714,Z4678,(R Z7556 u88 88),Z714⟩,⟨Z1529,Z5436,Z1529,Z1529⟩,⟨(R Z2501 u108 108),Z6190,(R Z2501 u108 108),(R Z2501 u108 108)⟩⟩,⟨⟨Z158,Z3703,Z7081,Z158⟩,⟨Z888,Z4883,Z888,Z888⟩,⟨(R u100 Z1851 100),(R (R Z5599 u38 38) u102 102),(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨Z2875,(R Z6356 u88 88),Z2875,Z2875⟩⟩,⟨⟨Z357,(R Z3994 u90 90),(R Z7209 u88 88),Z357⟩,⟨Z1132,(R (R (R Z5024 u38 38) u76 76) u102 102),Z1132,Z1132⟩,⟨Z2128,Z5823,Z2128,Z2128⟩,⟨(R u127 Z3163 127),Z6519,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u15 Z530 15),(R Z4250 u84 84),(R Z7407 u88 88),(R u15 Z530 15)⟩,⟨Z1313,Z5186,Z1313,Z1313⟩,⟨Z2295,Z6056,Z2295,Z2295⟩,⟨(R u63 Z3268 63),Z6718,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3560,Z6906,(R u65 Z28 65)⟩,⟨(R u15 Z739 15),(R Z4754 u90 90),Z7596,(R u15 Z739 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5487,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2538 113),Z6226,(R u113 Z2538 113),(R u113 Z2538 113)⟩⟩,⟨⟨(R u1 Z211 1),Z3756,Z7101,(R u1 Z211 1)⟩,⟨(R (R Z965 u84 84) u115 115),(R Z4920 u76 76),(R (R Z965 u84 84) u115 115),(R (R Z965 u84 84) u115 115)⟩,⟨(R Z1918 u102 102),(R (R (R Z5677 u38 38) u102 102) u120 120),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u113 Z2943 113),(R Z6386 u88 88),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z394,(R (R Z4054 u76 76) u84 84),Z7236,Z394⟩,⟨Z1188,(R Z5062 u84 84),Z1188,Z1188⟩,⟨Z2146,Z5902,Z2146,Z2146⟩,⟨Z3202,Z6548,Z3202,Z3202⟩⟩,⟨⟨(R u44 Z585 44),Z4424,Z7467,(R u44 Z585 44)⟩,⟨Z1389,(R (R Z5228 u84 84) u90 90),Z1389,Z1389⟩,⟨Z2345,Z6104,Z2345,Z2345⟩,⟨Z3325,Z6747,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3615,Z6970,(R u1 Z45 1)⟩,⟨(R u79 Z757 79),Z4805,Z7684,(R u79 Z757 79)⟩,⟨(R Z1657 u88 88),(R (R (R Z5523 u38 38) u90 90) u102 102),(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u49 Z2707 49),Z6260,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),Z3817,Z7127,(R (R Z270 u22 22) u38 38)⟩,⟨Z1037,(R (R (R Z4957 u38 38) u76 76) u102 102),Z1037,Z1037⟩,⟨Z2024,Z5739,Z2024,Z2024⟩,⟨Z2990,Z6412,Z2990,Z2990⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4110 u76 76) u120 120),Z7289,(R u65 Z440 65)⟩,⟨Z1260,(R Z5109 u90 90),Z1260,Z1260⟩,⟨Z2172,Z5982,Z2172,Z2172⟩,⟨Z3223,Z6587,Z3223,Z3223⟩⟩,⟨⟨(R u79 Z659 79),Z4498,(R Z7504 u88 88),(R u79 Z659 79)⟩,⟨(R u124 Z1427 124),(R Z5261 u84 84),(R u124 Z1427 124),(R u124 Z1427 124)⟩,⟨(R Z2373 u38 38),Z6128,(R Z2373 u38 38),(R Z2373 u38 38)⟩,⟨Z3394,Z6778,Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3649,Z7041,(R u1 Z101 1)⟩,⟨(R u79 Z793 79),(R Z4835 u120 120),Z7765,(R u79 Z793 79)⟩,⟨(R (R Z1763 u102 102) u114 114),(R (R (R (R Z5556 u38 38) u90 90) u102 102) u120 120),(R (R Z1763 u102 102) u114 114),(R (R Z1763 u102 102) u114 114)⟩,⟨(R (R Z2778 u22 22) u38 38),Z6310,(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩⟩,⟨⟨(R u15 Z309 15),Z3868,(R Z7174 u88 88),(R u15 Z309 15)⟩,⟨(R u86 Z1109 86),(R Z4985 u76 76),(R u86 Z1109 86),(R u86 Z1109 86)⟩,⟨(R u100 Z2074 100),(R (R (R Z5799 u38 38) u102 102) u120 120),(R u100 Z2074 100),(R u100 Z2074 100)⟩,⟨(R u124 Z3101 124),Z6468,(R u124 Z3101 124),(R u124 Z3101 124)⟩⟩,⟨⟨Z481,Z4174,Z7333,Z481⟩,⟨Z1294,(R Z5145 u120 120),Z1294,Z1294⟩,⟨Z2209,Z6027,Z2209,Z2209⟩,⟨(R u127 Z3249 127),Z6647,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z692,(R (R Z4606 u38 38) u102 102),(R Z7527 u88 88),Z692⟩,⟨Z1497,(R (R Z5295 u84 84) u120 120),Z1497,Z1497⟩,⟨(R Z2399 u102 102),Z6162,(R Z2399 u102 102),(R Z2399 u102 102)⟩,⟨Z3460,Z6807,Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3522,Z6868,(R u1 Z9 1)⟩,⟨Z718,(R Z4710 u120 120),Z7567,Z718⟩,⟨Z1536,Z5457,Z1536,Z1536⟩,⟨(R Z2505 u108 108),Z6196,(R Z2505 u108 108),(R Z2505 u108 108)⟩⟩,⟨⟨(R Z165 u36 36),Z3726,(R Z7085 u88 88),(R Z165 u36 36)⟩,⟨Z922,Z4893,Z922,Z922⟩,⟨(R u116 (R u100 Z1860 100) 116),(R (R Z5618 u38 38) u102 102),(R u116 (R u100 Z1860 100) 116),(R u116 (R u100 Z1860 100) 116)⟩,⟨Z2883,(R Z6360 u88 88),Z2883,Z2883⟩⟩,⟨⟨Z366,(R (R Z4014 u38 38) u102 102),Z7215,Z366⟩,⟨Z1153,(R Z5029 u76 76),Z1153,Z1153⟩,⟨Z2134,Z5839,Z2134,Z2134⟩,⟨Z3175,Z6532,Z3175,Z3175⟩⟩,⟨⟨(R u79 Z555 79),(R Z4374 u90 90),Z7421,(R u79 Z555 79)⟩,⟨Z1355,(R Z5209 u84 84),Z1355,Z1355⟩,⟨Z2316,Z6063,Z2316,Z2316⟩,⟨(R u127 (R u124 Z3291 124) 127),Z6727,(R u127 (R u124 Z3291 124) 127),(R u127 (R u124 Z3291 124) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3579,Z6930,(R u65 Z32 65)⟩,⟨(R u79 Z744 79),Z4764,Z7617,(R u79 Z744 79)⟩,⟨Z1617,Z5495,Z1617,Z1617⟩,⟨(R u49 Z2548 49),Z6231,(R u49 Z2548 49),(R u49 Z2548 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3761,Z7108,(R u65 Z226 65)⟩,⟨Z972,(R (R Z4925 u76 76) u84 84),Z972,Z972⟩,⟨Z1923,(R (R Z5718 u38 38) u102 102),Z1923,Z1923⟩,⟨(R u113 Z2953 113),(R Z6394 u88 88),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R Z403 u88 88),(R Z4076 u76 76),Z7244,(R Z403 u88 88)⟩,⟨Z1192,(R Z5072 u84 84),Z1192,Z1192⟩,⟨(R u44 Z2150 44),Z5956,(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨Z3211,Z6562,Z3211,Z3211⟩⟩,⟨⟨(R u15 Z621 15),Z4438,(R Z7489 u88 88),(R u15 Z621 15)⟩,⟨Z1394,(R (R Z5234 u84 84) u90 90),Z1394,Z1394⟩,⟨Z2351,Z6112,Z2351,Z2351⟩,⟨Z3352,Z6752,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3619,Z6990,(R u65 Z65 65)⟩,⟨(R u15 Z761 15),(R Z4810 u120 120),Z7695,(R u15 Z761 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5531 u90 90),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2732 113),Z6280,(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨Z275,Z3829,Z7135,Z275⟩,⟨(R Z1046 u22 22),(R (R Z4967 u76 76) u90 90),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2029,(R Z5747 u120 120),Z2029,Z2029⟩,⟨Z2997,Z6424,Z2997,Z2997⟩⟩,⟨⟨(R u65 Z449 65),(R Z4124 u84 84),(R Z7308 u88 88),(R u65 Z449 65)⟩,⟨Z1277,Z5116,Z1277,Z1277⟩,⟨Z2182,Z5991,Z2182,Z2182⟩,⟨Z3227,Z6600,Z3227,Z3227⟩⟩,⟨⟨Z676,(R (R Z4520 u38 38) u102 102),(R Z7510 u88 88),Z676⟩,⟨Z1464,(R Z5267 u84 84),Z1464,Z1464⟩,⟨Z2378,Z6135,Z2378,Z2378⟩,⟨Z3412,Z6792,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3665,Z7046,(R u65 Z117 65)⟩,⟨(R u49 (R u1 Z821 1) 49),Z4852,Z7822,(R u49 (R u1 Z821 1) 49)⟩,⟨(R Z1787 u36 36),(R Z5562 u90 90),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u63 Z2808 63),Z6323,(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R u79 Z331 79),Z3878,Z7184,(R u79 Z331 79)⟩,⟨(R u86 Z1119 86),(R (R (R Z4993 u38 38) u76 76) u102 102),(R u86 Z1119 86),(R u86 Z1119 86)⟩,⟨Z2105,(R (R (R Z5804 u38 38) u102 102) u120 120),Z2105,Z2105⟩,⟨(R u124 (R u116 Z3112 116) 124),Z6487,(R u124 (R u116 Z3112 116) 124),(R u124 (R u116 Z3112 116) 124)⟩⟩,⟨⟨Z485,(R Z4194 u84 84),Z7352,Z485⟩,⟨Z1298,(R (R Z5159 u38 38) u102 102),Z1298,Z1298⟩,⟨(R Z2237 u108 108),Z6032,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u127 Z3253 127),Z6668,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z697,(R (R Z4618 u38 38) u102 102),(R Z7537 u88 88),Z697⟩,⟨Z1503,(R (R Z5307 u84 84) u120 120),Z1503,Z1503⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6168,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3465,Z6817,Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3538,Z6884,(R u65 Z20 65)⟩,⟨Z722,(R Z4736 u76 76),Z7576,Z722⟩,⟨(R u86 Z1546 86),Z5463,(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨(R u49 Z2514 49),Z6206,(R u49 Z2514 49),(R u49 Z2514 49)⟩⟩,⟨⟨(R (R Z188 u76 76) u84 84),Z3735,(R Z7091 u88 88),(R (R Z188 u76 76) u84 84)⟩,⟨Z935,(R Z4902 u120 120),Z935,Z935⟩,⟨(R Z1892 u38 38),(R (R Z5654 u38 38) u102 102),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u49 Z2914 49),(R Z6366 u88 88),(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨Z376,Z4024,Z7220,Z376⟩,⟨Z1171,(R Z5038 u76 76),Z1171,Z1171⟩,⟨(R u44 Z2138 44),Z5849,(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨Z3188,Z6538,Z3188,Z3188⟩⟩,⟨⟨Z567,(R (R (R Z4387 u38 38) u90 90) u102 102),Z7443,Z567⟩,⟨Z1366,(R Z5215 u84 84),Z1366,Z1366⟩,⟨Z2328,Z6080,Z2328,Z2328⟩,⟨(R u127 (R u124 Z3297 124) 127),Z6732,(R u127 (R u124 Z3297 124) 127),(R u127 (R u124 Z3297 124) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3593,(R Z6949 u88 88),(R u1 Z37 1)⟩,⟨(R u79 Z748 79),(R Z4773 u84 84),Z7636,(R u79 Z748 79)⟩,⟨Z1630,(R Z5509 u90 90),Z1630,Z1630⟩,⟨(R u49 Z2606 49),(R Z6240 u88 88),(R u49 Z2606 49),(R u49 Z2606 49)⟩⟩,⟨⟨(R u65 Z237 65),Z3765,Z7117,(R u65 Z237 65)⟩,⟨Z978,(R (R Z4930 u76 76) u84 84),Z978,Z978⟩,⟨Z2002,(R (R (R Z5722 u38 38) u102 102) u120 120),Z2002,Z2002⟩,⟨Z2961,(R Z6399 u88 88),Z2961,Z2961⟩⟩,⟨⟨(R u1 Z408 1),(R (R (R Z4087 u38 38) u76 76) u102 102),Z7251,(R u1 Z408 1)⟩,⟨Z1202,(R (R Z5093 u38 38) u102 102),Z1202,Z1202⟩,⟨Z2154,Z5964,Z2154,Z2154⟩,⟨Z3215,Z6567,Z3215,Z3215⟩⟩,⟨⟨(R u15 Z634 15),Z4454,(R Z7493 u88 88),(R u15 Z634 15)⟩,⟨Z1399,(R Z5240 u84 84),Z1399,Z1399⟩,⟨Z2358,Z6118,Z2358,Z2358⟩,⟨Z3359,Z6763,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3635,Z7018,(R u65 Z69 65)⟩,⟨(R u15 Z765 15),(R (R (R Z4817 u38 38) u90 90) u102 102),Z7732,(R u15 Z765 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5538 u90 90),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2743 113),(R Z6294 u88 88),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u86 Z285 86),Z3842,Z7154,(R u86 Z285 86)⟩,⟨(R u86 Z1053 86),(R (R Z4972 u76 76) u90 90),(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨Z2040,(R (R Z5790 u38 38) u102 102),Z2040,Z2040⟩,⟨(R u63 Z3037 63),Z6446,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z459,Z4142,(R Z7313 u88 88),Z459⟩,⟨(R Z1285 u90 90),Z5134,(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨(R Z2186 u108 108),Z5999,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u63 Z3234 63),Z6615,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z682,(R Z4542 u120 120),(R Z7515 u88 88),Z682⟩,⟨Z1478,(R (R (R Z5280 u38 38) u84 84) u102 102),Z1478,Z1478⟩,⟨Z2386,Z6143,Z2386,Z2386⟩,⟨Z3420,(R Z6796 u88 88),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3682,(R Z7054 u88 88),(R u65 Z128 65)⟩,⟨(R u113 (R u65 Z847 65) 113),Z4858,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R u100 Z1796 100),(R Z5568 u90 90),(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u63 Z2826 63),Z6343,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u79 Z341 79),Z3882,Z7201,(R u79 Z341 79)⟩,⟨(R (R u86 Z1123 86) u88 88),(R Z5005 u76 76),(R (R u86 Z1123 86) u88 88),(R (R u86 Z1123 86) u88 88)⟩,⟨Z2110,(R (R Z5810 u38 38) u102 102),Z2110,Z2110⟩,⟨(R u63 Z3127 63),Z6495,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R Z507 u76 76),(R Z4210 u84 84),Z7382,(R Z507 u76 76)⟩,⟨Z1302,(R (R Z5164 u38 38) u102 102),Z1302,Z1302⟩,⟨(R u44 Z2243 44),Z6040,(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨(R u127 Z3257 127),Z6696,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z705,(R Z4637 u120 120),(R Z7544 u88 88),Z705⟩,⟨Z1510,(R Z5420 u90 90),Z1510,Z1510⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6176,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3491,Z6828,Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3547,Z6899,(R u65 Z24 65)⟩,⟨(R u15 Z730 15),(R (R (R Z4742 u38 38) u76 76) u102 102),Z7584,(R u15 Z730 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5476 u38 38) u102 102),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2534 113),Z6212,(R u113 Z2534 113),(R u113 Z2534 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3745,Z7096,(R u1 Z200 1)⟩,⟨Z940,(R Z4910 u76 76),Z940,Z940⟩,⟨Z1897,(R Z5660 u120 120),Z1897,Z1897⟩,⟨(R u49 Z2927 49),(R Z6374 u88 88),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨Z380,Z4036,Z7228,Z380⟩,⟨(R Z1179 u88 88),(R Z5047 u76 76),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2142,Z5859,Z2142,Z2142⟩,⟨Z3197,Z6543,Z3197,Z3197⟩⟩,⟨⟨Z579,(R Z4406 u90 90),Z7461,Z579⟩,⟨Z1376,(R (R Z5223 u84 84) u90 90),Z1376,Z1376⟩,⟨Z2339,Z6098,Z2339,Z2339⟩,⟨Z3320,Z6737,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3598,(R Z6958 u88 88),(R u1 Z41 1)⟩,⟨(R u79 Z752 79),(R Z4799 u90 90),Z7646,(R u79 Z752 79)⟩,⟨(R Z1653 u88 88),(R Z5517 u90 90),(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R u49 Z2610 49),Z6248,(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨Z247,Z3811,Z7121,Z247⟩,⟨Z987,(R (R Z4936 u76 76) u84 84),Z987,Z987⟩,⟨Z2007,Z5732,Z2007,Z2007⟩,⟨(R Z2986 u60 60),Z6406,(R Z2986 u60 60),(R Z2986 u60 60)⟩⟩,⟨⟨(R u1 Z424 1),(R Z4098 u76 76),Z7264,(R u1 Z424 1)⟩,⟨Z1247,(R Z5103 u90 90),Z1247,Z1247⟩,⟨Z2168,(R Z5974 u88 88),Z2168,Z2168⟩,⟨Z3219,Z6575,Z3219,Z3219⟩⟩,⟨⟨(R u79 Z648 79),Z4470,(R Z7500 u88 88),(R u79 Z648 79)⟩,⟨Z1406,(R (R (R Z5249 u38 38) u84 84) u102 102),Z1406,Z1406⟩,⟨Z2367,Z6124,Z2367,Z2367⟩,⟨Z3378,Z6769,Z3378,Z3378⟩⟩⟩,⟨⟨⟨Z88,Z3642,Z7036,Z88⟩,⟨(R u79 Z786 79),(R (R Z4823 u90 90) u120 120),Z7755,(R u79 Z786 79)⟩,⟨(R (R Z1735 u36 36) u38 38),(R (R (R Z5552 u38 38) u90 90) u102 102),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨Z2755,Z6302,Z2755,Z2755⟩⟩,⟨⟨Z300,Z3849,Z7162,Z300⟩,⟨Z1063,(R (R Z4978 u76 76) u90 90),Z1063,Z1063⟩,⟨(R (R Z2053 u36 36) u38 38),(R (R Z5795 u38 38) u102 102),(R (R Z2053 u36 36) u38 38),(R (R Z2053 u36 36) u38 38)⟩,⟨(R u127 Z3056 127),Z6454,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z472,Z4158,(R Z7319 u88 88),Z472⟩,⟨Z1290,Z5140,Z1290,Z1290⟩,⟨(R u44 Z2191 44),Z6008,(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨(R u63 Z3241 63),Z6631,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z688,(R (R Z4596 u38 38) u102 102),(R Z7522 u88 88),Z688⟩,⟨Z1483,(R Z5285 u84 84),Z1483,Z1483⟩,⟨(R Z2395 u102 102),Z6148,(R Z2395 u102 102),(R Z2395 u102 102)⟩,⟨Z3454,(R Z6802 u88 88),Z3454,Z3454⟩⟩⟩,⟨⟨⟨Z141,Z3691,(R Z7068 u88 88),Z141⟩,⟨Z864,(R (R Z4871 u38 38) u102 102),Z864,Z864⟩,⟨(R u100 Z1845 100),(R (R Z5574 u90 90) u120 120),(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨(R (R Z2855 u115 115) u120 120),(R Z6349 u88 88),(R (R Z2855 u115 115) u120 120),(R (R Z2855 u115 115) u120 120)⟩⟩,⟨⟨Z349,(R Z3974 u76 76),(R Z7205 u88 88),Z349⟩,⟨(R u86 Z1127 86),(R Z5011 u76 76),(R u86 Z1127 86),(R u86 Z1127 86)⟩,⟨Z2116,Z5817,Z2116,Z2116⟩,⟨(R u127 Z3152 127),Z6507,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R (R Z511 u76 76) u90 90),(R (R (R Z4220 u38 38) u84 84) u102 102),(R Z7400 u88 88),(R (R Z511 u76 76) u90 90)⟩,⟨Z1306,(R Z5175 u120 120),Z1306,Z1306⟩,⟨(R (R u44 (R Z2263 u36 36) 44) u60 60),(R Z6048 u88 88),(R (R u44 (R Z2263 u36 36) 44) u60 60),(R (R u44 (R Z2263 u36 36) 44) u60 60)⟩,⟨(R u127 Z3261 127),Z6712,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z709,Z4648,(R Z7550 u88 88),Z709⟩,⟨Z1519,(R (R Z5428 u90 90) u120 120),Z1519,Z1519⟩,⟨(R u44 Z2465 44),Z6184,(R u44 Z2465 44),(R u44 Z2465 44)⟩,⟨Z3498,Z6837,Z3498,Z3498⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3517,Z6854,(R u1 Z5 1)⟩,⟨Z715,Z4680,(R Z7562 u88 88),Z715⟩,⟨Z1530,(R Z5440 u120 120),Z1530,Z1530⟩,⟨(R Z2502 u108 108),Z6192,(R Z2502 u108 108),(R Z2502 u108 108)⟩⟩,⟨⟨Z162,Z3704,(R Z7082 u88 88),Z162⟩,⟨(R Z889 u22 22),(R Z4886 u120 120),(R Z889 u22 22),(R Z889 u22 22)⟩,⟨(R u116 (R u100 Z1854 100) 116),Z5601,(R u116 (R u100 Z1854 100) 116),(R u116 (R u100 Z1854 100) 116)⟩,⟨(R Z2880 u52 52),(R Z6357 u88 88),(R Z2880 u52 52),(R Z2880 u52 52)⟩⟩,⟨⟨Z359,Z3998,(R Z7211 u88 88),Z359⟩,⟨Z1141,(R (R (R Z5025 u38 38) u76 76) u102 102),Z1141,Z1141⟩,⟨Z2130,Z5824,Z2130,Z2130⟩,⟨(R u127 Z3164 127),Z6526,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z4334 u38 38) u102 102),(R Z7409 u88 88),(R u15 Z531 15)⟩,⟨Z1314,(R Z5187 u120 120),Z1314,Z1314⟩,⟨Z2300,Z6059,Z2300,Z2300⟩,⟨(R u63 Z3272 63),Z6719,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3566,Z6907,(R u65 Z29 65)⟩,⟨(R u15 Z741 15),Z4756,Z7603,(R u15 Z741 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5488,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R (R (R u113 Z2540 113) u114 114) u115 115),Z6227,(R (R (R u113 Z2540 113) u114 114) u115 115),(R (R (R u113 Z2540 113) u114 114) u115 115)⟩⟩,⟨⟨(R u1 Z213 1),Z3758,Z7105,(R u1 Z213 1)⟩,⟨(R (R Z966 u84 84) u115 115),(R (R Z4922 u76 76) u84 84),(R (R Z966 u84 84) u115 115),(R (R Z966 u84 84) u115 115)⟩,⟨(R Z1919 u102 102),(R (R Z5679 u38 38) u102 102),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u113 Z2946 113),(R Z6387 u88 88),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R Z400 u88 88),(R (R Z4068 u76 76) u90 90),Z7237,(R Z400 u88 88)⟩,⟨Z1189,(R (R (R Z5064 u38 38) u84 84) u102 102),Z1189,Z1189⟩,⟨(R u44 Z2147 44),Z5915,(R u44 Z2147 44),(R u44 Z2147 44)⟩,⟨Z3203,Z6554,Z3203,Z3203⟩⟩,⟨⟨Z586,Z4426,Z7470,Z586⟩,⟨Z1390,(R (R Z5229 u84 84) u90 90),Z1390,Z1390⟩,⟨Z2347,Z6106,Z2347,Z2347⟩,⟨Z3327,Z6748,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3616,Z6975,(R u65 Z62 65)⟩,⟨Z758,Z4806,Z7687,Z758⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5525 u90 90),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2719 49),Z6264,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),Z3823,Z7130,(R (R Z271 u22 22) u38 38)⟩,⟨Z1038,(R Z4962 u76 76),Z1038,Z1038⟩,⟨Z2025,(R Z5740 u120 120),Z2025,Z2025⟩,⟨(R Z2991 u60 60),Z6416,(R Z2991 u60 60),(R Z2991 u60 60)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4118 u76 76),Z7292,(R u65 Z441 65)⟩,⟨Z1261,(R Z5111 u90 90),Z1261,Z1261⟩,⟨Z2179,Z5984,Z2179,Z2179⟩,⟨Z3224,Z6588,Z3224,Z3224⟩⟩,⟨⟨(R u79 Z660 79),(R Z4502 u120 120),(R Z7505 u88 88),(R u79 Z660 79)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R Z5262 u84 84),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨(R Z2374 u38 38),Z6130,(R Z2374 u38 38),(R Z2374 u38 38)⟩,⟨Z3395,(R Z6779 u88 88),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3651,Z7042,(R u1 Z104 1)⟩,⟨(R u79 Z794 79),(R (R Z4840 u38 38) u102 102),Z7768,(R u79 Z794 79)⟩,⟨Z1765,(R (R (R Z5558 u38 38) u90 90) u102 102),Z1765,Z1765⟩,⟨(R u86 Z2788 86),Z6311,(R u86 Z2788 86),(R u86 Z2788 86)⟩⟩,⟨⟨(R u15 Z314 15),Z3873,Z7176,(R u15 Z314 15)⟩,⟨(R u86 Z1110 86),(R Z4987 u76 76),(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨(R (R Z2080 u102 102) u120 120),(R (R Z5801 u38 38) u102 102),(R (R Z2080 u102 102) u120 120),(R (R Z2080 u102 102) u120 120)⟩,⟨(R u124 (R u116 Z3106 116) 124),Z6472,(R u124 (R u116 Z3106 116) 124),(R u124 (R u116 Z3106 116) 124)⟩⟩,⟨⟨Z482,(R Z4180 u120 120),Z7336,Z482⟩,⟨Z1295,Z5147,Z1295,Z1295⟩,⟨Z2229,Z6028,Z2229,Z2229⟩,⟨(R u127 Z3250 127),Z6652,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z694,(R (R Z4608 u38 38) u102 102),(R Z7529 u88 88),Z694⟩,⟨Z1499,(R Z5297 u84 84),Z1499,Z1499⟩,⟨(R Z2400 u102 102),Z6163,(R Z2400 u102 102),(R Z2400 u102 102)⟩,⟨Z3462,Z6808,Z3462,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3524,Z6872,(R u1 Z12 1)⟩,⟨Z719,Z4718,Z7568,Z719⟩,⟨(R u86 Z1540 86),Z5458,(R u86 Z1540 86),(R u86 Z1540 86)⟩,⟨(R u49 Z2509 49),Z6199,(R u49 Z2509 49),(R u49 Z2509 49)⟩⟩,⟨⟨(R Z167 u36 36),Z3729,(R Z7087 u88 88),(R Z167 u36 36)⟩,⟨Z924,Z4894,Z924,Z924⟩,⟨(R u116 (R u100 Z1863 100) 116),(R (R Z5621 u38 38) u102 102),(R u116 (R u100 Z1863 100) 116),(R u116 (R u100 Z1863 100) 116)⟩,⟨(R Z2884 u52 52),(R Z6362 u88 88),(R Z2884 u52 52),(R Z2884 u52 52)⟩⟩,⟨⟨Z369,(R (R Z4016 u38 38) u102 102),Z7216,Z369⟩,⟨Z1154,(R Z5030 u76 76),Z1154,Z1154⟩,⟨Z2135,(R Z5840 u120 120),Z2135,Z2135⟩,⟨Z3177,Z6534,Z3177,Z3177⟩⟩,⟨⟨(R u79 Z556 79),(R Z4378 u90 90),Z7422,(R u79 Z556 79)⟩,⟨Z1356,(R Z5210 u84 84),Z1356,Z1356⟩,⟨Z2318,Z6067,Z2318,Z2318⟩,⟨(R u127 Z3293 127),Z6729,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3587,(R Z6946 u88 88),(R u65 Z34 65)⟩,⟨(R u79 Z745 79),(R Z4765 u120 120),Z7622,(R u79 Z745 79)⟩,⟨Z1627,(R Z5496 u120 120),Z1627,Z1627⟩,⟨(R u49 Z2549 49),Z6232,(R u49 Z2549 49),(R u49 Z2549 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3762,Z7111,(R u65 Z227 65)⟩,⟨Z973,(R (R Z4926 u76 76) u84 84),Z973,Z973⟩,⟨Z1977,(R (R Z5719 u38 38) u102 102),Z1977,Z1977⟩,⟨(R u113 Z2955 113),(R Z6395 u88 88),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R Z404 u88 88),(R Z4078 u76 76),Z7247,(R Z404 u88 88)⟩,⟨Z1199,(R Z5088 u90 90),Z1199,Z1199⟩,⟨(R u44 Z2151 44),Z5959,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨Z3212,Z6563,Z3212,Z3212⟩⟩,⟨⟨(R u15 Z622 15),Z4440,(R Z7490 u88 88),(R u15 Z622 15)⟩,⟨Z1395,(R Z5236 u84 84),Z1395,Z1395⟩,⟨Z2352,(R Z6114 u88 88),Z2352,Z2352⟩,⟨Z3353,Z6754,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3620,Z6991,(R u65 Z66 65)⟩,⟨(R u15 Z762 15),(R Z4813 u90 90),Z7696,(R u15 Z762 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R (R Z5533 u38 38) u90 90) u102 102),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2733 113),Z6288,(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R u86 Z276 86),Z3830,Z7136,(R u86 Z276 86)⟩,⟨(R Z1048 u22 22),(R (R Z4968 u76 76) u90 90),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2030,Z5749,Z2030,Z2030⟩,⟨(R u124 Z3003 124),Z6428,(R u124 Z3003 124),(R u124 Z3003 124)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4134 u90 90),(R Z7309 u88 88),(R u65 Z450 65)⟩,⟨Z1280,(R (R Z5118 u38 38) u102 102),Z1280,Z1280⟩,⟨(R Z2183 u108 108),Z5992,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z3228,Z6603,Z3228,Z3228⟩⟩,⟨⟨Z677,Z4522,(R Z7511 u88 88),Z677⟩,⟨Z1465,(R (R (R Z5277 u38 38) u84 84) u102 102),Z1465,Z1465⟩,⟨Z2380,Z6136,Z2380,Z2380⟩,⟨Z3413,(R Z6793 u88 88),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3666,Z7047,(R u65 Z118 65)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4853,Z7829,(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z1788 u36 36),(R (R Z5563 u90 90) u120 120),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u63 Z2811 63),Z6327,(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R u79 Z334 79),Z3879,(R Z7188 u88 88),(R u79 Z334 79)⟩,⟨(R u86 Z1120 86),(R Z5001 u76 76),(R u86 Z1120 86),(R u86 Z1120 86)⟩,⟨Z2107,(R (R Z5806 u38 38) u102 102),Z2107,Z2107⟩,⟨(R u124 (R u116 Z3115 116) 124),Z6488,(R u124 (R u116 Z3115 116) 124),(R u124 (R u116 Z3115 116) 124)⟩⟩,⟨⟨Z492,(R (R Z4198 u84 84) u90 90),Z7360,Z492⟩,⟨Z1299,(R (R Z5160 u38 38) u102 102),Z1299,Z1299⟩,⟨(R Z2238 u108 108),Z6034,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u127 Z3254 127),Z6670,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z702,(R (R Z4620 u38 38) u102 102),(R Z7538 u88 88),Z702⟩,⟨Z1504,(R Z5309 u84 84),Z1504,Z1504⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6170,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3467,Z6818,Z3467,Z3467⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3540,(R Z6887 u88 88),(R u65 Z21 65)⟩,⟨Z723,(R (R Z4737 u76 76) u90 90),Z7577,Z723⟩,⟨(R Z1549 u90 90),(R (R Z5473 u38 38) u102 102),(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨(R u49 Z2515 49),Z6207,(R u49 Z2515 49),(R u49 Z2515 49)⟩⟩,⟨⟨Z194,Z3737,(R Z7093 u88 88),Z194⟩,⟨Z937,(R (R Z4904 u76 76) u84 84),Z937,Z937⟩,⟨(R Z1893 u38 38),Z5655,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u49 Z2920 49),(R Z6370 u88 88),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z377,Z4026,Z7223,Z377⟩,⟨Z1174,(R (R Z5039 u76 76) u120 120),Z1174,Z1174⟩,⟨(R u44 Z2139 44),(R Z5851 u120 120),(R u44 Z2139 44),(R u44 Z2139 44)⟩,⟨Z3194,Z6539,Z3194,Z3194⟩⟩,⟨⟨(R u44 Z569 44),(R (R (R Z4388 u38 38) u90 90) u102 102),Z7445,(R u44 Z569 44)⟩,⟨Z1369,(R Z5218 u84 84),Z1369,Z1369⟩,⟨Z2329,Z6087,Z2329,Z2329⟩,⟨(R u127 Z3300 127),(R Z6734 u88 88),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3594,(R Z6952 u88 88),(R u1 Z38 1)⟩,⟨(R u79 Z749 79),(R (R (R Z4775 u38 38) u84 84) u102 102),Z7639,(R u79 Z749 79)⟩,⟨Z1631,(R Z5510 u90 90),Z1631,Z1631⟩,⟨(R u49 Z2607 49),Z6242,(R u49 Z2607 49),(R u49 Z2607 49)⟩⟩,⟨⟨(R u65 Z238 65),Z3773,Z7118,(R u65 Z238 65)⟩,⟨Z981,(R (R Z4931 u76 76) u84 84),Z981,Z981⟩,⟨Z2003,(R (R Z5724 u38 38) u102 102),Z2003,Z2003⟩,⟨Z2965,(R Z6400 u88 88),Z2965,Z2965⟩⟩,⟨⟨(R u1 Z411 1),(R (R (R Z4088 u38 38) u76 76) u102 102),Z7253,(R u1 Z411 1)⟩,⟨(R Z1203 u22 22),Z5094,(R Z1203 u22 22),(R Z1203 u22 22)⟩,⟨Z2155,Z5968,Z2155,Z2155⟩,⟨Z3216,Z6568,Z3216,Z3216⟩⟩,⟨⟨(R u79 Z645 79),(R Z4458 u120 120),(R Z7494 u88 88),(R u79 Z645 79)⟩,⟨Z1400,(R (R Z5244 u84 84) u120 120),Z1400,Z1400⟩,⟨Z2360,Z6120,Z2360,Z2360⟩,⟨Z3372,(R Z6765 u88 88),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3637,Z7020,(R u65 Z70 65)⟩,⟨(R u15 Z766 15),(R Z4819 u90 90),Z7746,(R u15 Z766 15)⟩,⟨Z1712,(R (R Z5539 u90 90) u120 120),Z1712,Z1712⟩,⟨(R u113 Z2744 113),(R Z6296 u88 88),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u86 Z287 86),Z3843,Z7157,(R u86 Z287 86)⟩,⟨(R u86 Z1057 86),(R (R Z4973 u76 76) u90 90),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨Z2050,(R (R Z5791 u38 38) u102 102),Z2050,Z2050⟩,⟨(R u127 (R u124 Z3045 124) 127),Z6448,(R u127 (R u124 Z3045 124) 127),(R u127 (R u124 Z3045 124) 127)⟩⟩,⟨⟨Z462,Z4146,(R Z7314 u88 88),Z462⟩,⟨(R Z1286 u90 90),(R Z5135 u120 120),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2187,Z6003,Z2187,Z2187⟩,⟨(R u63 Z3235 63),Z6616,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z683,(R (R Z4590 u38 38) u102 102),(R Z7518 u88 88),Z683⟩,⟨Z1479,(R (R (R Z5281 u38 38) u84 84) u102 102),Z1479,Z1479⟩,⟨Z2387,Z6144,Z2387,Z2387⟩,⟨Z3434,(R Z6797 u88 88),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3686,Z7057,(R u65 Z129 65)⟩,⟨(R u113 (R u65 Z853 65) 113),(R (R Z4868 u38 38) u102 102),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u100 Z1798 100),(R (R Z5569 u90 90) u120 120),(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨(R u127 Z2846 127),Z6346,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u79 Z343 79),Z3885,(R Z7202 u88 88),(R u79 Z343 79)⟩,⟨(R (R u86 Z1124 86) u88 88),(R Z5006 u76 76),(R (R u86 Z1124 86) u88 88),(R (R u86 Z1124 86) u88 88)⟩,⟨Z2112,(R (R (R Z5811 u38 38) u102 102) u120 120),Z2112,Z2112⟩,⟨(R u63 Z3128 63),Z6496,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R (R Z508 u76 76) u90 90),(R (R (R Z4217 u38 38) u84 84) u102 102),Z7397,(R (R Z508 u76 76) u90 90)⟩,⟨Z1303,Z5165,Z1303,Z1303⟩,⟨(R u44 Z2246 44),Z6042,(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨(R u127 Z3258 127),Z6700,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z706,(R Z4638 u120 120),(R Z7545 u88 88),Z706⟩,⟨Z1512,(R (R (R Z5422 u38 38) u90 90) u102 102),Z1512,Z1512⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6177 u88 88),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3493,Z6829,Z3493,Z3493⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3553,Z6900,(R u65 Z25 65)⟩,⟨(R u15 Z732 15),(R Z4744 u76 76),Z7586,(R u15 Z732 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5477 u38 38) u102 102),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2535 113),Z6218,(R u113 Z2535 113),(R u113 Z2535 113)⟩⟩,⟨⟨(R u1 Z201 1),Z3746,Z7097,(R u1 Z201 1)⟩,⟨Z941,(R (R (R Z4912 u38 38) u76 76) u102 102),Z941,Z941⟩,⟨Z1911,Z5662,Z1911,Z1911⟩,⟨(R u49 Z2930 49),(R Z6375 u88 88),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨Z383,(R Z4038 u120 120),Z7231,Z383⟩,⟨(R Z1180 u88 88),(R (R Z5051 u76 76) u120 120),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2143,(R Z5863 u120 120),Z2143,Z2143⟩,⟨Z3198,Z6544,Z3198,Z3198⟩⟩,⟨⟨(R u44 Z580 44),(R (R Z4410 u90 90) u120 120),Z7462,(R u44 Z580 44)⟩,⟨Z1381,(R (R Z5224 u84 84) u90 90),Z1381,Z1381⟩,⟨Z2342,Z6099,Z2342,Z2342⟩,⟨Z3321,Z6738,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3602,Z6959,(R u1 Z42 1)⟩,⟨(R u79 Z753 79),Z4800,Z7651,(R u79 Z753 79)⟩,⟨(R Z1654 u88 88),(R (R Z5518 u90 90) u120 120),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨Z2700,Z6252,Z2700,Z2700⟩⟩,⟨⟨Z249,Z3813,Z7122,Z249⟩,⟨(R Z992 u52 52),(R (R Z4952 u76 76) u90 90),(R Z992 u52 52),(R Z992 u52 52)⟩,⟨Z2015,Z5734,Z2015,Z2015⟩,⟨(R Z2987 u60 60),Z6408,(R Z2987 u60 60),(R Z2987 u60 60)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4100 u76 76),Z7271,(R u1 Z426 1)⟩,⟨Z1248,(R Z5104 u90 90),Z1248,Z1248⟩,⟨Z2169,(R Z5975 u88 88),Z2169,Z2169⟩,⟨Z3220,Z6576,Z3220,Z3220⟩⟩,⟨⟨(R u79 Z656 79),(R (R Z4478 u38 38) u102 102),(R Z7501 u88 88),(R u79 Z656 79)⟩,⟨Z1408,(R Z5251 u84 84),Z1408,Z1408⟩,⟨(R Z2369 u38 38),Z6125,(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨Z3380,Z6772,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3644,Z7037,(R u1 Z90 1)⟩,⟨(R u79 Z787 79),(R Z4825 u90 90),Z7757,(R u79 Z787 79)⟩,⟨(R Z1736 u36 36),(R (R (R Z5553 u38 38) u90 90) u102 102),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨Z2764,Z6304,Z2764,Z2764⟩⟩,⟨⟨(R u15 Z302 15),Z3854,Z7168,(R u15 Z302 15)⟩,⟨Z1075,(R Z4980 u76 76),Z1075,Z1075⟩,⟨(R u100 Z2061 100),(R (R Z5796 u38 38) u102 102),(R u100 Z2061 100),(R u100 Z2061 100)⟩,⟨(R u127 Z3057 127),Z6456,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z475,Z4160,Z7321,Z475⟩,⟨Z1291,Z5141,Z1291,Z1291⟩,⟨(R u44 Z2192 44),Z6015,(R u44 Z2192 44),(R u44 Z2192 44)⟩,⟨(R u63 Z3244 63),Z6632,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨Z689,(R (R Z4600 u38 38) u102 102),(R Z7523 u88 88),Z689⟩,⟨Z1494,(R Z5288 u84 84),Z1494,Z1494⟩,⟨(R Z2396 u102 102),Z6154,(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨Z3455,(R Z6804 u88 88),Z3455,Z3455⟩⟩⟩,⟨⟨⟨Z146,Z3696,Z7071,Z146⟩,⟨(R Z885 u22 22),(R (R Z4872 u38 38) u102 102),(R Z885 u22 22),(R Z885 u22 22)⟩,⟨(R u116 (R u100 Z1847 100) 116),(R (R Z5581 u90 90) u120 120),(R u116 (R u100 Z1847 100) 116),(R u116 (R u100 Z1847 100) 116)⟩,⟨Z2862,(R Z6350 u88 88),Z2862,Z2862⟩⟩,⟨⟨Z353,(R Z3976 u76 76),(R Z7206 u88 88),Z353⟩,⟨(R (R u86 Z1128 86) u88 88),(R (R (R Z5021 u38 38) u76 76) u102 102),(R (R u86 Z1128 86) u88 88),(R (R u86 Z1128 86) u88 88)⟩,⟨Z2119,Z5818,Z2119,Z2119⟩,⟨(R u127 Z3153 127),Z6508,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z512,(R Z4230 u84 84),(R Z7401 u88 88),Z512⟩,⟨Z1307,Z5177,Z1307,Z1307⟩,⟨(R u44 (R Z2264 u36 36) 44),Z6050,(R u44 (R Z2264 u36 36) 44),(R u44 (R Z2264 u36 36) 44)⟩,⟨(R u127 Z3263 127),Z6713,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z710,Z4652,(R Z7551 u88 88),Z710⟩,⟨(R Z1522 u22 22),(R Z5430 u90 90),(R Z1522 u22 22),(R Z1522 u22 22)⟩,⟨Z2478,Z6185,Z2478,Z2478⟩,⟨Z3500,Z6838,Z3500,Z3500⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3519,Z6865,(R u1 Z6 1)⟩,⟨Z716,(R Z4682 u120 120),(R Z7563 u88 88),Z716⟩,⟨(R u86 Z1534 86),(R (R Z5445 u38 38) u102 102),(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨(R Z2503 u108 108),Z6194,(R Z2503 u108 108),(R Z2503 u108 108)⟩⟩,⟨⟨(R Z163 u36 36),Z3706,(R Z7083 u88 88),(R Z163 u36 36)⟩,⟨(R (R (R Z914 u84 84) u90 90) u114 114),Z4888,(R (R (R Z914 u84 84) u90 90) u114 114),(R (R (R Z914 u84 84) u90 90) u114 114)⟩,⟨(R u116 (R u100 Z1856 100) 116),(R Z5605 u120 120),(R u116 (R u100 Z1856 100) 116),(R u116 (R u100 Z1856 100) 116)⟩,⟨(R Z2881 u52 52),(R Z6358 u88 88),(R Z2881 u52 52),(R Z2881 u52 52)⟩⟩,⟨⟨Z364,Z4002,(R Z7213 u88 88),Z364⟩,⟨Z1142,(R (R (R (R Z5026 u38 38) u76 76) u102 102) u120 120),Z1142,Z1142⟩,⟨Z2131,Z5827,Z2131,Z2131⟩,⟨(R u127 Z3165 127),Z6527,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z4336 u38 38) u102 102),(R Z7410 u88 88),(R u79 Z550 79)⟩,⟨Z1341,Z5189,Z1341,Z1341⟩,⟨Z2303,Z6060,Z2303,Z2303⟩,⟨(R u63 Z3273 63),Z6720,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3575,Z6910,(R u65 Z30 65)⟩,⟨(R u79 Z742 79),(R (R Z4759 u38 38) u102 102),Z7604,(R u79 Z742 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5490,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2546 49),Z6228,(R u49 Z2546 49),(R u49 Z2546 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3759,Z7106,(R u65 Z221 65)⟩,⟨(R (R Z967 u84 84) u115 115),(R (R (R Z4923 u76 76) u84 84) u90 90),(R (R Z967 u84 84) u115 115),(R (R Z967 u84 84) u115 115)⟩,⟨(R Z1920 u102 102),Z5704,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u113 Z2947 113),(R Z6388 u88 88),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z401,(R Z4070 u76 76),Z7238,Z401⟩,⟨Z1190,(R Z5066 u84 84),Z1190,Z1190⟩,⟨(R u44 Z2148 44),Z5954,(R u44 Z2148 44),(R u44 Z2148 44)⟩,⟨Z3209,Z6555,Z3209,Z3209⟩⟩,⟨⟨Z618,(R (R Z4434 u38 38) u102 102),Z7485,Z618⟩,⟨Z1392,(R (R Z5231 u84 84) u90 90),Z1392,Z1392⟩,⟨Z2348,Z6108,Z2348,Z2348⟩,⟨Z3328,(R Z6750 u88 88),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3617,Z6981,(R u65 Z63 65)⟩,⟨(R u15 Z759 15),Z4807,Z7690,(R u15 Z759 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5528 u90 90),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2727 113),Z6270,(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),Z3826,Z7131,(R (R Z272 u22 22) u38 38)⟩,⟨(R Z1044 u22 22),(R (R Z4963 u76 76) u120 120),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨Z2027,Z5742,Z2027,Z2027⟩,⟨(R u124 Z2992 124),Z6420,(R u124 Z2992 124),(R u124 Z2992 124)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4120 u76 76),Z7305,(R u65 Z446 65)⟩,⟨Z1273,(R (R Z5112 u90 90) u120 120),Z1273,Z1273⟩,⟨Z2180,Z5988,Z2180,Z2180⟩,⟨Z3225,Z6595,Z3225,Z3225⟩⟩,⟨⟨Z669,Z4512,(R Z7506 u88 88),Z669⟩,⟨Z1447,(R Z5264 u84 84),Z1447,Z1447⟩,⟨Z2375,Z6131,Z2375,Z2375⟩,⟨Z3397,Z6785,Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3661,Z7043,(R u65 Z115 65)⟩,⟨(R Z810 u76 76),(R Z4846 u120 120),Z7799,(R Z810 u76 76)⟩,⟨Z1782,(R Z5559 u90 90),Z1782,Z1782⟩,⟨(R (R (R Z2800 u102 102) u114 114) u120 120),Z6312,(R (R (R Z2800 u102 102) u114 114) u120 120),(R (R (R Z2800 u102 102) u114 114) u120 120)⟩⟩,⟨⟨(R u15 Z320 15),Z3874,Z7178,(R u15 Z320 15)⟩,⟨(R u86 Z1111 86),(R Z4990 u76 76),(R u86 Z1111 86),(R u86 Z1111 86)⟩,⟨Z2083,(R (R Z5802 u38 38) u102 102),Z2083,Z2083⟩,⟨(R u124 (R u116 Z3108 116) 124),Z6480,(R u124 (R u116 Z3108 116) 124),(R u124 (R u116 Z3108 116) 124)⟩⟩,⟨⟨Z483,Z4186,Z7343,Z483⟩,⟨Z1296,(R (R Z5157 u38 38) u102 102),Z1296,Z1296⟩,⟨Z2230,Z6030,Z2230,Z2230⟩,⟨(R u127 Z3251 127),Z6660,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z695,(R (R (R Z4610 u38 38) u102 102) u120 120),(R Z7530 u88 88),Z695⟩,⟨Z1500,(R Z5299 u84 84),Z1500,Z1500⟩,⟨Z2401,Z6164,Z2401,Z2401⟩,⟨Z3463,Z6811,Z3463,Z3463⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3525,Z6880,(R u1 Z18 1)⟩,⟨Z720,(R Z4733 u76 76),Z7571,Z720⟩,⟨(R u86 Z1541 86),Z5460,(R u86 Z1541 86),(R u86 Z1541 86)⟩,⟨(R u49 Z2510 49),Z6200,(R u49 Z2510 49),(R u49 Z2510 49)⟩⟩,⟨⟨(R u100 Z174 100),Z3730,(R Z7088 u88 88),(R u100 Z174 100)⟩,⟨Z925,(R Z4898 u120 120),Z925,Z925⟩,⟨(R (R u100 Z1866 100) u108 108),(R (R (R Z5622 u38 38) u102 102) u120 120),(R (R u100 Z1866 100) u108 108),(R (R u100 Z1866 100) u108 108)⟩,⟨(R Z2885 u52 52),(R Z6363 u88 88),(R Z2885 u52 52),(R Z2885 u52 52)⟩⟩,⟨⟨Z372,Z4018,Z7217,Z372⟩,⟨Z1167,(R Z5031 u76 76),Z1167,Z1167⟩,⟨Z2136,Z5843,Z2136,Z2136⟩,⟨Z3182,Z6535,Z3182,Z3182⟩⟩,⟨⟨(R u79 Z557 79),(R (R (R Z4385 u38 38) u90 90) u102 102),Z7426,(R u79 Z557 79)⟩,⟨Z1361,(R Z5211 u84 84),Z1361,Z1361⟩,⟨Z2319,Z6072,Z2319,Z2319⟩,⟨(R u127 Z3294 127),Z6730,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩,⟨⟨⟨Z35,Z3589,(R Z6947 u88 88),Z35⟩,⟨(R u79 Z746 79),(R Z4769 u84 84),Z7629,(R u79 Z746 79)⟩,⟨Z1628,(R Z5503 u120 120),Z1628,Z1628⟩,⟨(R u49 Z2550 49),Z6236,(R u49 Z2550 49),(R u49 Z2550 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3763,Z7112,(R u65 Z232 65)⟩,⟨Z975,(R (R (R (R Z4928 u38 38) u76 76) u84 84) u102 102),Z975,Z975⟩,⟨Z1978,(R (R Z5720 u38 38) u102 102),Z1978,Z1978⟩,⟨(R u113 Z2956 113),(R Z6397 u88 88),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R Z405 u88 88),(R (R (R Z4085 u38 38) u76 76) u102 102),Z7249,(R Z405 u88 88)⟩,⟨Z1200,Z5090,Z1200,Z1200⟩,⟨(R u44 Z2152 44),Z5960,(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨Z3213,Z6564,Z3213,Z3213⟩⟩,⟨⟨(R u15 Z630 15),Z4446,(R Z7491 u88 88),(R u15 Z630 15)⟩,⟨Z1396,(R (R (R Z5238 u38 38) u84 84) u102 102),Z1396,Z1396⟩,⟨Z2354,(R Z6115 u88 88),Z2354,Z2354⟩,⟨Z3355,Z6757,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3632,Z6994,(R u65 Z67 65)⟩,⟨(R u15 Z763 15),(R Z4814 u90 90),Z7717,(R u15 Z763 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5535 u90 90),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2738 113),Z6290,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u86 Z281 86),Z3831,Z7144,(R u86 Z281 86)⟩,⟨(R u86 Z1051 86),(R (R (R (R Z4970 u38 38) u76 76) u90 90) u102 102),(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨Z2038,(R Z5751 u120 120),Z2038,Z2038⟩,⟨(R (R Z3016 u90 90) u114 114),Z6436,(R (R Z3016 u90 90) u114 114),(R (R Z3016 u90 90) u114 114)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4136 u90 90),(R Z7310 u88 88),(R u65 Z452 65)⟩,⟨(R Z1282 u90 90),Z5127,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R Z2184 u108 108),Z5995,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z3229,Z6607,Z3229,Z3229⟩⟩,⟨⟨Z678,Z4530,(R Z7512 u88 88),Z678⟩,⟨Z1470,(R (R (R Z5278 u38 38) u84 84) u102 102),Z1470,Z1470⟩,⟨Z2381,Z6139,Z2381,Z2381⟩,⟨Z3417,(R Z6794 u88 88),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3670,Z7049,(R u65 Z126 65)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4855,Z7839,(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z1789 u36 36),(R Z5566 u90 90),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u63 Z2814 63),Z6328,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u79 Z335 79),Z3880,Z7192,(R u79 Z335 79)⟩,⟨(R u86 Z1121 86),(R (R (R Z5003 u38 38) u76 76) u102 102),(R u86 Z1121 86),(R u86 Z1121 86)⟩,⟨Z2108,(R (R Z5807 u38 38) u102 102),Z2108,Z2108⟩,⟨(R u124 (R Z3120 u108 108) 124),Z6492,(R u124 (R Z3120 u108 108) 124),(R u124 (R Z3120 u108 108) 124)⟩⟩,⟨⟨Z503,(R Z4202 u84 84),Z7368,Z503⟩,⟨Z1300,(R (R Z5161 u38 38) u102 102),Z1300,Z1300⟩,⟨(R Z2240 u108 108),Z6035,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u127 Z3255 127),Z6672,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z703,Z4630,(R Z7539 u88 88),Z703⟩,⟨Z1506,(R Z5418 u90 90),Z1506,Z1506⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6172,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3488,Z6819,Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3542,Z6890,(R u65 Z22 65)⟩,⟨(R u15 Z726 15),(R Z4738 u76 76),Z7578,(R u15 Z726 15)⟩,⟨Z1553,(R (R Z5474 u38 38) u102 102),Z1553,Z1553⟩,⟨(R u49 Z2518 49),Z6208,(R u49 Z2518 49),(R u49 Z2518 49)⟩⟩,⟨⟨(R u1 Z195 1),Z3739,(R Z7094 u88 88),(R u1 Z195 1)⟩,⟨Z938,(R (R Z4907 u76 76) u90 90),Z938,Z938⟩,⟨(R Z1894 u38 38),Z5658,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u49 Z2921 49),(R Z6372 u88 88),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z378,Z4030,Z7226,Z378⟩,⟨(R Z1176 u88 88),(R Z5043 u76 76),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R u44 Z2140 44),Z5853,(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨Z3195,Z6540,Z3195,Z3195⟩⟩,⟨⟨(R u44 Z574 44),(R Z4390 u90 90),Z7451,(R u44 Z574 44)⟩,⟨Z1370,(R (R Z5219 u84 84) u120 120),Z1370,Z1370⟩,⟨Z2330,Z6088,Z2330,Z2330⟩,⟨Z3317,Z6735,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3595,(R Z6955 u88 88),(R u1 Z39 1)⟩,⟨(R u79 Z750 79),(R Z4777 u84 84),Z7642,(R u79 Z750 79)⟩,⟨Z1644,(R (R (R Z5512 u38 38) u90 90) u102 102),Z1644,Z1644⟩,⟨(R u49 Z2608 49),Z6244,(R u49 Z2608 49),(R u49 Z2608 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3774,Z7119,(R u65 Z239 65)⟩,⟨Z982,(R (R Z4933 u76 76) u84 84),Z982,Z982⟩,⟨Z2004,Z5726,Z2004,Z2004⟩,⟨Z2972,Z6402,Z2972,Z2972⟩⟩,⟨⟨(R u1 Z414 1),(R Z4092 u76 76),Z7255,(R u1 Z414 1)⟩,⟨Z1235,(R Z5099 u120 120),Z1235,Z1235⟩,⟨Z2156,Z5972,Z2156,Z2156⟩,⟨Z3217,Z6571,Z3217,Z3217⟩⟩,⟨⟨(R u79 Z646 79),Z4466,(R Z7497 u88 88),(R u79 Z646 79)⟩,⟨Z1402,(R Z5246 u84 84),Z1402,Z1402⟩,⟨Z2361,Z6122,Z2361,Z2361⟩,⟨Z3373,Z6766,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3639,Z7026,(R u65 Z71 65)⟩,⟨(R u15 Z767 15),(R Z4820 u90 90),Z7752,(R u15 Z767 15)⟩,⟨(R (R Z1733 u36 36) u38 38),(R Z5541 u90 90),(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨(R u113 Z2745 113),Z6298,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u86 Z290 86),Z3847,Z7159,(R u86 Z290 86)⟩,⟨(R u86 Z1058 86),(R (R Z4975 u76 76) u90 90),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨(R (R Z2051 u36 36) u38 38),(R (R Z5792 u38 38) u102 102),(R (R Z2051 u36 36) u38 38),(R (R Z2051 u36 36) u38 38)⟩,⟨(R u127 (R u124 Z3050 124) 127),Z6450,(R u127 (R u124 Z3050 124) 127),(R u127 (R u124 Z3050 124) 127)⟩⟩,⟨⟨Z465,(R (R Z4154 u38 38) u102 102),(R Z7316 u88 88),Z465⟩,⟨Z1287,Z5137,Z1287,Z1287⟩,⟨(R Z2188 u108 108),Z6006,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u63 Z3238 63),Z6623,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z684,(R (R Z4592 u38 38) u102 102),(R Z7520 u88 88),Z684⟩,⟨Z1480,(R (R (R (R Z5282 u38 38) u84 84) u102 102) u120 120),Z1480,Z1480⟩,⟨Z2390,Z6146,Z2390,Z2390⟩,⟨Z3451,(R Z6799 u88 88),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3688,Z7066,(R u65 Z130 65)⟩,⟨(R u113 (R u65 Z856 65) 113),(R (R Z4869 u38 38) u102 102),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u100 Z1800 100),(R Z5571 u90 90),(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u127 Z2847 127),Z6347,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u79 Z344 79),Z3886,(R Z7203 u88 88),(R u79 Z344 79)⟩,⟨(R (R u86 Z1125 86) u88 88),(R Z5008 u76 76),(R (R u86 Z1125 86) u88 88),(R (R u86 Z1125 86) u88 88)⟩,⟨Z2113,(R (R Z5813 u38 38) u102 102),Z2113,Z2113⟩,⟨(R u63 Z3140 63),Z6500,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),(R (R (R Z4218 u38 38) u84 84) u102 102),(R Z7398 u88 88),(R (R Z509 u76 76) u90 90)⟩,⟨Z1304,Z5168,Z1304,Z1304⟩,⟨(R u44 Z2249 44),(R Z6046 u88 88),(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨(R u127 Z3259 127),Z6710,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z707,(R Z4639 u120 120),(R Z7546 u88 88),Z707⟩,⟨Z1513,(R Z5424 u90 90),Z1513,Z1513⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6178 u88 88),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3495,Z6832,Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3555,(R Z6903 u88 88),(R u65 Z26 65)⟩,⟨(R u15 Z734 15),(R Z4747 u76 76),Z7587,(R u15 Z734 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R (R Z5478 u38 38) u102 102) u120 120),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2536 113),Z6219,(R u113 Z2536 113),(R u113 Z2536 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3747,Z7098,(R u1 Z206 1)⟩,⟨Z960,(R Z4917 u76 76),Z960,Z960⟩,⟨Z1912,(R (R Z5673 u38 38) u102 102),Z1912,Z1912⟩,⟨(R u49 Z2932 49),(R Z6378 u88 88),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z390,Z4046,Z7232,Z390⟩,⟨Z1181,(R Z5058 u84 84),Z1181,Z1181⟩,⟨Z2144,Z5865,Z2144,Z2144⟩,⟨Z3200,Z6546,Z3200,Z3200⟩⟩,⟨⟨(R u44 Z581 44),(R Z4418 u90 90),Z7464,(R u44 Z581 44)⟩,⟨Z1387,(R (R (R (R Z5226 u38 38) u84 84) u90 90) u102 102),Z1387,Z1387⟩,⟨Z2343,Z6100,Z2343,Z2343⟩,⟨Z3323,Z6744,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3613,Z6960,(R u1 Z43 1)⟩,⟨(R u79 Z754 79),Z4802,Z7672,(R u79 Z754 79)⟩,⟨Z1655,(R Z5520 u90 90),Z1655,Z1655⟩,⟨(R u49 Z2705 49),Z6255,(R u49 Z2705 49),(R u49 Z2705 49)⟩⟩,⟨⟨Z258,Z3814,Z7124,Z258⟩,⟨(R Z995 u52 52),(R Z4953 u76 76),(R Z995 u52 52),(R Z995 u52 52)⟩,⟨Z2016,(R Z5735 u120 120),Z2016,Z2016⟩,⟨(R Z2988 u60 60),Z6410,(R Z2988 u60 60),(R Z2988 u60 60)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4106 u76 76),Z7274,(R u65 Z434 65)⟩,⟨Z1256,(R (R (R Z5106 u38 38) u90 90) u102 102),Z1256,Z1256⟩,⟨Z2170,(R Z5976 u88 88),Z2170,Z2170⟩,⟨Z3221,Z6579,Z3221,Z3221⟩⟩,⟨⟨(R u79 Z657 79),(R (R Z4480 u38 38) u102 102),(R Z7502 u88 88),(R u79 Z657 79)⟩,⟨Z1411,(R (R (R Z5259 u38 38) u84 84) u102 102),Z1411,Z1411⟩,⟨(R Z2370 u38 38),Z6126,(R Z2370 u38 38),(R Z2370 u38 38)⟩,⟨Z3392,Z6775,Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3645,(R Z7039 u88 88),(R u1 Z91 1)⟩,⟨(R u79 Z788 79),Z4827,Z7758,(R u79 Z788 79)⟩,⟨(R Z1737 u38 38),(R (R (R Z5554 u38 38) u90 90) u102 102),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R Z2775 u22 22),Z6306,(R Z2775 u22 22),(R Z2775 u22 22)⟩⟩,⟨⟨(R u15 Z305 15),Z3861,Z7169,(R u15 Z305 15)⟩,⟨(R u86 Z1107 86),(R (R (R Z4982 u38 38) u76 76) u102 102),(R u86 Z1107 86),(R u86 Z1107 86)⟩,⟨(R u100 Z2063 100),(R (R Z5797 u38 38) u102 102),(R u100 Z2063 100),(R u100 Z2063 100)⟩,⟨(R u127 Z3063 127),Z6460,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z476,Z4168,Z7331,Z476⟩,⟨Z1292,Z5142,Z1292,Z1292⟩,⟨(R u44 Z2197 44),Z6016,(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨(R u63 Z3247 63),Z6639,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z690,(R (R Z4602 u38 38) u102 102),(R Z7524 u88 88),Z690⟩,⟨Z1495,(R Z5292 u84 84),Z1495,Z1495⟩,⟨Z2397,Z6155,Z2397,Z2397⟩,⟨Z3456,(R Z6805 u88 88),Z3456,Z3456⟩⟩⟩,⟨⟨⟨Z147,Z3697,Z7074,Z147⟩,⟨(R Z886 u22 22),(R (R (R Z4873 u38 38) u102 102) u120 120),(R Z886 u22 22),(R Z886 u22 22)⟩,⟨(R u100 Z1848 100),(R Z5583 u90 90),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨Z2873,(R Z6352 u88 88),Z2873,Z2873⟩⟩,⟨⟨Z354,Z3978,(R Z7207 u88 88),Z354⟩,⟨Z1129,(R (R (R Z5022 u38 38) u76 76) u102 102),Z1129,Z1129⟩,⟨Z2121,Z5819,Z2121,Z2121⟩,⟨(R u127 Z3154 127),Z6512,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u15 Z518 15),(R Z4238 u84 84),(R Z7403 u88 88),(R u15 Z518 15)⟩,⟨Z1308,Z5179,Z1308,Z1308⟩,⟨(R (R u44 (R Z2266 u36 36) 44) u60 60),Z6052,(R (R u44 (R Z2266 u36 36) 44) u60 60),(R (R u44 (R Z2266 u36 36) 44) u60 60)⟩,⟨(R u63 Z3266 63),Z6714,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z711,Z4658,(R Z7553 u88 88),Z711⟩,⟨(R Z1525 u22 22),Z5432,(R Z1525 u22 22),(R Z1525 u22 22)⟩,⟨Z2494,Z6186,Z2494,Z2494⟩,⟨Z3505,Z6844,Z3505,Z3505⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38294 ok38294)
