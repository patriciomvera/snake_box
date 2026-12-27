import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H1_R1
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
private def s22142 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 8855419025868775440412) (lf 57349) (lf 57349)) (node (lf 4362461201) (lf 1004406082405629994) (lf 4362461201) (lf 4362461201)) (node (lf 65426781003847) (lf 9002857882564526833714) (lf 65426781003847) (lf 65426781003847)) (lf 2056315)) (node (node (lf 1155085) (lf 6862972516317008347180) (lf 1155085) (lf 1155085)) (node (lf 103916399648923) (lf 1004418178912763974) (lf 103916399648923) (lf 103916399648923)) (lf 778319) (lf 17249050873)) (node (node (lf 1761431) (lf 8265123247394833252438) (lf 1761431) (lf 1761431)) (node (lf 125358554259588) (lf 8560054939110678544396) (lf 125358554259588) (lf 125358554259588)) (lf 13282196226605860044900) (lf 3293509)) (node (node (lf 1315106069726666756) (lf 105014769303572) (lf 1315106069726666756) (lf 1315106069726666756)) (node (lf 15101206673) (lf 7674611236765148987428) (lf 15101206673) (lf 15101206673)) (lf 16577880243) (lf 105562780467216))) (node (node (node (lf 1409392645) (lf 116559910174766) (lf 1409392645) (lf 1409392645)) (node (lf 1089973376620322962) (lf 1004413779524010034) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 136903762043093) (lf 8117459206319666413624) (lf 136903762043093) (lf 136903762043093)) (lf 68727329235005)) (node (node (lf 10537246853) (lf 9298140892434703007788) (lf 10537246853) (lf 10537246853)) (node (lf 4362575917) (lf 1044949475577888848) (lf 4362575917) (lf 4362575917)) (lf 1153045214564942040) (lf 3293443)) (node (node (lf 6107389979) (lf 1004393985495842824) (lf 6107389979) (lf 6107389979)) (node (lf 1486237360290619402) (lf 801730896981164052) (lf 1486237360290619402) (lf 1486237360290619402)) (lf 2056427) (lf 3277139)) (node (node (lf 25841543503883) (lf 127558314950676) (lf 25841543503883) (lf 25841543503883)) (node (lf 133605361377491) (lf 7969822192339821985828) (lf 133605361377491) (lf 133605361377491)) (lf 9298276040563618513108) (lf 119856431841296))) (node (node (node (lf 4764917767) (lf 119859653066816) (lf 4764917767) (lf 4764917767)) (node (lf 7852204053) (lf 1004417078461595704) (lf 7852204053) (lf 7852204053)) (node (lf 9224371956933029675210) (lf 7674737350748855124028) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 139104664395965)) (node (node (lf 1187857) (lf 8265096213702441074752) (lf 1187857) (lf 1187857)) (node (lf 139101174472877) (lf 630578715964833800) (lf 139101174472877) (lf 139101174472877)) (lf 7852597349) (lf 3391773)) (node (node (lf 51129237020685) (lf 1044957718224109576) (lf 51129237020685) (lf 51129237020685)) (node (lf 14027366541) (lf 846777889042399252) (lf 14027366541) (lf 14027366541)) (lf 2072749) (lf 3514795)) (node (node (lf 3020251173) (lf 909832139095752740) (lf 3020251173) (lf 3020251173)) (node (lf 64327135158341) (lf 7748542328248197529636) (lf 64327135158341) (lf 64327135158341)) (lf 16577781943) (lf 116558702215196))) (node (node (node (lf 145136608681988) (lf 117661971955796) (lf 145136608681988) (lf 145136608681988)) (node (lf 9076653868811560468630) (lf 1098983325056270396) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 12839492372788973043740) (lf 2023663)) (node (node (lf 3422773267) (lf 123159932829786) (lf 3422773267) (lf 3422773267)) (node (lf 1581121) (lf 6789140486433576091660) (lf 1581121) (lf 1581121)) (lf 1892455) (lf 3195179)) (node (node (lf 1269903) (lf 1004411577950584844) (lf 1269903) (lf 1269903)) (node (lf 100949364644900102929432590) (lf 972892974139195412) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 16175194345) (lf 3539321)) (node (node (lf 12684992677) (lf 860288695038050342) (lf 12684992677) (lf 12684992677)) (node (lf 134705007206611) (lf 7674692302657953431590) (lf 134705007206611) (lf 134705007206611)) (lf 136905775456441) (lf 8855301932278463594524)))) (node (node (node (node (lf 1106053) (lf 100067101294636) (lf 1106053) (lf 1106053)) (node (lf 7583834157) (lf 1004423674591936554) (lf 7583834157) (lf 7583834157)) (node (lf 103367511432038939215052822) (lf 9002983983354093436978) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 8255266907)) (node (node (lf 9887652990688889487364) (lf 8265006130714777223212) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 138001394393243) (lf 1044957722384859206) (lf 138001394393243) (lf 138001394393243)) (lf 1827023) (lf 17249018097)) (node (node (lf 14429905047) (lf 14965792788) (lf 14429905047) (lf 14429905047)) (node (lf 1468229559387742214) (lf 7674674273965792755724) (lf 1468229559387742214) (lf 1468229559387742214)) (lf 136905372803301) (lf 3260743)) (node (node (lf 125355869642884) (lf 122607894986772) (lf 125355869642884) (lf 125355869642884)) (node (lf 1728595) (lf 6789203550022498926628) (lf 1728595) (lf 1728595)) (lf 9224480056519836713138) (lf 123154966773776))) (node (node (node (lf 4630683653) (lf 138550143057966) (lf 4630683653) (lf 4630683653)) (node (lf 7852204083) (lf 1004421476105519154) (lf 7852204083) (lf 7852204083)) (node (lf 15101272277) (lf 7969903268128231079992) (lf 15101272277) (lf 15101272277)) (lf 14020102025499227422780)) (node (node (lf 5301723147) (lf 131953073193006) (lf 5301723147) (lf 5301723147)) (node (lf 68723839311901) (lf 1004421478253002834) (lf 68723839311901) (lf 68723839311901)) (lf 876645) (lf 3260681)) (node (node (lf 14698127515) (lf 1004406080123928584) (lf 14698127515) (lf 14698127515)) (node (lf 15772377291) (lf 909817289648668692) (lf 15772377291) (lf 15772377291)) (lf 16846250155) (lf 3424599)) (node (node (lf 102816082665643) (lf 1004393987374891044) (lf 102816082665643) (lf 102816082665643)) (node (lf 981902380739747986) (lf 7305757420083579682852) (lf 981902380739747986) (lf 981902380739747986)) (lf 1135041812513980628) (lf 8855364976076177129488))) (node (node (node (lf 11208302727) (lf 138551351017536) (lf 11208302727) (lf 11208302727)) (node (lf 7852040213) (lf 1044957721445335096) (lf 7852040213) (lf 7852040213)) (node (lf 1810525) (lf 7969939303522319876164) (lf 1810525) (lf 1810525)) (lf 1056887)) (node (node (lf 5435957257) (lf 119860592590926) (lf 5435957257) (lf 5435957257)) (node (lf 1135012671898730668) (lf 6272631650169745866760) (lf 1135012671898730668) (lf 1135012671898730668)) (lf 7852564517) (lf 3490079)) (node (node (lf 85837127663781805736280076) (lf 860277698176778252) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1810629) (lf 972878680487821332) (lf 1810629) (lf 1810629)) (lf 7449731119) (lf 3178857)) (node (node (lf 24741897609229) (lf 945860936114782244) (lf 24741897609229) (lf 24741897609229)) (node (lf 51133264076821) (lf 8560226089090658467876) (lf 51133264076821) (lf 51133264076821)) (lf 66528440393833) (lf 131951865233436))) (node (node (node (lf 1138699) (lf 136353669906516) (lf 1138699) (lf 1138699)) (node (lf 66524816023607) (lf 909834889686761540) (lf 66524816023607) (lf 66524816023607)) (lf 139103053766813) (lf 1958079)) (node (node (lf 12013756563) (lf 136354475212896) (lf 12013756563) (lf 12013756563)) (node (lf 106115624304824) (lf 7453223273088327909388) (lf 106115624304824) (lf 106115624304824)) (lf 6912794663) (lf 3359035)) (node (node (lf 1564823) (lf 1004417075508805644) (lf 1564823) (lf 1564823)) (node (lf 8781650092566125265038) (lf 1098997064119549972) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 17248952529) (lf 3391869)) (node (node (lf 1433647) (lf 1004411579695415334) (lf 1433647) (lf 1433647)) (node (lf 134704738771141) (lf 7231970447087142141994) (lf 134704738771141) (lf 134704738771141)) (lf 136905641238745) (lf 117658213859356)))) (node (node (node (node (lf 1204359) (lf 116559775957036) (lf 1204359) (lf 1204359)) (node (lf 3959873587) (lf 1099000916034355242) (lf 3959873587) (lf 3959873587)) (node (lf 9076798001593970114710) (lf 7231970454783723536440) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 16980599003)) (node (node (lf 86321394720907) (lf 119858310889516) (lf 86321394720907) (lf 86321394720907)) (node (lf 9224227824150619963546) (lf 1004421477716131914) (lf 9224227824150619963546) (lf 9224227824150619963546)) (lf 70925010313249) (lf 17248952513)) (node (node (lf 12349259912) (lf 122610042732607) (lf 12349259912) (lf 12349259912)) (node (lf 126457663250566) (lf 7231970430594467725324) (lf 126457663250566) (lf 126457663250566)) (lf 136355080093924) (lf 3342667)) (node (node (lf 1324114369164140550) (lf 122608700391444) (lf 1324114369164140550) (lf 1324114369164140550)) (node (lf 12470512451469814947858) (lf 8117369123332002562084) (lf 12470512451469814947858) (lf 12470512451469814947858)) (lf 8121131093) (lf 94567664025616))) (node (node (node (lf 13221568645) (lf 131953610063926) (lf 13221568645) (lf 13221568645)) (node (lf 3422855189) (lf 1044957721042681906) (lf 3422855189) (lf 3422855189)) (node (lf 1794139) (lf 7969930289725995352120) (lf 1794139) (lf 1794139)) (lf 139105067245757)) (node (node (lf 9731956871) (lf 119859250413626) (lf 9731956871) (lf 9731956871)) (node (lf 68723570745373) (lf 1099000918718709842) (lf 68723570745373) (lf 68723570745373)) (lf 1594336947366314084) (lf 3244301)) (node (node (lf 14698111115) (lf 1004411577682149384) (lf 14698111115) (lf 14698111115)) (node (lf 1712331) (lf 990882084149297172) (lf 1712331) (lf 1712331)) (lf 2072811) (lf 3391835)) (node (node (lf 102816082649227) (lf 1004400584444756004) (lf 102816082649227) (lf 102816082649227)) (node (lf 1744981) (lf 8117414159328276348964) (lf 1744981) (lf 1744981)) (lf 7986667575) (lf 8855419019271705673744))) (node (node (node (lf 11208417415) (lf 1785946) (lf 11208417415) (lf 11208417415)) (node (lf 101717107957927) (lf 1004410481660166204) (lf 101717107957927) (lf 101717107957927)) (node (lf 68725718605909) (lf 9002983993249698086980) (lf 68725718605909) (lf 68725718605909)) (lf 2105591)) (node (node (lf 79724123619464) (lf 117661971955796) (lf 79724123619464) (lf 79724123619464)) (node (lf 1135012671898615964) (lf 7231970428395444469768) (lf 1135012671898615964) (lf 1135012671898615964)) (lf 15638241477) (lf 3227941)) (node (node (lf 120956816408716) (lf 860285394758287372) (lf 120956816408716) (lf 120956816408716)) (node (lf 990906280788394124) (lf 1098981670956531732) (lf 990906280788394124) (lf 990906280788394124)) (lf 16175194287) (lf 3285391)) (node (node (lf 33538124849165) (lf 1004423674189283364) (lf 33538124849165) (lf 33538124849165)) (node (lf 64327672045637) (lf 9002983975657512042532) (lf 64327672045637) (lf 64327672045637)) (lf 70926621024345) (lf 8043555121041219354652))) (node (node (node (lf 9597722763) (lf 136354072559706) (lf 9597722763) (lf 9597722763)) (node (lf 16711622839) (lf 1004418178778546244) (lf 16711622839) (lf 16711622839)) (lf 15101304989) (lf 8658067577)) (node (node (lf 5704425491) (lf 8043735292514105196622) (lf 5704425491) (lf 5704425491)) (node (lf 1613893) (lf 8117306059743079727116) (lf 1613893) (lf 1613893)) (lf 15638257831) (lf 3408193)) (node (node (lf 999903581216882830) (lf 1044940126306500620) (lf 999903581216882830) (lf 999903581216882830)) (node (lf 53331750412305) (lf 6789149506826970382372) (lf 53331750412305) (lf 53331750412305)) (lf 7986896979) (lf 3383707)) (node (node (lf 131403384971431) (lf 1004421475300212774) (lf 131403384971431) (lf 131403384971431)) (node (lf 1098999269854716114) (lf 8117414162626811232298) (lf 1098999269854716114) (lf 1098999269854716114)) (lf 141303956185273) (lf 136349911810076)))) (node (node (node (node (lf 872488965) (lf 138550008840236) (lf 872488965) (lf 872488965)) (node (lf 102266796662930) (lf 882810542271004722) (lf 102266796662930) (lf 102266796662930)) (node (lf 66526963769431) (lf 9002893914660080746552) (lf 66526963769431) (lf 66526963769431)) (lf 16846250171)) (node (node (lf 95117487743109) (lf 138550008840236) (lf 95117487743109) (lf 95117487743109)) (node (lf 35738222026781) (lf 1099000918181838922) (lf 35738222026781) (lf 35738222026781)) (lf 106390194929471084095471648) (lf 3187075)) (node (node (lf 14497022088) (lf 105012487421960) (lf 14497022088) (lf 14497022088)) (node (lf 58829979639883) (lf 8560136003903971360780) (lf 58829979639883) (lf 58829979639883)) (lf 7449960523) (lf 3244369)) (node (node (lf 126456052375686) (lf 115461539381268) (lf 126456052375686) (lf 126456052375686)) (node (lf 118211795902611) (lf 7305739405685070168100) (lf 118211795902611) (lf 118211795902611)) (lf 136905641320661) (lf 105562780467216))) (node (node (node (lf 1006706695) (lf 123157785346106) (lf 1006706695) (lf 1006706695)) (node (lf 4094107669) (lf 882810542673657912) (lf 4094107669) (lf 4094107669)) (node (lf 67626206978123) (lf 9003002001051137835064) (lf 67626206978123) (lf 67626206978123)) (lf 141304224719037)) (node (node (lf 11745222791) (lf 131954281152576) (lf 11745222791) (lf 11745222791)) (node (lf 103916399599773) (lf 1044957723861254236) (lf 103916399599773) (lf 103916399599773)) (lf 1925351) (lf 3178773)) (node (node (lf 51129237069845) (lf 1004418174752014344) (lf 51129237069845) (lf 51129237069845)) (node (lf 1810635) (lf 936846584397053972) (lf 1810635) (lf 1810635)) (lf 2072817) (lf 3408225)) (node (node (lf 1053937981860438154) (lf 882810541331480612) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 48933972369429) (lf 9002893903664964468772) (lf 48933972369429) (lf 48933972369429)) (lf 16712130743) (lf 102265050841116))) (node (node (node (lf 1188959098322862084) (lf 2064508) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 100617327796375) (lf 1004421476776607804) (lf 100617327796375) (lf 100617327796375)) (node (lf 53332555767837) (lf 8560280156475442823248) (lf 53332555767837) (lf 53332555767837)) (lf 2056439)) (node (node (lf 114358941221000) (lf 119861129461846) (lf 114358941221000) (lf 114358941221000)) (node (lf 1581247) (lf 765688905285664780) (lf 1581247) (lf 1581247)) (lf 1876133) (lf 3162407)) (node (node (lf 270359) (lf 1004406080392364044) (lf 270359) (lf 270359)) (node (lf 61028331806791) (lf 1044942872669356052) (lf 61028331806791) (lf 61028331806791)) (lf 8855513644349823500462) (lf 3375481)) (node (node (lf 103915460059277) (lf 1099000915631702052) (lf 103915460059277) (lf 103915460059277)) (node (lf 102762974726248130400632900) (lf 7453313359374526644262) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 113643491687329514818043960) (lf 8855274910680699322396))) (node (node (node (lf 11476885643) (lf 138553498501216) (lf 11476885643) (lf 11476885643)) (node (lf 33539064487979) (lf 1044957722250641476) (lf 33539064487979) (lf 33539064487979)) (lf 1826911) (lf 8658034801)) (node (node (lf 5838921751) (lf 9150566961834990714964) (lf 5838921751) (lf 5838921751)) (node (lf 1459221260487139332) (lf 6789167508031340363788) (lf 1459221260487139332) (lf 1459221260487139332)) (lf 16577781927) (lf 3178821)) (node (node (lf 4362346513) (lf 105014366601236) (lf 4362346513) (lf 4362346513)) (node (lf 16174948559) (lf 6936741473815424745508) (lf 16174948559) (lf 16174948559)) (lf 16846332147) (lf 85771570872336)) (node (node (lf 1071961176664227982) (lf 1099000915765919782) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1761367) (lf 7969822200036403380274) (lf 1761367) (lf 1761367)) (lf 9445854497302812229816) (lf 8265069172313467502620))))) (node (node (node (node (node (lf 90117) (lf 8855446047466539712540) (lf 90117) (lf 90117)) (node (lf 7583834159) (lf 882810541734133802) (lf 7583834159) (lf 7583834159)) (node (lf 47834326425623) (lf 7969930286427460468786) (lf 47834326425623) (lf 47834326425623)) (lf 8389615707)) (node (node (lf 24740957921293) (lf 7084333445201925619756) (lf 24740957921293) (lf 24740957921293)) (node (lf 138001394393267) (lf 1004421477447696454) (lf 138001394393267) (lf 138001394393267)) (lf 1843423) (lf 17249050865)) (node (node (lf 12282159251) (lf 8855446081551400173658) (lf 12282159251) (lf 12282159251)) (node (lf 1630279) (lf 9002776796880513089548) (lf 1630279) (lf 1630279)) (lf 1621357445551800420) (lf 3342661)) (node (node (lf 11544076420) (lf 122606955347988) (lf 11544076420) (lf 11544076420)) (node (lf 16174948497) (lf 7969759141945038684196) (lf 16174948497) (lf 16174948497)) (lf 16846315731) (lf 1179664))) (node (node (node (lf 2483134469) (lf 123156980039726) (lf 2483134469) (lf 2483134469)) (node (lf 4094107699) (lf 1004417078058942514) (lf 4094107699) (lf 4094107699)) (node (lf 14564384981) (lf 9002902921859335503928) (lf 14564384981) (lf 14564384981)) (lf 14020102025499227619420)) (node (node (lf 11611119757) (lf 8855446056262632734764) (lf 11611119757) (lf 11611119757)) (node (lf 4362575901) (lf 1044957723055947856) (lf 4362575901) (lf 4362575901)) (lf 1153045214564942032) (lf 3326211)) (node (node (lf 10537361555) (lf 860280996443275272) (lf 10537361555) (lf 10537361555)) (node (lf 1486246156383641610) (lf 828752495148040212) (lf 1486246156383641610) (lf 1486246156383641610)) (lf 1925323) (lf 3342675)) (node (node (lf 58827026554891) (lf 134153237331988) (lf 58827026554891) (lf 58827026554891)) (node (lf 120410953375891) (lf 8117396144929766834212) (lf 120410953375891) (lf 120410953375891)) (lf 1135043461982863588) (lf 123154966773776))) (node (node (node (lf 4765048839) (lf 123158187999296) (lf 4765048839) (lf 4765048839)) (node (lf 4093943829) (lf 1004418177973239864) (lf 4093943829) (lf 4093943829)) (node (lf 8191345281055680184474) (lf 8560181066288524214332) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 16980353213)) (node (node (lf 1140957193) (lf 9298239982621621616704) (lf 1140957193) (lf 1140957193)) (node (lf 139101174472861) (lf 6051162634893771505672) (lf 139101174472861) (lf 139101174472861)) (lf 7047258181) (lf 3522845)) (node (node (lf 51131384569877) (lf 1099000913752653832) (lf 51131384569877) (lf 51131384569877)) (node (lf 1810641) (lf 882806686598234132) (lf 1810641) (lf 1810641)) (lf 1135039063198040236) (lf 3539297)) (node (node (lf 4094009387) (lf 1004413778584485924) (lf 4094009387) (lf 4094009387)) (node (lf 46734814781461) (lf 7748569349845961801764) (lf 46734814781461) (lf 46734814781461)) (lf 16577650871) (lf 117658213859356))) (node (node (node (lf 9731907719) (lf 119860995244116) (lf 9731907719) (lf 9731907719)) (node (lf 1515577) (lf 1099000917242314812) (lf 1515577) (lf 1515577)) (lf 15101305051) (lf 2023647)) (node (node (lf 5570453523) (lf 136354072559706) (lf 5570453523) (lf 5570453523)) (node (lf 4362575929) (lf 6936714439023520940044) (lf 4362575929) (lf 4362575929)) (lf 7986815079) (lf 3359031)) (node (node (lf 1564827) (lf 909832137485139980) (lf 1564827) (lf 1564827)) (node (lf 114912858300615) (lf 990907372917112852) (lf 114912858300615) (lf 114912858300615)) (lf 16175194321) (lf 3187075)) (node (node (lf 11611185293) (lf 1004403883113906214) (lf 11611185293) (lf 11611185293)) (node (lf 134704470319301) (lf 7748479278952925855782) (lf 134704470319301) (lf 134704470319301)) (lf 141303956283625) (lf 9298023790048298139676)))) (node (node (node (node (lf 1138821) (lf 102266124582956) (lf 1138821) (lf 1138821)) (node (lf 7583670289) (lf 1044940128319766570) (lf 7583670289) (lf 7583670289)) (node (lf 119311441748167) (lf 8560280139982768406578) (lf 119311441748167) (lf 119311441748167)) (lf 8255135803)) (node (node (lf 9887652997286160605194) (lf 9298023798844391161900) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 102816351084699) (lf 1098987173548294214) (lf 102816351084699) (lf 102816351084699)) (lf 53332555800657) (lf 17249018081)) (node (node (lf 12416376969) (lf 122606552866852) (lf 12416376969) (lf 12416376969)) (node (lf 12027736550504854511622) (lf 7969822179145682452492) (lf 12027736550504854511622) (lf 12027736550504854511622)) (lf 1117024664621465828) (lf 3162443)) (node (node (lf 1368103) (lf 105015977410580) (lf 1368103) (lf 1368103)) (node (lf 50033618231379) (lf 6936777502612443775012) (lf 50033618231379) (lf 50033618231379)) (lf 2007157) (lf 131951059927056))) (node (node (node (lf 4630814725) (lf 105565330604086) (lf 4630814725) (lf 4630814725)) (node (lf 4094058533) (lf 990896933328093234) (lf 4094058533) (lf 4094058533)) (node (lf 16711885013) (lf 8117477220718175928376) (lf 16711885013) (lf 16711885013)) (lf 14020088513050675216444)) (node (node (lf 5301723143) (lf 8855364992568851546158) (lf 5301723143) (lf 5301723143)) (node (lf 4094009373) (lf 1004423677276291154) (lf 4094009373) (lf 4094009373)) (lf 876647) (lf 3293449)) (node (node (lf 12550627475) (lf 882810539452432392) (lf 12550627475) (lf 12550627475)) (node (lf 14698504331) (lf 936838887815544852) (lf 14698504331) (lf 14698504331)) (lf 15772246187) (lf 3490135)) (node (node (lf 96218878664843) (lf 860280998322323492) (lf 96218878664843) (lf 96218878664843)) (node (lf 1089988771796639890) (lf 7453331372673524531236) (lf 1089988771796639890) (lf 1089988771796639890)) (lf 1135043461982748884) (lf 8043735258429244735504))) (node (node (node (lf 13355786375) (lf 1687630) (lf 13355786375) (lf 13355786375)) (node (lf 1499191) (lf 1098983324787834936) (lf 1499191) (lf 1499191)) (node (lf 53332555817045) (lf 8117513256112264724548) (lf 53332555817045) (lf 53332555817045)) (lf 1007735)) (node (node (lf 79724190736521) (lf 123159127523406) (lf 79724190736521) (lf 79724190736521)) (node (lf 1135012671898730652) (lf 6936714436824497684488) (lf 1135012671898730652) (lf 1135012671898730652)) (lf 6778560549) (lf 3522847)) (node (node (lf 103914386186381) (lf 1004392886252634124) (lf 103914386186381) (lf 103914386186381)) (node (lf 14832672909) (lf 1098979471933243412) (lf 14832672909) (lf 14832672909)) (lf 16175194347) (lf 3211625)) (node (node (lf 4094009381) (lf 1004418176631062564) (lf 4094009381) (lf 4094009381)) (node (lf 64327403610181) (lf 9002947946860493013028) (lf 64327403610181) (lf 64327403610181)) (lf 70926621122665) (lf 136349911810076))) (node (node (node (lf 2885787659) (lf 138552693194836) (lf 2885787659) (lf 2885787659)) (node (lf 8120705081) (lf 1004413780731969604) (lf 8120705081) (lf 8120705081)) (lf 15101305045) (lf 1827007)) (node (node (lf 14161240211) (lf 138553498501216) (lf 14161240211) (lf 14161240211)) (node (lf 1153027620231151800) (lf 7674584201973245181964) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 16040927463) (lf 3522875)) (node (node (lf 1826967) (lf 1004418175020449804) (lf 1826967) (lf 1826967)) (node (lf 8781650092016033906830) (lf 1044956066809085972) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 1153054011731804368) (lf 3416479)) (node (node (lf 3154468903) (lf 1004413778718703654) (lf 3154468903) (lf 3154468903)) (node (lf 134705007206597) (lf 7305757423382114566186) (lf 134705007206597) (lf 134705007206597)) (lf 136905641238713) (lf 119857237147676)))) (node (node (node (node (lf 1204363) (lf 123156845821996) (lf 1204363) (lf 1204363)) (node (lf 102816619585683) (lf 1004403883919212594) (lf 102816619585683) (lf 102816619585683)) (node (lf 1777753) (lf 9002857885863061717048) (lf 1777753) (lf 1777753)) (lf 16980598971)) (node (node (lf 95117487743115) (lf 123156845821996) (lf 95117487743115) (lf 95117487743115)) (node (lf 9224227823600260169882) (lf 1004423676739420234) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 106390194929471084095537232) (lf 17248821441)) (node (node (lf 14496743560) (lf 127558314950719) (lf 14496743560) (lf 14496743560)) (node (lf 126458200121478) (lf 7305757406889440149516) (lf 126458200121478) (lf 126458200121478)) (lf 136355549880550) (lf 3359055)) (node (node (lf 100067236438150) (lf 122608834625556) (lf 100067236438150) (lf 100067236438150)) (node (lf 12470512453668838203410) (lf 8560090981101837107236) (lf 12470512453668838203410) (lf 12470512453668838203410)) (lf 8389566549) (lf 8264916043329066860560))) (node (node (node (lf 11074117765) (lf 136351656640566) (lf 11074117765) (lf 11074117765)) (node (lf 7852154917) (lf 1098983324385181746) (lf 7852154917) (lf 7852154917)) (node (lf 51133398278219) (lf 8117504242315940200504) (lf 51133398278219) (lf 51133398278219)) (lf 16980598973)) (node (node (lf 11745239183) (lf 8043735281518988918842) (lf 11745239183) (lf 11745239183)) (node (lf 106115557187757) (lf 1004423677678944344) (lf 106115557187757) (lf 106115557187757)) (lf 1892581) (lf 3260685)) (node (node (lf 14698373275) (lf 909832137216704520) (lf 14698373275) (lf 14698373275)) (node (lf 14832722117) (lf 1044925280483049492) (lf 14832722117) (lf 14832722117)) (lf 1925293) (lf 3277149)) (node (node (lf 129204361715851) (lf 1004403882979688484) (lf 129204361715851) (lf 129204361715851)) (node (lf 51133264076883) (lf 8560136017098110894116) (lf 51133264076883) (lf 51133264076883)) (lf 16712130803) (lf 9298140877041540218896))) (node (node (node (lf 13355901063) (lf 1835104) (lf 13355901063) (lf 13355901063)) (node (lf 101717107957911) (lf 1004411581171810364) (lf 101717107957911) (lf 101717107957911)) (node (lf 51133398294557) (lf 9003002007648207601732) (lf 51133398294557) (lf 51133398294557)) (lf 2105583)) (node (node (lf 936828446616682632) (lf 119860995244116) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 532543) (lf 7305757404690416893960) (lf 532543) (lf 532543)) (lf 15638241445) (lf 3260709)) (node (node (lf 120958896808090) (lf 1004400582834143244) (lf 120958896808090) (lf 120958896808090)) (node (lf 1695823) (lf 945863679390810132) (lf 1695823) (lf 1695823)) (lf 16040943791) (lf 3482023)) (node (node (lf 103915460059301) (lf 1044940127917113380) (lf 103915460059301) (lf 103915460059301)) (node (lf 51132995510293) (lf 8560280132286187012132) (lf 51132995510293) (lf 51132995510293)) (lf 66527500640313) (lf 9297933718055750565916))) (node (node (node (lf 10403029131) (lf 138553095848026) (lf 10403029131) (lf 10403029131)) (node (lf 16711688377) (lf 1004421477313478724) (lf 16711688377) (lf 16711688377)) (lf 16980353237) (lf 8658067569)) (node (node (lf 5704491029) (lf 8265105228598277226574) (lf 5704491029) (lf 5704491029)) (node (lf 178127595274309) (lf 8560027917512914272268) (lf 178127595274309) (lf 178127595274309)) (lf 16040911047) (lf 3506497)) (node (node (lf 2214830097) (lf 1044957718492545036) (lf 2214830097) (lf 2214830097)) (node (lf 62127843434513) (lf 6936723459416915230756) (lf 62127843434513) (lf 62127843434513)) (lf 8255332435) (lf 3408255)) (node (node (lf 855780147877691534) (lf 1004423674323501094) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 1098997070630109380) (lf 8560136020396645777450) (lf 1098997070630109380) (lf 1098997070630109380)) (lf 136904835801273) (lf 138548935098396)))) (node (node (node (node (lf 1409359877) (lf 102266258800686) (lf 1409359877) (lf 1409359877)) (node (lf 133053390700723) (lf 1004410480989077554) (lf 133053390700723) (lf 133053390700723)) (node (lf 66526963769429) (lf 7453376419664914595896) (lf 66526963769429) (lf 66526963769429)) (lf 16846119099)) (node (node (lf 9731940485) (lf 8043735273822407524396) (lf 9731940485) (lf 9731940485)) (node (lf 4094124061) (lf 1004418179583852624) (lf 4094124061) (lf 4094124061)) (lf 106390194929471083827036192) (lf 3195139)) (node (node (lf 1269787) (lf 122604673466376) (lf 1269787) (lf 1269787)) (node (lf 50033081278475) (lf 9002857861673805905932) (lf 50033081278475) (lf 50033081278475)) (lf 8255266891) (lf 3342673)) (node (node (lf 1035927981531652230) (lf 122609640030228) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 133605361361107) (lf 7453313358275015016484) (lf 133605361361107) (lf 133605361361107)) (lf 139104933028069) (lf 8043645186436697161744))) (node (node (node (lf 1543577607) (lf 131953878499386) (lf 1543577607) (lf 1543577607)) (node (lf 7852236857) (lf 1004410481391730744) (lf 7852236857) (lf 7852236857)) (node (lf 51133398212635) (lf 7305793462074738245692) (lf 51133398212635) (lf 51133398212635)) (lf 17249050813)) (node (node (lf 13892706439) (lf 138551351017536) (lf 13892706439) (lf 13892706439)) (node (lf 139100906021037) (lf 1099000919389798492) (lf 139100906021037) (lf 139100906021037)) (lf 1990887) (lf 3227925)) (node (node (lf 51129505521685) (lf 1004421473286946824) (lf 51129505521685) (lf 51129505521685)) (node (lf 1663117) (lf 972875381952888852) (lf 1663117) (lf 1663117)) (lf 1974445) (lf 3440993)) (node (node (lf 1053944578930204810) (lf 1004410480049553444) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 51132995625029) (lf 7674737337554715590692) (lf 51132995625029) (lf 51132995625029)) (lf 16577880279) (lf 105563585773596))) (node (node (node (lf 1188959098322862084) (lf 116562057658446) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 7010591510958326464662) (lf 990896933999181884) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 68725987057693) (lf 9002984000946279481426) (lf 68725987057693) (lf 68725987057693)) (lf 2056431)) (node (node (lf 1204243) (lf 123159664394326) (lf 1204243) (lf 1204243)) (node (lf 1564859) (lf 6125057699778824273932) (lf 1564859) (lf 1564859)) (lf 16443547845) (lf 3211559)) (node (node (lf 221207) (lf 882810539720867852) (lf 221207) (lf 221207)) (node (lf 61028197556295) (lf 1098986069003108372) (lf 61028197556295) (lf 61028197556295)) (lf 1974385) (lf 3424633)) (node (node (lf 12684992683) (lf 1004396186532397094) (lf 12684992683) (lf 12684992683)) (node (lf 119311307530437) (lf 7674674288259443916838) (lf 119311307530437) (lf 119311307530437)) (lf 113643749955257345633878072) (lf 9297996768450533867548))) (node (node (node (lf 13624369291) (lf 136355548954736) (lf 13624369291) (lf 13624369291)) (node (lf 94905178124558541550665754) (lf 1098986074036666436) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 794719) (lf 8658034785)) (node (node (lf 1237139) (lf 9298140914424935563348) (lf 1237139) (lf 1237139)) (node (lf 1459221260487139332) (lf 6936741460621285212172) (lf 1459221260487139332) (lf 1459221260487139332)) (lf 15503777959) (lf 3195205)) (node (node (lf 6509830161) (lf 122606552645652) (lf 6509830161) (lf 6509830161)) (node (lf 14027448465) (lf 7231889378995314442276) (lf 14027448465) (lf 14027448465)) (lf 16443662547) (lf 94567664025616)) (node (node (lf 4362461229) (lf 860285396771553322) (lf 4362461229) (lf 4362461229)) (node (lf 48934106587207) (lf 9002839868166017318962) (lf 48934106587207) (lf 48934106587207)) (lf 9187586568371679461560) (lf 8043735265026314502172))))) (node (node (node (node (node (lf 155655) (lf 9298167905236374257692) (lf 155655) (lf 155655)) (node (lf 7583686673) (lf 891817740988891178) (lf 7583686673) (lf 7583686673)) (node (lf 103367511432038939215151174) (lf 9002947954557074407474) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 8389615675)) (node (node (lf 80999653353768227677749252) (lf 95669054717996) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 103916399583387) (lf 1004423676470984774) (lf 103916399583387) (lf 103916399583387)) (lf 1827035) (lf 17249050849)) (node (node (lf 14429642899) (lf 9298167939321234718810) (lf 14429642899) (lf 14429642899)) (node (lf 47834057990151) (lf 6936777489418304241676) (lf 47834057990151) (lf 47834057990151)) (lf 1621361843598311524) (lf 3162439)) (node (node (lf 15302230181) (lf 105015306240020) (lf 15302230181) (lf 15302230181)) (node (lf 132506252353681) (lf 8560054952304818077732) (lf 132506252353681) (lf 132506252353681)) (lf 16846315699) (lf 116557896908816))) (node (node (node (lf 4630618117) (lf 131953073193006) (lf 4630618117) (lf 4630618117)) (node (lf 3825623077) (lf 945860937054306354) (lf 3825623077) (lf 3825623077)) (node (lf 15101272279) (lf 7674755362948341383224) (lf 15101272279) (lf 15101272279)) (lf 14020102025499227619388)) (node (node (lf 6346382602072256233604) (lf 9298167914032467279916) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 8389140541) (lf 1099000918584492112) (lf 8389140541) (lf 8389140541)) (lf 1153045214564909264) (lf 3178761)) (node (node (lf 10537361547) (lf 1004400582565707784) (lf 10537361547) (lf 10537361547)) (node (lf 1486246157188947978) (lf 846766893925957652) (lf 1486246157188947978) (lf 1486246157188947978)) (lf 1925291) (lf 3490133)) (node (node (lf 10994736874783114616842) (lf 134155384815636) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 133605092909203) (lf 9002839860469435924516) (lf 133605092909203) (lf 133605092909203)) (lf 1135043461982863572) (lf 131951059927056))) (node (node (node (lf 9597689991) (lf 131954281152576) (lf 9597689991) (lf 9597689991)) (node (lf 7852236837) (lf 972882535221231672) (lf 7852236837) (lf 7852236837)) (node (lf 9224371956933029675162) (lf 8560199080687033729084) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 9445872513900345000124)) (node (node (lf 44531361882121) (lf 116562057658446) (lf 44531361882121) (lf 44531361882121)) (node (lf 139100905906333) (lf 6936606350433440595976) (lf 139100905906333) (lf 139100905906333)) (lf 7047258149) (lf 3359007)) (node (node (lf 51131384569869) (lf 105012755857420) (lf 51131384569869) (lf 51131384569869)) (node (lf 14832771213) (lf 936849882931986452) (lf 14832771213) (lf 14832771213)) (lf 1957999) (lf 3162467)) (node (node (lf 3020251149) (lf 936853736860024868) (lf 3020251149) (lf 3020251149)) (node (lf 64327135158293) (lf 7969930278730879074340) (lf 64327135158293) (lf 64327135158293)) (lf 9150697582724241866934) (lf 119857237147676))) (node (node (node (lf 9731907717) (lf 123159530176596) (lf 9731907717) (lf 9731907717)) (node (lf 4362543159) (lf 891820491177246788) (lf 4362543159) (lf 4362543159)) (lf 14832853205) (lf 2023615)) (node (node (lf 12013723795) (lf 138553095848026) (lf 12013723795) (lf 12013723795)) (node (lf 96718788228421268288241696) (lf 7231862344203410636812) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (lf 7047274567) (lf 3424567)) (node (node (lf 1826971) (lf 1004413776973873164) (lf 1826971) (lf 1826971)) (node (lf 8781650092566125297862) (lf 1098993765584617492) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 17248952553) (lf 3219847)) (node (node (lf 12684992653) (lf 1004406082137194534) (lf 12684992653) (lf 12684992653)) (node (lf 121510599237829) (lf 8117414160427787976742) (lf 121510599237829) (lf 121510599237829)) (lf 141303956283609) (lf 113260167282716)))) (node (node (node (node (lf 1204357) (lf 105564659515436) (lf 1204357) (lf 1204357)) (node (lf 7583834129) (lf 1044957720505810986) (lf 7583834129) (lf 7583834129)) (node (lf 9076798002144061571222) (lf 9003001997752602951730) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 16980599027)) (node (node (lf 9887652997285959254020) (lf 113261241024556) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 7010609527555859234970) (lf 1099000917913403462) (lf 7010609527555859234970) (lf 7010609527555859234970)) (lf 70925010313305) (lf 17249018049)) (node (node (lf 14563860617) (lf 122606687084582) (lf 14563860617) (lf 14563860617)) (node (lf 126458200178887) (lf 8117396131735627300876) (lf 126458200178887) (lf 126458200178887)) (lf 1117024664621465828) (lf 3195211)) (node (node (lf 1324114369164197927) (lf 122608163454996) (lf 1324114369164197927) (lf 1324114369164197927)) (node (lf 63227757764691) (lf 7674647265562168016932) (lf 63227757764691) (lf 63227757764691)) (lf 68727597867093) (lf 136349106503696))) (node (node (node (lf 9463472261) (lf 1490998) (lf 9463472261) (lf 9463472261)) (node (lf 4094058517) (lf 1004423675128807474) (lf 4094058517) (lf 4094058517)) (node (lf 16711950553) (lf 9002920936257845018680) (lf 16711950553) (lf 16711950553)) (lf 14020102025498824769596)) (node (node (lf 5301985295) (lf 8043735274921919152174) (lf 5301985295) (lf 5301985295)) (node (lf 8389107757) (lf 1044957723190165586) (lf 8389107757) (lf 8389107757)) (lf 942183) (lf 3326217)) (node (node (lf 14698111123) (lf 1004410478170505224) (lf 14698111123) (lf 14698111123)) (node (lf 1053962173398212746) (lf 945846087204503572) (lf 1053962173398212746) (lf 1053962173398212746)) (lf 16980517099) (lf 3539287)) (node (node (lf 102815948431499) (lf 1004396186398179364) (lf 102815948431499) (lf 102815948431499)) (node (lf 1089990970819895442) (lf 7674692301558441803812) (lf 1089990970819895442) (lf 1089990970819895442)) (lf 8121147479) (lf 8265096187314162008080))) (node (node (node (lf 11208351879) (lf 1736788) (lf 11208351879) (lf 11208351879)) (node (lf 31339772796967) (lf 1099000916973879352) (lf 31339772796967) (lf 31339772796967)) (node (lf 68725987057755) (lf 8560235113882099269700) (lf 68725987057755) (lf 68725987057755)) (lf 115457138689183988937637950)) (node (node (lf 114908697059465) (lf 131955220676686) (lf 114908697059465) (lf 114908697059465)) (node (lf 9298023808194401632412) (lf 7674584199774221926408) (lf 9298023808194401632412) (lf 9298023808194401632412)) (lf 1908965) (lf 3178789)) (node (node (lf 121508719730829) (lf 1004393985764278284) (lf 121508719730829) (lf 121508719730829)) (node (lf 1613965) (lf 972880879511109652) (lf 1613965) (lf 1613965)) (lf 16175194343) (lf 3309929)) (node (node (lf 3020201997) (lf 1004421475165995044) (lf 3020201997) (lf 3020201997)) (node (lf 48933972254741) (lf 8117513238520078680100) (lf 48933972254741) (lf 48933972254741)) (lf 66528306077785) (lf 138548935098396))) (node (node (node (lf 5033271307) (lf 123159664394326) (lf 5033271307) (lf 5033271307)) (node (lf 12953526455) (lf 936856487451033668) (lf 12953526455) (lf 12953526455)) (lf 139103322218709) (lf 9445859000902036996286)) (node (node (lf 14161436819) (lf 136355548954736) (lf 14161436819) (lf 14161436819)) (node (lf 140750441922748) (lf 7748371178268217606156) (lf 140750441922748) (lf 140750441922748)) (lf 16577798375) (lf 3350935)) (node (node (lf 1564815) (lf 1004421473555382284) (lf 1564815) (lf 1564815)) (node (lf 1712209) (lf 1098999263142838292) (lf 1712209) (lf 1712209)) (lf 7852679251) (lf 3539325)) (node (node (lf 7449468967) (lf 1004417077253636134) (lf 7449468967) (lf 7449468967)) (node (lf 9003002018649834406084) (lf 7453331375972059414570) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 136905641107641) (lf 123155772080156)))) (node (node (node (node (lf 80273610948740) (lf 131952938975276) (lf 80273610948740) (lf 80273610948740)) (node (lf 133602945163411) (lf 860290894866645042) (lf 133602945163411) (lf 133602945163411)) (node (lf 53332287348821) (lf 7674728341350577111096) (lf 53332287348821) (lf 53332287348821)) (lf 16846315739)) (node (node (lf 9731940491) (lf 131952938975276) (lf 9731940491) (lf 9731940491)) (node (lf 1548349) (lf 1044946177043005514) (lf 1548349) (lf 1548349)) (lf 106389051217826615441096736) (lf 9482761497348356702400)) (node (node (lf 14497022102) (lf 860264503768612872) (lf 14497022102) (lf 14497022102)) (node (lf 1035945575865442438) (lf 7453331359479384997900) (lf 1035945575865442438) (lf 1035945575865442438)) (lf 136355549880548) (lf 3457359)) (node (node (lf 126456052433063) (lf 122609103093780) (lf 126456052433063) (lf 126456052433063)) (node (lf 120410953392339) (lf 9002812838871671652388) (lf 120410953392339) (lf 120410953392339)) (lf 112434676557187077582389332) (lf 95667175669776))) (node (node (node (lf 13221798021) (lf 105565599039546) (lf 13221798021) (lf 13221798021)) (node (lf 7852154901) (lf 1099000916571226162) (lf 7852154901) (lf 7852154901)) (node (lf 67626206978131) (lf 9002947957855609290808) (lf 67626206978131) (lf 67626206978131)) (lf 139105067049149)) (node (node (lf 13892722831) (lf 113262583201856) (lf 13892722831) (lf 13892722831)) (node (lf 106115557187741) (lf 1044957723592818776) (lf 106115557187741) (lf 106115557187741)) (lf 1925349) (lf 3293453)) (node (node (lf 8043618171440365453450) (lf 936853734980976648) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1663173) (lf 1098968476816801812) (lf 1663173) (lf 1663173)) (lf 16980517093) (lf 3318163)) (node (node (lf 837765199746654346) (lf 860290893927120932) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 48933972369477) (lf 9002857874867945439268) (lf 48933972369477) (lf 48933972369477)) (lf 16712130791) (lf 95667980976156))) (node (node (node (lf 13356032135) (lf 1966192) (lf 13356032135) (lf 13356032135)) (node (lf 101717107859607) (lf 1004413780195098684) (lf 101717107859607) (lf 101717107859607)) (node (lf 68725718605853) (lf 9003056050843736145988) (lf 68725718605853) (lf 68725718605853)) (lf 2105567)) (node (node (lf 114358941237388) (lf 123159530176596) (lf 114358941237388) (lf 114358941237388)) (node (lf 516155) (lf 8560136001704948105224) (lf 516155) (lf 516155)) (lf 2007269) (lf 3309861)) (node (node (lf 990895282651873420) (lf 1004403881369075724) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 44535523139655) (lf 972885277557686292) (lf 44535523139655) (lf 44535523139655)) (lf 16040911023) (lf 3277173)) (node (node (lf 95119232770189) (lf 1044957720103157796) (lf 95119232770189) (lf 95119232770189)) (node (lf 64327672045589) (lf 9003001990056021557284) (lf 64327672045589) (lf 64327672045589)) (lf 113643749955258445950943320) (lf 6862972507520915324956))) (node (node (node (lf 11476770955) (lf 131956428636256) (lf 11476770955) (lf 11476770955)) (node (lf 136352328261814) (lf 1004423676336767044) (lf 136352328261814) (lf 136352328261814)) (lf 14832803997) (lf 8658067553)) (node (node (lf 10182981046450943836164) (lf 8265123242996786741326) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 178126521409540) (lf 9002749775282748817420) (lf 178126521409540) (lf 178126521409540)) (lf 16040911015) (lf 3522881)) (node (node (lf 4362346525) (lf 1098983321835044876) (lf 4362346525) (lf 4362346525)) (node (lf 62128917192721) (lf 6567806592340562624548) (lf 62128917192721) (lf 62128917192721)) (lf 7718199347) (lf 3441023)) (node (node (lf 1071961176664260774) (lf 1044957720237375526) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1098999269653364932) (lf 8117504234619358806058) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 9445854497302812360920) (lf 7896134290838605381660)))) (node (node (node (node (lf 2483101701) (lf 105564793733166) (lf 2483101701) (lf 2483101701)) (node (lf 133053122240658) (lf 891817741525762098) (lf 133053122240658) (lf 133053122240658)) (node (lf 1549291054346977364) (lf 7674737348549831868472) (lf 1549291054346977364) (lf 1549291054346977364)) (lf 9298289549712696230074)) (node (node (lf 10537279629) (lf 9298113870836938735660) (lf 10537279629) (lf 10537279629)) (node (lf 8389107771) (lf 1004421478118785104) (lf 8389107771) (lf 8389107771)) (lf 123709890961617) (lf 3219847)) (node (node (lf 3959660571) (lf 860277697908342792) (lf 3959660571) (lf 3959660571)) (node (lf 58829174300683) (lf 8117504218126684389388) (lf 58829174300683) (lf 58829174300683)) (lf 7181262891) (lf 3162451)) (node (node (lf 1400875) (lf 122610042732564) (lf 1400875) (lf 1400875)) (node (lf 120410819158163) (lf 7674674287159932289060) (lf 120410819158163) (lf 120410819158163)) (lf 139104933028053) (lf 113259361976336))) (node (node (node (lf 2617319431) (lf 1572928) (lf 2617319431) (lf 2617319431)) (node (lf 3825508373) (lf 1004411580903374904) (lf 3825508373) (lf 3825508373)) (node (lf 104576584825608357357961242) (lf 7674728343549600366652) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 16980549853)) (node (node (lf 13892968591) (lf 8855365002464456196160) (lf 13892968591) (lf 13892968591)) (node (lf 139100906021021) (lf 1099005865245966440) (lf 139100906021021) (lf 139100906021021)) (lf 1990891) (lf 3277077)) (node (node (lf 51129505521677) (lf 1004423672310235144) (lf 51129505521677) (lf 51129505521677)) (node (lf 14832771269) (lf 1044932977064558612) (lf 14832771269) (lf 14832771269)) (lf 2072805) (lf 3473761)) (node (node (lf 1053944579064422538) (lf 891817740586237988) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 64327672045651) (lf 7969885242734605287460) (lf 64327672045651) (lf 64327672045651)) (lf 16577880247) (lf 1277980))) (node (node (node (lf 1188959098322862084) (lf 119860592590926) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 9076653869361651925142) (lf 1004423675799896124) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 68725718556701) (lf 9003002015344788996178) (lf 68725718556701) (lf 68725718556701)) (lf 2056415)) (node (node (lf 3422724115) (lf 131955757547606) (lf 3422724115) (lf 3422724115)) (node (lf 1564855) (lf 6272631652368769122316) (lf 1564855) (lf 1564855)) (lf 16443547813) (lf 3309863)) (node (node (lf 86441664369572614215221262) (lf 1004410478438940684) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 43435743043599) (lf 972891874627551252) (lf 43435743043599) (lf 43435743043599)) (lf 62129856913489) (lf 3449251)) (node (node (lf 11611234445) (lf 860285396503117862) (lf 11611234445) (lf 11611234445)) (node (lf 134704738771155) (lf 7231970444888118886438) (lf 134704738771155) (lf 134704738771155)) (lf 136905775554793) (lf 105563585773596))) (node (node (node (lf 13624500363) (lf 138554572243056) (lf 13624500363) (lf 13624500363)) (node (lf 94905178124558541550600218) (lf 1099000917779185732) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 778331) (lf 8657969249)) (node (node (lf 1237127) (lf 9150593983432754987092) (lf 1237127) (lf 1237127)) (node (lf 15369674949) (lf 7674611223571009454092) (lf 15369674949) (lf 15369674949)) (lf 9076870068535266164902) (lf 3227973)) (node (node (lf 6510092321) (lf 105014500835348) (lf 6510092321) (lf 6510092321)) (node (lf 132505178595473) (lf 7305676355290286866468) (lf 132505178595473) (lf 132505178595473)) (lf 16443662515) (lf 95667175669776)) (node (node (lf 3154485265) (lf 1004400584847409194) (lf 3154485265) (lf 3154485265)) (node (lf 65426915254343) (lf 7969840214434912895026) (lf 65426915254343) (lf 65426915254343)) (lf 9445854497302006923448) (lf 9150539909450900865052))))) (node (node (node (node (node (lf 1161938600137375748) (lf 95669054717996) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 4362444817) (lf 936853737262678058) (lf 4362444817) (lf 4362444817)) (node (lf 103367511432038939215151126) (lf 8117540267814424346674) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 8255332443)) (node (node (lf 9887580933094851559428) (lf 105564659515436) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 138001394393259) (lf 1044943978019749958) (lf 138001394393259) (lf 138001394393259)) (lf 1827031) (lf 17249050817)) (node (node (lf 12282159239) (lf 122604673818632) (lf 12282159239) (lf 12282159239)) (node (lf 1468229558850871302) (lf 7305739392490930634764) (lf 1468229558850871302) (lf 1468229558850871302)) (lf 136905372803303) (lf 3211591)) (node (node (lf 15302172804) (lf 122607492284436) (lf 15302172804) (lf 15302172804)) (node (lf 1080987069898670224) (lf 9002776810074652622884) (lf 1080987069898670224) (lf 1080987069898670224)) (lf 16309182643) (lf 119856431841296))) (node (node (node (lf 2483200005) (lf 136351119769646) (lf 2483200005) (lf 2483200005)) (node (lf 3825623061) (lf 1004418177570586674) (lf 3825623061) (lf 3825623061)) (node (lf 16711885015) (lf 7748542339243313807416) (lf 16711885015) (lf 16711885015)) (lf 114852675792889672658288700)) (node (node (lf 5301739535) (lf 105564793733166) (lf 5301739535) (lf 5301739535)) (node (lf 68723839311917) (lf 972892981051457618) (lf 68723839311917) (lf 68723839311917)) (lf 843877) (lf 3211529)) (node (node (lf 12550643867) (lf 1004403881100640264) (lf 12550643867) (lf 12550643867)) (node (lf 14698537163) (lf 891802890870751252) (lf 14698537163) (lf 14698537163)) (lf 16040943787) (lf 3408215)) (node (node (lf 10994736881380184383498) (lf 860278799299035172) (lf 10994736881380184383498) (lf 10994736881380184383498)) (node (lf 1089990970954121427) (lf 7231970443788607258660) (lf 1089990970954121427) (lf 1089990970954121427)) (lf 1117027414004498644) (lf 138548129792016))) (node (node (node (lf 10134560903) (lf 136352327729216) (lf 10134560903) (lf 10134560903)) (node (lf 7852236821) (lf 1004421476508172344) (lf 7852236821) (lf 7852236821)) (node (lf 9224371956933029609626) (lf 8560226102284798001212) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 1056891)) (node (node (lf 5435957261) (lf 117661569302606) (lf 5435957261) (lf 5435957261)) (node (lf 864795044787617948) (lf 738665108095533064) (lf 864795044787617948) (lf 864795044787617948)) (lf 7852564549) (lf 3440927)) (node (node (lf 85837127663781805736280084) (lf 122604941901836) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1712269) (lf 945857082320945172) (lf 1712269) (lf 1712269)) (lf 7584211023) (lf 3309923)) (node (node (lf 33538124898341) (lf 1004417077119418404) (lf 33538124898341) (lf 33538124898341)) (node (lf 64327672078421) (lf 8117504231320823922724) (lf 64327672078421) (lf 64327672078421)) (lf 2039929) (lf 123155772080156))) (node (node (node (lf 79174032212100) (lf 131955623329876) (lf 79174032212100) (lf 79174032212100)) (node (lf 8120639543) (lf 1004411581708681284) (lf 8120639543) (lf 8120639543)) (lf 14832853149) (lf 1958111)) (node (node (lf 14161207443) (lf 131956428636256) (lf 14161207443) (lf 14161207443)) (node (lf 141300197728441) (lf 7305649320498383061004) (lf 141300197728441) (lf 141300197728441)) (lf 7047274535) (lf 3506487)) (node (node (lf 1237135) (lf 936853735249412108) (lf 1237135) (lf 1237135)) (node (lf 8781650092566125297806) (lf 990910671452045332) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 16175145169) (lf 3375485)) (node (node (lf 846771849111306380) (lf 1004410480183771174) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 134705007239381) (lf 8560136018197622521894) (lf 134705007239381) (lf 134705007239381)) (lf 141303956283577) (lf 116558702215196)))) (node (node (node (node (lf 1138823) (lf 1409068) (lf 1138823) (lf 1138823)) (node (lf 1466419) (lf 1098983323848310826) (lf 1466419) (lf 1466419)) (node (lf 9076798002144061472918) (lf 9003056040948131495986) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 16980599019)) (node (node (lf 9887652997286160605188) (lf 117659287601196) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 9224227824150620029082) (lf 1004418179181199434) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 53332555800609) (lf 17248952545)) (node (node (lf 14564139145) (lf 122608834625599) (lf 14564139145) (lf 14564139145)) (node (lf 117661570228358) (lf 9002839847275296391180) (lf 117661570228358) (lf 117661570228358)) (lf 131957033582820) (lf 3244363)) (node (node (lf 1324114368627269638) (lf 107764957872148) (lf 1324114368627269638) (lf 1324114368627269638)) (node (lf 12470404365078758055954) (lf 7969795170742057713700) (lf 12470404365078758055954) (lf 12470404365078758055954)) (lf 8389599349) (lf 138548129792016))) (node (node (node (lf 11074084997) (lf 123157516910646) (lf 11074084997) (lf 11074084997)) (node (lf 7852236851) (lf 1044940128856637490) (lf 7852236851) (lf 7852236851)) (node (lf 1117015867454570708) (lf 7748569360841078079544) (lf 1117015867454570708) (lf 1117015867454570708)) (lf 16980599029)) (node (node (lf 9731956875) (lf 8855301948771138011194) (lf 9731956875) (lf 9731956875)) (node (lf 8389107741) (lf 1098993770618060882) (lf 8389107741) (lf 8389107741)) (lf 942187) (lf 3178765)) (node (node (lf 12550627467) (lf 891817738707189768) (lf 12550627467) (lf 12550627467)) (node (lf 14027415749) (lf 972867685371379732) (lf 14027415749) (lf 14027415749)) (lf 1974507) (lf 3277145)) (node (node (lf 129205167038635) (lf 860285396368900132) (lf 129205167038635) (lf 129205167038635)) (node (lf 1089990970954113170) (lf 7969840206738331500580) (lf 1089990970954113170) (lf 1089990970954113170)) (lf 8121147447) (lf 9298113855443775946768))) (node (node (node (lf 13355835527) (lf 1753174) (lf 13355835527) (lf 13355835527)) (node (lf 93696104730989123407855638) (lf 882810542942093372) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 53332555816989) (lf 9002956971651933814852) (lf 53332555816989) (lf 53332555816989)) (lf 2105595)) (node (node (lf 114908697043081) (lf 136353267253326) (lf 114908697043081) (lf 114908697043081)) (node (lf 1135011022429847708) (lf 6936723444023752441864) (lf 1135011022429847708) (lf 1135011022429847708)) (lf 16443580645) (lf 3195173)) (node (node (lf 103364630364300) (lf 860280996711710732) (lf 103364630364300) (lf 103364630364300)) (node (lf 1810573) (lf 990895278289027092) (lf 1810573) (lf 1810573)) (lf 16175194319) (lf 3342697)) (node (node (lf 4094009357) (lf 990896932388569124) (lf 4094009357) (lf 4094009357)) (node (lf 64327403610133) (lf 8117540260117842952228) (lf 64327403610133) (lf 64327403610133)) (lf 66528306077753) (lf 7084324429206577840156))) (node (node (node (lf 5033517067) (lf 123159932829786) (lf 5033517067) (lf 5033517067)) (node (lf 136902151184567) (lf 1004417079266902084) (lf 136902151184567) (lf 136902151184567)) (lf 16980386013) (lf 2105473)) (node (node (lf 945853788618670227) (lf 138554572243056) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 140750441922744) (lf 7969732107153134878732) (lf 140750441922744) (lf 140750441922744)) (lf 15638257863) (lf 3375425)) (node (node (lf 1826959) (lf 1004423672578670604) (lf 1826959) (lf 1826959)) (node (lf 62128917192783) (lf 1099005860212703252) (lf 62128917192783) (lf 62128917192783)) (lf 7852679219) (lf 3359103)) (node (node (lf 96218744414351) (lf 1004418176765280294) (lf 96218744414351) (lf 96218744414351)) (node (lf 990910679573217476) (lf 7674692304856976687146) (lf 990910679573217476) (lf 990910679573217476)) (lf 141303956185305) (lf 131951865233436)))) (node (node (node (node (lf 1089541) (lf 136350985551916) (lf 1089541) (lf 1089541)) (node (lf 133603213598867) (lf 1004406082942500914) (lf 133603213598867) (lf 133603213598867)) (node (lf 66526426882133) (lf 7748515317645549535288) (lf 66526426882133) (lf 66526426882133)) (lf 16846315707)) (node (node (lf 10537246859) (lf 136350985551916) (lf 10537246859) (lf 10537246859)) (node (lf 4362575931) (lf 1044957722653294666) (lf 4362575931) (lf 4362575931)) (lf 106390194929471084095537184) (lf 3162371)) (node (node (lf 118759605059720) (lf 1004379691844468744) (lf 118759605059720) (lf 118759605059720)) (node (lf 1663051) (lf 7674692288364302270476) (lf 1663051) (lf 1663051)) (lf 1925227) (lf 3211601)) (node (node (lf 126455515504774) (lf 122609505796116) (lf 126455515504774) (lf 126455515504774)) (node (lf 133605092925651) (lf 6936804524210208047140) (lf 133605092925651) (lf 133605092925651)) (lf 139104933028083) (lf 7822257235954015617040))) (node (node (node (lf 1105927) (lf 1523770) (lf 1105927) (lf 1105927)) (node (lf 4094107685) (lf 1004406083345154104) (lf 4094107685) (lf 4094107685)) (node (lf 51133398278171) (lf 9002956965054864048184) (lf 51133398278171) (lf 51133398278171)) (lf 17249050869)) (node (node (lf 11745222795) (lf 123158187999296) (lf 11745222795) (lf 11745222795)) (node (lf 139101174472891) (lf 1099000919121363032) (lf 139101174472891) (lf 139101174472891)) (lf 1990885) (lf 3326221)) (node (node (lf 1286173) (lf 1004417075240370184) (lf 1286173) (lf 1286173)) (node (lf 13624713357) (lf 846774590507466772) (lf 13624713357) (lf 13624713357)) (lf 1974501) (lf 3375457)) (node (node (lf 1053944579064430763) (lf 1004406082002976804) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 64327403610195) (lf 7674728330355460833316) (lf 64327403610195) (lf 64327403610195)) (lf 16712130775) (lf 100066027552796))) (node (node (node (lf 1122313) (lf 2031736) (lf 1122313) (lf 1122313)) (node (lf 135802102669479) (lf 1004418178241675324) (lf 135802102669479) (lf 135802102669479)) (node (lf 68725987057749) (lf 9002983999846767853648) (lf 68725987057749) (lf 68725987057749)) (lf 2105535)) (node (node (lf 114358941237384) (lf 136353669906516) (lf 114358941237384) (lf 114358941237384)) (node (lf 516151) (lf 738667307118788620) (lf 516151) (lf 516151)) (lf 1876165) (lf 3326245)) (node (node (lf 120958896808076) (lf 860290892316508172) (lf 120958896808076) (lf 120958896808076)) (node (lf 61028331806795) (lf 990899676335603732) (lf 61028331806795) (lf 61028331806795)) (lf 16040714415) (lf 3252619)) (node (node (lf 11611234469) (lf 1098983323445657636) (lf 11611234469) (lf 11611234469)) (node (lf 64327135043605) (lf 9003056033251550101540) (lf 64327135043605) (lf 64327135043605)) (lf 113643749955258445950812216) (lf 8043618171436002656284))) (node (node (node (lf 11476787339) (lf 136354475212896) (lf 11476787339) (lf 11476787339)) (node (lf 1531963) (lf 1044942878508122180) (lf 1531963) (lf 1531963)) (lf 9298167940976811344028) (lf 8658067521)) (node (node (lf 5838659603) (lf 8265123246295321624660) (lf 5838659603) (lf 5838659603)) (node (lf 178127595151364) (lf 6936723446222775697420) (lf 178127595151364) (lf 178127595151364)) (lf 16577781959) (lf 3547567)) (node (node (lf 6509830173) (lf 1099000914021089292) (lf 6509830173) (lf 6509830173)) (node (lf 1513271052884099088) (lf 6789167521225479897124) (lf 1513271052884099088) (lf 1513271052884099088)) (lf 16577896691) (lf 3506559)) (node (node (lf 1071961176664260750) (lf 1098983323579875366) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1098999269854716100) (lf 6936804531906789441586) (lf 1098999269854716100) (lf 1098999269854716100)) (lf 9445854497302812360888) (lf 8043708243428550230044)))) (node (node (node (node (lf 4630585349) (lf 1425454) (lf 4630585349) (lf 4630585349)) (node (lf 133053390676114) (lf 1004411580500721714) (lf 133053390676114) (lf 133053390676114)) (node (lf 1549304248486510676) (lf 7748524324844804292664) (lf 1549304248486510676) (lf 1549304248486510676)) (lf 2072701)) (node (node (lf 11611021453) (lf 8265123224305089069100) (lf 11611021453) (lf 11611021453)) (node (lf 68723570860061) (lf 1004423677142073424) (lf 68723570860061) (lf 68723570860061)) (lf 1013431976714764496) (lf 3285391)) (node (node (lf 6107144219) (lf 1004392885984198664) (lf 6107144219) (lf 6107144219)) (node (lf 1486246157188972619) (lf 765702099425329172) (lf 1486246157188972619) (lf 1486246157188972619)) (lf 1958123) (lf 3227987)) (node (node (lf 32438747504683) (lf 122610311200788) (lf 32438747504683) (lf 32438747504683)) (node (lf 133604958691475) (lf 7748461263454904713252) (lf 133604958691475) (lf 133604958691475)) (lf 136905641205973) (lf 117657408552976))) (node (node (node (lf 4764803079) (lf 116561118134336) (lf 4764803079) (lf 4764803079)) (node (lf 7852204069) (lf 1004413779926663224) (lf 7852204069) (lf 7852204069)) (node (lf 138003407855771) (lf 8560172059089269456956) (lf 138003407855771) (lf 138003407855771)) (lf 16980549821)) (node (node (lf 7600842263877932630150) (lf 8043735284817523802176) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 106115557073053) (lf 1099005867393450088) (lf 106115557073053) (lf 106115557073053)) (lf 133056612319460) (lf 3326229)) (node (node (lf 33537050976269) (lf 1044940126038065160) (lf 33537050976269) (lf 33537050976269)) (node (lf 1712325) (lf 1098976173398310932) (lf 1712325) (lf 1712325)) (lf 1876141) (lf 3490145)) (node (node (lf 1417261) (lf 1004411579561197604) (lf 1417261) (lf 1417261)) (node (lf 51132995624981) (lf 8117459195324550135844) (lf 51132995624981) (lf 51132995624981)) (lf 16577781975) (lf 113260167282716))) (node (node (node (lf 145136138895364) (lf 136353267253326) (lf 145136138895364) (lf 145136138895364)) (node (lf 9076653869361651826838) (lf 1044957721713770556) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 12839366271999406669852) (lf 9003056058540317540434) (lf 12839366271999406669852) (lf 12839366271999406669852)) (lf 2056383)) (node (node (lf 5570207763) (lf 136353804124246) (lf 5570207763) (lf 5570207763)) (node (lf 1564847) (lf 6567779557548658819084) (lf 1564847) (lf 1564847)) (lf 15369543845) (lf 3162411)) (node (node (lf 1269911) (lf 891817738975625228) (lf 1269911) (lf 1269911)) (node (lf 100949364644900102929465358) (lf 1098992666072973332) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 7584161873) (lf 3506553)) (node (node (lf 103915460010125) (lf 1004400584578973734) (lf 103915460010125) (lf 103915460010125)) (node (lf 121510330785989) (lf 7453331373773036159014) (lf 121510330785989) (lf 121510330785989)) (lf 136905775456473) (lf 8043645193033766928412))) (node (node (node (lf 7453250302387237781643) (lf 138555109113976) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 103916399648939) (lf 1004413780866187334) (lf 103916399648939) (lf 103916399648939)) (lf 778327) (lf 8657838145)) (node (node (lf 1499287) (lf 9298167936022699835476) (lf 1499287) (lf 1499287)) (node (lf 14295801989) (lf 7969759128750899150860) (lf 14295801989) (lf 14295801989)) (lf 1908841) (lf 3260741)) (node (node (lf 1351717) (lf 122606686879764) (lf 1351717) (lf 1351717)) (node (lf 16175079633) (lf 7453250307880231714852) (lf 16175079633) (lf 16175079633)) (lf 16577880275) (lf 100065222246416)) (node (node (lf 7583686701) (lf 1004403883382341674) (lf 7583686701) (lf 7583686701)) (node (lf 48934106488855) (lf 8117414167024857743410) (lf 48934106488855) (lf 48934106488855)) (lf 9445854496202495295672) (lf 8265123215508996046876))))))
set_option maxRecDepth 524288 in
private def p22142 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3b42c3821e842b0b7410a475785ba33ca3a9c2df19c51d061e58c508e6b19ec660447d890a3462090c47d02411c9600f8cde85cb120c65f42d385a60b9237bc51d19611af626286bc893311ec24c448185a631821afc48106bd1b1e37b86c68deb1bdc37a46eb8dee1baa0aec74102b91bb63a08724800f1bb400346d78dda1b5a35bc6ed0d6d1ab637686ac8d431cd435046b58e6a1ad238ac7530e291ca63ae87288eab1dac3b447318ed61cc2365c7710d951a8e3b886a28e271dc438946e98ee21ba2371c7710dc51d463a887548e671d44399472f8ea21cba38cc7570e311c3e3ab870e8d631d5c35847178eca1c5a258c76309611a5e3b186968e3b1d8c38e464d8ee619323a3c7770c991d163ba864c8d971dbc32644b18e8a12c2364c74709610576364815c8d8f1b2c0ae46c58d8e0572351c6c502b9001e35180068d431a84003469b8d36001a34bc697000d1b060bb847b09321ce43b586c1023a051c3b486050c4e1cdc3b886e9046a09ee16a827a84fb0b5413e440588fe1012203c47f080d102623f840886c312041b0449788f6125a249c47b0925125623d849496ab05f45aa4cf785b233da66dc48719b5069e28e81a6992b161c6574c6585aa32521cdc48507351c3616f870c88d311a46324bb989a62ee20fac2df03e90dae244836a88831214220436589120d921b4c48906d1097e16e825e84c30b74130429385b60a4a146c2db051910462438410881f121c207440d890e103212dc2dd04b5097616e825c8b570b6c2d542eb85b20baa250c483094111162428444888712142214447890a111a24fc483093d128e24184a296c309c45b04d0389b2340a63dc48718f5320616e8c809a4b035c691c04d032d07de0c9819909ea07da690c02905f134260808d0902251cae3a0872a8dcb1d7437245358326065400484b3030d14b62968535097d347e02a84fb0629312605c80b700292d8616e85b901fe09725aac47b0cfe125a1e5cb55076e0f3c1e58b5296ab2d841e283c116a92d865b083d71891347616f80b30e19346e0178cfd09660622625c3c5189531361eb83c51899346609880af02e11b0e26685108c1705dc3a18147087b1bdc36141218242182c1c5843c893711ec24d4d1780620c0268ac487090610ba689c4f10a2134462a6854b097d343e39d875b8eba1d6a686c47b02ee116424b4d0b89e2143262ec4df199131465ad8c510772313a629cb6d18a60f0c62e4d058b0e3412684c487105633f42df840e9a0f269455883c314f9341607683aa9a0700cc0f18188851f0b6c1474d0182d6044267fccf919fb01240cc4cfb890a121c1d34cf989f213d43364cf78d0e0baa67ac4e5007e141402f86ab8e9a1cd43554cf381fe097a678c4ef062133be278819485230b6c148461385b6184c1484ced824e0552675c52b00fa06ea674c6710b1e189a0fcc2df03f10ba616c82e899cf13740c44ce589861412671c1f519c315542a984be883f0fec20f42ef8d260bba66fc4c305f1337632c864f0bf9336e080840c99b3057c08941a780de069a66bc1df194533562d2857b07dd1c0639a870099a7137c01a818699a313742d14ccf8066060a666c4d50c7e168a665c64107ce169235fc6ed0d7d332601a8188998f12e425d861c905713ec4154cc581e6051a661c4cd09e21832660c41b092d32fe3498381094532f634982ec997702cc06a46778d0e0bb2172c67705c932e630686810cd932de2448487062932d634984a4996717842f8866c996301bc0d24caf81da0eba127c2d7049d32b600f82f71957016c654c6a70df5329e2698188994b007c17b4215802a041c10a825c994700cc0c44ca182da034a64fc7390c1f1dac360460d8c1e183425f4c9d8166035a64dc2d90d1a09bc1774c9985b20bba1b3c489017a0d9a1cdc6150736111264bc6f30e7f1d0439f4c958c16048413d4c93890a0b6c30d866c9923161c076821c991f02cc0684c8d89d2010c1844c8b80f212e40de8c8982560052643c18100ba1b3c353c7650d4d321606780668d3b00fc02f45ff8df600fc34e86a700bd17ee2ff86510bf5320e34c86f88d7b07040c0469f8dfe1a7c35e80f49903170c084825c85f7131c01483d705f531fe2b285610cd931f62c2861b043d31ee2e18109081931e63a886bc98ef17742f1866c8e1b15440fc45ef89a60612252c4830949177e2ef85ef0cd90956278825500a301440cc46d98e1a1b621b3c55706cd31d616f81f68e1712241b347058ec61c2a34cc6990e0900060008c7389ce063a386c7630e911b7e3b186de8e0f1c1c3864c71820205c2390c69f0e4131be27283068e971a743a547078d3a1c1a36dc7650db52ee626784d1177107ce16f81f298db1b6c3b286e098d71d8c36c4c6989ce1412083c10702060052633c0fd01f60052176c2d905d931963088129088920ce266856a905701540cc45ab856a0bb22d2c5ab096e1692132c82b04d60994419482b908e099c4154bfb8982173c2ca422384462fec6324b1b960a2b8c1198b1a97f7319c5da82251801088e5fd823b044608dc5ca4c67845208fc5c54c6598ca2fee5fd822f048a2e225fdcba504562fea632cb9717ee08cc6094c638cae1954563c04d00a205c2560cc631582006400e8ad69583318c56380231581318e00d8021004e2b0a630c17d05c9) (q (ReplayFast.packedGroup 6 0x229e102820d114d14d629a897c923b0bc4677897d1bf21b3c4de891d007e28aa655c97d037e06d40e681c119560d344a74de1899e0fa41804cef85ba25f416f8cee94570bdc38186ad00ba28ac0648347138932ae0df81c1036a280a110c0df05b60b746f982210afa2aba517c06b00da280c7008a689457030c4a44a25803e32ac17c4a1d83ce27ee29281bc93c337840c0480d8ace142a0dac2db05ba0b7c0db8df7036914d616e82df0a691b3e36784c5098626e2367ca770996274a0e3c80704022032042ce07010a26e450c8231131d021670381c7135e02144eb823512f102166fc81c7137a381c4d78dc7123a00fc00f82db05b225e406e822d136a18fc16582c9026e06fc0ed81e51356252403580c30d2e1abc04241c785b60b640158e09038e08ac11889a309aa1b3c4c582c9037e060436a870113c20b7416f85a909760652367c63f1315071e7038df91466287451781c700561b3c0c041c785b60b640df8d5513f6071c6e98a148d9f135436a86cf0e021d2c17c89f70762171c2d385a50af618f451283bb14553826703823304922612703c2db05ba0b7c10d8219097600440cd4a8b85b60b7453d8deb1431287616d82dd143a37ac5454e0580ea06f2701c06b0111380616d82df0a5601f40de4dff8a3a0c8a6fec7210e1137ee334865706da15ac0b6836912e2257c4b183550abe1ea232fc65f02c60f8c1f584449bf30b7416f84fb00aa066a6fbc4b9001e066a6fac04b062537ce16d82dd01da161c1104df18da2022226fc03509be0c026f7c0350601355616d82df1aa937b61c180d49bd715f410d4de980d602326f3c4dd1bcb07840c446d18d621b426f1c4cf0b4d378636a870105ed376631e85a49b93139401f830893ef139467249e187620be24eec57501c60e424d3c4db07d2345a4bec97d1b9227724bec9e1134e08c44be49e193c227dc6ec897c9bbf0b6c16e821b0432377625b8ddb801a061a6eccdc9046a27726ebc4bb0d85375620981129ba718fc1644dd189a2345a6e7c4d3030e00bc08849e19b9227740b482dd05b213744be8187044e00bc4f082750bda044a6e6c02f1b9713740c34dc985b60b7410d8219096e15f4006897d030e27dc12489a69b8f0b7416f8dc58092064a3b2c37d0ec91e8e15282d285ab0b5430286ca86e737146e388cb06e61e8a6e3c37506de1e726e2c7a5119a0dc44734d4d805616161798d4d03010e9625d8311074a10422c0c5850b01370e5a28c3504922e726bfc015189235fa251c68f070a128a6e0c3850d1e12921afc1010225029e0bd80a706be126a0aac09d02a932a601e801f00be32a417a4dbf8266186c2224d918cea36426dec0af1acb02c400a4123824a048c309c0651ac90aee15d86129b7717041304db9857e0bb2631c65318c607e26dbc381193936d626582f88eeb1dd43164dab8d1a3262476cdab11d9327e1b787ee8e7f327c24b41598b5a36b43af873f0e56126c0ac84069b67113422d87d09b6304242084daf8c061dda6d6c5ad0bad03ae07580e702e1186632786170c3220cc25f4d9788ea349c6cb80149b570dbc4674da98aae02f41b44d8781f2361a6d3c0751b4536966bc82f69b4714940dc45158afa169a289c51309661452373c0f90b620574373824e9b4300b40524d9f872a103238ac715025a08626cec4d50b45366e01e81909b17155c6c5471599221c5410d4d99896e335a39ec529037518a630186288e2b1614222435f86be1c5439e4d97824605426cac109081d364e080840e9b23125c3ba86268eef19d43bb4d8f989207e26c6c0a302ad362e05e81f89b1315f4666409788ea057c07e80fb02a2349c04b4d878b62093a6c2c36719d6337a6c1c12d02e1360634984a28c2b18542204149887a0522360c45b0d8135fe0d58c749afb13ec02a83129aaf0acc6ab4cdf817a337a6bdc0890d6e1c0a6bcc5051aef1d2c37d4d5f85b6357a6bac775092d35ce0b080d69ae303fc08a4d6f815e03526b6cd4d05f135ae03280150246053a13ec11d04f935a609181250029359e095817084fb0a7c13e4d6580c600526b1c12902a935862dd866c9abf185c14785818b0219b26aec69105d9356e3a586ce8de71bcc39f849a9ab3116c33a84989aaf0bb40d4864f0ca60a440b0876c84fb181413e4d558a4a06da57ec1cd15f931c62438c708ee31a3c3b84d538d2215aa378c7550de135463278653088e1114675839d189231d2693c0a102a111be342846f1a4d353e0f981f90aa606ea6a6c6d70e050d860b38110813302b41b040938132024c00a4d4b81fe097210bc6170256085c1494d4981661db60d48c74887b10f43b64d4782ce044a6a2c049032d350e2a780b51a83035469fc33b0e151dde3bb84989a7b13640c24d3b8c7e0fda69cc10f193134de099861b088d34d6330840e9a67027c06a4d31816631d2697c02f030d327e64f81489a5b02cc6714d2b899e1442694c6970df1349e1c084a29a3300bc3b74cf38ed6019a671c55118e9337e2ab8c74998300bc65fc4d9030d32c62788cfc98c31344277851098a30e04252464d8eaa19323bbc6290eeb1d5439c42ef85b20bba3b9c09d02a11dc623884a28edf134c0c3476b808a011c0b8450d899a14323b4c15d0e8d1d962a78368812f025c00a4763805e060a3a1c55103e91bae37587428ebb) (ReplayFast.packedGroup 6 0x28ca550c02113412a1e5438abe952b12144694a87837e26845438a7909ae33240e689d4950f0f540a0823505f628c438189cf0d7e2ab4530c0df01e9292e51889cf155928ce17d824914f2091c4ea84d714be00d46f24a07940e2682515c53b06e5281e2438485140e2ab464a8a310912148c1968013046a0ebc2bd8abe940f281c19d8972940f281c4d04a15890a122403e852b0659283e3208476941715f410f4a0781be008419a833914f22ae41e18a05828203d463c86ff05e927ee2438485192a28c411a89a0815702a4055869693af0594681815093a7137465149cf890e121464a49c9890e122455a83fb061a2a224e2c009061d270668189d4936b121c468479f89061224243879f11b60dc446349af870615aa4d5c487109d261601e8cac92c3251c4b08977048e09244d7895892c3251c4b9896112da0f344d585c70052130c17c86fb0e9626124d5c2f1128e26ac4ac8ccd0afa254c11889af92ca252a4d5c947135e251c2438485048608b44a589530afa334431e8caf07dd25864b984c312c225644a3802913560be438186fb0d7e1d2c4c285c71a2a26d44e0897707ce25bc0a180f49383091c4ac49b5890e121406d80df01ba25ac4a98587075d26be26a85a70afa08b44a949ab87620f5c1e1897712d626662bd8cfa92cb078469e49619332130c17b86f90e061bec38e86d70e9626142e38965128e25844bb8d3d0492252a44dc503113601724b2c1bf03c206044a54961890a122431f8ccd1996169425d84bd0af615f44b783b112d6254c071843312ca0cb4198800f12d232dc0da89609347258468f894c933300a44a3498b80960c3a4c2c4c3090e12244fb89611a3e31a44a649818cea18b23b8c37f0ee125f61398c988e6b11ec22b858d0e6a25e668785d692eb327c3f2497187c6345a4b3c4c3070e156c17989639aee140a4a8c043031d253e2788918929312bc1c947118a3a01ac0e483250e221b5c0c04945818624fe0368088923b139401f8306923309440cc48bd8db61a6a459c5c31b610a360d6812f05191d8616d82d91ba5067e50181eb010905363b081bd029a067c4a88231128922b62f68cca833f22b40cf8985049228ca456c19f046608c44d140e381c615d41c94761837a05343b0898b046228523b0c1bd029a1d8244dc205031d1d86121822b13091bd631e846989aa16a2110c6f50ec106f60a689af037a25e411689b4837b05344d78979037a25220cfc2db05b2067a0dec2db05b208d44eb819f8c7e067a0a6c2211bbe25246f982db05ba0b7c16c82190436004c25e857d037a26ac45e814d033f0794164414d939226e44bc83c305b619ac16f82d903ca0b1c0a68469139e0fd419d89c1086622cc456819f113522f64eb8979048e26d22c2cc6b031d08861078221099613245454221923222f4110894f117a24641108249128908862c28221049224bc55e4221923a09240158df3127e0be438186bf0dae24bc11082db05b2060412181bf14c20b1c4afc13701e924fe1e683c3154e17a4557491d923a092416d82dd047a24fa48ec2dd05b209d22c2c2db05ba086c6f98999125e268c1e084bd123a260401581c10b09088606d8220929f24bc4ba493f9bd6292a406c4cd101924be16d82dd1bd5016601e8058923b0b6c16f8e04923322f46f982db05ba24744cc8919078237ac4d1491980560b6c16e82df0432086c00984bd037a24644c0492387860be248ec8bd005637cc16d82dd05be092410c821b002612f42be81bd141e2abc1e189199ada1af245ec20f151622ae124898e832b01b42198324810b02141a68194836b13943674195810a06d4677897d1bf219a40b6865705be0b6419f833506d203542b5819512be259c4b18dfb0abe0d5445e8201115506564be8dc70cd233bc32b8085067e15ac0b680d5066a24bc48c8195036a13144be8df905b60b7c48e80c303021b5435a8e030112248c03489fa924724bc48c8195036a13144be8df9129e28144918a07007e0314643492f810a0bc465581948e0f256c0e48a028d9f157c281408592fa06540da84c502fe33bc04241b592fa371c677897d032a05fc0da86cf069a0212367c19502fe33bc1a686ce836b33bc49f8971036a12a438341b599de25c40da8195127e05fc4be892f0a2e2714505851d152a0cd404249c5836a065400e82db05be06f403480c31be206020dac19519de25f40df81c9036a282a383ccef12fa37e4543803f032a05fc25386cf067e0cd45508a9506aa01b43838306925f33bc4b88195127e00740c08cef12fa37e454386cd0daa1c14380892f14ee0cfc19a8aa1152a0d544dec06d064524be0ca801d05ed06560ca891992fa371c48c892f122b245400f801912b524564958025122924be4be8dc719de37e43348657067e0cd4650856b125e24fc48e8914925f33bc4be8df9003224ba48cc34d12fa371c4de801f005224624dec97d19de37e4334816d0cae299453b833b068e0dac5348a6d06aa15ac2af88cc926b139428149338d5e1c14191492f92ce03246fd491d82da19a41b4892f126a24cc2af80c706aa1ea229ac56b01aa157c06387a8832b2474677897d1bf20b6c16e82df0326065401b800f097206f429a89d3137a26ac4dc834d129201ac19f8335138a27041aa851d18de1c1e3838322923b25f46e385351239))) (q (ReplayFast.packedGroup 6 0xd450a8331066a260c4cb89910986009417b87030d6e07140638e0287c30f844cc448d9aee339222fc53905a110e609b808c880b0be438186d706bb008c26281cd03010c961aa89d2863309dc4df430589ce00f40c7413d8a4a06ea070c4e709ca03164d48d1f137d00d601a8995018a0d0c4cb8355132e02040d3866702de19542448534818b00d407080351326069c2618489090e347c4bf834304ee265c48d80c5130903861a48990806b02040d3848702ca122401a899f132a05444d284c1091a264401283d105f21c0c35687fd01c2264c68f827712fe246c07bc03d00bd03864d2899f13220f44260802505f21be4382806d010205940a8841306320c9428d8519095e0c84243848506ba03dc46c83d10982009417c86f9060a038434b40f7934a267c4c883d1090a0e241fa88d281c303dc1e884c1004a0be437f87330ea224242438479090a266c64a898701c204f42d687fe827b101c39687290d8e1d1409e849108bd0c6645083d10982009417c86ff0ea21be434c8909090e11e424284330872266c64a89870ade20042e485cb0962146418c87470e561fd4202840700820c1a3fac483090e1224479844f0fe92286243848909ce13944bf8d1f132520062b787ff8b2a1884119898d12ca25ea3fec9a5133e26441e881a70caa120c3318485133a17d41fb85cd0ffa23e2246c9a5034e19542418663091a26742fa85cd0fe21ffa3fec8fd089e1ff23f8c7f1089e23a23ffc48511c51236365899b08660cfc040816f090a265c3fd899304ee123448d47fb890a12241aa88c88d97121c24283db0d951da60068300891f0cfc54d448d81a603143d0443b890e121420c88d887ff121c24484e709ca0ff64f38d1f14cd0d6e241848708f2121424488cf11d2238c46f835d06b6123c246843b08720ffc1fe87688fbf121c24489f11a3e2a0a3ebc487091227e468f8a8c8fa3121c46f472189ae0c0238fc4870912139c272814593e6347c5424035806a0512388c037090e1224187470f821e28ea35ec5250a850d5e24188d4828b26640408165090a267c4ca8151133610cc0a283570ff505164ca899f1332266c2198483090a05144c686bd11ee116c31f88fa8d7b26644cd835787760ecc4c8899d01c7136c68b8356806b02040d381650762267c4ca815100da038c01a83e31322130c01282f90df21c0c35b86d7011a05144c68a0503b607844c186bd12f500d64cf808102ca054426a83b109061214244899b086600d44c3857d0e3e1c3c4bd84c50e2226340a287f70ffe150429d82370b4620044c4836f0bda265c19f83ee8e23008c0ed871113051c7e24184850fa2227c0a28db3131a18fc450470f8cba19540b2848503c2075c4c6829105da05143eb82970fbd00d626a8a070e461c7c39086d70e1e1bfc0ca84a90a3a260c4fd897b03ae00d24fdc0230301038e4ca81a714621be44cf808102ca05440d38a330c7e06fc26a83b1059e27ec4cd80e3130e09fc0e2898281c710cc0df80e30e3e1c3c0ca84a9141a00d60c48017006a0be44c84a31946228ce0e7898c946306fc040816502a22654502899e941b07344bd4a078866038a502c63f0e3a1c141d882cf13f6266c219819501c614744c3827f130527ee31f84d5076219742438165090a32541f1857b0526264466685250986009417c85c7097e150c37d84e10ab61d2c28045d58baa27563ad874491bb120c24388db06de23724e9c04309d20c1a4e4c5750721270621987ea93431214244835508661fda4b9c3a919f6004425d8cb692831ca4362491383be274a3acc04b196d1b2e1d48cfb001a12dc18046b387c626621abcd0105f717b468a4277890e12244c541a7834e25cc13b86b30b160bec1d881a712e6281c54b89ab1226120c23c84850912250455a842b07ba0f9c55689a11572037c014843305ea238c47088c90df20d1c2d6867b0e3a2a8c2ea839306ae1d642b986ca92830bc417d81a712e6121c24289a112823254518823113812506209834f07dd1ace0d389730d66112417d81a712e60d3455f8487090a26844a083f485f7121c24282fb155a32544cc8a31134208d455f46b3869e2ae217dc1a712e60d3c55c81a712e6281c54b8433152a0eec13bc34d14f1069e5038a9705f6069c55c827714f21acc4cc8aad08660eec54a46b384ee29e401281a71572121c24283b10d662ab464a8a311342037450246b3834e2ae45038a97086602040b28151090a26840a087ea84ef26ac0b58487091209dc1f183e9155a2ad408983fb13162a2213bc1a71572281c54b8999155a26840408165090a05040a88433077e1fea0d3ca4b134218f44d581a70b4a1bd425d857b0afa2ab451889c9044e17b452441a79342008431e84d5140e2a5c4d5816b07620f841f38aad156a045408980df07f62a2402582f5196e1be438184bb0dbe1afc2d180f504e604dc09f8a5f05a20b2c0df81db04ee069c50642fb94662ae455f89a10d660bec0df82491a7a27524a0cc95046a28c2359c3d714950bee4d08021157e281c54b806d0906121435982fb026e04fc3818a5f06920d0c35b86431546022423b80c512822a1c4fd83f2950f043c1208a4885f70bec525c34914f11ace0108a07152e01b404686b318f203d411a80df149528ce55f8a07152e01b45508a871342050404686b70e06) (q (ReplayFast.packedGroup 6 0x15f40c9438d82d6045426d8031060200ec1188243090e121424483e307d610ec2be838d13ca297452b804904a224641fd821d0972004c196843714a9064e333816f0092064a21dc48702ca28b451383fb0876288419b81510e56254a21dc487090a10da1c6c3eb07c600ec2418487090a0e34128827113de27cc1fd874f066e27ac21987d1087624023a7c9f3090e05940a8894d0e5705043f4438d866a0fac1f1803b090e12141c689ef13e627ac376c3fb086f10cc46c438d8afa086c13f821d002219ac0b781f6863b08c411e82430cce05bc52389f114b228a4024857d032709440c9821b04fe31d2078c03b076203c418e838d1332090c11e86ed14e228ec21b83b9021e29ca376c3b113320f341e983c315522aac52b88ad148510de1d88999004e1314538892d14a20efc1dc8cf514ea29cc2e38cca871b0c74078838d049229f21c6c31d01e2121c24283d71a0e32541188a34863b03c41c6831d086e26ec1eb89d8886f0ec424384850dda0f5c21b8d068ddb0ec4243848514e210de1d48ddd19f50c761c680f10762266453889cb063a0f666e68d00863b0ec44cc83d315560f3418e8aa8871b03c41d883c3077e0f141dc89bb14fa29d45398dcd1a020c762f68dd881e3135c1d88d17076200ec24384850e5610dc1a58769076203c449c83c50772250c071893a81e32b041d8833305e203c44e583c50772276407189cc81e300fc2248039098a1a7467a86a50d5a171c34c874f123a0c2428184170b5a19e41248243047a03c42eb86970ebe1bb41ec838d09620c7454c8a911996295221bc7d7076210dc07187df15760f1455547df87aa0efc55847d78762121c24287698ed20ea221bc3b1086e26643968abb079e2aca396c3d507922ada395c3b11bdd10de21b84df87920efc554443795560ee455943fd927a066e00d869c807700ec26183fd0e5a334c06240e182d6375201dc72d018a334c27f872d018a12443eb803b03361ffc1fe84df076203843fd87250e061afc27f872d018a124421b801b01ea250439547d787fa137c1d880e10ff61c9438186bf09fe1cb40628491086e006c3eb857d01ea1cae07087fb0e5a031427f849109be0ff41d887250e061afc24484870ffe347c26e86fb0e96006c3ef89f311e6200409f834f0e5523ce39680c50072190447e8cd08faf1f5c27f872d018a243c24847ff89fe1cb4062849112e60ff426f83b101c21fec39287030d7e13fc39680c50922006c26e88f307ce2a143efc43701ea050c0a0880119ae1caa26fc4ff0e5a031424887df09be24241fe47df8e5a031426f80e102d60ff408980e10ff61c9437d874b0e061afc3ef84ff0e5a03142488437003603d43ff89738fae243e123896510011ffe27f872d018a124426e890f030e00cc395813f028220046658a848fbf121c24489c50e5a031427f84910fbe1f5c26e87ff01c21fec18083fd0e4a1bec3a5890f0b4e250625d87f4921f00e447ec5c719c91ffe47e87ff078637bc1fe47df91fa1ffc27f872d018a12441e287de91fb121c24289728fbf120c24388fd0b8e173421787de91fb1cb406280e10ff600e4282874d0e021c9426f83fc818b121c24480c48e5b1cb43eb84ff11f309242e4472d89fe1724396823100751cb611e872d11e617b41218d89100123ce07083fe87fb121c24483fc919b0c3c004830091430f744cc443781be037421b87ff0b0e00ea400c48709122332204c02b098a13fc01a835d079a35b2070c27701c2294c27f84091b9a26fc38fc2430b91038627f85c904ee10244f48dcd137e012407084bb0cd605bc118823d00761cb412884e3843612b613f81f6886f121c24280db01be0ebc3ff440984ee13fc2e48409137e09243eb440981c212cc69740e189fe1d64070803b11f21cb420489bf0922373412087d688131d644f484ff08121722070c7590ffa03844df8dcd033708d43eb40e184621ff201cc4ff09c2139c27280390ff61d642e484e709ca00e43fd84e113d210240708d2f1b9a12dc3eb8241048e08d4396819b00751026118823d007623cc39640398072104c02b83ff82d6044a0cdc66702de27a45298251043a086c008827f18ea066a01cc4ff0b92139427380390fae25842708249046a038401d83ff001232fa1ffccb7123227a201dc4870912200201cc4e709ca1f7c01d83dd0ffe0f9c38f84ad0762228406f890f07fe007c25382f90df21c741c9843707221c0c35686bf11fa138c23c803901e900ee27284e70fbe228448783ff003e23f427184a7095a11e44cc87ff0786037c17c86f90e061c7435f86ad07220e4c07a811f0073018402f8173007600e44a0840892c3015c680490f80ae340427f85c909c21fd427284e712c21f5c1f485ed09b6169c2be8a1f0462243a4b0c249121f334c070490987ae0f0c3eb89990ffd23f62438489121e347c48648f984ee27a4479c0491231233e2ce82d0919b294c68f89e49003287c68f89de8fff121c24489ef1a3e2a023fec4ff0b911fee24384891262347c49047f5890e1224186472d890e122451e8d1f13c51cae243848913450386243848901c11b3e03a81b88d8f10cc3fd45cb92c225722e4c491006a069c4a388a112f613141a6899100560bdc37d874b068e265c29ac4c50d9d146e01582f68a330d544664491806a340c4a34035834e) (ReplayFast.packedGroup 6 0xbe437d874b1b9a273411e8a47063a171c4fb440987be0c7c07880410076130c01482f90df61d2c38186bf0df21c74002816b1b9a12b420489f7095f171c18e8114895b373402480dd046203d423083e1080a0d640068c84881300e42418489136210244a980cf12cd118611889cb07f6272221bc0f501b603746e68405144e272c2be821d047a09445214405890e12141fec57b075d0f7e02083fe863f01040b581130ffa37340c989ba808313fc2e480e30082135418f89bb0486294431f823d046228ec50d85ed071b15f42d1431f81c60c7a1adc85b10ca0dbc433431f89fe01042488dcb006625944ae816514a2053c09f87bc81c70fa40714041863e010427f835b09220f7c6e6823912510d6e18f80410ffa08f419bc239136d0c7e27f85c9071a010419b831f098603c401480df05f21c0c35f823d06b50f7e00f803b098603c4053438d866e0c7c01d84c3007213fc2488dcd01e200a406f82f90e061bec35f86ad0e961a7428289170b8e332c21b83fc86b703d42418485026e0d641f38a0e86b3252c0a089d080830c7c26184ff008200ac1ac8955006a03c42024359808200ac18f84c3000a13fc2f685c901e20be438186d704620d641ae8953063a245a1acc0410056130c01d84ff0b9203c417c87030dae00e437d874b0a06060401f820b1449010618f803b098613fc020894b092237340788029122e029e2ff82f8808301044d989611b9a249a020c03b098613fc01a802101e20be438186ad014e043c02040a7807600e426184ff006a008407882f90df61d2c28285030cf21c0c35b86ad0df21c74382833701be0c7c209858b0906059424484dd1b9a06140df869d120e0d641ad83e7127a05440a081950f7e1f1c047854706de029a1adc679090e11e4244885b10c2151c20089d51b590d6638e8573072618242584337863e00ec26188a109fe25ac01a802101e20be438186ad0dae0d744e58dcd0d3a24e218fc03b11420c7c3fe80f10052130c17c86fb0e9606d41a38a9a863f13fc18f85c886470d1c4e3431f9a0600a401d84c301e20be437d874b0dfe1ccc00280390a0a140c2e3855b0676135418f815d0afa168c30f863d064608f412185ff146e0c74494432393862744180843308c10c7e26a8ccd0c7e079425e8542860327440a189b682bb05744d88243142d0576118822d136d010634e891e800b13fc2e480f102ba279c27f83df09860be41c680050e061afc241848501ea04dc180804108ee27ca020c04113f20c0431e89f28603010418089f8808303c40ae89e709fe0f7c26182f90df21c7402089ef071a15b41c98249048e0c8c4d489e5063e27ac219864313e50c8e02089ef02ba279c26180050ada03c427f83df05f21be438e838d07261c0c35f8483090a092412389a913ca0c7c4f5843313e6257c23b431f81e205744f384ff07be130c17c86f90072121424484b10a2e13640f0832d00160622002c0f1007605744f384ff07be130c17c86f9063e27cc00289f107ce27e419c89eb0e0a199c0b7834f068625344f6824700da0d544f283230a2e14744ed81db066e07e40db433784fe08d44ef431f82ba010422483f5060303c401d815d13ce13fc1ef84c305f21c0c35b86f90e3a1c1402089ef071a0c0419b89eb08660e4c257831f06aa0d1c4f6433781e201044f7815d09fe279c1ef84c305f21be4382871d0e061adc19d8301871a1214244894d028213540ca89eb142a148c4ed832d1bd2002c0df81c9031226a20cac433129206520aec33f008227bc00289f102ba0f944f9803b13da1b1c19a89ea82bb00144f880e301e200ec244815d13da0cd44f58355118905764fc84c1000a27c401d86550906121c33184ff0682253421780210b8e17dc0878cf51241010600289f1090e121464a89df00820f7419b4041890e121464a89df13320cda002c16b09fe104c00289e70b920c04089400589fe172427f83df098600ec48680390906121c23c848901e20be437c87030dfe1a6438e86bf0e5e00144f9838d06b627bc1fd8391071e231c46d83090ae2181c055804101ea107c2e8811f02ee057435187470e6e0d6424c435b890e121464a83e106b50e36243848501be03744f78c9513bd001627f83df0076130c07882f90e061afc37c86990072120c2438485071a236446d8309089e001407a438d889213fc1ef803b098603c417c87030d7e0bc42098487090a0fec4f78c95071a277c1fb80dd095a138c0a189e50462244c4d444e381ba03d2256c94d086f050407a43df805200ac24889a8871b121c24284ff192a26644ef83370b910d6e4ef8337846a27e2180c413006203c432a8483090e0594331848509fe0c044f9835b13d60cdc4a6815102821f9c3f487ed0fd6106422687f10fe616742fa43018076104c32a84870cc613fc18085f5071a235c46f83df07f627ba180c4db07d60c021adc03b121a121c0b289f306b627e426d843712e225340a889ef028210ee1fd87e886b7104c32a866309fe162c2e685f506b510de19b89eb090e12141a584db13e625c437689ee871b27e42e689f0863b19540248251123209d425d821b05da0944335816f0959064e335816f0492090c11e8231032627e45318a4d146a012412889190976138a0c9c23d0326269c3874193846208f4121831d071a279c5288a3b1436)))) (q (q (ReplayFast.packedGroup 6 0x59c0588a7905251d3e3a78bad03862e02550c4c319592a7632d8653069e191253cc6a3080e10422ebc4eb0a1d0b4e53c811882eb05d415482d30442175a2acc4bb097a156254bcca3031200bc06c4a9582ce035a544c16701a92a1e1c180d8828f11740a344978ce2125a53cc101085d297e0458626892f05dc24b47cf823a0a6c662472986f60352313c51f0a85125e157845b0b1e189c24b45db8846176a2ebc6710b1a175a372c2af0f9d03e63ad80f90b1636b2203c587097d03e62d880f90cb6198439486e5080d192611a8b8e8b1332741a38c8e880f101c6c38389041e16222edc39719b517662ed86490bb120a632085a483f720840fd883e8c9b209c0fe878c8b2316442c7886a8c4f1cec39c875b0eaa175c3258ce8887b206441481fb1091051e313843d028d18a6326862893df27bc41146258b1e18924f7c1fb1085270641381fb108d207640f81fb10791b3e36781b900ee03423bdcd451a49071e0e3877b0efa07ec3c041c7838e081c0fe881c930b0424130408b8a6e022a4c0c82903fa1e3a3bacd751301082633d858f0411022e04588548c1703e4203420988b61f7c15787748117194c1048a0505da326426c84cd09aa12dc25a84b304da022c2ac80b506f626142b9408b8ca60bb464c89c101151266305849892cf2e1c0e28af48ae717442af857314be259c5eb45d18ba22f2c595823517191896312864b0bad25c64b88ae103822be24b8c1cd038a2dda4b3c23504922e4a44ac9ef101d022e045834712e10826422820911291a9e22d82a912cd082641e8209101d1a6e353869a94bf15cc5994a4b868e035a524c02b05f128ce1458170946303a40b84a258212097a2c2c5850d99278601589e092a313a44a84a0d8ca628324f5c0e913d5288e0ba82a905a5221623a8150902b20944428814941f0e0406a46d18046380c0a4c6d10301047e08f81490c51283617689c11931281e09586128ecf1d9c312497d885225f2502c80f04161e0a4e4c78b13922052304c9610c122052360c6750d8127ee18880b903e5243e36c8055121d27e611a8b1e93bf01cc4ef49f78eba09823c5c78b041607fc3be496192c208241058780904b209410481ff103927d642a89ef83fe207a422c855041220f2412c84503f6209236cc055032d0c1627383050db2140a4bcc58f12f2126a4f6c5af0e5504a60998129059d1e2e3c581fd104927ae140821e92c325843c5460796b2181c5b749d58ce2163c2eb49c1816627544e049e584aa05c24efc14b014925c625a84b312e1276e636818e938319a4333895f021605c403c89c093ab196c333865304da21824e0c9c112bd27263bd8205100d2716087810b081d1bce0be86f293830a146a749a38df21a6418449858cd2199c10e821b050203940b8497d88d612ba045c08b12e7059c0684971993a035c05a855892cf2d5464b84808de719fc37984808d571aac02e4885910e080c442408f81d60eba045c4b5096619a44a680d10a2e02cc2ac4003811e000c0454963809633c24b0c20710891826304877a92bf02cc0f9494d82c203424a4c74700c3007c38186ad00c1248e0258310922f139c000c5030e921d34635870100020bda487c5570d4524364b182f6921305dc450489b807a1be438186fb18d61ab43a5889a9203130c6d246e788fe1b9a0acc41902b1186632d861891fb00a449148f3804a0bda395c6710e5522862268dae90cf132c6a646c1853a1b02430cdc719fd20062618d208fff009417c47fb8172318a3f4c4751a4d146e265851a8fcf1a4464c43cf87620f3a3efc1771ab1120633f84808faf00bc65347d183ba369a3b2c0b50ec91e8600289f48ed3072c0e08bf28ebf058406a474f839607045f747478986329239ac5c31b291cce27584ed0cd91cae20d8734849f16bc127470f80ea01c463a46ed869a0362369c8e10f420dc446446c780a60c3a1d2c15f02a10416008810507491a8e27983108c3f013c0b8460d8c1a2cec1158b2e8c1b090c1168b8e8c130834443460787a20f5c5b545d18ba208c41248c048ba32d7c1198b388ae715cc6078249167915ce119823116dd15c667c8ac7033114d62c0821e8a2f122405a817089ff13ec30644e3858219da257c693094112b603a81ba88c31a042fa443788fa184c2428d8288131a344be43df86f602d469943cf87720f3c1e68a7d133229c218fc16f1bd90c76241848511c21fac22d88e48327092411a89b0808300ec0b28041063a1acc18f819312da2aa41a4815109fe00d45598141090a0f7c19789c115210f7e54e89a1066a2a420c9c31d0d660f7c0c983491555064e27f803b063a0fec24385c901e2064c1f588d0832713fc2e48041063a0f7c17883ff1b9a064c4e843df80760c7c1ef83fb0892121c0b2840902a21fa2204c3fb0906121c24288d9089e236a1efc04107fe0c7c27f831d0d6625ac01a80f102820084002843718f21b4c669835d13950c7e1a6831d89fe172418f804107be0c7407884c300520be437d874b000a00ec4fb816b095d0c7618e840907be0c7c07884c300520be437d874b095a373423044ad807208c429a8a2288c300ec18e8409063e03c4261802905f21be438e8483138e26c406e846107c227442458852863b0f7c020831d145208c46e689cc863b00141ef831f01e2010401d84c30052) (q (ReplayFast.packedGroup 6 0x1d2c4a881ff0a0507460e6896f03a22a7c60b84cf189229d4016833b15260d5428d86f90df61a6438b89d313e613c4024850f00ce156c060837683a3120c24481d112de033c2b3838683a3305c26781bf039207445048a5d0c7e159c35e4c49869a306261bc1c1141130660e6896e982f267c4edc24915751d9e06f80dd0ecd1dd62b7856d0ecf28b44e78aaa8ceb19d43ba46e38b3a11822c2c06b0349084609680ee834b084425484a713b60692108c18104221b3425586df034908462c2818082b7099c10886050ce2163c3b386e30dd2056a607c6d9017a0152398c45b02ee3642393c7310e4d167e2cf8599097d302e16f85550cd91cfe0bb873e980b13bc1864bef82622fba134c46b093d05d6134817497ef09cc175452389aa148a5f7c12d00290da605a83688b7713b42dd84be8a47148c25f472f8e5e1c2238dc05d0d5a1c6a5ebc03100cd1076397841c971b075c6d14b7580c6045a4b3c427144916fe017804900cd015602a85be9067259c0e681c116050dfe348855106fe291a2dfc4fb0621103e2df840e8e7b0a1c39e449d8aa21c345c681f486ff12741bf8cb48ee3160410d449d997a2f5c2a88691093a190c41982ef0be6120c16c8b750a221dc429d8733050e0b3a5ebc37f1b0127964f2870c97a707d463a80b903312e4e00780b703321c322bfc5830afe19b25c7c5bb0cda160c2084b8d816e06ea5c3c1d30bdd013e67884ef009e01543864b7789e206625bac1f518ea013438cc4f11a2609bc0cc46fd8e321bf2523c37f0ad515de2bc85770cd9291626e85a88b6b291c52281708b6716d42d984be96df09c43ab4b6b8d1e15aa5b1cad7046a2b7a4fcc9f916e92c7e3218150944b16dc2074a0f89ee19b2238c5230659049658f8a2508e2283c092877113912c7e58f8b598d2636e258fca2508e2283c58f4b5799b20542238c471144a05840a84b1f824a1dc410048698e420d420bcc68b085a1282092c12508e228940a8886919b2109421680f902ae0afc1628cd9082625340bc412588e228940a88125024e05840ab8c75027a0afc1628471144a05440ab8161024e31d40ed82c890ff0054624804903f121a6512847102ae05440b08a0f16ae1284209842d084a043c5ac82c5193205e2303cb1f189a181a2c8c59110d2164c43f4b59824a049c0b0813d01f231d25abca2508e205440b08125024e055c3298c7503b604f20bcc17910b10ff61fb83fd07dd2d562bd83a6963f2c7c62a4b4785420ab445d4b438976013a59ec4b30972150a55cc067008a012c1b44179909e215c3c18179107928963b880a3013a11c430483471b010ac6228858d18a5047e0258066810705cc1588083023d27de2908542921f042439a8c7b0db227da46fc041034d1f2627889a71ae233f23ddc4ef0a1d1ed63da87c904061eea14cc8370f7a0a6441e48d78f76212414f88348a93152443588c3889a218a33ec67d0cea230a2a4c459157102662a48098820b16ec08245db8b76176a468c5c314491b6627d86d8882f018c6b5441591a2105c474841511bd21d627a890e8ac3158443a441791a2106c20b48d589d6134428748d191aa235c20c88d09673012c3514b338e820f2c1e683b516c92ab60248aac963f317c1e18b6e9047208c4214af9881603ba563c3430c892b064b98112957f05f40bb87ba957b01bc6ff4ab988961f1255acc6702212abe5a18b4b07822d1a556c4f5032d2a9e55383d7078630da553cc19078a305a43ac4eb099a143a411c8750406208a20bc41711b52a8654a8d7301ae145c0274a79903e20f41018854941b03ac09a48b9885e0404208479590ae214c20c884e8a4f07c4293406180c232922c3c5870f290b4e1698110875303ac1d448b796c60f045ab47df916e1f7c45c4a05807e2a824eac4c50da11f7e1b788b48da3072436846eb813e283a13ec7df0dd609f2476c8ed11d125e626a838c84f719ec4bc424f82be059c03f8c6682b7093c0ad827a938b11cc28a48af8b1a106c22b8d90844308844ea48a98eba22ca0c8c043032105e62c7867102f209ac3d182211b59229e2128114912b2d045fb8231172d1e5607683ac84031e5445382008f2b1e943cc82030f29119623283af07e50806454820111711f8610982ca8fb703b445947d996d62f4c1188c0a8e8b06b403f429b8afa0872039c073115e0a6c3f046cf889e1164469454d852e0a8c15287da80e70a8c14b87d880e301cc038817081f303e42a685510b57281442a40bf8012002c05f454d81f2128c407454b81d20a0410c404f809e0c42251c81f03fa1e0a07cc08b0cd2196c33386530cc203e4251806500c6152c0598ce1141e033c252810f021a05c40398015042a04ac4308d4e8a97128c07c86530a96205464c810f18a1152e25180f9101e370408782ef1039128e07c8db7101e27d42a2834f094515161c080d881f303e42ad880f0a96151444a454b81f2162444a45278a4e06e22a2ca0d108903e607c885488ff02cc40a40f990ae15342a786530cc22a9c64c80f908fe248c4e2447f81f215446ae808b0a961b3c1c180d701b229e404e8539059d03e63298c9904da098c0458545109e20b4429847f0b5a0b5c33d84191a2203e43a2853910b2125c30287bd0b5620da553c551154720744074217842e344253cc54b0a9a153c32d866102c2) (ReplayFast.packedGroup 6 0x88e04e8d0301961a0c32b865105c2019413b804b06760df44c58311020231c425984bb00e20054075812b01d2336c08784230b420b2c111493d917a24ae27786c2917b102445e491788b605dc3bb48bd917a29e22dbc4f70b6e37d245ec38311792456638866d025e331a0fdc1fb102122f645e840914f122f634488ab0ad6350c4b148ab8a9e2ce2290c51f0a4219b243ec87d102922a64e088169107081c421488181d20052409c9ef102521f630480f90dc11c1e2a8870690f72da45978233167520c629f8533097d203623b81de900f07bc6b3813c8fab338425f852518e91f2619c83ee84b3096451947b18a3e149469845538e7a0b9c33641b38366154c69847a98db603b463d459b8b2e166c25f4775857e0ba23b3c87d107621ec0ad883086bb356c1ae476183f21c3452f471183b6368a384c4c3122d1c1e341856a88cb11941fb46f7869e054a370c0b303f10df605a854f06fa1c2a36fc1010b6e109c206447388e60b420eec52503ba12b21dac429093d049616f8c71084a01ec3b681250769014607f80508db7170c4c2448d891a1d1a236c46d0d0a1282284c5090b65107620e87088dab08cc1228249166d1b36366823104863002366cb5104562cfa2dcc5b916dd1ad63468bf68b0f22a4640458599aa168a2bac3eb105112d646f8576894b121c6b04463816602746f6443987461042096c12d073a110a1dac16502c605840af84a5093e19442318a0d08190bde59e850c85eb25ec0c989d882b70a740ad4297954e2aba13cc5871165078e3308aad04bd077e2388350834b12e425a850a82070b740818a310b7209720cfcd69029d063645e818e811b008409f808c828b0b6c16f82d9028a06346aa8a03033e070c4418297110106360a2818d03ae078c501819f034a28644978a7b048e263a0d2c95b052a0b6c0b182df04f2263c0a7813f0fa906364dc81450486263a0a2c085149e077c501819f028a24ac01e818d037e07940f0895b122a16144dc418d949e077c50181a5038206344dc41a5810a0514495803d149e077c0cf8a03031a26e400e85850299063616d816305b20b241638d03163d051652781df033e280c16f82f5028a1f5c4dc81c1100d05160ef819f14060214334816d037e07940f0895b13720694517802314d2051437b80430dc21b7c53286db0d9a258c27781810e16129c264880d031a29ec54585eb049a28e217aca4f14ee0bd40df81e503c2256c4dc802306ba1b5435a854112b628bc16d82d908720b2a17ac763149e26e43b088ab14f5077e0ed8d54834b380404089b90e0e008c517808502da0b7c0cf8145008629944b1836314da0354063877c828b280c042819f034901ce2f48d2a806f01cc01b89d1028a1d8c49e407385ee0bd40d3855f0cce19541b6856b006e274432e8165076a07540ef8a5d05220bb40a98072876b0bdc17a86670caa0db42b5816f0906122406a8372828b00dc4e882f50922006c0a280570ece069c17b836d0cce05bc32a8485091215ac06b855f01921ea402e87b10d4a1ab434b870306361d1c60b8a9285eb1c4417b836d006e27440b784830912035417a893d14561f5a17ac2f70e2225bc06383b514ea009401b89d105ea1c0c35b8575037e17ba17ac3b514ea1c444b78025194a0bd426383b1157626643e44711806e340c4e843b5866a2a4c1a681d1150a0bdc1aa816f05ee0db406a896f0912031c3ce42f7953e0cfc53a83b5034e130c01b89d1092200a417b86f9133e24f41988a930eea25bc4f08a0900de1c424f0c03713a207543b14775867e29d41da81a7098600dc4e8849100520bdc37c8331152600bc03687111412060e0eb81828e230cfc53a803713a20ed424880290ece069c01c84c30a3a1a5c25887110eea2a1455d804311bd276e0358696933f2a7c19f8a75076a069c261803713a2124401482f7076a00dc4e88491028a1c0c356833f14ea00a402f43b5867e29d401b89d11a3224f400f83b505ea1c0c4f081bf133d0ed619f8a7506622a4c01b89d11a0625bc03689db098e2aec24184870762266455583b5156627ce2f4842e93c300dc4e88d0312de346449e86b7018615d24edc03713a2340c4b78d19127a007c4cf81bf0da1267e01b85ef13a11b4606186d08f93267c1e18aaa83a3121c2448c04806f074453a834d006d074626581d113c115d60448e0300da282450a8a9283ff159c06a4037983229d401b8335152500de0ff893d183229d413b8a85090e122401b84c915760cfc35989a7153e2aac559835507f6231a01bc96f00da07fc49e8c1914ea09dc542802303a2060436a899f0ece1a840218575006e276a2bac3b101e237440d340378d9a1c7436a8277150a1acc4d38aab15660fec4cf87670d420e4401b80430aea237c4f98a2d09e224643e44c1983fe24f44b7802303a2132c0c086d50e020be4241866309120ec460c8abb13322aac1e183b5006a2acc4b185e9117130661eb899e8da335ec65241ff92de008c0e880c30da22a4c0368089028a07fa368ca1514121b442658c17866a29d20ffc6af0d2e1d9c4cf4145890e122401e803f0289074660c8c3703a224f46248a750996199c0b7848709121f440fc8d1f150a00fc1a38cad01922a7a0e8c48903a22a14243898a83a3305c0e888df034e00e46248a750996146c37c86fb18d6))) (q (ReplayFast.packedGroup 6 0xe2a110c26b04421e8a154c2a914461bc42d8462d8c5a070457e462d97020714575460795b20924581453596c62bd2235c46b076911061a8844107b621a21bec16306f905de0bb8534896b0a543034085810a12d22c9c12b0b2503f607e8b748c5719fc33e41d980ea0762312c6710c4912660bb84988b5706fc2d542d785ae1b9a0acc67b02b108562de82148c3b02d43854615804a37a2079c11d01e51846080896682431c9c090460b95c607145bc45e78382073457d45b784e61692058c0b100c6184c0498d6e8163036406b80b1012516c631686470c55164e10982928843108451245638ac615a42bb457391d61fb422a88e08aaf139c262850485c700a417145538cc2194c2fa43cb8052037c171c69f05f10ae61e5874105720b8a22ec45308ba116448241d983b21cf21c5c5b1071514d622c87ce887b1c1455e438b8716182a206c15f02290e860e081cd15fd0df60b2866c86c71c0428d432799060be2188c6590c9e17e20c8c4e903210b8e5b483c318b50ae62098b3284b3102407c42578daa1b320abc2570331051e3438c98824b2f541188c0c82130b0c67b40f381e6164c0a340bd84e235c2038c07102ae02f44558125017e09dc02581090166347421e882a821301c4084815789ee0ae4491882b1b150426084880f04ee01c416f80bd11560424092804b00ce002c0ab81ba84a3220c3c441bb8f06081c41e41578d2235742a98c98824b1d0c6078c74823f1a441368c98821314ec05e40bf9afa362c4c540bd80e202fc28984ef12c637d46c580bd0aae32c4084876d0ce9042605f8513021210243044109817e144c2778df500e2258c6c58cb10b6e02f466f85570c3902fe038811f05be09dc02580bf1b1616344c583110d4605840b380b3096612e425d84f703ea33cc00681090352087c36d812502ae302c0dd84270dbe17d4128837d1b3e16a2128c6110dc60eb20ddc275022a10941284157837609d40ab81150d0a0946211838706e60b8a0ddc4270d160e1c1b985d10bce04520abc275114e1a52092c1a9097612cc20484e30ece168c0928693070e15ca092c1db05d9042613b804b00e216340598d8b0d4607d418884f7016e18240848c0b0e7a0bb2084c6090d0e2cf205fc07105be09dc0258c0f00aa21d44158cdf057218d4033800b001a055c05f876d0c1209b412c8d4a817f01541938cdf0a560d8c15c8d7d05be09dc6c281250a8204240dd8b611a96043c136840d0d2a02fc33641bb84a21d7429a86df0d2a0ba463882bf0269055e03886350096019c006800b1afa20ac15c805519be21d427d8c0f05be09dc1b3815704da0ba46388d4b0502087c25e81db0375055e016800d00160b7c304876d0d060d0c0ed883102ae04d41d086148d0704240b8412586c6049233ac6df0eba2d8231acd7d10560ae4038805519be21d4607861d84ee012c21e46078b42091436645a18b422cd41178b208b4308b41238b94887b042416f843d00ca31ec638810f00f222046a5458d9b161a8c0fc411f805e047c05987631a5e12cc4918cdf03aa1ca22c1c4d50fa915261bd805489271bf41bb443d85be01940b880eb00f221fa05fc57f0c3901c603880bf082f102420b81c686fb331c30e8df50b061b7a05fc04b00e2019c1be80f91392071c348843d0d220bb416c827700960de44c58311017e13dc63885390cda04a60948289198d10f6495856a882f14ec10043858572097a1bec0710f0614ec42a8205103d0d6e35387bc857313dc2e18df481330e0c6a9407181320dec0384297825e1d120fdc7bd0d8220da038c099016a012c038831309e63502038c099016a035403886611a7d052e41b815b10b101c60808099016a03540328277009607ec16c8071029603ac00a414b85b231c408d8297020203540408cdb0826043c2118d3905d219bc14a814b10a61ef421b86cf0e7d07ee04c80b501aa07ec45e86d9013e21f204cc1fb14f21b6445e81fb1316012c18884b309ee026406680651b7a058425d81011a5e0a5c42982b906b6043c2058d3911a20ba4077868704360acc59e435b99b603b41cc82e38b4e174215cc85505630dbc4254297884a32d204cc04b062213dc25d84b31316040435181fb00ca24f445e8277060629e416c8c71086e35a4645837d05c6104c087840b0846345c69c866f0d0e168423b8297013221dc43788790562219204cc54901310a5e42a835b0abe181a04cc4930e6e1c4c15c82970c0e314c2e788270132217a171c06505b204042598cdb01d60054038838505c6105c69781e71679105e08082e702290e1616c86870cee18cc336437d85b21a4c65e842509420b8c31a866c83f70e0c0fd42e3820201943368c71086e331c48a8c8883f722ac49e8d53107a24f40fd82e311560e145b542e385c229e20fdc2e103f629e449e88ab135d0ae642d80991041088e2118cda83f70b840fd88bd0d2a1b642a0887c83f722f411186830ca20b84032804b0ad2035454480b5015e36f44c58311020a12cc25c82b90a7610f420b8cdb021e108c2d08d17102607ec14b845705c60df220bc3a307320cb423b886885731b6445e82230ad2035405a898b00ca36f408280af15121d7c32882e1082e163415c86750eae045410d8af88ceb043c3d482748b1b0b84551437d85c2045440981fb082605f433a858d1151) (q (ReplayFast.packedGroup 6 0x2b40d383a70bd6100e24184870f2902ae1d380ad034e17ac0b582f10156104c08982f58142112424384850a260ff4006801100ce1a4c29c831c81570bc405084490156043c17a83ee8157117405083b109960bcc37c8699074e02b40d385eb04c602ac4f882f51952112a055c0a10762132c17987030d5a00ac2c583dd01561a7449040ab81420ec426582f30e061afc37c86990056120c23c8485191a274c6548907123624e422880df080604dc09c813b01561b143ad85d908b1117605681a703a202841d889e908ba2a0c087848088bb0bc4209845c890332a4498445d814211241f789cf06b1114648d8a6112710d664c98231143d0bd64e78a2904622672056c3a7015a02841f4816b08a20bd41ac4451890a21421acc3a7015a028435983e908ba1144540833506b2123a22ec3350dcd114621980ad13560fec19a8a7e85eb09dc08940ad8ffa0e9c02082bd04c602842248487090a122417a83ef07fa273c06d8011061e114401384c501420ec417986f90e0608c434c8c6b0d7e287c07a8043032225446378c8d027204ec05682d685eb1ff41d3804101420ec42f6810f046211746548243124a362417a445d874e17b43fe82bd08a215f41218ccd14a111663f888e288a326ec1188a1a889724ec490893907930fec64643c78a4a18fc0ed8542863b120c2428573063a113c22687f2874f0af41d380a108920fd41d9c38906dd0e9e15e80a1089205bc2418487090a12241a68335067e1b3c64a83f1021e034c1d386d3154a271c1248996874f0dbc24284870d9e32543788433153209244ca436f890a121c3678c950daa266a1acc483090e0d641aa8a91151e122c1fd88da86b3120c24284891196232424586e686af0d5424588ca864705041aa87e4862f15b42b789cb139e26c217ac0a1076224a46548a50858b02842248487090a325466983f4857b0af426980a10892121c242848919a6061c005800d00660ff40ef85f30ace144a15ec7a101421124243848519a60af41fb83fd09ba376a15eccd31a7a043c05083b102de120c244853b01c60e1c1b98a6f195224da071c09f01a1028615e80a10906121c07183bf07660b144f9899c858b038c1df85c881c702844cc80e314e20f4c4cd40e3814226644cd80a11332038c26f42c386b225ea050c0a10906121415e82c3058a0bd422e84590a72240a17ac4850fd50b16225845108a6201429c880285870af424184850586114c22c88e085870af416180a109060b141b787ec858b120c24284890ff2112c3fb42c385860f541e342c3934a2a941e9833f14f90af605087c1090a0d5c227886281430af4161872715320284224824913ae270a161c44902ca05443808913057a0cec31f8469138615f437e42bd857a11240b281510e020bd416182bd058a0c5c224816502a202742428489074e1bc447887ab06e20c8a1d3c44913ad0b0e15e82c5014211240b281510e02120c24288f708660b0c17a89d70da90bd62438485074e366417a42c5814211240b281510e020efc16289991226272a162c0a10d961cb2161c2bd062e11240b281510e02266448986f0857b120c24282bd0586115c228886e858711240b28151013a0b1438084830792120443c84830586210a240c483040e1e221e4c0a1057a0f24224816502a20274380829509061214244844b09021ecc161823d0f361b4c3794481858a081c225848510821c0424282c310e50af6224816502a2027416287010e521c4c39480a1089205940a8809d058a1c04241873f057a20fc161886a857b0a5411e823109021bbc3748c65040e1ebc15e87968e7f1eb447f82c30e7d1ca6241872910c91cfe10388c08e5312144614713890a1eac47d82c3040e22fa050c0a113361c4c224816502a20274241848509121c9c4ca843311ee23c43d58371068e265a393c44902ca0cec0a840a1889205940a880a1058a06fc2438485139e2d541d384b703121b3a389c44902ca05440508487090a1c9c4cd8b55134a0f1e38983c68e4f17241de83b3077626944ce8de113211b2e38983d5077e0f4c55886cb14f91c4e4d283bd07a2266c3658990878f0f1c4ce470b92da07344e645ad8bd23452162c5ad0e16114416287010892120c0b28151013a028c3c988a505862224106853911451c2e1628449090605942428727113d0b162d6844b0e021c2c162848511211c2e2d6844b08ae121443945ad890a1c2c469422182fa10642d682208e1711240b2870b0e262274393c0a302a11c4e38082c510211c2e22683568e0311240b281528dfb288411889948de3270c21989ca8dcf2a442198aa88dc700f401d42f5890e12144e78b5505e91b7e514823113991b56558824913951b3e0c989a512f608cc4c34193832628d411889d88d9b00f401f803a8d83130426289d88837106c68646a78a5e14dc25f46a3899e17ac1c6469f81462212206c40d02a11a5663381128c3f133c2d4405380a6187a041c4550105186e099861b1b7e34141474693813a11d4345cd6902a114ae03e852b03711a160c58cf909e2237a341cbb5046a2e2a33fc17b115d19f6149817103de348a079c60501e50b86170881d040e02cc3c146758db20d9c02a4647807e032435581b48727037c1c9428985120b2a31ac6610ca617da2d8c4f10a1d13ce00d805e871713cc50741218242) (ReplayFast.packedGroup 6 0x299c0ac8a1a8287093401d816b028600ec054824d045212440028a3b12ba244c11c8a50849b02a41148491000a00ec12682bd1475093613382c5049a0d344bb4267858a02a4248844902ca02040a08151067e09041338aa4858b02a4248803b0892059415dc34d12aa05440a08267067e2902133c48309121fb418e853912e909360548241092108a60028057015200ec48f89b3137606444ec834d1296090401a4191807605ac0a1c9a7022900160028029027702a42e440058152069c26180a107620be437f8751000a050c09d88de828700ec4d980a9034e02841d886550906198c24285f713b2173c18b88e311d211345fd40058152069c05082f100ae00ec224816b0caa120c0b28663090a12440a1800511be17dc1fa8195139e28d4509892504ba173c68d88e30d3e1fc20a1c0a90922069c26180a107620be4178803b0892062c0a183f5139e340413b81950322284a0cac03b044e08d452641438076198c0b5825f015212440d384c301420ec417c87030d7e0bc40cd8141028606bc0ca8228835f02842248487090a32540d783ee8453285c4898952835f137401d866302d6097c05480a10cce121c0b284890afa087410d800d0022339c18784fd097e06bc15d842b0719066e07a80db01ba037c202829b144d06560548491034e130c05083b105f21c0c35f803b01ba03d4113822d028228dc489895483231bec3a586f918d600e428285cf146a2a340acc24d032104ee01d89b300ae247c05481a7098602841d882f90df61d2c37c8c6b0072141413b89bf04ce0642055c01b00be066c371405782d6015c16b40a9807605ac08880a1015205641f481d1007604ec05580a1015205641ed844902ca12241a68335067e06540a8896b151e0c8c54d40ab814202a40ac83db0156266a0cac195015202840ac83e90892197432a8165069a0cd40a8822901560b8c1628295028619143e642e3832a08a405582e3089205940ac834d02a20cfc4e389690fae05042a087cc85c710cc0ac834d067e05bc24184850912035436940ab8452056405082ff015625ea114c159015202841f4803b04522624161c23f134908a62248165015202840ac834d02a20cfc19a83e903a208a40a08249151a2a644d08aa4845309244bb419582b20d341148621032a02840ac82ff03a211240b2815105c60b1419f80ab137e0b0c4d089c681571f5c0f080aa85c70cd40ac42c5938629540f087d68453065405480a102b20fa41794195832a0d340ac4195815202840ac83e900760654526823d13490656224816502a209240ac81d1090612142448993066a0cfc4ca899708660d5416289a083271c1438e819482b30284224815907ea273c17182291a32064a179cd1913b108a601d89cf13122694114898685c705ac16bc03b02210b1622d88f4857b090453e41ed83da00a400f891a83db264400d892c82b305640f680a90bd2133c01d82c5136625ec11382bd13610b1605485e9099e00ec162823d04620af450942c5815217a4267803b131208944c382bd8c7e0e320f6c03b0307060c0f68989046e26320f6c23d048628da0c1c9b3066e25ea0acc03b02d6373a09dca3d151a09044c94139890e12242778314817b0fec1e48dfd13b902a601d807382d6045201dc03b02d6044c039817f007602a40c580a1089202f446f813a817b02f41fb84cf0bd6344a05eccb105fa02f468940ab98ba199c0b78655069a0cfc06a81830a760bb463a820080e702a40c5866b0cba195405581390b161a1446f8bb900e504e601d80a1089204e4669813b87660fc209cc03b014211241fb40ab8076028422482f101560fda056c4b70976143a055c2f1015602a40c5866b0cba195434288df0af6133c2f584bf0a5e342a055c03b0152062c05084490cd6197432a83ed0d0a237c26780738bd6144201dc10f015202ac03980a100760f6c2e4834d089205bc24181650912054418e833f0a72034c1b98aa512d20504224865d0caa121418e86450fd6092419a89650de100ee054807301421124056803b128604e411a83f5139e249209cc0ab0b9100ee05580a900e6172405084490cba19540b283f5139e00ec51a82491362340c0a8831d12ca191201dc389034e02a40c5803b01420ec426182f30df21a6448e8dc9003e00fc13184850912037434b8069046a04e42388a988273062c01d80390906121418d835511c2056424640ad815602a40398a7d11f226ec24882c5046a286a055c0a90be613c43614073831619ac32e86550d0a01cc46f40a98156043c15e80a9135202ac13b89bf09d20e9c4e680ad137604e40d3897b005204ec2e38900827709dc4df80a10762130c17986f90d320f244e5840501b625ec2bd844905c63334180413981520af405589cd015a0e9c2f582f4815b02a415e80ab04ee26fc1d386b313960fec2418487090a236446d86f109160cbc4e340ab87fe02a415e83a701420fa44dd89a9123e02841d88ca881530e9c13180a1076202b40d381d1015607b421a83e907ba26444f38a67125a29c401380df00861a7435286a90d3231ac34b8c79191a274c0c880a901ea04e409d823105ad10d61ff81ed889602ac05681a703a20e9c2f5858b0cce05bc241848708f2121408789f114e6244454186b3155207e4427885710a2207c200843503da175433d88528897))))) (q (q (q (ReplayFast.packedGroup 6 0x90c4c3406b806601ac4ec8a6304862692035c03300d626dc124898c80e701244a7406f803a03da035c033048a091c4bd403b800a00dc1c483e106dd00ce0208005006e00ec01983e1139e28d2019c03b0082001401b806b146a289c50b8dcd09ba249401981a711be01bc1a48a1a80df00e40208987003605ba019c041130e006c06f8cd30bde061c50d81bf001200cc09c8953143e04fc01f807303ae27f2035c03b0cba0594078806f052201ac68c84d319a617bc0c381ed037e002400680330272282c54689a5156225dc508894314fa00fc06f813f00e7276c357861480d719740b2806f052200ec0028037026e0d2424880211982069c0398ab11422250c53e8d0701be01ac3668d290e4904de32e816500de0a4401d80731a0625da039c4dd00e501be078803b026e069c248806f09ba04ea0b7c4c30786056644d87248277075c0c2406f80de25dc09f8ab119a629f468384c3079504de0eb85ee81e300ec01a8005006e05ac52b898d14c6037c2be8dcd01e217ac6f183e7022503c6078806f12b2285452a806d131a00ec5318dcd1252006c2be81a711be00e4366818d0d4207a436e8d9b049608740098b8c81e300ec53184dd0cba059414880739bb6282a037c1d5199d00ee242848700de325401d8491048e01cc681895880e71214243806f192a00ec248824714ae037c2b681a7098200e40108073140201ac09b86c90d421b340784137800a00dc28e833914a901ce242848700de325401d8491048e01cc52881d718b901ce242848700de325401d8491048e008452b81a7098223f403980f1998224a2039c485090e01bc64a803b034e1b3402fc7030d5a017a037c041142e091c4c3403b89a6061c0048139006617bc0df8d1919a607b401d824714ae24a4528895914a6037c1e284c7007e0be437c87030d6e276c5008a15128a295201dc4d3030e00cc2f781bf1a32334c0f68005006e246c4c88947098e0ce40eb8995130601bc3684035807601cc5268035146e091c4c44035807601cc5268035136609244c44035806a07842f74035807612142438041142632545218073149a15b40028037034e00e426080f1027600d44d9849119ae0f144aa813713fe0ce40f08a3f18ba147451d84b10df21ffa09bc65503a609fc64c82c8806b00ec0398035149903c626c803b00e629344d98035849200d4050895480e700ec0208a13000a00dc03983d90306190426a857d000a00dc32a8663071a16a41f385fc80e705ac039811480830104116822b007608bc4d28989000a00dc2e485eb01e20f9c68a40f182d625ec05ecdcd02250106107803b02d603c411a8041146e05745318dcd0226001401b83e705f502a66e683fe808303c41188235041e00ec002803702de05ac0b28663026e097452689b307c213745218041034e01cc2da83b90152278c5bb8009030d02a601d8005006e0f8452181d1017a28f2039c005015200da020c03b000a00dc11a8a4d07c2290c11889b302de05ac0b2804100e628f40ac85b5077202f20acc005006e332c2e38159005e379a0acc0390076249c2468cd3147501ce00280370c8201cc1f38941148904de078823101ba083c0028037090612140ac81a712ca1b3c45683e10c82237c36f89cb077202f418c891f003600f427986a90d5a31e438180f50e4a04dc4dd83eb08ed06061e18aa882b32594107800502b200da078c20f0076001401b898d1312172407881598d9e19040a1c5eb099e375c2d140f18b92199c0b78d1909a617bc5c3891b19ae03c463a8983128e03440f580c30ef904ee0028643006d0286002834f006d00ee131816b0076373c05040f189a6199c0b7897f131a13c40e9818718ea00240cb40a18076069c24882410472028446f80f114c6078462e8a7d10021c0c35687630156250a050c03b09220904050823914c6078413187631a010286131816b007612441138239022a13740d3818b04c6001401b83e700ae171c0508a1703c200e40c48c5d005e286c246892481431374331816b04be15f46ed821c80af001401b88290b4e15f450b403b80ae00ec002803711be0284054c3e70b59028613180728077098c002803702d6198c0c5825f0306015c1f08641014200ec11e82250b9226744cd8987099e15f42d4821d07620fac00889910272132c0158993064e0f2201dc2630cc605ac0c5825f0142060c002803700ae19041f089cd139625ec1dc8227136215f410e80110152133c09c838d137e171c01d40a992f6015c002803704c6060c32080a1044e26c42be80a907d626ec01489cd034e00e42e989008153195433185a50c3e17f2050c2630306001401b80570c82332c1f385e90b9208f411389b10afa11a202bc05713b209044bd4057847a0b0a01dc3c90e5e107a002c03b014205ac0ac800507d20452002c03b028602841d880050152069c0ac88df027608c4509817f098a12142438c951486037c0c1866302d6062c12f857d043609fc4ff802700ae249c51d8a4904ee1be43818a3d18d61b5c0218951030206840034159800a056411e813a82b302a42e480a100760564224819507ea273c5094159815200ec22481650b920aec0a1c0a90b9208f4002c03b02d60444054824d11be00ec00282290922050c0a08191147602841d8866302d6062c12f802103361ae46358277035e) (q (ReplayFast.packedGroup 6 0x7265708ba302822c8a0d7c32b0885069e6d58d8f1029068e118823d17f1068625d85070a72168a0cdc0d50ebe03be0778dbc832f2a2408a4195912e223c20c88928323116c22687ea831b03541a5809507e201cc00a417f825e32220b7c16f17ae1344287838302fe0d3406a417f9ba210ac01883490a5e36f4353859f073e0fc205dc4d1031a00c40bf832f06f60dac05d8066831b153c2eb4189881e28940b74187824600dc0658150830b0b7407f8036830702cc01b418184ae1a0c592417f86d22ae20b8c8550f06214c1b482b082df1344288416b82d605bc5b283d116a505be1dd83bd16b505ae45b8b6c82cb13c465885650c3212fc2de803882bb0a1403c813c82b3181414f8730829f049c15a814e8287133466189f6800b001433e4053800a014a09fc005071504ee0028562827300143b84137800a201a081c0050a4103de00285de81d7001408140e1800a0ea2062c005171d02f600289e4815700142bb40a9800a33ca053c0050ae102860028732811f00142c04073800a03aa037c0051abd01ae002876a80d3001467c405f800a218202dc0051965015e0028cb88083001463b403b800a31fa01cc0050cd900de0028170806b00142bf808e80670d5401f871b06ed006e29281db036e14ac69b4005800a2594019400580ae01040198295006a0dbc00d805f13b225ec01d85c70be6069c3608039138e00141a18036807300e406f83c512160c5c03489bb10021be437f86fb0e3a1d443a5839307221654280840100b501a6002803709120f9419988c506aa270a02dc6730c06001423c855d0c5100ee020836f00be25ec4ec83c500360c0c02b803b006a001401b84830cc622e41f2810f03da26ec48f84c7007e0be438186ad00b6001401b80c90186271c1a2894a80bf006c020836f00ae00d4034824909921724087807300de07b4035803f0782017c17c406980360c0c02b803b008200d400280370906198c4d2802700d20f9403981a70d8222e42e3810f19ea01ba039c005006e0f9424184870be610ba034c041134a009c00d8057007600d40358d070996043c053806e8037015c01d8041090e122400d80731a3e074413b87a1034e172403780390d820924013806900d6341c0ac4069800a00dc24384890141006e020836f00ae00cc0028037090e12244ec8317137e03144bd81d104ee0f1406f81a7123e1b04366801b00d21be439289bb01431fd41f284b3119901a634b8069007231ac258869718e6068c0f48711135901ce020899304922a32037c0411286092448d406b808229f4124899080af0ffc02b899d00d6015c020803509121b3c1b789a512f617241db896300e6264c4bf804309d201bc4c8802b134636d2037c005069200da035c057133a0104244836f0b920fec4b1899280af00ec02084890daa01ac037896300ae0fcc05083fb151a09244df40a1808200ec36a83b91369015e2448963008200ec36a8005006e121c1a5833d00ae02841fd88c70f3e0c7c46e40a180822a34124831880af010402b406f8082195433185f5080601ae0208ab70492273202bcaa50492271a020c033006a001401b83e1115a190402b806b0142010435181a711be00e403789cb139a26ec1e1802909860be437c87030df61a64356874b079226fc0548759096603da054c0ab123d01be01a8033000a00dc45680a880830104019806b000a00dc01a88ad02d601ba050c06b0066001401b8641006a22b4020816b07d6136c2d4857d00df02f44d8406b80d604dc0198005006e190401a88ad00820fac26d85a90afa0384514406b826e01ac46f81a70142015c0138005006e0f8419c85cb027224b45388a6b0d9a037c036869b00dd04e602b8033006a001401b88ad07c204e41e68180827301ac05085cb039a219a09bc4d5026e010409c8a1b014225740198005006e01ac0d384c5007219041c685c706ba141209cc033006a001401b88ad00d6069c46f84c5007219041f080410aea0fac26d82770b8e16a4282857d0e92289c51483590d320f2209bc0a102fe015c0198005006e00d445683e1026e2aa41e1870b10cd04de178806b11be069c262803900ae009c0198005006e19041e782f910ce1bec3a585570a06171c2ad8979014200cc0208953039227f4078c4d5078d01ae0198005006e19040a1803480af00cc00280370c8200d402085c90d46261a019c05701e201ac0198005006e18f42e4815d048615f409b846907d6294209bc057005601ac00280370c7a135407881a7098a00e4019803b0082285c52b898d071a0f0c2e38d7905f103de1c685c70a09015e019803500d6015c08789cd01e2237c01d89cb034e001401b80f707d626ec26185c900520ee417c86f90d320f2418c40f7806601ac02089b10afa001437a803681e301ac0028037006a00cc078815d0c7a1a8a078c06b000a00dc07883eb0762122402b8963006a043c019803b008225ec4ce89931336261c4c8802b09960be437c8699079201cc4bf40f180d6133c01a85eb0066010428a815d130d015e0358033000a00dc02b80e101e20f9c52c871f139903c607885c900d600d412182fb14b103c60358033006a0bec4e6405780d600cc01a8041000a00dc2f584cf00ae26c44e286a280af03840358005006e015c1f38a590486267202bc4cf006a17ac02080570a2a) (ReplayFast.packedGroup 6 0x3040da80810fa20d340de81a7010e20746ae8677068e2cf43a7833b154207ac0e18b8515922dfc06e8b7c83d72ecc5658bab175203762af80dc810f002c0da87d1069a069c07a81bf019e1d3c40e8d5d0cee0bb459e865306761874491808703862e145bf8b7d0abe1462043cbb316f22eac0438ba883af2eac1aa8ba8836b03d400581c9037e368c03b80d1037e002c0e48da300f201dc6aa81b5008d0756261890c8393182c0e181cf15b906e619f8ae4836b042c01b41a7974e070c5bd41959766073c5794149807a139c00f84c30291002e0058047037e133440e8d5d032719dc1768b3d0be2142a005c193068e002a0c9c1cd0396011c0df89570bce368c292801300ee01e40db881d1aba19dc17680370a86193c25b828f04a608720c4c4c50312140a005c1c10396002c40e8cbd01ea357433b87d10e9e2fcc2af809d069e1fbc5f888e708b623ba07ac0f5103906261b1874c801707340e581bf0bce368c005800f00ee2c5c06a806702df2b14064878282930c1428181fd0d5503d66ae878a81bf0cfc5d340dd803e00ca06dcb1516260d5458b408984822ed2043c4c3036a0d5421e874880db35a437b406b821a00da023c2e9103901161c18537152d010e5cc81c9174210ec5cf4041813e0274467403597de1112011c633014100860b680d48007010400140079b561f9c28940038042000c011804501ce011c0038dd1006a10ac28981d3038d00d61318114804f08f41208bca804314ec00180310022003c2b0887f00c603d2003c00300c6001c0118003008a039c29d80f4800f0d241a68dd1000e0cfc020810f09a2008c001804501ce003c6d187d712c6011c0c48011004e18b40108790804f001c6e8833f0006008c02280e7008211ac2b083730a7215940e3810f0006134416c827300d614446eb85a309da00d2010c56108d600844e481c70a72159416c811f04e6036c6eb81950b4606e2010c0211119001e19a800680430dc444940079a32001c0d3802104920cfc5ce40218692001c01181a712c6009c0108249173500861a6835504922dc457081c9008613a4010806d018e021c35786990e0a1a5c185832101be03741fc8431173e32545c4402784922e62003cd1900460cd40034023809213c40b74007834e37441d889630062008c04481491bc20f8c19f8bdb183a2e746128c33186230bc021802708660fec06f838f0e46001c036834d1611052619f8c3481130fac19e8c3480470d246e883b112c600c40118c2d18362f646158de107c630a40a48c268047069c6e883b112c600c41a681eb1bc20f8c0118b99183e30845838027039a037c03680c70112064c357402386aa075c0118ba303aa2e820ebcb0b03ae2c320f5cc23174a2c3c1aa802283af0d540eac36d03d5008e0e680230952075a0a4c48b07f610741e44023818e008c0a481d483d7122c24f88ca83af031c036893303ab008c49f41d38d2234e20d3cdd1067e010423581a710961e0c1b88852831337442688421031214441ed84ed0821069e0018063000601140248047067e258c0d341b9978a315c1198c02834f039c07a8dd1082e14ec0e3897d0d2234e40c4879516b903d628984090401039e38688d503f1036e047821c806b058c0018047008a258c6e8818907e200d421f837c811b34dc165404180c6000e19f83491ba200c40738d1917ae03041d8834d066a035405780b31b7a036c0208bc715d6000c59540419a320104073834903a6374404683db00620ed45eb834d01aa36f407680db016602bc19a80c1076214d407a8bd5166208d45c840f580062ca41ab8b2e8007050401080f50d761ac40018087037e07140368da316fd023619f808d1a32039c5e18349179a074c0188dd117ae1a4c1a6833515da2f041aa8b2d02821efa046c34901ce010468c816f09da13c46e8808d034e10ac08785130eae07545d141a787120fc2046c33f011a0e240e9834901ce34645eb834d066a2bac574875f06aa10cc221885c811b0d246e880310712039c5eb816f0d26010468c84ed09e212e41d88081066a035405780b31b7a036c1f8842b021e144c3ab87e70a7214ec0eb8193034e06e403686af04ca02045918b9712e202320ebc2651735074e1a480e702de010427684f112c634645df80311ba22f5c349833f069a0ed457381d307e210ac08785130eae07545cc41d397760f6c5938bbd0282122c3f641a19b7a00541d7809517de0cac03f40e78692039a0c6c2d90d220282073c0311ba22f5c349833f076a010468c816f09da13c44b18dd101ce043c0e98d9307e217440c685b91921039e020816f09da13c425d803112c637443ab81a101ce144c0eac7e704c9074e020816f09da13ac5eb80c112c637440878d9307e206342838170831b042c0878d1917ae0634648879503a321ec1248231181106362788dd100620b746dd80ed1b7a06320d0c0411a3205bc27684f1097612e45eb803112c637443ab80e70a2634743f381a118ce005408a84230a72069c12b821b01d20b6c01b80cb0a7606e44b888971132223c44382211125069e29d82d081cf1844215831101cd068604a8d6e81cf0fc408a80e7075e057c633832b088d01060b784f109d62f5c0188dd109a237841f183eb0342144c2f5859d022a057c0b3816901f6319c0208095034e06bc6638335052d))) (q (ReplayFast.packedGroup 6 0x73c0e48049037e211417486770d7a2cf459284d512321a0a00cc00b1976000200bc04b00aa1632000c0150392002c0df8001002e159c0158d8b01e9005e0008015004a15940058551002e073c00c8ae5099a072429282df005212fc278805901cd00a6055808f0b41009600a8017039e002c0008aeb039206fc0124019802a005c0e78aeb000213340e4852500160b7c0148ac3019200642a8856500c213c425f80ab011e2bd41178ade8053005400b81cf15d600040e4800b05be06fc01285510aca05bc02c81f8804b00ac6c5818e8033007c00a8017039e002c0f4801915b600f40434019837e005400084cd039214942a1800b05be07c42788143034d000600a8017039e015c0dc800b002a005c0e78af300ae000456181bf0032362c56d80f50ab6052200cc0150392002c0f881ef002e073c57984c300ae00045618525037e1d1c37d874b00322b9c012855b126900660e7834315e20b7c0df8d7d09f601541bc86090032070c57a853d0c421e9c10588ee80330b7c00c400180ae005400b81cf15e6002c0f481bf067e2b9426180291b162b6c07a84e70ab60002014c1bf002a015c0e4800b03de07c403880250ab6005c0e78af3067e2b9457384e503aa00a456b4025804a03d202bc015002e073c5798aeb0abe002c02b8ac301921e942a887071aa61e9c153879880bb0d4c249874680af005400b81cf15d6002c0df80711b52063c01fc5510e0e354c5a3401989aa160c0de8542802f005c00c800b1b1606fc01f856701e900fe00b800b0032362c00a81bf175a063c019c70d0aca016200bc01500322dcc5d984e70016362c57181bf0066005c06f403395c62eb40638782805713342928056803300540e4800b03e2149416f81bf0056133427880190ace050c0d385428033005403e8acb0392149401584cd09e212fc00581f105be06fc00c80551afa36142dd86170076070c3044019802a2eb457180190186072429284cd09e212fc00581bf175236a401f805d0d4a1ab434c87050e0600cc25584a711e62e9c19a8bab03ae26f2019cba906120c1c1fc803303ad01f601584cd00fa159c2d8407d805601c400a81c9001607c416f81bf175a36a40b7818e806701f42388ceb067204cc1cd861a805700540058ae3017e2b2c06d8ba7067e00640618bb3175a157c19a8367175600cc01540db9596030c4a48bb2817f0054571800b017e2e9c19f8bad018e0cd41b3879d00aa075a05fc0151766072400581f103de2b8c0df80bf175a01c45d484e5002e0096198836a802f009400b40bf8986157c06388f30df61d2c38b837706a624d4015c0551751005e0ea855b01e9005600581bf01ba07b400b80150aca00ac030c70d00b30bb4018c2e1107900ae2b38565099a01d40ee85510a4a0b7c27881650c3212fc01d806f0b7a35cc09380a50012066200ac017068e002c0f685510ad6193c06e801703ba00543868161051e0cec0df80751a3a0d342ad8525039607a429b834f1a6e00c40158bdd187e2b442628304805700ac28d87030d5a018456a8be7188e032402c406183aa13842738407159e2f845f28bdf17c6032421987868063054c6d0401d982609245a0401583da002c2a8856b0c9e037400b855b039606fc19d834d06ce00540188ad5188e311400e80c9006601546214031898a00c461e8ad1003a191c02a8c3a8063131401581d509ca01546208ad30192018200ac07503ba0b7c0168049002a04ac14780e5026d005e00581ed0aa2037429281cd039606fc00b8d1d093a1c346c581b102c2357401884cd0aca159c03784bf09da13bc649847101b606d2018c1ed002e00c40e581cd15ee2c64273855b067e062458840318396073458c801703da002c386816101ba14940df849d0aa215ac58b86510c9e0a3c26281cb039a005c57b800b03da156c0f485370e122c4419a8b1515ee139c2a8855b03d2140c1828749158a1a6401883251b1e2c4c07680bf0446345a00bc00b03da154406e8525039a072c16f8017099a159427884bf0156023c58d416f8aca133429284f1097e023c6588b610a21005e0f680170706002c00b80dd03de035200bc1ed002e15a417681ba802f072c0e68b1903da156c58b816f009201c40338bd71626005c0c98b1083db002c0df85ab016607b410081ea80af015c2a1420183da0d1c00580dd0b5607b40f8807505be06fc64e802d10fe07f6633813683db002c2d580b301ba14940df81ed099a150c02b856103f1015e16f81f109e2015a0f6c00b0b5602cc0e681cb03d206fc58c81ed0ec207e457b86530cb6022c07c8ce10b2e19141a18349162e2c442af870883db002c2d58c8f03da19dc42241ed839a072c02480dd037e1af459e84d5108a0ba448c8b1a83d71d840fc853d01f233842cb8a9c80af142c2d9805681eb03d41c341c38a8613fc25f8687094906f631b80aa834f2584286805b19ed03760e081cb0016337c2f3833b17da0374696874300aa35745f581a70ed2159c3a78355036b1e7410388b4834f156c1a68be90056064e27281d481bb072c2f3800b037e03740e585e70016337c0df83470e9e063e1b980f5997a182206ec7b11a62257c04580f9008f189c27a859b1539002e0058d5d1039002e0058047037e20942668192810f017435286ad18d61c0c0c784a71949002e00581bf01ea) (q (ReplayFast.packedGroup 6 0x159400080530d86375c0508539199a0b3c1418024805b0d84068400580120014204802d0a25008e01182f6805b00240168005037e102400082d90d86063404d809d012a14e41a78c6702520b9401b80cb10a6319c131811308261ef442b849710b1001601681bf0012000402b8825008a0b7c07c81a510fa34c425684f104aa0764142827f0009011602c82df1a62076402d40338c66158401c402380461432016c009000e002400081bf008a0b7c0168d2d1a3a05742788086805b0b7c01680cf00ba13c402881170a2601640198d3080bb02cc02c81f8805b02cc06b802d0a2601640fc870f10fe13c40758cfc80b3022c2eb4045904a025404e809b037e011404080090002319c02c8115019601c4309876500060534035812b0a720b3202cc09b012a2ad202bc1bf0002027422f403383b201d429380f68063198432985f880370e041344009800206fc004801b006200b401981c713be0b64054403f819600b40918091007d00ce00489f5003600c406781bf0066102407c8d528067002440e40318012128c00489f5037e002440e840901f20b6402b801b0ec601c40008dc10d221f9c085805300621e5442b840f018a00cc2968d9c80af006c00489f503a62072029cda302ba35540578036809b18fc26a81030a8500a62948052804b20cc0148535038a27e200dc0250a72002402681bf038e10240128009009a06fc0e38001003603e46a982d900d9006e0df80f9004a002402681c7000225946a9864d068e006c02b883280370094004804d037e071c07c8d5306860164297800106da06dc00d82b50105015e2c78980806700c401985cd1065014e14381b6806700cc0e081cd160101360128a87013a009454380250a72009402680090fa200040df82cf070614dc04a809b1aa6035c10b8d64809b000401281bf08bd009600489f4802b014c18940118b5e05d2004c001002a004402b85510e8634b4004818b0b7e019c5eb800d005a0134348837f023e10240e98cfd1a1200c401284bb08ca105202bc011002a06fc42285ab1a62257c07c8555193633f2008c0110a7216242d5404d802a211469681ba8023005416f8001052a015c2a887431a5a338c0b080b7009a06ec1bf86911aa61f9c1b68347002200e4300878310b2214c0bd891700ba365c3de40578b56029400a81bf1a62015c13980f8814b00540df860914be34c2034c0470071003e00081bf001e1a1c31982df03ea31d40268068801f2cf452f8bd28013003c004409980a60c3a042c795107a21641ad885280c320f43798852802b000403086330c7606fc292853d002a0adc09e800f016e096416f803903f2011c27c8198802b018429c80010c8606fc0ae86090ee6018429c81bf0c1202cc000815d058e06c400a809b00ca0342030c061037e00040ae80990aa2354c1a1834702a2026403084090aa2354c198834306da00040df8059010a0b3c69b808380020a5442c80a5010621c443b89090f95020e33880a70f8e020c43740a7841205ec45087c4814b1e243bc82090f19026604285aa812f32d41a184ae810b01840df80b30ec207c404c81bf01661d84000815d05be00dc59e805080c3149400081bf05920a1c0ae82d1014a14dc05f84630aa2016413f82df010a094404b8039008e029c03080b90ec1025e32887fb00c2061407f81ef04c10186000829504ea099404b8061040e05f43c2878d13da1dfa030c78100c2211a04bc0970fd2019c08840bf8aa20b7c34485b30071029630480b3013a0354047c34302a1021e028818280d301a40cc40859092081c3c7405d909a216402e885280c3018441f407d87a605aa005c16b07ae314a004c009001501be43d81d10c922f42036c13b199901860bd867f0c961caa02ec4570eed01663478a4680af34c43298c98809f01cc1d5404b86822a52023c5c10b7a12fa01fcc67006d00f633c867b11cd00ce5c281c515e500c61d08aef038a2e0a015c33f01b100a60e081cd0c0d00960428ccc803f18cc31d8038800306fc69e8000802b0b7c6338182802313e40ab400b802221fa000c001068e002c00a80250066007a012c0150016007c2a88d5300621c3200fc0150002002c0df803d0b55005600083470002002c0df8015003e01242a8870f00560094696401f802a0124000800b037e00a4387801f005700b403680a4803f1c3c016887f05be06fc0fe8d30802b000400a800b003e1334278802b0aca011c19d8367009e00fc5658bad03ae03243ce403f8aca002c2a882df09e21a9c055808f096900ae00f8001001606fc015802919be1d3c698818e803f00041a680150096156c01f8acb174e2eb45d9801f0192130c3238ba900ba015201fc00b007e012e0df8001069a0054005833b06ce015464e818f176e2b345e48bbb003e17fc3a3404781661f542a88d2d1ae601bc0ee403d816607aa014c08b01f2147c02340258aa21c3c016887f05be077409b812b020e0394658828f0c9e15aa00cc0271655000600080190706002c00080b301a206fc00580150392149400080b3003200a4024802515c6211417486770d7a2cf426a89190b4100960df80150392149400c833f0016000405980290056065406081cf004a2b2c5d38a051752000400581bf002a072429280b300321524014c76103f2194c32d80f90aaa166c5634025802a) (ReplayFast.packedGroup 6 0x29e2020c005021600d466983eb02f20f8c2cc85eb04e602fc131858b00f60304165804105b60cfc093803b13d609fc28b812d01521f7c1548858825b31645e38b1d13aa2fd201dc0650075049e1658dbf00a5044e1f583e31b7e1c5409340a5825e281a002c3e9006a1664138811319a60fac0bc83e304e602fc17f812d0d2a029400280530121001603b828d000904b61f48d47006a09cc02080d0824f0f8c32f847d0422184a01ac0bf09b6168c2ed83e907d60f8c00d8cd309b6168c2bc838d01a6018c0328035024b1e5402980ca823b02745ab40d39a8e0d3419f80d2820f115422d886e80ff148c03f40e790162064404815b102d0226034810302820222048c069169d02261188b0480d32ec41188bfe80671a04019401d803a01a404880891649024611d82391669007600e8091174a091c591409781ce2e5a034c23d046e08fc5a8405d83c601a2022c441025a31f2014c12516d9008e1a4800d80ba1504085810f004609cc0068065005225e46ce809f022e15ec0cd402980ba00340118cc104da09cc087810b026201140ed82e70566012404b82d90a7e14cc1ef811d0051011666082ed0ca2364c022400d804609cc2a08107057e00342db897d0271003602e802305b209b408382b3001a0b9c6608273021e042c098853f0a66025c014c02900dd00362a5800d043101be3ca806e820f01740118273021e04c42a08cbd05da194c08384d50b6e1614093811706720d941b98134820f0174098810f00460bb43288d93198209b4022c045020e2132011c05d0a8203cc099810b03b629e40118048826701742a0810b198203cc53c80b301421bac091809f03ce03540ce81a906da03e2062c2dd018a09d2011c1db03ca018c03280b30f62028466f81230512008c1658593052e184a098c07100b9028e16582db0145026628b8098814700dc144803880ab337c0988055096627ea02ec133014632f40f285450266028c4be8cbd05820acc5ac878310aa21643de8837109a19cc0b9805c814704cc05181e505820afc139813701b20db409a4137825204cc13980a3057e0b0409a40e390b207ec42940a38266150405186b501c6027c0b080d906da0d0c0aa813481471504099813701461ad409cc129026904de09981290d6a150409b84130272049c1af841482731ad409a413785da19bc35a854104c61e0c42c885710a608240bd87bd09361ce43aa873b0eb621642c7827b0c4a192c14e8623089211346b18ced116104d642c885710a608243de41338266027c079413381e625cc4a680a114f104c666f80550ea62d0c0f9412b92f232441f941298f0621541ba8852824f11d46c64113843a03ec089411f8f6e1f0c3e281210f71047610d85590271045e26a854106861612083c3f3020b32440634045808a031a081cbb1164a050457140f990a620dc42c827d0f79004641e8857105a21643de8011109903de3218d3a81eb20f4135885681e71e0c41e820d10a9039602a80e481d3022c10e40e790ce3042072c8d1061a1b1c27b825e81bf0a2c09a40dd83462d2200ec01d172d036e045821e81af1a3417540c9819222ec15787dc8197301c5b38231179d029e25e80a681930a9415187f2818f12d40c040c58cca195c2fa408b81ca022a03ec82d0296215a005c00b02d60f5403e40c3815a119205fc54100cd0126024895e804f0a6c2be80e901ca009c10d402f805e1dbc69784dd0bf502ae2ac80aa817b089459b40299a6a00a205dc8350406206a034c2dd00d102e642c883710a605643de40b786da05c2054c9750fd9029e25b85428093371c0248dc5016607da022c3b10089017614e80f2800b001402e40038176000a052c131035d028616f8182813719ec20d40958b86243a048c243048a2d2a006c00d0151006600c8dc280fb0efc03e8c4e811703a401b40878432041410d40838c1a2d345d7823117f9002e629800b189605aa040c3ef00e60ff203dc53b00cd01de2a688d680eb033401b406d9b7a31c2033c001101d017602e86e51115017615282a30fa5016e03983ac80b3061403d861280a30b6c02840578db20e1200ac13f0029014e2b981910fe6113c472405182fe01aa022cd05057100ee544819a806717dc08784608053031420784be804f0b6c01b402380f62fbc19640098012000a007cc670229002663080ba800b0a8415582ad0fc500060df800100120014014878b12c2008c013803304de15840074033800a00a40df80010012008c6d58960804f001401481bf0002002401189610d1a1e2c16f84cd0a4a1af42d9803280330064013823f16bd00a6014800900a2159464c84cd000a128c671874301721c62014c05105b2002400081bf02ba00a402980bd00ee1cf40c68525008a1b0c39e8c9b172500a629281bf0002014416c8009005200ec0c685090d85014e02880090aca3262023c0471a95014600281ba808b0b7c2b284cd017e02843614025823a1262002c009000206fc00284cd0046009441282df0089009626682d91b561a342f08103004a150a022c7b10a8618ec012c6330142143a011c4cd05ee342c31d887d05b2008a002c0050012009405981fe804b011400280090ace00040128a8901b200842b286c3103a02840c38539056a119c6634025804a0116204881c804b00140048567037e133454b8a890042)))) (q (q (ReplayFast.packedGroup 6 0x31d40758b61141618d2016c01f019a01940318051002e10b41b68067033a150407c4019802e109c00f80cd0006043421b80e100ca018c028803702361024216806700322d842dc8d450976036a00cc37b06da104c03d884d00322afc19f802d0892047c24a87390c1e33140bb82a3106900b6426800b0bca02ac2a08468803f00ac033809f0059006e05d883a802f00ac001837b070210bc080801705ba039464088b3003e03b423e861305a5005e033802b013e0dec0018381085e005c03d801b00c60194066885310ae212c3de881f10aa2134416847b007a026c2a380510b5e1cdc41b82d504062164271883c803700ac00d40178202000c16f8c8f016610dc00b801f009206ac30980730822194432c866100be1b82015c10f00ce01ec006834d005500a60328029016636f46078dc50fb6012a014cdc700c610dc0208199105612ec27c8029082101066e380031902007c04580590ce900be5a28c15078630ba014c003086e016a00fc2791901006e00182d2803321b43e3882f10de20e42298120801323442dc842e80070024031800300ca1a4a004c02f013a000e0348002800b351c525400380f60014004801902ce02bc0598111019a184c17480030096084c6608a1d1029000e03d801902ce001400481150856044417480b300060ec440a81bf04ca330404b883d05461ef200cc009000a006c068806500ce00640c2800f00f233040f34019800a002417480050036006400ec101022900660688cc100ce019400d8009000a000c03d811501f6319c00c801f035606b400e80d5043216741a18077112a1ed404480bd0205007e08a80fb01fa000c03d824f003a16640d087c88033002406880650036001408a8c671982019c0f381ad0031007606185fa8037019c06880650012018c028810d0856001466082e903ce149400c82dd086e007c29f80468033099400e8deb05322252004c01b005e00a400280090082059c08a80cd016602bc0b6816703c2019403184230856026402181e3042a333403d80c10031012e12d825d09f21dea022c7e11b79010e03d80c10086138c1598c990ca602dc07140438a8209940424041801207840178029000a000c0c280d506da010402182d909c636ac638812b022e01ba021c18506da010402186650cae19a40b485410145010e63880f706860cc4046808080830a54211842b00d60b6401d4009805e01940148005000601ec004811502ce03ec08080f7167a029c2328c6701e201fa004c00905b200bc014800500f60304211810d00d602640508075015e326432987631b4602dc316880e801300bc01480050006002416e80ff030a028403a8517015e11cc0ef835106520b4407f863b0c6614f402e40098006010c02283430012233c1fb40098086011403d8343005e01940148003066200240b480fb02020ff41fb80f7102a34dc1cd8d510081002603d8008808b00140cb4043805e00a403d810d001100ee3ca8042805f001401640298052006e214801a805300bc4a680050ebe051c01482b306da051c071402f929a00ec2a0802e80770294163402f814a0b2a014c0a5059d0016033807b001a000e002809d000600140148475081900a600180050052019403183e50d1500a6088811907ca0e92002c34d00520bf4697802f000a000c014806707ca108c214842b067e0434032803b01aa1d7c01080b3016a026419a8541008a01ec060804b03c6006605b8018809701ec0608019016e216405488ed0ca6163c0838c9904ca30e201dc02907b60cfc01d401f85ba0614045801e80870994030402f867e000c0cb40298052000c0258110805300b4001c003013a0cfc001875f1109007e03c80de80070cfc001810f0dd9000e00180d28013028440a4003869200141f88cd3003e000c13681048007007c0018009000a0fc40858275018a00a403283990e6a36f43098c71025e01e402a8094805300141f88cd3005e031a00fc029003e0b04033401f8052000c004800507e201940858275018a010c1cb83990e6a170c02686db10ea007a026c21f050201b2021c46d19a600141f8802f00dd00a6001800919a600141f8804304da12bc648804d072a014c06587d90052173442b404d87e23244257806e80870b4404f833f006701ec09380d4805f00bc64a4003800a0fc413882730006324466980c6805f0e7423e86128007135c002807b000600bc01985310b6500be002807b00060b4416585531a92005603d8a78800b0fac1f48005002a0274206401587d2001401780150232045400d80ff020203ec6e6829b0f2a020a020c04d167a171200ac015005e136c1f4800507d6051c08a80fb01fe0a6c08c8dcd003604040af85a30736049200ac02f09b60fa4002801b07d60f8c08a80ff020203ec0b4815f023201946e6829b04ca010431c8631002a01a4021879501b901a604f8066808303ec07f829b0b4615e401a402f80f6136c1f480050232000c00d811501fe03ec0b3815f07d60f8c2ce8599005e337414d84450082035c147807700a601a2020ccdd00ca102401ac15f05a20b2c14981ad18cd000e3dd8002800b0fa41f58005023a00141f5806300ca02743454005817e0fac01a82730b3209c40bc8005021601040898cd3012101a652d8b4f01d201a2048c053025a0324048412d80f624bc07481278166) (q (ReplayFast.packedGroup 4 0x19400d80cf06da009417481e7001e06ac00a402580060024012802709c610242d240278012000c032811501fe009c0148cdd0c7e00d2014c2950b4a20a431c84a10075009608a80ff01f617ec01282ef056608640374025822a03fc032807b14f2007e00781ab0091006e6608019802e002408c4017867e002c033400d80f611fa002c009000a0024560400b80f60032004c00b00ce027c65d802100ce027c0058a890ebe145c004801188120052004c0170012019c04f800b01aa02bc06c8065151200ac20980030162006c00c82ef08de00440258213008a330450e4019813e2a2403d80c1085e02dc00c86610871006e033809f001601c406c401780ce027c00580d900ca000c390400980ce002c04f80d9000600ac0328721002e2a2400482ef084a006c001804b1a0a03d4017401b8006019c015800b013e03640328721002e002423782ef08260042004c00b00ce02c4001809f01b2035403880af151200ac2178029001200641d188b9005e194469c826480331504406401780062132005c017081210b41b680670826000c03d800b05be0b6c19f81450a82213403b80b910461ed400d83d107ae18ac012400b8006005c213801f019a01ec00c80ad009e17a46e8884d0686002a00cc01f002e033403280630056014400c802d0092) (ReplayFast.packedGroup 3 0x1c00480d50166019c031800500ca067c03d82bf14f10026003810b000a048c03a4007800a027406c8069000a25340474005800e0014031801100ca0024005800f0026005408a80ff0166012406a81b3036212b200ac0931975004603380110016002400181150202005427182ef05d2164420a82b30171002e03380050006002c0328720800f005c00382df05b22a8a00bc009000e05a408a833f0015001e033801b0006001c03d85130bba133c2eb85e3007202b431785a8800f006403d801b0a26002400b80fd00ca003c0098007006235fc53c401b80ce002400b801d0035007e032801e8037005c0048019019a))) (q (ReplayFast.packedGroup 2 0x40b1815106860082000c005013a001c007800500161d7c0048a89022a03540328003001a04240a7840905de004421780010b0e039a008c0b50166262c02b840b010e03ba007c00500121dd4019800b80ce001c002800900f61dd4005811501fe007c53c400b800a001c066812300d500260038005007e) (q (ReplayFast.packedGroup 1 0x207c6ab800300ce138c07140078812019c42a8783040a207c6ab84e300f9001613682ee80070afc6ae800300461dd2001c2bf1b190006002809d000a) (ReplayFast.packedGroup 0 0x100f603cc42a8783000e00140948067040a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22142 : (runProg 6 (evenMask 217) (s22142,get4 s22142 0) p22142).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H1_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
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
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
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
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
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
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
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
  have Z2148 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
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
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2470 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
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
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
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
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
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
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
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
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4213 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [30, 46] 0 1 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5934 := (m.poolC false [43] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [18, 29, 40] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [27, 34, 40] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [27, 36, 40] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  intro h20 h24 h36 h74 h76 h80 h84 h88 h90 h100 h102 h118
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u38 := (R u102 Z1924 102)
  have u49 := Z2507
  have u113 := Z2508
  have u54 := (R u118 Z2753 118)
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R (R (R (R Z4213 u20 20) u36 36) u84 84) u100 100)
  have u81 := (R (R (R (R Z4214 u20 20) u36 36) u84 84) u100 100)
  have u33 := (R (R (R (R Z4215 u20 20) u36 36) u84 84) u100 100)
  have u97 := (R (R (R (R Z4216 u20 20) u36 36) u84 84) u100 100)
  have u26 := (R (R (R (R (R Z5225 u20 20) u36 36) u84 84) u90 90) u100 100)
  have good : Claims4 f s22142 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z5184,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u24 Z1190 24),Z6308,(R u24 Z1190 24),(R u24 Z1190 24)⟩,⟨Z2203,Z7587,Z2203,Z2203⟩,Z3124⟩,⟨⟨Z247,Z5315,Z247,Z247⟩,⟨Z1479,Z6580,Z1479,Z1479⟩,(R u63 (R u15 Z2421 15) 63),(R u127 Z3291 127)⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z5853,(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨(R (R Z1762 u97 97) u100 100),Z6943,(R (R Z1762 u97 97) u100 100),(R (R Z1762 u97 97) u100 100)⟩,(R Z2668 u36 36),Z3639⟩,⟨⟨(R (R Z887 u17 17) u20 20),(R Z6110 u74 74),(R (R Z887 u17 17) u20 20),(R (R Z887 u17 17) u20 20)⟩,⟨(R u102 Z2071 102),Z7195,(R u102 Z2071 102),(R u102 Z2071 102)⟩,(R u113 Z2953 113),(R (R Z4773 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z5215 u20 20) u84 84),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1287 u81 81),Z6420,(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨Z2271,Z7656,Z2271,Z2271⟩,Z3196⟩,⟨⟨(R u102 Z291 102),Z5411,(R u102 Z291 102),(R u102 Z291 102)⟩,⟨(R u26 Z1511 26),Z6642,(R u26 Z1511 26),(R u26 Z1511 26)⟩,(R Z2503 u80 80),Z3325⟩,⟨⟨(R u15 Z634 15),Z5968,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R (R Z1893 u33 33) u38 38),(R Z7040 u74 74),(R (R Z1893 u33 33) u38 38),(R (R Z1893 u33 33) u38 38)⟩,(R u118 (R u113 Z2731 113) 118),Z3703⟩,⟨⟨Z1026,(R Z6160 u74 74),Z1026,Z1026⟩,⟨Z2121,Z7233,Z2121,Z2121⟩,Z3012,(R (R Z4863 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z5263 u20 20) u84 84),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u26 Z1304 26),Z6468,(R u26 Z1304 26),(R u26 Z1304 26)⟩,⟨Z2342,Z7698,Z2342,Z2342⟩,Z3222⟩,⟨⟨Z353,Z5734,Z353,Z353⟩,⟨Z1541,(R Z6713 u74 74),Z1541,Z1541⟩,(R u49 Z2543 49),Z3452⟩,⟨⟨Z689,Z6020,Z689,Z689⟩,⟨(R u102 Z1963 102),(R Z7107 u74 74),(R u102 Z1963 102),(R u102 Z1963 102)⟩,(R u118 (R u102 Z2799 102) 118),Z3763⟩,⟨⟨(R u24 Z1077 24),Z6202,(R u24 Z1077 24),(R u24 Z1077 24)⟩,⟨Z2144,Z7266,Z2144,Z2144⟩,(R u127 Z3062 127),(R (R Z5066 u20 20) u84 84)⟩⟩,⟨⟨⟨(R (R (R Z167 u12 12) u20 20) u36 36),(R (R Z5292 u20 20) u84 84),(R (R (R Z167 u12 12) u20 20) u36 36),(R (R (R Z167 u12 12) u20 20) u36 36)⟩,⟨Z1393,Z6530,Z1393,Z1393⟩,(R Z2373 u38 38),(R u127 Z3257 127)⟩,⟨⟨(R u1 Z423 1),(R (R Z5779 u36 36) u100 100),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1606,Z6905,Z1606,Z1606⟩,Z2594,Z3519⟩,⟨⟨(R u79 Z748 79),Z6068,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z2002,(R Z7158 u74 74),Z2002,Z2002⟩,(R u118 Z2886 118),Z3864⟩,⟨⟨(R u118 Z1120 118),Z6246,(R u118 Z1120 118),(R u118 Z1120 118)⟩,⟨Z2168,Z7346,Z2168,Z2168⟩,Z3106,Z5145⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z5195 u20 20) u84 84),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u24 Z1197 24),Z6336,(R u24 Z1197 24),(R u24 Z1197 24)⟩,⟨Z2214,Z7626,Z2214,Z2214⟩,(R u63 Z3138 63)⟩,⟨⟨(R Z270 u38 38),Z5369,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1483,Z6592,Z1483,Z1483⟩,(R u127 (R u79 Z2447 79) 127),(R u127 Z3295 127)⟩,⟨⟨(R u79 Z557 79),(R Z5882 u74 74),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R (R Z1789 u33 33) u36 36),Z6975,(R (R Z1789 u33 33) u36 36),(R (R Z1789 u33 33) u36 36)⟩,Z2684,Z3647⟩,⟨⟨(R (R Z915 u81 81) u90 90),(R Z6124 u74 74),(R (R Z915 u81 81) u90 90),(R (R Z915 u81 81) u90 90)⟩,⟨Z2083,Z7215,Z2083,Z2083⟩,Z2961,(R (R Z4780 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z5221 u20 20) u84 84),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u26 Z1292 26),Z6432,(R u26 Z1292 26),(R u26 Z1292 26)⟩,⟨(R u76 Z2281 76),Z7662,(R u76 Z2281 76),(R u76 Z2281 76)⟩,(R Z3201 u54 54)⟩,⟨⟨(R u15 Z315 15),(R (R Z5470 u36 36) u100 100),(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1516,Z6656,Z1516,Z1516⟩,(R u49 Z2510 49),Z3355⟩,⟨⟨(R u79 Z648 79),Z5988,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u102 Z1905 102),(R Z7045 u74 74),(R u102 Z1905 102),(R u102 Z1905 102)⟩,(R u113 Z2744 113),Z3719⟩,⟨⟨Z1051,Z6172,Z1051,Z1051⟩,⟨(R Z2131 u97 97),Z7239,(R Z2131 u97 97),(R Z2131 u97 97)⟩,(R Z3016 u90 90),Z4880⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z5267 u20 20) u84 84),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u26 Z1308 26),Z6484,(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨Z2348,Z7754,Z2348,Z2348⟩,(R u63 Z3233 63)⟩,⟨⟨(R u24 Z372 24),(R (R Z5763 u36 36) u100 100),(R u24 Z372 24),(R u24 Z372 24)⟩,⟨(R Z1548 u90 90),Z6749,(R Z1548 u90 90),(R Z1548 u90 90)⟩,(R u49 Z2550 49),Z3465⟩,⟨⟨Z695,Z6034,Z695,Z695⟩,⟨(R u118 (R u102 Z1967 102) 118),(R Z7113 u74 74),(R u118 (R u102 Z1967 102) 118),(R u118 (R u102 Z1967 102) 118)⟩,(R u63 Z2826 63),Z3793⟩,⟨⟨Z1082,Z6210,Z1082,Z1082⟩,⟨Z2149,Z7275,Z2149,Z2149⟩,Z3073,(R (R Z5070 u20 20) u84 84)⟩⟩,⟨⟨⟨Z194,(R (R Z5296 u20 20) u84 84),Z194,Z194⟩,⟨Z1401,Z6538,Z1401,Z1401⟩,Z2384,(R u127 Z3261 127)⟩,⟨⟨(R u65 Z449 65),(R (R Z5784 u36 36) u100 100),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R (R Z1653 u80 80) u88 88),Z6909,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,(R u49 Z2610 49),Z3589⟩,⟨⟨(R u79 Z752 79),Z6076,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z2028,(R Z7166 u74 74),Z2028,Z2028⟩,(R u118 Z2899 118),Z3874⟩,⟨⟨Z1129,Z6260,Z1129,Z1129⟩,⟨Z2176,Z7434,Z2176,Z2176⟩,Z3111,(R (R Z5151 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z5201 u20 20) u84 84),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u26 Z1236 26),Z6348,(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨Z2241,Z7633,Z2241,Z2241⟩,(R u127 Z3153 127)⟩,⟨⟨Z275,(R (R Z5377 u36 36) u100 100),Z275,Z275⟩,⟨Z1497,Z6612,Z1497,Z1497⟩,Z2470,(R u127 Z3299 127)⟩,⟨⟨(R (R u76 (R Z612 u74 74) 76) u80 80),Z5934,(R (R u76 (R Z612 u74 74) 76) u80 80),(R (R u76 (R Z612 u74 74) 76) u80 80)⟩,⟨(R (R Z1814 u97 97) u100 100),Z6982,(R (R Z1814 u97 97) u100 100),(R (R Z1814 u97 97) u100 100)⟩,(R (R Z2697 u84 84) u100 100),Z3670⟩,⟨⟨(R (R Z941 u17 17) u20 20),(R Z6132 u74 74),(R (R Z941 u17 17) u20 20),(R (R Z941 u17 17) u20 20)⟩,⟨(R Z2107 u33 33),Z7223,(R Z2107 u33 33),(R Z2107 u33 33)⟩,(R u26 Z2981 26),(R (R Z4789 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z5244 u20 20) u84 84),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u26 Z1296 26),Z6440,(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨Z2295,Z7668,Z2295,Z2295⟩,Z3210⟩,⟨⟨(R u79 Z331 79),(R (R Z5667 u36 36) u100 100),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1520,Z6672,Z1520,Z1520⟩,(R u49 (R (R Z2524 u17 17) u33 33) 49),Z3375⟩,⟨⟨(R u79 Z659 79),Z5996,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u118 (R u102 Z1953 102) 118),(R Z7049 u74 74),(R u118 (R u102 Z1953 102) 118),(R u118 (R u102 Z1953 102) 118)⟩,(R u118 (R u102 Z2787 102) 118),Z3735⟩,⟨⟨Z1063,Z6184,Z1063,Z1063⟩,⟨Z2136,Z7244,Z2136,Z2136⟩,(R u63 Z3037 63),Z4895⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R (R (R Z5272 u20 20) u36 36) u84 84) u100 100),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1369,Z6496,Z1369,Z1369⟩,⟨Z2354,Z7762,Z2354,Z2354⟩,(R u127 Z3249 127)⟩,⟨⟨(R (R Z400 u80 80) u88 88),(R (R Z5768 u36 36) u100 100),(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨(R Z1552 u90 90),Z6829,(R Z1552 u90 90),(R Z1552 u90 90)⟩,(R u113 Z2570 113),Z3491⟩,⟨⟨(R (R Z719 u74 74) u80 80),Z6050,(R (R Z719 u74 74) u80 80),(R (R Z719 u74 74) u80 80)⟩,⟨(R u102 Z1972 102),(R Z7127 u74 74),(R u102 Z1972 102),(R u102 Z1972 102)⟩,(R u127 Z2841 127),Z3823⟩,⟨⟨Z1093,Z6220,Z1093,Z1093⟩,⟨Z2153,Z7286,Z2153,Z2153⟩,Z3088,Z5083⟩⟩,⟨⟨⟨(R u65 Z221 65),(R (R Z5305 u20 20) u84 84),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u76 Z1430 76),Z6548,(R u76 Z1430 76),(R u76 Z1430 76)⟩,(R u102 Z2389 102),(R u63 Z3265 63)⟩,⟨⟨(R u26 Z469 26),Z5818,(R u26 Z469 26),(R u26 Z469 26)⟩,⟨Z1712,Z6913,Z1712,Z1712⟩,(R u113 Z2624 113),Z3615⟩,⟨⟨(R (R u79 Z757 79) u80 80),Z6090,(R (R u79 Z757 79) u80 80),(R (R u79 Z757 79) u80 80)⟩,⟨Z2039,Z7176,Z2039,Z2039⟩,(R u49 Z2926 49),Z3881⟩,⟨⟨Z1168,Z6276,Z1168,Z1168⟩,⟨(R Z2185 u74 74),Z7440,(R Z2185 u74 74),(R Z2185 u74 74)⟩,Z3115,(R (R Z5155 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R Z5207 u20 20) u84 84),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z1282 u81 81) u90 90),Z6410,(R (R Z1282 u81 81) u90 90),(R (R Z1282 u81 81) u90 90)⟩,⟨Z2248,Z7651,Z2248,Z2248⟩,(R u127 Z3165 127)⟩,⟨⟨Z285,(R (R Z5381 u36 36) u100 100),Z285,Z285⟩,⟨Z1503,Z6628,Z1503,Z1503⟩,Z2478,Z3318⟩,⟨⟨(R (R u76 (R Z617 u74 74) 76) u80 80),(R Z5958 u74 74),(R (R u76 (R Z617 u74 74) 76) u80 80),(R (R u76 (R Z617 u74 74) 76) u80 80)⟩,⟨Z1885,Z6989,Z1885,Z1885⟩,(R u49 Z2712 49),Z3691⟩,⟨⟨(R (R Z967 u81 81) u84 84),(R Z6146 u74 74),(R (R Z967 u81 81) u84 84),(R (R Z967 u81 81) u84 84)⟩,⟨Z2113,Z7229,Z2113,Z2113⟩,Z2994,(R (R Z4849 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z5254 u20 20) u84 84),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u26 Z1300 26),Z6454,(R u26 Z1300 26),(R u26 Z1300 26)⟩,⟨Z2303,Z7684,Z2303,Z2303⟩,Z3216⟩,⟨⟨(R u79 Z343 79),(R (R Z5714 u36 36) u100 100),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1534,Z6692,Z1534,Z1534⟩,(R u113 Z2530 113),Z3412⟩,⟨⟨Z678,Z6008,Z678,Z678⟩,⟨(R u118 (R u102 Z1958 102) 118),(R Z7100 u74 74),(R u118 (R u102 Z1958 102) 118),(R u118 (R u102 Z1958 102) 118)⟩,(R u118 (R u102 Z2793 102) 118),Z3759⟩,⟨⟨(R Z1072 u81 81),Z6194,(R Z1072 u81 81),(R Z1072 u81 81)⟩,⟨Z2140,Z7256,Z2140,Z2140⟩,(R u127 Z3051 127),(R (R Z5061 u20 20) u84 84)⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),(R (R (R (R Z5276 u20 20) u36 36) u84 84) u100 100),(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨Z1381,Z6516,Z1381,Z1381⟩,⟨Z2361,Z7827,Z2361,Z2361⟩,(R u127 Z3253 127)⟩,⟨⟨(R (R Z405 u80 80) u88 88),(R (R Z5774 u36 36) u100 100),(R (R Z405 u80 80) u88 88),(R (R Z405 u80 80) u88 88)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z6886 u74 74),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,(R u118 (R u113 Z2574 113) 118),Z3498⟩,⟨⟨(R u15 Z727 15),Z6060,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1983,(R Z7134 u74 74),Z1983,Z1983⟩,Z2855,Z3858⟩,⟨⟨Z1110,Z6232,Z1110,Z1110⟩,⟨Z2157,Z7335,Z2157,Z2157⟩,Z3095,Z5135⟩⟩,⟨⟨⟨(R u65 Z237 65),(R (R Z5309 u20 20) u84 84),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1452,Z6560,Z1452,Z1452⟩,Z2401,(R u63 Z3269 63)⟩,⟨⟨(R u15 Z531 15),Z5845,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R (R Z1736 u33 33) u36 36),Z6934,(R (R Z1736 u33 33) u36 36),(R (R Z1736 u33 33) u36 36)⟩,(R u113 Z2635 113),Z3632⟩,⟨⟨(R u15 Z766 15),(R Z6102 u74 74),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u102 Z2059 102),Z7191,(R u102 Z2059 102),(R u102 Z2059 102)⟩,(R u113 Z2943 113),(R (R Z4751 u20 20) u84 84)⟩,⟨⟨(R Z1180 u88 88),Z6292,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2189,Z7573,Z2189,Z2189⟩,Z3120,Z5168⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z5187,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u24 Z1191 24),Z6310,(R u24 Z1191 24),(R u24 Z1191 24)⟩,⟨Z2204,Z7613,Z2204,Z2204⟩,(R u63 Z3127 63)⟩,⟨⟨Z261,Z5316,Z261,Z261⟩,⟨Z1480,Z6584,Z1480,Z1480⟩,(R u127 (R u79 Z2437 79) 127),(R u127 Z3292 127)⟩,⟨⟨(R u79 Z550 79),Z5863,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1765,Z6945,Z1765,Z1765⟩,(R (R Z2670 u20 20) u36 36),Z3641⟩,⟨⟨(R (R (R Z911 u81 81) u84 84) u90 90),(R Z6112 u74 74),(R (R (R Z911 u81 81) u84 84) u90 90),(R (R (R Z911 u81 81) u84 84) u90 90)⟩,⟨(R u102 Z2072 102),Z7197,(R u102 Z2072 102),(R u102 Z2072 102)⟩,(R u113 Z2955 113),(R (R (R (R Z4774 u20 20) u36 36) u84 84) u100 100)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z5218 u20 20) u84 84),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u26 Z1289 26),Z6424,(R u26 Z1289 26),(R u26 Z1289 26)⟩,⟨(R u76 Z2272 76),Z7659,(R u76 Z2272 76),(R u76 Z2272 76)⟩,(R Z3198 u54 54)⟩,⟨⟨(R u102 Z293 102),Z5412,(R u102 Z293 102),(R u102 Z293 102)⟩,⟨(R u26 Z1512 26),Z6644,(R u26 Z1512 26),(R u26 Z1512 26)⟩,(R Z2504 u80 80),Z3327⟩,⟨⟨(R u79 Z645 79),Z5970,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R (R Z1894 u33 33) u38 38),(R Z7041 u74 74),(R (R Z1894 u33 33) u38 38),(R (R Z1894 u33 33) u38 38)⟩,(R u118 (R u113 Z2732 113) 118),Z3706⟩,⟨⟨Z1039,(R Z6166 u74 74),Z1039,Z1039⟩,⟨Z2122,Z7234,Z2122,Z2122⟩,(R Z3013 u90 90),(R (R Z4864 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z5264 u20 20) u84 84),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u26 Z1305 26),Z6472,(R u26 Z1305 26),(R u26 Z1305 26)⟩,⟨Z2343,Z7702,Z2343,Z2343⟩,(R u118 Z3223 118)⟩,⟨⟨(R u24 Z365 24),Z5751,(R u24 Z365 24),(R u24 Z365 24)⟩,⟨Z1542,Z6714,Z1542,Z1542⟩,(R u49 Z2544 49),Z3458⟩,⟨⟨Z690,Z6028,Z690,Z690⟩,⟨(R u118 (R u102 Z1964 102) 118),(R Z7108 u74 74),(R u118 (R u102 Z1964 102) 118),(R u118 (R u102 Z1964 102) 118)⟩,(R u118 Z2801 118),Z3764⟩,⟨⟨(R u24 Z1078 24),Z6204,(R u24 Z1078 24),(R u24 Z1078 24)⟩,⟨Z2145,Z7272,Z2145,Z2145⟩,(R u127 Z3063 127),(R (R Z5067 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u76 Z172 76),(R (R Z5293 u20 20) u84 84),(R u76 Z172 76),(R u76 Z172 76)⟩,⟨Z1394,Z6532,Z1394,Z1394⟩,(R u102 Z2376 102),(R u127 Z3258 127)⟩,⟨⟨(R u1 Z426 1),(R (R Z5781 u36 36) u100 100),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u24 Z1617 24),Z6906,(R u24 Z1617 24),(R u24 Z1617 24)⟩,(R u49 Z2596 49),Z3572⟩,⟨⟨(R u79 Z749 79),Z6070,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z2004,(R Z7159 u74 74),Z2004,Z2004⟩,(R u118 Z2888 118),Z3866⟩,⟨⟨(R u118 Z1121 118),Z6248,(R u118 Z1121 118),(R u118 Z1121 118)⟩,⟨Z2170,Z7347,Z2170,Z2170⟩,Z3108,Z5147⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z5196 u20 20) u84 84),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u24 Z1198 24),Z6338,(R u24 Z1198 24),(R u24 Z1198 24)⟩,⟨Z2217,Z7627,Z2217,Z2217⟩,(R u63 Z3140 63)⟩,⟨⟨(R Z271 u38 38),Z5372,(R Z271 u38 38),(R Z271 u38 38)⟩,⟨Z1490,Z6598,Z1490,Z1490⟩,Z2465,(R u127 Z3296 127)⟩,⟨⟨(R u76 Z599 76),Z5886,(R u76 Z599 76),(R u76 Z599 76)⟩,⟨(R Z1791 u33 33),Z6977,(R Z1791 u33 33),(R Z1791 u33 33)⟩,(R Z2694 u100 100),Z3661⟩,⟨⟨Z917,(R Z6126 u74 74),Z917,Z917⟩,⟨Z2084,Z7216,Z2084,Z2084⟩,Z2965,(R (R Z4781 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z5236 u20 20) u84 84),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u26 Z1293 26),Z6434,(R u26 Z1293 26),(R u26 Z1293 26)⟩,⟨(R u76 Z2284 76),Z7663,(R u76 Z2284 76),(R u76 Z2284 76)⟩,(R Z3202 u54 54)⟩,⟨⟨(R u15 Z318 15),Z5485,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨(R u26 Z1517 26),Z6660,(R u26 Z1517 26),(R u26 Z1517 26)⟩,(R u49 Z2514 49),Z3357⟩,⟨⟨(R u79 Z656 79),Z5990,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u102 Z1906 102),(R Z7046 u74 74),(R u102 Z1906 102),(R u102 Z1906 102)⟩,(R u113 Z2745 113),Z3722⟩,⟨⟨Z1052,Z6174,Z1052,Z1052⟩,⟨(R Z2133 u97 97),Z7240,(R Z2133 u97 97),(R Z2133 u97 97)⟩,(R Z3017 u90 90),Z4884⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R (R (R Z5269 u20 20) u36 36) u84 84) u100 100),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1341,Z6490,Z1341,Z1341⟩,⟨Z2349,Z7755,Z2349,Z2349⟩,(R u63 Z3237 63)⟩,⟨⟨Z380,(R (R Z5764 u36 36) u100 100),Z380,Z380⟩,⟨(R Z1549 u90 90),Z6753,(R Z1549 u90 90),(R Z1549 u90 90)⟩,(R u49 Z2551 49),Z3467⟩,⟨⟨Z705,Z6036,Z705,Z705⟩,⟨(R u102 Z1968 102),(R Z7117 u74 74),(R u102 Z1968 102),(R u102 Z1968 102)⟩,(R u127 Z2834 127),Z3794⟩,⟨⟨(R u24 Z1087 24),Z6212,(R u24 Z1087 24),(R u24 Z1087 24)⟩,⟨Z2150,Z7277,Z2150,Z2150⟩,Z3082,(R (R Z5071 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u1 Z200 1),(R (R Z5297 u20 20) u84 84),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u26 Z1407 26),Z6540,(R u26 Z1407 26),(R u26 Z1407 26)⟩,(R u102 Z2385 102),(R u127 Z3262 127)⟩,⟨⟨(R u65 Z450 65),(R (R Z5785 u36 36) u100 100),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R Z1655 u80 80),Z6910,(R Z1655 u80 80),(R Z1655 u80 80)⟩,(R u113 Z2621 113),Z3596⟩,⟨⟨(R u79 Z753 79),Z6080,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z2029,(R Z7167 u74 74),Z2029,Z2029⟩,(R Z2910 u88 88),Z3875⟩,⟨⟨(R u24 Z1130 24),Z6264,(R u24 Z1130 24),(R u24 Z1130 24)⟩,⟨Z2179,Z7435,Z2179,Z2179⟩,Z3112,(R (R Z5152 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z5204 u20 20) u84 84),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1273,Z6404,Z1273,Z1273⟩,⟨Z2242,Z7642,Z2242,Z2242⟩,(R u127 Z3154 127)⟩,⟨⟨Z276,(R (R Z5378 u36 36) u100 100),Z276,Z276⟩,⟨Z1499,Z6616,Z1499,Z1499⟩,Z2475,(R u127 Z3300 127)⟩,⟨⟨(R (R u76 (R Z613 u74 74) 76) u80 80),Z5942,(R (R u76 (R Z613 u74 74) 76) u80 80),(R (R u76 (R Z613 u74 74) 76) u80 80)⟩,⟨(R (R Z1815 u97 97) u100 100),Z6983,(R (R Z1815 u97 97) u100 100),(R (R Z1815 u97 97) u100 100)⟩,(R (R Z2698 u84 84) u100 100),Z3680⟩,⟨⟨(R (R Z964 u81 81) u84 84),(R Z6136 u74 74),(R (R Z964 u81 81) u84 84),(R (R Z964 u81 81) u84 84)⟩,⟨(R Z2108 u33 33),Z7224,(R Z2108 u33 33),(R Z2108 u33 33)⟩,(R u26 Z2984 26),Z4795⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z5245 u20 20) u84 84),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u26 Z1297 26),Z6446,(R u26 Z1297 26),(R u26 Z1297 26)⟩,⟨Z2300,Z7669,Z2300,Z2300⟩,(R u118 Z3212 118)⟩,⟨⟨(R u79 Z334 79),Z5688,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1528,Z6676,Z1528,Z1528⟩,(R u113 Z2525 113),Z3376⟩,⟨⟨(R u79 Z660 79),Z5998,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u102 Z1955 102),(R Z7050 u74 74),(R u102 Z1955 102),(R u102 Z1955 102)⟩,(R u118 (R u102 Z2789 102) 118),Z3746⟩,⟨⟨Z1065,Z6188,Z1065,Z1065⟩,⟨Z2137,Z7245,Z2137,Z2137⟩,(R u127 Z3045 127),Z4897⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R (R (R Z5273 u20 20) u36 36) u84 84) u100 100),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1370,Z6500,Z1370,Z1370⟩,⟨Z2355,Z7765,Z2355,Z2355⟩,(R u127 Z3250 127)⟩,⟨⟨(R Z401 u80 80),(R (R Z5769 u36 36) u100 100),(R Z401 u80 80),(R Z401 u80 80)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z6830,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,(R u113 Z2571 113),Z3493⟩,⟨⟨(R (R Z720 u74 74) u80 80),Z6052,(R (R Z720 u74 74) u80 80),(R (R Z720 u74 74) u80 80)⟩,⟨Z1977,(R Z7131 u74 74),Z1977,Z1977⟩,(R u127 Z2847 127),Z3830⟩,⟨⟨Z1107,Z6222,Z1107,Z1107⟩,⟨Z2154,Z7287,Z2154,Z2154⟩,Z3091,Z5087⟩⟩,⟨⟨⟨(R u65 Z225 65),(R (R Z5306 u20 20) u84 84),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u76 Z1439 76),Z6552,(R u76 Z1439 76),(R u76 Z1439 76)⟩,(R u102 Z2391 102),(R u63 Z3266 63)⟩,⟨⟨(R u26 Z478 26),Z5824,(R u26 Z478 26),(R u26 Z478 26)⟩,⟨(R (R (R Z1733 u33 33) u36 36) u38 38),Z6914,(R (R (R Z1733 u33 33) u36 36) u38 38),(R (R (R Z1733 u33 33) u36 36) u38 38)⟩,(R u113 Z2632 113),Z3618⟩,⟨⟨(R u15 Z760 15),Z6092,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z2040,Z7177,Z2040,Z2040⟩,(R u49 Z2929 49),Z3882⟩,⟨⟨(R Z1176 u88 88),Z6280,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R Z2186 u74 74),Z7441,(R Z2186 u74 74),(R Z2186 u74 74)⟩,Z3117,(R (R Z5156 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R (R Z5210 u20 20) u84 84),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R Z1283 u81 81) u90 90),Z6412,(R (R Z1283 u81 81) u90 90),(R (R Z1283 u81 81) u90 90)⟩,⟨Z2254,Z7652,Z2254,Z2254⟩,(R u127 Z3166 127)⟩,⟨⟨(R u102 Z286 102),Z5398,(R u102 Z286 102),(R u102 Z286 102)⟩,⟨(R u26 Z1506 26),Z6632,(R u26 Z1506 26),(R u26 Z1506 26)⟩,Z2479,Z3319⟩,⟨⟨Z618,(R Z5960 u74 74),Z618,Z618⟩,⟨Z1886,Z6991,Z1886,Z1886⟩,(R u49 Z2717 49),Z3696⟩,⟨⟨(R Z969 u81 81),(R Z6148 u74 74),(R Z969 u81 81),(R Z969 u81 81)⟩,⟨Z2115,Z7230,Z2115,Z2115⟩,Z3002,Z4854⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z5255 u20 20) u84 84),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u26 Z1301 26),Z6456,(R u26 Z1301 26),(R u26 Z1301 26)⟩,⟨Z2304,Z7688,Z2304,Z2304⟩,(R u118 Z3218 118)⟩,⟨⟨(R u79 Z344 79),(R (R Z5716 u36 36) u100 100),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1535,Z6700,Z1535,Z1535⟩,(R u113 Z2531 113),Z3415⟩,⟨⟨Z684,Z6012,Z684,Z684⟩,⟨(R u118 (R u102 Z1960 102) 118),(R Z7102 u74 74),(R u118 (R u102 Z1960 102) 118),(R u118 (R u102 Z1960 102) 118)⟩,(R u118 (R u102 Z2795 102) 118),Z3760⟩,⟨⟨(R Z1074 u81 81),Z6196,(R Z1074 u81 81),(R Z1074 u81 81)⟩,⟨Z2141,Z7258,Z2141,Z2141⟩,(R u127 Z3056 127),(R (R Z5062 u20 20) u84 84)⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),(R (R Z5285 u20 20) u84 84),(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,⟨Z1388,Z6518,Z1388,Z1388⟩,⟨Z2364,Z7836,Z2364,Z2364⟩,(R u127 Z3254 127)⟩,⟨⟨Z406,(R (R Z5775 u36 36) u100 100),Z406,Z406⟩,⟨(R u127 (R u79 Z1595 79) 127),Z6901,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,(R u113 Z2575 113),Z3500⟩,⟨⟨(R u15 Z731 15),Z6062,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1989,(R Z7136 u74 74),Z1989,Z1989⟩,Z2859,Z3860⟩,⟨⟨(R u118 Z1111 118),Z6236,(R u118 Z1111 118),(R u118 Z1111 118)⟩,⟨Z2164,Z7336,Z2164,Z2164⟩,Z3097,Z5137⟩⟩,⟨⟨⟨(R u65 Z238 65),(R (R Z5310 u20 20) u84 84),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1470,Z6566,Z1470,Z1470⟩,(R u63 (R u15 Z2411 15) 63),(R u63 Z3270 63)⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z5846,(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨(R (R Z1737 u33 33) u38 38),Z6935,(R (R Z1737 u33 33) u38 38),(R (R Z1737 u33 33) u38 38)⟩,(R u113 Z2636 113),Z3633⟩,⟨⟨(R u15 Z767 15),(R Z6104 u74 74),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u102 Z2060 102),Z7192,(R u102 Z2060 102),(R u102 Z2060 102)⟩,(R u113 Z2946 113),(R (R Z4768 u20 20) u84 84)⟩,⟨⟨(R u24 Z1184 24),Z6298,(R u24 Z1184 24),(R u24 Z1184 24)⟩,⟨Z2191,Z7577,Z2191,Z2191⟩,Z3121,Z5173⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z5189,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u24 Z1192 24),Z6314,(R u24 Z1192 24),(R u24 Z1192 24)⟩,⟨Z2210,Z7617,Z2210,Z2210⟩,(R u63 Z3128 63)⟩,⟨⟨Z268,(R (R Z5317 u36 36) u100 100),Z268,Z268⟩,⟨Z1481,Z6588,Z1481,Z1481⟩,(R u127 (R u79 Z2443 79) 127),(R u127 Z3293 127)⟩,⟨⟨(R u79 Z551 79),Z5865,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1783,Z6960,Z1783,Z1783⟩,(R (R Z2671 u20 20) u36 36),Z3642⟩,⟨⟨(R (R (R Z912 u81 81) u84 84) u90 90),(R Z6118 u74 74),(R (R (R Z912 u81 81) u84 84) u90 90),(R (R (R Z912 u81 81) u84 84) u90 90)⟩,⟨Z2076,Z7199,Z2076,Z2076⟩,(R u113 Z2956 113),(R (R Z4777 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z5219 u20 20) u84 84),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u26 Z1290 26),Z6426,(R u26 Z1290 26),(R u26 Z1290 26)⟩,⟨(R u76 Z2275 76),Z7660,(R u76 Z2275 76),(R u76 Z2275 76)⟩,(R Z3199 u54 54)⟩,⟨⟨Z294,Z5414,Z294,Z294⟩,⟨(R u26 Z1513 26),Z6652,(R u26 Z1513 26),(R u26 Z1513 26)⟩,(R Z2505 u80 80),Z3351⟩,⟨⟨(R u79 Z646 79),Z5980,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R (R Z1896 u33 33) u38 38),(R Z7042 u74 74),(R (R Z1896 u33 33) u38 38),(R (R Z1896 u33 33) u38 38)⟩,(R u118 (R u113 Z2733 113) 118),Z3713⟩,⟨⟨(R Z1046 u17 17),(R Z6168 u74 74),(R Z1046 u17 17),(R Z1046 u17 17)⟩,⟨Z2125,Z7237,Z2125,Z2125⟩,(R Z3014 u90 90),(R (R Z4865 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z5265 u20 20) u84 84),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u26 Z1306 26),Z6474,(R u26 Z1306 26),(R u26 Z1306 26)⟩,⟨Z2344,Z7709,Z2344,Z2344⟩,Z3226⟩,⟨⟨Z366,(R (R Z5761 u36 36) u100 100),Z366,Z366⟩,⟨Z1546,Z6720,Z1546,Z1546⟩,(R u49 Z2545 49),Z3460⟩,⟨⟨Z691,(R Z6030 u74 74),Z691,Z691⟩,⟨(R u102 Z1965 102),(R Z7111 u74 74),(R u102 Z1965 102),(R u102 Z1965 102)⟩,Z2806,Z3765⟩,⟨⟨(R u24 Z1079 24),Z6206,(R u24 Z1079 24),(R u24 Z1079 24)⟩,⟨Z2146,Z7273,Z2146,Z2146⟩,Z3068,(R (R Z5068 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u76 Z178 76),(R (R Z5294 u20 20) u84 84),(R u76 Z178 76),(R u76 Z178 76)⟩,⟨(R u26 Z1395 26),Z6534,(R u26 Z1395 26),(R u26 Z1395 26)⟩,(R u102 Z2379 102),(R u127 Z3259 127)⟩,⟨⟨(R u65 Z446 65),(R (R Z5782 u36 36) u100 100),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1629,Z6907,Z1629,Z1629⟩,(R u49 Z2597 49),Z3575⟩,⟨⟨(R u79 Z750 79),Z6072,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z2024,(R Z7162 u74 74),Z2024,Z2024⟩,(R u118 Z2896 118),Z3868⟩,⟨⟨(R u118 Z1122 118),Z6252,(R u118 Z1122 118),(R u118 Z1122 118)⟩,⟨Z2173,Z7349,Z2173,Z2173⟩,Z3109,(R (R Z5149 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5197 u20 20) u84 84),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u24 Z1202 24),Z6340,(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨Z2238,Z7629,Z2238,Z2238⟩,(R u127 Z3151 127)⟩,⟨⟨(R Z272 u38 38),(R (R Z5374 u36 36) u100 100),(R Z272 u38 38),(R Z272 u38 38)⟩,⟨Z1494,Z6600,Z1494,Z1494⟩,Z2466,(R u127 Z3297 127)⟩,⟨⟨(R u76 Z600 76),Z5890,(R u76 Z600 76),(R u76 Z600 76)⟩,⟨(R (R Z1812 u97 97) u100 100),Z6978,(R (R Z1812 u97 97) u100 100),(R (R Z1812 u97 97) u100 100)⟩,(R Z2695 u84 84),Z3663⟩,⟨⟨(R (R Z939 u17 17) u20 20),(R Z6128 u74 74),(R (R Z939 u17 17) u20 20),(R (R Z939 u17 17) u20 20)⟩,⟨Z2086,Z7220,Z2086,Z2086⟩,Z2977,(R (R Z4782 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R (R (R Z5237 u20 20) u36 36) u84 84) u100 100),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u26 Z1294 26),Z6436,(R u26 Z1294 26),(R u26 Z1294 26)⟩,⟨(R u76 Z2287 76),Z7666,(R u76 Z2287 76),(R u76 Z2287 76)⟩,(R Z3203 u54 54)⟩,⟨⟨(R u15 Z320 15),Z5489,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u26 Z1518 26),Z6664,(R u26 Z1518 26),(R u26 Z1518 26)⟩,(R u49 Z2515 49),Z3359⟩,⟨⟨(R u79 Z657 79),Z5992,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R Z1923 u97 97),(R Z7047 u74 74),(R Z1923 u97 97),(R Z1923 u97 97)⟩,(R u118 Z2781 118),Z3724⟩,⟨⟨Z1057,Z6176,Z1057,Z1057⟩,⟨(R Z2134 u97 97),Z7241,(R Z2134 u97 97),(R Z2134 u97 97)⟩,(R u63 Z3024 63),Z4885⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R (R (R Z5270 u20 20) u36 36) u84 84) u100 100),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1343,Z6492,Z1343,Z1343⟩,⟨Z2351,Z7756,Z2351,Z2351⟩,(R u63 Z3247 63)⟩,⟨⟨Z386,(R (R Z5765 u36 36) u100 100),Z386,Z386⟩,⟨Z1550,Z6757,Z1550,Z1550⟩,(R u118 (R u113 Z2568 113) 118),Z3488⟩,⟨⟨Z717,Z6040,Z717,Z717⟩,⟨(R u118 (R u102 Z1969 102) 118),(R Z7123 u74 74),(R u118 (R u102 Z1969 102) 118),(R u118 (R u102 Z1969 102) 118)⟩,(R u127 Z2837 127),Z3799⟩,⟨⟨(R u24 Z1088 24),Z6216,(R u24 Z1088 24),(R u24 Z1088 24)⟩,⟨Z2151,Z7279,Z2151,Z2151⟩,Z3085,(R (R Z5072 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u1 Z201 1),(R (R Z5299 u20 20) u84 84),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u76 Z1426 76),Z6542,(R u76 Z1426 76),(R u76 Z1426 76)⟩,Z2386,(R u127 Z3263 127)⟩,⟨⟨(R u65 Z452 65),(R (R Z5786 u36 36) u100 100),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R (R Z1656 u80 80) u88 88),Z6911,(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,(R u113 Z2622 113),Z3613⟩,⟨⟨(R u79 Z754 79),Z6084,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z2030,(R Z7169 u74 74),Z2030,Z2030⟩,(R u49 Z2920 49),Z3879⟩,⟨⟨(R u24 Z1136 24),Z6268,(R u24 Z1136 24),(R u24 Z1136 24)⟩,⟨Z2183,Z7436,Z2183,Z2183⟩,Z3113,(R (R Z5153 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),(R (R Z5205 u20 20) u84 84),(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨Z1277,Z6406,Z1277,Z1277⟩,⟨Z2243,Z7645,Z2243,Z2243⟩,(R u127 Z3162 127)⟩,⟨⟨(R u102 Z277 102),(R (R Z5379 u36 36) u100 100),(R u102 Z277 102),(R u102 Z277 102)⟩,⟨Z1500,Z6618,Z1500,Z1500⟩,Z2476,Z3316⟩,⟨⟨(R (R u76 (R Z614 u74 74) 76) u80 80),Z5954,(R (R u76 (R Z614 u74 74) 76) u80 80),(R (R u76 (R Z614 u74 74) 76) u80 80)⟩,⟨(R Z1817 u97 97),Z6984,(R Z1817 u97 97),(R Z1817 u97 97)⟩,(R (R Z2699 u84 84) u100 100),Z3684⟩,⟨⟨(R (R Z965 u81 81) u84 84),(R Z6140 u74 74),(R (R Z965 u81 81) u84 84),(R (R Z965 u81 81) u84 84)⟩,⟨Z2110,Z7226,Z2110,Z2110⟩,Z2986,(R (R Z4803 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5247 u20 20) u84 84),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u26 Z1298 26),Z6448,(R u26 Z1298 26),(R u26 Z1298 26)⟩,⟨Z2301,Z7672,Z2301,Z2301⟩,Z3213⟩,⟨⟨(R u79 Z335 79),(R (R Z5709 u36 36) u100 100),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1529,Z6680,Z1529,Z1529⟩,(R u113 Z2526 113),Z3378⟩,⟨⟨Z669,Z6002,Z669,Z669⟩,⟨(R u118 (R u102 Z1956 102) 118),(R Z7052 u74 74),(R u118 (R u102 Z1956 102) 118),(R u118 (R u102 Z1956 102) 118)⟩,(R u118 Z2790 118),Z3756⟩,⟨⟨(R Z1070 u81 81),Z6190,(R Z1070 u81 81),(R Z1070 u81 81)⟩,⟨Z2138,Z7247,Z2138,Z2138⟩,(R u127 Z3049 127),(R (R Z5058 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R (R (R Z5274 u20 20) u36 36) u84 84) u100 100),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1375,Z6504,Z1375,Z1375⟩,⟨Z2358,Z7767,Z2358,Z2358⟩,(R u127 Z3251 127)⟩,⟨⟨(R (R Z403 u80 80) u88 88),(R (R Z5770 u36 36) u100 100),(R (R Z403 u80 80) u88 88),(R (R Z403 u80 80) u88 88)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z6836,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,(R u118 (R u113 Z2572 113) 118),Z3495⟩,⟨⟨(R Z721 u80 80),Z6056,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨Z1978,(R Z7132 u74 74),Z1978,Z1978⟩,(R u127 Z2850 127),Z3847⟩,⟨⟨Z1108,Z6224,Z1108,Z1108⟩,⟨Z2155,Z7289,Z2155,Z2155⟩,Z3092,Z5090⟩⟩,⟨⟨⟨(R u65 Z226 65),(R (R Z5307 u20 20) u84 84),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R (R Z1442 u84 84) u90 90),Z6556,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,(R u102 Z2392 102),(R u63 Z3267 63)⟩,⟨⟨(R Z481 u12 12),Z5828,(R Z481 u12 12),(R Z481 u12 12)⟩,⟨(R (R (R Z1734 u33 33) u36 36) u38 38),Z6916,(R (R (R Z1734 u33 33) u36 36) u38 38),(R (R (R Z1734 u33 33) u36 36) u38 38)⟩,(R u113 Z2633 113),Z3619⟩,⟨⟨(R u15 Z761 15),Z6098,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z2050,Z7189,Z2050,Z2050⟩,(R u49 Z2932 49),Z3883⟩,⟨⟨(R Z1177 u88 88),Z6284,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R Z2187 u74 74),Z7470,(R Z2187 u74 74),(R Z2187 u74 74)⟩,Z3118,Z5166⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R (R Z5211 u20 20) u84 84),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R Z1285 u81 81) u90 90),Z6414,(R (R Z1285 u81 81) u90 90),(R (R Z1285 u81 81) u90 90)⟩,⟨(R (R Z2264 u12 12) u36 36),Z7653,(R (R Z2264 u12 12) u36 36),(R (R Z2264 u12 12) u36 36)⟩,Z3175⟩,⟨⟨(R u102 Z288 102),Z5402,(R u102 Z288 102),(R u102 Z288 102)⟩,⟨(R u26 Z1507 26),Z6636,(R u26 Z1507 26),(R u26 Z1507 26)⟩,Z2491,Z3320⟩,⟨⟨(R u15 Z621 15),Z5962,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1887,Z7018,Z1887,Z1887⟩,(R u49 Z2719 49),Z3697⟩,⟨⟨Z1023,(R Z6152 u74 74),Z1023,Z1023⟩,⟨Z2116,Z7231,Z2116,Z2116⟩,Z3003,(R (R Z4860 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R (R (R Z5258 u20 20) u36 36) u84 84) u100 100),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u26 Z1302 26),Z6460,(R u26 Z1302 26),(R u26 Z1302 26)⟩,⟨Z2318,Z7690,Z2318,Z2318⟩,(R u118 Z3220 118)⟩,⟨⟨(R u79 Z346 79),Z5729,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1536,Z6706,Z1536,Z1536⟩,(R u113 Z2534 113),Z3417⟩,⟨⟨Z686,Z6016,Z686,Z686⟩,⟨(R u102 Z1961 102),(R Z7104 u74 74),(R u102 Z1961 102),(R u102 Z1961 102)⟩,(R u118 (R u102 Z2796 102) 118),Z3761⟩,⟨⟨(R Z1075 u81 81),Z6198,(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨Z2142,Z7260,Z2142,Z2142⟩,(R u127 Z3057 127),(R (R (R (R Z5063 u20 20) u36 36) u84 84) u100 100)⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),(R (R Z5287 u20 20) u84 84),(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨Z1390,Z6520,Z1390,Z1390⟩,⟨Z2367,Z7839,Z2367,Z2367⟩,(R u127 Z3255 127)⟩,⟨⟨(R u1 Z414 1),(R (R Z5776 u36 36) u100 100),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z6902,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,(R u113 Z2576 113),Z3505⟩,⟨⟨(R u15 Z741 15),Z6064,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1990,(R Z7153 u74 74),Z1990,Z1990⟩,Z2865,Z3861⟩,⟨⟨(R u118 Z1112 118),Z6242,(R u118 Z1112 118),(R u118 Z1112 118)⟩,⟨Z2165,Z7343,Z2165,Z2165⟩,Z3099,(R (R Z5138 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u65 Z239 65),(R (R Z5311 u20 20) u84 84),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1471,Z6568,Z1471,Z1471⟩,(R u63 (R u15 Z2417 15) 63),(R u63 Z3272 63)⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z5848,(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨(R u102 Z1755 102),Z6939,(R u102 Z1755 102),(R u102 Z1755 102)⟩,Z2645,Z3635⟩,⟨⟨(R u15 Z768 15),(R Z6106 u74 74),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z2066,Z7193,Z2066,Z2066⟩,(R u113 Z2947 113),(R (R Z4769 u20 20) u84 84)⟩,⟨⟨(R u24 Z1185 24),Z6300,(R u24 Z1185 24),(R u24 Z1185 24)⟩,⟨Z2197,Z7583,Z2197,Z2197⟩,Z3122,Z5176⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),(R (R Z5193 u20 20) u84 84),(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨(R u24 Z1196 24),Z6322,(R u24 Z1196 24),(R u24 Z1196 24)⟩,⟨Z2212,Z7623,Z2212,Z2212⟩,(R u63 Z3136 63)⟩,⟨⟨(R Z269 u38 38),(R (R Z5363 u36 36) u100 100),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨Z1482,Z6590,Z1482,Z1482⟩,(R u127 (R u79 Z2446 79) 127),(R u127 Z3294 127)⟩,⟨⟨(R u79 Z555 79),Z5874,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R (R Z1788 u33 33) u36 36),Z6973,(R (R Z1788 u33 33) u36 36),(R (R Z1788 u33 33) u36 36)⟩,Z2678,Z3644⟩,⟨⟨(R (R (R Z914 u81 81) u84 84) u90 90),(R Z6120 u74 74),(R (R (R Z914 u81 81) u84 84) u90 90),(R (R (R Z914 u81 81) u84 84) u90 90)⟩,⟨(R Z2081 u100 100),Z7201,(R Z2081 u100 100),(R Z2081 u100 100)⟩,(R u113 Z2958 113),(R (R Z4779 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z5220 u20 20) u84 84),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u26 Z1291 26),Z6428,(R u26 Z1291 26),(R u26 Z1291 26)⟩,⟨(R u76 Z2278 76),Z7661,(R u76 Z2278 76),(R u76 Z2278 76)⟩,Z3200⟩,⟨⟨(R u15 Z309 15),(R (R Z5454 u36 36) u100 100),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1515,Z6654,Z1515,Z1515⟩,(R u49 Z2509 49),Z3352⟩,⟨⟨(R u79 Z647 79),Z5984,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u102 Z1899 102),(R Z7044 u74 74),(R u102 Z1899 102),(R u102 Z1899 102)⟩,(R u113 Z2739 113),Z3718⟩,⟨⟨(R Z1048 u17 17),Z6170,(R Z1048 u17 17),(R Z1048 u17 17)⟩,⟨(R Z2130 u97 97),Z7238,(R Z2130 u97 97),(R Z2130 u97 97)⟩,(R Z3015 u90 90),(R (R Z4867 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z5266 u20 20) u84 84),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u26 Z1307 26),Z6476,(R u26 Z1307 26),(R u26 Z1307 26)⟩,⟨Z2345,Z7715,Z2345,Z2345⟩,(R u63 Z3232 63)⟩,⟨⟨(R u24 Z369 24),(R (R Z5762 u36 36) u100 100),(R u24 Z369 24),(R u24 Z369 24)⟩,⟨(R Z1547 u90 90),(R Z6731 u74 74),(R Z1547 u90 90),(R Z1547 u90 90)⟩,(R u49 Z2549 49),Z3463⟩,⟨⟨Z694,(R Z6032 u74 74),Z694,Z694⟩,⟨(R u118 (R u102 Z1966 102) 118),(R Z7112 u74 74),(R u118 (R u102 Z1966 102) 118),(R u118 (R u102 Z1966 102) 118)⟩,(R u63 Z2814 63),Z3773⟩,⟨⟨Z1081,Z6208,Z1081,Z1081⟩,⟨Z2148,Z7274,Z2148,Z2148⟩,Z3071,(R (R Z5069 u20 20) u84 84)⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),(R (R Z5295 u20 20) u84 84),(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨(R u26 Z1398 26),Z6536,(R u26 Z1398 26),(R u26 Z1398 26)⟩,(R u102 Z2383 102),(R u127 Z3260 127)⟩,⟨⟨(R u65 Z447 65),(R (R Z5783 u36 36) u100 100),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1645,Z6908,Z1645,Z1645⟩,(R u49 Z2598 49),Z3578⟩,⟨⟨(R u79 Z751 79),Z6074,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z2027,(R Z7163 u74 74),Z2027,Z2027⟩,(R u118 Z2897 118),Z3873⟩,⟨⟨(R Z1123 u88 88),Z6256,(R Z1123 u88 88),(R Z1123 u88 88)⟩,⟨Z2174,Z7350,Z2174,Z2174⟩,Z3110,(R (R Z5150 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R (R (R Z5198 u20 20) u36 36) u84 84) u100 100),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1235,Z6346,Z1235,Z1235⟩,⟨Z2240,Z7631,Z2240,Z2240⟩,(R u127 Z3152 127)⟩,⟨⟨(R Z273 u38 38),(R (R Z5376 u36 36) u100 100),(R Z273 u38 38),(R Z273 u38 38)⟩,⟨Z1496,Z6608,Z1496,Z1496⟩,Z2467,(R u127 Z3298 127)⟩,⟨⟨(R u76 Z611 76),Z5918,(R u76 Z611 76),(R u76 Z611 76)⟩,⟨(R (R Z1813 u97 97) u100 100),Z6981,(R (R Z1813 u97 97) u100 100),(R (R Z1813 u97 97) u100 100)⟩,(R (R Z2696 u84 84) u100 100),Z3665⟩,⟨⟨(R (R Z940 u17 17) u20 20),(R Z6130 u74 74),(R (R Z940 u17 17) u20 20),(R (R Z940 u17 17) u20 20)⟩,⟨(R Z2105 u33 33),Z7222,(R Z2105 u33 33),(R Z2105 u33 33)⟩,(R u26 Z2978 26),(R (R Z4783 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z5243 u20 20) u84 84),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u26 Z1295 26),Z6438,(R u26 Z1295 26),(R u26 Z1295 26)⟩,⟨(R Z2289 u100 100),Z7667,(R Z2289 u100 100),(R Z2289 u100 100)⟩,(R u118 Z3208 118)⟩,⟨⟨(R u79 Z328 79),Z5660,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R u26 Z1519 26),Z6670,(R u26 Z1519 26),(R u26 Z1519 26)⟩,(R u49 Z2518 49),Z3372⟩,⟨⟨(R u79 Z658 79),Z5994,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u102 Z1951 102),(R Z7048 u74 74),(R u102 Z1951 102),(R u102 Z1951 102)⟩,(R u118 (R u102 Z2782 102) 118),Z3729⟩,⟨⟨Z1058,Z6182,Z1058,Z1058⟩,⟨(R Z2135 u97 97),Z7243,(R Z2135 u97 97),(R Z2135 u97 97)⟩,(R u63 Z3025 63),Z4888⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R (R (R Z5271 u20 20) u36 36) u84 84) u100 100),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1364,Z6494,Z1364,Z1364⟩,⟨Z2352,Z7758,Z2352,Z2352⟩,(R u127 Z3248 127)⟩,⟨⟨Z392,(R (R Z5766 u36 36) u100 100),Z392,Z392⟩,⟨(R Z1551 u90 90),Z6768,(R Z1551 u90 90),(R Z1551 u90 90)⟩,(R u113 Z2569 113),Z3489⟩,⟨⟨(R (R Z718 u74 74) u80 80),Z6042,(R (R Z718 u74 74) u80 80),(R (R Z718 u74 74) u80 80)⟩,⟨(R u118 (R u102 Z1970 102) 118),(R Z7124 u74 74),(R u118 (R u102 Z1970 102) 118),(R u118 (R u102 Z1970 102) 118)⟩,(R u127 Z2840 127),Z3800⟩,⟨⟨(R u24 Z1090 24),Z6218,(R u24 Z1090 24),(R u24 Z1090 24)⟩,⟨Z2152,Z7283,Z2152,Z2152⟩,Z3086,Z5077⟩⟩,⟨⟨⟨(R u1 Z213 1),(R (R Z5303 u20 20) u84 84),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1427,Z6544,Z1427,Z1427⟩,(R u102 Z2388 102),Z3264⟩,⟨⟨(R Z455 u74 74),(R (R Z5787 u36 36) u100 100),(R Z455 u74 74),(R Z455 u74 74)⟩,⟨(R (R Z1657 u80 80) u88 88),Z6912,(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,(R u113 Z2623 113),Z3614⟩,⟨⟨(R u79 Z755 79),Z6088,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z2038,(R Z7171 u74 74),Z2038,Z2038⟩,(R u49 Z2921 49),Z3880⟩,⟨⟨Z1167,Z6272,Z1167,Z1167⟩,⟨(R Z2184 u74 74),Z7437,(R Z2184 u74 74),(R Z2184 u74 74)⟩,Z3114,(R (R Z5154 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R Z5206 u20 20) u84 84),Z35,Z35⟩,⟨Z1280,Z6408,Z1280,Z1280⟩,⟨Z2245,Z7646,Z2245,Z2245⟩,(R u127 Z3163 127)⟩,⟨⟨(R u102 Z282 102),(R (R Z5380 u36 36) u100 100),(R u102 Z282 102),(R u102 Z282 102)⟩,⟨(R u26 Z1501 26),Z6620,(R u26 Z1501 26),(R u26 Z1501 26)⟩,Z2477,Z3317⟩,⟨⟨(R (R u76 Z616 76) u80 80),Z5956,(R (R u76 Z616 76) u80 80),(R (R u76 Z616 76) u80 80)⟩,⟨Z1871,Z6985,Z1871,Z1871⟩,Z2700,Z3690⟩,⟨⟨(R (R Z966 u81 81) u84 84),(R Z6144 u74 74),(R (R Z966 u81 81) u84 84),(R (R Z966 u81 81) u84 84)⟩,⟨Z2112,Z7227,Z2112,Z2112⟩,Z2992,Z4842⟩⟩,⟨⟨⟨Z88,(R (R (R (R Z5248 u20 20) u36 36) u84 84) u100 100),Z88,Z88⟩,⟨(R u26 Z1299 26),Z6452,(R u26 Z1299 26),(R u26 Z1299 26)⟩,⟨Z2302,Z7677,Z2302,Z2302⟩,(R u118 Z3214 118)⟩,⟨⟨(R u79 Z340 79),(R (R Z5713 u36 36) u100 100),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1530,Z6688,Z1530,Z1530⟩,(R u113 Z2527 113),Z3380⟩,⟨⟨Z671,Z6004,Z671,Z671⟩,⟨(R u102 Z1957 102),(R Z7096 u74 74),(R u102 Z1957 102),(R u102 Z1957 102)⟩,(R u118 (R u102 Z2791 102) 118),Z3758⟩,⟨⟨(R Z1071 u81 81),Z6192,(R Z1071 u81 81),(R Z1071 u81 81)⟩,⟨Z2139,Z7250,Z2139,Z2139⟩,(R u127 Z3050 127),(R (R Z5060 u20 20) u84 84)⟩⟩,⟨⟨⟨Z141,(R (R (R (R Z5275 u20 20) u36 36) u84 84) u100 100),Z141,Z141⟩,⟨Z1376,Z6512,Z1376,Z1376⟩,⟨Z2360,Z7826,Z2360,Z2360⟩,(R u127 Z3252 127)⟩,⟨⟨(R (R Z404 u80 80) u88 88),(R (R Z5772 u36 36) u100 100),(R (R Z404 u80 80) u88 88),(R (R Z404 u80 80) u88 88)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z6884 u74 74),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,(R u118 (R u113 Z2573 113) 118),Z3496⟩,⟨⟨(R (R Z723 u74 74) u80 80),Z6058,(R (R Z723 u74 74) u80 80),(R (R Z723 u74 74) u80 80)⟩,⟨Z1980,(R Z7133 u74 74),Z1980,Z1980⟩,(R u127 Z2852 127),Z3854⟩,⟨⟨(R u118 Z1109 118),Z6230,(R u118 Z1109 118),(R u118 Z1109 118)⟩,⟨Z2156,Z7291,Z2156,Z2156⟩,Z3094,Z5133⟩⟩,⟨⟨⟨(R u65 Z232 65),(R (R Z5308 u20 20) u84 84),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1447,Z6558,Z1447,Z1447⟩,Z2397,(R u63 Z3268 63)⟩,⟨⟨(R u15 Z525 15),Z5843,(R u15 Z525 15),(R u15 Z525 15)⟩,⟨(R (R (R Z1735 u33 33) u36 36) u38 38),Z6921,(R (R (R Z1735 u33 33) u36 36) u38 38),(R (R (R Z1735 u33 33) u36 36) u38 38)⟩,(R u113 Z2634 113),Z3620⟩,⟨⟨(R u15 Z762 15),Z6100,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R (R Z2053 u36 36) u38 38),Z7190,(R (R Z2053 u36 36) u38 38),(R (R Z2053 u36 36) u38 38)⟩,(R u113 Z2940 113),Z3885⟩,⟨⟨(R Z1179 u88 88),Z6290,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R Z2188 u74 74),Z7567,(R Z2188 u74 74),(R Z2188 u74 74)⟩,Z3119,Z5167⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R (R (R (R Z5212 u20 20) u36 36) u84 84) u100 100),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R Z1286 u81 81) u90 90),Z6416,(R (R Z1286 u81 81) u90 90),(R (R Z1286 u81 81) u90 90)⟩,⟨(R (R Z2266 u12 12) u36 36),Z7654,(R (R Z2266 u12 12) u36 36),(R (R Z2266 u12 12) u36 36)⟩,Z3177⟩,⟨⟨(R u102 Z289 102),Z5408,(R u102 Z289 102),(R u102 Z289 102)⟩,⟨Z1510,Z6640,Z1510,Z1510⟩,(R Z2502 u80 80),Z3324⟩,⟨⟨(R u15 Z622 15),Z5964,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R (R Z1892 u33 33) u38 38),(R Z7038 u74 74),(R (R Z1892 u33 33) u38 38),(R (R Z1892 u33 33) u38 38)⟩,(R u118 (R u113 Z2727 113) 118),Z3701⟩,⟨⟨Z1025,(R Z6156 u74 74),Z1025,Z1025⟩,⟨Z2119,Z7232,Z2119,Z2119⟩,Z3005,(R (R Z4862 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z5261 u20 20) u84 84),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u26 Z1303 26),Z6464,(R u26 Z1303 26),(R u26 Z1303 26)⟩,⟨Z2340,Z7694,Z2340,Z2340⟩,(R u118 Z3221 118)⟩,⟨⟨Z349,Z5733,Z349,Z349⟩,⟨Z1540,Z6708,Z1540,Z1540⟩,(R u113 (R (R Z2540 u81 81) u97 97) 113),Z3420⟩,⟨⟨Z688,Z6018,Z688,Z688⟩,⟨(R u118 (R u102 Z1962 102) 118),(R Z7106 u74 74),(R u118 (R u102 Z1962 102) 118),(R u118 (R u102 Z1962 102) 118)⟩,(R u118 (R u102 Z2798 102) 118),Z3762⟩,⟨⟨Z1076,Z6200,Z1076,Z1076⟩,⟨Z2143,Z7261,Z2143,Z2143⟩,(R u127 Z3061 127),(R (R Z5065 u20 20) u84 84)⟩⟩,⟨⟨⟨(R (R (R Z165 u12 12) u20 20) u36 36),(R (R Z5290 u20 20) u84 84),(R (R (R Z165 u12 12) u20 20) u36 36),(R (R (R Z165 u12 12) u20 20) u36 36)⟩,⟨Z1392,Z6524,Z1392,Z1392⟩,⟨(R Z2370 u38 38),Z7841,(R Z2370 u38 38),(R Z2370 u38 38)⟩,(R u127 Z3256 127)⟩,⟨⟨(R u1 Z415 1),(R (R Z5777 u36 36) u100 100),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z6904,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,(R u113 Z2577 113),Z3517⟩,⟨⟨(R u79 Z747 79),Z6066,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z2001,(R Z7157 u74 74),Z2001,Z2001⟩,(R u24 Z2878 24),Z3863⟩,⟨⟨Z1119,Z6244,Z1119,Z1119⟩,⟨Z2167,Z7345,Z2167,Z2167⟩,Z3105,Z5143⟩⟩,⟨⟨⟨Z244,(R (R Z5312 u20 20) u84 84),Z244,Z244⟩,⟨Z1478,Z6572,Z1478,Z1478⟩,(R u63 (R u15 Z2420 15) 63),(R u63 Z3274 63)⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z5849,(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨(R u102 Z1756 102),Z6941,(R u102 Z1756 102),(R u102 Z1756 102)⟩,Z2647,Z3637⟩,⟨⟨Z864,(R Z6108 u74 74),Z864,Z864⟩,⟨(R u102 Z2070 102),Z7194,(R u102 Z2070 102),(R u102 Z2070 102)⟩,(R u113 Z2952 113),(R (R Z4771 u20 20) u84 84)⟩,⟨⟨(R u24 Z1186 24),Z6304,(R u24 Z1186 24),(R u24 Z1186 24)⟩,⟨Z2198,Z7584,Z2198,Z2198⟩,Z3123,Z5183⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22142 ok22142)
