import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1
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
private def s35862 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3473689) (lf 134153707094086) (lf 90117)) (node (lf 1564827) (lf 119859854393396) (lf 1564827) (lf 1564827)) (node (lf 35738221977645) (lf 9150512896649229615148) (lf 35738221977645) (lf 35738221977645)) (node (lf 16846250187) (lf 6789167505832317108232) (lf 16846250187) (lf 16846250187))) (node (node (lf 79174032212100) (lf 3342661) (lf 79174032212100) (lf 79174032212100)) (node (lf 1333096278577676296) (lf 837748699420622864) (lf 1333096278577676296) (lf 1333096278577676296)) (node (lf 15503843527) (lf 9298239982621621616704) (lf 15503843527) (lf 15503843527)) (node (lf 140753663541480) (lf 6567779561946705330196) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 18143082815497) (lf 3408249) (lf 18143082815497) (lf 18143082815497)) (node (lf 96218744414351) (lf 8043744265628499492880) (lf 96218744414351) (lf 96218744414351)) (node (lf 1998996) (lf 122606553006116) (lf 1998996) (lf 1998996)) (node (lf 113643749955258445145505848) (lf 11006574628) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 84628054252200188107210772) (lf 131952334995480) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 9076653869361651925158) (lf 1135039055815114776) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1892547) (lf 122607895248952) (lf 1892547) (lf 1892547)) (node (lf 974959) (lf 846767993974652966) (lf 974959) (lf 974959)))) (node (node (node (lf 1204363) (lf 3309861) (lf 15570108508) (lf 1204363)) (node (lf 270353) (lf 1116999922186387510) (lf 270353) (lf 270353)) (node (lf 106115557073053) (lf 8855419035764380090414) (lf 106115557073053) (lf 106115557073053)) (node (lf 132507057873069) (lf 6936777487219280986120) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 13624500363) (lf 3293521) (lf 13624500363) (lf 13624500363)) (node (lf 102815948431499) (lf 8855139796094808195088) (lf 102815948431499) (lf 102815948431499)) (node (lf 14698537163) (lf 12818907144) (lf 14698537163) (lf 14698537163)) (node (lf 16846315699) (lf 103364025614356) (lf 16846315699) (lf 16846315699))) (node (node (lf 3422724115) (lf 3441023) (lf 3422724115) (lf 3422724115)) (node (lf 102816619585683) (lf 1134992876326060056) (lf 102816619585683) (lf 102816619585683)) (node (lf 9076798001593970114710) (lf 1099000915765919782) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8389615731) (lf 828752497295687716) (lf 8389615731) (lf 8389615731))) (node (node (lf 14698111123) (lf 927831143905607708) (lf 14698111123) (lf 14698111123)) (node (lf 35737953542169) (lf 9150368772665060474908) (lf 35737953542169) (lf 35737953542169)) (node (lf 7852564549) (lf 1099000917913403462) (lf 7852564549) (lf 7852564549)) (node (lf 1958079) (lf 11409260586) (lf 1958079) (lf 1958079)))) (node (node (node (lf 4630814725) (lf 3440943) (lf 97862709608498) (lf 4630814725)) (node (lf 3557138469) (lf 981890282822516800) (lf 3557138469) (lf 3557138469)) (node (lf 1564855) (lf 1080969471201902644) (lf 1564855) (lf 1564855)) (node (lf 7584211023) (lf 8707908112678497615880) (lf 7584211023) (lf 7584211023))) (node (node (lf 10537246859) (lf 3318163) (lf 10537246859) (lf 10537246859)) (node (lf 33538124849165) (lf 8043564121643404345360) (lf 33538124849165) (lf 33538124849165)) (node (lf 12322920481182758551566) (lf 860290892316508172) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 16980549875) (lf 846758099980615700) (lf 16980549875) (lf 16980549875))) (node (node (lf 29139004465171) (lf 837759150552727568) (lf 29139004465171) (lf 29139004465171)) (node (lf 29140480991253) (lf 1116988373152940056) (lf 29140480991253) (lf 29140480991253)) (node (lf 120410684874907) (lf 1564740) (lf 120410684874907) (lf 120410684874907)) (node (lf 2072701) (lf 1062939679261229092) (lf 2072701) (lf 2072701))) (node (node (lf 85837127663781805736280076) (lf 963877534184423468) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1531963) (lf 8855401011470265925660) (lf 1531963) (lf 1531963)) (node (lf 16577798375) (lf 6051198663690790535176) (lf 16577798375) (lf 16577798375)) (node (lf 17249050817) (lf 134152364916786) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 10134560903) (lf 3440955) (lf 103360267747388) (lf 10134560903)) (node (lf 127005875364007) (lf 1080981571400237142) (lf 127005875364007) (lf 127005875364007)) (node (lf 565315) (lf 8855364996966898057270) (lf 565315) (lf 565315)) (node (lf 62129856946281) (lf 765688907835981836) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 5301723143) (lf 3309933) (lf 5301723143) (lf 5301723143)) (node (lf 130303739076749) (lf 9150404794865009737744) (lf 130303739076749) (lf 130303739076749)) (node (lf 63228026216531) (lf 122605479165972) (lf 63228026216531) (lf 63228026216531)) (node (lf 16712130775) (lf 8560036937906308562980) (lf 16712130775) (lf 16712130775))) (node (node (lf 12282159251) (lf 95668450738200) (lf 12282159251) (lf 12282159251)) (node (lf 1499191) (lf 1080966172666970136) (lf 1499191) (lf 1499191)) (node (lf 1585337443753328672) (lf 15839256684) (lf 1585337443753328672) (lf 1585337443753328672)) (node (lf 139105067180221) (lf 103365233573926) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 270363) (lf 981880387217866798) (lf 270363) (lf 270363)) (node (lf 7010609527555859234970) (lf 1116987273641361452) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 16175145189) (lf 738665111585325064) (lf 16175145189) (lf 16175145189)) (node (lf 3178765) (lf 12617187388) (lf 3178765) (lf 3178765))))) (node (node (node (node (lf 155655) (lf 3473693) (lf 14093533264) (lf 155655)) (node (lf 1564815) (lf 131954482479156) (lf 1564815) (lf 1564815)) (node (lf 68723839311917) (lf 9150548925446248644652) (lf 68723839311917) (lf 68723839311917)) (node (lf 68727060930667) (lf 103363220307976) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 2885787659) (lf 3260743) (lf 2885787659) (lf 2885787659)) (node (lf 1333122668064702472) (lf 981863889643962384) (lf 1333122668064702472) (lf 1333122668064702472)) (node (lf 8486466157489704943750) (lf 9150666037728258162766) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7852679251) (lf 738671708923527188) (lf 7852679251) (lf 7852679251))) (node (node (lf 10035389081661512728584) (lf 3539321) (lf 10035389081661512728584) (lf 10035389081661512728584)) (node (lf 855780147877691534) (lf 8855419019271705673744) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 48934106587159) (lf 1062972118612672548) (lf 48934106587159) (lf 48934106587159)) (node (lf 136905775456441) (lf 134151425392676) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 1269787) (lf 136352529055768) (lf 1269787) (lf 1269787)) (node (lf 1515577) (lf 6715389547731715719196) (lf 1515577) (lf 1515577)) (node (lf 1925283) (lf 1062972120223285308) (lf 1925283) (lf 1925283)) (node (lf 2105591) (lf 8707709970787567370278) (lf 2105591) (lf 2105591)))) (node (node (node (lf 1597587) (lf 3408169) (lf 134155988795496) (lf 1597587)) (node (lf 12953329809) (lf 927843788759089210) (lf 12953329809) (lf 12953329809)) (node (lf 864795044787617948) (lf 864791188308672564) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 16175177957) (lf 7453313342881852227592) (lf 16175177957) (lf 16175177957))) (node (node (lf 15944059559941) (lf 3359063) (lf 15944059559941) (lf 15944059559941)) (node (lf 6862972516324592599178) (lf 7084324422609508073488) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 14698504331) (lf 122604673859592) (lf 14698504331) (lf 14698504331)) (node (lf 68727329415221) (lf 9932767252) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 10134659219) (lf 89619861889040) (lf 10134659219) (lf 10134659219)) (node (lf 837769598262853778) (lf 837764092583575576) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 8120901657) (lf 122606955561002) (lf 8120901657) (lf 8120901657)) (node (lf 8255332443) (lf 9002839860469435924516) (lf 8255332443) (lf 8255332443))) (node (node (lf 8043618171440365453450) (lf 1116982328255512604) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 66524279119897) (lf 1080949679992504348) (lf 66524279119897) (lf 66524279119897)) (node (lf 16443580645) (lf 1062972121699680338) (lf 16443580645) (lf 16443580645)) (node (lf 8658067577) (lf 6936804527508742930474) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 10000375941) (lf 3162419) (lf 846777890921480248) (lf 10000375941)) (node (lf 88255274414894044026257412) (lf 1116998271643877440) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 11806492703664705601592) (lf 1117005965339246644) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 110620845065368920025317422) (lf 6125057699778824273932) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 9731940485) (lf 3473761) (lf 9731940485) (lf 9731940485)) (node (lf 11068316684945203691532) (lf 819734300642934800) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 113813078204559) (lf 1062954524816015372) (lf 113813078204559) (lf 113813078204559)) (node (lf 16980549861) (lf 1098959680724140052) (lf 16980549861) (lf 16980549861))) (node (node (lf 10182728842672787832836) (lf 963859940119330832) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 33538930286613) (lf 105557411659800) (lf 33538930286613) (lf 33538930286613)) (node (lf 1126021967331803290) (lf 655423) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 70926889492573) (lf 1098968476817162276) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 103914386186389) (lf 1116987276527599660) (lf 103914386186389) (lf 103914386186389)) (node (lf 94902964506261946789871642) (lf 9298275991627431346204) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 16040911015) (lf 6789068426640514777096) (lf 16040911015) (lf 16040911015)) (node (lf 1157563659344281792) (lf 111063023042616) (lf 1157563659344281792) (lf 1157563659344281792)))) (node (node (node (lf 13355835527) (lf 3375425) (lf 127550328897604) (lf 13355835527)) (node (lf 1035927981061849222) (lf 1135024766928781398) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1630403) (lf 9298239977124063477814) (lf 1630403) (lf 1630403)) (node (lf 111225898279995991999184976) (lf 9395798028) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 11745239183) (lf 3375473) (lf 11745239183) (lf 11745239183)) (node (lf 1062944631225090188) (lf 8043618164838932889616) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 14698602707) (lf 1062954525352886292) (lf 14698602707) (lf 14698602707)) (node (lf 16577781975) (lf 6789167521225479897124) (lf 16577781975) (lf 16577781975))) (node (node (lf 14429905047) (lf 13086654488) (lf 14429905047) (lf 14429905047)) (node (lf 65424633159703) (lf 1080969471201902616) (lf 65424633159703) (lf 65424633159703)) (node (lf 942181) (lf 860288695843356722) (lf 942181) (lf 942181)) (node (lf 139104664527037) (lf 11140792358) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 221207) (lf 1116999921649516590) (lf 221207) (lf 221207)) (node (lf 9224227823600260169882) (lf 8855256905078282829868) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1925227) (lf 9002749773083725561864) (lf 1925227) (lf 1925227)) (node (lf 3375377) (lf 134153036005436) (lf 3375377) (lf 3375377))))) (node (node (node (node (lf 1138821) (lf 3408159) (lf 15838576720) (lf 1138821)) (node (lf 2214830105) (lf 138551552344116) (lf 2214830105) (lf 2214830105)) (node (lf 68723570810909) (lf 9150666019036560490540) (lf 68723570810909) (lf 68723570810909)) (node (lf 13429788193594314408036) (lf 9127460872) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 5033517067) (lf 3293515) (lf 5033517067) (lf 5033517067)) (node (lf 58827026571307) (lf 6346382602065745772560) (lf 58827026571307) (lf 58827026571307)) (node (lf 15570878600) (lf 9298239996915272777818) (lf 15570878600) (lf 15570878600)) (node (lf 7718199347) (lf 6789149498030877360148) (lf 7718199347) (lf 7718199347))) (node (node (lf 720655664502898824) (lf 3391869) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 8781505959233624260750) (lf 9298239956233342550032) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 12617969311018801217558) (lf 1004400584578973734) (lf 12617969311018801217558) (lf 12617969311018801217558)) (node (lf 141303956185273) (lf 801730898994544676) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 6107144219) (lf 878296495806578716) (lf 6107144219) (lf 6107144219)) (node (lf 66524279136309) (lf 7895981168451274506268) (lf 66524279136309) (lf 66524279136309)) (node (lf 1876069) (lf 14965997636) (lf 1876069) (lf 1876069)) (node (lf 2056439) (lf 9003056034351061729318) (lf 2056439) (lf 2056439)))) (node (node (node (lf 1409359877) (lf 3244331) (lf 9002839868166017318962) (lf 1409359877)) (node (lf 319523) (lf 1080966176089964602) (lf 319523) (lf 319523)) (node (lf 1135011022429847708) (lf 1135007169977434164) (lf 1135011022429847708) (lf 1135011022429847708)) (node (lf 16175177901) (lf 9002839845076273135624) (lf 16175177901) (lf 16175177901))) (node (node (lf 9887652990688889487364) (lf 3342681) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 8633913991695749628042) (lf 8855211853688846254096) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1933514) (lf 1062972116733624328) (lf 1933514) (lf 1933514)) (node (lf 68727329300533) (lf 134150351650836) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 12013723795) (lf 105564055560256) (lf 12013723795) (lf 12013723795)) (node (lf 8929061901273685835922) (lf 981879282806915096) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 67626206978131) (lf 1062972119015325738) (lf 67626206978131) (lf 67626206978131)) (node (lf 16980599003) (lf 846766896073637924) (lf 16980599003) (lf 16980599003))) (node (node (lf 18143888187405) (lf 94568939159596) (lf 18143888187405) (lf 18143888187405)) (node (lf 8120639513) (lf 7084387479601361141788) (lf 8120639513) (lf 8120639513)) (node (lf 16443547813) (lf 134155384815708) (lf 16443547813) (lf 16443547813)) (node (lf 8658034801) (lf 93464663097386) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 1543577607) (lf 3359031) (lf 9002857885863061717048) (lf 1543577607)) (node (lf 1026915284114751620) (lf 963883583041880142) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 106115557171361) (lf 1135024762163740724) (lf 106115557171361) (lf 106115557171361)) (node (lf 16175194287) (lf 738667310071709708) (lf 16175194287) (lf 16175194287))) (node (node (lf 10537246853) (lf 3162467) (lf 10537246853) (lf 10537246853)) (node (lf 103915460059301) (lf 963849490866274320) (lf 103915460059301) (lf 103915460059301)) (node (lf 1071978770998018190) (lf 1004393986301149204) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 8121147495) (lf 6272640672762163413028) (lf 8121147495) (lf 8121147495))) (node (node (lf 10182836931263069331460) (lf 981891930814890000) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 64325255864341) (lf 131948911951896) (lf 64325255864341) (lf 64325255864341)) (node (lf 68725718605853) (lf 14966997074) (lf 68725718605853) (lf 68725718605853)) (node (lf 68726792364093) (lf 1044925280483508260) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 103914654638221) (lf 95668450787374) (lf 103914654638221) (lf 103914654638221)) (node (lf 103916399648939) (lf 9150368781461153497132) (lf 103916399648939) (lf 103916399648939)) (node (lf 9076870068535266164902) (lf 6125057697579801018376) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3227907) (lf 12348784696) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1122313) (lf 3506497) (lf 1099008059235991632) (lf 1122313)) (node (lf 7046750245) (lf 1135026965952036954) (lf 7046750245) (lf 7046750245)) (node (lf 178125514752004) (lf 8855401027962940342330) (lf 178125514752004) (lf 178125514752004)) (node (lf 13577380161132323209296) (lf 127552744914956) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 11745222791) (lf 3482023) (lf 11745222791) (lf 11745222791)) (node (lf 1433647) (lf 8043645186436697161744) (lf 1433647) (lf 1433647)) (node (lf 14698569875) (lf 1004396186398179364) (lf 14698569875) (lf 14698569875)) (node (lf 66528306077785) (lf 97867541135396) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 31337759285257) (lf 105564055535640) (lf 31337759285257) (lf 31337759285257)) (node (lf 101717107957911) (lf 1080977167783411736) (lf 101717107957911) (lf 101717107957911)) (node (lf 106994141370981130044981282) (lf 122607492431922) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 1153060609606910140) (lf 134151559610406) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 10551816850932691550222) (lf 107214866432052) (lf 10551816850932691550222) (lf 10551816850932691550222)) (node (lf 35738222026781) (lf 9297996777246626889772) (lf 35738222026781) (lf 35738222026781)) (node (lf 8255266859) (lf 6936723444023752441864) (lf 8255266859) (lf 8255266859)) (node (lf 3490065) (lf 720964) (lf 3490065) (lf 3490065))))) (node (node (node (node (lf 1138823) (lf 3522847) (lf 753752) (lf 1138823)) (node (lf 2214797329) (lf 963870386754863158) (lf 2214797329) (lf 2214797329)) (node (lf 139101174472891) (lf 9150422825756193669166) (lf 139101174472891) (lf 139101174472891)) (node (lf 13429788191944845590572) (lf 127552476479496) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 13624254603) (lf 3539279) (lf 13624254603) (lf 13624254603)) (node (lf 90068884532266470469812234) (lf 7084252365015470014480) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 58829979639883) (lf 860277697908342792) (lf 58829979639883) (lf 58829979639883)) (node (lf 16443662515) (lf 9002758786880050085908) (lf 16443662515) (lf 16443662515))) (node (node (lf 87970662170760) (lf 3539325) (lf 87970662170760) (lf 87970662170760)) (node (lf 92487031319406406334308386) (lf 819740897712504856) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 1108007568553951430) (lf 1004418176765280294) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 1121531563521933496) (lf 8707664933691781955620) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 10537361547) (lf 819744752848519196) (lf 10537361547) (lf 10537361547)) (node (lf 3825655833) (lf 9297933718055750565916) (lf 3825655833) (lf 3825655833)) (node (lf 7047258149) (lf 134155384815684) (lf 7047258149) (lf 7047258149)) (node (lf 2023663) (lf 11409063978) (lf 2023663) (lf 2023663)))) (node (node (node (lf 2483134469) (lf 3457325) (lf 97862441009202) (lf 2483134469)) (node (lf 1368227) (lf 927847087293972544) (lf 1368227) (lf 1368227)) (node (lf 516151) (lf 1135009369000722484) (lf 516151) (lf 516151)) (node (lf 9298240007368016167084) (lf 8560136001704948105224) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 86321394720907) (lf 3490139) (lf 86321394720907) (lf 86321394720907)) (node (lf 59926403964965) (lf 6715398548333900709904) (lf 59926403964965) (lf 59926403964965)) (node (lf 15839346828) (lf 12818939916) (lf 15839346828) (lf 15839346828)) (node (lf 13724936101522781798452) (lf 8560090972305744085012) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 14161436819) (lf 774708755769425936) (lf 14161436819) (lf 14161436819)) (node (lf 64325255864371) (lf 95661001654296) (lf 64325255864371) (lf 64325255864371)) (node (lf 12765561280206010400794) (lf 12819300408) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 16846250203) (lf 945846087204765732) (lf 16846250203) (lf 16846250203))) (node (node (lf 51131384569869) (lf 864785697394393132) (lf 51131384569869) (lf 51131384569869)) (node (lf 136352328261814) (lf 8043645193033766928412) (lf 136352328261814) (lf 136352328261814)) (node (lf 7047274535) (lf 6272523563778688778248) (lf 7047274535) (lf 7047274535)) (node (lf 8657969217) (lf 11946033202) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 4764917767) (lf 3506487) (lf 103359999148092) (lf 4764917767)) (node (lf 6912598055) (lf 1117005970372755534) (lf 6912598055) (lf 6912598055)) (node (lf 1153027620231151800) (lf 1135039055815114804) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 16040911023) (lf 91268860657676) (lf 16040911023) (lf 16040911023))) (node (node (lf 1171471) (lf 3342691) (lf 1171471) (lf 1171471)) (node (lf 130304812884139) (lf 1134986279256490000) (lf 130304812884139) (lf 130304812884139)) (node (lf 62127843434513) (lf 860285395295158292) (lf 62127843434513) (lf 62127843434513)) (node (lf 7986798647) (lf 6936723459416915230756) (lf 7986798647) (lf 7986798647))) (node (node (lf 1237015) (lf 1134996725959720976) (lf 1237015) (lf 1237015)) (node (lf 64324987297813) (lf 981884780365135896) (lf 64324987297813) (lf 64324987297813)) (node (lf 1827031) (lf 1826908) (lf 1827031) (lf 1827031)) (node (lf 114852675792889672121417788) (lf 9003074047650059616292) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 846764701413228692) (lf 878307492130979886) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 138001394393259) (lf 927836086473228332) (lf 138001394393259) (lf 138001394393259)) (node (lf 136905372803303) (lf 6789140484234552836104) (lf 136905372803303) (lf 136905372803303)) (node (lf 3350935) (lf 12617023548) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1677860873) (lf 3195205) (lf 1677860873) (lf 1677860873)) (node (lf 3825508361) (lf 774698303697911824) (lf 3825508361) (lf 3825508361)) (node (lf 1630279) (lf 8855401031261475225664) (lf 1630279) (lf 1630279)) (node (lf 1153054011731837160) (lf 846753701934104588) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 1187857) (lf 3277173) (lf 1187857) (lf 1187857)) (node (lf 11142112669538808283150) (lf 7896134284241535614992) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 1999058) (lf 860288694903832612) (lf 1999058) (lf 1999058)) (node (lf 113643749955258445950943320) (lf 108862657576996) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 48932092911641) (lf 117658683621400) (lf 48932092911641) (lf 48932092911641)) (node (lf 135802102669463) (lf 1080983764853276696) (lf 135802102669463) (lf 135802102669463)) (node (lf 1876163) (lf 1044940128856637490) (lf 1876163) (lf 1876163)) (node (lf 1056887) (lf 828753596270444582) (lf 1056887) (lf 1056887))) (node (node (lf 1564833) (lf 117658683621428) (lf 1564833) (lf 1564833)) (node (lf 68723570860085) (lf 9298023798844391161900) (lf 68723570860085) (lf 68723570860085)) (node (lf 15906726091) (lf 8560036922513145774088) (lf 15906726091) (lf 15906726091)) (node (lf 3326229) (lf 16375513156) (lf 3326229) (lf 3326229)))))) (node (node (node (node (node (lf 155653) (lf 3490073) (lf 13556645962) (lf 155653)) (node (lf 1826971) (lf 131948911951907) (lf 1826971) (lf 1826971)) (node (lf 35738221977629) (lf 9298086849239174463532) (lf 35738221977629) (lf 35738221977629)) (node (lf 16846250155) (lf 8707628889501600137224) (lf 16846250155) (lf 16846250155))) (node (node (lf 1138699) (lf 3162439) (lf 1138699) (lf 1138699)) (node (lf 1333122668064718884) (lf 864770297587499024) (lf 1333122668064718884) (lf 1333122668064718884)) (node (lf 13893165191) (lf 8043744299713359953998) (lf 13893165191) (lf 13893165191)) (node (lf 140753663525096) (lf 6936714443421567451156) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 44531361882121) (lf 3424633) (lf 44531361882121) (lf 44531361882121)) (node (lf 131403384971431) (lf 8855401004873196158992) (lf 131403384971431) (lf 131403384971431)) (node (lf 1761367) (lf 1004418176631062564) (lf 1761367) (lf 1761367)) (node (lf 113643749955257345633878072) (lf 11006607396) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 84628054252196339615170568) (lf 131948912074776) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 9076653869361651925142) (lf 1135043453861691416) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1892515) (lf 1004411581171810364) (lf 1892515) (lf 1892515)) (node (lf 909375) (lf 846767995316830246) (lf 909375) (lf 909375)))) (node (node (node (lf 1335435) (lf 3326245) (lf 15838576732) (lf 1335435)) (node (lf 532513) (lf 1135007172595253302) (lf 532513) (lf 532513)) (node (lf 139101174472877) (lf 9150666020136072118318) (lf 139101174472877) (lf 139101174472877)) (node (lf 16980484331) (lf 9002812823478508863496) (lf 16980484331) (lf 16980484331))) (node (node (lf 7453250302387237781643) (lf 3162451) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 129205167038635) (lf 9297861653864642740240) (lf 129205167038635) (lf 129205167038635)) (node (lf 15772278987) (lf 14966390792) (lf 15772278987) (lf 15772278987)) (node (lf 16309182643) (lf 9932668948) (lf 16309182643) (lf 16309182643))) (node (node (lf 5570207763) (lf 3473791) (lf 5570207763) (lf 5570207763)) (node (lf 133603213631667) (lf 783720896249823256) (lf 133603213631667) (lf 133603213631667)) (node (lf 8120901719) (lf 12819185706) (lf 8120901719) (lf 8120901719)) (node (lf 8389615723) (lf 828752497564123172) (lf 8389615723) (lf 8389615723))) (node (node (lf 12550627467) (lf 981874339434151964) (lf 12550627467) (lf 12550627467)) (node (lf 66524816023605) (lf 837755296490618908) (lf 66524816023605) (lf 66524816023605)) (node (lf 7852564517) (lf 122609103208522) (lf 7852564517) (lf 7852564517)) (node (lf 1827007) (lf 127554758180906) (lf 1827007) (lf 1827007)))) (node (node (node (lf 9463472261) (lf 3457327) (lf 9003056040948131495986) (lf 9463472261)) (node (lf 3020201989) (lf 981891934036115520) (lf 3020201989) (lf 3020201989)) (node (lf 1564847) (lf 1116998268757737524) (lf 1564847) (lf 1564847)) (node (lf 7584210991) (lf 9003056017858387312648) (lf 7584210991) (lf 7584210991))) (node (node (lf 11610988683) (lf 3375457) (lf 11610988683) (lf 11610988683)) (node (lf 59927477723173) (lf 8855220860888101011472) (lf 59927477723173) (lf 59927477723173)) (node (lf 12322920481182758518798) (lf 122604942458892) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 139104933028069) (lf 9002857866071852417044) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 15944596496389) (lf 864780748316999696) (lf 15944596496389) (lf 15944596496389)) (node (lf 64324987412517) (lf 1135002771930857496) (lf 64324987412517) (lf 64324987412517)) (node (lf 1126021967331868874) (lf 1826884) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 68727732084845) (lf 1098968476817063972) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 85837127663780156267462668) (lf 981879287706239020) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 33539064487979) (lf 8855419025868775440412) (lf 33539064487979) (lf 33539064487979)) (node (lf 15638257863) (lf 6124985639985762959368) (lf 15638257863) (lf 15638257863)) (node (lf 17249018097) (lf 103366441533496) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 11208302727) (lf 3506491) (lf 111056580591684) (lf 11208302727)) (node (lf 819750800901554310) (lf 1117010366271782998) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 581699) (lf 8855401025763917086774) (lf 581699) (lf 581699)) (node (lf 62129856946257) (lf 97865930522636) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 5301985295) (lf 3342701) (lf 5301985295) (lf 5301985295)) (node (lf 130304812884109) (lf 9297978747454954586128) (lf 130304812884109) (lf 130304812884109)) (node (lf 63227757748243) (lf 1004411578487455764) (lf 63227757748243) (lf 63227757748243)) (node (lf 16712130743) (lf 8707610890496253411364) (lf 16712130743) (lf 16712130743))) (node (node (lf 14429642899) (lf 107214061027352) (lf 14429642899) (lf 14429642899)) (node (lf 31339772796967) (lf 1135009369000722456) (lf 31339772796967) (lf 31339772796967)) (node (lf 1585337443753263136) (lf 15839518828) (lf 1585337443753263136) (lf 1585337443753263136)) (node (lf 141304224719085) (lf 11140628518) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 270359) (lf 1080959579020197934) (lf 270359) (lf 270359)) (node (lf 9224227824150620029098) (lf 1135001672419278892) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 16712016101) (lf 738665111853760520) (lf 16712016101) (lf 16712016101)) (node (lf 3244301) (lf 12617220156) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 155659) (lf 3490077) (lf 720976) (lf 155659)) (node (lf 1826959) (lf 136350381572148) (lf 1826959) (lf 1826959)) (node (lf 68723839311901) (lf 9298122878036193493036) (lf 68723839311901) (lf 68723839311901)) (node (lf 68726792478765) (lf 9127362568) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 5033271307) (lf 3162443) (lf 5033271307) (lf 5033271307)) (node (lf 1400875) (lf 1080943082922508304) (lf 1400875) (lf 1400875)) (node (lf 15637995657) (lf 9298239990318203011150) (lf 15637995657) (lf 15637995657)) (node (lf 7852679219) (lf 8560027921910960783380) (lf 7852679219) (lf 7852679219))) (node (node (lf 10035389081661512712200) (lf 3187075) (lf 10035389081661512712200) (lf 10035389081661512712200)) (node (lf 1071961176664260774) (lf 9150566924451595370512) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 65426915254343) (lf 1099000915631702052) (lf 65426915254343) (lf 65426915254343)) (node (lf 141303956283625) (lf 6789203550022498926628) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 1946378259) (lf 138549404860440) (lf 1946378259) (lf 1946378259)) (node (lf 35737953558581) (lf 6862963500321660567580) (lf 35737953558581) (lf 35737953558581)) (node (lf 1990851) (lf 1099000917242314812) (lf 1990851) (lf 1990851)) (node (lf 2105583) (lf 91265639677990) (lf 2105583) (lf 2105583)))) (node (node (node (lf 7158066364012550996100) (lf 3424553) (lf 134156257230956) (lf 7158066364012550996100)) (node (lf 105563922071696) (lf 963872585778118714) (lf 105563922071696) (lf 105563922071696)) (node (lf 1135012671898730668) (lf 963870381587218484) (lf 1135012671898730668) (lf 1135012671898730668)) (node (lf 132507057823917) (lf 828737103596027912) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 24740957921293) (lf 3424599) (lf 24740957921293) (lf 24740957921293)) (node (lf 8633913991695816810658) (lf 7600833256674315042832) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 15772246155) (lf 1004411577682149384) (lf 15772246155) (lf 15772246155)) (node (lf 68727597867109) (lf 9932832788) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 10403094675) (lf 94568939282476) (lf 10403094675) (lf 10403094675)) (node (lf 1089973376620322978) (lf 864785690750451736) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 1549304248486510616) (lf 1004418177033715754) (lf 1549304248486510616) (lf 1549304248486510616)) (node (lf 8255135803) (lf 846766894463025188) (lf 8255135803) (lf 8255135803))) (node (node (lf 1286173) (lf 1134996726765027356) (lf 1286173) (lf 1286173)) (node (lf 4362543129) (lf 1116978477548339228) (lf 4362543129) (lf 4362543129)) (node (lf 15638241445) (lf 14966030424) (lf 15638241445) (lf 15638241445)) (node (lf 8658067569) (lf 8707691958588081111082) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 11074117765) (lf 3309875) (lf 846777891189915704) (lf 11074117765)) (node (lf 94569074278532) (lf 1116999922857476160) (lf 94569074278532) (lf 94569074278532)) (node (lf 96718788228421268288241696) (lf 1135020364117164084) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 16175194347) (lf 90169349013516) (lf 16175194347) (lf 16175194347))) (node (node (lf 95118293082253) (lf 3490145) (lf 95118293082253) (lf 95118293082253)) (node (lf 11068532865973856059428) (lf 837748699420852240) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 1071978770998051014) (lf 1062972117002059788) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 1135043461982863588) (lf 945837291514511380) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 10182836931263069331474) (lf 981863889644052496) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 64325524332597) (lf 113254932578328) (lf 64325524332597) (lf 64325524332597)) (node (lf 9224371956382669815962) (lf 1564752) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 68727329366109) (lf 945846087607533604) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 103914386186381) (lf 1116999921515298860) (lf 103914386186381) (lf 103914386186381)) (node (lf 94905178124558541550665770) (lf 783720896652492844) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 16577781959) (lf 6936642379230459625480) (lf 16577781959) (lf 16577781959)) (node (lf 3162371) (lf 12348686392) (lf 3162371) (lf 3162371)))) (node (node (node (lf 11208417415) (lf 3408193) (lf 1062977062656868420) (lf 11208417415)) (node (lf 8486322024707295297670) (lf 1080983768276009050) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1663171) (lf 9298276005921082507318) (lf 1663171) (lf 1663171)) (node (lf 13577380161132323242088) (lf 9395896332) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 13892722831) (lf 3408241) (lf 13892722831) (lf 13892722831)) (node (lf 1062952877763674252) (lf 8855274904083629555728) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 16309215443) (lf 1062972117538930708) (lf 16309215443) (lf 16309215443)) (node (lf 16577781943) (lf 6936741473815424745508) (lf 16577781943) (lf 16577781943))) (node (node (lf 963870385950048390) (lf 100066497314840) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 93696104730989123407855638) (lf 1116998268757737496) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 876647) (lf 860290894866645042) (lf 876647) (lf 876647)) (node (lf 1153060609606975724) (lf 11140825126) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 221199) (lf 1135002774548742190) (lf 221199) (lf 221199)) (node (lf 1548349) (lf 9150404810258172526636) (lf 1548349) (lf 1548349)) (node (lf 7449976939) (lf 91268592222216) (lf 7449976939) (lf 7449976939)) (node (lf 3408145) (lf 13288128580) (lf 3408145) (lf 3408145))))) (node (node (node (node (lf 1204357) (lf 3440927) (lf 16375513168) (lf 1204357)) (node (lf 2214830097) (lf 837769597188259894) (lf 2214830097) (lf 2214830097)) (node (lf 68723570745373) (lf 9298239971626505338924) (lf 68723570745373) (lf 68723570745373)) (node (lf 110016824881924623630630956) (lf 115457848393736) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 9597722763) (lf 3359055) (lf 9597722763) (lf 9597722763)) (node (lf 32438747488267) (lf 6420169578360718196752) (lf 32438747488267) (lf 32438747488267)) (node (lf 15570878600) (lf 9298276025712291807322) (lf 15570878600) (lf 15570878600)) (node (lf 16577896691) (lf 6936723450620822208532) (lf 16577896691) (lf 16577896691))) (node (node (lf 720655664502898824) (lf 3416479) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 1466419) (lf 774704900767711256) (lf 1466419) (lf 1466419)) (node (lf 12618104419557713788950) (lf 1004406082137194534) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 1153058410315284712) (lf 801730899531415588) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 3959644179) (lf 783715955829489692) (lf 3959644179) (lf 3959644179)) (node (lf 4362543159) (lf 8043555121041219354652) (lf 4362543159) (lf 4362543159)) (node (lf 7315726437) (lf 14966030404) (lf 7315726437) (lf 7315726437)) (node (lf 2056431) (lf 97867943788586) (lf 2056431) (lf 2056431)))) (node (node (node (lf 2483101701) (lf 3309867) (lf 846774592386596914) (lf 2483101701)) (node (lf 352291) (lf 1116994973108994106) (lf 352291) (lf 352291)) (node (lf 1135012671898615964) (lf 864793387331960884) (lf 1135012671898615964) (lf 1135012671898615964)) (node (lf 16980484325) (lf 846751501300236296) (lf 16980484325) (lf 16980484325))) (node (node (lf 9887652997286160605194) (lf 3359067) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 1417261) (lf 9150359758868735950864) (lf 1417261) (lf 1417261)) (node (lf 1654924) (lf 1099000913752653832) (lf 1654924) (lf 1654924)) (node (lf 13724936103172250681444) (lf 6789203541226405904404) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 14161207443) (lf 138549404860483) (lf 14161207443) (lf 14161207443)) (node (lf 33538930286643) (lf 1080958476085461016) (lf 33538930286643) (lf 33538930286643)) (node (lf 67626206978123) (lf 1099000916034355242) (lf 67626206978123) (lf 67626206978123)) (node (lf 16980598971) (lf 8560136017098110894116) (lf 16980598971) (lf 16980598971))) (node (node (lf 33537050976269) (lf 107213926858796) (lf 33537050976269) (lf 33537050976269)) (node (lf 94300641436780481776877592) (lf 8855274910680699322396) (lf 94300641436780481776877592) (lf 94300641436780481776877592)) (node (lf 1892455) (lf 1099008066416705644) (lf 1892455) (lf 1892455)) (node (lf 1056889) (lf 101167015591986) (lf 1056889) (lf 1056889)))) (node (node (node (lf 2617319431) (lf 3408183) (lf 101160975892536) (lf 2617319431)) (node (lf 1368103) (lf 981897979403911246) (lf 1368103) (lf 1368103)) (node (lf 141300197728441) (lf 1080983764853276724) (lf 141300197728441) (lf 141300197728441)) (node (lf 16040943823) (lf 738667310877016076) (lf 16040943823) (lf 16040943823))) (node (node (lf 11610988677) (lf 3228003) (lf 11610988677) (lf 11610988677)) (node (lf 95119232770189) (lf 981863889644191760) (lf 95119232770189) (lf 95119232770189)) (node (lf 8781650092016033906830) (lf 860280997248581652) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 8121147479) (lf 91270471270436) (lf 8121147479) (lf 8121147479))) (node (node (lf 10537312403) (lf 1080953530431176720) (lf 10537312403) (lf 10537312403)) (node (lf 33538661720085) (lf 136347495333912) (lf 33538661720085) (lf 33538661720085)) (node (lf 8389369885) (lf 1564760) (lf 8389369885) (lf 8389369885)) (node (lf 114852675792889672658419804) (lf 1098968476817260580) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 103914386137229) (lf 819750800632234030) (lf 103914386137229) (lf 103914386137229)) (node (lf 103916399648923) (lf 819749693805723692) (lf 103916399648923) (lf 103916399648923)) (node (lf 1908841) (lf 6272631650169745866760) (lf 1908841) (lf 1908841)) (node (lf 3285391) (lf 127555697705016) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1140924423) (lf 3522881) (lf 129749620588632) (lf 1140924423)) (node (lf 3825524745) (lf 1135039058432458864) (lf 3825524745) (lf 3825524745)) (node (lf 1459221259480481796) (lf 9298239979323086733370) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 13577380161132188991568) (lf 129751768203276) (lf 13577380161132188991568) (lf 13577380161132188991568))) (node (node (lf 13892706439) (lf 3506545) (lf 13892706439) (lf 13892706439)) (node (lf 25841409253391) (lf 8855301925681393827856) (lf 25841409253391) (lf 25841409253391)) (node (lf 133605361344659) (lf 12819136548) (lf 133605361344659) (lf 133605361344659)) (node (lf 66528306077753) (lf 101166076067876) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 48929945329673) (lf 107215269134360) (lf 48929945329673) (lf 48929945329673)) (node (lf 135802102669491) (lf 1117005965339246616) (lf 135802102669491) (lf 135802102669491)) (node (lf 1892581) (lf 1004411580500721714) (lf 1892581) (lf 1892581)) (node (lf 1139548161054703804) (lf 6936777503711955402790) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 1319067) (lf 105564055535668) (lf 1319067) (lf 1319067)) (node (lf 68723839311931) (lf 7896071249239915102252) (lf 68723839311931) (lf 68723839311931)) (node (lf 7181262891) (lf 747672310303211528) (lf 7181262891) (lf 7181262891)) (node (lf 3522833) (lf 753732) (lf 3522833) (lf 3522833))))) (node (node (node (node (lf 1204359) (lf 3178789) (lf 15570108504) (lf 1204359)) (node (lf 4362346521) (lf 981884785264377910) (lf 4362346521) (lf 4362346521)) (node (lf 103916399599773) (lf 9298023799943902789678) (lf 103916399599773) (lf 103916399599773)) (node (lf 13429788193594314358828) (lf 129751499767816) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 11476787339) (lf 3178833) (lf 11476787339) (lf 11476787339)) (node (lf 102816082665643) (lf 7600761199080276983824) (lf 102816082665643) (lf 102816082665643)) (node (lf 50033081278475) (lf 1004392885984198664) (lf 50033081278475) (lf 50033081278475)) (node (lf 16577880275) (lf 93468420816916) (lf 16577880275) (lf 16577880275))) (node (node (lf 87970662154376) (lf 3359103) (lf 87970662154376) (lf 87970662154376)) (node (lf 92487031301390908245950482) (lf 981870486713761816) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 999917328870719638) (lf 122606687289382) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 1153058410315186360) (lf 9002812838871671652388) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 12550643867) (lf 837759151358033948) (lf 12550643867) (lf 12550643867)) (node (lf 8120639543) (lf 7084333436405832597532) (lf 8120639543) (lf 8120639543)) (node (lf 7852630117) (lf 122608834773062) (lf 7852630117) (lf 7852630117)) (node (lf 2023647) (lf 11409162282) (lf 2023647) (lf 2023647)))) (node (node (node (lf 4630618117) (lf 3506477) (lf 909824987169898546) (lf 4630618117)) (node (lf 1400995) (lf 927848738507571264) (lf 1400995) (lf 1400995)) (node (lf 516143) (lf 927847081589604404) (lf 516143) (lf 516143)) (node (lf 1957999) (lf 1098953083654275080) (lf 1957999) (lf 1957999))) (node (node (lf 95117487743115) (lf 3178845) (lf 95117487743115) (lf 95117487743115)) (node (lf 33538124898317) (lf 6862972500923845558288) (lf 33538124898317) (lf 33538124898317)) (node (lf 1933452) (lf 14966423564) (lf 1933452) (lf 1933452)) (node (lf 13724936103172250566708) (lf 9002812830075578630164) (lf 13724936103172250566708) (lf 13724936103172250566708))) (node (node (lf 1220629) (lf 783715955024183312) (lf 1220629) (lf 1220629)) (node (lf 33538661834789) (lf 837765192095219736) (lf 33538661834789) (lf 33538661834789)) (node (lf 12765696388745191374874) (lf 14966784056) (lf 12765696388745191374874) (lf 12765696388745191374874)) (node (lf 16846250171) (lf 90165859614756) (lf 16846250171) (lf 16846250171))) (node (node (lf 85835946946058649289785356) (lf 878307491996762156) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 16644513974) (lf 8855301932278463594524) (lf 16644513974) (lf 16644513974)) (node (lf 7986798663) (lf 76974940848136) (lf 7986798663) (lf 7986798663)) (node (lf 1056833) (lf 11946098738) (lf 1056833) (lf 1056833)))) (node (node (node (lf 4765048839) (lf 3326265) (lf 909830484191166524) (lf 4765048839)) (node (lf 6912663591) (lf 1135020366734786638) (lf 6912663591) (lf 6912663591)) (node (lf 9445602264933595545760) (lf 1135043453861691444) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 16040714415) (lf 747674509863337996) (lf 16040714415) (lf 16040714415))) (node (node (lf 3154255887) (lf 3211625) (lf 3154255887) (lf 3154255887)) (node (lf 130303739125901) (lf 7896026197850478526480) (lf 130303739125901) (lf 130303739125901)) (node (lf 7583965201) (lf 1004400583371014164) (lf 7583965201) (lf 7583965201)) (node (lf 7986667575) (lf 747687703466000420) (lf 7986667575) (lf 7986667575))) (node (node (lf 3691192343) (lf 89620666875928) (lf 3691192343) (lf 3691192343)) (node (lf 93089501971846011145191444) (lf 1080963973643681816) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 1827023) (lf 15570108479) (lf 1827023) (lf 1827023)) (node (lf 114852675792886373586534460) (lf 93469628776486) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 846764701413228684) (lf 927837191689322542) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 102816351084699) (lf 963864884029063212) (lf 102816351084699) (lf 102816351084699)) (node (lf 16175145191) (lf 6936714436824497684488) (lf 16175145191) (lf 16175145191)) (node (lf 3424519) (lf 108864268189756) (lf 3424519) (lf 3424519)))) (node (node (node (lf 9739988966106397196292) (lf 3227973) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 7046897701) (lf 783705503086870544) (lf 7046897701) (lf 7046897701)) (node (lf 12027736546106338197510) (lf 8855419045659984740416) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1153054011731837160) (lf 1062926485121794060) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 9346855575561) (lf 3309941) (lf 9346855575561) (lf 9346855575561)) (node (lf 11142328850567594852390) (lf 8855364976076177129488) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 1720468) (lf 122606552907812) (lf 1720468) (lf 1720468)) (node (lf 113643749955258445950943288) (lf 111061680865316) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 48932092846089) (lf 117660831105048) (lf 48932092846089) (lf 48932092846089)) (node (lf 100617327796375) (lf 1117012562409111576) (lf 100617327796375) (lf 100617327796375)) (node (lf 1876131) (lf 1062954527366152242) (lf 1876131) (lf 1876131)) (node (lf 1056879) (lf 828753596807315494) (lf 1056879) (lf 1056879))) (node (node (lf 1826977) (lf 117653516083252) (lf 1826977) (lf 1826977)) (node (lf 33539064438813) (lf 7896134299634698403884) (lf 33539064438813) (lf 33539064438813)) (node (lf 15906726059) (lf 8707610875103090622472) (lf 15906726059) (lf 15906726059)) (node (lf 3375385) (lf 13288210502) (lf 3375385) (lf 3375385)))))) (node (node (node (node (node (lf 286725) (lf 3375389) (lf 13556711498) (lf 286725)) (node (lf 1237135) (lf 131952334995508) (lf 1237135) (lf 1237135)) (node (lf 68723839311925) (lf 8043744281021662281772) (lf 68723839311925) (lf 68723839311925)) (node (lf 15772246187) (lf 97865662087176) (lf 15772246187) (lf 15772246187))) (node (node (lf 1006739467) (lf 3211591) (lf 1006739467) (lf 1006739467)) (node (lf 1333122666856742920) (lf 927820693310210064) (lf 1333122666856742920) (lf 1333122666856742920)) (node (lf 15503909063) (lf 8855401038958056620110) (lf 15503909063) (lf 15503909063)) (node (lf 1990771) (lf 738671708118220820) (lf 1990771) (lf 1990771))) (node (node (lf 10035172900632860393480) (lf 3449251) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 131403384971407) (lf 9150548910053085855760) (lf 131403384971407) (lf 131403384971407)) (node (lf 48934106587207) (lf 122606553071652) (lf 48934106587207) (lf 48934106587207)) (node (lf 136905775554793) (lf 127554355527716) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 84628054252200188107210760) (lf 131954482479128) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 9076653869361651826838) (lf 6420241642551826022428) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1990891) (lf 122608163684412) (lf 1990891) (lf 1990891)) (node (lf 14093889000144529899582) (lf 846767995585265702) (lf 14093889000144529899582) (lf 14093889000144529899582)))) (node (node (node (lf 1597579) (lf 3162407) (lf 16375513180) (lf 1597579)) (node (lf 10805813393) (lf 864793393975787578) (lf 10805813393) (lf 10805813393)) (node (lf 139101174472861) (lf 9298239972726016966702) (lf 139101174472861) (lf 139101174472861)) (node (lf 15906726061) (lf 6936804508817045258248) (lf 15906726061) (lf 15906726061))) (node (node (lf 1155085) (lf 3227987) (lf 1155085) (lf 1155085)) (node (lf 102816082649227) (lf 6420241635954756255760) (lf 102816082649227) (lf 102816082649227)) (node (lf 13893197963) (lf 1004400582565707784) (lf 13893197963) (lf 13893197963)) (node (lf 9224480056519836713138) (lf 108861583835156) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 3422740499) (lf 3506559) (lf 3422740499) (lf 3422740499)) (node (lf 133602945163411) (lf 94561490010136) (lf 133602945163411) (lf 133602945163411)) (node (lf 5973401625) (lf 14966669354) (lf 5973401625) (lf 5973401625)) (node (lf 8389615707) (lf 8560118002699601379364) (lf 8389615707) (lf 8389615707))) (node (node (lf 14698111115) (lf 981891931620196380) (lf 14698111115) (lf 14698111115)) (node (lf 3825639449) (lf 864776894657495068) (lf 3825639449) (lf 3825639449)) (node (lf 6778560549) (lf 122609640079442) (lf 6778560549) (lf 6778560549)) (node (lf 9445859000902036996286) (lf 129753781469226) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 10000343173) (lf 3506479) (lf 846777889579302968) (lf 10000343173)) (node (lf 6778363941) (lf 1080969474624847936) (lf 6778363941) (lf 6778363941)) (node (lf 1581121) (lf 1135012667535654964) (lf 1581121) (lf 1581121)) (node (lf 7449927727) (lf 6124985642184786214924) (lf 7449927727) (lf 7449927727))) (node (node (lf 86321394720901) (lf 3408225) (lf 86321394720901) (lf 86321394720901)) (node (lf 59926403915789) (lf 9150368766067990708240) (lf 59926403915789) (lf 59926403915789)) (node (lf 12322920480632667160590) (lf 105012756447244) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 16980582645) (lf 81369766592532) (lf 16980582645) (lf 16980582645))) (node (node (lf 29139004497941) (lf 878307490117713936) (lf 29139004497941) (lf 29139004497941)) (node (lf 64324987412501) (lf 100059182432280) (lf 64324987412501) (lf 64324987412501)) (node (lf 999919527894007962) (lf 14966898758) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 68727732019293) (lf 909817290588504100) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 85837127663781805736230924) (lf 981891932693938220) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 32439015923739) (lf 9150566931048665137180) (lf 32439015923739) (lf 32439015923739)) (node (lf 15638257831) (lf 81372987424776) (lf 15638257831) (lf 15638257831)) (node (lf 17249018049) (lf 12348588088) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 13355786375) (lf 3522875) (lf 115454627168324) (lf 13355786375)) (node (lf 1035927981531652258) (lf 1117010368419266646) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 614467) (lf 8855419040162426601526) (lf 614467) (lf 614467)) (node (lf 62129856913489) (lf 101164465455116) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 9731956875) (lf 3211631) (lf 9731956875) (lf 9731956875)) (node (lf 846771849111306380) (lf 7084387473004291375120) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 12470512451469747699730) (lf 122605479329812) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 16577880279) (lf 9002758795676143108132) (lf 16577880279) (lf 16577880279))) (node (node (lf 12282159239) (lf 10939170840) (lf 12282159239) (lf 12282159239)) (node (lf 30239992635415) (lf 927847081589604376) (lf 30239992635415) (lf 30239992635415)) (node (lf 1585337443484827680) (lf 16376127604) (lf 1585337443484827680) (lf 1585337443484827680)) (node (lf 141304224719037) (lf 11140726822) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 270351) (lf 1080971124630487086) (lf 270351) (lf 270351)) (node (lf 9224227824150620029082) (lf 7084369473998944649260) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 16712081641) (lf 8560027915313891016712) (lf 16712081641) (lf 16712081641)) (node (lf 3293453) (lf 127555966140476) (lf 3293453) (lf 3293453))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3522845) (lf 753744) (lf 77978150488493595035746308)) (node (lf 8191210140627507527822) (lf 136352529055796) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 33538661785629) (lf 8855419034664868462636) (lf 33538661785629) (lf 33538661785629)) (node (lf 68727060930605) (lf 108860778528776) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 2885804043) (lf 3195211) (lf 2885804043) (lf 2885804043)) (node (lf 32438747504683) (lf 1116971880478343184) (lf 32438747504683) (lf 32438747504683)) (node (lf 1900742) (lf 9150666042126304673878) (lf 1900742) (lf 1900742)) (node (lf 7986896947) (lf 9002749779680795328532) (lf 7986896947) (lf 7986896947))) (node (node (lf 79724190736521) (lf 3219847) (lf 79724190736521) (lf 79724190736521)) (node (lf 1071961176664260750) (lf 9298140877041540218896) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 48934106488855) (lf 12819152934) (lf 48934106488855) (lf 48934106488855)) (node (lf 141303956283577) (lf 6936777502612443775012) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 1946378251) (lf 138551552344088) (lf 1946378251) (lf 1946378251)) (node (lf 3825655861) (lf 7084324429206577840156) (lf 3825655861) (lf 3825655861)) (node (lf 1990819) (lf 122608834625604) (lf 1990819) (lf 1990819)) (node (lf 2105567) (lf 1044926379995136038) (lf 2105567) (lf 2105567)))) (node (node (node (lf 1089541) (lf 3457321) (lf 6936804531906789441586) (lf 1089541)) (node (lf 1335331) (lf 963877535123947578) (lf 1335331) (lf 1335331)) (node (lf 1135012671898730652) (lf 1080963973643681844) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 16980517101) (lf 8560117987306438590472) (lf 16980517101) (lf 16980517101))) (node (node (lf 80999653353768227677749252) (lf 3490135) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 8633859947400709554314) (lf 7895981161854204739600) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 8634058124478159274122) (lf 1004418174752014344) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 68727597867061) (lf 9932865556) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 12013707411) (lf 10939293748) (lf 12013707411) (lf 12013707411)) (node (lf 1089971177395601554) (lf 927836086473162776) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 1794139) (lf 122606955724842) (lf 1794139) (lf 1794139)) (node (lf 16980599027) (lf 846766895268331556) (lf 16980599027) (lf 16980599027))) (node (node (lf 15944730714125) (lf 1135014318951071772) (lf 15944730714125) (lf 15944730714125)) (node (lf 8120705081) (lf 1134992876326256668) (lf 8120705081) (lf 8120705081)) (node (lf 16443613413) (lf 129757338239064) (lf 16443613413) (lf 16443613413)) (node (lf 1056893) (lf 846770194608521258) (lf 1056893) (lf 1056893)))) (node (node (node (lf 11074183301) (lf 3326259) (lf 8560136028093227171896) (lf 11074183301)) (node (lf 125355869642914) (lf 1135012670153392192) (lf 125355869642914) (lf 125355869642914)) (node (lf 11806492703664705601568) (lf 1080981565829988404) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 16175194343) (lf 6789140486433576091660) (lf 16175194343) (lf 16175194343))) (node (node (lf 10537279629) (lf 3514795) (lf 10537279629) (lf 10537279629)) (node (lf 11068532865973856059404) (lf 864770297587728400) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 999912930287337614) (lf 1099000914021089292) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 2023543) (lf 81370035191828) (lf 2023543) (lf 2023543))) (node (node (lf 10182836929063844724740) (lf 981874338628845584) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 31339638464533) (lf 117653515960344) (lf 31339638464533) (lf 31339638464533)) (node (lf 8389369947) (lf 1826896) (lf 8389369947) (lf 8389369947)) (node (lf 68727329366077) (lf 90166128214052) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 88521223348365) (lf 1135001675037114412) (lf 88521223348365) (lf 88521223348365)) (node (lf 94905178124558541550665754) (lf 7084333445201925619756) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 16577781927) (lf 8707529810309797806088) (lf 16577781927) (lf 16577781927)) (node (lf 3187075) (lf 115461069619256) (lf 3187075) (lf 3187075)))) (node (node (node (lf 13355901063) (lf 3440961) (lf 1099008059235991620) (lf 13355901063)) (node (lf 3825524773) (lf 1117012567442522202) (lf 3825524773) (lf 3825524773)) (node (lf 1728707) (lf 8855301948771138011194) (lf 1728707) (lf 1728707)) (node (lf 13577312605488510992464) (lf 9395961868) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 11745222795) (lf 3441009) (lf 11745222795) (lf 11745222795)) (node (lf 8707709974640019669132) (lf 7600923328666862616592) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14430134419) (lf 1098983322371915796) (lf 14430134419) (lf 14430134419)) (node (lf 16577650871) (lf 765702101975515172) (lf 16577650871) (lf 16577650871))) (node (node (lf 13745439023113) (lf 107214597963800) (lf 13745439023113) (lf 13745439023113)) (node (lf 93696104730989123407757334) (lf 1135012667535654936) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 942183) (lf 1004406082942500914) (lf 942183) (lf 942183)) (node (lf 9445872513900345131196) (lf 127554489745446) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 188431) (lf 100066497314868) (lf 188431) (lf 188431)) (node (lf 35738222026805) (lf 7084387488397454164012) (lf 35738222026805) (lf 35738222026805)) (node (lf 7315742795) (lf 6567788562548890320904) (lf 7315742795) (lf 7315742795)) (node (lf 3440913) (lf 13556596804) (lf 3440913) (lf 3440913))))) (node (node (node (node (lf 1335429) (lf 3473695) (lf 14093582418) (lf 1335429)) (node (lf 4362346525) (lf 864791194952532022) (lf 4362346525) (lf 4362346525)) (node (lf 106115557187757) (lf 1080959575597154350) (lf 106115557187757) (lf 106115557187757)) (node (lf 13429734148749317144620) (lf 9127526408) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 10403029131) (lf 3457359) (lf 10403029131) (lf 10403029131)) (node (lf 58827831894059) (lf 702640710196887568) (lf 58827831894059) (lf 58827831894059)) (node (lf 1900680) (lf 9298276037806919712880) (lf 1900680) (lf 1900680)) (node (lf 16846332147) (lf 747678906567671828) (lf 16846332147) (lf 16846332147))) (node (node (lf 79724123619464) (lf 3441021) (lf 79724123619464) (lf 79724123619464)) (node (lf 32439284441139) (lf 783712100156669976) (lf 32439284441139) (lf 32439284441139)) (node (lf 12618104419557713690646) (lf 122606687125542) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 9445854497302812360888) (lf 801730899799851044) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 6107389979) (lf 89620667072540) (lf 6107389979) (lf 6107389979)) (node (lf 35737953558553) (lf 8855211860285916020764) (lf 35737953558553) (lf 35737953558553)) (node (lf 7852597349) (lf 129757338239044) (lf 7852597349) (lf 7852597349)) (node (lf 2056415) (lf 101166478721066) (lf 2056415) (lf 2056415)))) (node (node (node (lf 4630585349) (lf 3326251) (lf 846774592655032370) (lf 4630585349)) (node (lf 417827) (lf 1116999922454822970) (lf 417827) (lf 417827)) (node (lf 532543) (lf 1080966172666970164) (lf 532543) (lf 532543)) (node (lf 15906676909) (lf 846751502642413576) (lf 15906676909) (lf 15906676909))) (node (node (lf 9887652997285959254020) (lf 3391835) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 33538124898341) (lf 9297933711458680799248) (lf 33538124898341) (lf 33538124898341)) (node (lf 15839346828) (lf 860268902083624972) (lf 15839346828) (lf 15839346828)) (node (lf 13724936103172250681396) (lf 6936777493816350752788) (lf 13724936103172250681396) (lf 13724936103172250681396))) (node (node (lf 12013756563) (lf 89619861536784) (lf 12013756563) (lf 12013756563)) (node (lf 31339638579237) (lf 1116987273641295896) (lf 31339638579237) (lf 31339638579237)) (node (lf 51133398212635) (lf 12819251250) (lf 51133398212635) (lf 51133398212635)) (node (lf 16846315739) (lf 8707709969688055742500) (lf 16846315739) (lf 16846315739))) (node (node (lf 51129237020685) (lf 819749701120606252) (lf 51129237020685) (lf 51129237020685)) (node (lf 136902151184567) (lf 9297996768450533867548) (lf 136902151184567) (lf 136902151184567)) (node (lf 7449944167) (lf 6051162634893771505672) (lf 7449944167) (lf 7449944167)) (node (lf 8658034753) (lf 103366038880306) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 4764803079) (lf 3424567) (lf 1062950674377605176) (lf 4764803079)) (node (lf 3691372583) (lf 1080977171206242382) (lf 3691372583) (lf 3691372583)) (node (lf 141300197728417) (lf 1117012562409111604) (lf 141300197728417) (lf 141300197728417)) (node (lf 16040943791) (lf 8560027917512914272268) (lf 16040943791) (lf 16040943791))) (node (node (lf 11611119757) (lf 3260771) (lf 11611119757) (lf 11611119757)) (node (lf 130303739125925) (lf 1080943082922737680) (lf 130303739125925) (lf 130303739125925)) (node (lf 7583965263) (lf 12819005460) (lf 7583965263) (lf 7583965263)) (node (lf 8121147447) (lf 6567788577942053109796) (lf 8121147447) (lf 8121147447))) (node (node (lf 10537312389) (lf 1080943082922860560) (lf 10537312389) (lf 10537312389)) (node (lf 64325524299813) (lf 138546787024920) (lf 64325524299813) (lf 64325524299813)) (node (lf 1567320846287716380) (lf 1826904) (lf 1567320846287716380) (lf 1567320846287716380)) (node (lf 114852675792889672658419772) (lf 8707908128071660404772) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 6936696433977169445004) (lf 837765199141748782) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 138001394393267) (lf 837764092583641132) (lf 138001394393267) (lf 138001394393267)) (node (lf 8121098345) (lf 90169080578056) (lf 8121098345) (lf 8121098345)) (node (lf 3293443) (lf 129754720993336) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1677795335) (lf 3547567) (lf 1677795335) (lf 1677795335)) (node (lf 7046897703) (lf 1135043453861691459) (lf 7046897703) (lf 7046897703)) (node (lf 1459221259480481796) (lf 8855365002464456196160) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 132507192107241) (lf 134149814779916) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 13892968591) (lf 3539313) (lf 13892968591) (lf 13892968591)) (node (lf 61026049810471) (lf 9150449830861283524624) (lf 61026049810471) (lf 61026049810471)) (node (lf 8929206034056095482002) (lf 14966620196) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 66528305946681) (lf 103365099356196) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 48932092846101) (lf 113260637044760) (lf 48932092846101) (lf 48932092846101)) (node (lf 101717107859607) (lf 1135020364117164056) (lf 101717107859607) (lf 101717107859607)) (node (lf 1925349) (lf 1004418177570586674) (lf 1925349) (lf 1925349)) (node (lf 1153060609204256956) (lf 9002812839971183280166) (lf 1153060609204256956) (lf 1153060609204256956))) (node (node (lf 1319063) (lf 107215269134388) (lf 1319063) (lf 1319063)) (node (lf 33539064504365) (lf 8855301941074556616748) (lf 33539064504365) (lf 33539064504365)) (node (lf 16040960235) (lf 747672310840082440) (lf 16040960235) (lf 16040960235)) (node (lf 3277077) (lf 15570108484) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 1335431) (lf 3227941) (lf 15838576728) (lf 1335431)) (node (lf 270361) (lf 1080963977066709046) (lf 270361) (lf 270361)) (node (lf 139100906021037) (lf 8855364992568851546158) (lf 139100906021037) (lf 139100906021037)) (node (lf 139104396091627) (lf 134149546344456) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 11476885643) (lf 3211601) (lf 11476885643) (lf 11476885643)) (node (lf 96218878664843) (lf 7895909104260166680592) (lf 96218878664843) (lf 96218878664843)) (node (lf 12175328513094792527882) (lf 1004393985495842824) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16577880243) (lf 97866467393556) (lf 16577880243) (lf 16577880243))) (node (node (lf 1204243) (lf 3383707) (lf 1204243) (lf 1204243)) (node (lf 92487031319405306755432466) (lf 1080949679992307736) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 1108007568553951382) (lf 122606687322150) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 1153058410180968632) (lf 6936804524210208047140) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 14698127515) (lf 864780749122306076) (lf 14698127515) (lf 14698127515)) (node (lf 66524279136281) (lf 7895990175650529263644) (lf 66524279136281) (lf 66524279136281)) (node (lf 7315693637) (lf 122608834805830) (lf 7315693637) (lf 7315693637)) (node (lf 2023615) (lf 115460130095146) (lf 2023615) (lf 2023615)))) (node (node (node (lf 2483200005) (lf 3359023) (lf 1098976173398556722) (lf 2483200005)) (node (lf 1466531) (lf 963875884313002048) (lf 1466531) (lf 1466531)) (node (lf 1581247) (lf 963875879145439284) (lf 1581247) (lf 1581247)) (node (lf 7584211051) (lf 1062924286098604040) (lf 7584211051) (lf 7584211051))) (node (node (lf 9731940491) (lf 3244381) (lf 9731940491) (lf 9731940491)) (node (lf 59927477723179) (lf 7600842263873569800208) (lf 59927477723179) (lf 59927477723179)) (node (lf 1695823) (lf 860285394758287372) (lf 1695823) (lf 1695823)) (node (lf 139104933028083) (lf 6936804515414115024916) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 15944596496403) (lf 89619861766160) (lf 15944596496403) (lf 15944596496403)) (node (lf 33538661834773) (lf 963865983540641816) (lf 33538661834773) (lf 33538661834773)) (node (lf 12765696388745191309338) (lf 12819333180) (lf 12765696388745191309338) (lf 12765696388745191309338)) (node (lf 16846119099) (lf 90166128050212) (lf 16846119099) (lf 16846119099))) (node (node (lf 85837127537679366701088780) (lf 927836092177694764) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 136352328261814) (lf 9298023790048298139676) (lf 136352328261814) (lf 136352328261814)) (node (lf 6912794663) (lf 630578719186059272) (lf 6912794663) (lf 6912794663)) (node (lf 17249050873) (lf 11946131506) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 79187223900077411688054791) (lf 3359035) (lf 909830484728037436) (lf 79187223900077411688054791)) (node (lf 88859811120685952352403462) (lf 981902379597906006) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1153027620231151776) (lf 8855301946572114755638) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 8855513644349823500462) (lf 93467883945996) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 5301739535) (lf 3178861) (lf 5301739535) (lf 5301739535)) (node (lf 103915460010125) (lf 8043600150440423374864) (lf 103915460010125) (lf 103915460010125)) (node (lf 1513271052884099088) (lf 860288693830090772) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 16712130803) (lf 747687704002871332) (lf 16712130803) (lf 16712130803))) (node (node (lf 5838675991) (lf 94568939094040) (lf 5838675991) (lf 5838675991)) (node (lf 93091568025198314593337364) (lf 1116992771199516696) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 6241853521) (lf 15570821224) (lf 6241853521) (lf 6241853521)) (node (lf 139105067245805) (lf 97867675353126) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 846763051944411276) (lf 963865988708352046) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 138001260109995) (lf 981879282806980652) (lf 138001260109995) (lf 138001260109995)) (node (lf 16712016103) (lf 738665110243147784) (lf 16712016103) (lf 16712016103)) (node (lf 3211529) (lf 111063291478076) (lf 3211529) (lf 3211529)))) (node (node (node (lf 9731907719) (lf 3260741) (lf 9731907719) (lf 9731907719)) (node (lf 7046733833) (lf 79168327057424) (lf 7046733833) (lf 7046733833)) (node (lf 12027736550504384708614) (lf 9298140903429819285568) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 132507124990184) (lf 6125057704176870785044) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 44531361898509) (lf 3252619) (lf 44531361898509) (lf 44531361898509)) (node (lf 11142328850567594852366) (lf 9150512881256066826256) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 16376283284) (lf 1004411579561197604) (lf 16376283284) (lf 16376283284)) (node (lf 113643749955258445950812216) (lf 11006509092) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 84626873552489231146975240) (lf 119857706909720) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 135801968418983) (lf 1135026961187029016) (lf 135801968418983) (lf 135801968418983)) (node (lf 1925351) (lf 1098983324385181746) (lf 1925351) (lf 1925351)) (node (lf 1007735) (lf 8560118003799113007142) (lf 1007735) (lf 1007735))) (node (node (lf 1269911) (lf 117660831105076) (lf 1269911) (lf 1269911)) (node (lf 68723570860077) (lf 8043708252224643252268) (lf 68723570860077) (lf 68723570860077)) (node (lf 16040943819) (lf 9002758780282980319240) (lf 16040943819) (lf 16040943819)) (node (lf 3408153) (lf 13288276038) (lf 3408153) (lf 3408153)))))) (node (node (node (node (node (lf 90119) (lf 3391773) (lf 134153975529546) (lf 90119)) (node (lf 1826967) (lf 131948912074804) (lf 1826967) (lf 1826967)) (node (lf 35738221912093) (lf 8855401020266358947884) (lf 35738221912093) (lf 35738221912093)) (node (lf 1941613) (lf 101164197019656) (lf 1941613) (lf 1941613))) (node (node (lf 1812045835) (lf 3227975) (lf 1812045835) (lf 1812045835)) (node (lf 1333122668064718856) (lf 963849490866044944) (lf 1333122668064718856) (lf 1333122668064718856)) (node (lf 14430036103) (lf 9150548944137946316878) (lf 14430036103) (lf 14430036103)) (node (lf 7986913395) (lf 738671708655091732) (lf 7986913395) (lf 7986913395))) (node (node (lf 10035389081661512728588) (lf 3506553) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 131403384938639) (lf 9298122862643030704144) (lf 131403384938639) (lf 131403384938639)) (node (lf 65426915254355) (lf 122606553104420) (lf 65426915254355) (lf 65426915254355)) (node (lf 136905775554745) (lf 129753378816036) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 84628054252200188107194376) (lf 136350381572120) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 9076653868811560468630) (lf 774704901304713244) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1925315) (lf 122608163717180) (lf 1925315) (lf 1925315)) (node (lf 2105595) (lf 8560136018197622521894) (lf 2105595) (lf 2105595)))) (node (node (node (lf 1335443) (lf 3375401) (lf 129757942218856) (lf 1335443)) (node (lf 12953329821) (lf 878307492936286266) (lf 12953329821) (lf 12953329821)) (node (lf 139100905906333) (lf 9298276001523035996206) (lf 139100905906333) (lf 139100905906333)) (node (lf 139104396091621) (lf 828737102790721544) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 15944059559947) (lf 3277139) (lf 15944059559947) (lf 15944059559947)) (node (lf 129205167055019) (lf 774698304234946576) (lf 129205167055019) (lf 129205167055019)) (node (lf 15772377291) (lf 860288693024784392) (lf 15772377291) (lf 15772377291)) (node (lf 2007157) (lf 111060607123476) (lf 2007157) (lf 2007157))) (node (node (lf 5570453523) (lf 3539327) (lf 5570453523) (lf 5570453523)) (node (lf 133603213598867) (lf 819749693805658136) (lf 133603213598867) (lf 133603213598867)) (node (lf 66526426882073) (lf 860285396771553322) (lf 66526426882073) (lf 66526426882073)) (node (lf 8389615675) (lf 8707691955289546227748) (lf 8389615675) (lf 8389615675))) (node (node (lf 14698373275) (lf 1080953531236483100) (lf 14698373275) (lf 14698373275)) (node (lf 8120639541) (lf 981870486713958428) (lf 8120639541) (lf 8120639541)) (node (lf 15906709733) (lf 122609640112210) (lf 15906709733) (lf 15906709733)) (node (lf 2105473) (lf 134151828045866) (lf 2105473) (lf 2105473)))) (node (node (node (lf 11074084997) (lf 3522863) (lf 7453331383668640809016) (lf 11074084997)) (node (lf 3557072901) (lf 1080971125838446656) (lf 3557072901) (lf 3557072901)) (node (lf 11806208975238779568160) (lf 1080977167783411764) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 7449731119) (lf 81373255860236) (lf 7449731119) (lf 7449731119))) (node (node (lf 95117487743109) (lf 3440993) (lf 95117487743109) (lf 95117487743109)) (node (lf 59927477723149) (lf 9297942718657935556624) (lf 59927477723149) (lf 59927477723149)) (node (lf 131405532717255) (lf 122604942491660) (lf 131405532717255) (lf 131405532717255)) (node (lf 16712114405) (lf 909808494495481876) (lf 16712114405) (lf 16712114405))) (node (node (lf 29139004465157) (lf 927831143100301328) (lf 29139004465157) (lf 29139004465157)) (node (lf 33538930286629) (lf 102258474123288) (lf 33538930286629) (lf 33538930286629)) (node (lf 1126021967331868826) (lf 13557555274) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 70926889558125) (lf 1062939679261327396) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 86322065875085) (lf 1080958479508570156) (lf 86322065875085) (lf 86322065875085)) (node (lf 67623924949035) (lf 9298239962830412316700) (lf 67623924949035) (lf 67623924949035)) (node (lf 16040911047) (lf 6567707497755597504520) (lf 16040911047) (lf 16040911047)) (node (lf 17248952513) (lf 108863999754296) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 11208351879) (lf 3350935) (lf 6174736452) (lf 11208351879)) (node (lf 1035923583015338118) (lf 1135024764781297750) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 680003) (lf 9150666024534118629430) (lf 680003) (lf 680003)) (node (lf 62129722695761) (lf 103363488743436) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 9731956871) (lf 3285391) (lf 9731956871) (lf 9731956871)) (node (lf 1062952877763674276) (lf 7896044212248988041232) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 12470512453668770955282) (lf 1044940126843371540) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 16577880247) (lf 93469494558756) (lf 16577880247) (lf 16577880247))) (node (node (lf 14429642887) (lf 4496719896) (lf 14429642887) (lf 14429642887)) (node (lf 65424633258023) (lf 981890277923356696) (lf 65424633258023) (lf 65424633258023)) (node (lf 876645) (lf 16376389748) (lf 876645) (lf 876645)) (node (lf 141304224653501) (lf 115459861659686) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 516129) (lf 1116988376039227438) (lf 516129) (lf 516129)) (node (lf 9224227824150619963546) (lf 7896026213243641315372) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1117024664621465828) (lf 8707601867903835865096) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3326221) (lf 129754989428796) (lf 3326221) (lf 3326221))))) (node (node (node (node (lf 1106053) (lf 3359007) (lf 15570108496) (lf 1106053)) (node (lf 1318945) (lf 138549404860468) (lf 1318945) (lf 1318945)) (node (lf 68723570810925) (lf 9298140892434703007788) (lf 68723570810925) (lf 68723570810925)) (node (lf 68726792429613) (lf 111059801817096) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 2885902347) (lf 3244363) (lf 2885902347) (lf 2885902347)) (node (lf 25841543503883) (lf 1134986279256260624) (lf 25841543503883) (lf 25841543503883)) (node (lf 1622152) (lf 9298239994716249522262) (lf 1622152) (lf 1622152)) (node (lf 8255332435) (lf 91269397528596) (lf 8255332435) (lf 8255332435))) (node (node (lf 88520417976457) (lf 3375485) (lf 88520417976457) (lf 88520417976457)) (node (lf 1071961176664227982) (lf 9150666003643397701648) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 12618104419557713788998) (lf 14966636582) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 136905641238713) (lf 801730898189238308) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 3959660571) (lf 774708756574732316) (lf 3959660571) (lf 3959660571)) (node (lf 31339772813337) (lf 7600833263271384809500) (lf 31339772813337) (lf 31339772813337)) (node (lf 8929278100447367282850) (lf 122609640030276) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 2105535) (lf 8707908129171172032550) (lf 2105535) (lf 2105535)))) (node (node (node (lf 872488965) (lf 3162411) (lf 8707691962986127622194) (lf 872488965)) (node (lf 303139) (lf 981886984287633466) (lf 303139) (lf 303139)) (node (lf 9298023808194401632412) (lf 1116992771199516724) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 139104396091565) (lf 8707691939896383438856) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 9887580933094851559428) (lf 3211609) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 8633913990596238000266) (lf 8043555114444149587984) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 15906463885) (lf 122604674023432) (lf 15906463885) (lf 15906463885)) (node (lf 66528306044981) (lf 127553281785876) (lf 66528306044981) (lf 66528306044981))) (node (node (lf 14161191059) (lf 102265520676922) (lf 14161191059) (lf 14161191059)) (node (lf 1089973376418857106) (lf 963864884028997656) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 51133398278219) (lf 122606955757610) (lf 51133398278219) (lf 51133398278219)) (node (lf 16980599019) (lf 846766895805202468) (lf 16980599019) (lf 16980599019))) (node (node (lf 51129237069837) (lf 783720904101576748) (lf 51129237069837) (lf 51129237069837)) (node (lf 66524816023577) (lf 8855256896282189807644) (lf 66524816023577) (lf 66524816023577)) (node (lf 15906676901) (lf 129757338239068) (lf 15906676901) (lf 15906676901)) (node (lf 8658067521) (lf 1062942977796210730) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 1006706695) (lf 3424565) (lf 8707709980683172020280) (lf 1006706695)) (node (lf 125355399856260) (lf 1135014321366990912) (lf 125355399856260) (lf 125355399856260)) (node (lf 11806492703664705568800) (lf 1117010363385823284) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 16175194319) (lf 738667309266403340) (lf 16175194319) (lf 16175194319))) (node (node (lf 11611021453) (lf 3539297) (lf 11611021453) (lf 11611021453)) (node (lf 11068532865973856010252) (lf 927820693310439440) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 1071978770998050958) (lf 1004392886789505044) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 8121147507) (lf 9003056024455457079316) (lf 8121147507) (lf 8121147507))) (node (node (lf 10182836931262867980292) (lf 981863889644314640) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 64325255864357) (lf 119852807651352) (lf 64325255864357) (lf 64325255864357)) (node (lf 6241869853) (lf 14094426194) (lf 6241869853) (lf 6241869853)) (node (lf 68727329235005) (lf 1062939679261392932) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 103914654638229) (lf 1135014320024813612) (lf 103914654638229) (lf 103914654638229)) (node (lf 94905178124558541550600218) (lf 8855220876281263800364) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 15503777959) (lf 9002677715489687502856) (lf 15503777959) (lf 15503777959)) (node (lf 3219847) (lf 12348751928) (lf 3219847) (lf 3219847)))) (node (node (node (lf 13356032135) (lf 3473729) (lf 111056849141834) (lf 13356032135)) (node (lf 2617548809) (lf 1135026963804553306) (lf 2617548809) (lf 2617548809)) (node (lf 178127595151426) (lf 9298023806540972556346) (lf 178127595151426) (lf 178127595151426)) (node (lf 13577380161132323242064) (lf 9395994636) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 13892706443) (lf 3457393) (lf 13892706443) (lf 13892706443)) (node (lf 1062952877763625100) (lf 7896071233846752313360) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 16309248211) (lf 1004393987374891044) (lf 16309248211) (lf 16309248211)) (node (lf 2039929) (lf 765702102512386084) (lf 2039929) (lf 2039929))) (node (node (lf 48929945346069) (lf 107214866432024) (lf 48929945346069) (lf 48929945346069)) (node (lf 101717107957927) (lf 963883575726948376) (lf 101717107957927) (lf 101717107957927)) (node (lf 942187) (lf 105015306387506) (lf 942187) (lf 942187)) (node (lf 1153060609606975676) (lf 129753513033766) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 516111) (lf 102265520603188) (lf 516111) (lf 516111)) (node (lf 35738222026797) (lf 8855274919476792344620) (lf 35738222026797) (lf 35738222026797)) (node (lf 7315742763) (lf 6789149491433807593480) (lf 7315742763) (lf 7315742763)) (node (lf 3457297) (lf 655428) (lf 3457297) (lf 3457297))))) (node (node (node (node (lf 1597573) (lf 3490079) (lf 127557442535506) (lf 1597573)) (node (lf 270365) (lf 878307492667850806) (lf 270365) (lf 270365)) (node (lf 106115557187741) (lf 1116988373152989230) (lf 106115557187741) (lf 106115557187741)) (node (lf 13429788193594314407980) (lf 9127559176) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 11476770955) (lf 3490127) (lf 11476770955) (lf 11476770955)) (node (lf 90068884478223274941366282) (lf 6862891436130552741904) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1663051) (lf 1004384089891045384) (lf 1663051) (lf 1663051)) (node (lf 16443662547) (lf 747678907909849108) (lf 16443662547) (lf 16443662547))) (node (node (lf 87970662170764) (lf 3506557) (lf 87970662170764) (lf 87970662170764)) (node (lf 32439150206995) (lf 85765396856856) (lf 32439150206995) (lf 32439150206995)) (node (lf 118211661586583) (lf 1004411579695415334) (lf 118211661586583) (lf 118211661586583)) (node (lf 1153058410315284664) (lf 8560090981101837107236) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 10537361555) (lf 107212853116956) (lf 10537361555) (lf 10537361555)) (node (lf 66524816023607) (lf 9150359765465805717532) (lf 66524816023607) (lf 66524816023607)) (node (lf 7047258181) (lf 134153237332036) (lf 7047258181) (lf 7047258181)) (node (lf 2056383) (lf 103365502009386) (lf 2056383) (lf 2056383)))) (node (node (node (lf 1409392645) (lf 3391789) (lf 9002857882564526833714) (lf 1409392645)) (node (lf 1351843) (lf 1135009371618508858) (lf 1351843) (lf 1351843)) (node (lf 516155) (lf 1116994970222805044) (lf 516155) (lf 516155)) (node (lf 16980484269) (lf 846751502910849032) (lf 16980484269) (lf 16980484269))) (node (node (lf 9887652997286160605188) (lf 3473755) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 24741897609229) (lf 783705503489703952) (lf 24741897609229) (lf 24741897609229)) (node (lf 15839346828) (lf 860280996711710732) (lf 15839346828) (lf 15839346828)) (node (lf 13724918087124272316468) (lf 801722102901522452) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 14161240211) (lf 734172510832263184) (lf 14161240211) (lf 14161240211)) (node (lf 31339638579221) (lf 1135001672419213336) (lf 31339638579221) (lf 31339638579221)) (node (lf 12765696388745191374922) (lf 14966734898) (lf 12765696388745191374922) (lf 12765696388745191374922)) (node (lf 16846315707) (lf 9002857874867945439268) (lf 16846315707) (lf 16846315707))) (node (node (lf 51131384569877) (lf 837764099630121004) (lf 51131384569877) (lf 51131384569877)) (node (lf 12886417590) (lf 7600923335263932383260) (lf 12886417590) (lf 12886417590)) (node (lf 7047274567) (lf 6124949611188743929864) (lf 7047274567) (lf 7047274567)) (node (lf 1056881) (lf 11945934898) (lf 1056881) (lf 1056881)))) (node (node (node (lf 2617434119) (lf 3473719) (lf 1098979471933538360) (lf 2617434119)) (node (lf 3154436103) (lf 1117005968225271886) (lf 3154436103) (lf 3154436103)) (node (lf 869299194305118368) (lf 1117024657037197364) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 16040911055) (lf 6272640659568023879692) (lf 16040911055) (lf 16040911055))) (node (node (lf 6346382602072256233604) (lf 3309923) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 103915460059277) (lf 1116971880478572560) (lf 103915460059277) (lf 103915460059277)) (node (lf 5436465169) (lf 14966489108) (lf 5436465169) (lf 5436465169)) (node (lf 7986896983) (lf 6789149506826970382372) (lf 7986896983) (lf 7986896983))) (node (node (lf 85771907383428) (lf 1116982327450206224) (lf 85771907383428) (lf 85771907383428)) (node (lf 64325524299797) (lf 864791188308672536) (lf 64325524299797) (lf 64325524299797)) (node (lf 1827035) (lf 1564764) (lf 1827035) (lf 1827035)) (node (lf 114852675792889672658288700) (lf 9003056033251550101540) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 720662262378037388) (lf 864786796906020910) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 103916399583387) (lf 864785690750517292) (lf 103916399583387) (lf 103916399583387)) (node (lf 13282196226605860044900) (lf 6567779555349635563528) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3318163) (lf 134152767569976) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1677795333) (lf 3178821) (lf 1677795333) (lf 1677795333)) (node (lf 7046750217) (lf 702640708586242064) (lf 7046750217) (lf 7046750217)) (node (lf 1459221259480481796) (lf 9298086860234290741312) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 141303419347177) (lf 8707691942095406694412) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 7600842263877932630150) (lf 3178869) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 61026049777679) (lf 9298023783451228373008) (lf 61026049777679) (lf 61026049777679)) (node (lf 16443400341) (lf 1004400584444756004) (lf 16443400341) (lf 16443400341)) (node (lf 66527500640313) (lf 11006410788) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 48930482233353) (lf 113262784528408) (lf 48930482233353) (lf 48930482233353)) (node (lf 135802102669479) (lf 1080981565829988376) (lf 135802102669479) (lf 135802102669479)) (node (lf 1990885) (lf 122607492595762) (lf 1990885) (lf 1990885)) (node (lf 1056891) (lf 6936804525309719674918) (lf 1056891) (lf 1056891))) (node (node (lf 1319055) (lf 113260637044788) (lf 1319055) (lf 1319055)) (node (lf 33539064504349) (lf 9150449846254446313516) (lf 33539064504349) (lf 33539064504349)) (node (lf 16846266603) (lf 747672311108517896) (lf 16846266603) (lf 16846266603)) (node (lf 3293461) (lf 15838576708) (lf 3293461) (lf 3293461))))) (node (node (node (node (lf 1597575) (lf 3260709) (lf 16375513176) (lf 1597575)) (node (lf 4362346513) (lf 1080971125167358006) (lf 4362346513) (lf 4362346513)) (node (lf 139100906021021) (lf 9150548926545760272430) (lf 139100906021021) (lf 139100906021021)) (node (lf 16175177963) (lf 6789203534629336137736) (lf 16175177963) (lf 16175177963))) (node (node (lf 13624369291) (lf 3244369) (lf 13624369291) (lf 13624369291)) (node (lf 129204361732267) (lf 8043483056850111528976) (lf 129204361732267) (lf 129204361732267)) (node (lf 12175328519691862294538) (lf 9127321608) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 16846315731) (lf 101165002326036) (lf 16846315731) (lf 16846315731))) (node (node (lf 1543675923) (lf 3408255) (lf 1543675923) (lf 1543675923)) (node (lf 92487031319406406267060242) (lf 1116978477548142616) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 1108007568553853078) (lf 1062972118746890278) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 2056315) (lf 828752496758816804) (lf 2056315) (lf 2056315))) (node (node (lf 12550627475) (lf 878307490923020316) (lf 12550627475) (lf 12550627475)) (node (lf 4362543157) (lf 8855220867485170778140) (lf 4362543157) (lf 4362543157)) (node (lf 7315693605) (lf 1062972120894373958) (lf 7315693605) (lf 7315693605)) (node (lf 1958111) (lf 11409227818) (lf 1958111) (lf 1958111)))) (node (node (node (lf 4630683653) (lf 3408175) (lf 945853784188928050) (lf 4630683653)) (node (lf 1351717) (lf 963877535526600768) (lf 1351717) (lf 1351717)) (node (lf 1564859) (lf 981890277923356724) (lf 1564859) (lf 1564859)) (node (lf 7584211047) (lf 1044909887320719368) (lf 7584211047) (lf 7584211047))) (node (node (lf 95118293049483) (lf 3277149) (lf 95118293049483) (lf 95118293049483)) (node (lf 59926403964941) (lf 7895990169053459496976) (lf 59926403964941) (lf 59926403964941)) (node (lf 44535523139655) (lf 1004400582834143244) (lf 44535523139655) (lf 44535523139655)) (node (lf 16712114419) (lf 9002839851673342902292) (lf 16712114419) (lf 16712114419))) (node (node (lf 29138736029715) (lf 819744752043212816) (lf 29138736029715) (lf 29138736029715)) (node (lf 64325524299827) (lf 1080959575597105176) (lf 64325524299827) (lf 64325524299827)) (node (lf 138003407855819) (lf 14966816828) (lf 138003407855819) (lf 138003407855819)) (node (lf 9298289549712696230074) (lf 1044925280483311652) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 85837127663781805736280084) (lf 963864889196724268) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 16644571321) (lf 8855364982673246896156) (lf 16644571321) (lf 16644571321)) (node (lf 16040927463) (lf 8707493781512778776584) (lf 16040927463) (lf 16040927463)) (node (lf 17249050865) (lf 127555295051826) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 9597689991) (lf 3391803) (lf 945859281747066940) (lf 9597689991)) (node (lf 100617059360903) (lf 1080981569252753494) (lf 100617059360903) (lf 100617059360903)) (node (lf 1153027620231119008) (lf 9150449851752004452406) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 1974385) (lf 6789167508031340363788) (lf 1974385) (lf 1974385))) (node (node (lf 5301723147) (lf 3244397) (lf 5301723147) (lf 5301723147)) (node (lf 130304812884133) (lf 8855256889685120040976) (lf 130304812884133) (lf 130304812884133)) (node (lf 1728595) (lf 860290892853379092) (lf 1728595) (lf 1728595)) (node (lf 16712130791) (lf 747687704271306788) (lf 16712130791) (lf 16712130791))) (node (node (lf 5838921751) (lf 107213926793240) (lf 5838921751) (lf 5838921751)) (node (lf 93091568025198314593222676) (lf 1135007169977434136) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 1585337443753328720) (lf 15571083368) (lf 1585337443753328720) (lf 1585337443753328720)) (node (lf 139105067245757) (lf 101166210285606) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 846764701413179532) (lf 963877534318641198) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 138001260109979) (lf 1080958476085526572) (lf 138001260109979) (lf 138001260109979)) (node (lf 136905372803301) (lf 738665111048454152) (lf 136905372803301) (lf 136905372803301)) (node (lf 3326217) (lf 12617121852) (lf 3326217) (lf 3326217)))) (node (node (node (lf 9731907717) (lf 3293509) (lf 9731907717) (lf 9731907717)) (node (lf 7046897673) (lf 819734300642705424) (lf 7046897673) (lf 7046897673)) (node (lf 14430101703) (lf 9150666030031676768320) (lf 14430101703) (lf 14430101703)) (node (lf 140753663541484) (lf 90169885884436) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 44531361898505) (lf 3375481) (lf 44531361898505) (lf 44531361898505)) (node (lf 11142328850567594819598) (lf 9298086833846011674640) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 16376283284) (lf 1004413778584485924) (lf 16376283284) (lf 16376283284)) (node (lf 113643491687329514818043960) (lf 115459727441956) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 84628054144109948558278664) (lf 119859854393368) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 7010591510958326464662) (lf 1117024657037197336) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1990887) (lf 105015709204536) (lf 1990887) (lf 1990887)) (node (lf 1007727) (lf 8707691956389057855526) (lf 1007727) (lf 1007727))) (node (node (lf 1269903) (lf 119857706909748) (lf 1269903) (lf 1269903)) (node (lf 68723570860061) (lf 8855364991469339918380) (lf 68723570860061) (lf 68723570860061)) (node (lf 16040943787) (lf 93467615510536) (lf 16040943787) (lf 16040943787)) (node (lf 3424537) (lf 13288308806) (lf 3424537) (lf 3424537)))))))
set_option maxRecDepth 524288 in
private def p35862 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x18c8e5c045010111d6230803f027a11d418d91c9823621da8e3c7890f221daa8e2c461007e05348ba8474a38700ac11280e50332083205fc047046e018c6e1802b044a066405f81d4a383156437484850a3d46fe3df90fd2362163a8dec7bb0ac2441c84351bb88d618142c751b980960b8484e43e5887e0f926e1c04700c6020241ac867106936de6f88dc3036636da8dbc017003e02028dac01b010146ce0318268a36317342e487a4a35f0a6c1f1431b846a0c6a8d6c2c71c9546ae39983e4a1fb1efc87e51a98f82116a803c095005606a4236846b0e62150a800d001200e12fc80951a78472171413251a581b610e432187b709b6443c852c671107b429441e51a381b60bfa8d0c225083e46721f3c43f07cd467e21f873307cd46760cd81daa337181405082aea3331ea43568756a32f08940658116861f110c1875195887a089c22b4251846e16c412851938616464632c86550b1d463e1198089053145e68bc81108f9b0afc3e64c5f963e2a340558b34872f317c1cb918f18520ebc617518f872a0e74621439798be2d4c5a28397169146360268156a3171e443c3871aa3131eac3ab51879ec609dc7fa4473807611ca8c2c43f0d2a1a641f151838466024414c5179846e0b748bc47cd8b3a17bc2308233011200ec3e65181918221fa8bfc5b10d9545f646087f6a2f7012c1255179809609428bbc5ad0ed21b2a8bac8810ff3219c3fc508d8b9e42328b9c7c10ee145c6321843b01b60bf28b7c911122623aa8b6c0e9022d45ae21291698f824252226c7ad086a088c204844ca2cf190c306866ea2cb1ebc22551638f6e136c2b15161845242528afc46108e7167423950e38112438a42dc59b10b5457689587bd0f49456e234855b0ab212228acc7090e221e928abc1730299455604882968237242c4244115823607dc08a5153846e0134127506d81d6044a7a1cf430b46167c8364f439e82166c7a151519dee09bc7b1514f827213d21b5c43906d5453601a847300f61f763ee8878a29716ac84e5103886a440a8a4c03508e5451e234806901ea12228a2c36f2119450e0159097064a0e0a8a0c04b213944fe434913d923a20f289dc1f90412044a89cc173226f39fc1378e8ea26b2314899c913100d44c629490baa25f1edc32084c30ce244b68528892a2571cbc396858ea25308a40748118a24f3bf4892cf6504de3842891c5fd0cb9448611c8266a11b08e4846511f887a1f141da845ea23b10f422f511b8b521c3c2f3511983d6041a88bc7310ee14456114811aa227064429e51118c8619c2887c64304aa0bfa267c55b01ea133a886c73509de151a885c223220644262b1910790e2232e46688caa20b08a408c51038446113a880c72b032a0f3287fc43f0e7643f632587a4a1f7155c21f873d0f4943e6127804d0a0143de2ee8712a1eb1b143b750f38d4604e419641df81d208a408841dd83ba07cc0ef50dd8ae2437430c50f1868a04840a750ef8b7a016c23e47dd921a1f72876c6510cfd43ae1aa82c304911c7603784928e331c743c48718a1d3237c40e50e7915224743fd50e58e961862871c02f020602c2870c88310ed11be230846ea1bf15c486ec8dd1216234286dc22f00720b1412450d98bda185223bc46108ed435e2f782bf0c29435606b81c7039a0832869c4730c32434643d88df91fa237a417c1d1021e035a3e9c7d311f21ae23e6c299105e1f3443b8476a19f1bb40b483829117222c4858876a19b168401f8476a1971bb40b4851ca193085c0f88561101e247446150c78212244448987ea8feb239c3fa47e1816a222c48587e0a18b1c1438587a4a187057436981850e02430640188cd120d42fe327867ea17b194418750bb8872056c36a836d0e02214448e88fea1731cc42a350b78b56093230dc09701ad185e2e2837500d609a22b3c61b0ace185a85ad0b102ad19f633e878b0d0542ce2f68618a157163c32e86950f4900160028003215542c60958129041942be11b824aa15b212448588f6899f196c267477588860c323b9c7730f0e1dd283ec23d20f942ae345831aa153156c26750a78f0a19c448d90a5923a23a2851c90b1115220e3e68882a143242c4174885910a2232727c5ef1c9d216e3a686188fb31f6442d4c838a5e141464148a78fa6229a84fc5b708f5236e1b082688f9f1f3c46d48858f9e2212727c8dd0c311f5e3eb8832912300bc727430988860c223ebc7d7112120964858824906323f4418509d846e0942085c10b213723243f7c8f10fdd42660b181670055425e0b281610055425621e845ca1271cc40ce8546a123036c084508f8cfe169c340508d80de09a2845c5570942133a844c417044e11720f7c1ef03d61c9c1e7875910ba24744875087886a1132842c12d0659317e8428c5f07520e445ab4c5fa10a317c1c78b6aa10b0e8c1c583a116b9420e72e82c51f4942067258f07057e3b9a83fc23906020aa283ec12d0d320cb283cc1f503fa076a794c19b033241e278ec1f703fe076a199c3331e3a41f479b8335206d0cce794834b06660d1c78d5077a0ee0d2c1a38f08a0fb0ce41a78f0ca0f73bd41a18fb49e3b3ca478e5079825a00ac2c5832e9e533ca419f83551e153ca6794833b206141de77983551fad3c7678e902d0686414283acfe70cce3f92238c46108e10af615e82c31dcd) (ReplayFast.packedGroup 6 0xddc1ba80630102004400980430352313c292904e8353432c8e084e909d6099c0d48307041a1cfc18085f705d13a260ef843d14163a2476e91af0a4a313c27686ed02d213ac74c4e8983be0d841b78375209e39f603e807f141a282c8d78525189e13b48e0802b04ce02ec8b644759cfa0dbc23a4e7d9cfa3b740b98dd088eb0d847448dc11bae11d46ee4e898aa63d340b98e88a09f3a1c22fcf1308ea3cea088c43d02223b5c827822908bd413e9018b529e570604722c8c70fff24143ff411188a20eec5a9843d141a282c088804503be39140ab84171e56313c2928edd06ea470a795c04502ae432c376816909d6470c74cc32f070d39165a981df025e46bc78041df8ab23dec682411196a639145f08ed31baa01e456b8e33082e074c61b81df0222305c072907f051a3b9a719ce33175539165a98421175639142a98de29c8b39142a98f4c9c8b39142ab8d070aa23152722d1af09ee154c7a991fd1e7938ce2a98f02861b098c13485c9061920ae84682690b8a124a22ec55d1e3d092e0a1904a841f3c243a58f02828702fc0a1820f087a2d4c22f822915ae01e47af8dc31c0d083e05f8143041e2d4c1f58c5b188610d43d7821b089621b4482882b1d3e3f3c0b9828082870efc1078b531416316c0a18be1049645ec85b824d005a011c2d885af10fe117474c487f9c66077c62b8ad70c1a01e470d4143877611041b083bf08a22d4c50582d105ba0b7c2108bab028645fc2d8857f0d261a6434a824f001e011c43f8387040a45e456b88db80f237aa43fca0b04ce21fc8e78651061a082c3d2414397562d4c46d8e4502863a667b891f71ec53a5618480f101d20202722ce991c8a3a5435b803b23e9236e5d583bb06c20efc5a98a0b06de236c127800f008e21fc8e785c521da099a43fc49310fe173c89048db97562d4c505845d10fe45b46e1487f83be2b5c03c8dc51093381423a8e0a902320440f8445d8ae616ac38e8266841f2d4c1f58a0b18b604ec026824f049615cc2d785ab101a212421e84150842117c61b8bab231a083c114811d00362b5c04080790aa637bc46d845c9093310c1f5843518b61ebc5a9821b089621b448287ff101a282c026824b049e16ac2bb813b1f9e2124617815b02fa01c4249908d1ebd21261688b5314161104424815308360cbc8678f7a90931104216918d025204b409583830f220fa2406ca0b009a092c12785b1077e10848c68683825e13e222ec18f0e4e10dc0df880d100a21d448e891910ba0f3418d8849121623dc35b91890d06315a05fc45d209610f422c80bf08ba413c8258b5318b60eec43f91ff23de0dbc769487f86c23b64741836f1e1a048418d884b118221fc795803f08ed481e0a79201a2ea11da827cc5b09ee412c21e904f08b63c8c11385531755413e5a983bb209e3b7467791afa1963dee2928c4e9d23048c8e247f791821fdc0a64dcb8b52179c6dbc57f0d95117605f8a0b18b645fc2d8857f0d261a6434a824f049a454c007804b008e2d4c6db843d22c22b5c22c845d00f20eec0f9822706c20f945d58c3707fe372a6dbcb5318860efc6db8def1d2205cc7bd4db7941609a41338361088246bc1c18c3703fa07d41f981d5208a3af48168475175502fe62d8db7017e4804825843d08b2412c5a983bb06c20dbc90391ff23df10f420983ff17c230dc8b08ad708ba01e40f98dcd07c2305c145843b01b60be48f78280a40f3cdc7418f0d02420c6c424890b11ee1ada902c9051055480e8e68ad700f23762900d04f209547fe8f68baaa09f2d4c8b091cd15ae01e46ea504b877e3bca456c8cd115921564828854817f36dc5058c5b017e013412785af23fe0efc9009051209e1d2c82550ada15a0c6a900cfd50e9a3f5a8ffca0b009a093c2b9824b087a45845a991cd15ae01e422c845d077607cc113836f02ae2eac00d82671b9a30dc1ff8e089c67194433d4dcd85360f8205fcdcd18860efc05f8be108123f0a05fcb531c662eac90080bf03aa08948ff40bf96a638cc5d58a0d0336065c61b80bf07e63894822905100ee47da900cb53019647fe56b8dc31c7701e47034e33881641148288ebd028647da6e6c43d16a638cc6e684589c67282c5f0824b22f6093400780470ae6099c719841307fa2eac61b822703360752719c1df15ae01e47044dcd87760dbc1b08b53087a458456b8dc308ba01e40f98227175637346e78e2308ea38ea6e6cdcd1b9738cc6e584751c4137361ff874d186e0f8416a82d31b9a06cc6df51fb84c609940078573049d36de62d8ed31ebe36dc02691fb077d47f601a91f6a3f710f48b08ad716a601e422e822702ae006c0408deaa3f300fc8fbc6b723eb11dc8f9d18111f547c609091c49b6f2d4c1df91ed1756282c8b08ad700f236dc7b08f6f0e9a3dc26dbc5af2372093c0238db6a3df44f441351ed844e42528f5c06723ca44828f4c61d0c4e163a8e1d1cd00c6470a38ec0630e390c1e3d283070419479e03785cf0911479607880ed0055478e00b8579213947862c0801f2241477e3dd85609d5b3ab47f181b31cdd477622180e92179476e10a83f123b3063c0df51d781ca08328eac217119e06fc8dec875101906f60df82c703793e0e11191bc9d2f1ccc1f14e5b9d2e3e0c0d98e5aa3a71934325858ea3a3231c481c9051205473e2e285e6a39b)) (q (ReplayFast.packedGroup 6 0xd8410882dd082a30dc393911515ae01e46518dc51c2a2124292837306e244c274cc6510615099e1088c5b1d322b5c3d685530a4a313c0b486ed209e099c274872518a9219643288ce83bf04e4351832e817f0e2462d83eb017e16440ef824d049e0b7c2108415008e2eac61b912f15ae45348aac07916a5453670d859d1c15452636d836c83bf38cc1c481dea25f085c8974e99a35e3a642758f7a9c6738cc62d51438ffe0612898c267189d44be393818f0f5a154c8858917101607040528114a2171d5c2cd8758a00f080c80350fd847246fa183c443060d435602490d4a1f311048a150d388c2434a186c239061920ae11c882aa1ef110c8c950f588c24532878c23721f1430e29390c2a1cb08e48f550e38062455a85dc7ab22cd427e1ce90ba9e53166c8724dcd886a442a493c39d2261249626a912e924708f4794424b844e092a490c43f1b99247e39790fc923b0b0c8d6491b8876468a489c43522c924462309148921b17cc8aa490b857e438a482c7c70cfd23f6231909e905f010c41748f1807e43c2466c6df21ed23063de90f4889f10d422742fd88760bf214cc23305310a5e11982969173087c848447d88c611f21b6c43906d90976118825c85ff10ec17f42f988760be224ec46509390f2e21b83ca85f710ec17d4249845e092218fc235063d0c7611a831c863308d418c444b886a112a224c4350891111e21a844690eb00fc23844e588ce139223dc46308f5203e43a880e90e721d4439486590ea2192423c875108d1fce43a87f283e323340f8480b919a202a44bc8cd112d219e46688b88fe323343f84803919a200a411c86710451f9e43387e68fbf219c3ef484d90ce2132006c8c10019228646088a08fcb23043f248ef91e223ba44ac8f11129210e4788842907323c441c482d91e220b202ec90500b9213e482884e9157241445548f99226244245ac9131169217e489885e906f244c41b48d3923a234a3eac91d0fa922ce48e88b2915324744544893923a224a42ec91d10b9214648e885091cf239c47c48bf91ce22fa45ec8fd1179227e47e889e911f23f444747e391fa1f8a324c90d0c9122be48688ae913b243444e4819921620623e5c90b0f95228e48588a28f0b248c3c248e5924e1e1246cc91f0f09235e492878491ab24843c248d392361e12324c8e50c9115c646a857091a3234c2b8481991a215c240bc8d90ae1205646b857083e3205c0f84813902a07c2407c81903e11f6e40981f08fab203c0f8405d8fb60172006c7d500191f463e8800c8f971f2c0064807842e158c4628913100e063c0df89110e4e1d5c461891d10ba0d141e650eb845e166c87543c9886e0f221e6c43707990f3e21b83ce893f119424f44e788ce139a8ebc22323bd3a5e21f8e96a173155c85c51a9887a46a28d9c239236546ee11d91baa35710fc8d551a1819a46828a2c5cf228945ee11b917aa2c708848b151c38f76440a8c1c5f3230546e6114916ca29f1a8c8a750cd88c2433286dc59f21b5440621b9100a16f08dc85b50ef88c643ba886c557221942f622190bca3370134857430b88860c2a188c4430621093e11b824e849b08dc12644d38ab6134a154c23b05510ab611d82ac855708ec15545438aae150a256c46b0959421611e9084899b156c26644cb8ab6132a268c55b09a10e062208380870b11041c2438788820e1a1f4c43f07d10f8e21f83e287c310fc1f04269847209a2132c23904c909ae11c826a855f08ec1574329847a0ca2196c23d065913d623684f484c708e413145218ab2148228fc5590a3d14762ac851c86ff11041bf438388820e0a844c43f21110cc611e8330865708f4195432f847a0cba158c23b0561122623484888a33156428c451b8ab2146a22cc43d08b1116e21e845a88af10f422b51798c9e422a2a5c5570a95151e2ab85468a8b155c2a245498aae15228b5c46923cd43ce2d791b8a19f08ec8cd50cb8b62454a83fc22722d5413e2ac90ca8c2f08f487944758882433a22fc2390c2d050e0a181df98b62d4c0ef83bb082e30dc228843d141a282c23a845f1da63c040a9815503920dd4292820d189e47048f5414382862d4a73ec68b0ead050e0a1904f1cfa3b4a74cca0b00fa46bc7438525189e1bb40b484ed1d3139f603881df07762eac108845118b61c841b7837706ea39f456b87ad0aa6099c627815d0a4a0614789ce450ac1099e86584e90a3e137c62a847f032214ec62488b309ae24741334e7d83be2eac10883eb18b61c843d685531cfa158478988c50d16244c48887569cfb018c21e8e7d1d0e10c2827c13b08bd050e1dd8bab18b6050c73f4e898b521b2a0a1c1df0aa6050c8d78f4c828713dc76f8f5306de1a2c78a40bf828602fc7794e8780fe3a2245bc6510d01092e066916c83530464088c067224102fe12580bf0776316c0a1811116a606a420b8c3708be11d6038872703be3c041408525105a313c47890cb09d222dc26f8c550a9a065429d445f9e0239fc0b98dd483532eac22883bb16a610f462d847503522f84218845f15ae02ac7698e4b00c6010c040445f98b611d40ef836100fe01f47448edd1d0e0dbc22f4e89941a282c8d78525189e13b40b4802b0346475a0d4cc5b16a60eec2288bab08ea10f420a8e8903523b4a133c8c30ac506a65d58b5303be0eec1b08a0b06de) (q (ReplayFast.packedGroup 6 0x3e6a803c2170f6e063c2b188c5119644cc0e082c5056e0b3241dcc570ce62eac5068a0b09b6135456b8c4901d620ec2a78c550e62128491d90a90a86195c32984ef0b1d20ee339842317c2106461b83eb017e315c5d584db15ae1354624922501d608a410b87b7031e401c166880b0382029408b42cd9076211443188f3059a0f3c052877f237219ac60b827105f54896075828b051a4892803c0eb175630dc0c78be11416181c15c82c50382201442e83cf0e3e1cac62a84a1099a12dc2a484830192068480346738ce649f4940928598862d4c1df83ab1f954a0662b84db09aa2b5c6248809819a0894404527d98ae316c33983eb0842105c93dcbe1186e183493d922f182e1eac1258ad724fa153462a928118924a0e25084cea503088406e86410cde23cc3f888970212130c038927f88f2123a93ec7ab24c2458a917c7272176190c14688e9227a217491782fca4f7089c26d84d515ae31240759279819a045a0f7c7270eb207bc487913d05f919ce05f823f18ae316c3d583eb175619cc2a982170ac6492c9308c430c1a49de8978be0a4eb23cc338467398ae316c3d5867317c210c430684db09aa2b5c624927381d62eac1f58b5324d23154938c4a124db069c39e8548a4d3085c2a981910e4a1d6448b88cb10ce158429e8525092e313c23f84cc8ce72eac62b83eb0ce6310c934926710e2232c62d855309aa475c62480eb24da07d45a98525189e49be23f84d10f32147a936c0eb24d7033c08b46738ce649a626d8ad68ce708a4067811701d61354624466d8ce61dec3365267842a4942930c8c5119223e447787590efe19ba928c7b9210d20260758116817f498456b8809017e109c92892659dfa38cc12685af0975498e30384b8a4c302fc4048425084e107c61b8225019a497492fc62d0975497662183eb04462f843dd908710d244f462b925b822e03640748c170c860a3417e52598fe221c292bc0e90ee949563dd9086a483011c1274809975620242a7924118a9494e0529247892e12e291dc6330d921daa404cbab017e48ec4048ad69073458c89a81c09013085c1f592512496310c211841917c230dc055818f0382202489987ef1072231408382cf22c603743039246a4a3135c26d8c571892493e31690bea49b03a4913524b8f764424843524581ba1302920c0bf248a18dc920524991de19c2923cc57217e3122922c0bf0e8249043b48633049a3c2477b85a108de490e8f986baa48302fc3988a0d141612ec3b584b11c661b2436084a11dfa312426a8c5723a619fa91fc637247b033c25d523b817e3c0c7198115097601fc31b90aea47321cc47a5237808e487a3fed1330ff948d69148564a467200c43852319c3a1d2c70d522f83d60f3a916c6410ce148ae2b19229919623ca913c6510ee9489660b92238cb61dd290cc64705fd483e2e291b2a25f231447c9133118621741f58415186e063c39383cf03821d6414580a50c0e0ba2719c2dd22f521fe8fc8670901b1fbc404445d914e21f2133c7250a7502fe5a9880d188602fc22e8266901b02fc90782668287483404081550086075a05fc3bf04ce316c210841717c230dc05f824d216e42bc8bd85730aea16bc0078011008e0abc406814310fe2d4a0a1cc1722420a347ad40bf8712099c05f912f0285099e1338e332432310a90bcc55092e444a719c2671756316c90b8e32a4231d6488ac8f9118939f68b18829a1360422133c26716a5209e13b8f0484cf0e241df83bb08a238cc1338281a16e42bc023849484cf02fc21e8bab18b6154c3d683eb082a0b741688c37086e063c4138267222a2b5c03c8e1684cf1a148bf821718b6154c3d6872100e2011c140825304ce3a542b0901f1f3e305c465868705ea235a413c721104e20a442e88f91cfa0f3205fcb532446484462180bf08b93dee06681d688bb316c1d592250a9a31540ce910d08ba45fc27c84e91ef63f3a22ec3ab08ba3c82912c3ab1fa1488e9088c43017e4866219842d078248628c9c64f22f2464c8544815a302205241ac835102d486690c8b52a443013490fc5ab049d48661d58ef305ba0b7c1688fd51f2a3f143e68e64a42302fc62d9211241e486290ec8d31185486e0ce8c54a4332eac90bd11d0452154c5a98ad700f2385c90ac047049e02042d5921380ca1232908c0bf1c66483e113911ca41b017c030820ca417054c0155209801a2052901c5a70bcd042e26d810b22c547fe0f888d6a3fb041c33791f98fe623d28fbc64f09a147d60f581c0a3df006404051eb84aa30ba8f3c5a123ed15c64738570a3bf169c8e740bf817e0efa8dfc6a70a0146b63278678a34711fc28f519398aa125c39291128b23037408440bf817e1644210880d225e44c602390aea25f094c20b8f0116a60eec2928c4f02d21bb482784eb070e04e4197480d88422f8420b880d049a42dc857917b0aea16bc00882af226120361298b531e02375403c913915ae074c08a459198b60fac5d5880d0b2238cc126824f05be10540238c37229a16441278047225e455456b51679dee168478451658f5a455e2a98560a263212413b8dbb1c360afc6ff48499ce2409c15f8fa2901b2eac05f825308a210f45a983bb1c6620344248047049e16c41338ff1203e47e4755426784ce14942ac8c4e9093316c4248ca3a16e1252424c5530f5a) (ReplayFast.packedGroup 6 0x2834505867d0bc2474c0a1c6c10ed502fe05f81432509090e24b84a118aa1c9429b875709be03f635384f881b3065429e40bf81fa050c621822318b60fac92a8869227a02fc215819b04862b5c26b8c4901b215343d340d9828603f41f582cd18b6310c111925510d244f405f842b04862b5c26b8c4903362f8443588f910e21fc43d6845501b2181c3ac871f0e4a46ba06cc0710c9e19f481190b709163c0c26882c501b2041222ac3eb0286310c07e822324aa21a489e80bf0856206c121ca0d141608940668115022e036410280e901ca03ac0738c171892191c17f807f04a6095401583bf185e0c841bf40bf87d6050c621822301fa4954434913d10da48141668c5b0836035431880bf0cfa1e2c2e9845515ae135c62482431d0e153425b84a118a9090e2e980710916090c26584d1047e128c25280f522270ac41744e878286310c07e83eb04464954436920510d244f416680d50c6219f42e984551037496c56b4455a32e04540748071182e090c743823f05160ba207ec14318b62eac219842d0aa60fac621822324aa21a489e88711016219c3f8886d240a0b3488c8ad709ae3124318864f0cfa174c2f085db22aa090c11f8455014a03f4174881b05160a6c2458c1709960bf424b84a10efe444c62a481b9c3608fc1e08a0d141636ec17480fd21b60a2c151829b07a2206c2c78c171c0a046c34282f904aa0c6288cc3eb1886088c92a8869227a21b490282cd0c62033c33e81150ba601c405f8789048608fc174828b05360f4460b8e87022e07d45a983bf07560e0c8f582869d0f036407582fd0c8e3122121c28907562d4a05fc2cd0c6202fc33f90ed217e08fc31d8c1718920ba4071828b05f9050e62d82431d0e105c2108227087a446456b900d0a9a31540ce8b531a9a01e40a18e10a233089c0668c3717c246e408b8c1701ca0a341548f9a9d0f090c62d8bab22323a1c56b4fff8902163a737c06322411e9e62a873d21d1090e16687a715ae135c624864f18b61f1c05f843d141a282c85f908f0d02181c318861f0bb62f842c78245048639bc20b8227186e447439383891ffe153462a84ef033a12842a24fff8ba6135c3d683eb0eb22454902925b00e2122c1438ff31ffe016c2de847721c211ea92dd1551c2d39be5f0855b18b62eac218855301561cdc3d2869d24b612bc737525ba152133c0ff80ef055a0fa23d3cc5b059a1f1c05f823f0f5a0fac114911d07121e9c5f0902118923a1c20b824b019a30dc60b8117022a1c9c071828d0c8e039403882fd05522d4c420883f1cba08743ff885f11f20b141e7875903d215740c24e87859a1f1c05f823f04521e9c62d8e870861408632780eb217e045c25790a89d0f2eac2a987c70452447421e90211c2e2eac2a98b5307763a1c80c5021845201c413e826f225204648108f6b01ce176c89051f585723d6a743c07d0a4a313c2ac8e86a25f48442b1511984420b343e380bf047e1eb41f585530ac6231446491330fde44640559276a23344640e050078b8a44823e4c15d03091e9e20a863124d6033c48290ed01ca0ba432582b088ab47d408242cd87d6315c8038c4304460b343d3908710e2232c8978ad709b6458c22a87c9084e21a442e8be1083e30dc3b287670356404c80892650b36090c92d512fa00e0b3422a87c9083e30dc21380cd044a4972803c455059a315c1f587c10842105c93d8c5a916316bc1264673833a152222ac2cd0f16315c22a87c90ece1d941f58bab1886499c438880b112e085c339924b0a9e3154280813b097612c40528497094206ec62481eb0c821302339c3eb1756310c93388711016136c26a8ad7189222c407590a90942401a22acbab059a1f0462d8553042e1e9c62b84550ac619cc303860d17c244bc71984ba88ab0b343e08c5b08aa1e9c62b84db09aa2b5c62480eb24d62f84218860d24e549860ff8112a44b06442a887250a7919ce1f59260859b02fc1f58c570ce60b340d58425083e109c6218c3717c21ee412282430446421c4388869119644f442e922515ae136c8b1925b8e820fac7f7847710fa22fc47385550d7606543959013079e1da415c9010a44b315c5f08c37019a089492d42cd98ae19cc05f83eb17560b3462182150f72499c438886f0fe223bc912924b0a9e3154398927d15ae4a0462484a10a92069c21492878c6e12c2940c0dd0c82042413e8670a4fb315c33982cd18861ee41f58bab24ce0854912924b0a9e315443888cb0aca48fc5a984290a4a069c62784e9217148961f58bab1886499c438880b09b6135456b8c491162153c62a8731094248fc2a481a7085122c65d58c43042a48fc2148733116206240c891af98aa43a6250854891630fac0e081bf014a04ec25d87690a0120ee2cf82c521b643a430c42cd975619cc05f83eb084610645f0824310760b3462b8c37031e2b5c5f080ab1072153c62a84371162312425084b1099e188c60b82ab20ab0a347cd4839842e20e2458c2170f6e037432081070fd21fac3f788930faa44cc46484c3037615940b7811f0a1a14ac0a687f91161401e2a78c54859b0fac05f8c570ce6108c5f08419186e085c3db818f200e153c62a855716a649f416688cb0aca149462784e9235e13e41dd8c2f0ed20e6482a42cd91e60b3433792250c82312293ec4190846181c15c84b1219e)))) (q (q (ReplayFast.packedGroup 6 0x49ac03f90af16a62f843db91b9182e190c5d585530826183473c8f3124d20adc62a81ef24e230da627cbab15ae465c6278c5aa32f094462b87c72327075405f8a0d1416135c624864f0c5a19e42ed85e122561dc2627c25118ae084c0ea919703ee2d4c26b87ad0aa63124327919309a222cc23f88c3189e14942b0519784a2315c3e380bf2129094626d81d48497088c92541d584a24b2411280bf141a282c6a68d4b1fbe07545f0824b188610241f78c5b186e066c39983e5233e465c05c80c526020ab40748119041a4834098802aa32f08948ce424b83aa2f8405f8fdf04a24b24112916925ee425462d8c570f0e0ff43068c372022066c1f385fb019a092c15680e5022d075605f92c904a2032c112919703fe07545068a0b01ce039408a804524154b2696492f917c14c3e2d8824ca5f34be45d58251017e45a47ef840718854b2612880cf25914be69878c5a85430a8497c530f9756154c806530d8b564502985c0470b5e4272984c48309a122d645a88c4a60f01e408452c5a10e4ade0e08921901621c234ec0dd020d094605f8a0d14164adc621892117c235346a58fdf080e10241f78bab18b630dc0cd8733233e46ac962809726020ab412886510f7e43b434087a50d3a17048f4425192424adc6218ad704a2315a8fed28d08ed094605f8be11fbe101c5d583ef186e066c2048c5b233e4b1404b9301055a02943dd822101a2094430384af099e312432080dd23f909467ef90110ee60b0c1288efca60315d42fd914125fb40441618efca58b2f8405f8fdf080e2eac2048c5b1cd60b1c16090111dfa18cc96681dc92434adc56b92fd01aa02fc7ef8c43141a282c9628c17124230dc1f98c5b0c6e12ea962ce6b044202fc9628c5726024c163df862f0cfe4c0e3c98770a60339ac11092c518ae02fc7ef8c5b0c6240443a8900ca5ff1efc31790eca5fb2eac15992b718862b5c11080bf1fbe102c1f88c5b186e4b2405292fd182e0a6c7cd919f03fe069c0d1877518aa18ec32886550cb6315c2568c490f72400c06e84992306041c8fe90a10fe2237447986190b2619c297ecad717564adc62192c9014a088495d87ef119202fc7ef83f1186e102c62d87bb0ac6153c0db8c551d5218dc0d390b909ee1dca964c0bf1fbe2eac73581b920194ade56b80bf256e089c83f92d7212a316c62b878725fa2f84964860d1fbe305c80883fd186e066c1f382a70c7216b4809874f20194bf6113907f01aa316c90d900ca56f2eac05f8ad725fa2f840558e6b1fbe104c1fd8c5b186e1f0484a81f3233e186c0248ea9036e4032956d2b7053642540f981f725594bf65d5900d0aa6316c31b87c125614bee12f92f9864200aa97bc7c722c14aa60c792a8a5eb065c0cc802aa5e7067c10652a987fe4aa28b4c22922d14bc62a984131fc54bbe2a9840b1fc54bb60ce81daa5d708341bd831090271fbc40952e991d219ba973c19b233d4b962b28e45030d4b263db8221259e15948b1860d2592029496152cf8c86036c46188c9227a1fbc4779171259e041a957c7890f221dc2471c7e711c5248695781f712414b8e3d783f322a924860cd892105364abc0ea812d05ca01348f252e1851a3e5a96fc6e50f494b7632384c0a5b71cdc1f292d98d3a1e9296bc22725ab1f1c84a52d38c8e0bf2968c22723394b2e06a92caa59f0afc33752cd809a4272965c63703ba0bbc8658772a58f21c44658564a55f066c95752c5a58e310c3db8643014a4b145f092cb0cde23a447a913d10e645c415d9254a5970b1c15f9255227e45c2962d2c718861edc06d80bf258a458c2b292c918b64b2c8b8828b0c6e0baa965c845227a1fc44348109238605ec5a952c9817e41e490d854d03e631545a98525189e13a42a387910a394b1e3db907f18b64b1c05292c30c1a03545f052c7a0fe316c11387b7017e486c8b188c9258a23bc85d8be0a43702fc2a6921b03b54b1632188c3119244f447791710cde0a2c30382eaa587036c32191fca583063c1f881c0a57f102c3d79086a57b084c95c86d987fe1b6295dc0db020d4ae62a987ad0ac54ade14d87870f160f9c0ff8e60a56b232447787ef118644f406d86432567444448d8277021149962059264a56302fc2a787710e623152957c29b255b3984955c79307cd4aa639383cea54f17ec15552a58f5e4a82951c7c70d014a868438759253f23e4435529d8f7e493a94dc28d079d4a663989297833a43a294ad2350cdd4a4e2b28e4503094a46068815503ad48463db921122c5206e0c8818f18aa30dc398881aa51302ac944528f86120c3c32a82aea51b208c440528ba1361592944c0db051a041c942d17124fb44f43f4527ba466061293bc0e3098549ce2a9925aa4cb08542a992448a971cf42a5525d831606fa92dc21709b602ac8b18839119207ac3f78106818f031c05d802a8db31c9c0c784370aa61eb410b88c3118a217489988f9079e0f340df81c10eb21d5c88580890bde1a2c090861511ba428408d8819052e0c6c36c864511a5491626d924aa3d7190492251af81b645568439259020d3a1e39b8e86a233039c08c4e87833e0c9c1f44c2f8c8630ba730c29b0ee930be9338919a47219ba40dc4a1034e1522408d13310211e9e8de89188a6f03ac08c4455858a3982166c1950e560f3a05fc0bf059a1efc316867f0f26) (ReplayFast.packedGroup 6 0x4eae5d28ba307e62eb29d4c09705514e9e2db805508f94e9637a80bea7471a4409384e4a7334e6412453a1887e110419583290aee4e7e009824ea72b4e541dc539d8d161ada9cdc76908554e6640f939791ce1ada9cac78f0f3a1c4a9c9c047272316c4127538f8882110c9c6c06304c54e2e321866ea6d3149c9b44913880a244a9c4c4370e4e234a8aac21f22a90c2e11d823906154b6635092d8a70f1c9c3ac4c438056479462153858d821b248c853838c0e19fa96ec0e325b94e063cc867aa4bb153439287ad042e4ae4208925c8983088406e84c10ac94dfe066822503b51f763ee8470a6fb1b4c0ae87b3043a06043fd88031152241c28a870108f2174c248537b834e1cf42a353798f7a1b1438b537781ca039c0155259a4b2113a9bac18f0e4e0f328cfc41d233d4dce3758386a6e31eb42a68562a6df108484a469d8442135c34e536d8db6057c1b6536b8aa607029b4c15d0da6144a9b3c85510c14d9626a8b2ca6c709e478253618b4a11da9afc7c522394d767038fd304fa3bca9a6c39d26994d6e1ce815b0daa0db2607d35b181e153c5cc535b8a9a154c5c9522d8baa48b23adc60d0eb54d6613d901aa6af05a42905293843a4a4a9aac54d16414d4e392912ea6a308740c2534f8da61bf29a6c15b269104ce09b813304194d2e2748518a6931ecc10e852925254d1e10d84050f5e0e842255345887e066c106530981e6193c984534383360f9a9a0c19d094e1522068c0d109754cfe3c387370e76423c2c7533d83fe11e4264851109be151299dd291032e00aa99cc7250a9a1d62964c2ad0ca64b2257ecafd161e135c6444afd89b6135457e53378cb603d426851f38b4211dc8f986b2a66b3bd473382b71f2d482e0af920aa6670fbc166c28d05994cc61e79331210d495614683ef0e56065492a83cf2663217c435532f812e4cb62fd82aca65744fc17e52e7883e4b9a994c22324a94c9e0ca885d079d036639580d8a64b066c8d553238156392a7ffc731094243a491d8543096207fc27786231ffe1332974c8d325d14c8606e821309ae4c7e95c931da136041a078c0f104be0c3a409c813020d4c6e11081090fd21fbc3ea88c902de159298cc04301ad4c5e274851c8fb71f6c3ff817ca62b16b4365531389e213ea90dc65b24354c4630182aea603051410881bea5f31c943ac52db9006216271bce37037d4ac61a18e1c8983130444ac8951191467606a841b2339065e0cb815303ad4ab618a9100a22b44548c4527b825a0ca2934c1690a3d497688a8756a25f1eb489744a9895213a43c88546a47f11b42358544a4470c547da521b81ea0c3a90bc1ed0211482e36d836a895313a42a2851d095242628cbc4cf219e28328c9c01b02ad3c762508f1c8ffb1ff40dd506d8342083278ec7870f1615240ff90a89cf31e9c0e04e379016218a62dc59708ed315e05284b498ab012430d4c498092035a403c553100d310e14e8774986f10dc42e87d5079a0564189838297c313a48274bab84aa0e347af4ad7882a4ab2506c0f52445094605882438fce22020f7c88108ed06660a0925c817f02fc1218ad6817f06640f7825124d2316c05f8227188610245f08a0b8c62075606a84ba817f07bc1288199017e075461b919d01aa2f8420492d71885075612881d509ae3124327819907fa0fcc5f08c430c6224120ccc199048707bc11280bf141a282c06681dd1e3a076c90b81128333094456b81992326316a0cccad703de06640fb82270486310a0ccc1d503de2b5c26b8c49017e2834505819901a203045d58c43048607fc079920b03b1090e0ea82510442495443588f910e2219c3d684d71892193c8bc90a918aa15341214bab83de2eac128419984a207540f784d71892193c05f8a0d1416077478e81db243639e426881970332040c241802b008a38da128cc5704a22b5c8cb8c4903de089405f8a0d1416033483681dd03b6485e022807d25e9465e26a81d49e6349ec2274c4f887e4b6a60bc045241a00aa5d5c0bf25ad2d4e022881ba41a020229cce371f0a09bc79841ef96a6316c8cb8bab03de310c10a80bf0a7202940678be1080e4954438880b1036315c3df862d0ee24ac439992c1186d206e0f78c431756465c29c80cf17c2101c05e80c9014a2d4c62d87bb042a075426a8c4901d6206c962854f18aa128487490a90f16305a29ccb5318b607bc6219197175614e4203923f17c114e65a98c5b175607bc6218215017e495443888670a72315c3df862d0ee212dc958871f0e62485a29ccbab03aa135462485390a9e313a29cc1d509aa31240f78c431756085492a88711016219c2598497094231540c881bf0a7204ec26f84faa5e307fc08c52ef8ffe21b422752c98c0a42a2935c4df09f9465e8cb8ad724d309448c98c56a1d31cc4874524b8c5e19fa8c9c7bf2325465e5a98c5a989f315425084b296a72eac0f78c43017e4bba284c86703221c940f885090a7507be6278bab03de02fc5a9916918b5305e5068a0b0a9e4ac462a84af03421334241802a96a702fc06792f117c107be0ea8c4f2372305c05f92f718ae08a421e8bab141a282c26a8c490ab603ac836926b00fa01fc5f081ef18b646a41dd84b30942128c2528c55212e00ac156854f041a067c61b83fb051a3eb20f7cc4f017e4bdc62b81d504521354624906d01d6)) (q (ReplayFast.packedGroup 6 0x32c6a128d5f288e34946a88cb119d5347e2ac855b0b7216dca1c4cb19a3e09f46584d1fa80e512401c859904e2347c8e680f927a21f9c44094429aa3354466b53e786de098a6a8cd250bde5094a039447289200e46af8599289a35446a184f71ab24f9c6b3544d845e166401c85590ab651346a2916b04e2343aa26c4670bde16dc6a18d5921a611dc3a588770f9a359c40c83c128061a4469b544b91021f9c9e84c918a9e3242692d425280e3492a24c2c5056e34c2a23d425280e511c15b8d24a88f00e46af8599288e220423b8d42a88f155ca12855b0bf212b40108083002200e43f380b50356055c66b54458c5a10caa21c4771b2951060968156a87f00ec6a1543d9a7e0aec692543b897e11ea2ebc5d710f150e66cf916b1a3d50de2fd82aea86b33bc8b58cfca867088c3dd844f220e475a23ec56f0ad611f2a18c4d701ba08849458108a3fb01e4057514f8ab2156c2dc85b71b4334548b58d8c9b0745ac2494d1388f212322b6c5970ada16e42db8da109f200ec2ac85570ab611b48a7847710fa239c35986b70e961d3c689916b1b06367c6b98dd7068633f2689cd1f1a2634446eb834319dd36862ac855b1a4245ac6d04d9d8ab2155c8fe4d1d8ab2156c2dc85b71a3a45ac6ce542f8b2e07be01d80b50fce07baa16c5fb0c7150ae8658d028f9f14bc66445d78f9e175aa14c12d065d509e1b7907ca84b02942594cb78b4a32daa11c2bf275a090c8af54218df2507e48188d4a7ff229c9ff447b80b616f423d4c878a52321aa0ed095077d506e10e87b30ac250668e887009e57057410e85250f5a3cac2b054178762430aa0ac5ed114a229c447887d093e00048af53e985ba4fa23f0c7e1093d504e3e9887ca8231fd40a64f29857e3ca2a07c58509e950361e0842ca8171674869540991c2460423954078aae156ca02c0a10c0a12b2a01c12d28031a6419747f58fea4ffe43e847081c3006406b40df81be03843e553fd91ce1aca9f8c8f90ea94fa62d89140a7c315642ab918ea7371b141df5381a1961daa58dcb1b0a9e154c5be52d381c64b4a9abd2c50ac54d568ba8148915f22bc43c532b81c6191c9955249a492113a966c7b709b6458c962d2290ce14a8605887e30fa143d602990f4a53f1ee42245249a49221ba489c2230f761c942a684051226498694f8756a3fb04bc27a4cd38d16048423b8877110221f408d87f919a5463e236914ea2fb16bc9204e0385be22c26ebc2df11f716bc96640058b4223dc47d811b2302001423b4dc78f5e1c949504dc18b3a4fda58dd355163536f63e1871a9afb07cc9304b058a522c126bdc5c519b935ae15b8e029ad335a41a183451b8135a66e383591bad34f63e193810e2511f6272800908f9349e398854299db15fc1344ce9855a15f48904ce789ce4f2447e4cdf8bde0afc8c74cdd86de09a266cc7330ed933161b7832c9983027c05083e6997b1bb49ab4cb98912019424a4cb78082092265ac039006636f222ec45d08ed20866798d4f1a8201042d28cb919b232f465a8cc1196e0d040908249104245f4662814e99b3336466e833b0682337a66ecd3d0b4a010466e4cd98b4a010466c8d6b06a633768fe93f099a7239c18e88f107fe1ae265cccf327d232e46798d411a9e334c17192c50a01334e6698cdd1ac233b42d2804123fa4f841244cdd99ce33641ac8d7c99a733b49cd8cd319d20d046bd4cd38b4a010423b88811046349c66c8cd305723372693c3411ad2349a9cdc5a5008247f49cd4d69857235a29cdc43f088210f412482b308561b141dc52c5887e10f49cd4d79842a4b12676c2d72769339e1a1834119d933260938cc899bb16940208d0d088210f4124833504e233741dc870f19cd35a62d280411a1a110421e84771102208c124834d04e235a41dc870f1af1332634884e6998b06dc6624cb785660ad41618cb7254e33229fcc5a5008211da9f8c24905660ad49da8d22a77317bc30c53b390e62422426c31d102f213440b53a18c0e0b9a971c21f25c5353e6a793a119e535be9f888e10c31353e1898d4f0b4a168c6b74d4f9a824fbc66a93f90dde4ee49d98359219a21f447386b70d12353a9d9d3b31ac94fee2f78614a7f34fd49f4d3e91a194fde23b90d10c294fd622093f3887a0ee29f8d18121994ece21f844127654fbe21f844124f54fa61368d389e5317bc79453e18572348a686d3e127d209f4686938f19414fa69f48d5ca7db02d447190b2a7d7221424e51fb847247ea9f0ccf327c234329f4cd0d0882110c8d353e78e96434a9f2c6970b1d4f8e17782e50bf60ac241ac5f3106a460a9f0c2390882110c8fd53df82ba4d3c9eed0c103014f6e9c5883d12354e5e43e868b272d4f6637980bea7af15fc13253d58b0a1b2a9cac441087a4e526cbc43f0882110c19583290afe006c1354d6f887e11046cb93b31add4f4e04b82b0a7a3022405853cf8c0a028415853cd8bde20629e5c5f309394efe2ca8345277d4f264538888960b2c142928a8ca78f110421e83b6a78b038c0f853bf8d164efa9e1c5e50e254ef62d2804127794f0604885f3093d4efe37886b6a77b47f412453bb810602d29dcc43f088204e43518330a76f211c47253b5887e110c9d452a7887e110c95353b38d320caa61cc3f118714ec634586b8a75f238c05a53ad811202d240ec7e31039) (q (ReplayFast.packedGroup 6 0x52ee1ce83a915912b8657080bf071e2a32a5cd4b9017e30b41ce8b50a97352e41d4839116b552e6633838f16fd52de1d88b68a96b01ac13451c9a3923682a43d487022d525604a9494a967077c1c354b189da00aaa57c1a707d152b60379120a92701aca4943078f261e7c3c5879908be0c1aa47c0ed291d37a66b48de898eb135c63a54ab82ba056c63154a98d5a4d3aa53c1a7033a10c2a52c3870775528e1e9832ea94313a427c549f8f521ab437e549d8daa056c8ff549b80c601841c354998f660874294856481c3003c07054978a462cba76ac3451da9302659a8525181152560e580d6a9070124a41549386ea09a2963c223258d522610d9488a92317bca05548f812e0c22a46c419065d522e0c081e90375522629492c6a90f03ac32e51d7a3ae441ca3252c78f764b1ca3254858452447290ec72b2439520e0e981572903008406b5419819a10ca05bd4190ac902ce3f3888108e5000605b8001016551fe26b8bfea83f507c38048ed920623b2a3ec0e9061119a646488ef0cd151ee2028c1297e351ec20283ed17e151ee5f683f917f151e60748225023151de0ae9292a8eb046c18e54738d1651c6090831ca8df04846d04d2586de349466e4a7588ce29d241ac46510694f7e29393de98870c2c62152e5843a4b9299fc793267d4bee11e92faa1f3162c87c53538a9a4d4a260c4d709814f6e32193da8eb71eac3ad536b842e4daa617c7b9185d48be1fe922ea35f087c8d7480787f2201a821c5bf208525ee10b897aa58308849604dab8a9e36aa6a6c3451a9951b601d8476a78b10ec9e2546b843e4aea939c41324e549161109244a21f10ec88749278f66249aa2bc2bf28ad51a63e3911ca8cf101c9334cb5808232d29bac3ff26e94afe10a92bea573085c95c447388c211ca486c233121951963dd8448a297011c8a5532f85b64cba23ec13b08f9518e07591f6a127155c849546183e607fc08b545fa8be518451b83f1135551861f9840b1335517e5128a4d07fe2672a2ec23d047610ac219945b83360fa2a2cc5971221515e04485ef052d51562d08476a8a74a3c1545451894a03bc26652698dda49a2a27c5bf0b821e929b7c22726dd513636a836aa893025c0498774912b158c44a84c2a88f13a4a21c19d0a8d50fe0fe81f503ad4d8e2fe84aca08717d42d3858e80d301a4106503d84fe4d8a262c0e30c8e1312767ce15020639b2764c22501ce083275bceb706820d6481e4eb79d920d0c75b4eb99d9e410c1ac8eb89d9f0d0c1a08ecea72b432c8a985ab272950f6686826f194150e696c832ea86b156c075820ca84b086c0c0497b8a9e15824bcc97912f6163aa04c52f0f9e22f62aa88bd1149298e2928a62a7b30c541ae53cd884645a29c0c6530b1d4b0606d84db263a458a6e6c7bb1b9946f606e84d90c82130a8a7c097055d434e3c587930ed542b63de8712a0db063c1fb87b3042e153c2b088c711862314481885d22661c0c8808345037d3ca62ab906c9baf089c22d4db38c824b326d5c1911b552be657c84d5160536c610b81be9b5f088426b93709b57085c0e04da9842a4b026d3c8cf10e6470a6d0c68b063534c66898d309b3f14149d14d9982420d048e24d958d2e13d26c9c6991989363e34c86ca9b1745d40a74d89a69e361e45488fe9ac716c46a8c04b049d3536090868b215a4efa69fc5590ab650d2699c5590ab63682698cd450ab615648b58d0e9a5f074c6244d2b86a24f62694c38304d1349600d832c99d715642ad8cea9a3b00fc23b88770236048418d935b2389341e362843299d735cc8b58d10993b15642ad8cab22d6327266bc0970559333629185291699332e2ab855b013212b2663c42501ad324665c848c82170884085456d8466164c9e6447d8f2a1e342b68cd72702335c2b6847d0f1a07ec6488cc71c66425467590cb1a0d331e6638ccb0e96432c6664d079b6636c43a88d8a99d7341c3a5874f199633ac6c44d07998e36bc3a68d8719d70b740e984329923335c2b6847d1abe1e7c3c6867b1922466a65dc181196348cc2254c918aae32ec6b18d5901aa35343338c5b99222f1a2b6c47d0ad929d60938691109915b68798cba88fb5094658847d19ae50fc2ab855b0bf212b404194071abe350c62d88810fce33d46eb943d016a34fc0dc8d5888fb335c23e8cb1284a501c6af856d19e2341c67d8d1f1a1600ec2f782bf0112164c86984770f9a21dc44083c111461f9ca0180b519ee154466484f71a0515b623e856d284923968de88e48adb357ca038d250ada34a401d8d2f0b2611dc43e88e714ea33ac8658d3299d71d2c3594a758d0a367469590cb0d12359a2b6cd5f0ada1a146ce8d3119d520561e087cc8adb34946af85930f2a1e343cd90cb0ed61c4c53a88150ada347253ac5ef057e08cc2c9914f1b2636643a58a7521b9205623085ef04662052698c5ef0466164c69884611a3e34746d38689102b20542394d318bde0afc11985931b1e453c6c984670e961a2486e4d25a80e357c67586f11a5a36446d58d1f88c250247944ceba196359a23ecd5f08fa165c6ca447d88fa00ec6ca447d9abe5094658944319d6342423e90cb1b6511f643b8d251b52119ca038d310466347c2ab855b0d1220642f484ad003221dc4518883009a093c2b9915b1b3e11f42828dac9a4b01346ce8577049d) (ReplayFast.packedGroup 6 0x37faae0cf5f1c0e09bc77953579c2a3da41378f00a1fb404415c8f9a9ef3385480d82771ed13c7e7fa93bd1e093b6e70a8f0104fa406a6f9c7a10f261e7c3cc91e121f9377e3db93569b7f37cc76d8dbf1bbd3b6e13982791db537ce7bc8f1f04de38aa6dfc26d1be536e66dc82b91b6935ae6df8d6b1bcd56fe1819560a98f08f4a6355bd807e479a2a0c541096156ee2ce8f42ab673bf41628e6a857b0af4ad955b99e0a3e8c15c9026ab6f3e6415c8ef6857b0af47d282b51e0d56d62ff865cab673e5c7f382b91de956c63db92c4a9cb0e74a7253b38f6a4ecc22755af8322153c6d855ad8f72113aad5c7b90cdd48a6914866c8de73f3c80d86f3203d56a689e82fea52b1edc94a48ed91da19aaad3c2232b4b1eec2b291072651568e3dc866a899b128426655a18f7219ac91c9250a99f02f4a67552d9d2e54b48d5559f83ea0814089559d88d2123aacdc13909f9566605282e4a5531c940c885510a75219695c8865255153262e394c8a7674ecc37f55978c6255aaacac23b046e0b92ab6caf708222b32a62c15d298a4d3a8abc7a90a52455a572c5272ad92a5e54b8a9907fe2b92ac9c3a90a5254aaac8c3f707f22ef254bc3f308162a5aac7c2112b1b0514abb4bb98a9a2ee2ac5c2230ac9531ea63802aab13108c31b9172816f1ecc3698523016d561e06a9514ab0b5614ac38af507522a0aac3c3a107462a32ac2c0bf159a0ebc53e48958f5a2252ac1c42322e55606ac0840508162a52ac0caa308062b62a45c211028a522aa86c7992a1a4e0260fc525183d55fe0ef940309f555f60ab8500aaf70dc41f45579a23a07d41c241438f261e2c0a15577862a38daa51c7a10f3e1e641c3820d2946531e3d0879f0262531aa8cc4692a31487621b921ca2db45b4294852316ed55d62e38488aae71a64196551988d6546407584ccaae31e4c16b83e520a317fc158503180420cba816c33d206131b66408bbb07fe31b275ed0511d7a0d148164c7d977a153c63e4703aa061c0aab7c3ed080610145da552983ea54a2ab6c15d1975554634c9550aad708ec11b82e8aad3033c08a556785d60f9415855658d92434aa9cc215080654e449081baa56f085420192b72a7154662c09518a2ff1a648bf5563812a024c10640f7801e004407b55618bfe0ab2aafc3152415557604e820caab713dc3b5555983fe151aaabc32f070d4bc60f992f0aaab13ec28086970d95554e23684f8aaa353fc27e554f8052009c74391d2a96311b4a58554d80fe0452aa5c16929fe0e1aa57c23b047a2904a578a24aa93544c50a552583ea5492aa3c159070d487690e897aaa8b069c88650c98a9e064486453dd8da605749ee8700aa8710cc1f255418f261e2c3b7553f84aa4db2a9ec78b0f324f0aa9dc3a117bd54e610a8403089554de11084d70ac954d62bf85850cb953960ad86d529c954ce066925eaa631a648d55141a2824274023811497172e2c5c383f117a92e2e20183ed171554be1c1838102ca4482a96c1a30559548e36087930f16548aa95c7ad028a154ca5e5529840a0462a93c3bb2909065e0668115022e51840cb81d7008a4ddaa92c205022d548e316876aaa431e4c3cc83232a2f545c1c3551f83e64252a8ec62d0cf91bf63d486fcaa3707f485c46fd842e1bf2a8cc5870cb929d611a8a74aa2f07f41f455158092055aa89c239047a0e02a88c5ff19ad1bf620886fca97b08442b088c7118a1ffc89994bd03011bf62a986ad0dfa1582a87c5bf0bcd38de9ba83ff031e38daa86c47f29ed4e0632b9380aa1710445c6544389de510a65dc21b028a100c65d550989de1a92a83c5d309295416275851caa0711b42348518aa031afc2c754ff847a11b4351858e92bf25744af858e939727244e5858ea9fb53dc275848b0a3a07d408c54fb86824ef2a7cc1c516611de611d823928f91c0e84c851e8dff1c0c3bc86fea9ef13ac28c54f589d6413aa79c13b24d553c607b820c8dfb231c462890311f21bf43be9198a5b7026c15650e7a5b60daa3d3d0e726a106fe39281910eae1e9c0df43cb8e4e0f2aa77c07108f21242a44c3af291153b63d69292a9d753ac1d783a3164953ae59583a917ad53a62f0928ea9cf178433e41a99cde06a2a72d3dd0df9538e1e882aaa91f1ecc2b2534d8f524e22947c6290cf947560b48386a13f095484f4f4982be144a78bd48f251d3c463c587990e253ae603c934c9d6f47542b14e8b89b613545554e859d723a2c78b8f569bd33adc7a48e85068a3c420f1c1e31bd11ff60c787fca9c305140c04f17868a0d6478b54df8aa6102c8eb54dd83fa0e1aa6dc15b289953662038ba8a2131eec88494648ffb05143fe54d78da61452a6ac7b70ac9534e0ad81809d173ae474547fd84221ff40c04dcf9b9e1feaa68c85506d905ae858816aa99f032484b54cd87b60832a65c6d5073a1c02a64c47f0cb932c610d8145080632c40c154c7826a0832a62d0c10309530e3a188d2a98314a43d994bf830a430437e54a782d20e12711c5291811373e428836c9ad304d4a5148e5832239e497c41e3847e35a46e783411c450716a5385488387070c0f081c4830f23949b54183830e078c0c154bd83d206faa5dc3592779201e3d68806a90f45ac8a38308a2db2dfc2928c8c988f311c26b8ad495c345b4a43439195c252ec53e839114fd))))) (q (q (q (ReplayFast.packedGroup 6 0x1a7e34f869b0f49148637287a50d3e1482afac2d1216d57ce2e28268abe3227c43d55ef8d2a1a4c3d255ed8426104c05581c0abd71ccc1f45233843e102484346798bca19e290cc15302aa47926c0c0e3243135fe6c08d7f0419339e3238255123519963dd8223089e21b448186d30e0221c4465856502ba48cc1d786d30f76088c21a84d50cca50cc227886d10d21ffc45588d3284a535c9b4868f0a62048c02a8ce6a4670ebc91946df8dbe1b742c755e98efe1d52aefc3ab2bbd579e36985270e0157963708712abc71b84af0c47f234608142685259843e01e492c8108abbf01e4919d3512466470aa6bc15d0a4e535aaadc7c5290952ce2ee94b2a9b71edc9ac54b38bc644aaa45c7bd0ed54ede23f9336a6b3088426d8564a5430ebc8e142cf84820b3a930c6e10a3d488e7a3935904f609d476951db8bf212b28b0c5cb0f49424e84987312ab50c2e185802b23ca018c187431184720c4283ac46b097136562808d9509f532ee10f90869617190c337883d05fd2c0621d8647276e0bfa574c21f27652b962b9857d0c712b7621386370ee51cbe21091608e5b10143d79261268d07962fb863880ef1cc40f28b0b00ee2bc4398873315d21cb43c3907f153e2a243978459076a2b4c56e832b07ee488a397c73120fe2a7c560873315d21cbc2118ad3155e0aac0a2828d04823a6c8cd8ee692a31e4c3c3867a88930a341208ee683cb1cc44a8894d03ca1e4c3c3867b086f176c2f0912a83cb1cc4569873103ca2c2454487910e661c7c56086430f62112457484370baa2b943698b01196305a4934904f295a52ca572c7b111a623fc294870088932a24574843715ba1b5418a94db10aa23520f2c73115121cc41d48ad280ef1cc4569873103ca2abc5728a9f01aa1cc4aee8b090f7201dc58583a30e662ba41f6844910da213c0f28aaf15ca2a7c213877303ba1a9c09d835f047e0bba572c73100ee2c2c22295dd16121ee43998ae90e3e0fc4933818f10d221741e6831315a60e8c18a8add15122b945808317877e11d203bc7311582577458481e52bbe0c5c03b8ad290e709547b040778ba61ee432187310e662ba44398671155e1c7c1f6844910da21c443487ff10162174658875f084e01dc54f818f079a1574812834523b532c6398873315d20fb47e1894f8e1e1dca18bc7312bba2c243998ae912961d7c56983ed062d252e3c387910e250c5e83a8fde80ef1cc43998ae907da2abc4a5894f0e3e109c54f818f079a0f3c18b8293151232c465d948b00a201dc95048f58d8a42b2439c7b911ea21cc22483ed15a5577e398839f15a557763c987870cfd4cc61df838283cb1cc4560873315d21e4c3c3871f03ca19fc58441e587de0a343dc86432bba0bf40f281eb2661577641f913d10be21a41e781e124a1576e96992dd112e211248cd32b265105463dc89190891052e0a88003029557662d3857d0bee45642f355d7836a06e475055d188d257425e3c3f3178d57561818faeaba71edc3d68c80a4ab088c92a55cb8b4a572aaddc6072b7554163729504a9b70e74a6d54f78dca53da93bc64724ed56c601a9454a8871cd4a2146738e6219caa53c6ed294d52b62e794aca6831ce49a05325883e4c92426c23510994df6291937c895348fc25452eb88864baaa4bd5b129a94d667b6826d1e09388e9ac8f00981330247119496aba3171c2c7528d9faa3f147328ef30b3a574494690da9dd30b1477455d188ee4fe401d8e4cab9f1ecc2b055cd8c22571e868846ea10700ec840d44b08ed3d1e7e98ef304e23d7a37bc6f30dea1bdc8144a639dbe298c4c34edf8a52148c4bc4e7ba102390484182b71ce5115622a8edf1cf60adc7a355a38b1e257c29289beaa970a1c902886c9ba70b146e953cbaa96413a91ccefd277a3fba915c47f24d1406e780901b04e23da2834c1852466111a7d7c0632b913e2e72482bb1da13cf67c58f3d04e241a27abc5a1007e3d5a7d5ce7104e239627c6cf8d1fc93e3e77e900f04e23d927c6cef504e23d8276fc4551f5d378e6f18edf04fa09bc7c64f7f81c6443a7aac5c904c93bb691c95ac9dd71edc915866e8cd31edc33485629ca3381c7e982771ebd115672882b908a9394672882bf1dd93b8e2d5950e9bf737ec7938ee31bcd37ee7758ee304da37ea775ce2f04de3dfa771c27904e63b8a73bcf271cee0adc7d54e41a1020ae48414dd3857e0b1c7754db99b720afc1628dd29c5b38b47c78f5504de3902716ce2d1bce09c46fd4e2d84fa38b2826cf7704ee413291cd2392b45490e92892392b55395e04893ca9c7f00ec8f34df785820ad472b4de39bee378c1388e3ea4132e547bec4d5171d3d5e92184769ea3016c9044edf9ea209dc76f4f25847608dc1734ee18b423d5a76bc9810a4a297a716cee304ee3d526fcc2791bd5379676b8df91bca374413a8dd89bf338b413d826d1bf138b6ae38e2c9daf3b5c13f827304f23b8276bcf7d1dae09dc7924f7d84fa09bc7be55cb8b3a165c7aa506b8b32167c2d2906aab93172489055c784e237ba8b3d1670b4616947fc55c58082502a7c3cf9f0572407271cc8271c3238e46ea48279f0e209c7694f8784fa09bc7b64f339c3209ec6ea4e3984fa09c46f5488b911638e46ed82711be1222e4458f3304ee3b62445c26f04fa3e1a24ec88b0939570e70d8dd50572) (ReplayFast.packedGroup 6 0x267c2359606ae0326b44ec8643128a088426d8eeaadcb11ac23687272dc95bfe4d689d908d211ac31d8647099628eab7ec1ab1ea529c606782e4935b5bf47a949a5934a29c44d649cf882210344e756fdacd25ba2b7dd5f91d755be606b8e7aadef08649834a5986ee09a2528c5290a4a2964b788a509023056c21c8811260138b60ae8525252520364068daa9bc738b46f1875111155bd62c5857908da1b2c27c4f27871a3c9a8d4c227084a46a2b75c4230ee53d4e014801708da5baa791c787212929c62a78a709e2b3d4c78a83391e455bce95c88070db1547e3e084192a3e46aa4d2c5530a9a2692b78c6e12a05285e234846d0daa1b4c50b8cbd147d5bbe91f8a42addb1f0c33c56eb82ae13eab74d1b72b395b9e235846d1a4d5b9651387250a96290ab71c28d2db95b8632784caa47f067491f56df88d612cab6ec69d24fa4b4ab6dc3b508b155be1da86e3070607d488f4f1ba11a486a746c40b275530e69d5956f18713a0674083551d753a0678d8e8d067e3a0278dc33d06ae3c6ab6cc2d9086557c6af884dc9d6f085c2a78eb6a70f0fcc9c356d78aa6085c89756d5813e12b2b69c60307b20ac2b68d31710395b3e1db9401070d4f96234848527ca59fab66c5f50bee1e921cec52902b60e749a854f1aac653c2ac9c4112b255a6eb4d9094ad9712149e5c6ed27955b06b60904ead331944b4c56c98c6a18942c752f386024bcca1b56c7885a0b92b62d1910b1e17ec3ba56c38a025a5c27d56c1a9fe0c5aa66c37b299931ce19286a498db4bd4112820d022e02e484b4bc78bea17ec92b4bb398da2f1c5d9840b18e52f1e1f88bc6a8ff51fc55853d58aea4f52b5fd31108a61e92b5ed1972c595aee8ea96b98272413ab5bc1f70f161dd2ae5c0c305d1317626794ac871731741c58395071e3102835c42d05dd3d063cc878b0e353cfe83595cb1e82164c79f46c38d7a1b0c2c7519588424652b5acb3307522f7ab59c4db100d58fe3e2963ead6314a459956af89da59fa1c5cb5107162da2b56c41118dd5aae26484b499b31f0466c4c5d985a2d6c1d08c5cad530b4489856a78b961b8424456a583a65452b51c6e3070d06963e181a4ad431f0ca9e8680ad3f0b64996566f8b0a59bab4ec469090a53d42c7569b83ee0c3ab4cc7bf0d015a5e34b889ead2b0bbc04b82e6ad2700fc090817528215a463c487990d015a3e31782e680bb01743e5568da8920c2ab45c5fb05b618e2b44d4ad211a283423a916aa40f00fc903568789ae2dc23d3c523076205743d394d6ad0b193caba54918e9a5242b41c0e9061d5a06075864f215159fe370851c916b064445a567d8c5a19fab3dd16b091d59e610b854f0ac559de1df8fceaceb17ec16d914ea91f1f0c2f288b6a4035404af24e738442523a335d16f0cd5052e900814a923b247478382c11ce5475637691d4ace73f041a08eb0ace311fcb01566f853e43da9b3c3f9062a4ab49b3920a89c7015423388830f96138c9d3562dac5a45aab36c269234e019c3ba55f986860d541ac8eb49d773aec1a08353206d3aee761833b1d75429685291708383063c1ff81c091cb1544472445581ae427422a48b5842e153cafc88b50a75444e0088043008e444a9d5d3ab2ade56445d8566b85824ef296fc55925bd59a60749279844a49e2b33c4e926f5599696c8330acc7136492156619f2a3ecc1e18fc2acbf02946d4565d8b4a51b20c9c0450325596e21c815b101d59663d781910aa235e2b2bc6e72cab0efc1c2453d8ac622d429e56538f8e11628b9c73322e5594621195faac9f0d14784564d95ca480a810c2292041592e3e39484ac933d548d386809617038c26a8b0aa453136c9149162aabb0aa404d955cac8f0eb48e1564584aa036c321891b24fa0422b21c82d10ad5906136826f1c0d37e66fc8f5eac7f0ed4371871aa58b190c3db94db09b64b12b1ec7b729b6136c967528984264a22b1dc57d0b0a0cbca9752ef8306086c977431b824e0c6ab1cc7991f5e0e120b5c16b0419090e12180ae9dc308ec11b82ec903b12cc8ed84ba8493165c77040ad8072092440e80aca96f0eb4a5b563796fe0eac63f56358afa15d42f35633897e1272b18c5810af2179ab17c5830af6179a188c23b062158b6827908cac5749a4a5694a6ac5319443d256278dc60e0ab12c037036602d2b11c0210022055aaebc39304aa3d7a723d5d71c8e06dc7335621807611c2b0fc23301121f2a7a8c2311ea109461288910893b12749fc55e98f5e1834af48150ac3b29fc540831514f9586ea6d91072b5958660fa911caa031b1ca805617888619643d241a5a3a61a020d0c1a5034139e673c8756ac2b08a422b5613894212c2b08c1a70e7a0f92b07c6e12345227e23585ad113d57863c587892bc158362f28680ac1704ec28041a1834200aab04c4a70a85581e06684b28a97069c2a556058e6a1ce42c7560381d61342b00c5c10dca163aaffc7bf0cfd227e2fc858e910f227c443488d913a2232afec47f28c50c6623f848e81331a2c1a183188127024c04c90a8832704bc015408fa142023c14c81930f950c6e348831aabf71f0422c449f8bda127aafcc7b70ac5184e3a6859b0c2544261119108a82f110437187a49e4f09043068f268bbf086403c94168bb3177c2ec858eabef1ba428f531187b24c429ccc5a32731)) (q (ReplayFast.packedGroup 6 0x535a4bbc52512ed248e5a8860d16a9229632896388b1716942cb8f048b0f3d8c7fa82711ded15e601f85788b033dbc1388f068af34d5423b454ba0f63fa2269c0170e6e1cec2ec446d86864e62235ce471d5911a61ff8c44869708f411d873d07d10a1e10a8213128503f632780298f865832012c5530eb1007e3dc9248802f11ac2a5959d236e00940148733050e03f400f846b13e23f3c2c0834b0dde22947dd8cdd002e51f48d083d11fc2101c4cb428788d635544f88fcf050e197cace8d53069611a48db951922b2123207ec0292b3a03f420c9169236d00a61a586ef08d622942c58029138900961a586ef08d622944e782b3050e197c2bc80250b0e18e423682af1e0240747dd82c307a23f82236c46b09a5005e2bc801708da0acc84e846b04823c02416c4db258511b6235854a850f007c236858104d228b450f801f08da1604134846b069628b461c85d314da298437788a5124627c49058857105a0a1c12a89ad13c930e623589cf203528b6235834b139e179480d492380e25672236c34b1872248c1a586e308da28263e193c2930b1eec516446d869630e41da80fd08d211b465e89f108d626145308a0904360574ace854b00e210048344cb78c620b9a61cc9f108d63f3a4f8c46b13e129b6b78834a9053037426b88292a6d29a6055828d1cb92996b208df894bb36e46b54a51917249f448d4a4f8dc60e12525c7ad0ac1291e6fb8f8a9487136c3374a3582ae051473f4a21828a56ba1a5ca2106965bd2516cda72b1528862349631091928463d9897a93fb3914ae749e98f8252124efc6a709fd270620b89b293133e5477982b91fa925fe110963c92ef0574a12496f874a0ec405f496d9f2a3bcc15b8e6492d30eb4a6f496387fe4762284c60d1f49134e4e7899e88d700a400b846d09f6055c28496f12dea1424b78846908da32f42c58029065a4c94235838923520e5a235c46908da142428d95030f3211ac10284d312ee1e442a181590d9a5bc465e89631312288453680bf146a08740ca831506d621649e289ad13d1258e234846d0a12146ca81879908d6081426989770f22150c0ac86cd197a14a43d9896d12fe25a44b784390e560c54a26885511aa191c4d68962931b0e34a9f41bf8a9e085c3d681be8e5b1904b31450988da13e4353872d0a4a290c7a986c5247e26344b48a110a9a1eb428480fd12f30e7c48945098e4a1a9c2c585790b0e160411389ad0a12258c1f58421082e1d5c4af8a4712dd1cb623684f90d4e162c2bc85870b0225e42948a651ea61b1491f8a6913fa29742a687ad0e4a1cb44d680fd13be089c28483eb0842105c3ab89c1145a291e487828d264d290e2918525131125de5288976915f22bc2384a3f85de0ba420a82b094771ee4338466989aa1904334492188164c0449093468a131f1484a4435886a142443892be944f1b8c38b4a178e4a1ebc3ab4a118a4a25fa396c58b0af2161c2c0897914ba29a4392872c940305d48e24945928a3c024cfcf871e0125167cf82b71cd9117602085a508b922964f888a52aa611b405f96f109f61b144fe813b14223d4c4b4923f128a2802452c54b0482229222ec45d0f9d22964e7854b08d611b47a28f4b114a3cbc206840f28123d32452c9cf13e23c844e7846d1e9611ac7a28d051e76152c159858b0af200942c38d531e9a267c3e788a5282a13e44478f4f278245dc3b48eef0e0e1c3431c969f262258a24f8c9cf13e227d6780826d1ed127c64d691e093b31b8c1c049cf8a960acc8f149c5865e3eea4ddd41308dd26ce0cd83e08a97152c2bc8017049d26961a38cb693233a3461c454b8a963d4c235846d09f6074c259492388d21c3c246454b9e02152c82c93f910ee228c7a9846d20be11ac82e959d003e005c83084fb0f9e248c819454b93763c04235846d132226cc4cb89c514220ffc4f8854b134a4ef483349c588d64a1a4c8c9bb1e0200942c3846b06760d4c4ec93f910ee42844fa8991139e0fdcb7389ad138a0ab42a7906f23063ec24fac46b2dd2033c25949d9802e40e4a208ec493773c04ace801f002e11ac4ec89bb20c64fe44408823196e0cec1a9903b12463b1a4ecd59d003e005c236906527f222044118cb706760d4c81f89231d9526ee780846b247e26ec29789c501aa12ca4ddd59d003e005c83393f91102208c65b833b06a64104766892392464dfc8db499f88d611b47a2852f1e9525ce3e28458928b153479547538f221e1c38b455f8c0e390207ed70301fa293cb738a432dbe02944d6855f148e27644a280db004a161c11087532582041c2a787e9133e44f406a9171055a26ec14692e7144d157e07e8a4f069718b423584b081fb03f42af96fd133e1534b7740fd81fa181c2358753128a0d2c25a475389b6135c52396e11475157e07e86070f5a26b44ec9075014a0d2c4a280db04424c742b1434badfa03344cf40fd8f5a5bf44cf96e5135a276421d96ff2c0e48fc521854d01fa285c52596f1147e0d2c3a989171196219c2b1855f03c2141c29d434b935a276421d96e52dfe581cb7e899f247e290c2a680fd142e292cb788a3f08da1a9c27f813b12e627d410e8f2b069644ba07ec7ad08da234c48780fd0ea5581eb808a472dfa267c23596e11476135cb038944adc311a423596e0ae035bf44cf923f14861534b809703adfa) (q (ReplayFast.packedGroup 6 0x33449d87e5142e17c447289d11ad6111c434885d10e21fc411e932513aa072c0e980a5004e08e434e89db21d2278495689d323aa3652472c151135e06fc4eb80cd1276239405289eb12421ebc91988710fe21a74b0989da942f06fc11189d6924327ac4f081bf13ae02943f289212cb2264a490c9e1037e275c3d785f10fca074c066893b1976153443588f9237e285a472c0a50be21f940a881bf13ae181c49089eb0f5e29b44c9842f042a0d2c47289e094db06fc4eb89210c0e033449d821f13d617c43f28151037e275c215945d06961c7c4f0854d254924862f8823d046e1da431689e314da264c0e989211bd22742536c151135e06fc4eb862d13c617c405287e50356519c438880b141736ac4f0834b085117c63f28151135e08dc11d89790be20af24bcc23704764cd22f8c7e502a206fc4eb823d046e15ec2c4823b014a17c44f186390f7254b47ef8f971f6a3bd44ea83c51242264c4e88d6b068254e2490c0cd09b624ea3f2c151135e06fc4eb840113a117c62f88993046e08ec06684af12763f7c7cb8ef51fba3f6426b80910be612722f8c62d13d60f262a98fe282a308dc11d8151196e17c44f589d11ad60f244c989dd13aa063c0a8863107d606fc4eb82152ad602942238871101629b40dd45f187921d042f847558c0e55aa2f8c9eb132606fc4e8842d12420d2c4f043cd81aa18c477043c9941605421aec0cb2b2d0a5e2f291ac82a31d540a8829715ba264a14bc9d114da06fc4eb89d1080608544f187b91ad6112c43788ef10d22174436884f02a227744ea818f0e820acc4bc9539079a0d6c1ae83c90efe17c42d1803901120a5c41990a10fca23749e893b909b656aa4eec23d0476107474b497993a20c544e9823d047247544ee81bf13ae100c10a89e30f7235ac225886d0ffe25dc4b041518eaa06fc4eb89eb02a2264c20589d112f221c4434880b10ba24844f0834b13aa10b49ba8db913bf04ec1a289de924306fc4eb81910aa224844b04db9837e275c2058215031e06ec052959482a305446d3c9d11ad706fc4eb83a112c1054606a8d6b10e2232c4f581bf13ae24044ea83f30eaa278c3dc8151127649149ac854d13c2258429294a113b905464f5890113aa06fc4eb83f313c655ac303880913b6190426a81509ad727ac0df89d7120227541f994648ffb0354aca475593c61d540df89d713d62744202857b0b1a1b2c353823d004e08e43fe899312022754393897910da21ac3ff884f10aa23e48c4854d13c203544b083a11ad6274c8ea89d90dc62774b678977027650fa6b5c1bf13ae25841d0815b062a4f64aaf836b02762774366943f262d25e60df89d7268e2582480c23d0476106c4d947fd837e275c4f589d124ca24ec3fe89d5069625e44f047fd819e06ac0df83c1085a56523aac9e30ffa264c1c7841d0ed227540c781bf13ae1d543dc896112023556052956a94c318dc1764901837e275c10a8a61037644cc435844b074227423fec427071d1d560df89d7047a08ec1f58e9713aa0fb44e8472f884608dc11d968e837f24044d781bf13d6108c1c7c237047618dc17341bf871e24044d787fd13a6355439781bf13aa1c9c6b58993044e108496a89e30f56369c3aa8915121e213c42e89d1062a4f641e6813b031207626d3c2370476181c06a82ec9ad735ac4e8438f8ffa274c1c789609ad7258410887fd13a606fc4ea85532b190e3e1c789d092031ff44e981bf13aa24046b589d0920324046d389d0946b08e47b049018ffa274c0df89d513a20eec6b547fd8e5e163411b857b1b720ed44e88a350d961ff44d782411e111ff66aa8db9076a279c51a89eb0f521cbc0df89d50e4e27441c4823d047247544ee86d312c2149ca4f890111f21d54303815d1e4a1084ab58993014a1ff251ac961047a08e48ea89dd1b720ed44f385271aaa007400a8a35135e108c538893b010201e471a4a3592c227440138237002a090483f8a35132536e611e823907020dfc3c496189b0f1eac30687549ad70c546dc472f8e5e35560df89d513a20fdc1fc8d6b13d529c611b823b14e105f610c807902f91cbe0df89d5047a007400a8d55132627446c389eb0d5a279c397893b1bee0ed46d389d312c202044d7831500f210847104df793a2361c4f586ad13ce35544c982270d4e06fc4ea823d046e15ec2c4823913b20ccc4e98421062a26bca3489e30c721834817834f1e3136e611e8237071a0904785472f8f8a27ac11e82370af6162411c872f135e369c4ec964b13a6278c31c8f269b4f09040df89d5047a08dc1da89d3062a3bc26c3cd551ad741fc4c94d5593a225840d58027046e00540a281571cfe08f41a18e9c997b0d3c78a4c3987c207cc79183e2837f08f411d89c1132627440df8a6d828a25824efc23d046e3aec79b41bf847a08ec4e081bf1d2e0f840f981ff0406277c4f5899313a210441a589e10aa23b024efc43d002a42d2402d5f91d0506fe4e8823d047627044c9834b13c20644013801507d610644f5855112c2055c9808145100a22cc13384df13be0d2c4f0823d047627040df89928697069c1a54a61828a2742516c5d51359287e50487190dc60eda35bc32107d1001634580050d6d27c600b86c50f2252cc85649e587ce1e549a249cf87ca0f844e2c60319ad26b611184d50c82007a4cbd5e71b0e) (ReplayFast.packedGroup 6 0x78c33581ab28be21cc46a8237047656649b549df93de57e44ef8f0c93cf055c74148d5937226dc3d792bf0e4e063c2a9887110d221ac405885d11f236c49ba8757068a26c2439c1e30cd606aca2f8a371fc6063c0f18a4d042a054411e823910e6288c8ea8a670a9e4ca4537887111aa296c9e2815d13152356250905b0aba4172439c151047221ca335c66b105a288c11e823b07c2066c4d5815104aa078c52682391ec2100c507466b847a08ec1f0819b03c619ac46a899d080a265246ac15103c608f411d83e1033619ac41688d504aa0d2c2058a410aa208e47b548d5942a102c4cc466b83c6054446a82550cd5235611e823b07c2066c1f1871f105a0d2c11b8a15136a286c4cc82150aa22352335c239105a078c335838d076e3dda46ad6591ba24a923edc215254919ae11c82371db24ef47c041e382a208f40138239047600540f18a710cd6282c4e682550fb627044c78e47136210440a281571d251f6e0f18a71141605443358255047a08e44db8a6d13620c547b9466b82a2279c321857b0b12078c97b8a710c7208f411b823904761f6c1a589c1105a286c4cc8a23136a154420987ab0c1a3e2479a82710cd51f6e2bd858903c64bdc53886390fb605444f3864303c629c421d823d0472475450589cd12ba26dc4df87ab0e4e291c4e486d311aa240c2ea83b12bcd291e11e82391d29282e2bd858903c64bdc53886391009279e2bd858903c64bdc5388639046e08ec15e89c6905b08f411c823b07c60f843c894dc900b08dc11d82bc8fb708dc11d82bd136914e6303882c83c7054411e823913ce32dc0f1895914e6088426d87b7256a536c4c580790a4a591453391d51445078e52389e7196e14e44a981e314d60d2c518823d1302281403c83a507f2388471a83151439078e110815101b608f42bd82390b06282c2f38981140a01e41d281e31bde276412a8a1c83c728144c085830af6179c0a8843b047a009c11b801522360ed40f18a1d0276055c0ad87db120206545184539948e279c6f18539129a20145054ded84aa175449348058a9a1c940a886430f5a08f40138237047600542e989351c8a24f410e866b0c0e0bb405280d5126e055c0c88145100a39e2335c66b25f114e64f38a471bc637b411b82391c8a14e26f6c553126e03546f44de382a2190c3d682370472036c11084db256a4ae49b88ded014a4b0c08386070fe2378c47989da9bdb054406d8643046e08ec17686070cde23cc3f896f712fa256c6f4c22725d9374630380a505d9291e00e80150101279e21e8151046e15ec2c482390476291c31c82bd139a24e44e387ad01b6088432184db256a4ae49b8898f1386089c2ab819d13ce07645a98e38948f054411e801d046e08e400a8e41148e273449c8e470f5a08840408de91d1a26d412a8dd11bda0cec4d84e8d802e163411e857b0b1208e42c191d5137e568c74689cb1d2b0ed44ec4e8d82ba1eb41d886d329824d443a78f129bd3054411e8237047237c46ed8a0b04aa09c42f289b5139247542ef89be948f37a45368151047a08dc0118239047600544e083e307c2035c3c881fd148e0e1c746825514453a360a8841304aa2662720c23d04763a3449c89591bf2104c1fe8e409d1b08f411d80791c8e37e47468a0f14da10344e089aa9d1b104c2078995047a08ec4e08a6c9c8f16342bd85890b06257a722c23d047624f41fc84111c8325044e089369c6b15ec2c18a0b1c4a0ed42f34df9803a08dc11c80151dea3d840408df784de382265bc237047632da6f4c2b30046005496b80d712f11d5605287549b7309cc76e4da78baa19c26b5c22100f220a24d4c95b0a5226a256ecadd1ad626dc206899a9ad70fd41fb898e95bb26c44f783fb132929b653689b113de0ff45074a6d94da0fe420789b694db27341fa8a36942f08f411c91d50b1a15ec2c4858313b2298a505c237047238e24f3c5d30ce223cc4ae87f12ded21fe3db864110fe1a724f1c2b3046e008c11d80152df127864ac88071279276e2e9867093af142c4a449d581aa55aa4e8c6391cf506fe1e3836506ce47fa0a8c151047208ec74c81be88974e1c6e3844a93271b341c341bf82a206fc3bc89d11326254c4e9c4d714a9274611b823902a208ec00a8e95224d26be4b885251479264e0a881bf1277136c49d4961a48a092c49dc4d5128d24862a9824a91cb135479647e5847a08eca2d467987e626da1f8c679131e0fc44db467987de101c4cd45f1937229341fe8a24889725341a5894086230eac92c41bf81ea196c188415182a2264c33c844b142e1f940df89d70be23e0cad2854f13c212cc25d84a10c5a276c26a89e28be325840a88679004e005429489e70d8a55f20a8c92113c617c433c89d11ad61f940df89d7142e111c43788ef10d2217411e932513aa112c0a889af11ca181c3b089d313b64a5c40489e112761cac0ca84db079e08dc4f5ce6b056e3bf24e9c64109aa56aa490c6790896497a33cc5f102a206fc33c89e1069610aa33cc9eb0a9a27ac39281bf13ae1ebc3f28a17210e21ac47c85f102a226bc6e386070c1a278c49089d128ba46643c9867913cd24862f88151037e1e1ca2e48e582a226bc2258237047639ea225ca170fca06fc4eb87bb11ca44cc4358da7089523960a888e5132602942f887e5037e282a472c1bf13ae)))) (q (q (ReplayFast.packedGroup 6 0xb2e11e82371de2061c1f5822d059639fc1af81d30d161684725881910ee51b2165c23d046e3bc43a08187045a0d14090803f1e121f2c3b488dd1e0e0b262ce8610838705444f7828d1361062e00e8237047208ec00a818b1dce3d6c0dcc26f010237fa0c5c187084e10941f581511012062c4dc89191379062e0c384251012062c1208809044a1efc0c3842507d605440dc8a3925a620fc41b82cb0592181c0dfc0a5097506e611e9325030e0fac0a8932910d221ac89e883725a60b2c1648a290c0e029492a8a53033a424c0eb418b830e0fac0a889f3123227da0c3c151047606e40e192e1037e070c0dc818b030e054421d823d04720f343168805255e06541c7893901b608841f080a507e626f432384d70d3a204c3f48159227a21741c3891b22020d944da43f3837e4a740c343e1830e497c0df43c78c5a12da1c7c187037e1efc0c5862d222e008c2c48809019a12b425b41bf837e062c066818b037e089497684b3037e062c0118589101212b20dfc18b030e41fc11b823b07c206e41f9838f0386054421d823d047208ec49c89c71372036c321821f0f7249447cb8f6110d20f141e387d5037e234c0ac899313690e3e0e181b902a208ec97041c3837208f411d81871d2e054411b87fd12820e3c4db81c3146214e4512866b057a25e47cb821f0c0e12bc148828f0e5a3f6424e8fdc838708f411d81871d2e070a3fec18b047a08ec0c38e97046e03343fe8a61136d1ff60c580cd12f206e60c581b9019a06e40c5946126fd1c8607590a8837306e439087fd07de0fb465b89b0900b061c3df818b079a18b488b89c28ffb14e439081b9196e26e41fa89f28e4308f411d81871d2e06e40e1c237038626dc31682bc85db397415a8e4a8387062c0d5823d0476061c74b82370c5e070c17645f180f204120dcc18b030e41fc0dc4539830e41fc0c541b98be208f411d81871d2e05440dc8941146227bc10f864308020e7c26d89b711aa56b20dcc5f102a208dc11d83ef07da24f44d88a05037214e22f8c18b047a08ec0c38e97144a27cc1fa87fd137114e6111959505ce029429c43e185ce18dc0c342f3a65244fc17f41b98f6e28120c6ca25031e26720c5c18b030e18dc792818b831608f411d81871d2e054411c81b9136e263c0c7821707c20fcc7b083c705ea0bcc2a489b5031a26e48b48df88a930c544d843e1847a08ec0c38e9715b906360a8843b047a08e43dd932910e221a40f8818d11a506e60c5823d0476061c74b8151051a0a3c1488add047608dc15e823d030e3a5c4bc866b095e18b47ee8fd914623f7c26a849c8317061c011801507c2062c8b4838f01ae263c11d8f971cba06e47d043f18ba6177a0c5c3e1047a08ec0c38e97071e062c4dc438f871e061a1f0c2b3047a08ec0c38e9715ba17c20f1c6430f6e45c441e8a4283170fc47cb418783c60f840c389df031605442a48553133517c611d8f9683c705440c581e30a930a3411d85f11f2d0d9e4a184d71471078e0c581e3030e28944ef87af07c217c4159857b0b120d9c31c844d0e4221b4438819d11561fc49bf894112f2054411e8239014a12bc8d7869d0a8a15242ae8a2909d21e443c99179099628ac102933d070e057c50943e18be23f8a0c3c23d04760f840cd834b13be061c0c4c5531009061e11e823b07c2066c0c589b3014a061c4ef87af03120f8c38f85f1046e35e44168607057920b6952821b12b520162a689a2830f061c4d94367900a062a0c3c23d04760f840cd80a503c626744ef834b148215444168a1503120f8c38f85f102a210ec11c90351f5a3e141b382f50f5a061a4d9c5f112f2062a2f8c9df03160acc0f1823d0476102420985f1136626724efc18b03c608f411d8a4d13be0fbc2038a37136626aa4efc18b02a208ec51a8255144620b49708a3691ab21bc47788710fe2054411b823b2b563744a3548d18e3e1c9439394ae8e471ebc65d92bf126d19e630488188cd708dc77a43f3847a3ed20c5c1e30cd6062c1f98a4d144a23441fc89f287e719e4538866b07e519e60c5866b03c623544e689b7127219e43d7821f0e4632ea46ac1e32b2a234406a945e91a308dc11d82391ec23bd47cb8f8d04de17cc0488e0909163f7c7ec96331fb521ce2928a668fb7088c10e89708eb30334067898e8cf319e44dc418b8cd6078c0c589b907e727344db87af07e6088c994872390e221a40a8843b047a08e411d8f611f2e3ed412a82f505e60f144da938903e206363669546831719ac0c6818a8e4328dc2a68a2e831b078c3fe945e8317062c0f1818d0ffa26720c6c18b031a1ff44d5418d831619ac994887110d61fc447c818d2b2a03540528151133615344d180cf126e036c971869d09b626844d384a10c6212c20c6c7af031619ac11b823b031a4e843ac41c381aa266a0c6c23704761c9c4cd80d505c9062e33581e302a208b40d5945f10e623544f381eb031e06340c58a25125e4afc2a98f8310da21c4434886b109e202c89e88f903861dfc391872105fe0bf412a825904ae0a6450988331062285c00688d1071227bc12386b1028e0d7a0e1c7af047a08dc11d87db0eae181c35382ed014a070c09d89de93cf078c33581ab28be21cc0138237002a282c4318871122e4afc512872726ea1eb42a98757143627cc1a189e694370d144f94a0b9016) (q (ReplayFast.packedGroup 6 0x4862742c01725e93a0600b94b28dbf005c36f4437802e10da2ecc0170bb1395600b94c69ca7005cad14e49802e533a150c0170541391e00b950c9c8b005c9c04197802e065a720c017208538d600b93849887005c6214e21802e4dda6fcc017267537ce00b91909bdf005c99f4de3802e3ffa6e8c01725f5305e00b8c16818f005c0634db1802e43926bcc01723d1353600b91d29a03005c87b4cb7802e4572641c017225529c600b90aa94c7005c84b49d1802e4262015c0170055163e00b858e93173024120897d999a02fa47bc5571a7e341467f8d011a0612fc641484b802e01fcb46811688db005c86286032a0102b63a58566807b049c11b82391c72061c013801d0476005401e80ad1e0a3b9c73f8f090b2a02040ab80f90356074c72580891dee112601d824308ed02b60938237047238e40c3823d004e007400a844908da262c1388fbf205202040ab83430b4603e40d581d3015a39c2236c449024e08dc11c8e39030e08f4013801d002a3db47ae8e8f1ee216641a1808102ae03e40d581d31cb202b604482b7015900f611b8239203625f40938151047a11b412a88f7007a09c47df902928de168c425918108ee3fd247bc23d046e3c147788d4d1e1111b60a8823d046e08e411d8ed31eda3d747ad8f71007a1a2c09093bf0de211b447b828d28e925f609d8127047a08dc5388e8504e221ceb278ef0824f08dc11c81272445112611c823b1f4609c47ad4127846e08e411e812707764754147901a879b054411b823b139202fc2248a32851f16342bd85890b06298a093c6c500bb061c353858d004e007411b857b047208ec00a86cb079a1c1c71c901b010203e40938f5b1da60174747815703a63d8c72c965d00820adca25405d846e08e47698f6d0b3208f47ae823b1eb6406c4138151045a00f40908341125a283c4b2816f0a4a27e4439847908fe27dc7b180e31b024ef423b8841051e017443b487384724d2c284c9ff0a9a3daa093c15104aa08dc11c8e39002a00740408187004e14240ab81cf03a6049c43983b72a4a28ea439c187046e15ec2c4823b223e10844e889b48a13054412a8237047238e400a801d0102061c2bd8589047625f44398451223e27b4511898b028a26642108417024e26d431c8a13143a0a34284498b9cfe09c47574873846e08e471c8015003a02041c4818707d608f41db87db23aa28ec4d7844710d623e44399525019e08e411e91d5030e0fac4e0825708661c7c6c381271dad25f61c48187047a08e44b2896b1316475451d83b5135e244c4be834b085a10ac065943e9603061c4ee842713352b7601e846d8d1611b2538c23d046e08e45368ee506823dd2536c23d046e08e41ac8ed4907b20f488842978f860a5a533c41b02ad299672482bf1da12136090868b10990b2e1c982ca86cb0d944b583a513d90d961cc838d12c90b2e4b58525143100160c5836505960acc0668127044a061c2c6823d046e15ec01185890b0620244f5881d069610ac36587c7223a13e48b383bb0aba13a41b08ff31e063ef48128edf048200124f5c2370476251244dc3bd072e25b2093c0cd0bca08940119461024e27ac95187930bca5a840eb84f7063f151c40e412783160b2c1b28a650bca0acc32f80f9030e163411e8027004608e421583b707820d2c1b091d509ea207425e84dd1136227408d887914ce049c1208a0f0a9a27fa093c237024e11bcb1085971ca9049e11e82371e723c3c0938691063d299e11b82391e7a4fe4238803b1ca529962f2823714c308e49114a438f261a0251dc23d04725a8a402c577100928b61d68a2c946b190c51d4991888a264250dc3eb1d01282e205965893d71f1c81049e78e621daa4efc2232c351cb604b872c938351740c345398b1a14e235bc19f0d6d26ce3e296da932750f467942498b4a09224bcc7c721d9256e3dd95d29233005c178815123c9235621c949c906b1b94a7e482d89b24a02402c57f2aa11ff63288df28def0e2437b472daae25442335c4112a55152611988348a731b9c87c449d8422455a1f6c3ed2b210fce506948686cb03341b243e194ca3b4c77982731ba90f362c6857b0e1e1b2a1c7d0fd1df90d96165823704760d764f58f9a8597061c1f58151047a08e416591d506ba26d412a838f26520f341b2438f82a208f411c91d5136a0954434913d1b0257f44de42cb85960e3c1ae8151047a08e44da8255079b15247ae438f8596061c1f5815106ca4ca4436885506ba26fc4da825502be0e4c8a442cb8316061c1f582cb06ca088c994887111960d744e689b704ae292c1a5854d13850d9611e823b06ba26dc4e089b88597062c0a8858d046e15ec165836506ba27344df89b90f5a1c9c3e3964b148e40841c489b112ba272436589bd043a057436986ad01c652fc580826f1e110d960c38257084226ba165c3c10316111411e82390596032ca92838706fe1b8c1df42cb8856061a0c5d5330315095e00b823d047247542c6857b0b12160cad1418b830e109c11e93250316070c21283eb02a208dc11c8257137224e410f839f088e21c43f882cb117201c489342cb830e109c3df84d7249e26f212bc187084e0544212823d264a062c0e1865f07d608dc11c828d04820a44147892f144a2504769821f073e096412b844710da213c1658ef686bf08dc11d862d1cf5) (ReplayFast.packedGroup 6 0x266c580834b082a26ac4ce8189049506360a3805703c21f440c383eb0af6008c11d8015052606344c7899d1336092c1a58189135618b422a418d8442061c1f58151031a0b3405592bb0fde232443792b9265229345128733295d06360c383eb0a9e063412589b887971b143b5435fa26657b2149c02303c2005406b814700ae1f440c383eb046e08ec1108293131e266c1a58419134626ac2af9352852708840a88293059a02ac95d87e90fde224c46492b906be28a451b92dd092e0f1a1afc1870696106453742cd936e0d2c4e142938442054406d818707d610ec0c8854f031a26dc4de892b0832191c4e689b125721eb49a987250283225492e88c31d9a3adc2f688d30d6205020c6c221030e0fac0a880ab101a4aea0a3c05703c2061c1f58151087624dc4a389291282085c0718647069625340c8854f00b224e40c6841912b224f495c87ad26a61c9444a925d11863b3475b860f0c16234c0a0c6a914da126c0a381410b763d420c6c18707d6092c4a14059869625342a78191030e0fac20a89dd1286256449e87bb221249741a88eb680af07843e8818707d6054421d82cd00ae24dc4a38217031e0f2c07189432b4e4ca412588710aa6153c44b81f112b2253496e92770a1a1cc424b835e80af0b3415981e10fa2061c1f58151087608b406d822100ae1cbc318956b014a041c3f487eb0fde44f44499133119206340c78543257236ac3ea81bb14b624cc0a3814125ba49dc969805905261a1a0c6c72f044205444d089ab19ce1eb44cc8565148e26a202bc1e100ae50340c340578442054406d82cd078207843e8818707d610ec116862f0a8a06344ce8931147227ccab580a5020e204cb6e87e90fd60a4c89e88932266360496e81bb1b56015c0a381410d0d15160a8818707d61eec6aa91ae8a8708b4507892d25790f2e39789e0859b0b340f0818707d6054449b89471272085c0c7828d2bb64b4c24b8845107e232c44b93c510be49dc94d87770e3e1cac2b2894d0a1a0d7e2a184e912910b3601181e1002a035c1e087d102a20d7c1668995038626c405596dc86bf054411d89a114d226f2166c187078210c4011801501ae009c00e835f131e055c4ae8081028a01e46e241e1830e054411d82cd0842105c21281e1139a415451b41e1830e0b3420b84210fa207840c384170842054411e8237047215144f789b7079628ac8ea8a1304aa090476943cb830e105c21084250a8a28a43d6801d0b06140c244867307961c7c3928a2f02a2191c0c381c5092e1304291848d0bca28ca339c6d30db628cc5238a128797054432387ad044210ec46987e9079515160a8823b0a8a41544de45458e4e1eb40a8843b047a08e43238545108a235c969828d0ce626fc8ea8ce7136919ce2c6857b0b12160c36986db1396291c4da454584421fc41e5c9a70b2107860c383eb02a210ec11e8239128e24e44a0893d0c8e1eb4393828d25a6211441f88431196225c42f878524ee0f2c94d831503c224fc2b291d513ad0b363e8818707d6054416689471286191c3dd95a72652092c4388869112e4b7493b8497083625642a6894d033a0d2c2a2894109d2275c9c4441b830e054420f84270ce6250449c925512990b3620d89d5030e0fac0a88a39149a107c2138a2513720a34aed92d3092e20fc339885f059a290220dc15101b608f411c841b04421eb44ea8a39142a191c8ea8a3d1462159441488c3104e56a2518c239047a47544d74827846e08e4413827304ee179405b8a4893ab061c1f58151265221c43f888b9134f01c411b8239224d106e0a880db030e0fac3d6841b265221a489e8ce7062225d220dc221030e0fac0a88a39134e289420d834b137229049b893531186232489e87ef25a60afc34e49a787821d040c3842b111f18c44ea47d192a61f444d3815114aa191c0c3843b111e29cc3d68f0b148a108420b89c714621c9c14692d3108a210c46588970f0a54dc6d792770d9a142c53584792696297a785ca55111e29cc0c383eb02a2569c994824b10e2153444b8a6b25ba067424b854509d23b5a447c18707d60544212841f084e291451889c726520a3499547d182a2254c06d8a55030e0fac3e88a73111e29143dd93291e1646bc43889c7014a225c31b924725b9223e0c38151084610644e38a3101565b8a3e8c18707d64c842a980ab0496271c5228415140a201c51846878fa2223c9e0454982a2191c4ca8213141e061c1f5843b086610b44f982b307820d2c3d792bf13fe21c4434886b0e4a15446e38867112e44f446988f90eae166c912927725a616ec34385489e3344f415f92d29e2b48bc4a04ee1833a3b82036c5a70c7101a603680689e1f178c2ee858e89df13bc27c4f0d8e621b143de89e7119a13e491d862309de163a785c0ab22a93bbe60b81d69dcb028430282ac9dc308947bd4a1f8bca287a76fc2532362171469840f381e600aa76ecf1d1bc504461f4820d0602044276ac4e92a364c5a768d37911ea1b148ac8e4121a53b360c882170a7939f626d82211cf93b2e3cc878b0e293b1e2e2823908d9171e2d8939f280106962e39160802f005c0d24ec5802e5b12636c01718d91b0e00b86c29d83005cb644ebb802e59ba756c0172401064e00b81929d2f005ca804e95802e5812749c0172c01068600b81a08617005c1854e8d802e))) (q (ReplayFast.packedGroup 6 0x15602a8199028e054411e82390b06049c2e9962f22361c144ec8057143a24fcaa482210c860e7c00f41998332061c3b48583084610944f181272c5e446c5238057136906660a381510b1a08f42bd82390d96049c02e85d313b2015c50e893f1446190c06d87ab0ce223cc3f896f712d5063625084b6820f088408341898f6e19c20a3c23d04720154093962f0e1e1c141c08057143a136c49f405782a208e45d54055801a193c01481870b1a15ec8bb95ff0d950036006805709ae0152047cdd52562381202dcf5d1da60d0c7b84055801a016c02a836712ea009c00a808f028e055c4d0814504723a3c11b8e7f003a008c2c485831d464fe443b8883214611ec72b8ea51d4e122425684e909f5051e0c381510356105c0f0828d1451023e0c3823d004e08dc11d80151dce3e4c1a08e9b02ae3e840d581d30aba27ac0f0405580ae015400689d300ae087c222805b001a061c1f5808f028e0e7c0c5844708562704435834b0f0e1e4c47c867f0c0e135c3dd8a5b2672294a0a3c88f011f015c222805b001a061c1f5808f028e18c426b932910e2202c1cf956b0cfa02942e985e51b56295c529834b085a28a43df87311b521dac2ae86a715d1051e02b800d09ae2682047c023002a035c2228187086610a40118589069612b41e3405b80ae003426b89f680b315440c383eb14161d546e34057927a015c02c895902a2251c323800d030e08f400e82370046162411c858300b625041a58415095a24e41208efb1da612fc12a8ef9127e4754244405b847a08e402d893f23aa291c0a3894912ae23fc369934c80b7054411e823904aa0c547ae405780aa254c02d888f00b6250c02c8959128e01544a982231272250c3d7805712820d2c3f2894d0f0e1e4c2a689430f5e061c1f5908710d623e49c1844a80b7250c02c8959128e061c1f58151126e0a1c02d8939085e0d2c391894d10d215445058f191b8d016e49b8287128601644ac805512a6008c2c4863100b60d2c256894d127a1c942a8819118ae1ebc0c383eb047a08dc95b8e7907121a9c65e4059928e01544a9800d030e0fac01185890f7e18b425d84b1014a12b41a589e712821a9c362893d12ae1ecc02c836704460e8c02b9465127221c4213880b126e19f46d485d30aba4eca02cc187004600543978cc680af061c1f58151051a4cac8434055927600360c383eb02a20034321805701b601640c6805480b3088406d87b70c86226444988470fe623a49594055801a016402b8199044205443db864323d646f40c481af00aa3bac94a85330a6a092a02ac151059a126424d846501b608b40f191631cfa4b046d988c3005e01542c985b71166186486e88dd0e52023c271853a83c714cc29a822102a2036c3db81e3256a53520f1c4790f6e0544321843b047a08e41498671214e23cc47486cd0a164f1489e815903c60bfa166c49b0442036c3db864322e25b74422913d11961fc4474967902124e2c338802f0b264fb20d7c49700ae088400687b702a225fc96785630a6614d40d780a524c6092e23c81510c8610ec11e823927b619bc97488f30d9a142c9e2815903c70da41c3851f143106be149887e8313015c00680590312054432187b7059906660c3815114b628e42118425083226f44d0928914510626110815101b6061c3f881070312296c51c8423084a26f405589a08313088406d87f1020e04243db88cb0ac6536c21d91eb237a022c0c4850d03e206bc2aa88bb2146127c9e081e28313036c321818911d244f48b882ff2782221487741898c864e2c338849f110a4e9a02bc059001a1edc0c38151128e256402b8943084a108c20c89371272250410b818f051a4b4c42288cb112e4f14a6a967924ee0564286894d08f22524274851a80af01644ac894702a20034321818707d625849948223248621c4434886f112e44f447792dd25a628d424b8593083624dc02b854f12824f0414690a31c9d016600687b702a2190c0c383eb087606644a3805912c2569c9948223248615343a2887110d2253446988970d9a49dc23c850b2696252202cc1511286062449b92b9119223bc85d893900b224f44038940833300343db81510c86197c06d82210332092c337929511e623a43f8913d05e65bdc01e910f2c5e291c4b542f382a228e45188ce71429092e125815104421edc95a92b8849718340a8864301b61edc0f0824b059b49d4149c5d30079092e304860d0442232c3f8889726e20424083802f23d6022c3f041e1830e268451c8421137906660a8800d0c86036c0c383eb031b4ca4179887110de1fc447788b904ee28d20c4c18702a2108420b8f151271051e11e823923aa291c4a4893512ae149c36983a9293d05067588e9d068639fa054d62f0079016e216818680af06ac0c383eb02a208dc011823b002a256420e841901ae24e44a1855f185d00363e881e100ae051c0c682b302a2036c0c383eb0442062412581410e5e10544f78a29146e191c2a992b9112a230c462913d112644cc96e81992642360405380a9125e0544116805b001a20cc8c192d2828308840a880db030e0fac21d893114722894323834b13ba290452685490322153c95c87ad11a205049a9424b830e0fac0a887bb04964ca48d785530a9e21c40528897052628a451b92dd0c5e491a149c34b13ba29ba0c4c18707d6) (q (ReplayFast.packedGroup 6 0x1e7c3ca820b0f1a117476f8d310b521c3c8e7848f00c639bc66e83bf12f23b143ba86310d2e501c232822c88bb082c0fd845d022e126a25bc04502ad126e14885590ab645ac246849b08bb0a442ac855b22d614041e280cd239a123a1e2c50109f204bca8a434b8aee078a164c2c9069633ea164c2c90a02078c2bb915319e90b261e2829104a608e43d187950f1a3b7c698834b09ee1a5c2d4870f199e163c36591cf10ea17a430f87410cbe21ec68488df05910f162ac855b052245ac12987a30f2a1e3427c84fb1dbe34c41a585a90e1e473c47b848f280e47349268e6e86970a44129834b1a610ee60da9206859b15642ab855b0032006ca0784ac852b0dbc1dd414b807e052a148c2910529053e01f87f5029d0a463cd8207059a13ec9f0838705221c3c1dd42cd85220b343ca820309ee117425b8049077212bc67a83c51b220a1c11693f92806005443e87410ed218dc45f855507ce06ac30d43c5859a0a44387845d077212dc67a8049078a142424743c585221c3c2e18465052218c488d43b9896e012422e829109ee1c3c16687950f1a0ee46778d0919f6340c68283c50b3a11bc43b887b1106237c2858cfd0b86456c258801919964f543a087710c32074c15980d68773117425b850d24fe0ee2286c04905221c3c105820703f6080c3cd80810776006c25883872a2a501ca01801d13c9142e28290ee877312dc22e82910e1e1e54103878d04061e6c28585c322b612c400c801b280e332c2c293d50ee2074c6249583233e555c1dc450b8092366c68b826f19561426040846509c7006cac344b788ba126a24fc5fb0ed20b6431c449b88fa155c2ad881d091e126600891ee88fb155c2ad85c322b6006440e44658ab2262a22ec20b03f6045c148845d0962332c2be879f0f1a19fc88d445d85221c3c3c681fb08ba45dca0e445d8e1e081c3cd86992949115601c9398878f040c128429188aa0a541e385a7059a13e40f193e10afe1a142f386ef1ace33d46a182911ace33d41a18d368897112c5ee4455852a1794103879b09f24f84a52444b8a9a2f8a1e6c3cd1a3609bc65743cd879a32941378cea879b15641e643f19a420fc468543c7878e12c220dc5a306864ec21f8c26f19650f360208343199a479a1e3c4bb03c6161466543c58bda17bc67f940719e10da635c856f10b50a561668d0f052a357a1b3caa30a9a2a7a166c2cd069748842d585590aae0bce12780131b290b3623e85590aae14046ca85b1273d0a561388cf482e335fc657817119c90a4e896866c852301048f3428d9aea14146b9428789ee368c2978da4845b34146c88d771b4a11746d141e38a02367427c41c38d4a163a0ddc6c5238d06e63df924a835f1b6c7a4418b8c3e18a42c7416d8c4618cc36f41478086206a092c43d0f8e1a7a07ec3892c960e5a04cd3cb00b352b493440558bca01545b9852316dd01562928c86803b04b4b5240158b521c3c6c7400d847608e40a880550132283c006801513da09547ad81c30696142200ac23d0472475402a800d136205440a3858d047a009c00e8237047208ec00a808112ca01e47028dd51bfe37ac12281c3051a0a4412c8a75069613d4709400d80aa02645078147047a007411b8239002a003402c89ed23aa291c4fc80bf010225943d483f11c7101660a8814700aa007411c801504aa020446d8964801b015404c8a0f02a2051c06d800d030e0fac11c89f3043e1ebc65d887110d244f402c89ef024a0d84aeb910f077203f4502412580aa02645078151028e036c21d823d003a08e400a89ed024a05b417a93890d9a0e1c0ac81f1010225941e280791c0905b600e8237047600540dc8ee6824b08e411e89ed227a283c496815101b610ec2c6857b045a08ec7ad8f5d12360a541e286450faa05640928a3b017e1b2c7b8868b1b421aac40b4059869624044ff80591329026602a8099031605b449e418b830e109c4ca416d813201540068187132a10940c589f3140a1ee40dd409980aa003449e809902da06bc502409982a2015449e892d0356061c11e8237004608b411c823b002a035c4d889e3264602ac5348769048a397472c8e631cea0a4412a82590d16205c04c41bb888a26c40c383eb197621c4434880b10ba06ec4ca842901560d2c6d589fe837726c40a88187083e27bc999929913fd05b60c3842313e6109c4ca863707d6499c43887f1101610744f7818f043e054406d843b2ad602940f881bb020a05b44b241af8f7e18bc85f414780aa24f2054c7410865016e055931e80ab02a402a801d002a020414381af00b6061c11e8027046e08e411d801504e609bc0a38f091dce3bc41df83451cfe055c0d584170842074c1e681e30d5e040c044844922a102a600680fd015105ae3df967c815302a449a805502a208f400e82370472005404081af00b609bc12a8f01127e47542928948815305ac0544287847a08dc125cfb920260d0c77e41e3847a08dc0f0ce4b1cc60d0c73a41999ff20d0c7db405b847a08dc11c805a82d705ac02a801d002a02040d78079033106be11e8237011d066611b82391c72174c0a8898112e2190c10f839f09b6007a0b5c01d002a0204523843d00aa061c1b2814708a201540068187004e007400a855b091e11fc280815703a607240b584c90965051e11e823700af3f5c77983431f65) (ReplayFast.packedGroup 6 0x1d8c34d493d903613e2494c187125124eeb4e916a8ea352b424842a98b4e061c2ed87c70cea1d4208bc229022d09ae021806319ae025c2be826b055124a66f783e68efb36f438c85ad0dbd1d462dd858e84d7061c015826b033e0c844e745d9825a00aa29dd1410b564a3a00bc6290c3e176400b45118e961d447f4450f918e230c45588b30a1e14443be81e90a7521ce49488729273033c0668d06926f0d341a88f08926b3a544684933869a3bf2498d5b3202124be77e8e6b05823f7a496c1f90412045a495c7890f3219fa494c3592ce5247e7818fa10572408a480c2b322964cb44b648f7817a00aa478c79d0f1e1c5a297ce970a5d0d26325834891bb443425648db8c8e0cb2468c601095922feaa5844e89a710fc269853491770d047dd48b983be49b48c748a797c62e1c4b48bd691330d4c1aa8eb0868f0d1c7e183531d3d0d1e1a383351f6922560cf802a911f526488392a0911308943174885adf63a0a43ace930e05211e8dd85fb096920fe274960883470a940d192ab0ee920a61e881de904f01ac033820c903704e43518cc4878f00d41e3455f80c201f402f855e902f16946cc4813868a51ba406c8f122ea51523fac0450f091fce39984190edd1fae07a91f68fcb14a43d994cb21820e723f0c5d507621bfa3eacf09205209f470e47d185b2538a3d2c63124791e8e370871a82231bb40b48cb12d7600ac71081a30419000e0018110824b000c0924069800601a23cfc0031035051e00181468f37000c76341a5800606923cac0031ddd1e360018ed08f0b000c85a477780064bca3aac00329e11cbe00196cc8e53000cb5f47238006533236bc00318d91ae6001955c8d63000cb3246af8006585a290c0030a411aae00194388d4b000cab1469f80061a7a34dc0032bdd1a1e00195d88ce7000ca0b466f80063b22332c003289d191e00192d88c5f000c9a24133800604ca30cc003182d183e0018b528c17000c97545bb8006313a2c6c0032419157e00190d48ab7000c48f4559800645622abc003196d155600190c48a93000c87f4545800629c22a1c003216114d600187a4841b000c1064533a07a3cca0cbc225032d14be36f87168a27000c0e390b48a1b133c964446d800617fc23645098afe1a6c73783868007000c6ac45058dea479a272cd8b26c1138633390d689570ebc332449f89c21b5c289449b80c6401a23ec40b221111960c88eb687e3123c2e185e6879b15dc2f3434b8d1215b20f1c5a103c50d2630f867e859b10841df42c98b5a127a148c0631af50a36169917a850f0084157422d950e148c5464207801e464a101c5ab1aa107ee61f854d1889000e1a580031abe09d469841e3868a47c20bac5530a9a2e9a0b8c0790001053615c93b880070a4410385590f36156c1a5800302e205d48b5848b070a07ec0a684f72196080c11693f910ee046c13c8cad194a078c64e422d84da34ca0f1c363066a0c6a0a6c175029a11f42458003069613e416684b103c643cc101cd3f04e6326a0f1c17503c61a140b882910f36081c2ac855b22d60e140fd848b00060d2c11f83f1079a14120fdc5590aae11920bac0031a8905c6001834b0ab2155c6ca84fb023a006c9f0814d1b1a338c6b98337045a366a0a6c5590ab61172001c34b0522081c2ac879b0aae000c9f0838303f6365400d814d02e233846b88175066e2d141b195f31a2905c60a685590aae07ec6ca811d0a02000c9f0834b02e2336c0ba803f10ea08b41a68349110233dc6b687f927d205240da8cbe82e307ec280834b059205c419b83350406333a0b8c14d0ab2155c0fd8d950036047414882070f36000c9f08383069605c41168ccf2be633441b18b4502f648dc64b422d82ea082e01f941082e305342ac855703f6365408e820705221e6c00193e107060d2c2d2826d04f22804668920f192d05362ac855703f6365408e8291040e14043cd800327c20e0c1a58d911aee339419b803f029e11c40da81b71102330c6c287f927d205340b8920f13e907ee00193e109ee1e6c148878d0e2e081c1c1834b05221e340fd828c80070d2c1648291040e1e6c2ab855b09f613e400190cb0416341468d8d91047217149fc88771102428c411822d050e163c2568699003234a2143d4071a5a08e42fc84ab1b5a0ae49de833504f235dc657812d00c60114015422d9b22341427c84fb045a368c14394030d324f042c78d2d0bf60f446d68d8505862692105c4fb09f20d2c00182912196126c103879b09ca0e0ca01812d08f2123c2e282390f3e082c031804500564484152877489cb13ec27c834b0006432c24d907d241e13946818cfb19ee326c6cf803527fd1396272827919591396272850584f232a2272d3f910ee228c6cf82791949126e14882070f360e1468c8cef1a2a41f49fc8d1110ee228c6cf428da23a0e5a001c4f909f6000c146850b09350a3627d84f904da432c682400389f213ec44188770006364423793f92c4216746828cc321e636b2001c88310ee222445382910f36081c129838520fa11e4282828d1ae235d423784710ad2000c27245059112229c6cf849b84da50aa232d18f20fa13e222ec5c309110d2e1488d3a85e7141428593c92745080e2ac855721960bca0b8c20b040e07ec1018170859316a41a54291859208fc2ac855b052245ac12982390f46)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xc8caa140a9871e000ca5683790ca2512403782390bb65a04244962d019252c2001c38f0586000c926849b0bb606a41598379261a197c77395c31dee0af406685ef0b3a244443d88df01521842161c2b328c617842ed82c305660e3c1bc80972b7e19fc3df8003261a3bf448282531a1a08e42ed865f01f2316c6ea810f021a126c4b58bb5085e25b42a4400380060e3c92685db0352126c1598379261a570c13c83bf1311000e15994630bc2176c00182c3a80a433caa291ba800703e432f82c300060e3c217855b07b20acc1bc80cd012e56fc33f87bf120a10ca1eccfdb1fba0f647ec455b9c1e38344cd8e0a885f0acc1bc80972b7e2414a3182531a1a08e42ed810f021a126c907896b176a24ac934896d229e156c2178fe11fb616f47ee400385660e3c1bc80972b7e24142ed80031c2209e41df8fca80070acc1bc80972b7e24141298d0d04724c34021810f021a126c907896b2bba19fc3bb800312da1efc21748879ed23ff44439004923f1574781438f94ba0e3c1bc82b3261a267c2ae891e977b267c5ee965524d20a3c5314a5d977a0e3c11d837905664ed404b91dd275254447728bb518da2972643c487005531b61bc82b323ba5444482930d18d931be294941a98db3b4c139904a98b73bdc77c83d91df529761598a5c910f50ec25f8886977b0e3c5de826f1ed215747b54bbd86f20e3c15991dd2a2208ec9da809727523b945da8e150aba385a5dad681120a0de4021810f021a122c03e892b0e0600ac0cf820d14c60ef41cb8fcf1f923f1c2dec4bf00a90e3e1598379261a0e3c1598379261a3bf41bc82b3261a47749d48cd70bd216f48924a6584de3d922dec09704760294021810f021a122c03e8efd1fde3d947fd8777005608bc9fc859f08c216f41e88a4910ee20647dc8691201106a611481a894bb4c346ea4a238be6024425f93eb2875266e25f95f127f11dde77e8fdf058640422a4c777176a2ec41fe8bbc81331bb404c85491961258662d8a5d04f209cc5328dfa8d7311042c786eb0c8e54ba1ecc4bf12c10f5e71e82791e9d0de62f282b3022a452c73d823b058a24b4a92837900fa01fc1eb87890f8e1efcb2a849b01d21b5c21943d7a1da19fc24d87990c96538c1c34379856604548a58e7b241e47744cd42ab855611041ec83d714450aae22082ab0d72180c1bc4c5b9cee316c15f8ee898b7393415c8e5e98af38cc97b4c4f9fca382413b8f60987f5484a514c2fab6e3fda60bcef51fca09f47044bdd872e0ef44c4430b813a0abc156819f0ca20c2a5dac3ef08122ed23bbc40708260fec63742ed9d420d647f4426b8eee09aa15acd23056a33ca160c401081a103c5de42bba66a0bb416082bb1dcd24767e18e6505823bca313c61d0c4e320c4ff42c5923a3bd473382c51fcd2f0e2f996329773165c2c98ff697570e0c5b787890f32423a5d3c70f0a012dbe375838296a710f4092869b09fd20be02191ef105d28c6102845f061d20be4178a30960b2b443568b0696030a9c1e886eb070d2ba639d87371e1d1ca621e80970e512a8e2d38a32953f185c27e4729aa221ca253ac665223529ce03e911894e310f433a86770c5a297c1e243e986e60fa2537c905077d29b687687bf086529ae3d8870094d316842d295bb1eb1274e1f4873713a5297e2d4869b0d95296e34d869f09f929660728df894af3a1c0154a5598b6154c2a68bc294a71e643c58716949b1c84b3d4a49832620840994a45ad7211d2521d0d30aad29062e195f693c710fc29a854913c5268699689a1254e03941064a3d9a5e208251cc6df0e2528de2a98bb8946b553c71046b78d6e3882519c72f0c710f6630183d89463010ca4a8146945f18cc31186ea9457067c106813107d128a634d9314912b08a421e810d1c9202f406688950419280699780bd140128963258e972a79288e106837986f214d21ecc3d90555287625290a8943310c4114928f017a03249788a13254604641f4954f01ce08f40154a1585665112509c78714851cfe770873e941f077c27f4895912a10c2505c82704c5075e11281d6940b1e441ea838694031adc01549ff8dd614d2001c26105e2054422183d1054a0f5c531800292d700644b5496d818a25b24fbc3b71e8127ce3de867293df0acc21949ed85e205442218535061e1bac2e6826893d71944178815108861f0c36f853493cb3b7c13449e38e6e163a4b5c00f12d5278696f86e90b1d27762c282ae8ba312142e849d7a32e45aa4eace8707d2274e39d858e939f433c25c49c38f7a279a375c6eb0dce163a116cb05045926de17881510cb2195474b8f108c03180429a49b58d92163a4d8c7070e1a14d24d5c0c9005526a62fd858e934f0bc40a884430bf60c0c4ca49a594fa4df456849a38c66163a4d0c3d7013a50da4cec7610ece14d24cdcee50969035e04a80d69333173452c4995928218e21bec2531a1a191c1be872f0b1d1db63de876c9303067c106497f856645ea4bac5af228125b61348e8514c608324b5c01b061525862ce95f1122125663c887870e29255e0c380e91d8a194492692f10b7659d24a9d4d918811dde328944900860c2c22181872cea1ddc0cf8a630262483c1f287870d01253604b8605219e4dec2564887910e13724a4c12d11b5251e193858e928703246e8908d0921250636f8556927f) (ReplayFast.packedGroup 6 0x465c6608dd107c91ade03f807d088239bc07486d70cfa1adc926497580ba4a8c1df897494af302480d49a193ea3f3a493d0771f8624dc750488988662224215405d8bca19f431680fd0bca19f43e185e50d02193437184410e5e282452b805d1d2d03f607e883513410ad678093bd1fe103f652c883501fa0ad40018b2b17ca0ef45fb85d30bc2450477987e504de249a52cc835134220d415a800316562f941de8bf716d625d45fc825314b24d6c5c6885914bb232c24e4a359c06406a500c25517a520d62f287c32d221a04389864b0c9a049c74b42b5856a111452e83bd000628d47e742b59402111452e83bd16d6000c00b95fd056a176c3df877901d243b441a8d78856b28d415a4b6b8f7e5a64b24897494032804222800314ba0ef451a800316d6000c29d8ba39de64ef47e24b6b888a10142198fc294bb1f0c22285e5291e59241db89758cfa25d49114a59844a29ccb34826294af179452e4a3587560e4c5934a158bca5a82500c005032d255e2058b8692871cc429a48a78756261215ad1c310d244f415a8529114e2c8a15acbd117d6095415a492982ba3cc2202c40508062e6248ec699070d229e5968a15164d18567129045006a16748af887b11be4fec86c8fa91dca411a308c61104f209cc76c46119bb609b46f845bb914e02fa088c44102210f6668683d904e609b464c45498b3a571c30a43d99a1a329c1378cf8857753ac5fb83ab16690ad65e88d8118010a3e13c826d1be902a6ab280a884d7094c13281439a1a3b7a054c1431a99016602c91d4802f3024001c2b30a76000c3168003056a09ac97886770b4e005c14792f70bb6255c99789290576000c00b828f056a169c13586770bb6255c997865f01f23e5c7ef80a91c123bd4a56826f1ec109ae15a826b249a126c00b800300860a3c97b818700fa176c24584af07b2033405e818b14ae15221eccf971fbe3d847ed8a231fb90ad615a8017051e000c1598a1325e20f642fd932f229e025c8ee894307c90f6615a92f11426005c14792f707ce305c15dc0cd0a910ad615a826b802e043c147800305664cbc13591dc856b01f400b8a13021a010c14792f7030e000c92682bb056a0f641868a010dae15221ecc2bb249a01f400b8a1300860a3c97b8003019a061c2a4922314020eda15dc28f249a005c001865f01f23e5c7ef82bb295a02a62578fdb01523f7215dc28f1f19005e08a83d9146a000c14782bb0bf64bdc0c382b328c2005c2d386770cea176c2c78a590b76152200bd4612a4a28d4001828f057617ec97b82b314265a4452c854905820f9400b95d50d021f0c30883bd072e2472308c36f0c22247200bc28f25ee061c001922316d6005cb2a83bc96d70c8c1db42a587ca0a946e84a59acd24b6c93c4a35851e3f7c7f0855d1fc524ee2e7893b2365090e01d82432c4127be1608ba508122eb21fdc3fb174922de05c80c50ab50f7e1ef813506610fbe1f784071745156e2208a630056083409a8386851f0a3c2ad88b713de4a8c093953c93df22dc2ad828f0006005c2bf8a25254522de45b89ee8cdf0334112913b2b3e35f4089866f14b127be001862d056627ba45bc28f0ab628d43e188b70006187c31682b325b649e42194a358ab6000c147862d00fe18a43e182b3086610ac509868124f2270451a4a5d8f865a4438d4a1584aa36022adc28f00060acc2ad862d14ba4a8c89481152a22285252ec0030c5a0acca0c855b02292866299935c942b033450c49efa83204524ddc019091126863e3952693371484afb858e8baf165c2eb846e8fa325bc308839f074e2daa372c9d10e0657dc372818a8c2302fc1d883ad1691092612489ba8ab7156c14787d10c224a8c4a2c6511f5d1f46001855b017a0334086810f00860a3cb488a130c5a0acc8ee932f0fa24a8c3e3948500fa39541dd951708611f46001855b019a285235bd2a32db1156ea92828f2d224a3c03f855b0d6e19447d79655070e045c11e8e21064a353235bc55b00fe5494147969114264a8cb2a83bf0472000c30f862d05660e0c4a282610fa210cc21586b724f1156e147855b0ca23ebc4b6c3bb2445156ea9280030c5a0a3c951889b0ab65b624a2c0030c5a0acc7379669086522367d58e4a851f179414747779dfa3d941368fca8333066477b428f851e0334001877714e20a3a443ce171e0609bc7b54777851e184606686108bef4544705442f910e402a1f4cf951f963d7c7e48a231f8d0a3e00186750cee0acc08a9525125a0f6421791b9290a08a424d89a107d2422414787910bee529439fc6ab0c8e04b439f428f800619dc33a892d0cca14d41dd89450dda1b9c147818a87d30fa40018115085e46e424d8677290a0f64a9282b3086228141dd43e98566000ca92842f237208a44d08677290a0f6449694610cea14d421883e9077510be1ec9525022a10bc926849b0c221ddc3c8965511351dde00186770cea24b429a889b128a1bb414781968c230f644f745bd9cd23bdc15b8f98885f5494217855b80060acc1129669134110beb6c800287b318b4001c0030cf90e3e2a1813309f906868fa8ed2813f027c0d084ac800717940014379abe2457a001c00305874074808855d204502a625f84dd111a395a001c38f000652b487687bf09164bc4aee9479249a44a484685e10bb60acc05490cf2376)) (q (ReplayFast.packedGroup 6 0x4c2c24c800d0d7210f488e81f303ea07dc8fb818b06921a1409285210d36191c5d5920f217a0ab43f589a118120154480835d0b7a400429d8041069e14123f5c935063d1ae6001848b0bb617940dc86750b4e19dc426930b093200340c583490fd6226c15686b9072e257a44dc44312d602040228a5a8fd74c2c33b85a70cea000c00685db03161fac2f2849923b624d44a0899b055a1ae444d8397181234e496f499b888625ac4f6869f2ab1250633a86771aa61a7c34d84f88fd7000c24585db0bca003498491f70fd60204102820925b61ae4022899b0d36226c6048940909b18c40dc43c38b2a0f0c42649759ffa3e7c805900514463da24b4c4b70256183a29dcef91da614ec77d425f86b2097c757495f9de639947e28fc71f963e547e48089178524ae23a826129fd17467e18ef31cca3f1474f83532cd506e62e887bf0cfa06e48a595dd000612ec4ab87708ba319f40dc914b0916179449595dd0006003425d80430102006402f80630e064c6485e895725ae257c9a18bbd0ba1257e77284b092af010c0408019014a28f441745d198120aec1df90491e42414c5f893bc870b067c2e841b98cfa000c00683850bc206e4a918d4c870b19f491b8384928f3be477d8ed31dfa14ee5118ee6870b19f42f28385077614ec3e390bf0cfa251c24d848b0bca24ac88e81f50a3e000c3bb89a1045a135c02a48479f8a3bcc74f94fb1f6514ee33e83850bca0ef41cb80030976010c040805f0cfa17842f280031a72035411587f52aa90e1633e8947093617844958003001a11041c287c7120a192c6a695790a760b9c17484510086051c04081ff0a262014a4d453b8c961104001853b25aa0bbc0f9872d06464f4a29dc41508a2444c29d879e870b19f44a385e5077e19f4220849b0bc2176c495800307020e140fe81f5028e1e7c17487fd222616144234947800619444b58081008612ea4a0cfcf1d56407c1a882b492773fe47db8ef715ba3a8a46ecfb31fae3bcc1a18ba2916f526c2ad48a5873e0e945b6437f96de08e41bf487385d20ac43fec2e907a20bba1d6c3ad07562d023d4c41d03be13ea3d2d3cf2d8d147634f851c8eb3250436188f08e7f1b0c38b45d1830e17441f34135826a083235bcd0d04da33ca001c7a5000518563d486ad0df51746151894707c911a62348c3287db0fb4b5645bb93a2147229dc09d056110be27d81331b29101600180cf2b2d0df64f0853486172f8c4ab8bd6854b04ec43941a9880a542c5fc416b8f861a0407ec64d1449031622086770c3e062c3758647070d017677a80179bee3d82002c6df14721d7429a400386161784002816b0006548c3fe40038616178407e805d000a000c08a952902d61934325879908820a941c38229047a29cc352858f064a26aa001c005035244c406286512a22000c3a0805d01fa0c2c33a848b24d2005c7cf901d1fe23c042f795c486175474002425f84e23a3a0d4c16b0009031600280fd00ba01fca9280c52372045c0b587990c9619347d78387047a38841928d7929ce163a062c16b077e2292002c25f01fa00140628651022a5444a94864d0f324bdc11481a918ae29cc1c38e39047a17846a69521064a02e421840c584be194400281152a2254a497880030f26017407e865f05760a94ae480cd295a003c00c8433018a0f9c2488675077e16ec5f885d0854b1e64b2a42578bc2163a002c07d04be19447d787930f161e6407e825725ee521411482a5021a544400284312a42528c0fe957a800b001445b42a584ae097c07e807f00fa19447d7864d0c961e64a928117070e039411e802b064a53a42c7425780ba03f400182a52a4a05a400b82571c910a9612f86511f5e1e6402e80fd2cae0e1c11e94e91a99097e02e830b054a097c08a86b71209097e1be95dd01fa017418582a5022a02f406480c50006095c21780cd25e214ec12f802b14da2964247916b09da58b229dc37d125603f402e830b054a14ec08a80bd019203140018257085e17840669529200e006c1df84332a2a16ec1c18d8f124d174630a8fe6890f23742c7437d81fa017418582a5022a02f406480c50006095c21785db0bc254a433b861f06fa24ea217c5db2a52595c0c5892b2ca9095e4dc89cd139225a43ac40c58006095c00b9269090e52c482740b98172031401542a5861610bc02e80fd0ba2126cb3489052bba24ac074924d0472110403f82a5021e3924425820d026a4cc2152d461096a433c21982a48ba30c2c217849b01d249342e2823900ba03f42d38677178e0df437589e32cea549408b893a885f0c2c8a5805d01fa000c2459269181227d47e78a6f00ba0c2c21785d10d6f033453845d181fa110402e830b0cee000c24592691812452c4fa842f25ee176c2f080710ba654941a485d10a6a0e1c502873f0861174637386eb1396257c4e689bf043a1eb4861442f8616000c02e80fd091649a4604865f01f21744257842e8ba30c2c33b914b0006017407e848b24d230244fa85db0bc201c42e995252cae0d240c589cb12be1f6c4df87b321850c2e185867d022a43cc02e92a300060aec1df935c87ab0f54355430b8cfa0c2c001930b2d22017435b85d092770efc5d546b78b9e12322e8c5d114ad0c2e01e80fd12ea1adc737924d0cfa03f4509807f178e0c2c52c803d251e24ec2464a59ad02) (q (ReplayFast.packedGroup 6 0x45c2f98139810201146ca4111800a12341dd8065064a549403f91b9045252b40888cb90b064dcc4b48139025a13ea192c0650776026424c921513ee0204022832520363c04755914511750c9637b904f0dda145cb68425f8946003412f848d09023a5a12fc48d00ca02040228500800b0efc00285e309160edc37185092a4a01f403f8a3b04be580c99b94511c8a126c0158325070d097e25983bf076e549451d807f00fa1c3c388844104be008407286d7096e140212fc5dd0bc61b8c015825f126a129c78784f318e51426002848b077e1c3c1db84b3001a126434d933709463c3c280804514c6142427c469b89660efc1db8005093217cc006870f0e22097c2538f0f0a021516a2184b684bf23449b18672800b00148be84ba800b097c03f9525091a01941df83b70966026400285450e1a12ec51d86e3088217e42d68901054a0e1c0cb94408a8b0edc1df9525147601fc24680651296518422081d710121b5c07282a183260c7a0ebca6d09f100161db83bf2a4a518424685010e1a12ec51d86e3088217e42d6890103ae0a941c3891d0d32227cae881a5000a079415087a5140a0b92152c5cf22d6227c263869a84bf123403284b3013212642f99215010200b402284bb091a0efc1db82a50d5e24ec80d85f9001a1234371844113ee476c12f85ad0e1a151457081a484bf27b412f891e8d5f17e4371921b23b614042d6870d0d7232443578ae18fae13ea152c6ef228a0a9449dc4a1098e578c6ca42a58b9e00344fb962d2d2e0a9449d82411cfd2b7613d8efd1b8609d47b24937926e39fc1a78eb0950b47341b78ea906823ee2538c43d121a48e4159892f1f1e114c9888063133129be1ab8f0893ef311c26d84d5159d060e0c1821d1e2524ce4998ea893db27b47824593854a164a4f2c4871e3d24760748bc72d0621fc36f891c935f19cc4f2491d9e2224744fb47db82a21f6c16589af1dae190c77644138aae26740c342a185b20a8481893e285db0bb477a44078826101c6224a6d825e12da52dc99d22d12966096959a8223044411e91d494af1f149b74a3d9516135454247fd8ffa0cba12fc27104be3dc20bec7ff02f928e60e7862e944b284c2eb86671e0d288e36386bf053e1c1c36386bf070e4754102887f2da626c4aba86532ba10a7e14f94ac94370e6c5a24a1384e2283674783411eb927fea56922293eb58b491149ed9d5e0d6481449eb8de62bf24f0c4410dc61cba4e6d2391dfa3aa41a683411f1e3f2c8a28fb887871c341e1493ba2ce24ec0a0c2a50281272e2be8bc71cdd27263de876e937311044ff49ab9e364cda4ccc9992baa14d214fc29f0c1d2136020884c933752dcb1b498b8916580a4bad213010124ee49d93bd08ee3c249cb8ef092db199c2c0496b926248e24b4ce21022d257e870847a879b15fc1e642cb935e28ec16544ef89de3b024abc5dd0dde003415984550d0a3b02002c7bd0009115622a8e4b1e1238fc77b4455a77a39a422a8ff8928f15dc31c49459f963f3c37bd16d09b608b2379c6f70de63f4c3788fd6921b0d7491c4885977e135c550487f9be60c3a426c03b1c951f5e29f84b28f874ef42378f0923923bc2314c947277a3fac7f68f631fde288c7cc430da71e018c9c680e90619183e130858e8be7004c8da45d1a95a173c1f94599ad623042243ceaf1e0a0d047df4463921a1f5c9e043c38e0e1cbc74b430197b6149459241b992d20724307416b9fd63fb47cc8fd91f6e3fe423185f30785026618080552d22284c0dc884d2616187c314800309320264996865113d642f495182052caa121a04cc055000600340b580988a430ed4abc4099860206e4426930b00aa02644b64487877a488a04cc3011d3201540dc8629090e1f1c95180990919132e5c38be307fe2f5204cc64f0c9a019404c9574890f0154180884d03724c2c1df9222860306e44268003093200348e68521265a0c04265848723ee1204b6144878372132c001805514264e3cb4889450a6a1f0c24c884d0a424cb4a1b92a3239a4c2c8ed81a7090e09841de83971fa23bcc7328fc51fa63a7c2cc85d107a23ecc09083410771121e30f862900060034243472985ae1ca22c9ca1b1109134e3e184d28abf00642af44e18b2613821f7c4d510fd0b061f78b8a83530b040d443ef88020fba406c03f101914263518508829b167c0a649418aea3aea41fc03b284520162c288048fe71de468046b78d6e34e239cc21722c9068e39c883e81db03b40d146a18f821fca0c5c4050315136626c91ea87bf1a841ef416382c65aba202c40500191de63bc800c8aa30f442bb82d10aea40c4157414384a6050a21ac55108692046108881092034f949304251806a094244dc4092bd11fae0018ae08e471ec491640258f5a0092372c4410e451ae6b6592688957149c25546878dda32c22fac5f50d0d0a8611e82a08a4301542908a0d295a12322dece9f1f8a3bcca5d8fd6899725142908c5d0995148602a89450d021f0c95181b90c3e53a424685cf22d65b048464505a4d2262a02ac003001a176c0dc818b0cea19dc2f28055077e10f434d812509f10156001848b0bb617940dc86750b4e19dc426930b0932003402a804312ae12bc04086e52ca60d24030806312d6335c062839712ea262c77940558006122c2ed85e5037219d42d38677109a) (ReplayFast.packedGroup 6 0x402c23b887710fa220c47380450b4e122c7fd82930dde0ed438781b9241e3d947dc850b0c2e4022149c5d320160eec8e786b91eca08b48b6847b05261362022c00522fa3bf424c80b10132123453880650102011475489cd06b224bc1ae82c9202504e63de8714816302c41c48139008e0ee43e84139800a0c7c49882a51dfa02c43e881392a4a352c259900b069a1c14385848b0a3e097c16585ce869b3fbc809834f27790c7e15280051dfa02c409c95251cd63fbc01d84b30132181c2fc848b0ba61f44377900b24c21f6c2ee8f0f0d0a3a5c7f79013069e479a152c0b1000a3bf4150c27b201d02c609c80f9000a3fbc7358fcb077e1bbc0588047243e44c48be900f056640445dc8291a726404c01d8477110221f443d87e711ce237c9e88f9b2d523f7c42d874d0ade1aca058c0051fde3bf42d28fcb077e0edc37186ef1cd600ec6a584b301621c44387825f08ee21dc43e888311ce06e47dc82911eca178c805848b1ff649a42859009231e077ca7f85bf21f502c60028efd027254947e583bf076e28ec37780f91cd63fbc01d8d4b201e0a8425e82a512624fe44b58877110221f47c788830fce239c031836f01624f447dc800701063e6c0dc833b11fa57547ef8ffb1362288c98842a5800a403c77e81392a4a0efc1db8a3b0dde352c7f784b327f221f447382711eca0dbc7dc81b90e1a16b42fc848d12020a92150c0051f960edc1df81390976001477e84b30bf2403ca928a3b0dde3fbc9fc887d11ce09c47b2836f1f7206e42d6848d120245aa0dccfef0b4a404c1a1939c827348540dc87d10712001425980991dfa09ec80781d70c0a04e20ebc005071225ac49991cd0eed04e677e827b201e17742f18389093200342fc91db027218e474b84ee837300147e583bf076e1b8c377800d000a39ac7f7803b1a9612cc0dc900f246e122c388870f0bc6177477e900b1ff6097c809858f27f21a1443b91e711062a141a18f651f72142ca7f9008837348540028fef1cd600ec2cb847710ee046c1b080991dfa09c47b28a8506de4734486923912d63ee4754892f0592204c80941398f7a003436f8f0f0d7a1c5a03fc7692bf5009e83f91950c71008e2ee852e800b008c00284b3004e0c94006807f091604e43e285dd223a07dc26885fd1d2e294a09cc0050046009c03f84bb01320f34192848b0be61264006843d1c8213440ff81f708ae18648bb850080ff123403280230966009c2648117010201142f9848d08fe1422013c023087a00142598099004e5184aad94850452045c3c3858d01ca04e4b17963500fe12b471082a1262504e625d8023004e00148be91b913fe1232013c023000a12cc04c8499242a06e425d800d0bf2169c8ed80270f8a3c3c36f911d0e2e1cd434b81f3063d009e4fb8afd239e0e9c29f89a0804712ec25985f922fa04e401180eb2a4a49bc4969461286a089407c80050132160c224854503ae17741a684b7004e3a5a0ebc0eb24de12342408e230596075a224c71914a6262a0ebce970a02065c0eb4023804612ea1dcd21f248216c438c40238272162c03e9525000a12cc04c860722fa17e42a280230ba6122c2d385dd24c21a6c74b82390fb626821a6c6af1e023aac7368ff1203216941a681b50892002c1dc46af8bba174c2fc86070fb63a5a34dd525000a140427c81d729fe065cb1383648047123438c96a7004645ac91140238b5a17e44808023262e476a2c5c0050b0504e625d858b000a04e4302c4b30bf2003490a84bd09164cdc24d86050fa2177474b9215097a02642459337093618143e885dd0b4e12cc2fc85f3093200344788a53132a13444ab81ff03ee186449b46059f8a3bcc7e38f5f12be4fe209cc4b30b1612842f9848d00ca11fc09c458b8b1612ea300cef31d3e0d047d9458b837212cc24c91db0bf2485400680050b16160c2e7c5dd1d2d162e04c86b70b4e00342c18a530bba13bc4ca45838fa215167e7853f8aba3f420dcd215000a12cc04c848d097600344fa92230b9e5a5c38c89ea834b0ba43028a3e82231f044a14005896600140d291b902221f141149095022e039421e83b5013206e21e1cee5082a4f3a0dcd52528c250d403e80f903721c3c38485dd04be1fac25685590a7e13e20dcd38d037249049c985732bca32420dcc48d2d4e23d438986c70d7e097c25684bb0a5a5a7c31c81b90566421427b888d0b0e00ec2c5846f10ee220445187e727a23e746648f9284bf17f430041b9ad4e476c27d93170fae55d44d841a5800a04440d2825f0e1e122c0dc850084bf0694088825f0965069604c89f7000a04441da87c5087a12cc90a85f3093200340d2870f0e12178c2ee89350ab217f49b18f0f0a8a2014a8441a58be6126400686ef091a0194b53908d01021c4c2c380452ae6121c5098ed30b7228941e191db034a14fc27d45178c6e5552279c4211bd104461dd8005087a12cc04c81112c5e122cb1a84f328c2549403f91b90452045c4b4849b286a03942569313025a4dcc90184ba89e700141dd9269096617cc27981b90a1312846ca44f38be6126400280992c6a58bc21e84b3095a13cc25b82271bd207243ca44f3879a10f428084bb1d12446c3e0875d0cc90c960758116837317cc21e8045096e0204113805f037213443c591ec82231234259811109420014032847f0992)))) (q (q (ReplayFast.packedGroup 6 0x14021800d0932020498c813700c2017c317850109f2077c2af832511e1025601e8005008608e49c780630936049c040838f0056212c04a830714a5024e01e80050126043c24c931900aa02e41138043069a58bcb1a848b0a0216a443a83bf0fa22512049c0b90125049e0ff810d028d024e0028093021a01f401e80552c5e010c05e802b0a8604cc27d4093807a001402a962f2c6a010c24c85f301024c6404980b9887a11041de835c8127122c021855f0b1a14040ce85a910ea365201ec505000a033c0028505091a01f401e810f03a210f40e1810d0172010c05e80cd2ab61f1484a8e33087a000c18f80930e0e1b1c3628729146610c409386ef005604d40cf847b13aa16cc2c38f8f12da175a049cf110e2606e404996a6863b1b8c2ad41c3821a043c0e141d18a0a001406780b903a2147c00241d18a0a0014067803d0a0a0014086810f00fa02e402183b70dc6033405e855b047608f40c38a3b085210cc0fe95ea83970d34103416b83a2072c10641378932001498c843d0f8a089c41790948173001402180630102033c05c40cbad1626748d540b9807a0014021806301021234086810f00c64e3c021908d295a02e41ba81611e82212a05cd4ad04721a94106802b033e04dcb5e403d8a0a05ac03e80b9000a033c1dd94850f161e1c00296151c6627a421e810d021e032c1dc87f5086200f412481a527aa0c348d99683097e335c515430d8ae636da124c2a5017d032e1dd94850f160014b0a8e3313d210f4086810f019a1fd47a384311f8a38cc77980411f96043400180f9211a4e3418691b309a251241e88ae5089218047ea8379108e183462540b98fa20014282810d021e01f40b583bb1a723f4c7e2859701720acc06587f51d3e00fc28b81871f86031c08e8133026a3f347d984770d220cf443b93bd02363bcc18e828d2cc102e63e880050a0a05ac1dd8fd31a720434087807d0006010c8bd8ef304923f0c05c87f506a63a7a05cc1871f8a010469c81ab1d0a02e4106811d025204d474f834709c909260b583bb0fa200148bd850500fa02f4066843308521ccc911800522f63bcc7e293f910f2227469c810d021e1fd47e58fd301f208e422482490786137228fd17b244505ae0b58005019e141228bcfc51f960acc16b82e31f2a3f542f786670a91143658884d71915142e7508fe9068a3ed2284cea906ae404a282c005008625d226cca6f1cfd05ae0b580050086136403e8505290a27a4b0a87892a262252282c00522f6298400287d122f63bcc7e9810d021e000c22080430dae1fd474f85051f860d4e1a980bf174617544a9450588820014086810f00861b5c21480bd1c92260401542498e8200148bd8fc50ece1da47eb81a504923d1c34289cb0286268a26cc16b000a45ec021808109b2018c3e88f4682d70efc220800509b201f4087810d02d6070e2a187f503a6061c05c416b807a00141df84d9021a043c03e917b08820d8402180a5038645a484a87890f16141425f811d0042058452481350ab60834794904f033e05ac9d490cf0a1a0984648416b9e7e1dd415e847b1cde52b42b9857d0afe580c36596d502821f0c0b54505821a043c001844100862b9405e8e490056156c10689cb1cde067c157925683870efc26c807d000a010c0868441021e45ec05284530a0a00840b08a49041a22540cf84ff03861d7c4cc9452838700148bd83bf09b2043c08684410a0a04d4229816100fa010c01080a5149222540e1847b0e8213fc25886c10d921d7c28483770dd617a479f8f8f0b0e16044b695cc8a1311041c3825f0a6a183c7d741c3888228bc3978a5b0c661d843b483870b92070a282c3bf09b201f425f44d9800a1104021800d093217cc040882f2632298c02f855f23da089c31787892936500450744bf800a010c47b4135826204d223dd5b913c9112625e8fcb021a043c0218239211a0c340158fc7026612fc4a68fc88787199c7ea43b9819a00120b5cfeb1d4616dc0b5435d88820e5c69c434d8086071c0e6879e864b0edc38488b6863f26dcb4142cb917213fa152c3b114350a862928c06852729f42928ad085232d442928c4c84f72f5c1d58b2483af3abc81483451f7d06e627e8719278e04cc01e802a834b24dc7798e9f06b23f5a0c9c1df09f1045e1c68b5c81673be477f8d9f1de102c641f8f9481330e941cf8b2a808b39ec1e882c4804f0e941cf838d16ad00160588005096639ac7f7803b004e03e48dc80452c2a0f0c7cd80992022167415f908081333f2c8be8efd0eee09ec24d900e808b009c058811701ca46e407c80051fde39ac01d84b3008a40440c99237016602620c9c045004e02c408b80e5237203e400284b3201e3fbc808859d1cd600ec805847711021f9c04c913127260acc80986f1052102667358931034a4f447728f9a808b001425980b1004e0c9408b80e523b645f477e9461087a08a42c691b91fde026480593f910ee220c022849b09163d947fd850b20121f5c0c987c50ab2199489141938b4e0eecb1785050326145a022c0050162009c8be91b9091a52b47c74027800a01147e5802703ae011c90f8add201d009e002917d1dfa12cc2fc80451f9617cc00680b101320a842d38027096e1ddc2e291cf1d2e1402022c4bb000a3fbc8be8efd0b4a12cc2fc86071cd600ec05884970132) (q (ReplayFast.packedGroup 6 0x94c290422b8482028a0cac43d0e0a178c3e28a4704821a9c2ee85d30aaa1c7c5748e950a5e11b41158b8116c22de420787ad032a15343ab8915122e243c90288cb10ba440418989d92ab6094c545828504424dc407f8c36845742dc21e85e30f8a28cc52385dd0a5e08ac3068b6316fa0fd40ca82a7151e0b3c306810f1ba62c8458d8838859f10c4113911e854f02ec33784308457174c21e87c504be09046fd8de7038a556c153866d045623a44758b6316fa2a3c41b83f5032a088416780fb186d0a9e26d84cf14790716803801b2c7505e602a87c502ee1d4c52987170ce61b7437083651e1e071413681bb0522174c5aa89232ab60a4c9399229162e15340878179169d09b61cc8525185507163e2867306ca1b7478781c50c46522a0e2c38d0f8a19cc1d28b5b16be103c306955b14fe088426d927326a62c645ac810f02f3129c0e2405582ee01542f28179143d01560bb805503f71c640bcd30f0a6501560bb85d3216e0f6402a86a702f207ec5a88b490f72088c3628b551246102422695a110d61dfc9f841fb87560e646148525048a30f20bcc0550e161c1485b83d90bc605dc120839f074a2da436288a51466028e3068f0680ab174c0bb875314a601540518b5116920e4c1118b4513e62d544918409089a09b4ad040a387560e640bc8c41185214944f98c3d188a48ac5f0860d187607ec334405594a61d4c85b83d902ee09041cf838d074a2d5c4b88b6913e62294207860d00aa028cb158169245603a45b2888911c9028e85b83d914a609040bb839f074a0e344b8875316ae27cc452840f16d21834051805596d242dc5418f071dea088426d805508664d4c9a08b6681471d4c52989f3216e0f641538611149e27646fd8433085607f40fa820502ca0f4402a85f9019a4a44051831c854f42dc78380550bf229320bbc177261e0dd40bb86c506d61f140bb930f07b20de41a982a706d605dc98783d90bc6248c3e2870514663f52153c1770d8a05dc9878a190a4a0dac3e28177261e0f641a985e30bba0a9c1ec8705146627e4297846d13110de67a0918b1bca1c744d7436b82ee4c3c1b583758bca28621b5c1770d4e0d4c1b58b5116920dd43628b5486eb470c43588f90812226c2ae875a86d705dc3628177261e2864292821d02ee4c3c1ec83530ba617741bc82a7848a096e1c795c0848b178c50b94a72c5611d4522904f1256500432a8ae90aa905de1a9875314a61c642e990b70bc617940bb87c50e2e19cc36686e1052209144b28b45169a1b7c0af825b2ab629f426d82a706da0d361298dbe854f136c42b88ef0cda181ca45425b96aa248caad8a7d24e648a458b854d26822d3a122c7190bca1f1438b86e10522556c149807909b638aa0ddc623037505de1a68245045e1c642ee85e314a61d4c1a986ef02ee1d043de89f30e2e1b3437082a712ce25945a48b45169a1d648e1815f04b50a9e3de87170dc21b343a98a5313e61d0411786ef0a4a27e44fd8c3d185614bc8e1815b04b717a4436885506da0dac137825b1c621aec345857082ef1c642f285d306a605dc5a88b4916aa248c1118375238509b6136886e82ef1c642ee85e5216e174c1a981772b82381c03c829315aa2b341c789ad24562b3a0bbc75313821c642ee85e50bc642dc2e98a5306a6570470381770a4a0de40b18325071e49a4275962b08ea5a740748775054e0cba1c7d08d296a49821bcc291187a31448e1860d06eb10244378eed04db23bc3bf826d0aba4a921a9c24106a60d361a6871886bb0a0cb21836c86a709049878ef2869b42dc7794347a16e1bca03fc7c7087a194433d807f14510c96827908d0a32146c2e694b4863f4c3c50c43078b8a570213dc46d2b8509b6306866c8457103c3068d8722de19b20b3d62b04c652b413281672bed07e64b78b35074e2c920e8c2411de5072e19c8ef0838702643e28673033f067c1d2838d164d06e66dc8de0834303a496d419f964a0e645e94147869e3bd2099c135065d026604c827a822f41dc7e1410f8f8a375a05dc2290f8a116a049c96f074e045a040cae907c501f62c2894680c72ecc26d8a9680c3143426a84db15fd017e389869f1e1d01562d385dd1329010e1b883d3041900f61e18fd2800b001402f80cf007a001402f804309c6020201ec03d00aa00140528043243e208202ac00500be0154067800c80ab017c002805500c2043c086854300f9018602a80050086072c0404055800a017c06780050086020403180610be600f4049805f0566122c02a85dd0e1e293c91b95730eee1c14387870b1d2e11b412f83e90c5214ec1368a0c80ab001402185f3007a024c2d4805f017601542459635079a21d409986cb01aa08ac6ca81378e625622099c03d000a01541e680430be616a402f879f0d9618dc6ca854109f502ee05d8498824f00fca484093800a010c049810f0102072c28040c7947a136cb434093800a017c0218127071e01f43cf85130a0101f603e80c680bf00f404985dd0916001402f81f503f2043c930800d093217cc98c834d1b2a14049a08e9680bf00f40498005261a017c385870f223a1adc099818712720032099c03d0126177402f8e970e161b1438285e300aa0256519825f0961017e049800500be01f404a81c30a0102e60d08f6e812b10f422083b711e1017e0498095007a) (ReplayFast.packedGroup 6 0x178402a848f295a4bfcaaa424587c2487c02584ba84573f0c83b8ba283f704d4196414788ba123a08bd077022e051c7f441f98db21ce20e8d3651665073e77e8e11038709e47e541bd8cca163a0ddc5c52cd906e6375838081e303c4015419f915e14aa0bdc009041501ee01a807a82f33c3c05dc5ff0c06155204fd4ad091d02564eb94ac80ff1aec2b486b480ab015403f81f91f9e0254001807f013e29e402a8c0903f20c6459684d71f95027e294805500fe30240fc809500062cd4559807900062acc18c8e2b09ae300203fc49500fe42dc05d8fcf00ff025402a809f0fa205e40bd807f074e0a94b15897c80ff01fc379417b8fa21f1c001800d0bc2176c1d382a512fa58ac376904f08ea19444f181de82f3125485b8055017e090448f8efc813f125404f809500aa42dc0bc8fcb09ae07444be8319169505e600181d114f905ae3548818813f125402a896f1f9e01544b78529216e01540e880be812b0a0402a809503f23f3c50c8055012a302404f895d2c6a05ac02a80951812027c59281f902f2473c19285a70b5213a4598817b166e14043b98195a90612ea0bdcb350d5a153482b4179812a01540fc95c0813f286402a809503f23f3c02a8095181258bcb1a852902f205dc04f417980aa02540fc8e3b156505ae0bc809f813e065204ac05502f602fc04a930f068d025602a817b033e06e450c87d1017e2d443d8816b012a473c2d385a907ae248c3e091a913ce2c5c5a782170a9e06444bd88c52266582c0de416b879a58d412487d116a202fc4be86f52c5648aca53904f04c224ac5a592030b521354838816b124506e650c8fcf00aa58d40bd819f12fa06e40bb819512ca027a0dcca7d037206ec28086c9239e57020ddca7d037206ecae0832509da13dc3b996a5251906ee1839202837302fc5a885d52c9a248c5aa8dfb24520c942a684e9169d067e02a896f1f9e01540bd8529017d065618c84fb097612c427480bd0959027e18c84bb0cde12c405e80c9040e027c25484ac82f701540bd819512de0e9c5bf4195850207420bdc28100aa05ec4b787d1032a1f048d489e9074e2c7c206838d16ba261c5468c5f24b6153c5bd8be11bc62dcc1f785d31b0637920cac05502f625bc1d38b830c1a090450c964d1e0d05ee65181d082f301540bbd2030b86123a0b5c475148a0cbca468cd88147062cb7640558146015485b80bb1f9d009e013816b16920e4c5a2416b87560e6461440bb9c2a09e47804095851e06e202ac0a300aa05ac0cf816b01761c1435380950f8a42dc1ec85dd0bca174c02a8a47048a0c043628e97074a097c0bc416b8176025485b85dd00aa05ac12d87050d4e1f1485b83d90bba17942f185d306021afc3628e531466162412f846d02f62ccc5938b372ab629e411091a509b605dc5918df30aa905ee2f285d30a4a0a845f38c0b2ab62ab403c91a509b638047178e2908c6153492e8e27107e042a0b5c0bb0e0a1a9c04a87c5216e0f642ee85e50ba60154523824506021b1474b825f02d605e65998b372ab629e411084db02ee155431d92cd0a9a53e422c41778bca2ccc2ee85e30e3e2ba474a8b2916620fe42a6911526e105ae292955b1c762ab205dc0950f8a42dc1ec85dd0bc601543a98a530e2e070c33986cd0dba1b841808e53017606ec2f285d302d62ccc5938b37165e556c53c84db069a469459184db0442057c3db936d06ba216442b88cb0fe223bc9b8882d16624a0c596416b8a4a01e4aad8aac81773764718834306b2387c4a48dc8812b42dc2ee80550132025405d86c502d602ec353809500aa026485b83d90bba17942f185d302ee25745998b2b166e244c4d68b31165a3a542aa865b234e57020bbc0bb012a015404c90b70bba17942f183d90d7e096c29286a70ba60a846058bf3137e244c4d68c0502ee2fea05dc09500aa02642ee90b7017605ae12d8300817701542ee85e301761ef438b86dd0dc206ec72940bb812a015404c85dd0ea6270485b81172b820694219842b234e52d47468a38812b015404c90b707b217742f285e30ba61b8c50b816b01761c2c36280950a5d05de74a8e450aa905ae1808bdf17ae48ac4d68bd88177177402a809914a6285c85b83d90bc61b8c2ab90b707b2045cae081a51de63f5c219842b02a605540e48343039e36c47d986e50c160a1202ac0550bca028e18f871880ab05dc0fd81790d8a028c0bb8055087a1f1485b85e30bba05e438280bb02f62d441b28a3316aa248c6fd95f3296a0e3c033955b052649cc58b852f021e05ac12f84b882f70e641368c2d071e1b145198c310c1a37ea05dc0a302f21c142f190b700aa1f1421e8a47048a0a4405d87b70d7e1b145198b55124637ec129817b0aaa39146f98b4b16162ce20bdca470bba178c38f8ae91d2a2d1c5a783fd2ab615349088292817705e4362817702f605e402a843d0e0a178c85b87c5146610f452385dd0bc61f1413d852e814705e438285e3216e01540bb838d074a02ec3628b5b04821f1421e8a3301462d7a05dc177074a05e402a86c5148e1c142f190b70f8a10f451981952ade1a647878df31c8a17fc1158b81167e2dc407180bb1516088426b805b223a089c58e40bb948e10f411480bb1ad20a145278e4912c10a164139006845742dc2e987c504562d0c5ba87b709aa4444474913d1b02))) (q (ReplayFast.packedGroup 6 0x3403182d900be08ac12582df0b4e189416a878b00450b561f085dd0376123cb4485d106f653fcb3f424b8456169c31883f08457001402f806305be2862049c70f1b95018e31b80050126017c031800d04561afc312824a853700841c282b084973c3c50c422b8126001402f863100c616b4231409380c6017c16a939305c216b48a98093094a092c127800f045600343128e9684971f441dc824a845715fc3f982611055024e03185ad049e003c8a982e127260b5402f8631001a08ac8908ec10d3211b48c28093004e092e14d8fc2812725cc6e580931ca108ae006857d0afe0c34787849480bf18c402f40ef8b5a1c3c74486770cea1a5452f89b927e5018e318806281a7148c5684081840e5a12031c63521e2018c02f82b3022e0f7411593a50569018e00680810c6e018a040c62b0c421b7c50440638792018c2d390f080c70acc37783c90b4e1774312805f001a3b04342806305b60cca031c2b30792169c2ee862500be00344b98a5305ca034c06a83f909f203bca7f808100c6092a199c4f929fe0ccc22a43c980be1c62031c06106ea018c1e440238dbe008c38d44af8882138a100c201095d14363bc887e87ab1e1c1ea444d8dd21132285c41725a1044621e81108a13106466c45058ef2250227ac0052ad10c162ff8304847b08f42ec44ef847626a2272c00d0006271a062c4050189138e3df8626899f1f1c5a944bf84762c02257c1f30a2512b629394c4886b085421a43d58f260f52253c63d0c7e2062196c3bf00a903be077832c8917122c5e4854d178903be24180ee894b1164b5b8456881b3a2ca3f4375910a136c1ba888487eb103416083f5176112660aa81530055122e2a9854f192511ee5c68b9513be2a4219cc3390a69092610e824887f70b0461983fb17ad0c1618292da88eb0cfc778446d8afe1b9ca97434d8f120d32032c48d092a01948e54469800a2862231ca19239e0f821f8c3f109290c7e18f8ebc88b7532428c444d890a14620bec7b9089e0c4443681ed02f911266e2842b86b23752207c2771d1d0fa629386d302ba362428a43c39bfe39740818f9a87033a1c21640ef81de13421a9c43f06510cb601580ef14390b8e1c08af280bf001402f42cb844e46720e6c4f907f213d20e3ce1d067e38120cccc3907ce1cdc19640c39e123dc41378e1c80bf017c06a80c282eb07340e340c380be1254061870f0789030e02f82e3030e18dc24a80c301a612bc6e591df24060eec531937328820f0c165405faad212542d381770e1e43c40bb8199092a1c3c388863700be00349b783b50bba0fa4277912701e6221a02fc49502ee1c440cc843d0e121cbc387800d1e1e017c27584f880bf181c24a85d30c6e06640bb871126de003421e87090e5e3c3c38785dd09de0e241da83e926ae05d402f841506a6449c2ae8525153a2c1c56d958f15cd0d4e5438a8f14fe2a049b38a8880bf1cbc2ee800d1e1e123c30385d309de05d41a9820700be12220bacad5152a0a4c0ba821729ee11fc3348ace87d309a4103850086d71b4c1b5437d86fa0fa45a043f3934a02fa1bec529183d05d60ba8ad8853707741be4199aad2125431b83bf05660a6c16f82d907e6169c1db871113c20034384870f0dde1774787868508aa103c8b38387033207840fe81f502ca213423b89d3110210b43f381ab277637e21f9c29b05b2003424a83b7077e1c444f0845f1e1e54142e8848e8537125431b83b7077e1c444f087090e1e0a6c2249221243e00b400686ef1e1e1a1440283f30a1610aa224c29b092a0efc31b870f00ba00341db871113c21c242d385dd081e0fce1c381fd07a641e41be43d395d20f9214dc495077e1c3c2d390f1001a0efc24a8711076e2784787868506de18dc38786ef05660b9422a8593033207842a5884d08e20f4c44087e7053606ac000810307e50a6e1be82070536401a215cfe923ce3f62207d4ff09f10ff62918c4c87f31a0c28043f3a0260d5477e43ef80f21e9a1f6ca9509b62ea2184c91906110f0e0b483c3209d0fa6291852916790f7e30b814087bb3c249de8ff887b33a3c0d98e588497092c91c43d78a123f7a1e9cdbb1c16381470e803b067e479a1e1d1c109d63b021dcd18526290e4e1c983551c8609bc7c8439386aa09f41388dfc80bf13e425984c700bd0df61be93ab13220fb21c0c4d509b62bb21bec99108d24eaa1bcc64311ad03ce26d8a5481df03bc079437589aa2a6a0bbc17709290dae3d888ed14d50d962ea91108287365c0a1435d8966131c40e426584424ad20a1c26514160f7c0a1435389fa185c2c9434d8f221e643ce837c868f2ea462c83ff18690ce630183dd050e1ac2037c33900dd016e110805a867318c402a43258f661be218fc31f06a20ce475a431f9d860cdc81b431da16e0f8218bc01329010c1e3528c48860304b435542cf9a9a19fa153ca9109ae2e3a152cfe91fce1d2c7f142a18442292a14fce111dfa09f4807428fab0255b454c42818076370213dc5ef1b8109b619f83571d65071e0a981c700d200aa124c221042e29da049c093049101be037867c84b71b044da40d19482163c749851c80df17942ed85e10006003402a8245091e096ca56908d00de454c97f865112f209b48a3916b07e63984267829f094a14e406880d320d509b64bc94f5062e2914ac387fc84b7) (q (ReplayFast.packedGroup 6 0xf2a1f7cb95172e0f7c54883f517221e843c98799131e54d41f791630f1a303c0d184e908b50fbe3db821d07e503f60718b97131e03f2071c52901c62e5432783ef171d038e29483df1522536c26d88c907fa1fbc071869c87bf08743cc898f0006020c5ca8b970a5217541d8840708122e3c23f945107be27448d144098f6e135491a8722880f2e442038f7d016d101e5c8863b0c9e196c5ca8b8508761edc20384db152203ac5898083172e1b4c2ea83b12bce31bc4cb890711fe11e445688d3099a4da42988b92880f2e5420386d30a462c4ca4c88c7120617541d88a6a880f2e5c2038a9101062c4a203cb9516260fd629283f487fb2c4c10c8b8f0cb62e143278b950f624ad4a4c40e381c614a458940e384420ff42c880dd0f6618ec73984c11186224c261847900e2029473988c911de1ecc31d80e30926276c5ca43fd8fde2324a4c8b1281c739ac24b808b096a19d4807942f1fdd020e0018b950f161e644c780e309aa2e3c32b86531d2e3c4438b85e31c8e2e442928501216e020a071c003172a1edc10e863b0f32038c5c8815d0a4a535446488ef0ce2174c47a8f4117320e241fdd4ed00e21252071c00500062e5431d80550712125418c848f0ba62e3c23c801f124a2e34071912917090fd610e87b709b6536c1f9c8c90fde01e495a8591170a196c5c743ef80062a443d98d6a87971e4c3c583cb181d0f7e064954c82ff0f7c2508b930946263c0518b950f6e136c54896032ce22c4c23c848117220874292815d0ac2231c28787ff1156137ca6b8b971d2e13f409d818102fe0e24038805487bf1c84153ca9109b62e54051cb1300060a9c32780a31722578c9db847f24562e5c5c2848d17121ecc29485d3213d028e0018a91014612342e985e5172e1ecc2ef40a38c9e000c548898f08f212041f78b9701465bb42f2858500fa1df21eecb9500062a421edc00502310f56294821d13fa06020a3c14709290a1e0028114808b39ec022828706510f265008bca87873a043b642998bde0a621dcc5f500d90e16529950e87030e949a843778f7a05b4311873e85830b0421943738f164c0a1b8c5e31d59020e04180051db5020e0028e1526ae0dc47f88f01277a24f404143718b8a3c047f885a509ee509c88d90151f76197c001807d1222407443b887b1146237c2b390190a9a33221aec34528e50d4e001807c85b33efc702827d1de107f68468a0b03fa498216bc7b305ad0ab630182ac85af1edc60842c185ae0e02154c2c105520b641fd41d1800607421a1c74f0a2240aa199d0230e9a4092198c5dd2b6a156218dceaf081e3712186c36f27ae33120fdca691e8504ce32e8412813b02741ed89dd026504d609a81fa8353166c6b741538352054a185c6c50ee50c0678b93a885c70ff405f42e1806a1f7403d415382a60c2a0fdc1fb2a6a024216ccbed07ee2e3215bce9709f10aae2d0941285530fd41fd429586de469a121cdcd1881072621984290e66522a0c9c661298503de3ff88ab0f9253bca6b408181021efc03e800d05561daa040c2a904860adc52c808100fa07240c984510f8e4fbc1ea96a52c4651048c683bb052a0dcc1b885350c96193c328887301ee538c61f84308327105c0c94081856e01f40e4800d0486019404082a885ab0a8c173408192f2027c3e393ef0bc2176c1dd837305aa192c35c80050102123a16ac9e3060102063e391ed010219fa15bc2a9048601f403281c912f2027c3e380050cfe0eec04a848e855710dc4a8409f8936027a121c2430553287c1df424380fa1f1c27e800d0cfa285433f90bf0c9619342f0858f29fe13ac1dd8005091e45ac04a41e184ee40a20e4c5e51a7906ee3d68564831728dc63e41778db21272010c02109da16ea0b2cdc5085638720aac3df09fd054e20389ee824b0b8c26d8c7481af1024952409186a6236a041d01f1f760d0c780407d800a020c06285dd001a169c38787090e2201f40318e81012222c409286230b1e3c343b784f929fe13ac24780d702a612cc1ae84c71375035e0e98c55009210a406b95ea82a7264c2ac412581062e9c062409181060034062870f0e121c4403e8e8100c610f429a848f001a3c34280876f084a520cb11835c80fb17942d3806300da01f4519942d0bf2278421f8d0d1a8208c42308d651942348c6a380532b6200d404888770f9604741988d35024209bc66a88fb19e503be0e4815681a3188c12d4083800a05dc0418675018b001424a40958f3247541c381652d09020e041800d012a4f5407792a3077d020e3168082812b1efc34085db095e0eea041c005001a12542d385db0cee19d41dd808301a205a40624083812a018c00684950cea169c33b85db0776187c37589e3086206ac1df845102a603145188205055626e474a8165087a062c323812506c222c41c484cf093204eca418083110e459c89385f708de21dc08d8155011e0784081824282ab112c1f983c302aa0adc72c826f1b750556778831b1dfd054e1df8451087a0eec33a86770bb6169ca4981bb06ee163c4f18431099e07240a981551b62083204ac3bb077e125433a85db0b4e4b540fa80c5077e125496a81f30cee018c33a81bb0552025424740d18b4e094ca4981bb1a1a03420ddc2531a1a17ec39783770375092e13b8f66845736ec13b8e5881a7034c05f4063800a) (ReplayFast.packedGroup 6 0x44dc00e8157025e11c443b88a304de3bc40598eff066611720bdc17302f60b8412080531da5099e06d8106812f025c13342ab80be0bba013d3c7088210f40138d3884133544175418f88460efa06fc3450d164334ade88770dde046c10483ba809f168466940318b361a2c01882ab219a56f43a3874310ee220443c87f9009d023629195ce809f20340f1821102360d740c788130d16048411a803f08c2438c06f83cf0bde206402783210b6a2352027c04f011a1f2a06fc6d50872056c0908235007e1184430886310be215448181f111b23474a6580df0b6a19842f582f70c910cb6163830e8643596c48494ca861f1d342cd836885570aaca2a4307a0521a2c7df42ff80fa43cc14342e587ba0fc216dc3f10b5612520d8d4ad200e12420d6d4d11081047e32182fe81f71ec46d3408980f24bba028c58f19061cbc3b8402f811216741e384610bde06c40d6802f2816370448882510f5621dc07d90a128ae190c33888f303e2047c028961e84130d84409409b8412026a164c21b07bd08060ff8200857f10648b941c5838a469a0bac04902e909c60c383d284c309c4183422581aa13ca078c6c52915025e00182ef012e0b92065c2bf1eb5025e00282db012e17ec27a81a1220a04640fa88890c66089421480f101960c0c25f40f189ea17ec0d0910501e1025e20791690bf613d40d0809701e30edc02a4097881e04640f980970229032e1878261134e0cb204bc23b145e18cc27a92a705924cbcb3a809701925504065832101e1103e27a85fb00da125216dd32f02290b2600282db0ec61d7416485ad0bf608ec31b92a70cca163c36183cc85b716b427a942c859316b416d942d059208ec2078115265e59d497895311be5103e16d85ad285a1d8c3ae92a7127e14d427785cb09210b6e16d8114847b588c11e4189821247e40c444078d8e178c38c43fd84424a2c0834149806e11dc44087f9029207ba1fdc0372c4a06cc0a4c00b02910d0e2ac8054866b0cd47e043338a064e8a0eec1dd00510a961528343066506e68e7963503710d8e91080c484e3353c1388d0d0f2e1e3c220879d07f643cc9ca876b1aa61c5c6b28d351aae358469c83630e961bd463543fb800a264a138d0cb1a1a0fec67982711ab90fee1fd870f0d6d0fee9fa86b6878b13d403141bd8f421e2c3cc86751545026e04d81bc8257022c9d740ef825603ba066c005022a03341e243f58bde437c9fd43f3825a299c93d43ef8f8a0ed451343dd8006018c1a980fc87b717941df4337866e5a4a0bdc17b05c10f2e0b9814a816b022441887e311be337c05a83ff27710f0e3e383be85db0bb444c84d88697209caf94305819a0a1a15bc72707fe5b5a136c26d205a3afa010c7030042321a153c1870785099e03182ee83fb109c96540b19faa39940588fc4837b4c441828534835f4eb447193b883032c6c294848a82ff15dc2b98d2481eb1efc2d4875d0c3a19d449f81bc816f199c9fb40a388ce0d2a040c0030101020e4e78e7a80532c4c05b8b990f5a08744c780a3171a0f7c1d58871119600a40bf9499130a37345cb8525181e2e4427481a3089a0ada014c21d00522e5405b8b990f5a028c5c683df10e21fc41d58083152211ec26d80790b2214a42928b8f172e578c5c840a380522e5405b8b990f5a087404180a3172e06040d78a9109b601e40fe8b8f01ea42a484584971726303c392853d03d639f20fec029172a136c05b8b990f5a087406e86412862164473e85250fd2303c5c8889309d21b8426184790a3106be0c0822901d20f6a0c0c0a3172e02dc5cc8b850302174c0d78a9102fe58fc5c483cb02b60fec5c280a3172e06042e981af152258fc5c4825502fe08a421e8525172207f47b241af80522e5410e84db00f25914b1f8b88830300a45ca8b850c8608740c08a9109b601e40c491f907dd06060148b95043a2e1432180a3172e020c0bf9497031214944748b91227a038cb388b891efe2e3a0bfc029172a02dc04184d502fd028e0148b95016e087404185290baa028c5c292c50c861024548949702ff2e3c0bf80eb2116303a051c005016e2e640148b950a52028c46389030fc21ab45c340a380522e54a6d9129152100a604180a300522e5a051c0a300062a4405b8b9903022e440ae852900f20ec4a7641818146000c54880b717321eb4294821d0aca230c459807907623ae4a768b8903d2413c27484df1726303c13340b7810606045cb80b7172206bc15380032ce248220d7c181172e0ec43d983f3043a15944638903035e2e542ea8a6b0f02525a0d7c181172e1ecc1f9821d0aca23243f783b100062a4403c9217252502de1d887b307e608740d780b728ee175403c83dc835f0ec43d98083054e000c5ca85d509aa265c5c784792c0506061f98083131e1ef436289f10ce6354c5c4853502b60e6436686e11722060442c836d04a606bc2ac80fc835f0fcc36289c9146a522a0c0c15b043a22b440181af29e606021f9c083131e14a42928b9717221ef44f886e10ce614d45c484431a1a09545c243efa1222e121efc3ab089d0f2e1cc8b8881fb001402a40e3876a58aa041cb1301c62e5c07e8b9501062a4426d83cb0ca6195c5cb878b131e0fd45c88ead0bc6391a1e5cb95172e18ec4c783df15220fd45c883ef0cb219544db8e970ba6294ca5092cd00fa))))) (q (q (q (ReplayFast.packedGroup 6 0x423416ec00509250b4e01d8035008236d2167c68b068a56f2163c2110752538215dc3b10daa0e740ad82551b9d0a6e2b9857506e10a3672395e281af183406b4285800a38620e6c805028103d674485a90f7e03d4167412789f2049c0e642818e2a2564371826a84f7207c2b787d283db0d9c2a9854f161907a626d82210f6601e429483b1292e4d24972878303da07a498d425f849e45a49cd4251a1a20532127c24f083255fa127c0052736015420e94030f51092e84d94da8273000c0068d4c81630bc40a88df2807300e483f939b016104ae3b2875f01bd00e601c80b183fa03f2041c68523e500e6182807d21a600e4182800d20fe0edc1df89f113e500e63b98501049607f48cd907f0e8206ac20f808301621ef415d8ef31fae3f5473280390b4603e47ca90cf1f9204ac85940b18106471c0fe8305001a41fc3b580b105763a0409c40b183fa1404125841f139e06ac05840838a02107c12581fd2336020a126c3bf1c75092e0e987728457068c1a641ad86de09aa049c1ad1235021604987650109085e3a5841a8337066c20b81d8841b137c95441f181ca0462028c7332b11009e013805083c3009c1dc40f5804e03d20eec0270695010e0138042813b009c04e4135804e04d2099c0270265075e0138a42836b009c19c4175804e05d20d7c027050902ee01380ba8353009c5194179804e097a0b8c027085d05be0138a5e829f009c413414b804e1fd2034c02700d105260138784827b009c3aa4127804e1a7a091c0270be9047601386648237009c2ac4109804e155206fc0270a69032e013820c816f009c181879a816b009c11d8178815f154c10b92b9226a0702051c0270685021e10894d2810b009c53a875f012501ee2a9847c80eb1b8498b405f858a11ac0ee40538cae3a5a005c005000100267cd87cd2021000671c805f230e00240008e7121e638cc146804b22f6409c6278fa327220acc2f781e10e9a0d8c0d4831a8003002402f8e39010e394400082ff204d00060058c4f00be00247b680531c72461c01a859d058e11cc43b888110fa21ec41287f90fce239c46f80b500ea0c6c0269153219615dc0f0874d065a216c2b3833f0ad615bc2f58fbf0d66421409687b106c209740008103214900063f380010356055a03ac3fb036605c2005c0a50012356c7b6805f1c72461c701902708e621dc08d800b23360c6c03a8fa3109201ca03ace39215e0044126857523360c6c98780090aa20abc0d7830703ae0f04a384073805e20fa005c47310f6237c44087e710ee42842ce80530462356c01a846105660b447d1890b0f9a17bca2b827b2772587c1e0872705ea09643d5811d214e20643468685065e3efa004ce3900120d8c18d400980be38e48c3945910f6237c13b80a303c2002472c90f31c660a348bd8f6f189e3d6c159874d06ae17bc7ab85d50c25002605181e100be38e40438e51230e516444087e70fbe21dc2cb82770212313c7018f6f001201e403981e31eba002c09180851052077c40a8f5a801700d423080b72c3e002c12640099c063dbc00480b7049a01d40f1807b1eba001c2a880cb04a101d601a846100ea037cb0f8f5d001715447ad4009806a002c00480af027a01ea084d45911021f9c2cb803506ae06cc0a7814b001647f205bc2b3006a11841688f5b2c3e01cc9e840a39c72017c2d88d5104564c3c15991870b2e09dc7bc81731ed606d40a4408784fe09cc7b640858496405a02fce191c7237ac13a8e5101463874987808500be386a042ce191c7237ac0518e1d2722012c115930f056600b4865831b1c16165c2398877110221ec85087e711be021462782d11bfe20fc3e6827b28ae4f449dc84e1042606d4393918901b6431a042ce0b08e622043f387f910ee209443d930f05664e44025802d0026165c2dc8c9f036602d41fd962500020864003800b010a021c903833d1c0a55cc1b0825d016e17ac17e88450fe207c4084816f1d9d02de2cb8281016e4a14b7b40a39c723864705829b0636028c009804b0456093c70d8473024e21ec2b786850d161a2446f8e051c260cbc1e087cd1bfe20a462782c710b5093e70c8e391bd609d417f8e50824f386471c829b0636028c025822b1bd6382c2cb84610b7208c4239887710fa21ec08d856d1032239c46f8dff0bda383c09390cf049a0f041ae8e050aa2313c1ab832c824f38e415982e0814738e4705824f215e16bc1598e1b014636ec16982dd1bfe049c62740a39c7237ac70c824f0b5e386c85782b31c1611842dc847310ee21f443d88e711be028c2b68dff05c30b446278357061d028e71c90af049e16bc70d8e0b08e621dc43e88e710f6237c0518e13056615bc345885b1c0a313c0ef82d107821f346ff429b86c638e2051c2b31c3216546f585b91c721a240518dff05a2313c3a686b30baa159a0f0ce1d03c23dc20d7cf5d1c0a09dc7df41a182fe093a0bdc1870b1e0ac439b829a821b0ae49fd4063850e018a07cc0390b3e06ba074c3a92951039e21d837881cb25fc159810d01d603a4072800301f2068415680e7004e15d42be85e706620152073c0e501d2043407382b301f233a471c40f9821a03a40bd94ad01f212420bdc10d1c7203e6013810d2b8603a40fb81ff050a02e415e8c2f01920c144cf8027006a03a40fb81ff050a039c07580f902f6) (ReplayFast.packedGroup 6 0x39635387ab0ba603940c940ed83e20452072c6cd0e25037e3708ed481970ed400040b987ba42fa05bd08724a2032a05ac5ff0c06046a053c6bf0169018e02480630975015e02b80b903963c22050c9f101e1021e2ed825680ff0a8c1f1407385a632d44488ddc80d71ef40b680de80a73c443298052809b1afc722810880630d14018404b981a000c5574047a76e1032017c14502b61b5418a90e7010d00561a08dc4802752b47aa84d08013001424a80472026012c00a8fb90d32080c987921f002650041e0802f1cd63fbc023901300c602d4004402f846e03d416d40159fde012c1018e6b008e404c2d485d3201600547548e1102e63524090804d1f961c3c85b82e5056640442ce820b0af20cf40178fdf2bea3e6a026cfef002a3aa419b900a8097402c00a8ea91c2205cc7f7804720263bf413788171eca3ee40e18699047216a438780f5239d011e00a8ea92016011c77e83590b463fbc025804d1c22449c0b981e31d223ee440d9008809b01c4035404b9f96011c77e827900d5011e00a8ea920163fbc0258047246e403c37882cf1f72039405b404b9fde168400a8ea920161a9c6a48e112a0e05ccad881e3201e21dc7dc90a1009a3d9487a921f216e012c1598e6b00fe0f5cafa82df1f3601cc808407f8566402c00a8ea902e60f2c74881b3014e40247ef81df10520b7c1e08f9b05324042026d00b1c2256c443e88e711021f642d580151d5205cc0f18fb90b42354490f8115001e35ecaf98fcb01360d8437a835114fa2d441d9807f24ca0f2a00ac005002a541c910900e802b0054002829e802b403408190091dfa3fbc09185a901da1c3c002804d27f24ef400a8fdf05ca4bf2026c12301da3bf47f78103201238449fc80151fbe0cec7dc942714c9005643b88a30e1e16a423385d3201600547dc86911b3e4e8c6648ffb0a0e14b429885c3021a1f3c7cd9003047646eca0280a10d26120c263812b02de0134229849909760b04b52410d90f6237c43b8fef0b4a08bc6a48129009a4044086814d094e1d2485341298e821da40a69010824713e4081c1031dfa13dc80980051c2200cc80690110e963fbc9fc888110fa21ec41188e711be43ac10b814d1fbe3ee44148f9a820703b427b80cd00f903b600281ce81d705fc8e740e58342002a05bcfcb0d4e174c38c8d2a80d700147084015849e0052026c07d050e000c06781e1018900ae22f806b005616ac076402b809a02dc159802b08be16f2035c5c500d609a41bd845f005602dc74f86ef1f663f5c1678fc4809b117c07e402b88be026c22f800501ca00ac02a82b3009a2e8a015c239025201ac015845f0b8a09a41bd8005200e015414e80eb0b4e16acae540eba00e001402a8c430caa1e2c11c85c504d214bc0dc40e58b8a01ac134837b200e117c10280eb01ca16ac85b810304da0c7c1688775244e0e12081c20501ca16ac035900708be02c4076c09b239d03962e280e4816316a405840eb8b8a4884072c06b04d20dec22f8057016f01ac803845f040a17142d4809b0bce02c605b86bf01621dd2065c7b50f5e325205cc34f0669026e002806e80db3b4c77f82f31df101a6110818880bf102c490402d844e066a00cc25512361e041b64001800a006402f800100da114438790b701864d5c016912701da01a40758a7322520a1c07281d101365a940b18146813744e46f58449079101a600c805f005a03b4002800100da42dc89387c50e12026c2f185e5040a07fc38784510206048c73d80b929061fcc065960f24c201a409e41238032017c0368005000242dc01685e5224e03b4102870f081a583c065848f29065aaa05cc005000242dc9ab8e7b0172570ca41826f22723c1c0e6892282070034002805f000201b438787090bba178c01681d701db0014000806d0e1217742f185e503c2048c03e80eb225204ca016c05f000a0004036870f0e12282402f80050002006403690b70e1e114408c802d01da0014893848f08fe032a076c4510232520c03e84ba819700149ab81550522136c149402d800a017c000801900da42dc893845102324d5c38787c50dde10344fb82411baa00b40658e4b0976040c0f08a3d0072052489c40cba92a520c0658141026204d419483d1061100b60028001216e114408c9357001e00b40a385f700fa140c0cf8195227101b6002831d0001017e00c80fd08a24234002805f001e053c0778ba70925017e84680052be6124a00cc2e1003225cc3e29095045207dc8f6870f216e01f4002805f0b8a57cc1c7820701c20bb41628aa7164a2f6c03c85251c29017e002805d0186017c03682bd06020b12036c2a70995017e176927b008b0d5423a40198f8a42540f9818705c2006457483e6803300144b982e1216e006402e870f0e121f148f68187008a028c269969b03321cec39989c52c4601b417682c503690116170805f000a25cc85b801900ba1c3c3e29095045207cc8f687930bfe0f9407695612a22588c17681b500fa01120dac02907920f62076c97305c21f1484a81f30f260f9485b8005003201743878229030e03b403e800501861bbc2fb8f0f0d0a0c9c015802d23ce47cc1aa874d1e0d017e4b990b70f8a425411491ed040e038403e805e833300143e280a32d360ab200cc9730e121f1484a81f32be6006400d81992b7e06d413842e18016)) (q (ReplayFast.packedGroup 6 0x33c0028229008e046407680288233002426a8171000a08a4023855301da300a064c171000a08a40238003279a038411480050a6e0a1c00480c909aa4f341148171008e0014978811901da26f40148e210a9e2ff427890b8822b05c40238115077d05c627a80fc82df05bc7e24095812a045a0b7cef704f2382a0b0c5ab0bcd01ae362806a808301043a58160809701e4a4c88c90fde012a0b4c3ab1c750336066815282c309448af415987ba19f203ac19d00ea12a40fa929082972b642a68ad28293104423241398022002a066c3eb019a1db208ac115061504ce00a8dd4809f0cf4027408180220202035c7bd00d5044660a8255185902a610482e6804f009c0548500821f02d415740cb81825452013d221004d02a60088972804f25cc06583b5008e1f1400291ed05de0b9cb4a82072a2a02d4af981630bba178c247802702f502560d2801d00ad01a626d8068810b1084087407d8f661bec8e88562804f486c24440118e1e0efc042870f004e372c3878010804f02140c3807d0e1e011c2d486c10f820dcc95782bf004e0444abf85c30b8a0eec1c3926903ea08140b081712a2a12ea042c0850e1e16a40998047080a0eec1df800508a60254054867e812b05bc328848f013e0252094c063029101f638785a900721b2c34b84fb018201f208ec21f042a2a82089c0dd09ae0ff2068c21901a100ae01581130aee0474a1485ab0566237208ec02b0b560acc2de402b823a108c08985e30aee00ac52c832e80570e5c01587890f2248ea08ec5a70ee500ae2bb857504720e0c0158f0f0fa1044e2d3841d0ee50436574918a81ef01e41c0406b94a61c5c3a9806b238d03a606d930680b7016cb7940e181da00ba068c0db0be100962a980250eae442c3548122819b0aa4399815280cf2d441cc8c2c802726ac1318067002502ae02383c501f9028e1098739226a02aa050c7b507464ada046c80b10ce36ac929922480b7154c02d40878d8a1ef405088cd008e0dda008c35300220234173969505de028c001800d077e0eec3e39095120a07cc82880870e590046051921f0b56080c008808d06a61794aee82eb077e0eec3e39095120a07cc325905102720c8cab340a38102028c328948f078605ba051d305011b01f4002808d0006028c07090070bca17842ed83dd091e0eec1df87c7217e0d2435c848881474b5c1ed408d811a523c1df408d86a625e203ec4bb008f01f406280cd008e1d8c3ae811d011a061c068408d821a011e27a85a7000a000c0de81e501465932017c11301ee304c02387b3005e301c3778b330a4a08745ef95930d5a03a401493df011a0fa425689070276153423c8071115a3034248936928863a249354113ad6a011a07bc0f702262fd207bc0470f662ccc10e802f180e0ebc950886d120603dc2e995e68227011c3d9802f180e2ccc292821d02ba41fc0148bdf028a0ea416393dd0ff6174c4548d1329ad011e6088bdf1666011c1d28b33005e301c2928fce808f032c5fa802f180e2ccc292804702ba13940cb95df1561011e2728029008e154c2a78c131e1a3032023cbf5005e301c599852503323e0a017cb33005e2ac4023859900f2037e0028e148097485c9a4402f860a00ba023c005008e00bc370804b01960152025c0df0bc62fd41d5804b060a2fd41d58ab100f2001401c8e07182606a4387923081bf1e1c3c580050145011e16e86e1008e1c4c5ef86a70f460e2447a8c1309ca121475680df17ea58fc00040df9226068c60640478dc223d4609802f0f0e1f14a238bf5181a1534a9d804a805f00a40178c13008e2fd406f8be9072a154c02540df805e304c014804717ea4afc438886702d2044c608807501bd044e0178c130052011c5fa92bf14ba21c206fd04f041a3032023c029005e304c5ef81452b2630440b183a501963a7c25b8054805f2f7c014814501be0e94023802f02261664065937882273b546068fcf0196153c16b8193297900be0a282110dda1b845f48c1105ae1664a72802f0d4e1a845f74047874a00a402383eb07ee2fbc39988c10b323f3c089807d255d044e1d280df0f8200a402383eb07ee2fbc39988c1182205142728ed5181a153c1ea81592382541491d8026808f002455884e5008e10345e78edd01b63034915854f032220445f440df805205145fa83a102fa012c2a78c0d0e62599c06f84e9085230442a38d271d4252240f981ff025212840a581130819012e0cd804b180e1494599404b8336166411187bb088a13942278dcd10e2031440585e3051a2ffc20684d703a200143378bdf00aa00a40be83b714422f84025419b97be475ca3d91d7007205f20cccbf502fa2f7a0a8c2f102a238d40954195844e06746f480c103b1064e1f591688157154c0fc80ab0381021e19182d5010d06261cb83bd1f9d03060e98187018205d6002848e818303040ba408d8a464d3c8e8808c82ff0b9c0e982e882fb100c200802882db00d40208dd482130eac0844045808a41ea0a7c57b053505362ea81e8828f136c133413d8f620d9203fc73b00fd04d636289c28267093c6c741318f720b2204ec1ff013904a6024820081ef149c07b412384660fd208acd07039104363b480cc8213086c0be4023880e008a04ec1f30139016e02d92b903d60d7c46241038a9a292a05cc7c7017103d610380630479) (q (ReplayFast.packedGroup 6 0x12c21a2c479132d049e3e090d3024d0bae2118278853f0a7c1754067874a019a1a1c2c907320c3a051c29101450d06017804981560124159816500920cfc01d84688093140402482ac867f0a6c15642a9814a0ab20f9c1f309b60c02147c03b055102c638b871b0d7e1b1c058850c839f00bc26d81ce80df01bc14740a380de028a079c06f01e507b603781ec82c301bc0b0411d80de0472088c06f0221019e0378066805f01bc01740b780de02da16dc06f05b50b8e03782e2848701bc121433d80de118a092c06f0249099e0378266818f01bc063433b80de0d1a030c06f00c10ce60378dca84a301bc128429180de0a42120c06f04810cde03783cc866b01bc52a433380de0e2a198c06f2c690cbe037895a865b01bc771432b80de45b2194c06f2955085e0378216842701bc109432780de473a106c06f04190c8e0378ba8864301bc61641e180de078218fc06f18690c760378c14863701bc59f431780de318218ac06f19110c460378c1c837b01bc0de430f80de2dfa185c06f18e10c260378c84860f01bc63141b580de06d20d8c06f0361064e0378192860b01bc5dd430180de2d4217fc06f18990bde0378c7e85eb01bc5bb42f380de2d6a177c06f16390b9e0378c7a85cb01bc611417d80de05f20bdc06f02f505c6037817082a701bc0a942e180de316216fc06f19190b760378b9e85af01bc5d742d580de2de2169c06f13050b3e0378c64859301bc633411980de0462163c06f14050b160378a06858301bc5b442bd80de31e215cc06f17810abe0378b80854b01bc640425d80de323a108c06f1915076e0378c68821301bc61240c980de032207cc06f18a502760378c208077001400884948053199c1614007858a0bbc003806f0052104401782a9049a07c2003c2a5022e0b0c17782c5013a166c1aa8045058a0bbc72582c303563bdc27c84b908e600ec41f81ef2816185c40d88771dce001c2b583611da6209477282f104b90276037803905da2cdc09d81f1035600bc73a8f09042203e47d3809d03b6089c5fc84db02110aa6154850104320ab605584ba855302ac3b9410188e621ec46f88810fce21dc850859b1a3e420c66f93ad2772040471b40eb80de03aa153c0c30bee11dca05887d0ade4ff20a5c36f02950a76a148056805701bc14e84230536001404383bf08c611a401583e0853f0a6c173429d800a02ac3b986c900de09e41f8429b9ac60d8c280429980de266a108c23f008a152c19d8fc08093030402483630566086410882bc82cb004407e4159811e50a40b2408181b60c42037c00500de02040ac42979e0e3bd43a68f08852708cc8bf42158182588c10a428f84a209040638145074a3a7a125c74b06b2092a146c7ed0fd2215489e80188403125c258409b81363104100824d89b6002204dcb49040220d400287d10499013e04380be807f065c26b84db176e026c5dd4031807e00c2015c5a9005500fe01f804e850f0f140ea427b8022381a13cc0ab061509c629393dc81f30ae407c408987560222026c5a90099092e2cf90db04f620ea10dc4db0496041a0f6d4b909b6086a079c0f303d9028e62c8a03140e2ea40518c3484df023448b414b86520cac00d8cec81f7030407a40b98876036c407409b87ba0a5c04d80b9077d01ae1d385d501f61e0430a400d801a01aa001c003029501d60068074823b000c08e4021801a0082086c00d0219021e006808680a70034029404d801a0132136c00d1db907b600181ec8457003411540d38006034a092c0030249008e006802280cb000c032426780060fb2063c003018d0986001831684bf000c13042498006092212dc00d04b5095e001828e80c3000c0304251800627da127c003052509060018374847b000c2f9422d800608b211dc00d15d108e60018b04846f00347874233801a3a5a117c0032c3901de00180768453000cac2421f801a391a10dc003072108660019482842f000c57c421580063122109c00315f90846001861a841b000c545420b80062aea104c0031595080e0018ad88403000c56641ff80062b220fcc00315a107ce0018a7c83e3000c55a41eb80062a9a0f4c00314f107960018aa883c7000c55941e180062baa0ecc0031501075e006858e83a7000c56041d180062a4a0e7c003154907360018ab88397000c55b41c980062b1a0e1c003155507060018abc837b000c57d41b980062a3a0dac003160506c60018ad4835f000c55f41a9800629ea0d2c003158906860018aac833f000c543419d800629fa0cdc003151906660018ae2832f000c54c419380062a820c3c00314ed05f60018b0e82f7000c56f417180062c420a9c003158504660018954822b000c541410f80062bba076c00315e903860018a9c819f000c58340cd80062bda064c003161102f60018ad280bb000c544403380062bc2006c00d00070c140b88003077e0a1c067800525e205c4143917b0dde000c02383b7019202f406681531c12017460b8ef506de0044019854b1f6a3fa43458271021e0af49cc40cd819200149788171050e45ec0018047019a253c60b40cd82e2011c15480cd04be46aa064c003022a10ca001c287019e45ec00282292252032497881af0006221a064c005225208a40028a730362002a001c0050452032429b8171000a08a414380470006033c0708171050e) (ReplayFast.packedGroup 6 0x7c403c8b36807f003429281b480670194019803f049a0b0201fc03f00ca149412682bc806700cc06c8125001101960048033007e049406c810f0a4a003201fc033010e00fa029c3a5000500fe029803f03164062029c0490012014c26d806480a70a1c0f2403f809201f403f803f03ca065c06a8e6c807f01fc03e832f009208840298e6d007e159446487ef020e036c5e680d5173500fe26d8065007d014e06f807900fa0cbc089805280ff01f404882a5019a01fc10d80dd250631da048c553203101fe19782a5019a306ca6d84db04c901f605580a500120634092406b8cd6000a029d28316c900ce019800880871754966878100f900ce092803305ee01ac1828003009200bc055961305ce153c0298043054901ae019806780920196143802e8067136c07680030092079409280ab2c260a1c01981970a9e014c02180cc80bb0ad402dc00505b5010e01584ba806f03f401b8005008607dc102825f092a01460088500808745ec01b8261019600ec02d845100a2000c021814080b70bb40014051843238cc0aa8002806f03040164013924e000a006c067030e004c08a80030806003402e80ab006e039c0dc4037810e004c08a803700ce061c006805d0322066c00182a90141004e0098037801a0174033854f030d004e02481e9002601440dc8067041a01240f4801315ae06a4321843b0156003402e8187006e031c027819b0006014e392841104de4662027c415004e1f1424a848d00a658fc032823d09020244280807f046500de006805d0e4a019c124820d0f6e061cb3c88b51186137c469803703361f146ef8eeb01ca497400140378daa1b4c0ce904f033d004e0ec800300ce061c00981b907fe003402e872b015608340468863122e44048c49199045e1a9c1f7819a802701240f48067030e108c00183f71fc5003602d800d0156584c063400d841a00dc0dc87ab001a06a43218067030e4ae446388c31192240c89e88ef009e01d40ec81a70e7a10541f3828b0006026c035911105f6067413b819b04ea004a04dc20d0352190c12a82fa80eb201c001404f80ce061c02f8114806f02ac39880f12b12045401b8229130a08b476a81a329421ba412d403784da031a006d283018e00dc0dc80ab0e62019c0c380f12b120454001822908064b1c116800d009d00de01b9283018d00de033818700be045403381872572231489988c310ba154c12482f115ae076405782b710ca258c9ba94571066201c01b81210fed019e143805b809207a2027d2af1da9012e0df814680270ed405e400d81ae5282001c00300960c8421c80130f661bbc006825103620884024802f01560c040f6852902b6584c14380f9064625ec86488c701fe450a025c0130f661bbc006825103620884024802f0156584c143922b01f20c8c17f82e3032225ec46388cf11560c040d8815d29ae02e423c93370639004e02580bf009e026c4d9804b017e013c04d8301036201240178079004e003412882210642019c009815b24360c7408880db051a0414052828701b2019419182911cb5013e02580bf04f20b84024802f009e102c03a404f817e012c13c82e1001a0944024802f015602dc994404b80b6013c025809b014621c4b2340a3809200bc02d841d063e109c191804b0136003412880ab1196202c0a7855d2cbe12ea02dc04b07d6003412881b10442012401780ab05c2016c05180b790e2584c1438323011a03e2051c0b70135016e1708049005e016c03ac2870645016e025809b07d60034128855301b20a447c1404b801a0944024802f036210542118421063e0b84191804b017e0364051404b858e0b14024817706010036024802f001a026c025842300b60b82025c075017e06c4025830080eb003404d81b1009200bc175830100f20014704807501b60c7456b8a57067501d6006809b009200bc17582e1060206c411093070fde23240dd937125720a4403a80f8826b056c146405b858e0b140d8841508420c7c02d8322801b0c040068291114d003644780bf088a02ac006813517c20b84199807b00eb01d4191400d911e02fc07c844502a20c8c02f854f05c2090c1c4800c82a303e42228049005e07f4170854d0756090a0a7c7b312f609b407c404b844225bc02540d782a21b2411540d38f72190c528891b04fe20f2001c003001102f60028e0680471054b08400389b6034c05f80ab04a2021cb098203017a000c39280230f8a026c11180d703d60a1c133825701cf023443893288047034c05f82510156039c1c48023094612c2073c0bf04a203640fc80ab2c2602f412781f302ba021c1018003043a292c46388ab093e1ffc7e787c900e2125400881f903e6093c7958ff12b7a407a06cd5e32bc2053c10f40d389b60944069847f2456123424781ff0ba601c43f281f281a7136c05582512c2602f407380d30a9e079a069c0ab01ce12c424b84db03f21b4c37780d304a2584c05e81cb0cce0d2446388c3120622cc19280d90d4e08243b986a107d63e0c04d43499422079e01c8266839702ac83940e789b61bbc06980e701560944b09800320e5039e26d80ab04a2584c05e82030e4a000c0fc86d30dde034c3d886630c1a079c0f5874d050e3e0c133809b243a023410480e715ae072a0f3c7b10cce198c1929421120e079c4658a4a82eb11fc0ba43478156)))) (q (q (ReplayFast.packedGroup 6 0x55cc52b8193100e05140a481e10046032203ac0e90fde232409a81db26e24ae4167822505ad01c61c4805c80df010c016804b014201640be80e90fda21543f4913d00de224c934847924ee11fc18a406f82fa0244164815b00310166025802d00b2084c915817d00f202441dd80bc80b301741c4804b008602ac050817500b206f401c8005091e11e403080330f76113c438889704021312030c71106820bac071936f004e05c40bd8193082a000c0a285532aee078202ec04d02ce002a02cc4d7009601e4055803902ea0d0415980430bc6177404f8005058637ac70582550a920c5c2f493ca809700b4187800901b2031a016c009005a031c015834105661bbc025838900b201741df828705de1bf403f82ae80b30cac91583ba809700b4063802b0dde012c7e7800506320caa025c02d001a1bbc03a402d805a174c01cc0050ea2002a01bc287015600dc01c8553026e584c03040398156584c120403780fe0cd2016c02d006e00ac1a0804b007205c42a68553019208940c94039815600e40388192809714a41d8802b06820284ae788c712061bfc35380ab00061ab40b881370a1200e406481e120da064a01bc52907621ecc0508079006e573c0c188c7240a240c14486ff06b2000a01bc02b008600b41a0800500f20aec3d985df0762025405586a72dd60b0c26b874b0422076c915825c805b14a41d8802b06820acc3d980430156028401992a1276650cc161886d10e221a42cd920512061fc489e80ad0e02238436886cf114200b403c808901a2092c144402d8232137409192d280571bbc021843b0156028432185d500ee012c26d800d076237b4294802d009200cc255943327663bb401586a70e96140425d808d03123f3c02c80fb051d00b61d884db0baa1ecc047803703320184938922b019e1b4c1388c6f027600b40794037811e14a41d884db0baa022c01b95cf118e240c03787e0806f154c05180372cce03ca051c03701c1023e05582be80ef1bbc02584db001a0ec429480772ced02360cc922b00c1022e29487b30da60daca0f874518dd01de02584db001a14a41d886ef00ee0eec7e740778006012c26d800d0a520ec42ea80430c861ecc21d80a100ee1b4c13895e706d6507c6378145027e241c3a288ad26d214c434788bd09cd01de02584db001a14a405080ab00ee573c46389030fc21a9c34382170472584c093407780921a1c015c1a10156085cb098287097600ac079404b8142010c32185d5015604f4a4b88f30a521fc4025800c806f089c8ce80370a1501ae1c4806a801f0bac3e28415000a44740058a1903ea07dc16880770eea172432a8ecb0b624e44007829306fe09a203bc7c523f60a042e3956e80eb000c4b783a709b60c3a038c54f00ed01be35680028087022c046800300de01d40478415014602bc02182cb014d010e03780710822010c01389b3001647ec60b40a380de02ac3e0951f2ca2142439981ad0271010e05080b10aa602dc0068b4109b61ab4021408f80de023c057807f85d601fcb28408f80de01d4055808f014e0354210829f279e12e2047c0b10146023c05bc0792b260692058c15300f20c6a057c1c900f22d0a053c1d100f22c52051c06f0aa6023c03c866b0a4a082c0d7958f01c60732047c00d2d662cea03ac389074a0e9c8ca9651063600345a18b151682136c03a8973082a2cea045c08d00de022c21184150842000c053808f074a0c6c0068b43162a028c59d408f80de1f1400280030842381c22883b5015e002c13d850101ea488404740af800a000c131814323f6081c0998e04814f001400180a7074e02bc14285d502120b74ac9831a815f000c13d833702b202a69108500814f0b940d28ba11832309c051c4db00e9022e045808d00de001405180a72ca201bc22b81f508b21e2400289731c2a0df498b81811c2d029e7048003014e37140a281b3036e0c6c085800c814f000c07a803b038d028e03782dd03a22c543db84db029a2e843e28973004e42541c4800b03ea38b4a5692611739022e037808d01560a7c02481ab01aa00146dd914d1c1607bc06a8dbb044e022c707919d279d0286110821d0019025670c827b1c39023602481cf001101be024809500de002426d81cf050e0742037c06f010e00cc04a80ab011a09340e4408d80be499495f840b09aa21c404681c12c26074a04ec04d000a3a7c38c90cb143101be01980950f7202ac02483ad220621c4465806f145a002426d81cf03aa00340e081d10a52584c50881d280df00cc0028b4100de069204ac095009200bc0a980ab0066002426b8311013a0a1c16e409d813a021c084409da57e102c438808d2c26027204ac1530066001418d806f877e05a202ac0ab009a4884037805502fe03f2037c039067101569108003009a015c9108003066e50a41e88116809b001402a85010e0a1c2c2ee85e3015601346a8823302f212e2026c0550a021c1438581650bba01340198459082a4d7c0fb8233016207141f0404d80aa111428086c502ca178c05580a701520ba406a842d021a0134037800880ab488404a800300ae015435184f8812b1c1438585dd046605e41a3405580aa02ac2f19153046e028404a82e8814302ec151829c81371704095833881230d0c1d8839b05e501fe01d8047031e1dca03bc0772b1101f603c892880cb) (q (ReplayFast.packedGroup 5 0xc0c7cb4017802e000a01cc12d01960aaa01bc23f05d9006e001801d000a08fc60b83550fa9002e001802d003a002c0088295002f001411f801706aa030a00bc005002d002e001802d003a002c096803b061a00e401b400b800600b400e823f05da002c9f3801b1b2500e60028392806f001411f888a805b007411f8003005a045a00ec037003a0ab201bc50100761404016c005047e0f8450c80298b5201341934025800a08fc0b7402380924ef200cc447253e0472004c00300320024129800b002202ac161801f2b7600142fb8043001e05b423b887708c2030c12c8231009200b4153860902d5007e00880a88013002401980a1001e00641c495ad10da48140558029050608fc3db88bf0586010c3218869227a0bec01c8011003e3dc48a880411ed5007e04f8038803300cc00780ab003200341d5801f00463d7c01288a702ce08b2012c09f0079008e00280ab04a60914005401f801e00cc00c800d075602f40508033026221c446583ab0156007ca6a804d0079007e0b9809c8033010c00786430142136c06d8019003e56b405e827710d244f408f401981b6136c32180d304e609d4034400f805a012c00c830f001e0e24001838d05e60134b1f400f800600641a0804b005a0c3c17582af0f8a008c0218025017a02141778411009a003cb1f918b04d64132012c2eb055e1eb400680db05ea0b4c15983b505e609540af86db131a024c42988570efe191447c884305f20a1c1778411004900660258023068200b402180a1003205f401f81b505d6014c0b88fcf00d60ed40c9800302f610844c68859032a232c08180c88033012c01183410086028403c805105d6014c05e83b500060ca403a84d7009e03dc3fd87ff227a2144463801903b600dc150404f85d61574292830904ba0c1c14382b9009e563c185405192de012c011832b005a0d0416f815d0086036c03c80ab014206143fd88010ffe44f43f788c701d20344052805b006e0ba42b0828b0ef60bf2025c023005a028401987bb009605f418782df06560a6403e404b800a00cc3dd80230682010c050804b00b20eac227886d0ffe017401f81b51f9e25dc01c813b00a1017605080330f76010c1a08023000a012c02c83ab089e21c43f880ab037e034202cc0ab001a0bd406380db050e0bbc04384952c260abc02682d516360e2421a9432809700cc01183410086012c02c828705dd016602f8087055d012e3dd88a7010200fa011c0430142012c02c806f004600cc3dd83ab089e21c403387f1010e03a40b8807b0325008e03786e100b2012c1a0804301420bac3e280e300e20174001807502e201843d6871302c6) (ReplayFast.packedGroup 4 0x1442e1804108ba132400584bd002a395c00e40258006031400882ed001210540628011078a006627e81df0061002600280c500220f14004922100320a7c1df86ef0bba178c05a803f004601640b6808303ad00660628009244200441e28019018205fc03982cd0dde02d4161803f004608dc00380828033002400183eb018a488409d801107120f141df86ef00660b0c01f8023003205b4436884f004a1a2c00391f28013031400f83bf018a00441e2803100720dbc004804f100a08da01cc011153d00c6161803f004600e401b80310059016e14d84ba801f0bc4007402b85e200aa004c2f10011001e003820e80b3001c14b4053800e01b2021d3370085014600380b2809f1414021404ba76e010a020d147008500fe0038ef6807b001c7804039800e39fa01bc0071de100b60038dd48053001c7794025800e0d6a011c0071e1100760038ee68037001c7694015800e3bea005c2f10561001e055800b000e001411f8a1907c2009401480570045002e005803b09760fe4065400b8006006c0088007000a08fc00582d904fa005200dc007047e050200bc39f0065002e003823f028200442434007805a00ec016804700060124005801d0626001411f801b048e00dc09d8039042a0b0c00b80071cce03ac0a58e091fd23f64080823b0236))) (q (ReplayFast.packedGroup 3 0x31400892210022000c00580c500120134007801480230f1402d800b018a00240268013001f16a419e400b801e0314910800a801f002c28080c500120134196809b02c1002e0018009002e00a2004c0050012031400883c500161bbc01383ef0e12177452b841508a2007c01682c3007a00fc01181fb006a1184ad888770032018c1f9962301de04a40ab80370042077409782350d16006c02991f30082003c12c86788017031400f80c50022000c0058025002b025c07d80450045002e0048415004a031419b9429066211442108063078a00440fd802d007a00fc48888772146228c09496230776081c0ab812f209e) (q (ReplayFast.packedGroup 2 0x4a002c043068a0022001c33f0092004401480470586001401680170076001c0018064802f000c1474015800603f2009c003005d000600180008023000c04c400f8006078a005c003038500260d080038012002c06280032ca2013419c40038a020024062805501ea14040048003018a488402b400b800a) (ReplayFast.packedGroup 1 0x70092000c3db800d014200040078529005610242ea83b10016012c0024003849a001a000c00300020ed400a40078092)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35862 : (runProg 6 (evenMask 217) (s35862,get4 s35862 0) p35862).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1.H2 := by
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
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
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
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
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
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
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z923 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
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
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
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
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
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
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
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
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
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
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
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
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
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
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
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
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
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
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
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
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3343 := (m.bitC 2 2 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3911 := (m.poolC true [21] [16, 32] 1 0 (by decide))
  have Z3919 := (m.poolC true [25] [16, 32] 1 0 (by decide))
  have Z3927 := (m.poolC true [28] [16, 32] 1 0 (by decide))
  have Z3931 := (m.poolC true [31] [16, 32] 1 0 (by decide))
  have Z3971 := (m.poolC true [61] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4029 := (m.poolC true [7, 44] [16] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 44] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4067 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4111 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4399 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4409 := (m.poolC true [25, 55] [16] 0 0 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 61] [32] 0 0 (by decide))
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
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 26, 44] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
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
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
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
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5973 := (m.poolC false [3, 23] [30] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6296 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6360 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6373 := (m.poolC false [23, 39] [30] 0 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6376 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6382 := (m.poolC false [23, 43] [30] 1 0 (by decide))
  have Z6384 := (m.poolC false [23, 43] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6389 := (m.poolC false [23, 51] [30] 0 0 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [18, 23, 40] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [20, 23, 40] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [23, 40, 43] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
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
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [24, 36, 43] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  intro h20 h24 h48 h76 h88 h90 h100 h102 h104 h106 h108 h110
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u84 := (R u20 Z970 20)
  have u98 := (R u106 (R u102 (R u100 Z1749 100) 102) 106)
  have u36 := (R u100 Z1818 100)
  have u38 := (R u102 Z1924 102)
  have u42 := (R u106 Z2136 106)
  have u112 := (R u48 Z2454 48)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u47 := (R u63 (R u48 (R u15 Z2411 15) 48) 63)
  have good : Claims4 f s35862 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3436,(R (R Z7538 u24 24) u88 88),(R u1 Z4 1)⟩,⟨(R u79 Z749 79),(R Z4404 u90 90),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1511,Z5395,Z1511,Z1511⟩,⟨(R u113 Z2743 113),Z6781,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R (R Z188 u76 76) u84 84),Z3641,(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R (R u20 Z991 20) u24 24),(R Z4739 u76 76),(R (R u20 Z991 20) u24 24),(R (R u20 Z991 20) u24 24)⟩,⟨(R u100 Z1797 100),Z5751,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R (R Z2910 u88 88) u104 104),Z7040,(R (R Z2910 u88 88) u104 104),(R (R Z2910 u88 88) u104 104)⟩⟩,⟨⟨Z364,Z3859,Z364,Z364⟩,⟨Z1167,Z4889,Z1167,Z1167⟩,⟨(R (R (R u106 (R Z2188 u98 98) 106) u108 108) u110 110),(R Z6208 u104 104),(R (R (R u106 (R Z2188 u98 98) 106) u108 108) u110 110),(R (R (R u106 (R Z2188 u98 98) 106) u108 108) u110 110)⟩,⟨Z3096,(R (R (R Z7210 u24 24) u88 88) u108 108),Z3096,Z3096⟩⟩,⟨⟨Z588,(R Z4110 u76 76),Z588,Z588⟩,⟨Z1389,(R Z5055 u76 76),Z1389,Z1389⟩,⟨(R u113 Z2532 113),(R Z6476 u108 108),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u63 Z3241 63),(R Z7343 u98 98),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3495,(R (R (R Z7561 u24 24) u88 88) u110 110),(R u65 Z28 65)⟩,⟨(R u48 (R u15 Z767 15) 48),Z4464,(R u48 (R u15 Z767 15) 48),(R u48 (R u15 Z767 15) 48)⟩,⟨Z1540,Z5500,Z1540,Z1540⟩,⟨Z2783,Z6807,Z2783,Z2783⟩⟩,⟨⟨(R u65 Z239 65),Z3694,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1057,Z4765,Z1057,Z1057⟩,⟨(R u102 Z1899 102),(R (R Z5974 u24 24) u88 88),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u113 Z2956 113),(R (R Z7084 u24 24) u88 88),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u1 Z414 1),Z3883,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1273,(R Z4920 u76 76),Z1273,Z1273⟩,⟨Z2241,Z6292,Z2241,Z2241⟩,⟨(R u63 Z3125 63),(R Z7233 u108 108),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u79 Z657 79),Z4158,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1406,Z5100,Z1406,Z1406⟩,⟨(R u49 Z2549 49),Z6600,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨(R u127 Z3261 127),(R (R (R Z7407 u24 24) u88 88) u110 110),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3539,(R (R Z7623 u108 108) u110 110),(R u1 Z45 1)⟩,⟨(R u20 Z875 20),Z4534,(R u20 Z875 20),(R u20 Z875 20)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5539 u90 90),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u63 Z2814 63),Z6881,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u102 Z282 102),Z3756,(R u102 Z282 102),(R u102 Z282 102)⟩,⟨Z1093,Z4808,Z1093,Z1093⟩,⟨(R Z2001 u47 47),Z6058,(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u106 Z2997 106),(R Z7124 u110 110),(R u106 Z2997 106),(R u106 Z2997 106)⟩⟩,⟨⟨Z465,Z4002,Z465,Z465⟩,⟨Z1296,(R Z4964 u76 76),Z1296,Z1296⟩,⟨Z2339,(R (R (R Z6362 u24 24) u88 88) u98 98),Z2339,Z2339⟩,⟨Z3177,(R Z7255 u98 98),Z3177,Z3177⟩⟩,⟨⟨Z695,Z4292,Z695,Z695⟩,⟨Z1447,Z5180,Z1447,Z1447⟩,⟨(R u113 Z2622 113),Z6731,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨(R u127 Z3294 127),(R (R Z7500 u24 24) u88 88),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3593,(R (R Z7723 u108 108) u110 110),(R u65 Z116 65)⟩,⟨Z961,Z4684,Z961,Z961⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5629,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2860,(R Z6939 u104 104),Z2860,Z2860⟩⟩,⟨⟨(R u15 Z318 15),Z3816,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1121,Z4836,Z1121,Z1121⟩,⟨Z2095,(R Z6132 u98 98),Z2095,Z2095⟩,⟨(R u127 Z3050 127),Z7185,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4062 u76 76),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1341,(R Z4999 u76 76),Z1341,Z1341⟩,⟨(R u48 (R Z2477 u47 47) 48),(R (R Z6394 u24 24) u88 88),(R u48 (R Z2477 u47 47) 48),(R u48 (R Z2477 u47 47) 48)⟩,⟨Z3212,(R (R Z7309 u24 24) u88 88),Z3212,Z3212⟩⟩,⟨⟨(R u15 Z726 15),Z4350,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1494,(R Z5338 u90 90),Z1494,Z1494⟩,⟨(R u100 Z2685 100),(R Z6759 u108 108),(R u100 Z2685 100),(R u100 Z2685 100)⟩,⟨Z3372,(R (R (R Z7517 u24 24) u88 88) u108 108),Z3372,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3455,(R (R (R Z7546 u24 24) u88 88) u104 104),(R u1 Z9 1)⟩,⟨(R u79 Z754 79),(R Z4412 u90 90),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1515,Z5406,Z1515,Z1515⟩,⟨Z2755,(R (R Z6795 u24 24) u88 88),Z2755,Z2755⟩⟩,⟨⟨(R u1 Z200 1),Z3647,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R (R u20 Z996 20) u24 24),(R Z4746 u76 76),(R (R u20 Z996 20) u24 24),(R (R u20 Z996 20) u24 24)⟩,⟨Z1817,Z5835,Z1817,Z1817⟩,⟨(R u49 Z2920 49),(R Z7049 u110 110),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R Z378 u24 24),Z3864,(R Z378 u24 24),(R Z378 u24 24)⟩,⟨(R Z1176 u88 88),Z4895,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2193,Z6228,Z2193,Z2193⟩,⟨Z3106,(R (R Z7214 u24 24) u88 88),Z3106,Z3106⟩⟩,⟨⟨Z618,(R Z4116 u76 76),Z618,Z618⟩,⟨Z1394,Z5075,Z1394,Z1394⟩,⟨(R u113 Z2536 113),Z6528,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u127 Z3249 127),Z7351,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3509,(R (R Z7565 u24 24) u88 88),(R u65 Z32 65)⟩,⟨(R u79 Z792 79),Z4482,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R Z1547 u90 90),(R Z5510 u90 90),(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨(R u102 Z2791 102),Z6821,(R u102 Z2791 102),(R u102 Z2791 102)⟩⟩,⟨⟨Z258,Z3716,Z258,Z258⟩,⟨Z1070,Z4788,Z1070,Z1070⟩,⟨(R u102 Z1906 102),(R Z5992 u98 98),(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨Z2972,(R (R (R Z7088 u24 24) u88 88) u104 104),Z2972,Z2972⟩⟩,⟨⟨(R u65 Z434 65),Z3895,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1282 u90 90),(R Z4940 u76 76),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u48 Z2261 48),(R Z6312 u98 98),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨(R u63 Z3136 63),Z7237,(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨Z669,Z4182,Z669,Z669⟩,⟨Z1410,(R Z5112 u90 90),Z1410,Z1410⟩,⟨(R u113 Z2569 113),Z6668,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨(R u63 Z3265 63),Z7423,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3553,(R Z7638 u108 108),(R u65 Z66 65)⟩,⟨Z889,Z4546,Z889,Z889⟩,⟨(R Z1628 u24 24),(R Z5564 u90 90),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨Z2829,Z6901,Z2829,Z2829⟩⟩,⟨⟨(R u102 Z286 102),Z3761,(R u102 Z286 102),(R u102 Z286 102)⟩,⟨(R Z1097 u24 24),(R Z4813 u90 90),(R Z1097 u24 24),(R Z1097 u24 24)⟩,⟨Z2016,Z6094,Z2016,Z2016⟩,⟨(R u106 Z3008 106),(R Z7157 u104 104),(R u106 Z3008 106),(R u106 Z3008 106)⟩⟩,⟨⟨(R Z481 u42 42),Z4026,(R Z481 u42 42),(R Z481 u42 42)⟩,⟨Z1300,(R (R Z4968 u76 76) u90 90),Z1300,Z1300⟩,⟨(R Z2345 u110 110),(R (R (R Z6373 u24 24) u88 88) u104 104),(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3191,(R Z7277 u104 104),Z3191,Z3191⟩⟩,⟨⟨Z703,Z4306,Z703,Z703⟩,⟨Z1468,Z5192,Z1468,Z1468⟩,⟨(R u113 Z2633 113),Z6736,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨(R Z3316 u112 112),(R (R Z7504 u24 24) u88 88),(R Z3316 u112 112),(R Z3316 u112 112)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3614,(R (R Z7763 u98 98) u110 110),(R u65 Z127 65)⟩,⟨(R Z967 u84 84),Z4692,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5651,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2880,(R (R (R Z6949 u24 24) u88 88) u98 98),Z2880,Z2880⟩⟩,⟨⟨(R u79 Z334 79),Z3826,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R Z1125 u88 88),Z4844,(R Z1125 u88 88),(R Z1125 u88 88)⟩,⟨(R u106 Z2110 106),Z6162,(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨(R u127 Z3061 127),Z7190,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z4068 u76 76) u90 90),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1361,(R Z5009 u76 76),Z1361,Z1361⟩,⟨(R u49 Z2511 49),Z6402,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3221,(R (R (R Z7315 u24 24) u88 88) u108 108),Z3221,Z3221⟩⟩,⟨⟨(R u15 Z731 15),Z4364,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1499,Z5349,Z1499,Z1499⟩,⟨Z2700,Z6763,Z2700,Z2700⟩,⟨Z3392,(R (R Z7521 u24 24) u88 88),Z3392,Z3392⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3462,(R (R (R Z7550 u24 24) u88 88) u104 104),(R u65 Z20 65)⟩,⟨(R u15 Z759 15),(R Z4420 u90 90),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1519,Z5415,Z1519,Z1519⟩,⟨(R Z2774 u38 38),(R (R (R Z6799 u24 24) u88 88) u104 104),(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨(R u1 Z213 1),Z3668,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1027,Z4752,Z1027,Z1027⟩,⟨(R (R u100 (R Z1867 u98 98) 100) u104 104),Z5867,(R (R u100 (R Z1867 u98 98) 100) u104 104),(R (R u100 (R Z1867 u98 98) 100) u104 104)⟩,⟨(R u49 Z2932 49),Z7056,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R Z400 u88 88),Z3874,(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1181,Z4902,Z1181,Z1181⟩,⟨(R Z2211 u47 47),Z6244,(R Z2211 u47 47),(R Z2211 u47 47)⟩,⟨Z3115,(R Z7220 u104 104),Z3115,Z3115⟩⟩,⟨⟨(R u15 Z622 15),Z4128,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1398,Z5082,Z1398,Z1398⟩,⟨Z2541,(R (R Z6552 u98 98) u108 108),Z2541,Z2541⟩,⟨(R u127 Z3253 127),Z7396,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3521,Z7577,(R u1 Z37 1)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4502,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z1551 u90 90),(R Z5520 u90 90),(R Z1551 u90 90),(R Z1551 u90 90)⟩,⟨(R u102 Z2795 102),Z6828,(R u102 Z2795 102),(R u102 Z2795 102)⟩⟩,⟨⟨(R Z270 u38 38),Z3732,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1075,Z4796,Z1075,Z1075⟩,⟨(R (R (R u102 (R Z1971 u98 98) 102) u104 104) u110 110),Z6024,(R (R (R u102 (R Z1971 u98 98) 102) u104 104) u110 110),(R (R (R u102 (R Z1971 u98 98) 102) u104 104) u110 110)⟩,⟨Z2983,(R (R Z7094 u24 24) u88 88),Z2983,Z2983⟩⟩,⟨⟨(R u65 Z446 65),Z3931,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1287,(R Z4947 u76 76),Z1287,Z1287⟩,⟨Z2301,Z6344,Z2301,Z2301⟩,⟨(R u127 Z3153 127),(R Z7244 u110 110),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z682,(R Z4258 u90 90),Z682,Z682⟩,⟨(R u20 Z1414 20),Z5127,(R u20 Z1414 20),(R u20 Z1414 20)⟩,⟨(R u113 Z2576 113),(R Z6700 u110 110),(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨(R u63 Z3269 63),(R (R Z7479 u108 108) u110 110),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3572,Z7642,(R u1 Z90 1)⟩,⟨(R Z915 u90 90),Z4628,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1644,(R Z5576 u90 90),Z1644,Z1644⟩,⟨(R u127 Z2841 127),(R Z6910 u104 104),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u102 Z291 102),Z3765,(R u102 Z291 102),(R u102 Z291 102)⟩,⟨Z1107,(R Z4820 u90 90),Z1107,Z1107⟩,⟨(R Z2028 u104 104),Z6108,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u63 Z3023 63),Z7173,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R Z485 u42 42),Z4032,(R Z485 u42 42),(R Z485 u42 42)⟩,⟨Z1304,(R (R Z4976 u76 76) u90 90),Z1304,Z1304⟩,⟨Z2358,(R (R Z6380 u24 24) u88 88),Z2358,Z2358⟩,⟨Z3197,(R Z7287 u110 110),Z3197,Z3197⟩⟩,⟨⟨Z711,(R Z4314 u90 90),Z711,Z711⟩,⟨Z1478,Z5325,Z1478,Z1478⟩,⟨Z2645,Z6748,Z2645,Z2645⟩,⟨Z3321,(R (R (R Z7508 u24 24) u88 88) u110 110),Z3321,Z3321⟩⟩⟩,⟨⟨⟨Z141,Z3618,(R Z7832 u104 104),Z141⟩,⟨(R u20 Z974 20),Z4708,(R u20 Z974 20),(R u20 Z974 20)⟩,⟨(R (R (R Z1734 u36 36) u38 38) u42 42),Z5695,(R (R (R Z1734 u36 36) u38 38) u42 42),(R (R (R Z1734 u36 36) u38 38) u42 42)⟩,⟨(R Z2884 u24 24),(R (R Z6956 u24 24) u88 88),(R Z2884 u24 24),(R Z2884 u24 24)⟩⟩,⟨⟨(R u79 Z343 79),Z3830,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1129,Z4854,Z1129,Z1129⟩,⟨(R u106 Z2116 106),Z6176,(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨Z3085,(R (R Z7202 u24 24) u88 88),Z3085,Z3085⟩⟩,⟨⟨Z579,(R Z4078 u76 76),Z579,Z579⟩,⟨Z1370,(R Z5033 u76 76),Z1370,Z1370⟩,⟨(R u49 Z2524 49),(R Z6412 u98 98),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R Z3227 u110 110),(R (R Z7319 u24 24) u88 88),(R Z3227 u110 110),(R Z3227 u110 110)⟩⟩,⟨⟨(R (R u15 Z741 15) u47 47),(R Z4376 u90 90),(R (R u15 Z741 15) u47 47),(R (R u15 Z741 15) u47 47)⟩,⟨Z1503,Z5362,Z1503,Z1503⟩,⟨(R u49 Z2718 49),Z6768,(R u49 Z2718 49),(R u49 Z2718 49)⟩,⟨Z3397,(R (R (R (R Z7526 u24 24) u88 88) u98 98) u108 108),Z3397,Z3397⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3467,(R (R (R (R Z7557 u24 24) u88 88) u108 108) u110 110),(R u65 Z24 65)⟩,⟨(R u15 Z763 15),Z4446,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1530,Z5452,Z1530,Z1530⟩,⟨(R Z2778 u38 38),(R (R Z6803 u24 24) u88 88),(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨(R u65 Z227 65),Z3688,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1048,Z4757,Z1048,Z1048⟩,⟨Z1885,Z5962,Z1885,Z1885⟩,⟨(R u113 Z2947 113),Z7067,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R (R Z404 u88 88) u104 104),Z3879,(R (R Z404 u88 88) u104 104),(R (R Z404 u88 88) u104 104)⟩,⟨Z1257,(R Z4908 u76 76),Z1257,Z1257⟩,⟨(R Z2236 u108 108),Z6272,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R Z3121 u108 108),Z7225,(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨(R u79 Z646 79),Z4138,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u20 Z1402 20),Z5087,(R u20 Z1402 20),(R u20 Z1402 20)⟩,⟨(R u49 Z2545 49),(R Z6568 u98 98),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨(R u127 Z3257 127),(R (R (R Z7401 u24 24) u88 88) u98 98),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3531,(R (R Z7592 u98 98) u108 108),(R u1 Z41 1)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4522,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5531 u90 90),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2801,Z6836,Z2801,Z2801⟩⟩,⟨⟨Z275,Z3739,Z275,Z275⟩,⟨Z1083,Z4800,Z1083,Z1083⟩,⟨(R (R u102 (R Z1975 u98 98) 102) u110 110),(R (R Z6046 u24 24) u88 88),(R (R u102 (R Z1975 u98 98) 102) u110 110),(R (R u102 (R Z1975 u98 98) 102) u110 110)⟩,⟨(R Z2990 u42 42),Z7104,(R Z2990 u42 42),(R Z2990 u42 42)⟩⟩,⟨⟨(R u65 Z452 65),Z3986,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1292,(R (R Z4952 u76 76) u90 90),Z1292,Z1292⟩,⟨(R Z2317 u47 47),(R (R Z6354 u24 24) u88 88),(R Z2317 u47 47),(R Z2317 u47 47)⟩,⟨(R u127 Z3164 127),(R Z7251 u98 98),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z691,Z4270,Z691,Z691⟩,⟨(R (R Z1442 u84 84) u90 90),Z5143,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R u49 Z2598 49),Z6716,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨(R u63 Z3273 63),(R (R (R Z7494 u24 24) u88 88) u104 104),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3578,(R (R Z7692 u98 98) u108 108),(R u1 Z103 1)⟩,⟨(R u20 Z924 20),Z4644,(R u20 Z924 20),(R u20 Z924 20)⟩,⟨(R Z1654 u88 88),(R Z5585 u90 90),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u127 Z2850 127),(R (R Z6918 u24 24) u88 88),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨Z300,Z3774,Z300,Z300⟩,⟨Z1111,(R Z4825 u90 90),Z1111,Z1111⟩,⟨Z2040,Z6118,Z2040,Z2040⟩,⟨(R u63 Z3036 63),Z7177,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨Z512,Z4046,Z512,Z512⟩,⟨Z1308,(R Z4986 u76 76),Z1308,Z1308⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R (R Z6388 u24 24) u88 88) u110 110),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3201,Z7292,Z3201,Z3201⟩⟩,⟨⟨(R Z720 u110 110),Z4328,(R Z720 u110 110),(R Z720 u110 110)⟩,⟨Z1482,(R Z5332 u90 90),Z1482,Z1482⟩,⟨Z2678,Z6752,Z2678,Z2678⟩,⟨Z3328,(R (R (R Z7512 u24 24) u88 88) u98 98),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u20 Z158 20),Z3633,(R u20 Z158 20),(R u20 Z158 20)⟩,⟨(R u20 Z984 20),(R Z4735 u76 76),(R u20 Z984 20),(R u20 Z984 20)⟩,⟨Z1765,Z5740,Z1765,Z1765⟩,⟨(R Z2906 u104 104),(R Z6988 u110 110),(R Z2906 u104 104),(R Z2906 u104 104)⟩⟩,⟨⟨Z353,Z3847,Z353,Z353⟩,⟨(R Z1150 u24 24),Z4877,(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨(R (R (R u106 (R Z2183 u98 98) 106) u108 108) u110 110),Z6186,(R (R (R u106 (R Z2183 u98 98) 106) u108 108) u110 110),(R (R (R u106 (R Z2183 u98 98) 106) u108 108) u110 110)⟩,⟨Z3092,(R (R Z7206 u24 24) u88 88),Z3092,Z3092⟩⟩,⟨⟨Z584,(R Z4098 u76 76),Z584,Z584⟩,⟨Z1377,(R Z5048 u76 76),Z1377,Z1377⟩,⟨(R u113 Z2528 113),Z6438,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u63 Z3233 63),(R Z7336 u104 104),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u79 Z745 79),(R Z4398 u90 90),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1507,Z5372,Z1507,Z1507⟩,⟨(R u113 Z2732 113),Z6776,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3420,(R (R (R Z7530 u24 24) u88 88) u98 98),Z3420,Z3420⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3437,(R (R (R Z7539 u24 24) u88 88) u104 104),(R u1 Z5 1)⟩,⟨(R u79 Z750 79),(R Z4409 u90 90),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1512,Z5396,Z1512,Z1512⟩,⟨(R u113 Z2744 113),Z6791,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨Z194,Z3642,Z194,Z194⟩,⟨(R (R u20 Z992 20) u24 24),(R Z4740 u76 76),(R (R u20 Z992 20) u24 24),(R (R u20 Z992 20) u24 24)⟩,⟨(R u100 Z1798 100),Z5823,(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨(R (R Z2911 u88 88) u104 104),Z7042,(R (R Z2911 u88 88) u104 104),(R (R Z2911 u88 88) u104 104)⟩⟩,⟨⟨Z366,Z3860,Z366,Z366⟩,⟨Z1168,Z4891,Z1168,Z1168⟩,⟨Z2189,Z6212,Z2189,Z2189⟩,⟨Z3097,(R (R (R Z7211 u24 24) u88 88) u110 110),Z3097,Z3097⟩⟩,⟨⟨Z589,(R Z4111 u76 76),Z589,Z589⟩,⟨Z1390,(R Z5056 u76 76),Z1390,Z1390⟩,⟨(R u113 Z2533 113),Z6500,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u63 Z3245 63),(R Z7348 u108 108),(R u63 Z3245 63),(R u63 Z3245 63)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3496,(R (R (R Z7562 u24 24) u88 88) u110 110),(R u65 Z29 65)⟩,⟨(R u48 (R u15 Z768 15) 48),Z4466,(R u48 (R u15 Z768 15) 48),(R u48 (R u15 Z768 15) 48)⟩,⟨Z1541,Z5506,Z1541,Z1541⟩,⟨(R u102 Z2787 102),Z6817,(R u102 Z2787 102),(R u102 Z2787 102)⟩⟩,⟨⟨Z244,Z3697,Z244,Z244⟩,⟨Z1058,Z4767,Z1058,Z1058⟩,⟨(R u102 Z1900 102),(R (R Z5976 u24 24) u88 88),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u113 Z2958 113),(R (R (R Z7085 u24 24) u88 88) u98 98),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u1 Z415 1),Z3884,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1274,(R Z4937 u76 76),Z1274,Z1274⟩,⟨(R u48 Z2248 48),(R (R Z6294 u24 24) u88 88),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨(R u63 Z3126 63),(R Z7234 u110 110),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u79 Z658 79),Z4170,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1407,(R Z5103 u90 90),Z1407,Z1407⟩,⟨(R u49 Z2550 49),(R Z6612 u108 108),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨(R u127 Z3262 127),(R (R Z7408 u24 24) u88 88),(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3540,Z7631,(R u65 Z62 65)⟩,⟨(R u20 Z876 20),Z4536,(R u20 Z876 20),(R u20 Z876 20)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5540 u90 90),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u63 Z2815 63),Z6882,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u102 Z283 102),Z3758,(R u102 Z283 102),(R u102 Z283 102)⟩,⟨Z1094,Z4810,Z1094,Z1094⟩,⟨(R Z2002 u47 47),(R Z6084 u108 108),(R Z2002 u47 47),(R Z2002 u47 47)⟩,⟨Z3002,Z7127,Z3002,Z3002⟩⟩,⟨⟨Z470,Z4006,Z470,Z470⟩,⟨Z1297,(R Z4965 u76 76),Z1297,Z1297⟩,⟨(R Z2342 u110 110),(R (R (R Z6364 u24 24) u88 88) u98 98),(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3182,(R Z7256 u98 98),Z3182,Z3182⟩⟩,⟨⟨Z696,Z4294,Z696,Z696⟩,⟨Z1452,Z5184,Z1452,Z1452⟩,⟨(R u113 Z2623 113),Z6732,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨(R u127 Z3295 127),(R (R Z7501 u24 24) u88 88),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3595,(R (R Z7743 u98 98) u108 108),(R u65 Z117 65)⟩,⟨(R Z964 u84 84),Z4686,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5640,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2862,(R (R Z6946 u24 24) u88 88),Z2862,Z2862⟩⟩,⟨⟨(R u15 Z320 15),Z3817,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1122,Z4837,Z1122,Z1122⟩,⟨Z2099,Z6136,Z2099,Z2099⟩,⟨(R u127 Z3051 127),Z7186,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4064 u76 76),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1343,(R Z5001 u76 76),Z1343,Z1343⟩,⟨(R u48 (R Z2478 u47 47) 48),(R (R Z6396 u24 24) u88 88),(R u48 (R Z2478 u47 47) 48),(R u48 (R Z2478 u47 47) 48)⟩,⟨Z3214,(R (R (R Z7310 u24 24) u88 88) u98 98),Z3214,Z3214⟩⟩,⟨⟨(R u15 Z727 15),Z4358,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1495,(R Z5339 u90 90),Z1495,Z1495⟩,⟨(R u100 Z2687 100),(R Z6760 u110 110),(R u100 Z2687 100),(R u100 Z2687 100)⟩,⟨Z3375,(R (R (R Z7518 u24 24) u88 88) u110 110),Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3456,(R (R (R (R Z7547 u24 24) u88 88) u104 104) u108 108),(R u1 Z12 1)⟩,⟨(R u79 Z755 79),(R Z4414 u90 90),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1516,Z5407,Z1516,Z1516⟩,⟨Z2762,(R (R (R Z6796 u24 24) u88 88) u98 98),Z2762,Z2762⟩⟩,⟨⟨(R u1 Z201 1),Z3661,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1023,(R Z4748 u76 76),Z1023,Z1023⟩,⟨(R u100 Z1854 100),Z5836,(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R u49 Z2921 49),Z7050,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R Z379 u24 24),Z3866,(R Z379 u24 24),(R Z379 u24 24)⟩,⟨(R Z1177 u88 88),Z4896,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2197,Z6232,Z2197,Z2197⟩,⟨Z3108,Z7215,Z3108,Z3108⟩⟩,⟨⟨(R u15 Z619 15),(R Z4118 u76 76),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨Z1395,Z5076,Z1395,Z1395⟩,⟨(R u113 Z2537 113),Z6532,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u127 Z3250 127),(R (R Z7358 u98 98) u110 110),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3510,(R (R Z7566 u24 24) u88 88),(R u65 Z34 65)⟩,⟨(R (R Z810 u76 76) u112 112),Z4490,(R (R Z810 u76 76) u112 112),(R (R Z810 u76 76) u112 112)⟩,⟨(R Z1548 u90 90),(R Z5515 u90 90),(R Z1548 u90 90),(R Z1548 u90 90)⟩,⟨Z2792,(R Z6822 u104 104),Z2792,Z2792⟩⟩,⟨⟨Z261,Z3719,Z261,Z261⟩,⟨Z1071,Z4791,Z1071,Z1071⟩,⟨(R u102 Z1907 102),Z5996,(R u102 Z1907 102),(R u102 Z1907 102)⟩,⟨Z2976,(R (R (R Z7090 u24 24) u88 88) u108 108),Z2976,Z2976⟩⟩,⟨⟨(R u65 Z437 65),Z3911,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R Z1283 u90 90),(R Z4941 u76 76),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨(R (R Z2266 u36 36) u42 42),Z6328,(R (R Z2266 u36 36) u42 42),(R (R Z2266 u36 36) u42 42)⟩,⟨(R u63 Z3140 63),(R Z7238 u98 98),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z671,Z4186,Z671,Z671⟩,⟨(R u20 Z1411 20),(R Z5113 u90 90),(R u20 Z1411 20),(R u20 Z1411 20)⟩,⟨(R u113 Z2571 113),(R (R Z6676 u108 108) u110 110),(R u113 Z2571 113),(R u113 Z2571 113)⟩,⟨(R u63 Z3266 63),Z7432,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3560,(R Z7639 u110 110),(R u65 Z67 65)⟩,⟨(R (R Z911 u84 84) u90 90),Z4548,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1629,(R Z5565 u90 90),Z1629,Z1629⟩,⟨(R u127 Z2834 127),(R (R Z6903 u24 24) u88 88),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨Z287,Z3762,Z287,Z287⟩,⟨(R Z1098 u24 24),(R Z4814 u90 90),(R Z1098 u24 24),(R Z1098 u24 24)⟩,⟨(R Z2024 u104 104),Z6096,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R Z3013 u90 90),(R Z7158 u108 108),(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨(R Z482 u42 42),Z4029,(R Z482 u42 42),(R Z482 u42 42)⟩,⟨Z1301,(R (R Z4971 u76 76) u90 90),Z1301,Z1301⟩,⟨Z2347,(R (R (R Z6374 u24 24) u88 88) u104 104),Z2347,Z2347⟩,⟨Z3194,(R Z7278 u108 108),Z3194,Z3194⟩⟩,⟨⟨Z705,Z4308,Z705,Z705⟩,⟨Z1469,(R Z5313 u90 90),Z1469,Z1469⟩,⟨(R u113 Z2634 113),Z6737,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3317,(R (R (R Z7505 u24 24) u88 88) u104 104),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3615,(R Z7766 u98 98),(R u65 Z128 65)⟩,⟨Z969,Z4698,Z969,Z969⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5652,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R Z2881 u24 24),(R (R (R Z6952 u24 24) u88 88) u104 104),(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R u79 Z335 79),Z3827,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R Z1126 u88 88),Z4846,(R Z1126 u88 88),(R Z1126 u88 88)⟩,⟨(R u106 Z2112 106),Z6164,(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨(R u127 Z3062 127),Z7191,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R Z562 u76 76),(R Z4070 u76 76),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1364,(R Z5010 u76 76),Z1364,Z1364⟩,⟨(R u49 Z2514 49),Z6406,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R Z3224 u110 110),(R (R (R Z7316 u24 24) u88 88) u110 110),(R Z3224 u110 110),(R Z3224 u110 110)⟩⟩,⟨⟨(R u15 Z732 15),Z4366,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1500,Z5350,Z1500,Z1500⟩,⟨(R u49 Z2701 49),(R (R Z6765 u24 24) u88 88),(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3393,(R (R (R Z7522 u24 24) u88 88) u98 98),Z3393,Z3393⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3463,(R (R (R Z7551 u24 24) u88 88) u104 104),(R u65 Z21 65)⟩,⟨(R u15 Z760 15),Z4422,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1520,Z5416,Z1520,Z1520⟩,⟨Z2775,(R (R Z6800 u24 24) u88 88),Z2775,Z2775⟩⟩,⟨⟨(R u65 Z221 65),Z3680,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1037,Z4753,Z1037,Z1037⟩,⟨(R (R u100 (R Z1868 u98 98) 100) u108 108),Z5868,(R (R u100 (R Z1868 u98 98) 100) u108 108),(R (R u100 (R Z1868 u98 98) 100) u108 108)⟩,⟨(R u113 Z2940 113),Z7057,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R Z401 u104 104),Z3875,(R Z401 u104 104),(R Z401 u104 104)⟩,⟨Z1235,(R Z4905 u76 76),Z1235,Z1235⟩,⟨(R Z2212 u47 47),Z6252,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R Z3118 u108 108),(R Z7222 u108 108),(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨(R u15 Z630 15),Z4130,(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R u20 Z1399 20),Z5083,(R u20 Z1399 20),(R u20 Z1399 20)⟩,⟨(R u49 Z2542 49),(R (R Z6556 u98 98) u110 110),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u127 Z3254 127),(R (R Z7398 u24 24) u88 88),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3524,(R Z7583 u108 108),(R u1 Z38 1)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4506,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z1552 u90 90),(R Z5521 u90 90),(R Z1552 u90 90),(R Z1552 u90 90)⟩,⟨(R u102 Z2796 102),(R Z6829 u98 98),(R u102 Z2796 102),(R u102 Z2796 102)⟩⟩,⟨⟨(R Z271 u38 38),Z3733,(R Z271 u38 38),(R Z271 u38 38)⟩,⟨Z1076,Z4797,Z1076,Z1076⟩,⟨(R (R (R u102 (R Z1972 u98 98) 102) u104 104) u110 110),Z6028,(R (R (R u102 (R Z1972 u98 98) 102) u104 104) u110 110),(R (R (R u102 (R Z1972 u98 98) 102) u104 104) u110 110)⟩,⟨(R Z2986 u42 42),Z7095,(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨(R u65 Z447 65),Z3971,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1289,(R Z4949 u76 76),Z1289,Z1289⟩,⟨Z2303,Z6348,Z2303,Z2303⟩,⟨(R u127 Z3154 127),Z7245,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z688,(R Z4260 u90 90),Z688,Z688⟩,⟨Z1417,Z5135,Z1417,Z1417⟩,⟨Z2594,Z6712,Z2594,Z2594⟩,⟨(R u63 (R u48 Z3270 48) 63),(R (R Z7489 u24 24) u88 88),(R u63 (R u48 Z3270 48) 63),(R u63 (R u48 Z3270 48) 63)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3574,(R (R Z7647 u98 98) u108 108),(R u1 Z91 1)⟩,⟨Z917,Z4630,Z917,Z917⟩,⟨Z1645,(R Z5578 u90 90),Z1645,Z1645⟩,⟨(R u127 Z2846 127),(R Z6913 u110 110),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u102 Z292 102),Z3769,(R u102 Z292 102),(R u102 Z292 102)⟩,⟨Z1108,(R Z4821 u90 90),Z1108,Z1108⟩,⟨Z2029,Z6110,Z2029,Z2029⟩,⟨(R u63 Z3024 63),(R (R Z7174 u24 24) u88 88),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u106 Z492 106),Z4038,(R u106 Z492 106),(R u106 Z492 106)⟩,⟨Z1305,(R (R Z4977 u76 76) u90 90),Z1305,Z1305⟩,⟨(R u48 Z2364 48),(R (R (R Z6382 u24 24) u88 88) u108 108),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3198,(R Z7289 u110 110),Z3198,Z3198⟩⟩,⟨⟨Z714,Z4318,Z714,Z714⟩,⟨Z1479,(R Z5327 u90 90),Z1479,Z1479⟩,⟨Z2647,Z6749,Z2647,Z2647⟩,⟨Z3324,(R (R Z7509 u24 24) u88 88),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u20 Z147 20),Z3619,(R (R Z7844 u108 108) u110 110),(R u20 Z147 20)⟩,⟨(R u20 Z978 20),Z4726,(R u20 Z978 20),(R u20 Z978 20)⟩,⟨(R (R Z1735 u36 36) u38 38),Z5706,(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R Z2885 u24 24),(R (R Z6957 u24 24) u88 88),(R Z2885 u24 24),(R Z2885 u24 24)⟩⟩,⟨⟨(R u79 Z344 79),Z3831,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1141,Z4856,Z1141,Z1141⟩,⟨Z2128,(R (R Z6178 u24 24) u88 88),Z2128,Z2128⟩,⟨Z3086,(R (R Z7203 u24 24) u88 88),Z3086,Z3086⟩⟩,⟨⟨Z580,(R Z4080 u76 76),Z580,Z580⟩,⟨Z1371,(R Z5034 u76 76),Z1371,Z1371⟩,⟨(R u113 Z2525 113),Z6416,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R Z3228 u110 110),Z7321,(R Z3228 u110 110),(R Z3228 u110 110)⟩⟩,⟨⟨(R u79 Z742 79),(R Z4378 u90 90),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1504,Z5367,Z1504,Z1504⟩,⟨(R u49 Z2719 49),(R Z6772 u104 104),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3399,(R (R (R (R Z7527 u24 24) u88 88) u98 98) u110 110),Z3399,Z3399⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3488,(R (R (R Z7558 u24 24) u88 88) u108 108),(R u65 Z25 65)⟩,⟨(R u15 Z764 15),Z4450,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1534,Z5463,Z1534,Z1534⟩,⟨(R Z2779 u38 38),(R (R Z6804 u24 24) u88 88),(R Z2779 u38 38),(R Z2779 u38 38)⟩⟩,⟨⟨(R u65 Z232 65),Z3689,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1051,Z4760,Z1051,Z1051⟩,⟨Z1886,Z5964,Z1886,Z1886⟩,⟨(R u113 Z2952 113),(R (R Z7068 u24 24) u88 88),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R (R Z405 u88 88) u104 104),Z3880,(R (R Z405 u88 88) u104 104),(R (R Z405 u88 88) u104 104)⟩,⟨Z1259,(R Z4916 u76 76),Z1259,Z1259⟩,⟨(R Z2237 u108 108),(R Z6276 u108 108),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R Z3122 u108 108),Z7226,(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨(R u79 Z647 79),Z4142,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u20 Z1403 20),Z5091,(R u20 Z1403 20),(R u20 Z1403 20)⟩,⟨(R u49 Z2546 49),(R Z6584 u108 108),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u127 Z3258 127),(R (R (R Z7404 u24 24) u88 88) u104 104),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3533,(R Z7607 u108 108),(R u1 Z42 1)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4524,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5534 u90 90),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2806,(R Z6847 u98 98),Z2806,Z2806⟩⟩,⟨⟨Z276,Z3742,Z276,Z276⟩,⟨Z1084,Z4801,Z1084,Z1084⟩,⟨(R (R (R u102 (R Z1976 u98 98) 102) u104 104) u110 110),(R (R Z6048 u24 24) u88 88),(R (R (R u102 (R Z1976 u98 98) 102) u104 104) u110 110),(R (R (R u102 (R Z1976 u98 98) 102) u104 104) u110 110)⟩,⟨(R Z2991 u42 42),Z7106,(R Z2991 u42 42),(R Z2991 u42 42)⟩⟩,⟨⟨Z459,Z3990,Z459,Z459⟩,⟨Z1293,(R Z4954 u76 76),Z1293,Z1293⟩,⟨(R Z2318 u47 47),(R (R Z6356 u24 24) u88 88),(R Z2318 u47 47),(R Z2318 u47 47)⟩,⟨(R u127 Z3165 127),(R (R Z7252 u98 98) u108 108),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z692,Z4272,Z692,Z692⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),Z5145,(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨(R u49 Z2608 49),(R (R Z6717 u24 24) u88 88),(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨(R u63 (R u48 Z3274 48) 63),(R (R (R Z7496 u24 24) u88 88) u108 108),(R u63 (R u48 Z3274 48) 63),(R u63 (R u48 Z3274 48) 63)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3587,(R Z7705 u104 104),(R u1 Z104 1)⟩,⟨(R u20 Z926 20),Z4646,(R u20 Z926 20),(R u20 Z926 20)⟩,⟨Z1655,(R Z5586 u90 90),Z1655,Z1655⟩,⟨(R u127 Z2852 127),(R Z6927 u108 108),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u15 Z308 15),Z3794,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1112,Z4832,Z1112,Z1112⟩,⟨(R u48 Z2050 48),Z6120,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R u63 Z3037 63),(R Z7181 u104 104),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u15 Z518 15),(R Z4050 u76 76),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1309,(R Z4988 u76 76),Z1309,Z1309⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R Z6389 u24 24) u88 88),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3203,(R (R Z7293 u24 24) u88 88),Z3203,Z3203⟩⟩,⟨⟨(R Z721 u110 110),Z4338,(R Z721 u110 110),(R Z721 u110 110)⟩,⟨Z1490,(R Z5334 u90 90),Z1490,Z1490⟩,⟨(R u100 Z2679 100),Z6753,(R u100 Z2679 100),(R u100 Z2679 100)⟩,⟨Z3343,(R (R Z7513 u24 24) u88 88),Z3343,Z3343⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3635,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R u20 Z985 20),(R Z4736 u76 76),(R u20 Z985 20),(R u20 Z985 20)⟩,⟨(R Z1788 u36 36),Z5744,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R Z2907 u88 88),(R Z7020 u104 104),(R Z2907 u88 88),(R Z2907 u88 88)⟩⟩,⟨⟨Z354,Z3848,Z354,Z354⟩,⟨(R Z1151 u24 24),Z4880,(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨(R (R (R u106 (R Z2184 u98 98) 106) u108 108) u110 110),(R Z6196 u98 98),(R (R (R u106 (R Z2184 u98 98) 106) u108 108) u110 110),(R (R (R u106 (R Z2184 u98 98) 106) u108 108) u110 110)⟩,⟨Z3093,(R (R Z7207 u24 24) u88 88),Z3093,Z3093⟩⟩,⟨⟨Z585,(R Z4100 u76 76),Z585,Z585⟩,⟨Z1381,(R Z5049 u76 76),Z1381,Z1381⟩,⟨(R u113 Z2529 113),Z6442,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u63 Z3234 63),(R Z7338 u108 108),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u79 Z746 79),(R Z4399 u90 90),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1508,Z5391,Z1508,Z1508⟩,⟨(R u113 Z2733 113),Z6777,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3432,(R (R (R Z7532 u24 24) u88 88) u104 104),Z3432,Z3432⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3451,(R (R (R Z7541 u24 24) u88 88) u108 108),(R u1 Z6 1)⟩,⟨(R u79 Z751 79),(R Z4410 u90 90),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1513,Z5403,Z1513,Z1513⟩,⟨(R u113 Z2745 113),(R (R Z6793 u24 24) u88 88),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3644,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R (R u20 Z993 20) u24 24),(R Z4743 u76 76),(R (R u20 Z993 20) u24 24),(R (R u20 Z993 20) u24 24)⟩,⟨(R u100 Z1799 100),Z5825,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨Z2912,(R Z7046 u104 104),Z2912,Z2912⟩⟩,⟨⟨(R Z374 u24 24),Z3861,(R Z374 u24 24),(R Z374 u24 24)⟩,⟨Z1171,Z4892,Z1171,Z1171⟩,⟨Z2191,(R Z6216 u108 108),Z2191,Z2191⟩,⟨Z3099,(R (R Z7212 u24 24) u88 88),Z3099,Z3099⟩⟩,⟨⟨Z590,(R Z4112 u76 76),Z590,Z590⟩,⟨Z1392,Z5073,Z1392,Z1392⟩,⟨(R u113 Z2534 113),(R Z6516 u108 108),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u63 (R Z3247 u47 47) 63),(R Z7349 u110 110),(R u63 (R Z3247 u47 47) 63),(R u63 (R Z3247 u47 47) 63)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3498,(R (R (R Z7563 u24 24) u88 88) u110 110),(R u65 Z30 65)⟩,⟨(R u79 Z786 79),Z4470,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1542,Z5507,Z1542,Z1542⟩,⟨(R u102 Z2789 102),Z6818,(R u102 Z2789 102),(R u102 Z2789 102)⟩⟩,⟨⟨Z247,Z3701,Z247,Z247⟩,⟨Z1063,Z4784,Z1063,Z1063⟩,⟨(R u102 Z1901 102),Z5980,(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨Z2961,(R (R Z7086 u24 24) u88 88),Z2961,Z2961⟩⟩,⟨⟨(R u1 Z420 1),Z3885,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1277,(R (R Z4938 u76 76) u90 90),Z1277,Z1277⟩,⟨(R u48 Z2249 48),(R (R Z6296 u24 24) u88 88),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨(R u63 Z3127 63),Z7235,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z659 79),Z4172,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u20 Z1408 20),(R Z5104 u90 90),(R u20 Z1408 20),(R u20 Z1408 20)⟩,⟨(R u49 Z2551 49),(R Z6656 u108 108),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨(R u127 Z3263 127),(R (R Z7409 u24 24) u88 88),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3542,(R Z7633 u98 98),(R u65 Z63 65)⟩,⟨(R u20 Z877 20),Z4542,(R u20 Z877 20),(R u20 Z877 20)⟩,⟨Z1606,(R Z5541 u90 90),Z1606,Z1606⟩,⟨(R u63 Z2824 63),Z6885,(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨Z284,Z3759,Z284,Z284⟩,⟨Z1095,Z4811,Z1095,Z1095⟩,⟨(R Z2003 u47 47),(R Z6086 u110 110),(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R u106 Z3003 106),(R (R Z7132 u98 98) u108 108),(R u106 Z3003 106),(R u106 Z3003 106)⟩⟩,⟨⟨Z471,Z4008,Z471,Z471⟩,⟨Z1298,(R (R Z4966 u76 76) u90 90),Z1298,Z1298⟩,⟨(R Z2343 u110 110),(R (R Z6368 u24 24) u88 88),(R Z2343 u110 110),(R Z2343 u110 110)⟩,⟨Z3185,(R Z7267 u108 108),Z3185,Z3185⟩⟩,⟨⟨Z697,Z4296,Z697,Z697⟩,⟨Z1464,Z5185,Z1464,Z1464⟩,⟨(R u113 Z2624 113),(R (R Z6734 u24 24) u88 88),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨(R u127 Z3297 127),(R (R (R Z7502 u24 24) u88 88) u98 98),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3596,(R (R Z7754 u98 98) u108 108),(R u65 Z118 65)⟩,⟨(R Z965 u84 84),Z4688,(R Z965 u84 84),(R Z965 u84 84)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5644,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2865,(R (R Z6947 u24 24) u88 88),Z2865,Z2865⟩⟩,⟨⟨(R u79 Z328 79),Z3820,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R Z1123 u88 88),Z4838,(R Z1123 u88 88),(R Z1123 u88 88)⟩,⟨(R Z2107 u42 42),(R Z6152 u108 108),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u127 Z3056 127),Z7187,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u79 Z555 79),(R (R Z4066 u76 76) u90 90),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1355,(R Z5004 u76 76),Z1355,Z1355⟩,⟨(R u48 (R Z2479 u47 47) 48),(R (R Z6398 u24 24) u88 88),(R u48 (R Z2479 u47 47) 48),(R u48 (R Z2479 u47 47) 48)⟩,⟨Z3216,(R (R (R Z7313 u24 24) u88 88) u104 104),Z3216,Z3216⟩⟩,⟨⟨(R u15 Z728 15),Z4360,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1496,Z5341,Z1496,Z1496⟩,⟨(R u100 Z2690 100),Z6761,(R u100 Z2690 100),(R u100 Z2690 100)⟩,⟨Z3378,(R (R Z7519 u24 24) u88 88),Z3378,Z3378⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3458,(R (R (R (R Z7548 u24 24) u88 88) u104 104) u110 110),(R u1 Z18 1)⟩,⟨(R u79 Z757 79),(R Z4416 u90 90),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1517,Z5409,Z1517,Z1517⟩,⟨Z2768,(R (R Z6797 u24 24) u88 88),Z2768,Z2768⟩⟩,⟨⟨(R u1 Z206 1),Z3663,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1025,(R Z4749 u76 76),Z1025,Z1025⟩,⟨(R (R (R u100 (R Z1865 u98 98) 100) u104 104) u108 108),Z5860,(R (R (R u100 (R Z1865 u98 98) 100) u104 104) u108 108),(R (R (R u100 (R Z1865 u98 98) 100) u104 104) u108 108)⟩,⟨(R u49 Z2927 49),Z7052,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨Z380,Z3868,Z380,Z380⟩,⟨(R Z1179 u88 88),Z4897,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2198,(R (R Z6238 u24 24) u88 88),Z2198,Z2198⟩,⟨Z3110,Z7216,Z3110,Z3110⟩⟩,⟨⟨(R u15 Z620 15),(R Z4120 u76 76),(R u15 Z620 15),(R u15 Z620 15)⟩,⟨(R u20 Z1396 20),Z5077,(R u20 Z1396 20),(R u20 Z1396 20)⟩,⟨(R u113 Z2538 113),(R Z6536 u98 98),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u127 Z3251 127),(R Z7392 u110 110),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩⟩,⟨⟨⟨Z35,Z3512,Z7567,Z35⟩,⟨Z811,Z4492,Z811,Z811⟩,⟨(R Z1549 u90 90),(R Z5518 u90 90),(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨(R u102 Z2793 102),Z6826,(R u102 Z2793 102),(R u102 Z2793 102)⟩⟩,⟨⟨Z268,Z3722,Z268,Z268⟩,⟨Z1072,Z4793,Z1072,Z1072⟩,⟨Z1923,Z6008,Z1923,Z1923⟩,⟨Z2978,(R (R (R Z7091 u24 24) u88 88) u110 110),Z2978,Z2978⟩⟩,⟨⟨(R u65 Z440 65),(R Z3919 u90 90),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1285 u90 90),(R Z4944 u76 76),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2295,(R Z6332 u108 108),Z2295,Z2295⟩,⟨(R u127 Z3151 127),(R Z7241 u104 104),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z676,Z4188,Z676,Z676⟩,⟨(R u20 Z1412 20),(R Z5114 u90 90),(R u20 Z1412 20),(R u20 Z1412 20)⟩,⟨(R u113 Z2572 113),(R Z6684 u108 108),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨(R u63 (R u48 Z3267 48) 63),(R Z7440 u110 110),(R u63 (R u48 Z3267 48) 63),(R u63 (R u48 Z3267 48) 63)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3561,Z7640,(R u65 Z69 65)⟩,⟨(R (R Z912 u84 84) u90 90),Z4550,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R Z1630 u24 24),(R Z5574 u90 90),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u127 Z2837 127),Z6905,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u102 Z288 102),Z3763,(R u102 Z288 102),(R u102 Z288 102)⟩,⟨(R Z1100 u24 24),(R Z4815 u90 90),(R Z1100 u24 24),(R Z1100 u24 24)⟩,⟨(R Z2025 u104 104),Z6100,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨Z3018,(R (R Z7163 u108 108) u110 110),Z3018,Z3018⟩⟩,⟨⟨(R Z483 u42 42),Z4030,(R Z483 u42 42),(R Z483 u42 42)⟩,⟨Z1302,(R (R Z4973 u76 76) u90 90),Z1302,Z1302⟩,⟨(R u48 Z2351 48),(R (R (R Z6376 u24 24) u88 88) u104 104),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3195,(R (R Z7283 u108 108) u110 110),Z3195,Z3195⟩⟩,⟨⟨Z708,Z4310,Z708,Z708⟩,⟨Z1470,Z5316,Z1470,Z1470⟩,⟨(R u113 Z2635 113),Z6746,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3318,(R (R Z7506 u24 24) u88 88),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3616,(R Z7768 u98 98),(R u65 Z129 65)⟩,⟨(R u20 Z972 20),Z4704,(R u20 Z972 20),(R u20 Z972 20)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5660,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R Z2882 u24 24),(R (R (R Z6954 u24 24) u88 88) u108 108),(R Z2882 u24 24),(R Z2882 u24 24)⟩⟩,⟨⟨(R u79 Z340 79),Z3828,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1127,Z4851,Z1127,Z1127⟩,⟨(R u106 Z2113 106),Z6166,(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨(R u127 Z3063 127),(R Z7195 u104 104),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z567,(R Z4072 u76 76),Z567,Z567⟩,⟨Z1366,(R Z5011 u76 76),Z1366,Z1366⟩,⟨(R u49 Z2515 49),Z6408,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3225,(R (R Z7317 u24 24) u88 88),Z3225,Z3225⟩⟩,⟨⟨(R u15 Z735 15),(R Z4370 u90 90),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1501,Z5352,Z1501,Z1501⟩,⟨(R u49 Z2706 49),Z6766,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3394,(R (R (R Z7523 u24 24) u88 88) u98 98),Z3394,Z3394⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3464,(R (R (R Z7552 u24 24) u88 88) u108 108),(R u65 Z22 65)⟩,⟨(R u15 Z761 15),Z4426,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1528,(R Z5428 u90 90),Z1528,Z1528⟩,⟨(R Z2776 u38 38),(R (R (R Z6801 u24 24) u88 88) u108 108),(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨(R u65 Z225 65),Z3684,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1038,(R Z4754 u90 90),Z1038,Z1038⟩,⟨(R (R (R u100 (R Z1870 u98 98) 100) u104 104) u108 108),Z5872,(R (R (R u100 (R Z1870 u98 98) 100) u104 104) u108 108),(R (R (R u100 (R Z1870 u98 98) 100) u104 104) u108 108)⟩,⟨(R u113 Z2943 113),(R Z7058 u98 98),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),Z3876,(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨Z1236,(R Z4906 u76 76),Z1236,Z1236⟩,⟨(R Z2214 u47 47),(R Z6256 u98 98),(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨Z3119,(R Z7223 u110 110),Z3119,Z3119⟩⟩,⟨⟨(R u15 Z634 15),(R Z4134 u90 90),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1400,Z5085,Z1400,Z1400⟩,⟨(R u49 Z2543 49),(R Z6564 u98 98),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u127 Z3255 127),(R (R Z7399 u24 24) u88 88),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3525,(R Z7584 u110 110),(R u1 Z39 1)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4508,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5529 u90 90),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u102 Z2798 102),(R Z6834 u108 108),(R u102 Z2798 102),(R u102 Z2798 102)⟩⟩,⟨⟨(R Z272 u38 38),Z3735,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨Z1081,Z4798,Z1081,Z1081⟩,⟨(R (R u102 (R Z1973 u98 98) 102) u104 104),Z6030,(R (R u102 (R Z1973 u98 98) 102) u104 104),(R (R u102 (R Z1973 u98 98) 102) u104 104)⟩,⟨(R Z2988 u42 42),Z7096,(R Z2988 u42 42),(R Z2988 u42 42)⟩⟩,⟨⟨(R u65 Z449 65),(R Z3974 u76 76),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1290,(R Z4950 u76 76),Z1290,Z1290⟩,⟨Z2304,(R (R Z6350 u24 24) u88 88),Z2304,Z2304⟩,⟨(R u127 Z3162 127),Z7246,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z689,Z4262,Z689,Z689⟩,⟨Z1427,Z5137,Z1427,Z1427⟩,⟨(R u49 Z2595 49),Z6714,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨(R u63 Z3271 63),(R (R Z7490 u24 24) u88 88),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3575,(R Z7671 u104 104),(R u1 Z92 1)⟩,⟨(R u20 Z922 20),Z4638,(R u20 Z922 20),(R u20 Z922 20)⟩,⟨Z1648,(R Z5579 u90 90),Z1648,Z1648⟩,⟨(R u127 Z2847 127),Z6914,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u102 Z293 102),Z3771,(R u102 Z293 102),(R u102 Z293 102)⟩,⟨Z1109,(R Z4823 u90 90),Z1109,Z1109⟩,⟨(R u48 Z2038 48),(R (R Z6114 u24 24) u88 88),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R u63 Z3025 63),Z7175,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u106 Z503 106),Z4039,(R u106 Z503 106),(R u106 Z503 106)⟩,⟨Z1306,(R (R Z4978 u76 76) u90 90),Z1306,Z1306⟩,⟨(R (R Z2373 u38 38) u42 42),(R (R (R Z6384 u24 24) u88 88) u108 108),(R (R Z2373 u38 38) u42 42),(R (R Z2373 u38 38) u42 42)⟩,⟨Z3199,Z7290,Z3199,Z3199⟩⟩,⟨⟨Z718,Z4322,Z718,Z718⟩,⟨Z1480,(R Z5328 u90 90),Z1480,Z1480⟩,⟨(R u20 Z2665 20),(R (R Z6750 u24 24) u88 88),(R u20 Z2665 20),(R u20 Z2665 20)⟩,⟨Z3325,(R (R Z7510 u24 24) u88 88),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u20 Z149 20),Z3620,(R u20 Z149 20),(R u20 Z149 20)⟩,⟨(R u20 Z979 20),Z4731,(R u20 Z979 20),(R u20 Z979 20)⟩,⟨(R (R Z1736 u36 36) u42 42),Z5729,(R (R Z1736 u36 36) u42 42),(R (R Z1736 u36 36) u42 42)⟩,⟨Z2886,(R (R Z6958 u24 24) u88 88),Z2886,Z2886⟩⟩,⟨⟨(R u79 Z346 79),Z3832,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1142,Z4857,Z1142,Z1142⟩,⟨Z2135,(R (R Z6180 u24 24) u88 88),Z2135,Z2135⟩,⟨Z3087,(R (R Z7204 u24 24) u88 88),Z3087,Z3087⟩⟩,⟨⟨Z581,(R Z4090 u76 76),Z581,Z581⟩,⟨Z1375,(R Z5035 u76 76),Z1375,Z1375⟩,⟨(R u113 Z2526 113),Z6428,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R Z3229 u110 110),Z7331,(R Z3229 u110 110),(R Z3229 u110 110)⟩⟩,⟨⟨(R u79 Z743 79),(R Z4380 u90 90),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1505,Z5370,Z1505,Z1505⟩,⟨(R u113 Z2727 113),(R Z6774 u108 108),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3417,(R (R (R Z7528 u24 24) u88 88) u98 98),Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3491,(R (R (R Z7559 u24 24) u88 88) u108 108),(R u65 Z26 65)⟩,⟨(R u48 (R u15 Z765 15) 48),Z4458,(R u48 (R u15 Z765 15) 48),(R u48 (R u15 Z765 15) 48)⟩,⟨Z1535,Z5485,Z1535,Z1535⟩,⟨Z2781,(R (R Z6805 u24 24) u88 88),Z2781,Z2781⟩⟩,⟨⟨(R u65 Z237 65),Z3690,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1052,Z4762,Z1052,Z1052⟩,⟨(R Z1894 u38 38),Z5968,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u113 Z2953 113),(R (R Z7082 u24 24) u88 88),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z406,Z3881,Z406,Z406⟩,⟨Z1260,(R Z4918 u76 76),Z1260,Z1260⟩,⟨(R Z2238 u108 108),(R Z6280 u110 110),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R Z3123 u108 108),Z7227,(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨(R u79 Z648 79),Z4146,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1404,Z5096,Z1404,Z1404⟩,⟨(R u49 Z2547 49),(R Z6588 u110 110),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨(R u127 Z3259 127),(R (R Z7405 u24 24) u88 88),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3536,(R Z7617 u104 104),(R u1 Z43 1)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4530,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5536 u90 90),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u63 Z2808 63),(R Z6876 u108 108),(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R u102 Z277 102),Z3745,(R u102 Z277 102),(R u102 Z277 102)⟩,⟨Z1085,Z4805,Z1085,Z1085⟩,⟨Z1977,Z6050,Z1977,Z1977⟩,⟨Z2992,Z7107,Z2992,Z2992⟩⟩,⟨⟨Z460,(R Z3994 u90 90),Z460,Z460⟩,⟨Z1294,(R Z4960 u76 76),Z1294,Z1294⟩,⟨(R Z2319 u47 47),(R (R Z6358 u24 24) u88 88),(R Z2319 u47 47),(R Z2319 u47 47)⟩,⟨(R u127 Z3166 127),(R (R Z7253 u98 98) u110 110),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z693,Z4282,Z693,Z693⟩,⟨(R (R Z1445 u76 76) u84 84),Z5147,(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R u49 Z2610 49),(R Z6721 u98 98),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨(R u127 Z3291 127),(R (R (R Z7497 u24 24) u88 88) u110 110),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨Z113,Z3589,(R Z7707 u108 108),Z113⟩,⟨Z943,Z4676,Z943,Z943⟩,⟨(R Z1656 u88 88),Z5605,(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨Z2855,(R (R Z6932 u24 24) u88 88),Z2855,Z2855⟩⟩,⟨⟨(R u15 Z309 15),Z3810,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1119,Z4833,Z1119,Z1119⟩,⟨(R (R Z2053 u36 36) u38 38),Z6122,(R (R Z2053 u36 36) u38 38),(R (R Z2053 u36 36) u38 38)⟩,⟨(R u127 Z3045 127),(R Z7183 u108 108),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u15 Z519 15),(R Z4058 u76 76),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1311,(R Z4989 u76 76),Z1311,Z1311⟩,⟨(R u48 Z2465 48),(R (R Z6390 u24 24) u88 88),(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3208,(R (R Z7307 u24 24) u88 88),Z3208,Z3208⟩⟩,⟨⟨(R Z722 u110 110),Z4346,(R Z722 u110 110),(R Z722 u110 110)⟩,⟨Z1491,(R Z5335 u90 90),Z1491,Z1491⟩,⟨(R u100 Z2681 100),(R Z6754 u98 98),(R u100 Z2681 100),(R u100 Z2681 100)⟩,⟨Z3352,(R (R Z7514 u24 24) u88 88),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u100 Z174 100),Z3637,(R u100 Z174 100),(R u100 Z174 100)⟩,⟨(R u20 Z986 20),(R (R Z4737 u76 76) u90 90),(R u20 Z986 20),(R u20 Z986 20)⟩,⟨(R Z1789 u36 36),Z5746,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R (R Z2908 u88 88) u104 104),Z7037,(R (R Z2908 u88 88) u104 104),(R (R Z2908 u88 88) u104 104)⟩⟩,⟨⟨Z357,Z3854,Z357,Z357⟩,⟨(R Z1153 u24 24),Z4881,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R (R u106 (R Z2186 u98 98) 106) u108 108),Z6200,(R (R u106 (R Z2186 u98 98) 106) u108 108),(R (R u106 (R Z2186 u98 98) 106) u108 108)⟩,⟨Z3094,(R (R (R Z7208 u24 24) u88 88) u104 104),Z3094,Z3094⟩⟩,⟨⟨Z586,(R Z4102 u76 76),Z586,Z586⟩,⟨Z1382,(R Z5050 u76 76),Z1382,Z1382⟩,⟨(R u113 Z2530 113),Z6446,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u63 Z3237 63),Z7340,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u79 Z747 79),(R Z4400 u90 90),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1509,Z5392,Z1509,Z1509⟩,⟨(R u113 Z2738 113),Z6778,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3433,(R (R (R Z7534 u24 24) u88 88) u108 108),Z3433,Z3433⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3452,(R (R Z7545 u24 24) u88 88),(R u1 Z8 1)⟩,⟨(R u79 Z753 79),(R Z4411 u90 90),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1514,Z5405,Z1514,Z1514⟩,⟨Z2753,(R (R Z6794 u24 24) u88 88),Z2753,Z2753⟩⟩,⟨⟨(R u1 Z199 1),Z3645,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R (R u20 Z995 20) u24 24),(R Z4745 u76 76),(R (R u20 Z995 20) u24 24),(R (R u20 Z995 20) u24 24)⟩,⟨(R u100 Z1800 100),Z5826,(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u49 Z2914 49),(R Z7048 u108 108),(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨(R Z377 u24 24),Z3863,(R Z377 u24 24),(R Z377 u24 24)⟩,⟨Z1174,Z4893,Z1174,Z1174⟩,⟨Z2192,(R Z6220 u110 110),Z2192,Z2192⟩,⟨Z3101,(R (R Z7213 u24 24) u88 88),Z3101,Z3101⟩⟩,⟨⟨Z591,(R Z4114 u76 76),Z591,Z591⟩,⟨Z1393,(R Z5074 u90 90),Z1393,Z1393⟩,⟨(R u113 Z2535 113),(R Z6520 u110 110),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u127 Z3248 127),Z7350,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3508,(R (R Z7564 u24 24) u88 88),(R u65 Z31 65)⟩,⟨(R u79 Z787 79),Z4472,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1546,Z5508,Z1546,Z1546⟩,⟨Z2790,(R Z6819 u98 98),Z2790,Z2790⟩⟩,⟨⟨Z249,Z3703,Z249,Z249⟩,⟨Z1064,(R Z4785 u90 90),Z1064,Z1064⟩,⟨(R u102 Z1905 102),Z5982,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨Z2965,(R (R Z7087 u24 24) u88 88),Z2965,Z2965⟩⟩,⟨⟨(R u1 Z426 1),Z3886,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1280,(R Z4939 u76 76),Z1280,Z1280⟩,⟨Z2252,Z6298,Z2252,Z2252⟩,⟨(R u63 Z3128 63),Z7236,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z660 79),Z4178,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u20 Z1409 20),(R Z5110 u90 90),(R u20 Z1409 20),(R u20 Z1409 20)⟩,⟨(R u113 Z2568 113),(R Z6660 u110 110),(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3264,(R (R Z7410 u24 24) u88 88),Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3543,Z7635,(R u65 Z64 65)⟩,⟨(R u20 Z878 20),Z4544,(R u20 Z878 20),(R u20 Z878 20)⟩,⟨(R Z1627 u24 24),(R Z5563 u90 90),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u63 Z2826 63),(R (R Z6887 u24 24) u88 88),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨Z285,Z3760,Z285,Z285⟩,⟨Z1096,Z4812,Z1096,Z1096⟩,⟨Z2015,(R Z6088 u110 110),Z2015,Z2015⟩,⟨(R u106 Z3005 106),(R Z7147 u108 108),(R u106 Z3005 106),(R u106 Z3005 106)⟩⟩,⟨⟨Z476,Z4018,Z476,Z476⟩,⟨Z1299,(R (R Z4967 u76 76) u90 90),Z1299,Z1299⟩,⟨(R Z2344 u110 110),(R (R Z6370 u24 24) u88 88),(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3188,(R Z7276 u104 104),Z3188,Z3188⟩⟩,⟨⟨Z702,Z4302,Z702,Z702⟩,⟨Z1465,Z5191,Z1465,Z1465⟩,⟨(R u113 Z2632 113),Z6735,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨(R u127 Z3299 127),(R (R Z7503 u24 24) u88 88),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3613,(R (R (R Z7759 u98 98) u108 108) u110 110),(R u65 Z126 65)⟩,⟨(R Z966 u84 84),Z4690,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5650,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2871,(R (R Z6948 u24 24) u88 88),Z2871,Z2871⟩⟩,⟨⟨(R u79 Z331 79),Z3823,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R Z1124 u88 88),Z4843,(R Z1124 u88 88),(R Z1124 u88 88)⟩,⟨(R Z2108 u42 42),Z6158,(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u127 Z3057 127),(R (R Z7188 u24 24) u88 88),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u79 Z556 79),(R (R Z4067 u76 76) u90 90),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1356,(R Z5007 u76 76),Z1356,Z1356⟩,⟨(R u49 Z2510 49),(R (R Z6400 u24 24) u88 88),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3218,(R (R Z7314 u24 24) u88 88),Z3218,Z3218⟩⟩,⟨⟨(R u15 Z729 15),Z4362,(R u15 Z729 15),(R u15 Z729 15)⟩,⟨Z1497,Z5346,Z1497,Z1497⟩,⟨(R Z2695 u84 84),Z6762,(R Z2695 u84 84),(R Z2695 u84 84)⟩,⟨Z3380,(R (R Z7520 u24 24) u88 88),Z3380,Z3380⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3460,(R (R (R Z7549 u24 24) u88 88) u104 104),(R u65 Z19 65)⟩,⟨Z758,(R Z4418 u90 90),Z758,Z758⟩,⟨Z1518,Z5411,Z1518,Z1518⟩,⟨Z2771,(R (R Z6798 u24 24) u88 88),Z2771,Z2771⟩⟩,⟨⟨(R u1 Z211 1),Z3665,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1026,(R Z4750 u76 76),Z1026,Z1026⟩,⟨(R (R (R u100 (R Z1866 u98 98) 100) u104 104) u108 108),Z5861,(R (R (R u100 (R Z1866 u98 98) 100) u104 104) u108 108),(R (R (R u100 (R Z1866 u98 98) 100) u104 104) u108 108)⟩,⟨(R u49 Z2929 49),(R (R Z7054 u24 24) u88 88),(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨Z390,Z3873,Z390,Z390⟩,⟨(R Z1180 u88 88),Z4901,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R Z2210 u47 47),(R (R Z6240 u24 24) u88 88),(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨Z3112,(R Z7217 u98 98),Z3112,Z3112⟩⟩,⟨⟨(R u15 Z621 15),Z4126,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1397,Z5080,Z1397,Z1397⟩,⟨(R u113 Z2540 113),(R Z6548 u98 98),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u127 Z3252 127),Z7395,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3517,Z7576,(R u1 Z36 1)⟩,⟨(R u49 (R u1 Z821 1) 49),Z4494,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1550,(R Z5519 u90 90),Z1550,Z1550⟩,⟨Z2794,Z6827,Z2794,Z2794⟩⟩,⟨⟨(R Z269 u38 38),Z3726,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨Z1074,Z4794,Z1074,Z1074⟩,⟨(R u102 Z1960 102),(R Z6012 u108 108),(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨Z2980,(R (R Z7092 u24 24) u88 88),Z2980,Z2980⟩⟩,⟨⟨(R u65 Z441 65),Z3927,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R Z1286 u90 90),(R Z4946 u76 76),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2300,(R Z6336 u110 110),Z2300,Z2300⟩,⟨(R u127 Z3152 127),(R Z7243 u108 108),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z680,Z4254,Z680,Z680⟩,⟨Z1413,Z5124,Z1413,Z1413⟩,⟨(R u113 Z2574 113),(R Z6696 u110 110),(R u113 Z2574 113),(R u113 Z2574 113)⟩,⟨(R u63 Z3268 63),(R Z7472 u104 104),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3566,Z7641,(R u1 Z89 1)⟩,⟨(R (R Z914 u84 84) u90 90),Z4552,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R Z1631 u24 24),(R Z5575 u90 90),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u127 Z2840 127),(R Z6907 u98 98),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u102 Z289 102),Z3764,(R u102 Z289 102),(R u102 Z289 102)⟩,⟨(R Z1102 u24 24),(R Z4818 u90 90),(R Z1102 u24 24),(R Z1102 u24 24)⟩,⟨(R Z2027 u104 104),Z6104,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u63 Z3019 63),Z7171,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R Z484 u42 42),Z4031,(R Z484 u42 42),(R Z484 u42 42)⟩,⟨Z1303,(R (R Z4974 u76 76) u90 90),Z1303,Z1303⟩,⟨(R u48 Z2352 48),(R (R Z6378 u24 24) u88 88),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3196,(R Z7285 u108 108),Z3196,Z3196⟩⟩,⟨⟨Z709,Z4312,Z709,Z709⟩,⟨Z1471,Z5324,Z1471,Z1471⟩,⟨(R u113 Z2636 113),Z6747,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3320,(R (R (R Z7507 u24 24) u88 88) u108 108),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3617,(R (R Z7808 u108 108) u110 110),(R u65 Z130 65)⟩,⟨(R u20 Z973 20),Z4706,(R u20 Z973 20),(R u20 Z973 20)⟩,⟨(R (R (R Z1733 u36 36) u38 38) u42 42),Z5662,(R (R (R Z1733 u36 36) u38 38) u42 42),(R (R (R Z1733 u36 36) u38 38) u42 42)⟩,⟨(R Z2883 u24 24),(R (R (R Z6955 u24 24) u88 88) u110 110),(R Z2883 u24 24),(R Z2883 u24 24)⟩⟩,⟨⟨(R u79 Z341 79),Z3829,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R Z1128 u88 88),Z4853,(R Z1128 u88 88),(R Z1128 u88 88)⟩,⟨(R u106 Z2115 106),Z6172,(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨Z3071,(R Z7197 u108 108),Z3071,Z3071⟩⟩,⟨⟨Z569,(R Z4076 u76 76),Z569,Z569⟩,⟨Z1369,(R Z5030 u76 76),Z1369,Z1369⟩,⟨(R u49 Z2518 49),(R Z6410 u98 98),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R Z3226 u110 110),(R (R Z7318 u24 24) u88 88),(R Z3226 u110 110),(R Z3226 u110 110)⟩⟩,⟨⟨(R u15 Z738 15),(R Z4374 u90 90),(R u15 Z738 15),(R u15 Z738 15)⟩,⟨Z1502,Z5360,Z1502,Z1502⟩,⟨(R u49 Z2707 49),Z6767,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3395,(R (R (R (R Z7524 u24 24) u88 88) u98 98) u104 104),Z3395,Z3395⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3465,(R (R Z7554 u24 24) u88 88),(R u65 Z23 65)⟩,⟨(R u48 (R u15 Z762 15) 48),Z4428,(R u48 (R u15 Z762 15) 48),(R u48 (R u15 Z762 15) 48)⟩,⟨Z1529,(R Z5429 u90 90),Z1529,Z1529⟩,⟨(R Z2777 u38 38),(R (R (R Z6802 u24 24) u88 88) u110 110),(R Z2777 u38 38),(R Z2777 u38 38)⟩⟩,⟨⟨(R u65 Z226 65),Z3686,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1046,Z4756,Z1046,Z1046⟩,⟨Z1871,Z5960,Z1871,Z1871⟩,⟨(R u113 Z2946 113),(R Z7063 u108 108),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R (R Z403 u88 88) u104 104),Z3878,(R (R Z403 u88 88) u104 104),(R (R Z403 u88 88) u104 104)⟩,⟨Z1241,(R (R Z4907 u76 76) u90 90),Z1241,Z1241⟩,⟨Z2230,Z6260,Z2230,Z2230⟩,⟨(R Z3120 u108 108),Z7224,(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R u79 Z645 79),(R Z4136 u90 90),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1401,Z5086,Z1401,Z1401⟩,⟨(R u49 Z2544 49),(R Z6566 u98 98),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u127 Z3256 127),(R (R Z7400 u24 24) u88 88),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3528,Z7587,(R u1 Z40 1)⟩,⟨(R u113 (R u65 Z847 65) 113),Z4510,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5530 u90 90),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u102 Z2799 102),(R Z6835 u110 110),(R u102 Z2799 102),(R u102 Z2799 102)⟩⟩,⟨⟨(R Z273 u38 38),Z3738,(R Z273 u38 38),(R Z273 u38 38)⟩,⟨Z1082,(R Z4799 u90 90),Z1082,Z1082⟩,⟨(R (R (R u102 Z1974 102) u104 104) u110 110),Z6042,(R (R (R u102 Z1974 102) u104 104) u110 110),(R (R (R u102 Z1974 102) u104 104) u110 110)⟩,⟨(R Z2989 u42 42),(R Z7100 u104 104),(R Z2989 u42 42),(R Z2989 u42 42)⟩⟩,⟨⟨(R u65 Z450 65),Z3978,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1291,(R Z4951 u76 76),Z1291,Z1291⟩,⟨(R Z2316 u47 47),(R (R Z6352 u24 24) u88 88),(R Z2316 u47 47),(R Z2316 u47 47)⟩,⟨(R u127 Z3163 127),Z7247,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z690,Z4266,Z690,Z690⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),Z5140,(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨(R u49 Z2597 49),Z6715,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨(R u63 (R u48 Z3272 48) 63),(R (R (R Z7491 u24 24) u88 88) u98 98),(R u63 (R u48 Z3272 48) 63),(R u63 (R u48 Z3272 48) 63)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3577,(R Z7684 u110 110),(R u1 Z102 1)⟩,⟨(R u20 Z923 20),Z4642,(R u20 Z923 20),(R u20 Z923 20)⟩,⟨(R Z1653 u88 88),(R Z5584 u90 90),(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R u127 Z2849 127),Z6917,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨Z294,Z3773,Z294,Z294⟩,⟨Z1110,(R Z4824 u90 90),Z1110,Z1110⟩,⟨(R u48 Z2039 48),(R (R Z6116 u24 24) u88 88),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R u63 Z3030 63),Z7176,(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),Z4042,(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨Z1307,(R Z4980 u76 76),Z1307,Z1307⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R (R Z6386 u24 24) u88 88) u110 110),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3200,Z7291,Z3200,Z3200⟩⟩,⟨⟨(R Z719 u110 110),Z4326,(R Z719 u110 110),(R Z719 u110 110)⟩,⟨Z1481,(R Z5329 u90 90),Z1481,Z1481⟩,⟨(R Z2668 u36 36),Z6751,(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3326,(R (R Z7511 u24 24) u88 88),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u20 Z155 20),Z3632,(R u20 Z155 20),(R u20 Z155 20)⟩,⟨(R u20 Z980 20),(R Z4733 u76 76),(R u20 Z980 20),(R u20 Z980 20)⟩,⟨(R (R Z1737 u38 38) u42 42),Z5731,(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨Z2896,Z6980,Z2896,Z2896⟩⟩,⟨⟨Z349,Z3842,Z349,Z349⟩,⟨Z1148,Z4858,Z1148,Z1148⟩,⟨(R u106 Z2172 106),Z6184,(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨Z3091,(R (R (R Z7205 u24 24) u88 88) u98 98),Z3091,Z3091⟩⟩,⟨⟨Z583,(R Z4092 u76 76),Z583,Z583⟩,⟨Z1376,(R Z5044 u76 76),Z1376,Z1376⟩,⟨(R u113 Z2527 113),(R Z6432 u108 108),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u63 Z3232 63),Z7332,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u79 Z744 79),(R Z4390 u90 90),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1506,Z5371,Z1506,Z1506⟩,⟨(R u113 Z2731 113),(R Z6775 u110 110),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3418,(R (R (R Z7529 u24 24) u88 88) u98 98),Z3418,Z3418⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3493,(R (R (R Z7560 u24 24) u88 88) u108 108),(R u65 Z27 65)⟩,⟨(R u15 Z766 15),Z4460,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1536,Z5497,Z1536,Z1536⟩,⟨(R u102 Z2782 102),Z6806,(R u102 Z2782 102),(R u102 Z2782 102)⟩⟩,⟨⟨(R u65 Z238 65),Z3691,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1053,Z4763,Z1053,Z1053⟩,⟨(R Z1896 u38 38),(R (R Z5973 u24 24) u88 88),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u113 Z2955 113),(R (R Z7083 u24 24) u88 88),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u1 Z408 1),Z3882,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1261,(R Z4919 u76 76),Z1261,Z1261⟩,⟨(R Z2240 u108 108),Z6288,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3124,(R Z7231 u104 104),Z3124,Z3124⟩⟩,⟨⟨(R u79 Z656 79),Z4148,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u20 Z1405 20),Z5099,(R u20 Z1405 20),(R u20 Z1405 20)⟩,⟨(R u49 Z2548 49),Z6596,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨(R u127 Z3260 127),(R (R (R Z7406 u24 24) u88 88) u108 108),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3538,(R Z7618 u108 108),(R u1 Z44 1)⟩,⟨Z864,Z4532,Z864,Z864⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5537 u90 90),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u63 Z2811 63),(R Z6878 u110 110),(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨Z281,Z3746,Z281,Z281⟩,⟨Z1086,Z4807,Z1086,Z1086⟩,⟨Z1978,Z6052,Z1978,Z1978⟩,⟨(R u106 Z2994 106),Z7117,(R u106 Z2994 106),(R u106 Z2994 106)⟩⟩,⟨⟨Z462,Z3998,Z462,Z462⟩,⟨Z1295,(R Z4963 u76 76),Z1295,Z1295⟩,⟨Z2338,(R (R Z6360 u24 24) u88 88),Z2338,Z2338⟩,⟨Z3175,(R Z7254 u98 98),Z3175,Z3175⟩⟩,⟨⟨Z694,Z4290,Z694,Z694⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),Z5169,(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R u113 Z2621 113),Z6729,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨(R u127 Z3292 127),(R (R Z7498 u24 24) u88 88),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3591,(R Z7718 u108 108),(R u65 Z115 65)⟩,⟨Z960,Z4682,Z960,Z960⟩,⟨(R Z1657 u88 88),Z5606,(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨Z2859,Z6934,Z2859,Z2859⟩⟩,⟨⟨(R u15 Z315 15),Z3813,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1120,Z4835,Z1120,Z1120⟩,⟨Z2083,Z6126,Z2083,Z2083⟩,⟨(R u127 Z3049 127),(R Z7184 u110 110),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4060 u76 76),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1314,(R Z4990 u76 76),Z1314,Z1314⟩,⟨(R u48 (R Z2475 u47 47) 48),(R (R Z6392 u24 24) u88 88),(R u48 (R Z2475 u47 47) 48),(R u48 (R Z2475 u47 47) 48)⟩,⟨Z3210,(R (R Z7308 u24 24) u88 88),Z3210,Z3210⟩⟩,⟨⟨(R Z723 u110 110),Z4348,(R Z723 u110 110),(R Z723 u110 110)⟩,⟨Z1492,(R Z5337 u90 90),Z1492,Z1492⟩,⟨Z2684,(R Z6757 u104 104),Z2684,Z2684⟩,⟨Z3359,(R (R (R Z7515 u24 24) u88 88) u104 104),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u100 Z180 100),Z3639,(R u100 Z180 100),(R u100 Z180 100)⟩,⟨(R u20 Z990 20),(R Z4738 u76 76),(R u20 Z990 20),(R u20 Z990 20)⟩,⟨(R u100 Z1796 100),Z5750,(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R (R Z2909 u88 88) u104 104),(R (R Z7039 u24 24) u88 88),(R (R Z2909 u88 88) u104 104),(R (R Z2909 u88 88) u104 104)⟩⟩,⟨⟨Z360,Z3858,Z360,Z360⟩,⟨(R Z1154 u24 24),Z4882,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R (R u106 (R Z2187 u98 98) 106) u110 110),Z6204,(R (R u106 (R Z2187 u98 98) 106) u110 110),(R (R u106 (R Z2187 u98 98) 106) u110 110)⟩,⟨Z3095,(R (R Z7209 u24 24) u88 88),Z3095,Z3095⟩⟩,⟨⟨Z587,(R Z4104 u76 76),Z587,Z587⟩,⟨Z1388,(R Z5054 u76 76),Z1388,Z1388⟩,⟨(R u113 Z2531 113),(R Z6474 u108 108),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u63 Z3238 63),Z7341,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u79 Z748 79),(R Z4402 u90 90),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1510,Z5394,Z1510,Z1510⟩,⟨(R u113 Z2739 113),(R (R Z6779 u24 24) u88 88),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3434,(R (R (R Z7535 u24 24) u88 88) u110 110),Z3434,Z3434⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35862 ok35862)
