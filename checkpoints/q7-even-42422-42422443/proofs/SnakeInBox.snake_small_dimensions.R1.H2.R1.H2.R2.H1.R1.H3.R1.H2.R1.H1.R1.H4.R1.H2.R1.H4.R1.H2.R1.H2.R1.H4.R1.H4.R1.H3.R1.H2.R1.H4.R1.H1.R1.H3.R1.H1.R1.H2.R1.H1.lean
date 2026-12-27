import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1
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
private def s31695 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3359063) (lf 891806191687614506) (lf 57349)) (node (lf 90068884532267569981440010) (lf 1080947480969183256) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 112713566560397) (lf 8855256909476329340980) (lf 112713566560397) (lf 112713566560397)) (node (lf 16443662515) (lf 13154115652) (lf 16443662515) (lf 16443662515))) (node (node (lf 1155085) (lf 3539327) (lf 882808886963765308) (lf 1155085)) (node (lf 33538930286613) (lf 100059182366748) (lf 33538930286613) (lf 33538930286613)) (node (lf 1108007568553853078) (lf 8855337977568157040698) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 2072701) (lf 6979633160) (lf 2072701) (lf 2072701))) (node (node (lf 10182728842672787832836) (lf 927851487487967304) (lf 1098993765584666706) (lf 10182728842672787832836)) (node (lf 68723570860061) (lf 981897974504865820) (lf 68723570860061) (lf 68723570860061)) (node (lf 140752589668512) (lf 1117015866581188684) (lf 140752589668512) (lf 140752589668512)) (node (lf 17249050849) (lf 97865930522636) (lf 17249050849) (lf 17249050849))) (node (node (lf 51131384569869) (lf 7527055287578597376016) (lf 51131384569869) (lf 51131384569869)) (node (lf 118210990497927) (lf 1135017065582231596) (lf 118210990497927) (lf 118210990497927)) (node (lf 9224444023324234301610) (lf 9932890132) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3162411) (lf 7305757411287486660628) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1204363) (lf 3440993) (lf 8117414167024857743410) (lf 1204363)) (node (lf 1351139265865949196) (lf 7527091320773662916632) (lf 1351139265865949196) (lf 1351139265865949196)) (node (lf 12322920488879339913230) (lf 7600959377255090946100) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 136905641320629) (lf 1564760) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 112159850864772) (lf 1008913529116033048) (lf 1062952873400926268) (lf 112159850864772)) (node (lf 1098981675319574676) (lf 918829986595848220) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 8191345281055680184474) (lf 1117002671636152384) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 139105067245757) (lf 120952453529608) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 3691192343) (lf 1080981571400237142) (lf 3691192343) (lf 3691192343)) (node (lf 1135012671898730676) (lf 819750793317302316) (lf 1135012671898730676) (lf 1135012671898730676)) (node (lf 1990891) (lf 1135043459901522006) (lf 1990891) (lf 1990891)) (node (lf 3293443) (lf 7748479264659274694668) (lf 3293443) (lf 3293443))) (node (node (lf 86441664369572614215221262) (lf 1116992772810129424) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 57729259986953) (lf 136354475016236) (lf 57729259986953) (lf 57729259986953)) (node (lf 139104396091627) (lf 122609640030246) (lf 139104396091627) (lf 139104396091627)) (node (lf 3277107) (lf 990873288056700948) (lf 3277107) (lf 3277107)))) (node (node (node (lf 1613957) (lf 3178861) (lf 12616958008) (lf 1613957)) (node (lf 16174817425) (lf 8265006119719660945432) (lf 16174817425) (lf 16174817425)) (node (lf 14430134419) (lf 1117015864970575924) (lf 14430134419) (lf 14430134419)) (node (lf 7986667575) (lf 1062972121699680338) (lf 7986667575) (lf 7986667575))) (node (node (lf 1187857) (lf 138551552344092) (lf 120959433146436) (lf 1187857)) (node (lf 1405154423445291032) (lf 1135006070465789980) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 12839366271999406604316) (lf 9298239982621621616704) (lf 12839366271999406604316) (lf 12839366271999406604316)) (node (lf 9445872510601273245884) (lf 14764703752) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 48929945346069) (lf 7084234350616960499728) (lf 48929945346069) (lf 48929945346069)) (node (lf 11806492703664705568800) (lf 981883680853491756) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 1876165) (lf 122609103093768) (lf 1876165) (lf 1876165)) (node (lf 3326221) (lf 8707754992490189996044) (lf 3326221) (lf 3326221))) (node (node (lf 1318945) (lf 8265069165716397735952) (lf 1318945) (lf 1318945)) (node (lf 99740291233317385855918146) (lf 7527109347266800336942) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 7584211023) (lf 1004406082942500914) (lf 7584211023) (lf 7584211023)) (node (lf 3350935) (lf 103359999082534) (lf 3350935) (lf 3350935)))) (node (node (node (lf 9740205143287027277830) (lf 3277173) (lf 720952) (lf 9740205143287027277830)) (node (lf 133603213615283) (lf 9298077831044803428376) (lf 133603213615283) (lf 133603213615283)) (node (lf 120960373522580) (lf 9298077847537477845046) (lf 120960373522580) (lf 120960373522580)) (node (lf 17181909236) (lf 990868890009567240) (lf 17181909236) (lf 17181909236))) (node (node (lf 5570453523) (lf 963877534318641198) (lf 8707809069770579001418) (lf 5570453523)) (node (lf 138001260109995) (lf 1080969471201902620) (lf 138001260109995) (lf 138001260109995)) (node (lf 778331) (lf 8855419050058031251528) (lf 778331) (lf 778331)) (node (lf 2056383) (lf 8707529812508821061644) (lf 2056383) (lf 2056383))) (node (node (lf 1269787) (lf 136349105750032) (lf 1269787) (lf 1269787)) (node (lf 11953940559313576148996) (lf 1008908577555300396) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 13282160193960349040712) (lf 12818939916) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3391773) (lf 8707854071681992327180) (lf 3391773) (lf 3391773))) (node (node (lf 15101075617) (lf 981868287690506264) (lf 15101075617) (lf 15101075617)) (node (lf 8634058124478159274122) (lf 8265069182209072152622) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1657386792662171752) (lf 14965997624) (lf 1657386792662171752) (lf 1657386792662171752)) (node (lf 3195211) (lf 8117369126630537445418) (lf 3195211) (lf 3195211))))) (node (node (node (node (lf 548869) (lf 3277145) (lf 11409358890) (lf 548869)) (node (lf 129205167022219) (lf 7379481339386699038744) (lf 129205167022219) (lf 129205167022219)) (node (lf 130306960629957) (lf 7600896326860307644468) (lf 130306960629957) (lf 130306960629957)) (node (lf 16846315699) (lf 1004423676336767044) (lf 16846315699) (lf 16846315699))) (node (node (lf 42333143965709) (lf 1008913528579162128) (lf 891816087292264508) (lf 42333143965709)) (node (lf 11363716799950966136882) (lf 112155286667292) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 48934106505241) (lf 1117004870256787514) (lf 48934106505241) (lf 48934106505241)) (node (lf 70926889492573) (lf 891806189405683720) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 10182836931263069331460) (lf 1080973874818842696) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 35738221912093) (lf 1008923970718318620) (lf 35738221912093) (lf 35738221912093)) (node (lf 876647) (lf 1117010369157185614) (lf 876647) (lf 876647)) (node (lf 17249018049) (lf 846753699786588172) (lf 17249018049) (lf 17249018049))) (node (node (lf 85837127663781805736280076) (lf 1116988374763552784) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 127008023044231) (lf 1135019264605519916) (lf 127008023044231) (lf 127008023044231)) (node (lf 68727060930661) (lf 1004423673115541524) (lf 68727060930661) (lf 68727060930661)) (node (lf 3309867) (lf 846758099712180244) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1089541) (lf 3539297) (lf 107764085456946) (lf 1089541)) (node (lf 11142328850567594819598) (lf 1116992773347000344) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 1071978770998050958) (lf 8265060178308352278580) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 139104933028069) (lf 14967079004) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 3154255887) (lf 136352529317912) (lf 1062952873401057340) (lf 3154255887)) (node (lf 65424633258023) (lf 1080959575597105180) (lf 65424633258023) (lf 65424633258023)) (node (lf 1810525) (lf 1117004870659440704) (lf 1810525) (lf 1810525)) (node (lf 141304224719037) (lf 12616957960) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 10268893331) (lf 136354073174106) (lf 10268893331) (lf 10268893331)) (node (lf 532543) (lf 963865983540641836) (lf 532543) (lf 532543)) (node (lf 1876069) (lf 1117024663613866074) (lf 1876069) (lf 1876069)) (node (lf 3449251) (lf 8707709956493916209164) (lf 3449251) (lf 3449251))) (node (node (lf 1564833) (lf 7600923328666862616592) (lf 1564833) (lf 1564833)) (node (lf 57730333745161) (lf 138555109113900) (lf 57730333745161) (lf 57730333745161)) (node (lf 132507057823949) (lf 134155384815654) (lf 132507057823949) (lf 132507057823949)) (node (lf 3424567) (lf 11945787430) (lf 3424567) (lf 3424567)))) (node (node (node (lf 4764803079) (lf 3342701) (lf 1062952873400696888) (lf 4764803079)) (node (lf 30240126951443) (lf 7527172385566955733016) (lf 30240126951443) (lf 30240126951443)) (node (lf 8929206034056095482002) (lf 1135043457619820596) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16712130743) (lf 1062972122370768988) (lf 16712130743) (lf 16712130743))) (node (node (lf 1224988445433233416) (lf 98960543219756) (lf 8707809066472044118084) (lf 1224988445433233416)) (node (lf 33539064487979) (lf 864793387331960860) (lf 33539064487979) (lf 33539064487979)) (node (lf 123709890977997) (lf 8265060189303468556360) (lf 123709890977997) (lf 123709890977997)) (node (lf 1007727) (lf 6980042760) (lf 1007727) (lf 1007727))) (node (node (lf 48932092846101) (lf 8043465042451602014224) (lf 48932092846101) (lf 48932092846101)) (node (lf 565315) (lf 1135006070465789996) (lf 565315) (lf 565315)) (node (lf 7047274567) (lf 14965997576) (lf 7047274567) (lf 7047274567)) (node (lf 3490065) (lf 8707773006888699510796) (lf 3490065) (lf 3490065))) (node (node (lf 6509830173) (lf 1117012564019724304) (lf 6509830173) (lf 6509830173)) (node (lf 99740291233317385788735498) (lf 1116994973846683694) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16175194343) (lf 14966734898) (lf 16175194343) (lf 16175194343)) (node (lf 3473729) (lf 13153894438) (lf 3473729) (lf 3473729)))) (node (node (node (lf 5033271307) (lf 3449251) (lf 16375513144) (lf 5033271307)) (node (lf 837769598330101906) (lf 8265123213309972791320) (lf 837769598330101906) (lf 837769598330101906)) (node (lf 134155184144532) (lf 9298167919530025418806) (lf 134155184144532) (lf 134155184144532)) (node (lf 8255332411) (lf 765693303332175880) (lf 8255332411) (lf 8255332411))) (node (node (lf 12013707411) (lf 1008913530995081268) (lf 14093713490) (lf 12013707411)) (node (lf 9224227824150619963546) (lf 981894675969933340) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1827035) (lf 1117015866312753224) (lf 1827035) (lf 1827035)) (node (lf 1958111) (lf 882782497342275596) (lf 1958111) (lf 1958111))) (node (node (lf 6107144219) (lf 819734300642869264) (lf 6107144219) (lf 6107144219)) (node (lf 13490495621) (lf 900825483422728236) (lf 13490495621) (lf 13490495621)) (node (lf 1925227) (lf 990896930777956364) (lf 1925227) (lf 1925227)) (node (lf 3522845) (lf 9003074034455920082956) (lf 3522845) (lf 3522845))) (node (node (lf 1482885) (lf 1134990677302804504) (lf 1482885) (lf 1482885)) (node (lf 42336231399437) (lf 9298122879135705120814) (lf 42336231399437) (lf 42336231399437)) (node (lf 16175194349) (lf 1004413780195098684) (lf 16175194349) (lf 16175194349)) (node (lf 3342667) (lf 93464394399786) (lf 3342667) (lf 3342667))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3490139) (lf 9003074050948594499626) (lf 77978150488493595035746308)) (node (lf 128655344099466) (lf 9297942723055982067736) (lf 128655344099466) (lf 128655344099466)) (node (lf 1062970472097464516) (lf 1116994974249336884) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 1675407238955417700) (lf 1062972120894373958) (lf 1675407238955417700) (lf 1675407238955417700))) (node (node (lf 81000834017453136196747268) (lf 83565836787736) (lf 12617187388) (lf 81000834017453136196747268)) (node (lf 134702859460787) (lf 123151745122332) (lf 134702859460787) (lf 134702859460787)) (node (lf 1549287205854838808) (lf 1117015865373229114) (lf 1549287205854838808) (lf 1549287205854838808)) (node (lf 68726792364093) (lf 846774590507466760) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 99516071190661) (lf 1008918479804039244) (lf 99516071190661) (lf 99516071190661)) (node (lf 68723570810925) (lf 1135026961187029020) (lf 68723570810925) (lf 68723570810925)) (node (lf 106994141370981130044981282) (lf 1117015866715406414) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 9482761497348356702400) (lf 76971719983116) (lf 9482761497348356702400) (lf 9482761497348356702400))) (node (node (lf 270351) (lf 7379508356586416799760) (lf 270351) (lf 270351)) (node (lf 8486466154191170060422) (lf 1008923970718318636) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 68726792429613) (lf 14965735462) (lf 68726792429613) (lf 68726792429613)) (node (lf 3506477) (lf 882786897804951572) (lf 3506477) (lf 3506477)))) (node (node (node (lf 1409392645) (lf 3309923) (lf 11946098738) (lf 1409392645)) (node (lf 1581231) (lf 8855274908481676066840) (lf 1581231) (lf 1581231)) (node (lf 50033618214931) (lf 8043708256622689763380) (lf 50033618214931) (lf 50033618214931)) (node (lf 136905641205941) (lf 15839256684) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 9731956875) (lf 109964249595932) (lf 8707755023276515573828) (lf 9731956875)) (node (lf 1107989974220161174) (lf 864790088797028380) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 68725718605901) (lf 8265105220901695832128) (lf 68725718605901) (lf 68725718605901)) (node (lf 139104664527037) (lf 1062952873400696840) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 12282159251) (lf 1135030264486920288) (lf 12282159251) (lf 12282159251)) (node (lf 1581247) (lf 1135002771930857516) (lf 1581247) (lf 1581247)) (node (lf 7852630117) (lf 1135043461646352496) (lf 7852630117) (lf 7852630117)) (node (lf 3211529) (lf 107761535320076) (lf 3211529) (lf 3211529))) (node (node (lf 1564827) (lf 9298023783451228373008) (lf 1564827) (lf 1564827)) (node (lf 13490503876) (lf 8264952088618760306734) (lf 13490503876) (lf 13490503876)) (node (lf 1135039063399416036) (lf 12819185706) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3277113) (lf 115454224302118) (lf 3277113) (lf 3277113)))) (node (node (node (lf 108861718642823) (lf 3457393) (lf 107759119401016) (lf 108861718642823)) (node (lf 63225878437907) (lf 1117002668951797784) (lf 63225878437907) (lf 63225878437907)) (node (lf 16443400389) (lf 7527136373262611120182) (lf 16443400389) (lf 16443400389)) (node (lf 16577781943) (lf 76968364179464) (lf 16577781943) (lf 16577781943))) (node (node (lf 9731956877) (lf 112155286855724) (lf 13288276038) (lf 9731956877)) (node (lf 94905178124558541550665770) (lf 1008908577555300380) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 139103053766861) (lf 8265069196502723313736) (lf 139103053766861) (lf 139103053766861)) (node (lf 2105595) (lf 134148204068872) (lf 2105595) (lf 2105595))) (node (node (lf 84628054252200188107210760) (lf 9297843639466133225488) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 1614019) (lf 1008906378532012076) (lf 1614019) (lf 1614019)) (node (lf 6912794663) (lf 122604942049292) (lf 6912794663) (lf 6912794663)) (node (lf 3195157) (lf 9396092940) (lf 3195157) (lf 3195157))) (node (node (lf 4362346513) (lf 1117024658647810064) (lf 4362346513) (lf 4362346513)) (node (lf 120410282221707) (lf 7527172397661583638574) (lf 120410282221707) (lf 120410282221707)) (node (lf 16040943791) (lf 1062972119552196658) (lf 16040943791) (lf 16040943791)) (node (lf 3178821) (lf 852006) (lf 3178821) (lf 3178821)))) (node (node (node (lf 10403029131) (lf 3391869) (lf 120953259130936) (lf 10403029131)) (node (lf 1089973376620322962) (lf 8855446045267516456984) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 103367511432038939215151126) (lf 7379562422871689527354) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16980599003) (lf 891794094777597960) (lf 16980599003) (lf 16980599003))) (node (node (lf 14161436819) (lf 1008913531129298998) (lf 15838576728) (lf 14161436819)) (node (lf 35738222026797) (lf 1135017065582231580) (lf 35738222026797) (lf 35738222026797)) (node (lf 12986944728738600517664) (lf 1135043458961997896) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 8658067569) (lf 1062926485121449996) (lf 8658067569) (lf 8658067569))) (node (node (lf 14698111123) (lf 963849490866208784) (lf 14698111123) (lf 14698111123)) (node (lf 1630279) (lf 1080969471201902636) (lf 1630279) (lf 1630279)) (node (lf 16040960235) (lf 1099000914021089292) (lf 16040960235) (lf 16040960235)) (node (lf 3490079) (lf 765693306419363860) (lf 3490079) (lf 3490079))) (node (node (lf 10846928735012479320070) (lf 837753097467297816) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 59929625468997) (lf 1117015864567922734) (lf 59929625468997) (lf 59929625468997)) (node (lf 7852679251) (lf 1004418178241675324) (lf 7852679251) (lf 7852679251)) (node (lf 3457359) (lf 103365502009386) (lf 3457359) (lf 3457359))))) (node (node (node (node (lf 1597573) (lf 3293533) (lf 7231970451485188653106) (lf 1597573)) (node (lf 59927477723149) (lf 8264952076524132401176) (lf 59927477723149) (lf 59927477723149)) (node (lf 8707854107422429315212) (lf 8265006135112823734324) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 13724936101522781798452) (lf 122609103208522) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 918813498284261508) (lf 918841536568459288) (lf 134153036005436) (lf 918813498284261508)) (node (lf 12685058197) (lf 810743593928343580) (lf 12685058197) (lf 12685058197)) (node (lf 104576584825608357357895706) (lf 1135043458022473786) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 114852675792889672121417788) (lf 97863514603528) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 810731505810817156) (lf 1008919579315667022) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 139101174472891) (lf 136355548889116) (lf 139101174472891) (lf 139101174472891)) (node (lf 1876163) (lf 8855446079352376918102) (lf 1876163) (lf 1876163)) (node (lf 3219847) (lf 1098955282677432332) (lf 3219847) (lf 3219847))) (node (node (lf 188431) (lf 8264952072126085890064) (lf 188431) (lf 188431)) (node (lf 57729259987013) (lf 1080983764853276716) (lf 57729259987013) (lf 57729259987013)) (node (lf 110016382146554406048989228) (lf 122608834625574) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (node (lf 3506479) (lf 120956211920916) (lf 3506479) (lf 3506479)))) (node (node (node (lf 1155205) (lf 3228009) (lf 134152364916786) (lf 1155205)) (node (lf 16174817455) (lf 7527136356769936703512) (lf 16174817455) (lf 16174817455)) (node (lf 12470512451469747699730) (lf 8855419039062914973748) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 16980549813) (lf 16375513183) (lf 16980549813) (lf 16980549813))) (node (node (lf 13892706443) (lf 117660831105052) (lf 8117477227315245695044) (lf 13892706443)) (node (lf 35737953558553) (lf 981883680853491740) (lf 35737953558553) (lf 35737953558553)) (node (lf 53332555702301) (lf 8855446067257749012544) (lf 53332555702301) (lf 53332555702301)) (node (lf 9445872513900345131196) (lf 13288128520) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 14429905047) (lf 684626310076760080) (lf 14429905047) (lf 14429905047)) (node (lf 1581121) (lf 900818886352863276) (lf 1581121) (lf 1581121)) (node (lf 15906676933) (lf 122607492284424) (lf 15906676933) (lf 15906676933)) (node (lf 3326217) (lf 882782499758440460) (lf 3326217) (lf 3326217))) (node (node (lf 1826967) (lf 1117002668414926864) (lf 1826967) (lf 1826967)) (node (lf 50033081294923) (lf 8855256906177794457646) (lf 50033081294923) (lf 50033081294923)) (node (lf 1135039063399366860) (lf 1004423674591936554) (lf 1135039063399366860) (lf 1135039063399366860)) (node (lf 3391803) (lf 134148203675686) (lf 3391803) (lf 3391803)))) (node (node (node (lf 40133852274697) (lf 3424627) (lf 990902974870536248) (lf 40133852274697)) (node (lf 102816619602099) (lf 8043699234030272217112) (lf 102816619602099) (lf 102816619602099)) (node (lf 14832672917) (lf 8855337975369133785142) (lf 14832672917) (lf 14832672917)) (node (lf 140754200477940) (lf 882782497342062600) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 1543675923) (lf 131948912074796) (lf 120959835799626) (lf 1543675923)) (node (lf 103916399648923) (lf 900825483422728220) (lf 103916399648923) (lf 103916399648923)) (node (lf 16980353229) (lf 8855401035659521736776) (lf 16980353229) (lf 16980353229)) (node (lf 2105535) (lf 7231790286609372577804) (lf 2105535) (lf 2105535))) (node (node (lf 87971199107220) (lf 864770297587531792) (lf 87971199107220) (lf 87971199107220)) (node (lf 1613893) (lf 864793387331960876) (lf 1613893) (lf 1613893)) (node (lf 62129454243913) (lf 860290892316508172) (lf 62129454243913) (lf 62129454243913)) (node (lf 3326229) (lf 990868890010189836) (lf 3326229) (lf 3326229))) (node (node (lf 12953329817) (lf 837753097467166744) (lf 12953329817) (lf 12953329817)) (node (lf 8634058124478226456770) (lf 9298059828740921819182) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 8855513644349823500462) (lf 516152) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3293509) (lf 134148204068902) (lf 3293509) (lf 3293509)))) (node (node (node (lf 11476885643) (lf 3359103) (lf 1099008059235991608) (lf 11476885643)) (node (lf 64325255864371) (lf 9298239960631389061144) (lf 64325255864371) (lf 64325255864371)) (node (lf 135804116066455) (lf 8855301948771138011194) (lf 135804116066455) (lf 135804116066455)) (node (lf 16846250203) (lf 1062930883167813640) (lf 16846250203) (lf 16846250203))) (node (node (lf 29139004465171) (lf 136352529596474) (lf 134155183489116) (lf 29139004465171)) (node (lf 33539064504349) (lf 1008918473160097820) (lf 33539064504349) (lf 33539064504349)) (node (lf 140752589668572) (lf 9298122895628379537484) (lf 140752589668572) (lf 140752589668572)) (node (lf 8657969217) (lf 9002776796880513089548) (lf 8657969217) (lf 8657969217))) (node (node (lf 15944730714125) (lf 1134986279256424464) (lf 15944730714125) (lf 15944730714125)) (node (lf 118211393167559) (lf 963880277192015916) (lf 118211393167559) (lf 118211393167559)) (node (lf 16040943819) (lf 1004406080929234964) (lf 16040943819) (lf 16040943819)) (node (lf 3227943) (lf 846758097833099284) (lf 3227943) (lf 3227943))) (node (node (lf 32438747504683) (lf 927825091356885016) (lf 32438747504683) (lf 32438747504683)) (node (lf 12249124504285601153036) (lf 1135043457217167406) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 111830139851395719213236274) (lf 1099000917242314812) (lf 111830139851395719213236274) (lf 111830139851395719213236274)) (node (lf 3195219) (lf 7305793452179133595690) (lf 3195219) (lf 3195219)))))) (node (node (node (node (node (lf 90117) (lf 3424599) (lf 111062083518506) (lf 90117)) (node (lf 102816082649227) (lf 136349642752024) (lf 102816082649227) (lf 102816082649227)) (node (lf 130306960629963) (lf 1116992775226048564) (lf 130306960629963) (lf 130306960629963)) (node (lf 16577880275) (lf 14966882372) (lf 16577880275) (lf 16577880275))) (node (node (lf 15944059559947) (lf 878285499884830736) (lf 8707746011679214305340) (lf 15944059559947)) (node (lf 64325524332597) (lf 102258474057756) (lf 64325524332597) (lf 64325524332597)) (node (lf 9076798001593970114710) (lf 1117002671233499194) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 68727732084845) (lf 93462246801416) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 10182836931263069331474) (lf 981894683016511560) (lf 9003074072938827055186) (lf 10182836931263069331474)) (node (lf 35738221977645) (lf 1008919572671741980) (lf 35738221977645) (lf 35738221977645)) (node (lf 843877) (lf 9298167931624653324364) (lf 843877) (lf 843877)) (node (lf 17249050817) (lf 801717705391882252) (lf 17249050817) (lf 17249050817))) (node (node (lf 85835946946058649289785356) (lf 7895990169053459496976) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 127007083520135) (lf 1008918473160097836) (lf 127007083520135) (lf 127007083520135)) (node (lf 1941613) (lf 14966489108) (lf 1941613) (lf 1941613)) (node (lf 3195179) (lf 7453331363877431509012) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1597579) (lf 3473761) (lf 846774593460338738) (lf 1597579)) (node (lf 1433647) (lf 7896026202248525037592) (lf 1433647) (lf 1433647)) (node (lf 131405532717255) (lf 8855337974269622157364) (lf 131405532717255) (lf 131405532717255)) (node (lf 16980549875) (lf 778328) (lf 16980549875) (lf 16980549875))) (node (node (lf 1171471) (lf 1080947480969109528) (lf 1098981670956761148) (lf 1171471)) (node (lf 1499191) (lf 963865983540641820) (lf 1499191) (lf 1499191)) (node (lf 9224371956933029675162) (lf 9298059838636526469184) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 139105067180253) (lf 6979780616) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 5838675991) (lf 136353804738646) (lf 5838675991) (lf 5838675991)) (node (lf 138551351550138) (lf 837765192095219756) (lf 138551351550138) (lf 138551351550138)) (node (lf 1925315) (lf 8855446081551400173658) (lf 1925315) (lf 1925315)) (node (lf 3318163) (lf 846753701665669132) (lf 3318163) (lf 3318163))) (node (node (lf 1319067) (lf 1116994971833417744) (lf 1319067) (lf 1319067)) (node (lf 57730333745221) (lf 1135030259721961516) (lf 57730333745221) (lf 57730333745221)) (node (lf 132507057873101) (lf 14965997606) (lf 132507057873101) (lf 132507057873101)) (node (lf 3309875) (lf 1062930883168370708) (lf 3309875) (lf 3309875)))) (node (node (node (lf 1105927) (lf 3244397) (lf 103359999082552) (lf 1105927)) (node (lf 131954281660560) (lf 8855301930079440338968) (lf 131954281660560) (lf 131954281660560)) (node (lf 16309248211) (lf 9298167918430513791028) (lf 16309248211) (lf 16309248211)) (node (lf 16712130803) (lf 1099000918718709842) (lf 16712130803) (lf 16712130803))) (node (node (lf 9346855575561) (lf 95660598984739) (lf 13154189380) (lf 9346855575561)) (node (lf 1405158271937331224) (lf 918834384642424860) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 12839492372788972978204) (lf 1135043458425126976) (lf 12839492372788972978204) (lf 12839492372788972978204)) (node (lf 1056879) (lf 851976) (lf 1056879) (lf 1056879))) (node (node (lf 31338296188949) (lf 7379382255796850196496) (lf 31338296188949) (lf 31338296188949)) (node (lf 12953559201) (lf 1008905279020367916) (lf 12953559201) (lf 12953559201)) (node (lf 1892455) (lf 1564680) (lf 1892455) (lf 1892455)) (node (lf 3375377) (lf 111060070252556) (lf 3375377) (lf 3375377))) (node (node (lf 2214830105) (lf 1117005966949859344) (lf 2214830105) (lf 2214830105)) (node (lf 99739700883462732043010058) (lf 8043618181331607306286) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 7584210991) (lf 1004410480989077554) (lf 7584210991) (lf 7584210991)) (node (lf 3375425) (lf 990895278289027110) (lf 3375425) (lf 3375425)))) (node (node (node (lf 9740205143287027277828) (lf 3309941) (lf 14764703800) (lf 9740205143287027277828)) (node (lf 102816619585683) (lf 8855364980474223640600) (lf 102816619585683) (lf 102816619585683)) (node (lf 134155184259220) (lf 1117005969499996214) (lf 134155184259220) (lf 134155184259220)) (node (lf 2056315) (lf 76972793364488) (lf 2056315) (lf 2056315))) (node (node (lf 82814444134824463330082835) (lf 1008913530592428078) (lf 8707854105766852788298) (lf 82814444134824463330082835)) (node (lf 7010609527555859234970) (lf 136352327270428) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 778327) (lf 1117012567777820744) (lf 778327) (lf 778327)) (node (lf 2023663) (lf 801717702841647116) (lf 2023663) (lf 2023663))) (node (node (lf 1946378259) (lf 1134986279256293392) (lf 1946378259) (lf 1946378259)) (node (lf 11953940561512599404548) (lf 1080966172666970156) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 1621353597059760200) (lf 9396019212) (lf 1621353597059760200) (lf 1621353597059760200)) (node (lf 3440925) (lf 9003001976861882023948) (lf 3440925) (lf 3440925))) (node (node (lf 319523) (lf 1008889885857382424) (lf 319523) (lf 319523)) (node (lf 1679437) (lf 1117005968963125294) (lf 1679437) (lf 1679437)) (node (lf 1657395039200723052) (lf 122610311200824) (lf 1657395039200723052) (lf 1657395039200723052)) (node (lf 3244363) (lf 846770192461004842) (lf 3244363) (lf 3244363))))) (node (node (node (node (lf 90119) (lf 3293529) (lf 129753781469226) (lf 90119)) (node (lf 102266259726474) (lf 8264925054926368129048) (lf 102266259726474) (lf 102266259726474)) (node (lf 121509793800333) (lf 8043618184630142189620) (lf 121509793800333) (lf 121509793800333)) (node (lf 16309182643) (lf 1062972120760156228) (lf 16309182643) (lf 16309182643))) (node (node (lf 42334217707533) (lf 136349105807376) (lf 111063291478076) (lf 42334217707533)) (node (lf 11363716799950966136852) (lf 113254932512796) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 53332287234073) (lf 1117012566838296634) (lf 53332287234073) (lf 53332287234073)) (node (lf 68727329366109) (lf 11408850952) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 99516071190675) (lf 136352865214536) (lf 99516071190675) (lf 99516071190675)) (node (lf 68723839311917) (lf 136353803845660) (lf 68723839311917) (lf 68723839311917)) (node (lf 942183) (lf 8855419053356566134862) (lf 942183) (lf 942183)) (node (lf 17248952545) (lf 882782497342423052) (lf 17248952545) (lf 17248952545))) (node (node (lf 85837127663780156267462668) (lf 6715425569931664982032) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 8486466157489772093634) (lf 981897974504865836) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 68727060930637) (lf 1062972117538930708) (lf 68727060930637) (lf 68727060930637)) (node (lf 3326251) (lf 8707709960891962720276) (lf 3326251) (lf 3326251)))) (node (node (node (lf 872488965) (lf 3162467) (lf 882803390479368242) (lf 872488965)) (node (lf 16040452267) (lf 7084387477402337886232) (lf 16040452267) (lf 16040452267)) (node (lf 1071978770998018190) (lf 8855355988668131672116) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 16980582645) (lf 1564776) (lf 16980582645) (lf 16980582645))) (node (node (lf 5301739535) (lf 1135014318682636312) (lf 9003074060844199149628) (lf 5301739535)) (node (lf 93696104730989123407855638) (lf 136351119163420) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 53332555817037) (lf 9298077853035035983936) (lf 53332555817037) (lf 53332555817037)) (node (lf 141304224653533) (lf 103359999082504) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 10268893319) (lf 1135026965952036954) (lf 10268893319) (lf 10268893319)) (node (lf 516155) (lf 1008901980485435436) (lf 516155) (lf 516155)) (node (lf 7315726437) (lf 1135043460169957466) (lf 7315726437) (lf 7315726437)) (node (lf 3482023) (lf 9002857861673805905932) (lf 3482023) (lf 3482023))) (node (node (lf 1826977) (lf 8265006115321614434320) (lf 1826977) (lf 1826977)) (node (lf 13490503876) (lf 7527082325669036064814) (lf 13490503876) (lf 13490503876)) (node (lf 139104396091597) (lf 1004406082405629994) (lf 139104396091597) (lf 139104396091597)) (node (lf 3506487) (lf 103358120001574) (lf 3506487) (lf 3506487)))) (node (node (node (lf 4765048839) (lf 3285391) (lf 1098981670956531768) (lf 4765048839)) (node (lf 63225610018867) (lf 7600959361861928157208) (lf 63225610018867) (lf 63225610018867)) (node (lf 14832787653) (lf 7379535399074901999670) (lf 14832787653) (lf 14832787653)) (node (lf 16577880279) (lf 1099000919389798492) (lf 16577880279) (lf 16577880279))) (node (node (lf 1224996691971784716) (lf 109955994976291) (lf 8707854102468317904964) (lf 1224996691971784716)) (node (lf 67623924949035) (lf 900822184887795740) (lf 67623924949035) (lf 67623924949035)) (node (lf 139103322218715) (lf 8855355999663247949896) (lf 139103322218715) (lf 139103322218715)) (node (lf 974959) (lf 129749620555784) (lf 974959) (lf 974959))) (node (node (lf 48932092846089) (lf 8264825971336519286800) (lf 48932092846089) (lf 48932092846089)) (node (lf 581699) (lf 864791188308672556) (lf 581699) (lf 581699)) (node (lf 7047274535) (lf 129757338238984) (lf 7047274535) (lf 7047274535)) (node (lf 3522833) (lf 115458116829196) (lf 3522833) (lf 3522833))) (node (node (lf 2214797329) (lf 8855446040869469945872) (lf 2214797329) (lf 2214797329)) (node (lf 120410416455883) (lf 9297996778346138517550) (lf 120410416455883) (lf 120410416455883)) (node (lf 16175194319) (lf 1004418177570586674) (lf 16175194319) (lf 16175194319)) (node (lf 3506497) (lf 13556596774) (lf 3506497) (lf 3506497)))) (node (node (node (lf 2885902347) (lf 3187075) (lf 115455700910136) (lf 2885902347)) (node (lf 1089973376620331187) (lf 8855419023669752184856) (lf 1089973376620331187) (lf 1089973376620331187)) (node (lf 1761367) (lf 1117024661197946934) (lf 1761367) (lf 1761367)) (node (lf 8255135803) (lf 81367618715656) (lf 8255135803) (lf 8255135803))) (node (node (lf 14161191059) (lf 136351521865763) (lf 134154512400466) (lf 14161191059)) (node (lf 9224227823600260169882) (lf 1008916274136809500) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1827031) (lf 9298167929425630068808) (lf 1827031) (lf 1827031)) (node (lf 1958079) (lf 9395552268) (lf 1958079) (lf 1958079))) (node (node (lf 3959644179) (lf 864770297587662864) (lf 3959644179) (lf 3959644179)) (node (lf 15369609413) (lf 918839882200645676) (lf 15369609413) (lf 15369609413)) (node (lf 7315742795) (lf 1004423672578670604) (lf 7315742795) (lf 7315742795)) (node (lf 3359007) (lf 9932423188) (lf 3359007) (lf 3359007))) (node (node (lf 1876149) (lf 783709901133545496) (lf 1876149) (lf 1876149)) (node (lf 59929625469003) (lf 8265123225404600696878) (lf 59929625469003) (lf 59929625469003)) (node (lf 17248952557) (lf 12819333180) (lf 17248952557) (lf 17248952557)) (node (lf 3391821) (lf 1062942977796014122) (lf 3391821) (lf 3391821))))) (node (node (node (node (lf 1106053) (lf 3178845) (lf 846774590507515954) (lf 1106053)) (node (lf 33538124898317) (lf 7379508360984463310872) (lf 33538124898317) (lf 33538124898317)) (node (lf 990904631520952460) (lf 9297996781644673400884) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 13724936101522781798452) (lf 13556768842) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 112709673787531) (lf 83567380365336) (lf 120958896275516) (lf 112709673787531)) (node (lf 12148170901) (lf 131948911886364) (lf 12148170901) (lf 12148170901)) (node (lf 1549291054346862616) (lf 9298167921729048674362) (lf 1549291054346862616) (lf 1549291054346862616)) (node (lf 114852675792889672658419804) (lf 882803388063301640) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 10268876933) (lf 136353133649996) (lf 10268876933) (lf 10268876933)) (node (lf 68723570810909) (lf 1080987063388209180) (lf 68723570810909) (lf 68723570810909)) (node (lf 1892581) (lf 8265123247394833252438) (lf 1892581) (lf 1892581)) (node (lf 3162371) (lf 990868890009927692) (lf 3162371) (lf 3162371))) (node (node (lf 778273) (lf 7527082309176361648144) (lf 778273) (lf 778273)) (node (lf 8486466157489704943750) (lf 1080981565829988396) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 68726792233005) (lf 103358321360934) (lf 68726792233005) (lf 68726792233005)) (node (lf 3359023) (lf 891794097059708948) (lf 3359023) (lf 3359023)))) (node (node (node (lf 4630618117) (lf 3342691) (lf 120958225186866) (lf 4630618117)) (node (lf 1433745) (lf 1116994972370288664) (lf 1433745) (lf 1433745)) (node (lf 63228026183699) (lf 1117005969365778484) (lf 63228026183699) (lf 63228026183699)) (node (lf 16712114357) (lf 15838576735) (lf 16712114357) (lf 16712114357))) (node (node (lf 9731956871) (lf 112155286593564) (lf 111063828348996) (lf 9731956871)) (node (lf 135252682399894) (lf 900818886352863260) (lf 135252682399894) (lf 135252682399894)) (node (lf 51133398229021) (lf 1117010368217661504) (lf 51133398229021) (lf 51133398229021)) (node (lf 139104664395965) (lf 891820483057057800) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 14429642899) (lf 136355549569136) (lf 14429642899) (lf 14429642899)) (node (lf 1564859) (lf 819754091852234796) (lf 1564859) (lf 1564859)) (node (lf 7315693637) (lf 122604941836296) (lf 7315693637) (lf 7315693637)) (node (lf 3227913) (lf 7748515293456293724172) (lf 3227913) (lf 3227913))) (node (node (lf 1826971) (lf 7527172381168909221904) (lf 1826971) (lf 1826971)) (node (lf 1646790) (lf 8855247898978539700270) (lf 1646790) (lf 1646790)) (node (lf 1080994218402152652) (lf 11409285162) (lf 1080994218402152652) (lf 1080994218402152652)) (node (lf 3309881) (lf 120952453529638) (lf 3309881) (lf 3309881)))) (node (node (node (lf 13745036271623) (lf 3482023) (lf 1062957271447273528) (lf 13745036271623)) (node (lf 92484965266054652776169490) (lf 9298059816646293913624) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 14161584277) (lf 8855301946572114755638) (lf 14161584277) (lf 14161584277)) (node (lf 16577650871) (lf 801717702841434120) (lf 16577650871) (lf 16577650871))) (node (node (lf 10805715085) (lf 117660831105068) (lf 13288407110) (lf 10805715085)) (node (lf 94905178124558541550665754) (lf 1080966172666970140) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 15101305037) (lf 8855365006862502707272) (lf 15101305037) (lf 15101305037)) (node (lf 2105591) (lf 666609713215078412) (lf 2105591) (lf 2105591))) (node (node (lf 84628054252200188107194376) (lf 79167790219280) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 1630403) (lf 1080963973643681836) (lf 1630403) (lf 1630403)) (node (lf 16040911047) (lf 1004396184787566604) (lf 16040911047) (lf 16040911047)) (node (lf 3227925) (lf 129751768203276) (lf 3227925) (lf 3227925))) (node (node (lf 6509830161) (lf 1135043455203901456) (lf 6509830161) (lf 6509830161)) (node (lf 129207314800843) (lf 7600959373956556062766) (lf 129207314800843) (lf 129207314800843)) (node (lf 16040911055) (lf 1099000916571226162) (lf 16040911055) (lf 16040911055)) (node (lf 3195205) (lf 15838576678) (lf 3195205) (lf 3195205)))) (node (node (node (lf 11476770955) (lf 3416479) (lf 1062970465587003448) (lf 11476770955)) (node (lf 1482805) (lf 1117015863091527704) (lf 1482805) (lf 1482805)) (node (lf 103367511432038939215052822) (lf 7527136375461634375738) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16980598971) (lf 9932275720) (lf 16980598971) (lf 16980598971))) (node (node (lf 7748434236364146507923) (lf 136352529563702) (lf 16375513176) (lf 7748434236364146507923)) (node (lf 35738222026781) (lf 927853678659469340) (lf 35738222026781) (lf 35738222026781)) (node (lf 106390194929471084095537184) (lf 8043744298613848326220) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 8658067553) (lf 1098955282677284876) (lf 8658067553) (lf 8658067553))) (node (node (lf 12550627467) (lf 1008885487811002384) (lf 12550627467) (lf 12550627467)) (node (lf 47834058006599) (lf 136352327270444) (lf 47834058006599) (lf 47834058006599)) (node (lf 16846266603) (lf 122605478920212) (lf 16846266603) (lf 16846266603)) (node (lf 3522847) (lf 97866467393556) (lf 3522847) (lf 3522847))) (node (node (lf 10847144907794593103878) (lf 864774695634173976) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 51132458639373) (lf 9298167915131978907694) (lf 51132458639373) (lf 51132458639373)) (node (lf 7852679219) (lf 990896933999181884) (lf 7852679219) (lf 7852679219)) (node (lf 3490127) (lf 846770194340085802) (lf 3490127) (lf 3490127))))) (node (node (node (node (lf 1138823) (lf 3318163) (lf 103366038880306) (lf 1138823)) (node (lf 1351112876580225036) (lf 8855247886883911794712) (lf 1351112876580225036) (lf 1351112876580225036)) (node (lf 1062970472097415308) (lf 8855301945472603127860) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 1675407238955302964) (lf 1099000918181838922) (lf 1675407238955302964) (lf 1675407238955302964))) (node (node (lf 918813498284261508) (lf 927848735823216664) (lf 9002956967253887303740) (lf 918813498284261508)) (node (lf 16443220149) (lf 819750793317302300) (lf 16443220149) (lf 16443220149)) (node (lf 121510733439131) (lf 7896107289032050409536) (lf 121510733439131) (lf 121510733439131)) (node (lf 114852565098911132447113276) (lf 103358120001544) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 1237015) (lf 136353267867726) (lf 1237015) (lf 1237015)) (node (lf 139100906021045) (lf 1135039055815114780) (lf 139100906021045) (lf 139100906021045)) (node (lf 1925351) (lf 1117015867252277334) (lf 1925351) (lf 1925351)) (node (lf 3227907) (lf 7231970430594467725324) (lf 3227907) (lf 3227907))) (node (node (lf 516119) (lf 8855247882485865283600) (lf 516119) (lf 516119)) (node (lf 40136939708425) (lf 136354072313900) (lf 40136939708425) (lf 40136939708425)) (node (lf 110016824881924623630434348) (lf 122609103093798) (lf 110016824881924623630434348) (lf 110016824881924623630434348)) (node (lf 3522863) (lf 9932963860) (lf 3522863) (lf 3522863)))) (node (node (node (lf 13221601413) (lf 3260777) (lf 1062947375842787378) (lf 13221601413)) (node (lf 1581201) (lf 7600923333064909127704) (lf 1581201) (lf 1581201)) (node (lf 12470512453668770955282) (lf 1117012566435643444) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 9298276040563618513076) (lf 16376389748) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 11745222791) (lf 119859854393372) (lf 909834883848290372) (lf 11745222791)) (node (lf 35737953542169) (lf 1008905279020367900) (lf 35737953542169) (lf 35737953542169)) (node (lf 68725987057693) (lf 1117015865775882304) (lf 68725987057693) (lf 68725987057693)) (node (lf 9445872513900345000124) (lf 1062958370958917640) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 7896026202252887867526) (lf 684626311150501904) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 11806208975238779568160) (lf 918833285130780716) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 1941733) (lf 14965735432) (lf 1941733) (lf 1941733)) (node (lf 3178765) (lf 8707745985290935238668) (lf 3178765) (lf 3178765))) (node (node (lf 1564815) (lf 9298059812248247402512) (lf 1564815) (lf 1564815)) (node (lf 58829174317131) (lf 1116992774823395374) (lf 58829174317131) (lf 58829174317131)) (node (lf 1957999) (lf 1062972119015325738) (lf 1957999) (lf 1957999)) (node (lf 3473723) (lf 882808885621522470) (lf 3473723) (lf 3473723)))) (node (node (node (lf 9739988966106397196292) (lf 3178869) (lf 111057654333496) (lf 9739988966106397196292)) (node (lf 100617462112403) (lf 8265060162915189489688) (lf 100617462112403) (lf 100617462112403)) (node (lf 16443482261) (lf 1117002670965063734) (lf 16443482261) (lf 16443482261)) (node (lf 140754200477940) (lf 891789696731021320) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 1812111379) (lf 16643358755) (lf 13556842570) (lf 1812111379)) (node (lf 138001394393267) (lf 918839882200645660) (lf 138001394393267) (lf 138001394393267)) (node (lf 1135030266232520908) (lf 1117010368754532424) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 2056439) (lf 81373255860236) (lf 2056439) (lf 2056439))) (node (node (lf 10268885140) (lf 900799095143366672) (lf 10268885140) (lf 10268885140)) (node (lf 11953940561512800755778) (lf 900822184887795756) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 62129454227529) (lf 1004406080392364044) (lf 62129454227529) (lf 62129454227529)) (node (lf 3424537) (lf 76972793987084) (lf 3424537) (lf 3424537))) (node (node (lf 15100813465) (lf 864774695634042904) (lf 15100813465) (lf 15100813465)) (node (lf 8043708269824413548682) (lf 7896125293534955274286) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1974385) (lf 1564728) (lf 1974385) (lf 1974385)) (node (lf 3342661) (lf 1099008059235991590) (lf 3342661) (lf 3342661)))) (node (node (node (lf 13624369291) (lf 3383707) (lf 7305793462074738245692) (lf 13624369291)) (node (lf 33538661834773) (lf 1135043455740772376) (lf 33538661834773) (lf 33538661834773)) (node (lf 1108007568553951430) (lf 1116998273186922554) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 16846250171) (lf 3758407688) (lf 16846250171) (lf 16846250171))) (node (node (lf 15944596496389) (lf 900827140743299136) (lf 15838576744) (lf 15944596496389)) (node (lf 68723570860085) (lf 1080976068271767580) (lf 68723570860085) (lf 68723570860085)) (node (lf 123709958095008) (lf 8265123241897275113548) (lf 123709958095008) (lf 123709958095008)) (node (lf 8657838145) (lf 801717703244398604) (lf 8657838145) (lf 8657838145))) (node (node (lf 33537050976269) (lf 6641611572038928285712) (lf 33537050976269) (lf 33537050976269)) (node (lf 127007486189767) (lf 1008916274136809516) (lf 127007486189767) (lf 127007486189767)) (node (lf 16040943787) (lf 1004410478975811604) (lf 16040943787) (lf 16040943787)) (node (lf 3260711) (lf 9932570644) (lf 3260711) (lf 3260711))) (node (node (lf 58827831894059) (lf 963853888912719896) (lf 58827831894059) (lf 58827831894059)) (node (lf 12249124504285601103884) (lf 7379517383576880857140) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 16577896691) (lf 1004411581708681284) (lf 16577896691) (lf 16577896691)) (node (lf 3227987) (lf 107763548586026) (lf 3227987) (lf 3227987)))))) (node (node (node (node (node (lf 155653) (lf 3178841) (lf 11409227818) (lf 155653)) (node (lf 129205167055019) (lf 1134990677302935576) (lf 129205167055019) (lf 129205167055019)) (node (lf 121509793849485) (lf 7084387492795500675124) (lf 121509793849485) (lf 121509793849485)) (node (lf 16577880243) (lf 1004418178778546244) (lf 16577880243) (lf 16577880243))) (node (node (lf 15944059559941) (lf 900827137522073616) (lf 9002893916859104002108) (lf 15944059559941)) (node (lf 64325255864341) (lf 105557411594268) (lf 64325255864341) (lf 64325255864341)) (node (lf 53332287348809) (lf 9298059835337991585850) (lf 53332287348809) (lf 53332287348809)) (node (lf 68727732019293) (lf 846770192460890120) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 10182836929063844724740) (lf 1008916280780783688) (lf 1062970465587101788) (lf 10182836929063844724740)) (node (lf 35738221977629) (lf 136353266909212) (lf 35738221977629) (lf 35738221977629)) (node (lf 876645) (lf 1117024662674341964) (lf 876645) (lf 876645)) (node (lf 17249018097) (lf 801717706465624076) (lf 17249018097) (lf 17249018097))) (node (node (lf 85837127537679366701088780) (lf 8264925050528321617936) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 127008023109831) (lf 1080976068271767596) (lf 127008023109831) (lf 127008023109831)) (node (lf 68727060930667) (lf 1004418175557320724) (lf 68727060930667) (lf 68727060930667)) (node (lf 3244331) (lf 103364025614356) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1597587) (lf 3490145) (lf 8707709977384637136946) (lf 1597587)) (node (lf 11142328850567594852390) (lf 8264961083723387158552) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 1071978770998051014) (lf 9298059832039456702516) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 139104664576181) (lf 1826904) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 1140973579) (lf 1080947480969371672) (lf 990895279094595644) (lf 1140973579)) (node (lf 31339772796967) (lf 981880382318559260) (lf 31339772796967) (lf 31339772796967)) (node (lf 9224371956933029609626) (lf 8265060184905422045248) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 139105067180221) (lf 129749620293640) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 3691175955) (lf 1135024766928781398) (lf 3691175955) (lf 3691175955)) (node (lf 138551150198964) (lf 900815587817930796) (lf 138551150198964) (lf 138551150198964)) (node (lf 1990851) (lf 1117015867520712794) (lf 1990851) (lf 1990851)) (node (lf 3326211) (lf 8117414146134136815628) (lf 3326211) (lf 3326211))) (node (node (lf 1319063) (lf 7379562399781945344016) (lf 1319063) (lf 1319063)) (node (lf 48933166948361) (lf 136355548889132) (lf 48933166948361) (lf 48933166948361)) (node (lf 139104127639757) (lf 122610311200806) (lf 139104127639757) (lf 139104127639757)) (node (lf 3424565) (lf 846770192460890150) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1543577607) (lf 3260781) (lf 990895278289027128) (lf 1543577607)) (node (lf 1466419) (lf 1116998270905221144) (lf 1466419) (lf 1466419)) (node (lf 14698569875) (lf 1117024661063729204) (lf 14698569875) (lf 14698569875)) (node (lf 16712130791) (lf 129757338239064) (lf 16712130791) (lf 16712130791))) (node (node (lf 18143082815497) (lf 95662008287276) (lf 129755526299716) (lf 18143082815497)) (node (lf 1405158271937314840) (lf 136351656099868) (lf 1405158271937314840) (lf 1405158271937314840)) (node (lf 12839492374438441746460) (lf 7896125307828606435400) (lf 12839492374438441746460) (lf 12839492374438441746460)) (node (lf 1056863) (lf 15838576648) (lf 1056863) (lf 1056863))) (node (node (lf 31337759285257) (lf 7526956208386795044880) (lf 31337759285257) (lf 31337759285257)) (node (lf 17248559293) (lf 1080962874132037676) (lf 17248559293) (lf 17248559293)) (node (lf 7449944167) (lf 778248) (lf 7449944167) (lf 7449944167)) (node (lf 3408145) (lf 7748542315054057996300) (lf 3408145) (lf 3408145))) (node (node (lf 2214830097) (lf 1117010364996435984) (lf 2214830097) (lf 2214830097)) (node (lf 99740291179273090748661770) (lf 8264979110216524578862) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7449731119) (lf 12819251250) (lf 7449731119) (lf 7449731119)) (node (lf 3408193) (lf 1062952873400696870) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1138699) (lf 3342709) (lf 852024) (lf 1138699)) (node (lf 133603213631667) (lf 1117005967486730264) (lf 133603213631667) (lf 133603213631667)) (node (lf 134154513055892) (lf 8265105215404137693238) (lf 134154513055892) (lf 134154513055892)) (node (lf 8389615707) (lf 1062926485121237000) (lf 8389615707) (lf 8389615707))) (node (node (lf 10134659219) (lf 900827139937992756) (lf 14093582418) (lf 10134659219)) (node (lf 9224227824150620029098) (lf 1135012667535654940) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 778319) (lf 9298140907827865796680) (lf 778319) (lf 778319)) (node (lf 2023647) (lf 76969572352012) (lf 2023647) (lf 2023647))) (node (node (lf 1946378251) (lf 783705503087034384) (lf 1946378251) (lf 1946378251)) (node (lf 13758963909) (lf 136351924568108) (lf 13758963909) (lf 13758963909)) (node (lf 1621357445551800392) (lf 14966423564) (lf 1621357445551800392) (lf 1621357445551800392)) (node (lf 3473693) (lf 1062926485121990668) (lf 3473693) (lf 3473693))) (node (node (lf 352291) (lf 1080947480969052184) (lf 352291) (lf 352291)) (node (lf 51132458688581) (lf 8855401021365870575662) (lf 51132458688581) (lf 51132458688581)) (node (lf 1657395039200723048) (lf 134155384815672) (lf 1657395039200723048) (lf 1657395039200723048)) (node (lf 3260747) (lf 882798990016839722) (lf 3260747) (lf 3260747))))) (node (node (node (node (lf 155655) (lf 3359067) (lf 134151828045866) (lf 155655)) (node (lf 128655344124075) (lf 8855220865286147522584) (lf 128655344124075) (lf 128655344124075)) (node (lf 130305886822541) (lf 8264979113515059462196) (lf 130305886822541) (lf 130305886822541)) (node (lf 9224480056519836713138) (lf 1099000917779185732) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 42334217805837) (lf 136349106069520) (lf 7748542341442337062972) (lf 42334217805837)) (node (lf 12685058227) (lf 117653515894812) (lf 12685058227) (lf 12685058227)) (node (lf 1549291054346977352) (lf 9298140900131284402234) (lf 1549291054346977352) (lf 1549291054346977352)) (node (lf 68727329366077) (lf 93464394285064) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 10268876947) (lf 1135017070347386952) (lf 10268876947) (lf 10268876947)) (node (lf 68723839311901) (lf 1008926169741606940) (lf 68723839311901) (lf 68723839311901)) (node (lf 942187) (lf 1117012568180473934) (lf 942187) (lf 942187)) (node (lf 17248952513) (lf 909804095509299212) (lf 17248952513) (lf 17248952513))) (node (node (lf 85837127663781805736230924) (lf 6862999522521609830416) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 7896134315035445444742) (lf 1008919572671741996) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 68727060930605) (lf 122606955348006) (lf 68727060930605) (lf 68727060930605)) (node (lf 3391789) (lf 7305793440084505690132) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1409359877) (lf 3195235) (lf 891810589734125618) (lf 1409359877)) (node (lf 16040452239) (lf 7379535382582227583000) (lf 16040452239) (lf 16040452239)) (node (lf 8781650092016033906830) (lf 1117004869854134324) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 139104933028021) (lf 852063) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 3154239495) (lf 2953076764) (lf 7453376426261984362564) (lf 3154239495)) (node (lf 104465887019158) (lf 1135002771930857500) (lf 104465887019158) (lf 104465887019158)) (node (lf 68725987057755) (lf 8043708263219759530048) (lf 68725987057755) (lf 68725987057755)) (node (lf 141304224653501) (lf 990895278289027080) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 12282175639) (lf 1080987068958376032) (lf 12282175639) (lf 12282175639)) (node (lf 516151) (lf 1080959575597105196) (lf 516151) (lf 516151)) (node (lf 7852597349) (lf 1117024664016519264) (lf 7852597349) (lf 7852597349)) (node (lf 3383707) (lf 7305793435686459179020) (lf 3383707) (lf 3383707))) (node (node (lf 1269911) (lf 8855301925681393827856) (lf 1269911) (lf 1269911)) (node (lf 13490503876) (lf 7600869301964008489006) (lf 13490503876) (lf 13490503876)) (node (lf 139104127590605) (lf 1004410480452206634) (lf 139104127590605) (lf 139104127590605)) (node (lf 3178809) (lf 107756703383590) (lf 3178809) (lf 3178809)))) (node (node (node (lf 13355835527) (lf 3375473) (lf 909834881834975288) (lf 13355835527)) (node (lf 63225878454323) (lf 8265042148516679974936) (lf 63225878454323) (lf 63225878454323)) (node (lf 16443482323) (lf 1116994974383554614) (lf 16443482323) (lf 16443482323)) (node (lf 16577880247) (lf 1099008066416705644) (lf 16577880247) (lf 16577880247))) (node (node (lf 1224996691971784712) (lf 109955995164716) (lf 1062957271447568452) (lf 1224996691971784712)) (node (lf 67623924883483) (lf 918836583665713180) (lf 67623924883483) (lf 67623924883483)) (node (lf 14832853197) (lf 1117004871196311624) (lf 14832853197) (lf 14832853197)) (node (lf 909407) (lf 120953259130888) (lf 909407) (lf 909407))) (node (node (lf 84628054144109948558278664) (lf 8855121781696298680336) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 614467) (lf 900819985864507436) (lf 614467) (lf 614467)) (node (lf 7449927719) (lf 134155384815624) (lf 7449927719) (lf 7449927719)) (node (lf 3522835) (lf 9395961868) (lf 3522835) (lf 3522835))) (node (node (lf 4362346521) (lf 1117015862554656784) (lf 4362346521) (lf 4362346521)) (node (lf 129206509478091) (lf 8265006131814288850990) (lf 129206509478091) (lf 129206509478091)) (node (lf 16175194287) (lf 122607492595762) (lf 16175194287) (lf 16175194287)) (node (lf 3522881) (lf 720934) (lf 3522881) (lf 3522881)))) (node (node (node (lf 5033517067) (lf 3219847) (lf 6980042808) (lf 5033517067)) (node (lf 1089971177462849682) (lf 1117012564556595224) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 48934106587207) (lf 9298239977124063477814) (lf 48934106587207) (lf 48934106587207)) (node (lf 16980599027) (lf 846758097832804360) (lf 16980599027) (lf 16980599027))) (node (node (lf 12013723795) (lf 136351521988660) (lf 14764703832) (lf 12013723795)) (node (lf 1548349) (lf 1080973869248479260) (lf 1548349) (lf 1548349)) (node (lf 1827023) (lf 1117024662405906504) (lf 1827023) (lf 1827023)) (node (lf 9445859000902036996286) (lf 76971719835660) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 6107389979) (lf 900799095143497744) (lf 6107389979) (lf 6107389979)) (node (lf 13758931077) (lf 927847081589604396) (lf 13758931077) (lf 13758931077)) (node (lf 7315742763) (lf 122604942589964) (lf 7315742763) (lf 7315742763)) (node (lf 3440927) (lf 765693304271880212) (lf 3440927) (lf 3440927))) (node (node (lf 1876101) (lf 810731499300421656) (lf 1876101) (lf 1876101)) (node (lf 51132458688525) (lf 1117012566032990254) (lf 51132458688525) (lf 51132458688525)) (node (lf 140753663541484) (lf 12617244732) (lf 140753663541484) (lf 140753663541484)) (node (lf 3359055) (lf 1098971775351849002) (lf 3359055) (lf 3359055))))) (node (node (node (node (lf 1138821) (lf 3244381) (lf 11945836594) (lf 1138821)) (node (lf 59927477723179) (lf 7527082313574408159256) (lf 59927477723179) (lf 59927477723179)) (node (lf 1062962225558880396) (lf 7379562419573154644020) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 1675407238955417652) (lf 14966931530) (lf 1675407238955417652) (lf 1675407238955417652))) (node (node (lf 112709673787525) (lf 878297595049787416) (lf 12617318460) (lf 112709673787525)) (node (lf 16443154611) (lf 16643358748) (lf 16443154611) (lf 16443154611)) (node (lf 51133398278219) (lf 1117024661466382394) (lf 51133398278219) (lf 51133398278219)) (node (lf 114852675792889672658419772) (lf 891810587452260360) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 12147957909) (lf 1135019269370642508) (lf 12147957909) (lf 12147957909)) (node (lf 68723570745373) (lf 136354475016220) (lf 68723570745373) (lf 68723570745373)) (node (lf 1925349) (lf 1117012568717344854) (lf 1925349) (lf 1925349)) (node (lf 3187075) (lf 76972793724940) (lf 3187075) (lf 3187075))) (node (node (lf 221207) (lf 7600869285471334072336) (lf 221207) (lf 221207)) (node (lf 1646665) (lf 136353803845676) (lf 1646665) (lf 1646665)) (node (lf 110016824881924623630630988) (lf 122608163455014) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (node (lf 3408175) (lf 111060607123476) (lf 3408175) (lf 3408175)))) (node (node (node (lf 4630683653) (lf 3178857) (lf 11946229810) (lf 4630683653)) (node (lf 1974447) (lf 9297996766251510611992) (lf 1974447) (lf 1974447)) (node (lf 12470512453668972421186) (lf 9298086853637220974644) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 16980549861) (lf 15839518828) (lf 16980549861) (lf 16980549861))) (node (node (lf 13892722831) (lf 112155286855708) (lf 7748542345840383574084) (lf 13892722831)) (node (lf 35737953558581) (lf 918833285130780700) (lf 35737953558581) (lf 35737953558581)) (node (lf 68725718605853) (lf 8265123235300205346880) (lf 68725718605853) (lf 68725718605853)) (node (lf 139104127525053) (lf 13153894408) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 12282159239) (lf 138555109113923) (lf 12282159239) (lf 12282159239)) (node (lf 1564855) (lf 837768490630152236) (lf 1564855) (lf 1564855)) (node (lf 7852564549) (lf 122605478772744) (lf 7852564549) (lf 7852564549)) (node (lf 3260681) (lf 882782498684698636) (lf 3260681) (lf 3260681))) (node (node (lf 1237135) (lf 7896107262643771342864) (lf 1237135) (lf 1237135)) (node (lf 1646788) (lf 1116991675311751214) (lf 1646788) (lf 1646788)) (node (lf 1135039063399416012) (lf 14966669354) (lf 1135039063399416012) (lf 1135039063399416012)) (node (lf 3326265) (lf 6979780646) (lf 3326265) (lf 3326265)))) (node (node (node (lf 13745036271621) (lf 3506545) (lf 13288128568) (lf 13745036271621)) (node (lf 92487031301390908245950482) (lf 7600977376260437671960) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 16443400341) (lf 1116998272918487094) (lf 16443400341) (lf 16443400341)) (node (lf 9150697582724241866934) (lf 76969572139016) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 87970662170764) (lf 123158389325868) (lf 1062958370959196230) (lf 87970662170764)) (node (lf 94905178124558541550600218) (lf 136351924568092) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 16980386013) (lf 1117005970707955784) (lf 16980386013) (lf 16980386013)) (node (lf 2105583) (lf 6567707499954620760076) (lf 2105583) (lf 2105583))) (node (node (lf 87971199107220) (lf 783705503086903312) (lf 87971199107220) (lf 87971199107220)) (node (lf 1663171) (lf 136351656099884) (lf 1663171) (lf 1663171)) (node (lf 16577781959) (lf 1004400582834143244) (lf 16577781959) (lf 16577781959)) (node (lf 3277077) (lf 134149814779916) (lf 3277077) (lf 3277077))) (node (node (lf 6510092321) (lf 83565836730392) (lf 6510092321) (lf 6510092321)) (node (lf 129206509461643) (lf 8855337970971087274030) (lf 129206509461643) (lf 129206509461643)) (node (lf 16040911023) (lf 122608163455032) (lf 16040911023) (lf 16040911023)) (node (lf 3227973) (lf 16375513126) (lf 3227973) (lf 3227973)))) (node (node (node (lf 13624254603) (lf 3506557) (lf 1098999263142838328) (lf 13624254603)) (node (lf 33538930286643) (lf 9298167903037351002136) (lf 33538930286643) (lf 33538930286643)) (node (lf 103367511432038389123694614) (lf 7600923351756606799930) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 16846315739) (lf 990873288056143880) (lf 16846315739) (lf 16846315739))) (node (node (lf 1220629) (lf 963877535123947578) (lf 14764802140) (lf 1220629)) (node (lf 68723839311931) (lf 963882476215304220) (lf 68723839311931) (lf 68723839311931)) (node (lf 12987084341976450695200) (lf 8265105227498765598796) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 8658067521) (lf 765688906225369100) (lf 8658067521) (lf 8658067521))) (node (node (lf 14698111115) (lf 1080943082922672144) (lf 14698111115) (lf 14698111115)) (node (lf 56630687883271) (lf 1135012667535654956) (lf 56630687883271) (lf 56630687883271)) (node (lf 15906726091) (lf 1004396185324437524) (lf 15906726091) (lf 15906726091)) (node (lf 3162407) (lf 801722103438393364) (lf 3162407) (lf 3162407))) (node (node (lf 10847144912192639614982) (lf 900803493190008856) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 59928551661581) (lf 1117024660661076014) (lf 59928551661581) (lf 59928551661581)) (node (lf 7986896947) (lf 1004423675799896124) (lf 7986896947) (lf 7986896947)) (node (lf 3539279) (lf 846770195413827626) (lf 3539279) (lf 3539279))))) (node (node (node (node (lf 1204359) (lf 3375457) (lf 7748479285549995622450) (lf 1204359)) (node (lf 1351139265865949226) (lf 1116991673835356184) (lf 1351139265865949226) (lf 1351139265865949226)) (node (lf 1695823) (lf 1116998272784269364) (lf 1695823) (lf 1695823)) (node (lf 139104933028083) (lf 14093639762) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 112159850864778) (lf 963877532842246168) (lf 990895278289256508) (lf 112159850864778)) (node (lf 134702859460757) (lf 837765192095219740) (lf 134702859460757) (lf 134702859460757)) (node (lf 121510733373595) (lf 8265042170506912530496) (lf 121510733373595) (lf 121510733373595)) (node (lf 114852675792886373586534460) (lf 458760) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 1677910035) (lf 981902379597906006) (lf 1677910035) (lf 1677910035)) (node (lf 139101174472885) (lf 138555109113884) (lf 139101174472885) (lf 139101174472885)) (node (lf 1990887) (lf 9298167937122211463254) (lf 1990887) (lf 1990887)) (node (lf 3260675) (lf 7305757406889440149516) (lf 3260675) (lf 3260675))) (node (node (lf 516111) (lf 1116991673298485264) (lf 516111) (lf 516111)) (node (lf 57730333745223) (lf 1135026961187029036) (lf 57730333745223) (lf 57730333745223)) (node (lf 110016824868412175078228012) (lf 1564710) (lf 110016824868412175078228012) (lf 110016824868412175078228012)) (node (lf 3162419) (lf 129752305074196) (lf 3162419) (lf 3162419)))) (node (node (node (lf 1220741) (lf 3309929) (lf 882808885621522488) (lf 1220741)) (node (lf 1974465) (lf 7896071238244798824472) (lf 1974465) (lf 1974465)) (node (lf 14698602707) (lf 9298140896832749518900) (lf 14698602707) (lf 14698602707)) (node (lf 2023543) (lf 122609640079442) (lf 2023543) (lf 2023543))) (node (node (lf 13892706439) (lf 123158389325852) (lf 115461874925636) (lf 13892706439)) (node (lf 11511056563710617616408) (lf 1080962874132037660) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 68725718491165) (lf 9298167925027583557696) (lf 68725718491165) (lf 68725718491165)) (node (lf 9445872513899808129212) (lf 13556596744) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 1253401) (lf 6420151563962208682000) (lf 1253401) (lf 1253401)) (node (lf 96718788228421268288241696) (lf 927840484519739436) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 16443547845) (lf 122608163454984) (lf 16443547845) (lf 16443547845)) (node (lf 3244301) (lf 7453376395475658784780) (lf 3244301) (lf 3244301))) (node (node (lf 1826959) (lf 1117004867438215184) (lf 1826959) (lf 1826959)) (node (lf 58829979623499) (lf 9297978763947629002798) (lf 58829979623499) (lf 58829979623499)) (node (lf 7584211051) (lf 1099000916034355242) (lf 7584211051) (lf 7584211051)) (node (lf 3506491) (lf 12616957990) (lf 3506491) (lf 3506491)))) (node (node (node (lf 9740205138888510980100) (lf 3195253) (lf 1062960569982206008) (lf 9740205138888510980100)) (node (lf 133602945179827) (lf 8855355973274968883224) (lf 133602945179827) (lf 133602945179827)) (node (lf 16443285653) (lf 9298059833138968330294) (lf 16443285653) (lf 16443285653)) (node (lf 16712122612) (lf 9395339272) (lf 16712122612) (lf 16712122612))) (node (node (lf 3422724115) (lf 16643547180) (lf 129755928952906) (lf 3422724115)) (node (lf 103916399583387) (lf 927847081589604380) (lf 103916399583387) (lf 103916399583387)) (node (lf 1826911) (lf 9298122893429356281928) (lf 1826911) (lf 1826911)) (node (lf 2056431) (lf 666609716570521612) (lf 2056431) (lf 2056431))) (node (node (lf 10738671766) (lf 918813493921284112) (lf 10738671766) (lf 10738671766)) (node (lf 11953832472922519257092) (lf 918836583665713196) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 13282160193960349040712) (lf 1004410478438940684) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3490073) (lf 1062926485121859596) (lf 3490073) (lf 3490073))) (node (node (lf 12953329809) (lf 900803493189877784) (lf 12953329809) (lf 12953329809)) (node (lf 8634004080183119200394) (lf 8265060175009817395246) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 62129856946281) (lf 1826872) (lf 62129856946281) (lf 62129856946281)) (node (lf 3260743) (lf 801734195918815274) (lf 3260743) (lf 3260743)))) (node (node (node (lf 13624500363) (lf 3408255) (lf 107764756545596) (lf 13624500363)) (node (lf 64325524299827) (lf 95660598984732) (lf 64325524299827) (lf 64325524299827)) (node (lf 999917328870719638) (lf 9298023806540972556346) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 16846119099) (lf 103358119854088) (lf 16846119099) (lf 16846119099))) (node (node (lf 29139004497941) (lf 136352529645632) (lf 16375513192) (lf 29139004497941)) (node (lf 33539064438813) (lf 136353132675100) (lf 33539064438813) (lf 33539064438813)) (node (lf 1153045214564941984) (lf 1117012568046256204) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 17249050873) (lf 6936777489418304241676) (lf 17249050873) (lf 17249050873))) (node (node (lf 51129237020685) (lf 6715398548333900709904) (lf 51129237020685) (lf 51129237020685)) (node (lf 113812943986823) (lf 1080973869248479276) (lf 113812943986823) (lf 113812943986823)) (node (lf 16846250155) (lf 1004413777510744084) (lf 16846250155) (lf 16846250155)) (node (lf 3309863) (lf 990873288056438804) (lf 3309863) (lf 3309863))) (node (node (lf 90068884478223274941366282) (lf 981868287690637336) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 121509793849541) (lf 7527091336166825705524) (lf 121509793849541) (lf 121509793849541)) (node (lf 16846332147) (lf 1004413780731969604) (lf 16846332147) (lf 16846332147)) (node (lf 3277139) (lf 882798991359115306) (lf 3277139) (lf 3277139)))))) (node (node (node (node (node (lf 286725) (lf 3211609) (lf 120957688315946) (lf 286725)) (node (lf 129204361715851) (lf 7084333434206809341976) (lf 129204361715851) (lf 129204361715851)) (node (lf 130305886871693) (lf 7379535397975390371892) (lf 130305886871693) (lf 130305886871693)) (node (lf 16846315731) (lf 122608700555332) (lf 16846315731) (lf 16846315731))) (node (node (lf 24740957921293) (lf 963877532305375248) (lf 7453376421863937851452) (lf 24740957921293)) (node (lf 64325524299797) (lf 109955994976284) (lf 64325524299797) (lf 64325524299797)) (node (lf 53332287348761) (lf 8265060181606887161914) (lf 53332287348761) (lf 53332287348761)) (node (lf 70926889558125) (lf 882798990016725000) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 10182836931262867980292) (lf 1080973869248479267) (lf 1098999263142936668) (lf 10182836931262867980292)) (node (lf 68723839311925) (lf 981902372551442460) (lf 68723839311925) (lf 68723839311925)) (node (lf 942181) (lf 1135043459230433356) (lf 942181) (lf 942181)) (node (lf 17249018081) (lf 8707664920497642422284) (lf 17249018081) (lf 17249018081))) (node (node (lf 85837127663781805736280084) (lf 8855220860888101011472) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 127007486173319) (lf 136353132675116) (lf 127007486173319) (lf 127007486173319)) (node (lf 62129722712109) (lf 122605479329812) (lf 62129722712109) (lf 62129722712109)) (node (lf 3260715) (lf 7748479269057321205780) (lf 3260715) (lf 3260715)))) (node (node (node (lf 873778601320824964) (lf 3514795) (lf 7305793456577180106802) (lf 873778601320824964)) (node (lf 11142328850567594852366) (lf 8855256894083166552088) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 999912930287337614) (lf 8043699249423435006004) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 16443662517) (lf 14764728412) (lf 16443662517) (lf 16443662517))) (node (node (lf 1140973575) (lf 1080971123154092056) (lf 9003002003250161090620) (lf 1140973575)) (node (lf 31339772698647) (lf 1008901980485435420) (lf 31339772698647) (lf 31339772698647)) (node (lf 9224371956382669815962) (lf 8855355995265201438784) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 141304224719085) (lf 134148203675656) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 5838921751) (lf 1008926176385433690) (lf 5838921751) (lf 5838921751)) (node (lf 138551351550132) (lf 918829986595848236) (lf 138551351550132) (lf 138551351550132)) (node (lf 1089999768121016514) (lf 9298167939321234718810) (lf 1089999768121016514) (lf 1089999768121016514)) (node (lf 3350935) (lf 846753702739410956) (lf 3350935) (lf 3350935))) (node (node (lf 1319055) (lf 7527136352371890192400) (lf 1319055) (lf 1319055)) (node (lf 57729259970569) (lf 1135039055815114796) (lf 57729259970569) (lf 57729259970569)) (node (lf 139104396091621) (lf 129757338239014) (lf 139104396091621) (lf 139104396091621)) (node (lf 3359031) (lf 846774590507466790) (lf 3359031) (lf 3359031)))) (node (node (node (lf 2617319431) (lf 3309933) (lf 103361072824376) (lf 2617319431)) (node (lf 32439284441139) (lf 9298023787849274884120) (lf 32439284441139) (lf 32439284441139)) (node (lf 16309182611) (lf 9298239976024551850036) (lf 16309182611) (lf 16309182611)) (node (lf 16712130775) (lf 134155384815704) (lf 16712130775) (lf 16712130775))) (node (node (lf 10035172900632860393480) (lf 98959536521251) (lf 134153572876356) (lf 10035172900632860393480)) (node (lf 1531963) (lf 1135007169977434140) (lf 1531963) (lf 1531963)) (node (lf 15101305051) (lf 8043699260418551283784) (lf 15101305051) (lf 15101305051)) (node (lf 1007735) (lf 16375513096) (lf 1007735) (lf 1007735))) (node (node (lf 48929945329673) (lf 7600743184681767469072) (lf 48929945329673) (lf 48929945329673)) (node (lf 1153027620231151776) (lf 136351521865772) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 7986815079) (lf 122609640030216) (lf 7986815079) (lf 7986815079)) (node (lf 3457297) (lf 8117477196528920117260) (lf 3457297) (lf 3457297))) (node (node (lf 4362346525) (lf 8855419019271705673744) (lf 4362346525) (lf 4362346525)) (node (lf 99740291233316286277107722) (lf 8855274920576303972398) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 16175194347) (lf 11946156082) (lf 16175194347) (lf 16175194347)) (node (lf 3440961) (lf 1098981670956531750) (lf 3440961) (lf 3440961)))) (node (node (node (lf 2885787659) (lf 3252619) (lf 15838576696) (lf 2885787659)) (node (lf 133603213598867) (lf 1117010365533306904) (lf 133603213598867) (lf 133603213598867)) (node (lf 1098999269451923604) (lf 1117015865104793654) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 8389615675) (lf 1098955282677071880) (lf 8389615675) (lf 8389615675))) (node (node (lf 10403094675) (lf 963877534721294388) (lf 120960372670546) (lf 10403094675)) (node (lf 9224227824150620029082) (lf 918844280247222300) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1843423) (lf 8855446071655795523656) (lf 1843423) (lf 1843423)) (node (lf 2023615) (lf 846753699786440716) (lf 2023615) (lf 2023615))) (node (node (lf 3959660571) (lf 810727101253910544) (lf 3959660571) (lf 3959660571)) (node (lf 112713432342661) (lf 1135009369000722476) (lf 112713432342661) (lf 112713432342661)) (node (lf 1621357445551784008) (lf 1004418175020449804) (lf 1621357445551784008) (lf 1621357445551784008)) (node (lf 3490077) (lf 1098955282677825548) (lf 3490077) (lf 3490077))) (node (node (lf 417827) (lf 136349642620952) (lf 417827) (lf 417827)) (node (lf 59928551710789) (lf 1117010367009701934) (lf 59928551710789) (lf 59928551710789)) (node (lf 1657395039200706664) (lf 1004411581171810364) (lf 1657395039200706664) (lf 1657395039200706664)) (node (lf 3293515) (lf 11408965674) (lf 3293515) (lf 3293515))))) (node (node (node (node (lf 155659) (lf 3391835) (lf 93465468403754) (lf 155659)) (node (lf 128654538793098) (lf 1116988375300423704) (lf 128654538793098) (lf 128654538793098)) (node (lf 130306960629901) (lf 8855274923874838855732) (lf 130306960629901) (lf 130306960629901)) (node (lf 2007157) (lf 14966898758) (lf 2007157) (lf 2007157))) (node (node (lf 81000834017446539126980612) (lf 107212584484888) (lf 115461338054716) (lf 81000834017446539126980612)) (node (lf 103915996995733) (lf 119852807585820) (lf 103915996995733) (lf 103915996995733)) (node (lf 12691792317210438467608) (lf 8855446063959214129210) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 68727329235005) (lf 93465468026888) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 12147925139) (lf 963882483530252364) (lf 12147925139) (lf 12147925139)) (node (lf 33538661785629) (lf 136354072313884) (lf 33538661785629) (lf 33538661785629)) (node (lf 942147) (lf 8855446074954330406990) (lf 942147) (lf 942147)) (node (lf 17248821441) (lf 9395699724) (lf 17248821441) (lf 17248821441))) (node (node (lf 270363) (lf 7084360451406527102992) (lf 270363) (lf 270363)) (node (lf 8486430125394151096454) (lf 136353266909228) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 62129722466349) (lf 122607492284454) (lf 62129722466349) (lf 62129722466349)) (node (lf 3457325) (lf 107762072190996) (lf 3457325) (lf 3457325)))) (node (node (node (lf 4630585349) (lf 3228003) (lf 115460666966066) (lf 4630585349)) (node (lf 1071961176664260750) (lf 8264979098121896673304) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1728595) (lf 9298077846437966217268) (lf 1728595) (lf 1728595)) (node (lf 16712114405) (lf 1826920) (lf 16712114405) (lf 16712114405))) (node (node (lf 5301985295) (lf 4496654364) (lf 108864805060676) (lf 5301985295)) (node (lf 135252682399922) (lf 837768490630152220) (lf 135252682399922) (lf 135252682399922)) (node (lf 53332555816989) (lf 1117005970171084864) (lf 53332555816989) (lf 53332555816989)) (node (lf 139104664527069) (lf 103361072824328) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 14429659287) (lf 136354475827296) (lf 14429659287) (lf 14429659287)) (node (lf 516143) (lf 136351119163436) (lf 516143) (lf 516143)) (node (lf 7047258181) (lf 1135043460572610656) (lf 7047258181) (lf 7047258181)) (node (lf 3178761) (lf 7453367388276404027404) (lf 3178761) (lf 3178761))) (node (node (lf 1269903) (lf 1116998270368350224) (lf 1269903) (lf 1269903)) (node (lf 13490503876) (lf 8043591159733843034158) (lf 13490503876) (lf 13490503876)) (node (lf 9298240007368016167116) (lf 1004413778987139114) (lf 9298240007368016167116) (lf 9298240007368016167116)) (node (lf 3211577) (lf 458790) (lf 3211577) (lf 3211577)))) (node (node (node (lf 13355901063) (lf 3408241) (lf 13153894456) (lf 13355901063)) (node (lf 63225878470707) (lf 8855337958876459368472) (lf 63225878470707) (lf 63225878470707)) (node (lf 14832787605) (lf 7379562420672666271798) (lf 14832787605) (lf 14832787605)) (node (lf 16577781975) (lf 666609712007053320) (lf 16577781975) (lf 16577781975))) (node (node (lf 1224996691971768328) (lf 112155286667299) (lf 8707773038774536716358) (lf 1224996691971768328)) (node (lf 94902964506261946789871642) (lf 927843783054671900) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 16980353243) (lf 9298077857433082495048) (lf 16980353243) (lf 16980353243)) (node (lf 115457138689183988937637950) (lf 129749620686856) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 84628054252200188107210772) (lf 1116976280135467024) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 680003) (lf 918834384642424876) (lf 680003) (lf 680003)) (node (lf 7986798631) (lf 1004384090159480844) (lf 7986798631) (lf 7986798631)) (node (lf 3178773) (lf 120955675049996) (lf 3178773) (lf 3178773))) (node (node (lf 6509830169) (lf 9298167898639304491024) (lf 6509830169) (lf 6509830169)) (node (lf 129207314784459) (lf 1116998272381616174) (lf 129207314784459) (lf 129207314784459)) (node (lf 16040943823) (lf 1004423675128807474) (lf 16040943823) (lf 16040943823)) (node (lf 3547567) (lf 14764703782) (lf 3547567) (lf 3547567)))) (node (node (node (lf 9597722763) (lf 3375485) (lf 129749620555832) (lf 9597722763)) (node (lf 1089973376486105234) (lf 9298140881439586730008) (lf 1089973376486105234) (lf 1089973376486105234)) (node (lf 65426915254355) (lf 1135043457754038326) (lf 65426915254355) (lf 65426915254355)) (node (lf 16980599019) (lf 882786895388639240) (lf 16980599019) (lf 16980599019))) (node (node (lf 12013756563) (lf 963877534855512118) (lf 852056) (lf 12013756563)) (node (lf 35738222026805) (lf 136352864206876) (lf 35738222026805) (lf 35738222026805)) (node (lf 1843297) (lf 9298239987019668127816) (lf 1843297) (lf 1843297)) (node (lf 2105473) (lf 76972793577484) (lf 2105473) (lf 2105473))) (node (node (lf 12550627475) (lf 918813493921415184) (lf 12550627475) (lf 12550627475)) (node (lf 8412634141899923931268) (lf 1008911876090232876) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7181262891) (lf 1062972117002059788) (lf 7181262891) (lf 7181262891)) (node (lf 3473695) (lf 93468420816916) (lf 3473695) (lf 3473695))) (node (node (lf 15302295684) (lf 819738698689380376) (lf 15302295684) (lf 15302295684)) (node (lf 59928551710733) (lf 8855446057362144362542) (lf 59928551710733) (lf 59928551710733)) (node (lf 1990771) (lf 14966816828) (lf 1990771) (lf 1990771)) (node (lf 3408207) (lf 7231970447087142141994) (lf 3408207) (lf 3408207))))) (node (node (node (node (lf 1204357) (lf 3277149) (lf 1062947375842525234) (lf 1204357)) (node (lf 59926403964941) (lf 7896017195049270280216) (lf 59926403964941) (lf 59926403964941)) (node (lf 1062970472097464460) (lf 7527136372163099492404) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 1675403390463279156) (lf 1004418179181199434) (lf 1675403390463279156) (lf 1675403390463279156))) (node (node (lf 79174300680324) (lf 900827138058944536) (lf 129754989428796) (lf 79174300680324)) (node (lf 134702322573461) (lf 138546786959388) (lf 134702322573461) (lf 134702322573461)) (node (lf 104576584825608357357961242) (lf 9298239979323086733370) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 114852675792889672658288700) (lf 11945787400) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 12147925125) (lf 963883583041880142) (lf 12147925125) (lf 12147925125)) (node (lf 106115557187765) (lf 1135030259721961500) (lf 106115557187765) (lf 106115557187765)) (node (lf 1990885) (lf 9298140915524447191126) (lf 1990885) (lf 1990885)) (node (lf 3195139) (lf 1062926485121597452) (lf 3195139) (lf 3195139))) (node (node (lf 221199) (lf 8043591143241168617488) (lf 221199) (lf 221199)) (node (lf 48933166964805) (lf 1008926169741606956) (lf 48933166964805) (lf 48933166964805)) (node (lf 110016824881924623630630956) (lf 122608700391462) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (node (lf 3457327) (lf 9932832788) (lf 3457327) (lf 3457327)))) (node (node (node (lf 10000375941) (lf 3211625) (lf 129754318340146) (lf 10000375941)) (node (lf 12953444497) (lf 7379562404179991855128) (lf 12953444497) (lf 12953444497)) (node (lf 12470404365078690807826) (lf 8265123228703135580212) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 139104664461493) (lf 16376127604) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 11745222795) (lf 112163272884252) (lf 909834882774548548) (lf 11745222795)) (node (lf 31339772813337) (lf 927840484519739420) (lf 31339772813337) (lf 31339772813337)) (node (lf 68725987057741) (lf 1117012567240949824) (lf 68725987057741) (lf 68725987057741)) (node (lf 9445872513900345131228) (lf 1062957271447273480) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 14429642887) (lf 138555109695612) (lf 14429642887) (lf 14429642887)) (node (lf 1564847) (lf 864790088797028396) (lf 1564847) (lf 1564847)) (node (lf 16443613413) (lf 122606955347976) (lf 16443613413) (lf 16443613413)) (node (lf 3293449) (lf 8117450174931155845132) (lf 3293449) (lf 3293449))) (node (node (lf 1564823) (lf 8855337954478412857360) (lf 1564823) (lf 1564823)) (node (lf 1663051) (lf 9297969756748374245422) (lf 1663051) (lf 1663051)) (node (lf 1135037413930598604) (lf 122606955724842) (lf 1135037413930598604) (lf 1135037413930598604)) (node (lf 3359035) (lf 129749620293670) (lf 3359035) (lf 3359035)))) (node (node (node (lf 40133315338245) (lf 3539313) (lf 13556596792) (lf 40133315338245)) (node (lf 92487031319405306755432466) (lf 7896125281440327368728) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 16443482309) (lf 8265042165009354391606) (lf 16443482309) (lf 16443482309)) (node (lf 140754200477940) (lf 846753699786227720) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 1204243) (lf 131948911886371) (lf 13556711498) (lf 1204243)) (node (lf 103916399648939) (lf 1135009369000722460) (lf 103916399648939) (lf 103916399648939)) (node (lf 139103322218701) (lf 9298086864632337252424) (lf 139103322218701) (lf 139103322218701)) (node (lf 2105567) (lf 666609714423037964) (lf 2105567) (lf 2105567))) (node (node (lf 87971199107220) (lf 810727101253779472) (lf 87971199107220) (lf 87971199107220)) (node (lf 1728707) (lf 1135007169977434156) (lf 1728707) (lf 1728707)) (node (lf 135255904018630) (lf 122604942196748) (lf 135255904018630) (lf 135255904018630)) (node (lf 3293461) (lf 8707809035685718540300) (lf 3293461) (lf 3293461))) (node (node (lf 10805780625) (lf 783709901133414424) (lf 10805780625) (lf 10805780625)) (node (lf 129207314768011) (lf 1117002670428192814) (lf 129207314768011) (lf 129207314768011)) (node (lf 16040714415) (lf 122608700391480) (lf 16040714415) (lf 16040714415)) (node (lf 3260741) (lf 1098999263142838310) (lf 3260741) (lf 3260741)))) (node (node (node (lf 11476787339) (lf 3539325) (lf 129749620686904) (lf 11476787339)) (node (lf 31339638579221) (lf 1117024659184680984) (lf 31339638579221) (lf 31339638579221)) (node (lf 135804116164807) (lf 8265006138411358617658) (lf 135804116164807) (lf 135804116164807)) (node (lf 16846315707) (lf 81370839941128) (lf 16846315707) (lf 16846315707))) (node (node (lf 15944596496403) (lf 1008913531397734458) (lf 129757136912476) (lf 15944596496403)) (node (lf 33539064504365) (lf 981896874993221660) (lf 33539064504365) (lf 33539064504365)) (node (lf 12987084341976450662432) (lf 1117010369022967884) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 8657969249) (lf 93467883945996) (lf 8657969249) (lf 8657969249))) (node (node (lf 14698373275) (lf 136349105881104) (lf 14698373275) (lf 14698373275)) (node (lf 98531217821732469624815622) (lf 918844280247222316) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15906726059) (lf 1004400583371014164) (lf 15906726059) (lf 15906726059)) (node (lf 3211559) (lf 9002812830075578630164) (lf 3211559) (lf 3211559))) (node (node (lf 1400875) (lf 918817891967926296) (lf 1400875) (lf 1400875)) (node (lf 59929625468941) (lf 9298239972726016966702) (lf 59929625468941) (lf 59929625468941)) (node (lf 7718199347) (lf 1062972120223285308) (lf 7718199347) (lf 7718199347)) (node (lf 3162451) (lf 9002857878166480322602) (lf 3162451) (lf 3162451))))) (node (node (node (node (lf 1597575) (lf 3408225) (lf 846774592386596914) (lf 1597575)) (node (lf 1351139264859291660) (lf 7379517368183718068248) (lf 1351139264859291660) (lf 1351139264859291660)) (node (lf 12322920488879339945998) (lf 9298023803242437673012) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 16712114419) (lf 14966997074) (lf 16712114419) (lf 16712114419))) (node (node (lf 112159649513604) (lf 981891931351760920) (lf 103361073053756) (lf 112159649513604)) (node (lf 16443154581) (lf 900815587817930780) (lf 16443154581) (lf 16443154581)) (node (lf 9224371956933029675210) (lf 8855337980866691924032) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 139105067245805) (lf 115454224302088) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 1677910023) (lf 1008923977362178134) (lf 1677910023) (lf 1677910023)) (node (lf 105565801365684) (lf 810743593928343596) (lf 105565801365684) (lf 105565801365684)) (node (lf 1892547) (lf 1117024663345430614) (lf 1892547) (lf 1892547)) (node (lf 3285391) (lf 103363488743436) (lf 3285391) (lf 3285391))) (node (node (lf 778255) (lf 9297969740255699828752) (lf 778255) (lf 778255)) (node (lf 48933166964745) (lf 1080987063388209196) (lf 48933166964745) (lf 48933166964745)) (node (lf 110016824881924623227781164) (lf 1826854) (lf 110016824881924623227781164) (lf 110016824881924623227781164)) (node (lf 3195187) (lf 134150351650836) (lf 3195187) (lf 3195187)))) (node (node (node (lf 13221666949) (lf 3342697) (lf 909830483788398648) (lf 13221666949)) (node (lf 1974417) (lf 8043645190834743672856) (lf 1974417) (lf 1974417)) (node (lf 16309215443) (lf 8855446060660679245876) (lf 16309215443) (lf 16309215443)) (node (lf 7986896951) (lf 1004423677276291154) (lf 7986896951) (lf 7986896951))) (node (node (lf 13892968591) (lf 16644595740) (lf 13154058308) (lf 13892968591)) (node (lf 1405158271937331252) (lf 136351521865756) (lf 1405158271937331252) (lf 1405158271937331252)) (node (lf 12839492374438441861196) (lf 1117024661869035584) (lf 12839492374438441861196) (lf 12839492374438441861196)) (node (lf 9335178535360133824700) (lf 720904) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 13745439023113) (lf 6862873421732043227152) (lf 13745439023113) (lf 13745439023113)) (node (lf 11806492703664705601568) (lf 963869282075574316) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 2007269) (lf 122608700391432) (lf 2007269) (lf 2007269)) (node (lf 3293453) (lf 891789699013197836) (lf 3293453) (lf 3293453))) (node (node (lf 8191210140627507527822) (lf 8043708236831480463376) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 58829979639883) (lf 7084387489496965791790) (lf 58829979639883) (lf 58829979639883)) (node (lf 7584211047) (lf 122607492333618) (lf 7584211047) (lf 7584211047)) (node (lf 3522875) (lf 945859281344233510) (lf 3522875) (lf 3522875)))) (node (node (node (lf 9740205143286557491204) (lf 3228021) (lf 14093533240) (lf 9740205143286557491204)) (node (lf 102816485367955) (lf 1117004867975086104) (lf 102816485367955) (lf 102816485367955)) (node (lf 134155184259268) (lf 1117004869988352054) (lf 134155184259268) (lf 134155184259268)) (node (lf 17181909238) (lf 76971719622664) (lf 17181909238) (lf 17181909238))) (node (node (lf 5570207763) (lf 900827139535339566) (lf 134153975529546) (lf 5570207763)) (node (lf 138001394393259) (lf 1008911876090232860) (lf 138001394393259) (lf 138001394393259)) (node (lf 794719) (lf 8265123239698251857992) (lf 794719) (lf 794719)) (node (lf 2056415) (lf 666609717644263436) (lf 2056415) (lf 2056415))) (node (node (lf 10738671764) (lf 1008885487810871312) (lf 10738671764) (lf 10738671764)) (node (lf 97926681079912863791333380) (lf 927843783054671916) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1621357445551800420) (lf 1004413776973873164) (lf 1621357445551800420) (lf 1621357445551800420)) (node (lf 3375389) (lf 1098955282677694476) (lf 3375389) (lf 3375389))) (node (node (lf 15100813457) (lf 918817891967795224) (lf 15100813457) (lf 15100813457)) (node (lf 8634058123378647646346) (lf 1117004869451481134) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 70926084186217) (lf 12818513976) (lf 70926084186217) (lf 70926084186217)) (node (lf 3162443) (lf 6936777505910978658346) (lf 3162443) (lf 3162443)))) (node (node (node (lf 7453250302387237781643) (lf 3506559) (lf 7748515319844572790844) (lf 7453250302387237781643)) (node (lf 64324987412501) (lf 98959536521244) (lf 64324987412501) (lf 64324987412501)) (node (lf 1108007568553951382) (lf 7527172404258653405242) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 9298289549712696230074) (lf 311304) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 83417800140907063963435012) (lf 918844288233209928) (lf 134156257230956) (lf 83417800140907063963435012)) (node (lf 68723570860077) (lf 1135019264605519900) (lf 68723570860077) (lf 68723570860077)) (node (lf 1153045214564941984) (lf 9298140910026889052236) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 17249050865) (lf 7231925394598193938444) (lf 17249050865) (lf 17249050865))) (node (node (lf 51131384569877) (lf 6862972500923845558288) (lf 51131384569877) (lf 51131384569877)) (node (lf 127008023060679) (lf 136352864206892) (lf 127008023060679) (lf 127008023060679)) (node (lf 15772246187) (lf 12819005460) (lf 15772246187) (lf 15772246187)) (node (lf 3326247) (lf 81370840236052) (lf 3326247) (lf 3326247))) (node (node (lf 90068884532266470469812234) (lf 1008889885857513496) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 130305886871749) (lf 8264961099116549947444) (lf 130305886871749) (lf 130305886871749)) (node (lf 16443662547) (lf 13154902084) (lf 16443662547) (lf 16443662547)) (node (lf 3293523) (lf 882798992432857130) (lf 3293523) (lf 3293523)))))))
set_option maxRecDepth 524288 in
private def p31695 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3f547de8fcb1f521a3400185f30fce184c39188628007002400182bc8fc304b40aa47778a560024001854b22421dd43bb87150e3220d43c187e10ac242dc2c783c48f3f400c3bfc52b0a9644843ba8715106a158a0f8c4ed0851001e0168f9b0f3e150489583e3080200a40f782930012001c00180011fa2436c83281f120691c9e393877ea25700a477f41f1854a15ac1e2912d03e13ba6054805722563ba2394c7290f0144c643d884ca2571504015802d0052092c0f7912b1eaa0a7c76d512fa24244b63bb886d0fc144ae0158edf9dbe3baa893c86b0fbd3b7e2a591210eea1c5441a8ede9dd3015c02a872d805e00ac125872d1dd13bfe2a081ef08ba3bfa891c29f0a7e07ba890c0070002152c0f950bb90d620d277fc5830532116408a89d513be163c2c989e513d21bfc360472b805e00ac798424b84961caa3d7c86b0f011e8601480a0833b1e840ce8055018200b477f87af200542de00380030ada07f23d7c541005202840f7840d04e63dac7d78fd3053e0a4c14c852b1faa3ea43d78fbca00700bc7e447b58e4e1ed27b3c7ad05811ff641a885b1ddd1c7e38f87fc9dff06743d08f671dfd1ebe34685f30f5e184a7b3c0290a8207bc1398055005600b47698ee5053e0a4c14c8ef31dc63b9c29685f30c2e1ebe00380050f5d3c162b18f018e3220da77fc02f00563ba2777c5630a1618423d7c85b10ba1c5438c879d0f5e095c17982c48f4306747e8479f805e430a395c02b1ddd094e38f87a0833b02a402b8055015603040ce872b0a96000400381f30eee1c643f0802f04a600a400480030142025c1f1807300ea3fec206900b057a400a129c54b0002001c0f987770e321e7c3ba87150f5a00a4396854103de09cc015802d1db63c3c14982991e02094c78f42bd8ad60f12129c007000a0a9415e82f304a53b7e29685628e5b0004003854b03e61dd438a8835005e00ac01680291e163b7c0f782730d0e1cb276fc5290ac53b663f188670ff51cae014824b012e01cc804424b805600bc0168029000e00140008f05224209cc76f829f1e2a3d9c15285f303e209543bb886d0f3d06760548057000e000c000819d0496152c0f987750eee1c5438c88350f061cac0fe472990d62102125c24b033a02a405580c10e511cb676c82931dfd1ca6017802b005a00a478280a1012e01d439491230e5a15b42b7912a8e5b00a404b807501420f8c0048007000600040fe87810f061e2438a87190e4621043bb87e703e60f1489685030b3a1a4485d840b21b11ca6014802f216d092e0ce80a9000e000c000824b03e61ddc38c878303fa15b4017872901520154014906503de09cc34347298a8214ec866424b800e000c000850903fa1ca43c1419d8152015c00380010496449c2a581f30eea1ddc38a8719106a1e0c416819d0e5714142b1419d815206740cb8191005600b400480070006080417e81830ebe1d94396872b0f6e1e3c16982210cd214ac2885127849602a40038001224e07cc3bb87190f0620b405480c1005e00ac0168029000e000c89782fd042a08042b78f050142025c03a912a9e0b3c14890512f815206740cb8191005600b40148009000e000c0c1875f0eca1cb439587b70f1e08842b6820105a619a42888529224607ba893c24b015202ac06080070006142489382fd042a08043c487230fce00bc015802d005242dc8968f059e0a0a4c76f512d8052002400180a1012e0f8c03a83c5225742ec20690dca24f092c0178029224e42da894c7230fcd449e0169123a06a42541478f9aa16f07bc2a090c28ec71ddc4368782849702a402b8197032200ac01680070002092c3b1854b03e61dd43bb87150e3220d485b82c92246060a3b1c0a90ec5448e3b2872b0f1e08842958562a16f1e7c3c18007000a000c12b850d04011d8e02a868720c91ca638c877703e20a948324687800e000415282c1059607c22a6c86b0ee90b2e3ba886b0f590a2e4338784849702a40cb8191005600b4003800300020c3c0c187650e561e3c110856d049607c43bb87190f060804165824d216e0004054800703e21ddc38c882d04e600a40049123000202a400381f10eea1c5442d88050f5a00ac187802d032e06440c187650e561e3c11087630e521e943af872d10f2015c02a819f033a140c2a6854f0d9e1a1c14582c30df6124a85bc0010152001c0f887750e2a20d4015830f005a065c0c881830eca1cac3c7822100ae42dc29591258a96158a85bc0010152001c0f887770e321f8406080ab04e600bc01580290012000c89080a1012e0f8c03a83c503de0dac85b51238a2214a40f7424b80560c3c01681970322060c3b2872b0f1e08842b687630e521e943af872d10f202a4003800300020aa4152824b048e0a2c10085310f021e0c38a871910b61ddc0f9854d0d0f18440cf819d0d0e1a0c367512183de150479c511f819e4476411911b90a61d1a2dcc133026e009a2dac5b90a2a16d288cc1350262009a094c12b0252009a88bc0a901990cfe194833e98ab445c62a82b71489445e15a82bb145144561f88ec0a22703a4888c60104d933de52f8d01090e33da826d11120ba0fd4826511187de0fa4829510f8a5a184213ad10f04ea405413e906884eb0a0c13a9038a21f406c8208279213144360a58a5ea21704b40ad435d86920d72884c1d50679) (ReplayFast.packedGroup 6 0x120223fc4eb08fd0ab619a82ac85630cd4158439386a60e4a1c7c353071d0e2e1a9838a871b0d4c1c643dd86aa0f721efc35507bd11ee275847a88fb13ac23e434786620d1a253c4e9094d128e27484a2894313a425044a589d2129227dc4e709f513e627384f889ff139c27f47e789d61f9a7b7c3351edd47a6410875b90d21d6a8f3c1691875479601a83608f5321a43d451e38c2e47861b091df8fb2218a8eec4d31881476e7e28fa5042e3b9a8ecc75710c5475e2d085a70a4d4756339866d04e102ee05d80b7004d0d861a48360a3a70cd4324812d056113f626a84fca3a347142f651cf82ce061a8e6c1c91052061c3b4c7cf0ed106160c38219030946d60ea91b4a39719cc17251c9810e45240c251c7840a0b9227bc4df09ed47162e485c70a4d3ab619a812d055939867568e6102fe06047274e619cea05ec7304ead9cda395c0be8eaca387279c51982fd1405470636986db0d6d46fe1a48035020a20bc1b051bd86ae0d4423251bba34e2b8c56a82f1152946e6275864f06fe12028dbca4514660bc450151b589be1bec2799139067d46ce47e82f311f146c61aa857f0a4d469e8d38b7305e62d928d7c0370ee946b627381db0e0213f2173c33305cd46ae0ed84fc8f171f043c551a984e2009c101817305d109560f38254a34f0bf41848c7aa34b19cc17351a38e060d1a8d0c5490092158c8cfc05f233b20f439bc81b0e6d44c60eb815c8f270cc40ec831d068d17d689887928a9f02a411442a98a9e17d4154851103ea1c9c41942e986660ba28cdc3330ce60ba28ccc57f00fa08428cbc53f052a07ba8cac52f0ac5464e2ea85d10a4d46460f2806703fd140638585009fd326cc573808716ed3db65778b7f011a333238ac2170e293d264e6808716293cee243848919d13cde4f3894f010e280a797cf2f0296051c76b4f2f9e22051476e43f187e23cbc79b83e71ec13cbe1f88f2f07ca3cea7a3c3a70a5e0d82797c3eb07e33d247a383f11e5d3a0e7418f6d028e3fa2601cc552322300c15c8c1ca323315450e518f807a04628c6c6db0da2197a8c5c6f10d2d4626097847ea1970fb41f490caa30f00cc1b15185834606b40ab5183866617f430082e4a303079403681fea2ff17fc23043638a660d8a38ac3f50a6615b41a481e500ce00cc38a47d990361f628bec1a3035a05728bdc53f0c751d5e40d8756a2f300e40f751778a6e1ac431d482f8fb61d663e087588cff146c28e867e8f0b0cc438781e1068d1de638784fe8e8f1c0c35e463f83a61bdc26f85c3065e02a4163881d104621ec429876b0f2621e43a3885122ea08a406580cd0bc617940fb854b008e019c015856d0a5607fc3c487851036219c390882f0ef2004428881f5024a18fc0d086cf02c2198c17451758b860cbc0548226909f178c4388873109d45ce2e1858d0bc545c637a833ca2df137c37b84f4a2db14c4346859ca2d717cc06e810504aa45a63ce874ea2cf0d4c27684eb0725458e3879162a2cb051c082479d90d61e728b1c4e703c214020afc15f218a14d487f415f8a6214cc863415b82b606940af516181e21122155c32d0555457e38c87d2a26f0ca489b515d805e0d7a8adc353009a02fc1c95159a17e0fd47a6515780ea0f6a8aac87b0f2506ee0d481bb01a9454e26f84f5030a454640f914f90e61d828a6c1d9229704bc0ae5145a2621fb2337c66f0cda149a050c5790bb1027604e80150141437686e90c5228a42ca86ed0dd07d20f9c7a950dda1ba0fd47a14ebd9d6a3b141f38ebca293065c065514782d212628a2c3ef07ce3cc2214c4ed017e10a28a1c6750886128a8a0ceb51d8a0fd472e513fa27e43141f98f52a27f0fc41fb8f30a27b3d3c87b83f5218144ee26f81d5226e13d489cc7cb104b209c412513783aa0d0289ac03700ae009a899c12d03b20572897c66b02da0b4a896c3330cf6171c376512b89d20ccc33e86eca24300fc1b750bb8c561aea41bc60b01e209b2398c511217616721bbc55100960dda38cc86d0e611b063e98719106e1b02330c6730dd9197633086d30cb9444e37f86b6a1b71a2c1fb859c86b70d241ad50bb908221ac41550b78d161862801c34906c53f2e2b682170b31166e346859a9f2b0d7c2ce8f778faa210e43388429dff1a3430c47819dfe1e0238ac1ff0f021c543e883629edf194c09c82b08fbf1f7c77fc86b0fa13ba629a803506c53b7e06f81068fcf194c09c847e8f4307240d084f30ed621ec40e475590961d523cfc03b06dd1dfe2bb8527004608423bbc67109451dd603980968b3f139c280459b8b3e14142cd472d8ad60fac2ce47238a5a1cc439b87190e46217441e86170d83142c2b1468785360a347bb419d8cf60b92072c1190042015c069809680af039c07281be8007030402a80570152000c0ce802d00521b042a087a1081a3e740f7906704e60a4c81b86871fa51b06017802d00523e3c862853b209e07bc139829320521a1c7e446bf8f3a21ac42d424ba1761dd20cec24b0e5a00ac0168edb08ba3b7c7aa4003833a02a402b8055015603040018ee88853175c21442bd89da175c21640098d7e1b443604007852e444a001c02d000e1e7c00482bd07c610047ca8003225e3daa15ec029013601cc03a8f6b1f2a15ac3bb8f6e801315040148eff03de0f8c200827305260a6414f877f0a56)) (q (ReplayFast.packedGroup 6 0x8ec18f8bb5183a19cc2e1922924261f2c25484af0fe630ec92a81771866129405783b7083d45ae55f86f724e6482c61681c905da4a2425484af187619c49468c1d168e021c8b5528da4e62afc1188319168e2ed4608928b810e49f2944cabf05da48645a352878df2495a942c70109ae47ea941c19724b945ae18f925d24aa45aa940c0590916033c93fd11d09ed49f605481f9019645d48aa8742a4f719ac1dc8498a4f344641595277815e108293ac4a909ae06240448c2ca4e72afc6248b47064e08ec118823d133a2ed462281c5010e02a42e186f124e316348a9526f89764862936c67d094d49ae0b18186a433072404391812432208c0cb911b019549a6320812708e5499e09682b0a41f17049075265815610841d085e4a4c70edc20b52618a2e09b292fc0a924bb0cfc90f80ca84cf19dc0b7826705d5496e2e19256a4b320dc1755257a45247fc2f152558796494e0bb84a4a4a31a64927c76910ed49360b6866b05a947ae0c491eb0195492e31186b6a4930d941d6524782da12620abc1a7036a055a922c12d0565490e1bd8526a38f471c27a5149a2920622920d21f067d48fe37a833ea47b06bc06a523b82d212d491cc665093148ce2e09233176948de1e584a4a46b1ac4234521983924862919cc3324630f2c21452278de2489c8c051f58cce21e42e181f9109a45543db91f5044d48be26984fea45b0f2c2f3c1770cfa12922f0c5e70d861782915c1c909e948a60e39224a4170bb40e484b909ea484c40f8c1d229e482a913c81f1046212c4289222a44b1be419f52238d321b242f1522183be167a90fc7490f951e3e19f82210f1e1f2290ec6fb067d486e2d686350d6d48668c09217a2a2062290ac8250f31484e37d833f242344e427a520f8156107a906d11b0199482e18c8b4718220234904c1670311481e03a809ea40b06248a884f4a407090462252018ce212928ffc7cd10ad47f638987d0a3f7077c27f51f983be13f28fbd1f109ed1d763ae87caa3eb065c16a51f389ea47c64128854a28f451c06651ef8fda1d0a8f6c189019e47ae88d8764a3c71c7c3eb51c9836a05728e3c6992343212c40f5187a30245ce88e80cca2e3076c2cf516b815630ca8b2c7d90edd457603b807d03e1447e0e9808b223e13d2416c1a11059454e06585e3228f1d2c42b513f8a6a478a89ec5cb0bd944ee1bc8480a21302ac06650db8de612ec27947bf8f7e20a2865c0f10c1609ba85dc6970a621a6231fc3330c7d039601b80e4a16f07148e44f95806e025a3d0c4df0f413d1e1a48f949ddf14b477742a983c60aa2440c3a1234121fe0f3916a90fb07248a947fd8a5a1ff243dc02d22c921e6378917290e714c485b48718a62436a436c329227521ae89f913c89fb139c27e4869866e471a433c3ef219521861fa918690b300bc7a3454f865e153a3bcc4e70ef1214e194917086c70d241b148278692457240dc4e1228d204637e90ba8d0f0a64343434186520d02113c32f044d07fe0f281fe8403079410041fd83ca07f21e4c34d079113d626f84f483eb078c0fa41f383c607ca114c32f04510f161a683c485a30cac1684225865e089212bc1e704ad1f3e1949108867b0ca419e433b86520cea1afc34906bd10e61a78438886b0d3c21a4437869e10da24cc4e10931107e272841e8ed71f3c3b540e38f9e038a3e6c7cf0f991efe3e787be8f371f3c3cd474b8f9e1d2a0d0c82703411d9e41387668fe7209c3f947c1904e20423a4c8270e911d76413875c80231f0400847418f821d0239cc7c10e711c8640d87209033206c40c480b9036202a39fc81b0e7d1ffe40d87fe90a3214c42847f190a61fc23cbc8530f2d1e3e429878e8bf321a42fc47a590d21e92401c8691005212e4398870901f21cc40747eb90e61faa3dcc8730f711e36439878c905721ec415472590f61c92406c87b1019200643d88008fdb21ec3f647b790f61eda3d3c87b0f4d20ce4258860902f212c40b4809909620223d8c84b0f61205643388148fc7219c3f1473d90ce1cf2403c86d100d1dce43587728e2721ac38947f790d61fda367c8810d9d20c643e86ce905b21fc367482b90f21b3a2fcc8590bf1144641685108ee720ac2884771906614423b7c8310a2106863b881a08edb1dbc0d0476b8ee606823a6c76d03411c963b581a081c71d3407140118e4a0042390c72100211c7638e80108e371c6c00847178e2e0042389c71300211d860e484df09ea207c439876102ce061c43886670d2e207443d87b704fe0b4a167c32b059d0b4e19582d285ab0cac16a449789c2125a238c4e308e111d6271847488e7138c239442189ca10821e1c34d07850f1e1a683c687830d341e0443b869e10ea279c4df09e513c626f84f0a3970ccc8e5477789d21dda280c4e70a01468e19891a2a357139c8d5518989d646228d2c333234946060e9916ea26f1bec89b51618ade46028abc35522ad44be30591609dd30d247744377865644ba1a5c34b06ed44861a891208f3f0d443cf514389d2450a0cec333033908be19b822e885b13b4216436f86a20dba24fc4e9093d0f861aa83e087b70d541ed43d986aa0f62213c4ed084d10962768424885713b421542af866a0aba159c33505650bae19982ea85cb0ccc17242e386660b8a224c35708910e461a98390890713ac241448189d6) (ReplayFast.packedGroup 6 0x163c2c58ba8962312dc25c84ab16214cc621e847aa65f4cbc25b84bb13bd4cbe53084b913d14cb64f38a7b062a280a995c1cd060e1bd415d833ca59b016496653298bae4c9e05f842aa5df049c977532585e207e4926532385264ada990c2d526420cfa90ec1d503f20bc4335816d243a0b54990c7b90f894c7e039931aa63b31241af531b8aee083a98cc1d52439491e3359246a62f0ad44d05315a5a605dc61982e8a5e719ac979531382ce19ac257925785aa495c0c4524386ca136433883cb168e486c24f8411035e110c2d29243084d4b660e286f101124b628a4c1c50e921d9c8a4530f81124c3a988c0ab261f0714986d2a32617447406552db8dee074c96d5309821a044c01352c9a592032a0a0c1d309be03343a1911b0e4a208c0a084f6a60f10f423f5305808e07d20a8c05902a14c0e07e81c3030d4c063328698a5ff495c0c35147a28e2c5425e8d00a28f12ec25b8afc90f302a48a38878883f107c3f8c7f110454bf61238376a5f7091c16952f98272120297bc4f323421a5a97ac0ab01522f8a8e3c6f3238d4bce0fc917524a60b52978c1f922e94bbe32082aaa5bf207427a52d387a205d425252cf82ba056c0898128a59717043a187490fda215496552a187964a8295fc6f1038a1634956c08722a520b6093864110594a8636886d5094a06bc0f852898cce1994645526ba49e062292dc4cd2459495e3b387bca4a71ee43ca525182ce199c92881888e9b1d6c3a652278b1a489a3b0c4bb0ec148de7808510a46710f43f3520b82d60b4a901c08f23fb1d043ed51dd83fe011c8b5c7210f1103e607c926a9893158c622cf010fa5310619992be987746842794c2d86124ba260ec75b0f8e0d025dac55507212d1e3389236957f0d94209423983c21c3c9174237846e2afc11c8bb5185a2d1c62480d3183a4ab46204c1d847207249698c1d048230ec6224c49968e2ed46168abf011a08dc11c916b1e3e0c2460e81dd0e0609046228c3b09fa310261dc23903924b3a608c1df25592ed611c8b47157e2ed4184823b18392ed655f8239046e4a1462081c922d62ed460e92130952304496f8009012a18d40f74c33841e082c2bf925298232afc11c8237250a31040e48bb5183a484c2578c3b0df6160c2d5923318892ed611d8238846f2afc6248237185a312411c916b168e0c542c990970ddf08fc2da4237846e2afc11c916b168e0c5484984bb1882077c8fd87790dde1c2c60e8c450b1a496c9444a1d8a7607ba11bcabf046e07248ee4237957e08dc95191dc846f08e4411882910a21f3491f8c1d046e2ed45a388792405267633988ed83ee0ba2475c23d0b6908e65a3899d22d62afc0e28087047231244758c450dfe23b460e83091e3e02742d58a1d2416310250ed2a1242523b6475823d188923ae11c8c49168e267455f8087038a45ac47688eb0bb6304460e824306121be49148f1f24ba1f2c04e8197014e029405587490ece0f8c92b92e9030630cc0678c41095200b4214870109fe101c20081db212e41f450e836301ee47f2608c231047231243818b47133a2afc04381c522d62ed4054927d019630443a1915522ea07dc8cd92ed83460d1a96ec4550eed08e65a3899d157e021c0e2916b25ba0c5460e8f1f013a4bb4622870d04722ed405480cb2236208c9518c4103c248ba976d16b168e267404383151e3e4b7460e926f0b1a310484b870f03c2103c27f52eb901e207a974c33f25cf0624972c7670f95495e4ce81c524ba484c05584af24ae30ca971c0ab01954b8626c841aa5bf45ac78f9213095205f4004841b08ba3e1296ec99d038a48fc3e587670e920c3495280cb22922ed405584bd096a30cc6169257a46230ea919d25724b648ca96dc5c10156454a96cc58b25554b5e3028654a5ab209427a52d389720c2490952d1823e047412a82530e394a760b3929c8beb17d42f152cf8dee12e427a882310a208dc5da8b470b86163c2f1529d86024a72966c12102a14b2e210839d0bc94b2688d876c8fdf203c3f7415389ee47a40a947df8fbe0d8295cc5c301521fd43f6874b0f36213495c52c78b8602a440e882322aa446c42892b9a2ea4ae406552c58da61b6c35e52958dea0c2c94a52c38c961bb2960c3b90b8a107a95fc67705ce4af630286eca577171411352b9842e178a95bc03d03dd4ad63e5882509ed4ace0198090a56319ec17452af887a128c36d847ea55b1c0427e52ab8152170c8a952a982ce0bcc0c4523f861a48fa953d1ef01954a9605480caa54712ec37984f4a54345ac25484af0d7a19c461d529f82ce4a7633382d4a53715dc10652998dea4a5e19f869910961f1294ac1d101164972949c1f905a94a461b283b4a51308cc5da527580b20332939c1d5242547de8fb85e2a3cf074c02c848b09ee47a40a8516ba512311411f899d046a2ed40548abf047a30740e39273168e021c8b58c410e020bb40658745229e13e426591e724e94a26939916b18822afc1769289133a08cc11d9285168e2ed460e8c2d0b1e4a362e19286a5132afc0e2927322d6310438082ed251a307491487cb0e921d9c9448c2d01124524947c4a909f14a26939916b18824956380920b89ae13e28b5cabf05da07248b58c45047a08fc11a8b47183a26745da80870df6497a8b5c6f7157e072493982ed241630b48b5899d0466))) (q (q (ReplayFast.packedGroup 6 0x7bc11e804125d135d629b8d79042635d4a2781ef008234d442c8d7a9ae714dc6c48d7d07da4f546bc82131aea513c0f78029008234d46b98d7b074e51462a5852f2639513e2bb85370dbe06cc14a863905ce16c411a820ca7ab35f46c4829b0ab935de24a93d68abb1ac43fb912707da0c942ae8d85092a0f1c9eb856f1aee0b5c6ba455d8d6214dc36f84eb036613a41ab912f08a217fc1758d7b1b0e15dc297803320060e8c29385b10fa6150c2ed8f010ab91cb61f68e2f09d613a4295872d1b0a11442ff8d7b089200cc80180170faa210c9ea8d79289714fca26472d8ad60d347178495078e1f94893871f0fa221049eb88611aee35ec29e944b1aea1cb410c8d790082513614d81ee8e5b14ac39686810d2235e416b82910649512e3008e2f0a561b5c37282170e5a1a043488d790522197c31d42978c0203a414b826ea7ab1a4410c93d48807100ca07544989ce13a420786af09b51c7638f871c8e371c6c3f193e2a88f0a341a35445839e510e0a7875b104213daa20c56b07d612541e053a58a264e92613cc29156a12bc613543f87d2400a9d9c217276550f627584e909da0f6c1ec80210a421122a1dc4e909da50e603e857f07c150de300826ea86b006c04b543389d250cc1dc8a6ca86713b453254318a7e45e2190c2d7064150be27584e9283150b627584e909da0e2c1c6851b00360f82a15c2d7063d50a6a0f86b6a84f0fcc80154258c721aea95dd1d90c3129be31c89e193c24aec53484bb14dd4aee25784b514e933e605792ba99e713ac2748cf3095a33e2a0fc03d224520be4178100a83b123ca04c8070fa5501e37b91811adb47c42f24d5ba83a356c6b694090a5e502c41e87d906b60f8ca07940708b635aa6add41d1ada1b5c3728d710cae507c6ad542389d613a42f785f11ace50860758448a83f09cc29782931aaa17cca058617282b20cc41d4d5ba81214bc11b940b107a1f641b094151ab60a0c6ab541d9ada353c01a94090a5e0d843e98f012815506e074918ea8330d5c89754178a764adaa0ac0351a9e504e29d941185324adaa07c4e909da50362ba83d8a81714bc6a8854b0ac650261d38d32a80f0f941f98d5ea5d316d42d8857508251a76379869ca50712f404481c50de20c3494192e8a80b19f40bb82e8a52f1bd43329296a1c70c6c8d249e193c2438c4f154038e0a197a330c6ff0cc145a606e85f304fe04148b48256a80331142b0523d834648f29ffc1df26910f1e03483ed078d4ff6286843a8fff1ffc3d153fb8e0a195c9fcc6e30bd94fde16b82109dbf0a1c0bd8edea7eb19c424f53f38aee16da9f8c5770b654fbe2ba83dca7db15fc1ef53eb8a96011c0f953e380d215ac9f143c58ad60f1277fc2871dfe05ec43187571dbd4fa62b6821723214f9e33986b8a7cb152c98247278e4e1dc23eec7dd086d4f8e1f783c4a7c30fd41af53df8c6e1ae2241c65309054f761da838aa7b748fc39287c2a7b3071c97453d781c217dc21d53d587ce15ac2ce53d3828e017a007c00f04ad4f462ba85b6a79f0bd459b4c8d991a324c2578ad6a79b20cc42253cb861a2d9a9e4c50b04a94f1e389874ea78b09a413580172787145c0f753c190b6184a9dfc145074e46fa9dec017004202629ddc0170042027a9dcc047028a016a77fc5f11dfd4ede239837108554ed628b85210b6d4ece2b68870878f12541e353b1866e0cc412153af80ba46742b053ada2be0d829d5c02f06c2457c02e53a98fa20d829d3c7d31e0246529d2c51b0b6d4e8e289851b0b654e8636c86e70c6619629cfc6d90dce19629cec5210c754e6e033808ea46f48dc2b153998ada1dca9cac56f0789317e52f939518bd4e5e2358cf6a72b0ae46545393876644829c8c0dd04fe4e3c8ec887aa71f14b413f93648fbb1c7c3ee538d8a5a158c41d88330c2212dc2588d24938b27144a7848713994e2e9728186a713052c02f538786022d629c2c0f10c1609c29c1c40d06dd4e063468ba8a6ff0ccc19b83311456281c0fc89f2a6fb0ccc19b936aa6f72dcc15c8b54a6f30ccc19b929aa6ef04148ec8616a6eb15048bc53738a7645e29b8c06701214dbe1d28360a6db2ac455782f515814dae039820aa6d31b64373865e97f705240824a1397f6284c15c8c14a6cf20cc30b53658be6185a9b1c5c30bc5214e1838852a6c30cac333882a8f4f0bd40938641048e0ad415588530f4e1f0a9afc6f924bb074492e4c07956630941808c06a57b182495e46998cce1a629aec6230c6a464a9adc6d309014b560ef85008d271a4c96a8874883f074c055841f09ed4d661d19194a6af011c017805f22be0d729aac1770cfa128a9a9c6fd0c56196a97bc6f325ed4d46383865a82a7073c02c8152816702c40598026a43f487c1a0534f82ce199c169534d83c21de29a5c6f3095a13d29a4c7070b3d4d1e37d9342a5c7074c971534586ca119a9a1c1d309ed4a7e18a81f9253d4d0625d8188a67f12f4928c30124a14c4e2438d20a42f4464013825b056144d603991349e7707240b484af242e13ca68dc1c92625336e5398f3b1a35219e4338cdaa67b122c4f3533b82fe060476e5339a66e2e742578a96a66f12b425d8a8e90cf122c43353358b1a1a72241c1390905438e25689e8a17319948e34cdb99b6121c5284867890a299a1f8c3f110ce42e41fa90e2a667) (ReplayFast.packedGroup 6 0xd2429581e50ada21843e887730a96368a287c8711c5e50ec2878db71b5a00cc6dc83f70a561a142a58d8c8a231a2c308450f90e238bc295943b03ca1444287850b0bde362464685450d12381c7028b9b106a158c1ca839d285a37ea344c5ef1b12142c295803307ea1a1471e85f71b9a0a5c16387148d0b0e8c9ac8c4506bd151672387a31c9514464388e2f0a561b7c36b86e50a221adc32b854519e62c145ce45458ada085c0f2852b0e3a382470683f70d1624d439845118ada07942958d411b121514702871d0a220d3c5cd942d106a0e542b145458ada085c033852b09ba00cc1fa8d370a8a151c2a58b9d1b460e8c1af8f470e2a1f443ed86890d0a0cac3d787410d9e07f49cd879b0a9d35062b681e50a5613a4276851d0a4217fc1f0801b22ce144469b854b0a92366269bc52b19e51446702871d1c0e37ec1a78511073a3c12679c3490ada079469b4c8d8ada07942958cf3069232345ce8e3f0be234de8b2886099e715b410b81e50a56381438e8e09069e0fdc34585f10e6132361a493b31eee21823d1c3f70a5638346de803307460d7c10b856d0fb63d1c3a087a326e121c622e8e3b287636d436f86d708ba116435b8453287638bc4388541256d21c62b6821703ca14ac36f81b304e60a6414982e9191a0d3c2f8861710b6217c3b9884310e22e72646c4e709d237c471f8dcb0d1a0b2464643db9c5e362c1ed852f0a5a465470543db9c5e09246c58d951c8250ec6dd8d371a8213a42768da707b215a428a83db1c1600cc9d4834f03ca1dcc2fb93231ba10f6e27484ed07b6006c1ec851b22ce38447178d371a821b7c36b84e709d61b9422e84591c9a1adc7248e450cae17c4236938d19e633d26d3cdaf07c638bc1248d8b1a6e443c1af8e0b232a34dc6d3883b106615046ca8e41007a17c40f782730c2d465622e8e4ca21f1f4c7808d371b4f35042b14d978be2185a6cacd371a82114ca1e8e0b07c614bc019931c9a83152c6d34d37872a50b4708839d1c892e6e2b687af0ee64fa42fb85f1058e370c14b8e0c8f47139c27484b5266e2e5a3bfd43b1b691dc607481188dd3504c6fc4431874e209a124c4311a8209246c186e90f4634dc2b58459086234fc1fa877f1c5e14ac04084e709d236543ea8843232a1672218c2491b061ba43d184590efe34dc2278e2f221e0d34034856b23fa381422d8e2f0e3a14ac36b84eb0dca13a470685f10cb22e545cd88db08621dc400880471b2d47f671787a30492360c3748d3707de15ac3bf852b0102139c27483a71e8e4656340841509b5443e2958d771bfa0fd41d38e17a74e209a6d7c02b1a9536162978e168f471ba41248d830f4634de3bf84591c5e4f547058d951b4e352c624c54b074e4e9a3d1c2491b06113c717852b04321e8c6bb8de905324adc2a08dfd1a8236141d38c488f47360c12484591b06092471786e90efe14ac1f78081089e139c2748e031c3e105470b803d22461f5c26d8e3b10661a042f8910e8eff116472146e99b06092422c8daf1c8638bc22c93d5089e1b7c0d986e50f4600f4a09853b282e448c99182731b2a183417387d10fae1f4c2a688331e021ba46f28dd31b52353415293e48dd338bc22c93d51c5e1ba43bf83a7232a142c30b477f9a7a084c69b46e99c5e1ba427586e509da15dc3bf82110a86155c00d8563072a0e323d1c459089e37f41a680691c0a14ec9918dc323fa365c69f81e701c21e8c02387209b5f09246c184591c5e390c6d793d58a5e14b4a0f8e0c9c8700cc0158d3e9b5f09246c18d7308b2113c72187d10f3a47f46d783e91c2936be1248d831c861f6c3a0845b1ae612a404086df037a1b5c27381ab03661b94a09941705ce19641a380d51b5e045479b8ba1234e2dcc4bb81cb242536be048937100ca01a46d792e98aee08428fece051b8603842fb941704e6375c12a82a51b2d390e22c8d951c05385e1af8d9b874638926cad43f1c29361670b8dfd1a820d3c42c455da3fa0d7a219c71308661dca124cd830aba38a41248e1507da38bc36b86e50cae389422984e71b2a12546cd8d8506ca386e68084af15f9366e1d48d469b2b139c27584e91a4a33f468a8365090a361627384e91af3338c67484af15dd35de2a58d9a9a2302ac0e9927f01991c762a58d96877f0d346bb80e10e3909262ae83bf1bfa38bc034834d1a7e00ac6cb8e070752383429684eb09d2078c2a580470ac620d441d854d0e2620cc9f2845f06ae44bc6c48dc30bde092430b43bf8dca157436b86571c5238bc1df8b058a5e142c2a58da90066509c3eb88330c221a2c3478da7282636521dfc3f3006614bc1a4808109d613a46bc8e1b284e1f448938d8508be0d5c8978dd303ce1dcc1df841319f90efe27384ed077e34442578b049b1313ac27494209b0b13ac274850d0bde0f1ca108e429af300cc29794270fae20cc6bc845e9afb03a41374d798a5e13ac27480eb089217bc28b86171aeb09cc95b4d738a764c8a5cec54b1b491cb62bb85b08abb38bca0f8d891afa0fb4034872d1b1635cc6ba8b9d08a235ec2978033284e1f443ed8741012206042ae8d78973b36246c2849509ce13a45478b9703024cdc6bc86b1173935d6319829b1af2060454a4d73a83e36246be872d1b160d347178d730fa235d414d8d8901021cb46c58e2f069a35d43588537064e)) (q (ReplayFast.packedGroup 6 0x4e5e25d8def22a206323b0c6f30ec14e366968a77090e347a9c1c23718d60adc53b536f80e2025a9acc58d19554d3e2c6858f199d4d0626886b6a66f121c66c533582ee0baa8afd15f00c548a60239228a63b152c9f5824b8496158298ac17706490b6616c826ea5f3122c67652cd802650d25aacb55056a2dca960ca031742121c5ca52a98e6e1e2291fc037247d4a8e038809e85bb0b7410852899692162c59d528181fa510a239c37308e549ee074826ca4cb136404e526187420e9c858525fa33a017291fc1190042025a914c02f00ba486e8af8826a4271f642184b67a4260c1c1778b66a4272d6417d8b74877f01a41df51fd85d205cc04f51f5805e0e9c02393eb0ed201728cad40106bd45de06e8d5e877f079c1df46858a5e1a128b2c52f277d44be0e592809e8f14cc7a351238a5a185a288c5310a213bfe2988efea17312b485c41538916054a887c6f126693dde0e493409dbf072c9664eb38cfa4c52726c2ff23e9392e0e8925e8ec30bec3b0487f84fe21fa6cac1d31b2935de2578d76973714dc5cd4e49806650fa330c3330cc139162a593589c8700c476f4e418066509a71fc0af2581385e0b6927a9c23136490d4e0b862a49ba704c1d3242507f610b81fc9bf704d41594df7861248a26fac301269d37c60e3923e9bdf07249514b4789a22d1a6f4c1db229521a633d886890c30d244304859869221623bcc1dd0ef11f3e37d87ce811f03d404747938e061e4a218c52f0861379e01d8401240d07f6033856d03f9378e29a936e9ba3194c97c47f189ea1fc42104dcf8dc61b7430691c49b7b013c1c64dbb8af20f826dcc553071d36de02681be9b6b36e46da8db70742430a6dacdb51d6936e66dc8db51d6536e66db90ae83e7152c0f94db7874e0e6c8694db59d860e6475c4dafa57a09ba44ec89d0a4d36ae0e381d1039a24e26d4c4c31b4f20543fd4da583aa07345394da397e202a44e64da18b8202ac3e587c90e921fcc42892650199366e2e785269b3313241e592a109fe068c0d384a50dba07c26cac0a926164602616c1c90df630b2436c6fb10d9364605585c10841127603d849d07bd363e03982109b1b1b5436e86b69b171bf432b4d898ce6096418d82e7035a0ab26c2c6330cb935de0b48d6e9ae307240c34d6f839206226b5c1c72551359e15c8a729abf17cc12a4d5b892a0fb457b4d53828e0d944ee4d5189d613a46a7c5ff089135060a481471a7534de300863a99e714dc2bb8b9a991b14dc8bb86b10a4216c2622c49527fa0f1a5fdc021002e025a5cec27303dd2e6e35885b0960b037c5fd49358892119238ec54b126a363c6c8871d04ee100a49ac71d04e615242a585431b2224d46d4860103721b946cc82b322ce007413649358e3a0a1420148718c560c9a3d1c7190ea11c76201854b1b22368c37286d70cbe06e427581ab09d203d40a4815911521c7406f80dd1b4244bc6c7471d837206ac07a81590a96368c6c881490dca1b5c32f84e714e613ac533848514a213a453685030a1613b48df871d06ca4e5ca1984ab1aee2e748ab84571aa236a401893768ed3153439746e9808e158c12581f28dbf01cc107459988da3452287c53900764e0a201c08f1b05092630b94150abd023e0478039049238bc36b84e7035606cc37284e9089e143c201853b08b2504c9b9840f28924c8c13984db013e4f5432c90e3068e1a0400d807323761ba46f88dab1bd217c430d834f03ca15bc42d87730a8615248b38de68a1f092404780390dbe06e436b84e7035613a428784db08b61ae414c809f0042057408c450f9c5e0924047850f07c6102c2cc8d9b0ed21dfe9d3835a8ed338bc27584ed0a8615249ee8e0e8b33102c701450f8a5614bc2968e0b08ae3932047c249011e353c71785991ade14ac2278d67069e35440f1854b08b635c4a1184591aba502c41a87730a1e15ac6a9943b1abd16666ad84591ab9143e0f2852b2731092636f86d70492360ca148d830492023c28785991ad635bc345941f1ae116660dc86e5056600f436b81ab22461dfc28b8769007a0a642cc477f807a1b5c0d59123256e0a643b4c3470ed2393472586911bf11da63b4868b0d1e1cc46fb47699c921a346fa873185320c9a287cd83007a1b5c37291230cb2143c6f181b90dca0acc6d28c6f054a373c38ac0e90526498499146898a96385a2ccc6df03660c9c192823b1f2a1dd4010854584da0baa287c6d70dca00f4891865909ce13a46978d2b095e2c7226ec2bb07b7053c3ae833c8493023c6c18249053e4dcc6ad845d1ab9092671494130dbe1b5c0d581b30dca1aec6b29373052637bc71d82e7068e19643478c9917520bc4661408f849250ec047940f07fe360c7218db509d213b42ba83e100ca503c1ff83e3080638bc7148e03282636146f787db0e82084c0c08090811f360c1ed824910e2380c124877f1c5e0f6c295803307ea0924438850f0a8a0e8c1af87d510861f6c3a087d10f5e0d2434484a90dae137437284e903ca019c10b856d08b64fa40478f4726e216643b9865706560b1c9448167060207142ee85df0a8e061c3b486ce8d131514227852b287617bc344803307ea0e8c1af87d10f5e387c2f885f708b6374c6de80e905264fa4163826e8a8b113c2a28e3d0be2116c7234689889e38142f8845b1c191516703943b1b6e) (q (ReplayFast.packedGroup 6 0x548ca949285047e547411d85830b76291465f8cbb039e5054a9b553f8a720ed2a9bc6f723ed54ce35a9532aa63075437d84f722724c62a8ed49b2a392b46a9b8ad105e22a42a8ed52925225472a92c1471ef1548e36a86e32a7508765f88ba1192207e410e551d8dc608cc11f94832a5216b4a92951d0476160c36a85bb0cbe546c43387c50f921e3442895230c7213cc17695312a7b280c2458b7eaa7718b432d553986120bcc5b1553786120bcc5b055258dc608cc11f952904765474a8b85830dba1b5426c86390d761964176951b0f962094a928bf11a5a4a3458a55338d5e54caa9acad1161a2a449928aa6aa6716b427955318ae2160c371828d0442189c04085272a56154c240552f8126025488c548da39652348d2552d9e9a05f47cb552b834a06d406a5529847e15c4a93c1eb0b65549637d84f6aa37545ca8d9525296a46ec98c92251a5954965628d6726320c249bdd37b1405548e69695218df2178aa8dc33b06821be4a8d551f86120bcc4f8551d8daa47e2a8dcb1906122e92a8cc35306a20eb2a8bd4db039a071c4f1551581e21192a89c66502d212d424b4ac5958a0ae44f35511839a071c4f347bf9bde1efc94e4d679ace319a626ca330572313247ec8fd1151543ea8782f5061a2b52a87cb1d05e63262637ca7b057231baa86c5371a6d51ce1f49056a3134624a39550b899e1ada902c1d3011212e4902550981123c7aa83c9b10626263a418c24710621ee46fa404b809607d2a82c4c72699540e26a86ba85f70be417d8ae4aa031d6441f54ffa8be219a0c6c0fd031953f60ed922ea9f707340e18958a9f3075427b54f7846e26bc15d894ea62f26bc98b8236a9670964a5982e6a1a7434c2cf54f5935e253c15c89a08fe31bcc3f854f3a9e60c1c1868956a9e7258c182899ea9e3134c20854ef899a24d2a76d0bf21e20f9c86b54eb890e2f9a075c0eb08bd432e865829708c153a61be8050a9cf0bec56554d7834a0aca75fcebf29ae4182925c6dd0daa492aa72c30d260123f647e82b911e530ee25d8c3aa9070d4ca4154e38aa60e4aa70c58b238d520e1aa948329bf02d42135427a84e32faa6ecebf21a20e8487754db83aa07240e789daa42f37ec90b54d99d7e42fc1d390eea9af05147cb54d59ba2219aa69c02104dd53462a9838aa99f006c009911900a153366608ae1060231e266dc9db0626291a433c86719b5517ea33945ea9970bbc182830715ad532652081c315bd52ae30094aaa5cb5324497433d8df233b20c6c305067a4b940c64b0b890a2c2aa64c923090a242aa63c1c9272d531625e84b519f5530e31a8d8ca983071c182833d25ca060a973c1c7060a4b9c19e54838a3e520a1eec57907b9239647d88b1060a2392a5fc60122f501c6038806f037d52f601d8096a97701341c7457b8af6083aa5cc079037d347e68f848519d9525e0949497004d52de14682eaa96b096487194b3835a0ac2a58c46108d217fc31d54af86ae0d4422f54ad8026006c04f54ab8c16119292cc3a71cbd4546266849e8f4312bc0b487a098674d5461992589eef12ec8a88f76a95315ec10654a78c4a3632a52c58d0b1e30ba167c1c902ce50843df82cea94700e43ba54a18dba1b5435c840f0d75527e31c86b8a93b4f741d54b4b856e2d2aa4dc11502b552660969130867b071c182833ca92f042c0aa54958a3a14842ec5493834a13faa48c2bb046d523ea478a7f05e62cd2a47c30505de2a0aa46c173041d522e36e86d52915053e37980fd0976053aa45c5ab2913136435b42658dba1b8c132947fa8fe0ac2a43c1ad0eed52163199350a907148c2ec548186ca11a2a3fc1ad05d551f622183cb093d51ee01b8118a73315c42d844f38dba1b5435d86b909b251e20a7c1c309e6208440f875b229e4e640a752ff9bea0c040b392fea8f315c42d94d9b8ba6366aa3bc26105cd51d6549830d174d47a68f4814ca8e7519c29354718032008c04f546f85722d5a1edc2bb07b551b61898a848ef3134c3bc43db839a0f6a940c121039e0adc94046278dba1b8c21f86270c190f6e07e830507b551ae12e82aea8d31b5437186210cb12d365b482b91699519e1ab835308f5182e1ab860b0a4d519636a86e30cbd235646a8526a8c72e842428b94a8c3182c232545f8b7212028c4c43f2311517621f847aa8b7076c280545983922562a2bc4d1094935be6b784f0a8ab43bc85f839921a138fe0fc808d1a351fbe70b87ef1c7d493e33281690d2e493c0c342d18cce0b4261dcc3b0d31514e83290550732413aa27c2d7041951260448a86a88740241d38ffaa87f03f41898def0976208440f875b229e05340ca8d708d3b30ec34e4471824e11c28e6d1cd09e945468a884f29adf45446b7543d9cba3d44a1ac3a71e6150ce36a86e30cb150b618c831d04dd50a60d184a2a5f34be46965427857231aaa11c4d309f1484612c90e2a413023425c92088e2f1c6438b520983920bf490447cf8df648443e754218dee13daa0ac48b19411d363a6814ea8170e7485853fd89122e529efc2bb05722cca826d04d1e2e3c2c1f38f0ca0eb1a4434690748d071a0c41553d582720aca9dfc48b2685433676790cd07364352869c1a509010e7e1cf90d285b303bc16c480f901e1f12980c16924d64c020c5c18b031e06329cdc6dd0daa4f7a9ccc195030d) (ReplayFast.packedGroup 6 0x314651c8c51056e305aa39cf0f28e6413aaa2c4132a8a106a999d333174a164c69855c18a4614642d755bf8c920ac2adec25b055956ee020854106dd56e62a58560ab6f07340e8894aab6b18b46c555b38ada167212ac54b054a158c41a854d0f3a07d40068254ab6307940338712ab5f1e8c02f55ad84e6558a901d203104d477e72491df22bd1a76379869ca5ef12ec0e492f6a273553489c8340ab5702a4964461f8c5e187c29355a9866e175437655a78b5617b2ad2c4fb03461144ad244cb8e02132c27c55a589461b4427c55a389a24b4a93bc17524ed568643b86948fab1f54260559f852a0b9aacec67526621292935d26b0d2d566e269959983be13ea1e9c6750a4e0f4c252559787961042acac1770cfa0b9aac9c1d9068d21de43b87cd067d063615d818cab2306a427f55838ba60e14215533186aa14dcac145fb8bfa17fc2fd81b708fd44ee36a86d3227549de0b8802687af10f493b933108fa1b6c32781ad0b72149c1eb84a6a2a30f3c8a855538e02554a936c17724d919d633a86790a4d563e2e581f0ab1b14d4720558b816a10aaac4c28d03dd561e01c8096ab0b15cc2ba849eab0715d4293456f8bd21bb2036c4e509c201b42b783c8ab0330442da557f8e3e478aabec285224555ee38084f8aaf31c142f655778e0e55422cdc2190b3555d6203957380ea026a1e1c4e509c20f0a8f1c5f109c2138c21a4da789c2138c2f891e31b4e10d28f1c4e109be55ca1b1c4e109c617c48f18362aae71a2c25f51e3a3c610d2247c4e309be051c24784372ae31fdc402456b80de01d40f843c189ca13842b583c0878701a41e14ed99db210daab7c17d098110de27084e301be10daab6c3c32ad7449c4095569881a02720b5c70b09f101ae3d7806b03fe05ac38955678bee0952ab2c3a90acd0176015805caac701042a081eea3571c1c8d5515d8b96457498d45978d1a14c42cb47cf83aa1f3aab0c4cb26994fb619a86490dd93ffe03e93ec9ff3076c27d4e879ff23ffc1d08e86a893022ca2446078c9e1202301c6070c061bb22fec5fd0bf61bb2aafc1c5062a021c0c4547d8cea51f2aaec67305d5556e0e892ad86160cfa6f0c1c52559377e6f08ddf037d13ce37d81d509e53b7e32286430a4d30760e882b9183a3b7aaacc64726a5363e2bb8d8eaaaf1c148eb86430c3a1962aaac5c10bc5487e0e8921eaaa7135427c55518c8e195a89dc379227606d4215521fa43e0332aa7c649248954ee12180bf0bae54ec2144151839605423aec75d0681553637b9342aa971bf435b40638c3a362a030c06300020182aa4c29b2861551e38384f8aa8b15d41f0554387165344aa0c5550dd92f4e2e085c317a554ee8cc822e9a9f11a46a78460871b01341c6553983a20cfaa9ac1d10df2368419f5241a482033aa99c5130a3616c2a94c38b072201340f853cf966a4f3c5a45523838a0c540439300a69315cc2d853218dba1b442f647b989aa4d323cac6390011063e17881f90df2170c0c782270322065c990418f8f2a45543dc87c305aa063c912410983b64d22081c109000a040a58dc2f51635548637b86f3198153ee82783a320c94ee601693b89dff00c477f47bb8ce61eeaa5fc1cb29f551ae14a94bea8370a4ca0d545d8c9a51aa9eac64927a949de325945c89fb076c27e45c58b8a49da6f1c02f1bc5547632993d488670d3c21952d182424b4263bcc772841546e08a8468aa2f339c67084af15d9536e8338f0f07ea413a8f4c1cf23d1481e1f98f0e9c37386c67e4405880a481a2bcc57907b12d765b58b5d1511532685f83f31e99527e1bc8dd0a91346642095483835a128aa21c4bf0fab20543ea542587ca3d0a8f0c535006a478430d4c658242048c63251f38dee47cc2f151ffa3fe0d025b7c25923952b465688b6ea78f47fc9124e5b9cb60e6473151ffa3fe54829cac06d272921ee03493c710f54e6e8fb8b70a64b077418e91a2a56b14e4a3c5257863a50928f8c02f227d24d62678934a2bf17c430c4d6f839235ba79fc6dd0daa1ae49cd8625238938fe8278e9d074e41926b5d4431d15108e7549095074e41f2050c423014133e6094815c86fb209c017915e843b0df467c821c96df2dbc56f4cf98dba1b5465bc639291132966528ad916d20bf46384cb5aa2e520a10ec6d50dc654ec10e4c778dee35b25b7cc7705fa2dba652cca506120bcc5ad4ca5950e0bc4565421da9360872647c11523092e5e0f480268f770c6c174421da56a1eec31c831b05da08cc11d837d0dba1b5435b84a9043a133c5cb4c878dee47c25cbd48306360bb45cb8b7319522f3c65b8ae31c7e31ea5cbccb518ee2b7c6528bcd16de05a4335808d03f2495a10ec6d50dba0df435b84a9046608fc11d84cf0dc6546c3e2878d0f961f043b387c324e61edca9a8c8f043a321c5c18b9716c219ac6b583ef1035321e2c78cfb190e4c945ee4c8f9a46323c5cf932517dd1eee1be8f3e8f2f1eec3cb8cf8a907536ca64500b9ea6425c109900a96bb0bcc1848b5ca56b1b549104c7385fa31ca8fbd53915260bc456951f18b1e47da79fc6dd0daa527a6b8c169095e35c21a0c6f9068117668f885e089e74ad489b444787363cfa1bed49b2a5216b4119823f0ae25474a9981e9290618e41b284f3075e0a642a993450bb2149c223842306fa009c0498412aa3b))))) (q (q (q (ReplayFast.packedGroup 6 0x641aa85af023246f48bd96010e0e227445c8925121e247447388e11f0e03f448b83b91f0516be455801f098e134c26a85250a32148c28f835511fe1e1447d85af11c65804383865b113a22e4487891d11c21924186891711de0ee415c903e8b5f1464291835106a60d541ab8925122a120c23e960111fa069482685010b5d23fe31988e391561e1400f84d309aa1464291835106a60d541ab8923090623f4b21904d219e16ba455c35106ae58a4b10401f8a32006400f88ab03de0d441ab829b2c6122ae00f84d309aa22ac84384d30212244a45bc1db11c522ae45b801f03b622ac48a830d11f6238e38783469157146429188aa9183148c1f18519115716dc44a48a786a20d5cae2489f8c1e197244dc329065e582c47145c586e6171244cc5c10b862464aff88e2912b0d441a98357113e225444c83ef11363cca44fc35306ae223c85a83e91eae11b47a0489b88da3cb244cc35106a60d541ab907e912b0fd41f38f44911f0d441a98357219211b4858488386a20d4c1d1940a803f0d4c1aa889511824b54a8c84d3098e007c44c8489111e227c44d888306e60ee40448f3c91332254a8c84d3003e131c96a88c1120622c44808885077202247a24895ac8e1c1ca8c84d509a6131cae0801f112a1224481890d121222c42c590b507722404aff922111be4b644424895914e223c455889f0b1642d41dc889b2bfe488444a92d91105007e012801f0046006447f848911313d161a9835506ae3cf42368f44ac8f0d441a988a909120eac4855643ac02590cb2095191215591641295e4ac87134cb008912ac835804870848b125d4386b0196011151433e1a9835708fa069428049218b162482856c90f06a20d5485650b586a60d541ab90b4916f134c26a88b7111e1224a8c88b0a16b438423690ce916f42d445b55c58c6658c285ac35106aa516cae25087a10e3c741f4907a91ab149428c85230a3e0c5446a50ada5aa5712470d5ff24422304470888725b224827c3c30d1f0d3e061a983571f013e1e3c288fa9f033e042368f86a0ff42d423690aca0f70d441a9835720fe11b483d4f2191421224a8c89049e3b0d4c1ab8f1d08da3c829c5d38b2a7158fe0448d94ac7b24841208886a11b0c3437d81c902d2473427a80f5103e46f4425860f2c6d421e1a9835506ae421c236908c91e70d4c1ab9601090623cab1dc6490cb558e60e38169030d58de33286f50d2d58d68b188faa7b3021c9ec56338c920aba724d1270fa23922b18c11508c95816b02954cac5f00443f483c8ac5b0d1c47e562b8d5e16da8d6d1ad235618ea7bbc6f31eed51561a8835328aa58aaae8c259055e0ab436d95d0ac575884a8c949b112e3afc14f865d121558a614d962785321192b12cc490861588e3249402ac43146400c81eea437486c02f45518db61b4432d404b8aa2012ab0fc6592c3b1b6c35c561b847623eab0cc5c3190d1fbe25587eeac2f02a4b0ac1d3019511be2378496ac27074c985d30b09e958462e191f2ac1f074c8f9492b89a63fe2460c35306aa57f245dc8bb12562302b06c4d90821246e243891b2c02245ab05c23111f524ae4958930ac1317048f984bb125712bc49556078b8254da45dc8bb096a12ec49348bb917a12b445d56059046446c97148fb86a20d4ca8c8db511f5580e1a98357025e11f2b00c64728cd1a66180869889fb1c0427e54af8c5652baaffc5d706a60d5405f842c87e30d441aa83f108322442afec5cb08490af605f82bcab7f0964adf51df8a6a477aafdc58b23e557e60b69238abef04bc0ac55f58d561a8c37655f38c6219728e3c1c9095e47321f0c4bb0392471a03dc07b07c157c62b885730dd9258e18489628c1b1b4430654cd8d4e1aac2344c978c924d4a58dc08d26012b4ea668b1b15a60c3464b4b1b85e62c6a9cec5152739289e1f390569437289c50d82b9056e306a1eac0b907a957be30e86290a4d57b638495cc9437286c15a8a42a7cf0adc5dd4c53826611fa600c70327cd289e6008a270576314aa00c54b280157aea0f865cab87570c7a842578be6095a8cac0330a5e152c8ca55e7abce435aaf4c29f05363e22af3c3e91e99003e164800f03fd0f561ea81f0a9c7172ca7155e5839212bc27a55e38b1e12e48f955e1901a065c24b42558be609e412a53a7874e4e9c21855df86f2562a7f6d0791fda3c62aeec67b05d54e260239388a05f0fd48179028a89351244b655db80fa15fc107502f87ee40bc81984591ee540be1fb902f089640ca817ce9700620fdc819902f08ae40e48188531028e4ddc1429014abb30f8cadd559383b604b40ae524183a20c2404392408e5308542ce872922c1532e0b3830103114c0625a9300a6db1c24ac9517fa2fe18ea17dd36d29960bec56455d7848e404a961c4eb2585575695e8270a84f02349ec53778be2037c9bb419182e2111425040cfa84e29da064c0c90322033aae9c32d02421daaae8c1ad05cd4d7e37a8169096a4f62975c0ab26bd126627a92eb093151de33b94768e8f19cc3a355cf8a5e0e9c9d554b98622489a2ecc5d923013fb610b8fec9fef42ac10b8ff680ef082c03b94b8ab9b192432f55cb891613da6b6c5c30dee35b4aa655c98dee4b1caa6528b838a4a2a44cc899004d571ea488a5eab8b570486e556781c2559aae1d0c307ea43ea1efc57507bd) (ReplayFast.packedGroup 6 0x2ee00c80ba91f753bc23448f98392473247bc6f3187523d628e94aa91e712d492748f1839250fa477c1e725a106360e6818c829f0c4c0a748e9817a53a20b6c16d25e502d605a81f091cf022c2c791528a4b1bdc292481b89521e522fac4af10350bbe2e186f70bea45d216ac4b526050b4e17788e683f70b4c0fd82d491cf0ad4aeb48e58e16508a471c2af055a1b4c154c1a5068d07ee0fd82a891c307648d148df8c56197246ac3650831234eaae831e91831bd4aad48bf8dfe569a45ec5c123fd22ee22484628d37074437c869a868307441a048b9836a08ba45bc2f52a7122c611f85b2915717040ea93c6915312d4b1b48a7897249ca450c2a51e0d2276378858d0d29226e26984629133174411744738db61b4c18b92ed05cd0dce1b987ed100210843658472912f11742299102912b18ac36d8d8a911f0b9c171857d0dbd222600c870523a1221e6758aeb096a337a417c035105d221601a80df105f20bc1b04883860e2bfa418c4bb10d91eae78f909302fa3e1238bc1c9038e07144d5433b9b560cea34dcda1068116be29a836080330064a2a452583a64aaa291c6dd0d75147e1d390008a331c1c32f4329865205a49ed446f8ce60c6c26c881087e31c241a381a50773192415943ad805e486a1abc6db0d750d560b484b30612509a1a9c71700bd0d460e683408557136423342978632468a120c70123f504660e995c88133074c8b9402589a6104a011c301239d007e17182e503461b441a34019804a0d4400c8357003e008cb0180988047007c011835100320d5c08c83b906a646ac45e845f08c2229c155860f01ea23a44988313052e24b41aa88bb124e19941d6876710ea58dc34d88fb0b06090404b83f0875b05a4b1c818711f60714120888886ab007c1a9835706aa463424f42978772007c08c835323560aac49888a711d2226c45e829709c61494012835506ae226437883ad24da127c47b826f0cc6474c478864110610eb61dc801f02320d4c8d582ab12621bc444c88bd114e23a4189835706a2117c307889b052e138c45d892702d219948c5887510de1f04237882a872f50b48d142ab803e52ba14bc119003e0d441aa83571172117c230860f01ea045447382ab123e07241a9862b124a12ec3798313249e247493688f5052e4bfc8e9824711dd0d4e08c82ab2a324b92155c357003e0d44230811508be149428c91ac8233007c012835100320d5c04cc45f08c20a7c08c401f875a0aaca8c801f0132121c24288968133007ca8c8099075a0aac45084891209007e00f8099075a546497283530a3e23ec1cb88a711d222f418288bd010251c426c84cd12624d7c493451f8046006428f439786a602641d6951925ca0aac00f8023003212141cb88fb0a3f090404b4397914e147a1a9c3ad0132546497282ab003e02042548353090a24244538397110a586c28fc4a90672239493943979b2a460446f88232bfe446c971890086a702641d6951925ca229c474892d003e0204254835309b2133445e8931124e1bc40b4852304760e5c97388fa86a702641d6951925ca229c47482ab003e008c00c835301360e5e11d9499110e23ea1a9c35306ae4154236905e8133007c1cb92d5004600642698098872f0eb415583530a3e0f8c2d784d52b821eac49989370b16223c441839721a91eae28f951909aa007c44a80810952242448688b10b161eacb1a48958b5e131c49447ab838e1be4a72451f8a3e16be269801f004600649ff80988a3f134c4894483861a4d7a1d6c35306ae11f40d294670da60d442cf83ad2c82580448542ab890622e428f891f03920aac47d801f01020d4c1aa89250b5e0304b1e87ab099a537c46989170b1a58223d5c91f124a1bcc45c81c909520d541ab890f09b6162c936925111e916be00f85238046006404b451fac6a0aae15589250907007c26c9470855722e449185230a3e146429282ab113a073400f808109520d441ab86f5061a06344738483123e18cc23280f5272d120e45c830d0dea148c28f85190a4a0aac44e81cd003e22e404080230032134c263890f0132247496a892126010aae49182ab123e526c47384a90b5e325c4778483060a22e22d7c91f11ce12a4292802506aa0d5c4928307090623bc8e9826f24da247484688b889070ad43e742ab8212248a00fc2ab003e0ee6b1083b91246121ca4d88a887733614b10435daae210e2155c8ab003e12a4292802506a60d541ab848328ce11f4b00960311e618f436986db0dc6046c0d681a5036a129cb16842d21c2246c494835d04da08dc17388f9048e0aac3d596430f82385a1aed4670db60d541ab835308fa06b42539601003e438449486e3036a10b448d96031156120c36981a52c5a13bc1a888bf2c860f8c1dc84db0c7211941498347207e0b9c8d9401f803e24bc1ae8519003216bc0f74887856a23c22d7c35106ae18ccb13435d803e22542d7891f110e41ec78e8033125e0d744538f2086bb41ec45e802506a623a445b835d027a03f48c78f80916f0e8c1cb908886bb124ca04835c910f007c443893111aa22f244ac887003e16bc460891e910f007c2d7891f09b2244444a86af0cba24ba2d7c01f2c0224ba00fc4d509a6007c45585af2c0622dc45c8925121e23ec18690ad2a12221a2d7c8ab003e131c26984d50a4a009428c85230a3e)) (q (ReplayFast.packedGroup 6 0x558c70681011a99056637281b90566100c13b808f1c5e035c71486d70356056432f8c55068e115c359946b1a72370c080cc4910b1035e04781011b06035c0a48e2481af360c25484eb09d206cc2348d4f002e035c29f944d0dca06e415981e707c638bc0d98dd71a261f6c3ac80351baa05fc083827304f6361c6df41b383ce0d94080813d037a06e436b84e709d606ac0d986e50cbe219c6ef410188da079c0dc81ab0202023c69f815506ca1b5c27384eb0dca197c4338d488203040401a84028203023c1ac84a908d21b940dc82b3080638bc29781e707c6400c3ed875908da04040be817f105e29bc06e810504ee34ea537cdc12a923552417c6e503720acc14a8d868203040408180d701ba037c1398d512222372a236c4030dae1b94236865f19f511b607a846d14de50bc71781e7072a0d946868dd71b7e14bc06e882f237e05f40bf827f1aae3754aa48de49a1b079c1b2839501ea11b4537942f005a38bc1f18d5d0e6a1ce43aa87db1a1a037413b81049abb00b4881805e99f703d42368a6f285e06ac0dc8155005a38bc0de84e709d606cc4338dcd1bbe037413b810522ca1d5c703886308a2391c2f9912294df06ac0dc815503ce0f8c36b84e709d61b9467d8e0506ca197c4338e3c88db03d436b86e508da197c6fe446d81ea06ac0dc8155085e37246cf8047005a0e5402f872f03c6037c1a7871303ce0d9470c849508da50ec1f18cfb1b5a019c5378d5c9bfb06ac0dc815509ce13ac4338e2488db079c1f186d709ce13ac3728cfb1bfa0d9432f886708d938660dc81ab01ea055427384e913c218ac5364a6f8a7e139c274803914de07ba622d1270fee311270ac6810c2135ee2f985351dd24d9c3eb4d359af600d40178d349af735ec0168d3e9c1f0a94ab34cfd837a06e40d581b319f9380e70383a91a7d1dfe297877e99cb33942578af09b9312a42314d878a7e18046b2c26d002e07ba689c52f006a400a686cd390862370a67fc4870916337267ecddf1a9205146c34cfb9c5e58946cf45e38b821bdc90791450bc51f7602283528caf02ac2e0927089bb073426e44edab8e32a2236ce19092a38f20f3c1e709da11b432b84af0dca13a49a98cfc8caf139c37293531a011666091944489db079c23686e526a62bf2236c1e709ce13a41de8d0319f612d457c43bd87762bfc2568af6877712bc25d8cfe8697148428b85b283cf435470a83e51c0638d486a8e1507da344c27584ed0a72079c6b28e0f0b66146ca56839283cf38d486a8e1507da0d34717871d0dae1b9427484ed1aca143c1ca8e25069638ec32b852d08da387c229942f1b0637240f385f3271e216c3b983bb077a3432236c4eb09d216621a5cd9f0806114470f849501be11b43ee834a8b3312542cc50d5a81e4352689d0e109da13a468983d91c29440e0238d9ea1c30fb46b28d17847e0272689ce351a2e0fb46b283e51c0600ec28d8521124a13ac274823f277a026c224801b1c3e459c7078d131c49345e71a85751c29344e27384eb09d212542368d17096e344a71ad0d51c6a0fac70a50d589d213b48ab8e3507ee3592867c4d90c564702239c6f323cd11c63208470855311cca5982b10da20aa22b7c5eb0add16a62d185a90a4d34262d285ad1dbd1f3e14d959e831b1bd425e8089031918c625b87ce8c4318c431085268c3329942438d08801f17cc298868d0ada186442d87af0f3a003a864c285028a4dda85ac7d70fa620cc7808eeea16305dc33e940505ce576c41b926ca15b089c36492929eef021c986484d896e49ca423c67126812106378858b26c51fd639d937089bb048c26e42d582d20b523a5c4d329011cfe0548f768bcb069c2cf459d83a602a437b84df0b861fd43f692b90f361d2c40e884d22ea08a406680cb2a9a13d49b185e5008e00ac1fb856d0a560ea42ce8841108e1ebc2a687370e7e4fa49f2805f26e2059cae9508d897258fa844d14f2abd1e5e0fc8797253d36de0278db6a10f12d4a91507f8dee48aa83dc08922914156043925ca09b1c0c92b503f88664ea2800c0bd004d225644a88109f0f0c249394f8389b20022494d2a112513e0621e9307099e521a24cc169039212627bbc1d3230d0006000800d02093d5e33886b89e8b0724af14f41898e13fc0d293068acf024c06a4565896e57ea281c5670a06159279fc2992ac53cf601693d28aa7154caa04019803257ba30fc0190c3d3cce00c959c87a700641e94675803219d21ebc01907ad3c8600c92769e3b0064aab4edf80323b7a70bc01924f133e600c8cf89b9f006479f4da1803254ba5cbc019172d366e00c94ce9877006490b4c2d8032525a5b7c0191b3524de00c8dce926700649ae40b3803202ca498c019261124be00c9134925b00648c949298032490a493c019259d249600c91d6924700648e24921803246a2337c0190cdd247e00c91188253006409445b9803216e2013c019004d149e00c8526853b191cafb829d0cb5247625d9406923712bc61649198c8e500a47bc1c911ed23d628b88f4922f07247bb48b78dea22da454c30d115124560e795ca8bf713ac2fd49138ce2542a488c1d52271243e3839422921b1beca7c490b8ce2515a484c12b226124160ea95b6920704c4ade4901881e0272031c64300c523fe37d952091fb0c6c5b745cf899a51f21eac5cf07a9) (ReplayFast.packedGroup 6 0x85c8334e299c5208641098fea9c53412410b8fe28a3f111c28f82171c5146a614690b4a327412478483f520790bee63e82fa95af0bc41858ad698fb0c2418a82fd18f945ee8bd8ca305fe31c28c3c6ff0d7145ee18582f1190945968b28a5086230c0c187831115c945de2d085a70cde396a8b3c6a50ae616da8b2cca10572316a616c1e91859455ea988a449cd305240a58e68a2a315d40f84eb79d120ac2747ceb71d1d451619194b7064d0b7603c82dca27308dc9f38a0ea26b06a40db815488fb110423e51318b1a42e2896c6531875448e0878026a1ab1b6c86a464b8dfe192c20151199ef6417c7879057188a418a881c6b10a6e438640085b085bf15f416f50d58b023a22866d2f914ed42d633e9334a1570a34175817302de2e5a821c537273a16c27c9c071013d3e462d685a51d11391e2e38e468277006c09d464b8aa60e44325892485bf0b7c1064f8d85d60c8a7c5c5ab01393dc60438abc9e731c24b1d408f811e0e4272dce8908050b6e36d82db056139663879170888f396472d83a7088d3cbe32495b49e5b4eeca3d4e599e5a3ce41d08e589e3b4b0c32785269e1b12ec55a4ecb984a294c15b8c5c9d770dfc2ab47698ed2017a73cc1cf1281006600c943284cf099c175867b0a4d37f66fe8e7902923b2a75bcf2f1c9e052472f43eb9e2e3c341f58f129d1f3cbc72a4e718aa60e3a737ce6f1f2239dc1cd8f929cdf39bc1d383991ce139be73783a11f193a26328864d0a4d3a1e33a8e6d9e421292723c61f286539168f489149c8715dc2934e3d86ca16d209dc0210275035e06b8c9c9c771a943568402877f011c1df4a47862a291a69ac1a7036a34d40aa4df99bf2378e0a58de288f308749cc404f809e11e271acae105fa31e25ddcbbb0572283a717c5f30c25041e95d81069c5343349308eb707323aea28fce871c52147c7444e2987320e6c7474e258b6e19b4293495b811a022c4ad4e1f810e2b6270ccf5b24b23cd212ac52d04a9383e40087590b6d3836174867b0f0134fe8e5819d1a7d381e29d872c9c0b57ac0ad4e03850608da6e5c14b2385258e4b18dca9bfb052c0a28fa29bf339b40a48eaa9bcb052c0a295e89bc705147c44ddf9d3654948214ddd9d1a05147b84c41988242826ebc62d1bab1bf435c478183d61e026dfcdd31b7e2b626e9c30b06122bc26e6c6531001258e18589629b97256418a89b09b9314dcb154bb59bc62ed43e94dc38d4e17f26e0d0b51bc536fe18a8ca29b6f011c2a593ae9b5f57446524dada806197429b8ede9b4b05a4332926a90e318cc4384d9f96aa08da43fc14910fd318e65782b918c5361e348868f21fd360e7bd845d20d13576139826c9aaf202424644eb89d609b2394c56d0e5121fe152887e9aab19d42524c4581be05f40188c450e9e041a6a8d46316fd353625d84ad15d1352e0b98d4982de009a6a3c65b0c8609b25dacf010a0511e623c8bb49a8313ec27c81a526b534fe0f585b69a7b02cc06a4d3b866a04b40df4d39864e0b9269ac10b022202ea154c259062e0aa2699c43d22a1344e21e84cd26a934364968cfd817608ba67dc2791c1d012602483a11891326e296912498930514016805e9883312462090a898ab1e743d64c49a1520ea47584c41aac609cc2a08c41107a20fc39b87b520923ac40a582c11f8a011c1528f3d204a4c8c7c54c41aac6412462090ab0a5a158c2a58fc4988309cca0f82951f1640940a48c410f661cdc758802d27123f12620c2c1054a3f12588c53523c929be33983190d75299e333830125ed28a65148b7d16ee162c5c04a29a69e332c2c98cee925f191c32f488198320c64606408f811e36da2a9c08f0aa515be047856e9003023caf84759811e57d203bc08f00ed1c7604795d48ddb023cad446e5811e36ba038c08f00e1180e04786028bfb023c2fe46d7811e550a35fc08f27d91986047866089d7023c95e44e7811e24ba23ac08f188111b6047912c80af023c02b40e5811e0392201c08f0dd906fe04781be877b1bfc31695b50db6191478e86b886c33b7c32d417996220ef206dc0db02f2041a0f3c52f06c106e606e8720835705a48e34159828e4dda06bcc9b090e28da047cddd0806023c37286d70cb206ac23681e7037205640a28a451406035c23a8df9051a0ac46e98a29054a367a23ac30913cd035e0f3808f0dca1b5c32c84e70356100c0ac8145148a369453986fb09d6299c0168e2f01ae06e429690c91102367c1598a29054e190423a880125bd05666cf8e2f011e3534296871d08061b9436b8659035611b40f581e702b2035c71481b903c60acc9bd84e91a721d64146834f0be234f4abe824910b6218c3b987570ad2161c7218d4b1a66176c20785b289d317cc15291770d7e55f20d5c46d03ce023c36b81ab0dca13a41a3823b062e08c411e82ed053219642018a6f1a8233f2537c94f141e29b45018a3302da29da236c08f02b21b5c3728659046d079e0dc81ab02b9023e71780d71c5211340ac8403011e29bc22b81e71bae34d469f8e05029211b458291032b5d29be6cf80d71c521134080803502b234ec6a38d491c8a5404582482f8e463cf23c0d4770a4d1b7e36f851522f11d6627584e91a7250646a3446d8746380a0f3c0d71c52115c70341bd8f020d820d9c021042105666ee8d9f08060a14717827302b2))) (q (q (ReplayFast.packedGroup 6 0x46aaa2ac3ef20ad513674e9445828e3deaa1fd2eb13f150ee35785b4a85f1c0435a84f8a85b07643868346885b4714922404f809e10b2909d4652af1172e2e5823f0ad63e528e4c273064d403e0d481b702b93ff60d391c89c330e040284207840e08ba67ace19084633d48078213074e3ff2807cf5b213e084c8074dbdaa3a0e2c6de85550565397e72f8f5b1e6a3bb4344c52f0d1147d69f591f50efa022c9094efb8bae3bea7f6c2af009e0ab27f2c2172009335666a8cf119d226e49888aee9df702fc1174e6ba562149a430c2731c523f947f68299051a39ac4308efaa7fb3cdc78f5365840a4ff29acc53b27e1405e8d181a30f753f7620185530ca927664ec8e4d13ad3c5e74482ae9cd700bc01a8e6a90c317cc29a9365227e218c1d287d91d4a218472a4efba02e3f7410b8efa9deb163453d4e299c523bd478b4ca7a6b2329aa13c67323f950960df8270a82b01cc04f4d579aae1f5a30dc0750821185630d85070c291e8e3d18102a81f16343789086a247045c89140e581a20392953cd9101564a9a2bdc22b0af54f9e5b780b4a75f11741da4a17890a122c50b51d18b8654da077c0ef05d13aae9aa88372b293a3652b8cba99eb397c75582131d19292667a8a489a934744827442596de1092172c2e505ce080c6a4539ba7ce31ec1808cc299eb0e5467a4f978a423e5a33fc67f072132f665e939b275d502e496822ea7fb02ec44c485f9522059c5b04815902a217a9fcd4e30bd9220e4418c17156a0c346174883910632ac1898ada91070c1444153ed89a6106a9f3d50f15c519fe33f8552a7b71a9c34f8e5aa7370fcca124e479c8e10521e6c37b079a149a24dc469093611928fbcf21094d099e0b782668277027c09d8f92a1ab1b8c86a41bf81da06fa71ad1f71c6a4e6a97fd2ff0b694f6675d866ea7a71c1cae653d196fe4ff450153cf8a6e200434f85b08937126c22452a18e064a829e5d4950bf94ebe79883ed21652f6e5ed848717b94ea6031892d24f14e5e188938f862a0c2460f4a49949233229c5c0e92a294d7e3579042a6bb0cd43248800a6b712e4578534f8dfa0d82935d26b16d14d0637e86ba9cb70cd472d4f99a1263d3c0bd8f989f433d640bd8fa0843b08743ac5335851a0ab298dd46111f533d65248cf514b54c363168008a4f31bf493c4f978a2e16c2622cf971e9a435c8768c4521c94c265b7842aa5ff14dc35388010b654b7e7448e169953341c654830d15f94a2610e8e3aa4cf0964172521794fe2d241808b349b830e9c6e04bb587462ed2274c28509d135ee13f8d7a8b33121c2cc50558612415224cc4af0931003e13e800e8653071c19450dba94a4a222b3c567291d0c4618892668acf0c0c90b4479847e11e206dc03101b50eee25c83ba816302c42b348f58a4223d233bc67725bd34ce0e490da8cf319e46994a6f8e0629ba108c28d05ae145c28a94d3042120b6271882ca5ef0d34b1752f3838a4e2a901c02f24050ca6270832880d7079403552ed86124f62973d2bd16e545668ac90f0944f289c83352e5899a106a51dc167260528ae5158a3b060e0c3455d47ffa7ae1ffcab350d9894e112c2524cbda1b23d3c1f490c0947f28dc07e8ad8947730641898ade94572c5c65e83051885281e74482b28fdf28fc5158a41140e1fbc51d4d678576294262dcca1056a316a5ffcd67197528965ff8a19056a28925ffc2b905762ffa50fca13056a0aec50f4c5798ae293415c8c9c837f03bc0df52df84c20b922a2c02102e6151282cc3ef20b14b6612f82e2a5ab53248764cb1948212246584cf5891233d2662c5b908fd295ea0a8a448d271bcc3494a49949212142458a569493331452452c3940652445b949258b4e1bfc492866f25853c7678e8402a5732d2495c8b3696cf2d9c9e75267a4ce51b45ba48f7860223da968cedf26a549e676f83610d3e100a938c68d1d8d498693889f293f749844fd927913fd4b3e12c948ca57b2a541868ba8a5770bcc9e552b9861a29fa950c67108054a7e2798ba0a4f327ec2448b908d7b1b7435e52778dea2ea2938ca05061a2752935cb81061a2a1a933c307060a2a5a4fdd261090a122c4fd4111a6421ae2085c1110216009a930c9f516f6121c5bc5259a296354292bd48b117d34ee69d82d91d59234e4698326a4a354f45d0524b96d254c45bd46218b8e172431094329113530c92589228c534fec31488889c8f17b489e8dba9a9b0ffc9e84ce58bda172472348878a5e36da0efc8871a9a339206ac1df01a9493e79084a0a48706b403f891ea4570c44558830b1581488617e8ab0a4370bc41848acca42f0bc41848aaea40f169c2d085eb1dbe0d8434f856e89d70ba40b784eb05c947fe12c9266a3d312cc2578cc8a3cf0ecca6a4da19b4254aa8f2d15d2636475e00d839288fb193c2ab4133826611f275dc64f1d7547469039062a39f18acaa551cd884608546b551b3a3660c9a375c6d90dd617b28e3c54b04964f928dfd1bf1f5d471636993f8a37f00bc6db4f8d851a3e328dec2911a6d46ce1478f8c9deb3bd410a8f08a19300b486451ad84e60c7a829c36519ed3fc601d8365013d3fae1c08026998b121c6624c7d8afa083256bcc7d15ae2b2417f8ae49def3fac10c82151ded3a1674282171cad3fae78f82171fe13f968298f0b042e3f927f1cfe71e1e) (ReplayFast.packedGroup 6 0xe2e38585a10b4e0d849038dc92b210b7e025870b018e24bc11f849d0af20ed406b87850bd214ec04e93b5274a16dc2ba935d017a0e2c6da89591b7e3c7c110c95b1fd106260c48b4d13b506261848a46818f15e424e823f047a14ec1da80c7031216dc11085730aee02745f1832705be1e4609a93348313031c1da85790bd214ec025823d093a1c2c11f85a1013a062416fcc5f22ca2d9ca1e4221818e0ed42bc85e90a7608f424e823f274a4ed42db8575044202f41c58db516fe26e41259165199a022cae8917b013a374a110c3b5047a1274a8e9074818f0ed42bc85e90a7608d4025823d0b061274385823f0b56168c8648c0329ea4dec8b28a2520ea0a346da808721520c8c11083330f221d9c3a4915905be42d40635159a6f6289485494f5010e08843c887490ece0ccc78e867d018f4a3c06350c99d120acc0d2922ea0eb4dec8b28a252152108a793c52d2191062672d8e890d46524c15940c7838a062c0c4819702d2031c0a28a6c9a933c6c7738f270d12395a672c395264244f437586d71b6915e62bc804b189f1c2c6724bb591720ee25b3d4f501164dea51ec08715f921866528dd28af32d9c025823d189e127438585ed227a471451e886b21ba131c2bc449d9c7e2ed41f18861047e41d4a398d490aea12741da823d046a14ecaed85b70d6a256c8cd8ca51e1143468bd8b6916b60bd45c043d587aa475a5dad0750bb62ed283ac23f013a012c3858861081e13e268bcdbf24d521865b38c4f10c1256e4ad944890c308fc2ed88611769313e68b8b6780964fb4025823f2b0e01d4a784937851a24da50fc0a920a9035e472804b8096588c83a823d246a035c1da94d914250bee17d8b669427284c50f8a37056e313a83ccf651e0f3da477882551e0d387e70f89a4a0eb361402540bd83e2109405e83909eb32814a378b74995701640e99173122931866558c61057229825b5c9d505722a025a7cb6b05722d3a79ad07520f21a3c8394d7b9946294c15c8c5c9acf1bd4ad04b4d861627a24accb4d13e91b0e1098d6a8c431884abc4609950e0c045ad456ba0fa422c1f39096884335ec74b424b9942359c11b41318de6330a04dd4f32a0e2562025c0d7076a012ca6c8b7e809708f4361853b0bd617a492b83b501ae08fc025809b02620cd4a6c8ccd299226e40458f351eb2579c70785751d1104c6a7a916518be022ca1e409b876a495c361823d0a7617ac2f480d70b56168c8ac951d1d12396c15782b30c124c8ca35813111f5012e1da92570d8608f411a85e901ae08fc2ed80810072473404d856b084245941518dbd21a243bc85f8fcd0a92012c297824a884310846da51cd8d864dcc1da9257047a14ec06b85a322b254744818e89055e0a549e15159a9b245927f2d141286a570a562c087144b2b1457146c38d86289272fd1cd201536ee92184150bda44f4972801b1b75289651283b501ae397c8ac8ccc9cbf0ed45128b7f046a035c1f18e5f082a576c7f290f0944b4fe4361c0d729b110861b88dbd29ea2ffc512874322361fb4411934726861b0c97a8421195d4fe692b83b501ae08f48b2951d0072471415782b31c2e465c0988075278653b466653c3a8364c6a9abc5db07c62ed292bc5db1c7e41948278faf1d3a14bca008858a4874c846da913d1ce12ed671f8bb4a46b035c83052139ac23f728f2c2af055a3a240da8575248546a60da9242a32b2b5c6f550a9862a0c2466142df8bd60b7c2a991e4841b16842f4820d23ca15543304f8d846e29cc15d8cba9d6319cc18f4cb1a3520c9a5f1c32321560c9a5dad065209e3ebc8ca8f0e949b2a14044896a94933c6c7f78217210528f62768c5f03d60abc12e89228b8f08d499086eb0bda154c2e3857b2952005400d802100f24fe43c082e72a3a4f0c1364a2583a64a949718be2944742a48418eb10d123f1250bc1c5129517ee0e981c91271151625a8d2481af17ec38285451b5a1974a0183b526ba168c2ba8647149208f406b8a170cba51cc31994308bf708fc1da823d0bf608d47c645fb8a8a0ed411e8e8d0bd617a42c1823f1c7e14ec51194130bf618ee35a92348bf70bb4482886719e2289414d85fb0c7528962348465095210f494b8ce29447151411f83b5047a494411a8e3f1d1a241451185ab199a33a489b89b917ae1f2c04587492549288e1da823d24a238fc74685db144633c41858bb5283e377a511ca4d14a60c2c4268e9b207a4d5c7d54545847e08d411e8545076a3e3432e94032c46191c06b8a178c66285a06bc0d71962122c2428a3c942f287c5128a170916121415a8a229f1b219c74692512a3a2ffca7a91650df6122c50780a920aa4cf26e9cf1b1e4e3b9c0808e568a8b484c2a28a27876a38fc11f8ccd10c3536c51380392ae5151690983b524a208f4746823f0bb61514a0f8861046e0c0c5da923f1ba5218671f85db0532495c6df8bb48a8b4c841da88672a3a494411e8e8d07c638fc11a823f10c208dc181946d0a8a374e97083268a8b45e436f95870a2e151418f4861a6420f8c71f823f03d2495c6e9946d053621849b787751f19218620a95db10c1495e31c9256a8db3a6c81e8fab1bbe4d5a8cfd19f0ac12ed68259047207a2ed474d54678c4618d42934c5384e24e146295463a0ce518683183f71e1d289e513904ea737543c9cd545788b6)) (q (ReplayFast.packedGroup 6 0xd5cac282b11b721ff2405cd5b26f651cc5c347fda0823c3c82b906318b6417a3d9cc7316b90ac68d482b089232a145488a931222254a12fc577291a4a6a0d9c1b30805096e24d853b0b6615d49d185b50cde4fc415082730d020d2c1ca83b504be0cc419c8703202e468c826809d1002068c0d3844b00fe096c32a846b0f6612447bd90691d3a41947d78047105d12463fe861510c6202c24881498292052c73947fda132372c76347b3a1223afc8e1425b84e60a8c12d8b9700861ecc15f8f7b20be41a47f38e9d20ca3c3c016834f01be56c43fe47b38f661ed439b88650c2a43cc7638f3d1f3d097e24d853b27e251e49d182a1076637340f482432a3a33f49de825f2376410478f8ea921222d9c8864e6ba0be41a482b904f23be3c3a6e6cd49048524d629c84590af1126ea0b849a8bf7073c2fd449b846e14ec0f780170696126c1368274893714ec2da81ef002e4fc4ab1834b0936466c1378f6f055e24d41ab449b866a14ec2da85b303de005cab1834b299a373424d4c058ace30149108b369677021c59d4e5f8116255a725ccfd04850f7e36983de9a4b2c542598d249c8f1eec1384dd38206476430a48e9826a23a21bdce890a4e2dbc1bd85569b77074ca2c44ab897212ac5874db997fe317c5128b6709723d3a6add1a9055909a60df826894475314511447b86fe11ea6a4d15b045d349e2a983b29a1b309c25584b91571109e0f884270ba60e42681c0b919cb2dbc0f848618e0219bca8147ab90c21eaa66ac1a709f5316e0c08d5a980f4e2c98d404d9e420132592cd010916297a526c55525ad0e661cc8e9481d7117c07584489447340c2598d26917f283ca758bf090c305fc0c08eda81d703ac23447a38f46017a3bbc6c923e509ee13d8f85213209fc80d45458a8a34ba38ec4d308d109f6383836084f709ec7b98287207109ee13d827d1f3d1c36a6c870d07460ea475a470da1860e9476146e7980e1b9ca738af08dcf0c4c17c8c848daf327c677830d15d91b0e678831315dd1186003883708c1192e53d84bb13cd02e605c90008b9743f486383a71d8d148e36a852288fb1b542ab43578da60d5a1c2c38508f9171e1ef847e8b7301fc2dc457d86920d3c85e45798cde1aea253c6dd27b110b612f8d0c882b0cbcad543df8db61b8c3738f1c85c3154c29342df8cf6499a106c2fd062a32120d9c57d05c206cc38e404d8cea129a025c04d1c0a012a088c6ff0221013620a85c7041a1ad42d585a722ce012c2d08a47047a10b41ca86ff1b6a17a45118f1d1fba192c36b860300360134ac783df26aa1ddc647831e841b0b7c02584150b8e169c2d08a47047a10b437f85cb1c7e36d421185e90e1a21842bc8235041a1b0ca1e4861822a18e415084670d7603c48ea470d9b6a16842d585a70dfe1c3433886730cde35241c2940d19790b7e2e384150d46012c2d3842d072a36d42f482df256e07bc89a80130c951c368078f1c8b8f105421686ff0b8e547467245c7917e171c430823d085a172c025823f02b650f414c93170af2022c38648bf885a10542e583950dfe22fc6da841b227a36e42688b248b8f21842168395082a1bfc2e58db50bda44f46e785c71b7a397c2bc4a23866644d414c831e90c338fc216c3b5144608f452684150d02172c025823f0442218421685a70b421ac4523849d18b60a6466a442d809610b411f841510c2288c1da8221047a29342e5849d03d60a6ca088c5b0d023352430c5cb149a08f451183b5047e088420a86ff009621842d385a1148e127411a8dbb1e3e3294339948d052a1aea6ddcc5b0d021abc6e98ca5291a4c8c66acf311eaa478476d4861882a012c43092450db6461ca0f815a90c3172c11f8a23076a088411e8a4d082a012c24e8cd510c135265c38c73a43631cc56d4cd58ce6461ca0f91850f9d288e20a85cb14452c9600d8e46949b10542e5804b027a08fc2ed8a2319aa3c547858e551dca14bc0178a3d808e152c8cf4a238b564b8220ac4150096258e0ad8689a936505a20ac689082a172c025823f12c608f45c38fe529360c9c52692bd0845258e34484150b96012c11f823d147a288ca1e84230116258a51ec5cb047e1c34a1e4689882a08fc11e8689046a0ed4110926b164a25b45b492771c951a2611e86890b96012c11f8a23147a022c654c08d12c128f6a4d8dd3144f4e5c9154689847a012c3448a23a9360c9a344c23f0b96105411e86890e1b28f44de46899952352230dc1d31eed105630d85cb00964c848e28415248a1a2438682352bb6288c72f949b0af1288e398918522891c36375870c8d13012c8e292450b96105499083e30c3608f41da8b7f093a08d4aed8115230a45141748a2715ae288c74282171fea3fbc3448fa4944f0ba456b8dd28e1b0e543868dba8c37186c5134cd5876a088230dd3570b97172c0259373022a3fa22e5c23f013a172c30d95868b9708fc04e804b1fd2103c11e823f235e4c8401b808126de172c1da945b20ea0ba47358cd52376108a83ac4d923653fa60ad804a9cd74c8445f91871b9e50c26e4cb4d046d367e054929498cf19bc35c4b4d99760ad46334a479d1249122bcc23d1b3d127662d823688eb34d4117438b88ea39aa16fd49b0095035e07486e4818f576c936404b8af2031c06b804b07160b7c24e83270536197224ed1630095) (q (ReplayFast.packedGroup 6 0x2a5c379891510521f34411911b0916073c09e895300b2445c1188141150a31d45b58153916e0bb42758aca82831bcc239814102a5187e54a861f12322a3230fc2051522121c30f823d202d187e30f8a7f0576462230fc2051522121c0cd8a970de6073c27b88290f9a08fc4a9819b152e081454881cf027a08f4542861f16d50b4e41181992419066e46f8a94820f17cc06e8106828306640ca819b028108168b18a8522760b4c3078a950e0e07341028a7d0c6618aca118a7f152e2b2c54488530f8a1f24425885110822a4c0b584a9098e58dc547461f8dea0cfc45b82ed09d7574454142d38cba2a52102ca950e0e08c474a8a8d0a3219749e9918d0c8619143198a81150a073419b8a7f10e2187c3158a9705a61e9c1028a8285a729fc54091a901de13ac1698a82a27704f415d8b6b152a29fc32487072c660a5432c4e959d2a2a522f2c379227617942155117a22e29f21b9c0ab22120dcc3a1519fa33e4d8a8d4d4651529434e1bc90d2a34f526c53f51a184762a128cfc52b039e137c19780a90a9e45d4b0a80cd008e152c2b6802b00ce01642b188350a9a1c4c0359305024a1daa8c4c23d1509434e36a86e321a5461e4a984b70de6074c27a882310a221041188a7ca2f71994379809526da254c17681d30d2e46849a55177841e234a058d24901623faa8b9c2af0c02149a0ffc56d03fd1576019855d25652ff615c82bb17f91af636a86bca2b70edc9074f41898e10f47a084ff0db650a2682c9b9010e2bba05cc1af0171329e65385931a0942767e291f52105039604a80e48c1b1b4c3064fa18a724e4a33bce350cee581c5684f899f124cec7d04f899f123c8c0be909ca2b31bdc5d251479b1615446848dd4a27b170c9e351358b6615d49f3510d881a102c00450cf89b605e48494c9d993a330c18a8ae29aab2bbc6508ce3090633c2692cc9f15da33842418cee9a0b163c6604c75952254c454243d786d20f5a602d29f16e52d669998d070b1a3412567d47516e112ae2558d248cef19dc5ac8acf05e22b725acc2fd061231d22b3c90b2a66355217bc56705ee2d6460250c9a70e2dd2842c54b03e9408692f8562a01f1b5436e86b89e1b154c1c84e9b808e3a6a614cc291e193ff682290211f86429c12a90a49a7718b42d686089a1b101ca5081f099bf41f484a8ea92c4a3ef2652cc9f2a62339a5b6cceb2a62328a5afce511ca6095473349099f76421480c8255207919de5b68a8b05e62d7a304c66f26811816575953115b1139e75692450da6181469d8346812b526404a41d7833a19da04acd0d076a08ec66f815b022618240eb815d012a403c7fe890909ce343438690c9194a509c68b50c999be1824686870d0476056c08a94310cba12748204acb86222b2a7b9cc29150e3c361828b68825318ac7c14095812602540944c2986060c3c56c4c2798523dcc6134c29985e3c34614460984761822635c2b518d518260ad8115063e0ccc66f81d701a224248be84e70c12234a854c02f275941d631193089feb097c3964acb9fea4ae2304d27b0a2e4c8a106c609041a2bc417f8aca8c1318245c05053899a0f4420c501789e62a12805c285046d401e867935296b32d6417c8a84a003187c22f4f7f845e3beca684e798db61b449e742f785ee3012723d0711efe05f478a4d0d99be00ec2a0949b03dd337e0eb952b02b9327695e830b06122c72613cac10972310a23ecd0d08fa309a1aacaeb193a0d5466f4c378b6a4e8c2bc46778cee149a520c5b506964fc472349ab8b863d12341c17d098912ce193831f09b219ccaa5447d88fa12cc61b44ab89de12ac70d45dd8bba1a0a482c9051cf103ce4828a41039626aa05cc1b501e602e250bc1c3142d29064828e7914813bde77b900a801f424c87c90f72066003c8034cc580421104662435b8a5e0d6a7fad38f24553fbe9d1834b28f2195471d4fe986f2109273cc1d31cf10b8640082e09fcb13642344fa5966229f459188f716553e660438b1c9f17180c7ee4dab8ca21bb24edcdab13b53dde26692d28963451c7bb8d0688fb343455d43bb8da611f20bcc3bb02f22be458b84b116193dde8a38b1d097234ba7b9c4b7097a2aea799c6f70b31373676f865e94470cd46e646578de2195a2e9c3df23110eee1dd8a22801f0854007447b8c9e11ea1c2c5d307093a56383892e9d0b0cc49504c018dea4ab2103c0b7040d1b1e18c8c0083f71b1c0fd4e6ba4b24942124c52d049139160e291ea9b9b1bfc8bb4dcb891639126d2c4b51b4920b6196882c9b7314dc7994d2ba0a6219a65ec31b259d31ce11f8f8a98b70ed41b2825a9777084c9b84b5da53629bc3964ac98bce19c496992e884d709ac58a8b1d095a2c3a45cd0a91449097612e8e89056624b445c493597762f3a2dcc1ad036a16e2488c523273120be158818102fe3b5a216c2610859202e0438aba85ef0c3c2b382f715911ff645c82b28a8b2d2453f84bb168509ae2a284bb095e34aa077c26d01de09aa3d5c53b1ac9126e3d58f9885633de4822817d1e11096e24d949b04b64e8c2da82b10e0624d41da42b18936096c04e853b26464fc469f95270aea07a413993a30b6a21841588d5b10161ff42278cbd18be31cc82047fd813a1a0422f8e6b095228945ff94f5019e469c90c42b1a74616d4430857504b602749f8845908a6) (ReplayFast.packedGroup 6 0x1792007c26b001d04d609a82ac8a174adc28b93732ac6507c01b808101ea2fec7ca809d259a463c03a865d0a16158c26684d90e1a0ed411b85b905da33c457794c719d116e62dc913324f609d22dcc65d1aa9158eab184108a17134c6f494fd01d61b4473641b1836237fc28593b10182350c6ce80472b9e38aa0d8d41f273e142ca0f86e106661b640d883310a824ec422c941123f61aec22984a3273609ac6f9450b8dd6141e11f95690095120679a904b208a1a2c82444678dd64ec21c1c3a90a16141c2b142e18cd209449054007800e351a138c70303b904ee02b923d014102c674d8faa814302c439180a110220d5c02b823f252254fc9d1834b186e16cc9f88861151e1c0c2ba92b124020ecc1ca83932a5646ec159801d04e22a42058c7230142148c1ab8057047e577c7c092912a7e50349f883b506d216e466280b3090201fc7f540a180ae1c8c11f86a50d5a06ec948953f07660d2c17080a108ee504c23140a180ae08cca9581bb11be1ab43528723047e14eca0980b1115e15d41d78467140e154c0508f8a8163504c29d920101620ab455f8fee81630a34a0c956308cd015e9b98057282602c41da8365277608fc1b492a30a720cd45208d9d072a37146ed8e2b04aa38da058c057076a0d949dd8723047e0d2c1b492a3115e480494488bb08c611dc1d940578e46015c948896880af1b44119931f01a6468c39184912aa6034440883570a764dcc0f48057054206fc058813b0b4a024c9249345172e0e0c305413ba6e607a429d8583012a08fc9d1834b0b662a3c8fe8575284a37ec7438393196a479c33b84ab212502c6058951d08c647f49c240578a76034c8d187230922554c068881106ae0e549918057055e472c09d80b11f022a4e8dd8a9189563ff209dc0d3012a4a4409d4969847e54fc61b48118aa22042147c28f12d12a3e11f9134917b0c2458188bd16251c8e391845907691c8e26c86b50d561a8c3918a8daac60ed2391c53b047e4fc49d1865d03ba03041ca827303d21c8c8dd8e0d23fa48f2391d041212205247549099212a1c8c0304a8b8b8e06dc78e41dd83ba0d1a544c49b02812a1ea329278915f15d4457440188025662542cd4b23352a0e83394551e1d2a064a9820304b21b8c36e947e94ff149c496820694fb12a427a49d58ae638924b4c0950ee1254e0108015040633f2486c17b028122be29c83ff0b650e961d29388915b19246c540e581ca48fa429c96712760adc4b448419202103c35a86ee8fc305f408147a78d6a100620485b4851710043cf409180ce0a2c39e884327d2024418095b28c8708dc5e782bb141d190690a91748bdb1bfc2f640f3819658540794631a8be33147f5461f8da6587215ecf7f05791796a058242836b154435b404f836a013a2e6cd2f257e2c52275c30506060502255c4ab1c35124636c86e10d7511ce7c4814085eb197411b42dba1a61792166c8671262055a14ec48b1219066e28c95f31dbd054e2e69398828305044ea815b028227540a98a91152a515c32e415383362a340a98a95040b4ebc32e4153950e12140a9419b82822754097809512a6526c53f8a950c8e37a48a69353260e2a445428311267238220a9c14113aa13bc0a98a93033608f463a949b1595066e0a98a9309de08f45428c7509e60bb454a83bd192e29fc15a8a8082a72a540a089d5012a254c0e9942110521f342ed84ef02a62a040cd8a8509220ad48d3419b8282275404a895303a6508440e87b710521f340a98a81065a455437b84df23524db4176819b0f260c6453f8a8325fa2a3c742863d0c8e2a34093823114fa170c8ba80a910560b34392419b8282275404a895303a6508440e88290f9a054c540832d1042200c54b82050c7a191c546847124d210bc1b8829d1506199c0cd429d8282275404a918715121fb44a9829d0cca2a3c93683b70796483c545429d8dee137c8d4882b0b86170453e93271515081654b814113aa1c24198809512a6074ca10881d10521f340a98a811042200c8d484030cc6066c8958a8f267245ec3078550833705044ea8095152e461c544870926da0764196880d0dee137c5418325053a2a34320926910560dc42e185c114fa2a2c15e83b707962a3c99c95f882a71bdc0a089d5235204b48e98649192e054c0ec936d0e121afc16d8325051e1f820a9c14113aa02544a98a852a722a140a089d5012a254c54b8acb116e47fc5414141840a2a440e7819b152e1bcc30f8a9308e6254c0a082f5284218c441482310f9a2a140a9953885eb2a540a082051522066c24395ed0cba2a34542863324662b2c99c927282832a541028a9102822a1c0cd813d0c862a145b5886d09e60bd42754643952a08145488709125e2a3424382310c63081454881cf0c3e2a4c23989532842208c428911b103a4554414819b152e1bcc45788ad14fa170c8cf8d6c89d72a140cd8a97040a2a4454486311b0a2b2a239c61f1526066c54b82051522073c2398a890aca170c1198a7c88e705049488a8685eb121c2549339151a10f433c836508f640020a0c14105ea29fa0a0c141040a2a440cd8a970de6245441487cd2656468217ac2051522066c54b86f30c3e2a4c48a88290f9a11cc54282f506a111ce11d814085eb0814548819b152e122c09e8a8518ea2dac17682f509d505061028a910336)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x9a20d9c15d036519fe0ae867e9ad305747ee41bf82ba06fa6b0c15d21c135660ae8e78843b057410e4d5582ba4f2a6a6c15d2205350e0ae92fe924b05744924d3b82ba38ea693c15d251133960ae8f1c811f05740474cc582ba3e4a641c15d1ce131d60ae8e0e8aa705742a9456f82ba15ba400c15d10011d660ae87588dcb0574372407182ba01c2301c15d0c0517f60ae85fc88070574201491b82d2246a1cfc3a9073d2ff6983843d29052eae5bf8aef190633b44dc928b17ad2c965be808715d92ace0e5927494b302541214a2195ae050495d90c88293052475f4a15839e070c57c49a784622eaa45ec08725c50b460fb82d08fc307140e38a39012a269a3d1c6250c6e149a3aeca15056a2882370cbfd18a11b660ed89268cef191c9834491964a33321e6c3cd19c90cd610c916c81af057436986db0dc60ba406b433380f20272198c8bd0ced06ee15d8b68836f3dcc59c8c1506122aca0d8cc752022084c7b441a994b229744ef8945281e29820a8c1cb0eba05420aeccc5008215040f78ddb036233149d081a9036e0574add86e106661b6419a833126f606ec2878cb7064646520ddc3330662124419181b1198a56ec37086d9196e158c0dd93b0892306c466281a9036e057419a93a106624decadd83331bd62b5c31c84d909211c6e577933d1629167e0a287e088cf0d34034871a836306dc0d48467036205542cf833506624da49be8ddb26f62ffc3d18467036236746a18e311c5635fc6d8802d028a14ac10a937f0cd254c23d1c331066a167c5ff8d2708ce06c41ca8cc51b3a0ccc2068c5f1a8635fc6d88047005a05149bf87a32a3e229a693c46704e64dd4662446788ce3582664c56312d1119e0dd8467198a14e419a83311bb601040f793692936276ea7a8ac526f5098613094bf13b5167e36c81a90b3d331e6018095262d3316715804b2762350c0608d9d0a9637fc297802f008e0e9c81040ff81ba03fa63fc04718fe32f61d48f3c80bb011c1d4805d18ff467464d4c75842a086477c4c73807250522cbc6130a1a165a5e8cbd1214d318e85291070d1a441261bcf3102f641f25e8c17f02f63d8a5bbc051172d2dae7ff959523312b2601c8404957f00e404f4a9789b21d1a3cbc9f51412292c52989dd0f2e28b203bc2130281013eaed807718fa52a4027840293f7494432389fa952b170c114427f9a764c320accf5102b20fdc22b90f482b33d441fb90fd02b23e6c22c90f482b33b0c0ac83f721ea112c8744159a1de05648178eff152a42520acc531005609fc0ac4a95851a558a549c299231d26ce35889b28e471abc39143a5805e0e9215ec0bf0579139e0ec84e69523005c662404f8dc6013a3a3c3190e8d05be0b792d8920b13bc4824a178392285a103c5d1040d01e611f807881cb06c407241d583aa13bc65a80951b7502f65b780bc866f0cdc9d44a8b89a22b220c4c18924c122f629b93da905f0edc91d457b832e481223fc6eb1671104e3788cf085bb2fecaa24261838607140e3894084bf021c3c7407980f2566cac080798a7615dc39682dd0466097c545929b04c2149c23c93592bb602d465e820f263e15ec2c184d9228e54ac1388095196a01e448583e306ae104c5488d2b237211fc746925108a620bc1588aef267a22f4820482f812a20ba548c095196a41845ff80cf2c0e2a3e6318a6485bb15dc16e8a8b04664a6ca2790e31c0d2a2e1198577041e005450e4a419b1e5222417c49b14490ac641782b11e2605ec7be49b3a6f2370c300822b04bd15ee2bd85370e5a4de46e1857727b633cc1198ff5041e0a54010826c8af714dc2bd8479002a07ba475c8eb047608f404e8ccb13661e146648231044229046ca8bd0949b07e417e8d1a948312a45208ae709521e1466484bb23d2333c6638703234619c40d192dd0d75290624d8ae691d708ec4758b7713660bb42c18319044231fc118823d17a2332c292816d1992558466349c58b5a19bc78e49698a723532317c62f0cb922ee67486fb194121860e9927f01e51bae4c88087156519de29b85b087a7450c1e94669875244948ce93888cc3198425e84b715d519869ad8cea8ac716ac2b185b9ab76012a2b1c04b0887169c2d0844308ba116496894132ac60a4c37f86bb0ce619c411e816b072a16ac54944438ac6526c2dc85a70b56112c2f495530b4208fc9688c730dfe110c2938ebb06d2112caa992d1293619a471086611a5519a629386390cd2506415086a51a4d19a629386711a4d1986aa992d10c72526c96089c5011619843388e5b24260eca330d41908920a8401086a525be0ecc2558d691f15110e37f85ab047e180c21f84431c424b044e28d2b0956022c6b445b98ac618e4a4d8c7308c61ad411e82a10d461ad4aa985a1047e169c96886ff0bd22a2c72d83b3149a15bc3308e2123764b044e28d2b011635622b1c5a706d207ba209d43900e6104a285cf0f02fa3dea1c6cefb071a3dfa171d6251f7d003ea0f865d001e012c2858299283e0a4c0078f9500ea00dc9b794a305c602742b1841118b602741f1870d19be320c5bf82fd15dd158e28582990526003c01b936f29460b8c04e84d9013a0f8c38683b500df083466f400f8a160a64a0f82931f2a01d4037803729464b3404e95690a821164229910d249e1974007809d2946458c47284f90c1a) (ReplayFast.packedGroup 6 0x6ec4fa4289853611ca131c3d70f85065614383b50d661ac435091cf05220654359828708c1065631a82870d521a8414882890d66432c18c8195012a47ec43381ef002635fc6da824b20c1065619d83630d621acc148860121960b5c13183190d521a84328828905b20bb430783cf048a07bc991804b002600546a7910b1afe0f4c2f2819509f20b3219dc2890c020a4435986b10a7e45e45b781ef2646558c00a80171a9e50dc2f392e507b90a2630086a90d42374432983630c6a2dbc6418013289506560ca851f0dd6092c14487a50f8e0cec51f8e1f1dad06560a092c3046e514c4fa819516d11386285906288db36ac53f43cf85221aa4350860109c20c645fd826d08da090c6d583cf0a7a29fca5e43cf89c20c64300829117f609b423682d704861aa43508dab013a1acc31a9467126629fc1b185811f2a194c1e78d4e88db138435491c506c611b42e4946689c318041488bfb04dd137e88e954c899702a4430448f997629142438cb280db01b42ee441580da1052226c06d0e9910de03695d287e701b49b043e780da4b221ecc06d0ed9068603681a087af01b439243c380da1daa1e0c06d0d9d0e8e036882a86c71aa4350840286c3189431b8b6e836b1bf40da4333802e1b9210bc67907bd079e10b9024832741540cb92ec820f2e044bc8059140901f62ba9575080e22c2036c06d1c4500060008f3c80db38b4199806d028e3512036c33300da00d427184df0746507403e406d9c020ccc0368107072a079a083c06d020e115c713853d09ca143c14581931c66384c76c94408327064c036435b8a6e1a9c2d285530a4d0cd67a086d30669041e08383339b02507c03641079c5a0d6c70e810706b2358c27084df0a5e0d841998e2702fa1f547204361889a01b21adcd63020e00cc21b871f0fae38b403e8e22820f041c7118d45075238b219ac6d117f90b6e0458140850f0a6cab14107820e358c03684e109be38046c082871c4e05f416d8aeb2b4a2ba216dcd631c4e05f403684e509c20cd416d95a516010b6e6b18e2702fa01b427084e305b65694583433582fa01b429e84e509c2138c26f8b03161a2c241bc83d683cf079c6a2428788ae01b20f3c48f0327114470e410780da1174700407d8746079a036c10700fa358c71c81931c0200ec20582871c3a478c3fd87e3282a36cc0368de71c250a1e0838193089638020c9c10700fa358c0c98e331c7235140178531050e400c3e8912707822b24709428780720f9c2028e12820f389c0c98e331c723514716868b1c46138c26f83a9091a2024403883b10ba3bba03ece39032638cc1b08e1d06b6389c34583f31c0216bc34583f31c0256b41438e130d160fdc26f8683102e21149d98db300fa15fc40c886302fa00c42988873020e14346e3833527ee37b21adce39032638cc71183631c020fd41ad8e2c86c70d842258e1c86c3138c26f83611c020d8c70983c31c4e0ff471191e30ff2201cadd839509190f0e1fb8da686c713949f1957f0fc90d8601983f506c50a1e03484e509c20fb4ab686cc832738e40c983611c02358c0198e2d050e388a1b0c3c306ca388c0c98d630a720f0c71c83611c2601a41ca84e509c2138c26f848d100a201c893885d00da0f246d985050a1a38549f943618326358c29c83c309c2138c26f8575115e25a411f86ff06c20ecc28384cb07b20de468a45079742340404589cc86b7138c26f83a3091a50241ad43c387861b040c985071c710a1e27184df050d1b3627084df07da55ba283cd631c26380429a850687871b040c98e391ac6384c1e18e2709831024add43c389c2137c1f684c107851b063608e010d8b332445746c19c5a1b043eb88591a891b0627184df1012388c1d1848c87e7138426f958d07e6510a260c7e50e3e205c8f184c11c3a05f42d7c4531b01141e1f48e4907850f9629a85af0d8244fa199cd631c4e0fcc70042878746355c2d741938a0e064c20385750a7616ca0c9ce390326141c362833300ae384c1438e0080af015c2874287832636cc03687e5102e1c7c4198e390a0e1b1434091e31c3a0f947138841089e37b46c082870c290f9627084df07ca12fa362c4e109be16d41f18407081e10346d98e131c02389c03687e5224e205c3e884bf1dd21a3c6c094131bd90cce28381931c72138426f819f06661b14340809d12020f8c6d98e271c2601b4ab584be8d8b16d41f18db31c2601b489387d11dd2003c6c04333aad238020cfc4070139064e98f80790102160c36684e509c2064c0cf86c51be60ccc20384291bd626fc8a98d0a9be708d498f4deb9b1e01e448085e69a1300cc29993e087830f9c1e04c2b9a1256d22c9d0db168a30ac2c98c469bd33a242b74ddba642444a6e2d329048536960e28da48c5310bca89406380c618a26e1c1cb010e059c17e80c9028a060a6ddc1f7043536c62c6830b278d3676378933e94770be451d4c218b1a47ca5bcc6392ac51ade35b800889d339447338e4f1cc6394c2748e54958b2b14a7a49b59e223b747ad8f5f1dda13a478149919eca0ea47ae44dd9b3a090a0cac0fd067a0f6c26e819516f226d404394c08dd71bac4c846b79d621ada4c8c991182a308c9758c209b3b1754117496b8282071c0e2896a938b03f47c2415d82ba2712027c15d009d2a1e0ae8a869aff0574786426982ba)) (q (ReplayFast.packedGroup 6 0x56c899941f0e2a428c80f909f04aa3f0234dc1d92296526c34d46a199e233a45778e0b19d91a6e3c2936d2266354404a89b9046216cca1688e1175642c40ef8cf119d2489c67645b3a9364db447085b28d07354408a95f68b671b0c11b45a7aac6114422b82870c6618e414a82730b4e423c82090932036526c7de8a7b13ce0a9425a87fe8b4f18cc31c949b2659098e1318df08b430ea463f44d78752326a26ac65d1c05130675f81492899111e35885ad1b8a468c0d3907486ab398403140d786aa087406b84d90d6a1abc22384c10cba459411e8785046223ac57789b917ae33a48468cec898311643864447843a1ad426c835512021abc34095bb0e1a088478f8f551e623b6c2e491e085b7022416d43339df652ea06bc6a301ae169c2d08de881af136410e833301ae14ec9ac81e928f2090c4818cfc81af136406b821d0d6a1abc260835518b656ec471941b02921c34528433389b21ad435584472346068c29d935903de51e4471919b0665111e06b8355043a1ad435784c118b6092c26c84ed29ee240426a8243258654740459359071a111a26acc5b2b75130635788ac81af1224260853b0d6a238426c821d27e2035c523857108ea090a06bc4d90a761ad4470821d0d564fc42d982431002226475681af01ae055a137c02112a609ba260c5e914450876357865d09aa087439186ab100202541aa86b504e201e435784c10ca6219c84890f3050646ec47e8236843b14ec11f83550d6a09c42d984d7043a3a24260c2330981087620487230d6a09c404a8355043a1c3412544c1812a32d411f84a90b06033c5ff961112690d5626c84c10d060d5411089011e1d0d5634186af0cba418426086b5012a09c426a84cf117649442488e8d0e360d5418488a68d071abc32e85630d6a1c8c12d467980c6397c0a0467583aa1c5c56f44c1872a130471f4637a0c241941d48e9c809f1c0c18c804e8bef21b44f945dd8b6a19246a188ac8b930a0c1408f9e80fb00e403e42f185e233020d4c1a913ed0cd62638334825f04bc95745af8dfa244a2caca7719da01644e845018ac616ca246cd590d4e17f41ad446b926a4dec51280cf13562ffa200c553076109f664e92e682a754fc1d983b502a6158c8b18401076654fc1da815302d6102428081a70bd21c2c63a85550db602740d184590bb613bc1ca93f312d2563c22591452ac6383422b827314423e1484c908f06ba09f4848435d806200b472b427d9f0a037c2f8827d08d60e4c021835d0ea23c0438c85031e7a3aba1aecf8501be04145828dde84fb0d742464153a2c61004121827d02a6495495a427d8802458c121859504fa1e9c27c87011c79165671e87010d5e13e213ec40118b61c1c13e95770aa2154c2bb8d48880308fc6088401076916062da943b0d6a096a02bc23f00ae16d22a4d0d5055d14f629886150c2e1a2c2f890e68a3f1a2c849450d854a051406e850c8a272fec3ba8cfc8a1b0414285c74f0a0f15343ce93c92609139619293150cfa4b4c61944e3828e27a21e0c79b07811226289851b148d08262b193f282e72884565817328ee149c10492b088e73dbc1c98555055d11866268c7a82631bec09842b5856a27ba201d0f70d1a43e21eec53b26b217921decf911c2d0dceab1804a86a317a46e742d182ce07e4856420580c627dc51c86f50fc2163418a878f010e25144fb858d00c61f8451c8315040a4a643649286840b12a425d959914b5078609181cb00b20dca0a8c5631112158c2f6411baba21eca031c2d1040a2b6c0a889df02362bec03181e115860ae41a887cb104a0a7457384ef142a1bdc57e848715ea191c317935309ea12a40bc8bfd087a11ec33a42d1840a2b6c0a889df00c6078456182b909e5081611d8afd0e1205444ef806312ba0814243892f15e90816031811b15f611cc0a041e180c613bc0a889df142a0784102806302362bec37b823b04622574550954d258e0502102c1e102a2277c0318adb09e654c415d82ed0f66574455a41e180c613bc0a889df142a046c57d8afd090e122c57a8ae71ba21f9c919949f192e0dc42178af715e62bfc0bc86650b824d2c3f895e1103905467028afc823708f40318adb023654c41768afd02820c2c1818aff077a2ad208dcafd00c61c144978af5090e38144ef406395fa2be408d816b02a2018c2d085a70bd23b7c3ac41518282078457f411b95fa2be49ff8af915fa2bec4ae811b15ce04244ef916315b61c1c45988b5125e4f4c57a8ac305720d443e388030f524bbc46f8aff0b6a05446c28883040a0f740a384611d490546836847124d241bc2a485f70b12161491b411baaa62bfc08489df22c62b6c37c870709c62a8408d8ac3057230741a8869b09121f145798af51096175c3239551080652143078663110622740a0411b95b64f5432482b305a22bd408d8ab509120aec0a844e38212277c02c916315b61be4054921f05724f4c56142d195b658cc1228259159a1ecc45b95350f862bcc3db82d11df511ce08c847283c308fc280816b12ba07040f084a9098e2b6c57b830b11824a5c3e28583109658dc30793fb15f911ce1188aa088c316340a043dd864e3de21e9c2b70b310f3e298868b0abe20ec41c8833108616542868b9d0c250d8e5cf953116e10cee59c8c250b1a308a16cc45f0c0603aa166cb390377) (ReplayFast.packedGroup 6 0x3f52131cd8504c60ff414f8fdb1f8e086422c8fd7089706040a043fd84fa3e12131cfbd08863f4a082c0db02220dcc0828263051a18847e98fbd054f08649c042639f524e447e6425390c61d5c2cf410581b60dcc08282991ed504163078111009608f47b5865d020a09f47e24105820a2ea410c8fbc820b1a3434584591f85036e015815906e609cc0f585db0a960414296855f0cd220d441d88390d5620cc42180db04a6098c9918f851f460864346859684c740ec296855f1072210c817859b203d094e14c828d1ee9036e2a5852d0abe20d42a693e5054e0cb441d8833107e1ed441e87370eae05149dc82c5018a030c30a80db04c6040a082c15906e609cc082829b051a1d6481c82a507f90416025837303d605640158253020a08fc6c2815b1bfa3cda144d0ff232e40da082c04b06e607ac0ac802b04a6025c2958669020a112c7c2821908ae0a22225c27307fa0a942218686820b3e7c2ed804b06e609cc295854b012e04143a88f010abd110e10c890c820b0514015859f020a040c06f817b17a2112c84d43fd828a4f941e7c77b0f620b02129c273053e4c8c81c82a527ca1dec1299567112e14ac334845322010d4615082af26f646143e78a20869f0a945ab415982220dcc11a804b047a132c0f4809702b2512c319941f08ae0ac4a4d9061028238a4aed834f1506110a1a7c36511ca1c6a0acc27303d607a404b85db02b20d3c1a88fb31f6e3ee434583cf1ef605f41fe43cfa822197413e8faa86a341a42ed81e903d609cc04b8159069e0d4483890770d160f3c7bd8e4707fb526c2719060879f504432e827d208d0d460f481eb069e0d44a08865d20c2120402e8b1d010e2ea21a7cea51d423a8c7538e7b07ee152c1e741598bb6112c22c906102b23a8c7538e9f1cf6152c35a41599ef600c40a381591f6a3edc7d88fb90a564dda0accf7b20d216841a7907707fa0564221434f808e078c01885a120d6416c1a780df10f5132e04b8f0e881711641a8d0610b423dea088c373009607ac31c8ddb089617b449b811082d713042d34131926a2ffca7a81310995025e11e8039047e4dbc3ba809702d645140259569264105ae04b9549047e02742d586c10095025e11f809d06e6025c2d583510bd9025e01c823f012e02749b78775009655a420591c526424b4c1748a2102d6500c13590928d83102c6ed42f985f21b02355c2790d550b5618982d4826f04dc70c4073802a01ca2d7c62b0b5d1d760ca91bc8eb30a6414d8f9e896721c4259415d8b4a0572048c215012101b62ef806c8eab347c696474f8c5e37323a6c25905591a8635089b88e6b2cec4c947238e4619e2392c2db195225da391c2db011a259a38fcb59170d186e30d8def032e422440f4707810e483c362d1ef25c5182626c89288a0319c4267904c882f12dca70420589a6105a0d4c50114ba1824530820513ee06a452d860914c2140452e823b128a382c03143e1862a072425d858d18421b241f041a980c61c1c30485010b6a25143628a5d14c227dc0d4809d0b1a021c385c4c71ec11c1e9ff8a5e8d8b182453084a9269a14041028a5c8c13237c52f453d861e4862280c23d0a7a297c6c296230a0114f629e8a5b147244dc3e588250df608fc4a281d10c124cbc27a46098a7a296c51c886d095205422c0c08700c514f652f8c4f00ae012a221c23d0bb6028402b84432ac609cca4d95bb238a14f462f951d055e33dc149828d04b213048db90908a7b0e54830906520ce3ebc74e852b0a961584023883d10761cdc4198f3d1ef6360c22984590a79110eab180a1293605ac22c84c114bd02866c2956280af015cadd8539088616dc2b993f30d8a08f41b98d852936054c5c38a5f0982114c22c94130526127c0ce8ad7219d015eadd80570b6a4e8c29c860908ba0284a0985808c13054c02b8539115e0d2c2c186091fd2056c2608a5d128a27dc52a8a5b0b8202ac37b8de100c518261a5853928f216d43048d3b2746015c358865d0caa054c050910b19ee43b403195692a591826050805700c655a424d45818c12096a050c5b500ae1abcadd865d0b01015e29c88af28f202d4377823b0b06015c04a8c11098227dc51c87070612277a02bc45d0142015c91e470794ba295451c88ab14b5028629c80a1224101ce010807319f91c162c58d9c8d0f0a6c14a82730d0e408c80f8e9120263e9c0168047197a19a439a852f0eaa4064582845120391a1e307941f0d0e3e1237fd5330e5a075a375c63f23011b8665f949114ed157665f8c6b046d140662886e10eb911364f382bb15c510c66388a2d0572312a168d1550f6e0b421f4c5750a0216da03ec53b00f90d2624d8062824b06040314069808e00bc297834903c601a41f4855d240610c41d681c301861f442a6871327ca049407b816308991b961d3802f0a661df42a687d9106a0d7c2c795b88d9f1b3c37286f304e604f415b86eb0476214c9df882322362acc11880a916411bae372823b0dca1bacaf689768dd7122c02c88f102811b96139868102820c9c56580fd0976108c7c2845921251b3e24590608d9b13640da46c38dea21dcb1b46c182ce4bea0f0cb95140625dc9e88b7f03c22e3a35ac5f104911aae3ce854d054a357c00690848b6716cc0ad870d0d530454ab146a3807a056a34dc01b19f116ce34d90610b66))) (q (q (ReplayFast.packedGroup 6 0x5360098a1c8273025411f86d3029a47e4433815d0476061c17681391a5a54c465f413982ca05740c386d323f2053409c823b012a062c11989348317062c0c3809510ce06320c5c23317ad061e1ab821d0c3d04e62e18165012a1b4c8fc823b196a053443386db027245945bf8ce9190e33347c88cb68273059411186d323f208ec0a686db030e32dc09c8651031656ec6da418782ca025436991f9047632d40a688670b06061c0c6c65129ba062e3c88390830f47445ff41658da647e40ae823b029a08fc04a86e10466190c2e18f8d196a219ca9b92c30b0605948e084d909d9057611d86d30c6a18e404a814d23f2219c11f86e1196a3e3411986430b86061ca9b858302ba4b120c3c0950c7208cc321823f0dc21b4c8fc814d09b213b4961816590ce32d4b0c8f8c82bb08fc04a823b0dc208cc321824b02ba1b8c36d86d305da1d74359813523f635fc4338cb51f1a508440e95310fda562c65985c5195d057604a815c829b0254329814d0c72057611d8c02829b30440a6864f0ca61b8c369823b0466057409c414d9822194c30f91c10952136411d814c829f025411f90cc829b025465a823f17fe033c6018a2518be45bc18d881f08c24dec8a792088273025411f846b18bd03e630784d4818f2e9407c8141018e2e143148a0102722dc415d82b9168a2d4c319864926a22e7c25c857a82730504063814d12ea157c3148a0102722e4c310809d090e3d320a6c0c7170a05040a68b9f097208ec2bd414da7fe2e9207cc0f92aa62e945d3865d0c662d149ff81410c52280407e80c7170a25d40c68b71269a116c7bd40f988de2e7a063cba5066a2e940a0836302722e4c3148a01030e2e7c24381cf07c61bcc69984bb103a207c3db914f1096031c51d83010cce37d453388f729964a7485d85f30c2e4f347e540c782722e4c3148a01090e34cc41088030de61c245b180f9168a0c5c15481dd16a625d41968471085e08c409c8b930c5228042438123165a02a43d08b99018e501207ccb6302722e4c3148a01090e34cc40f914f103a4554410875b09761c240e7812311b2235c07e82d50626053c981814d03162e6407c82b7032e0594015867d16a61afc11d82310b7650cc4ba8b2d044e183c153856d0d3911be3148a0102722e4c1edc48720c10d8e0c38b9f16e21bec09c8b930c522804243812302820f6c5a2857b09762e9c2378e3506c515ee5b88139172618a45008487236a15ec4364187a4aa2e9c5d291632a8e05045678b7109922e6437a86291402070c19f87c510961f2c3e0876702d212d44549513030e183c21780f5113518c625e907a879b0f3498446299c0a2e922d3c67d1eed117e31792b6866b237c5d3420588be0ffc9fa41398272280410286a90272056c50042058272280404a8975040a2e7c0a081c509fa0cd45d38b9902d212d42d38b71159e1bd424186c325e6157c30780f50e3918868b18b9e8b2f03d40ad42058b2e08149a98ba48b2f191c5d24205974e081425d8140840b169c5b88acf24e504e60a081c30b2e2e9c2d38b71159e04e45a982b910622e7c3148df10f961f0424184b5252e48ec040886d0b060edc1f78b9f040a2e1209cc597174e05042d38b711be21f2c3e08139174a19dc3104629866a2e62310c7e70c522e622f6c6470c661c2432d45a7974a167e323859b8e12197a2cbd559174915ee5b884eb168a38d4567857b035a165c8be8a008b2f0ae45d295bf16a515ee9088b530572526c500455f85b6021c5c2450d8cf21c8c39a44e98686090a271c53b1ac1132e53b8ef51405112e999871e87fb0714044870487ab37c4407923a86e71334acb42a78a9e477411342638de615ec98741e78a360f520acd2c10c624942088c1f71df5041614182791fbe079c77e40db812e176c11e837303d204440ac80db020a098c14c829b051a0ff41ca8b5f089614ac15384cb04aa3b4c9c88eec87fb13a46c2949b1d1e26d41a8c3a914a1098e04b82631cae361413e42638bb6025c0f4810504c60d44286862109c6157c68b8de307f9157e1d4949b1d1e0624791450d9cca2644225435183d6025c2ed829f0cba14341a883a904fa3c8a131c0970bb61884131850d84fa395a131c39503d607a41a8844b0a56098c27191c707fa051415c8f9f1f0a1a3466143fd8a5628f401683fc89c709f47734263872a07a48cb84cb04c63b9c769814529360622265cee31daa05140168a3c88973b847788145005a011c02f8a3d0e5e14b42a68f69210a465c4504351853e4c8c783852b054e09f41a7cee704aa3bf2153cef32072098e15291c6820b025c7a840db82b204441b9804b047a036c87d81e9020a512c8cb941f0c424714990826321290416082802b04e60a9c1a7828d06a23e6c1468145005640d48b482c706450d467ec90390a1a3e7a1a7d09508863e6a153c1eb282219741a78459054d0d3e87e93230d16471484a8fd1206a0abc10c834e854f42946318219175104160f581e91d9e3a041538ed1020a504422c8eaf1d9a086422541059cee00c4082828d1d3221fc76442a7a896507c082ceaf088639da06dc15902220dcc0f4823d01b60414a259197283e471499086211d8a3aa4131c21906a104167638e7f0a96176c296855f106a1aac3108ec51d2e0a341538ea881b704441b9804b047a036c08282630536) (ReplayFast.packedGroup 6 0x287207cc45303021164081868f1f9e43b48318ec121ce052c0789033052603e20c0c4590206117484c81b90a1e015c2298f5507fe3b1c6b983be8207116422e803f037e14e4287836f08a60f8c1ff81dd213243e47aa90eb21be060424a81031ae640e20eec1bf007e14e41b783ff07c6114c28781dd212241848768f4d21ca435c1418181092a130c4098819224e218c1e3850522bd07760df803f0a720dbc1ff83e308a6143c22e865d03c6424c847908b0736077424a820519c5078e0f180f90506045430a885b10c621743fb88191e0208447758f511e9e3d0c7a5852d224a12542f88435090a12fa108c2830c2a218c40c885b0f3a0a4c1088fcf206633ec873421183022bbc99e84c483c74104831906520be3c3c82b852d0be2060424a8611102a130a0dfc45d001206fc0eec65d073633c20dfc45d001206fc879865d21fa33c41d48ec6837f06fc7e690f10a624184141845d0cba43bc11b86b3052640c20dfc45d001206fc22e865d20ca03e408a8a7b02963b0a0dfc45d0a5a197467883a90a82558c9918e7f1d3a09cc3598e968373361c201418d88ba1972081cda927ad03fe79f804881e30a9413c8cfb18aa0b0206fc4590011034676292711d510126025904f00920344081809501be40a40788f8f283e504414c9413218654ac11d90c70a5243141568fc904f21acc50d82a50b1a2cca078c0df2052413c07a8eb50c5203c47e440df80920a340688103031a3e3c07f8eb50e5654ac0608f31209e3f2402393b90e5e0ee441b93c50afa42f416b80df2b623fea0c6c03d051d040e0688f310092413c0818f8f283e504414c941321863ad48638517218a3f240c690290e2a08446be82a31ff60b1c9f2876327d1063612282a504f21aac12a82370f5a58cc16080591315040e827804b01ea3ad43148fc90206088c121818d01e240a20c6c33921860124827828d01fe0634a258601002e09b415193e505960b0a0c6d0c3218e3ce4793818c82073ad47e48047218613b43be8737197a42fa07fc049051a413c80581dd218d03c613b80dd08b50396033916b03f90346024904f2a92431c072800f1f1e0a14078828d20523e3c06e8eb50c520342078c0e5001e3e3c0249549218e430c01c904f009645e48058eb50c5250cc7e48f270a96011c85e83cf2052084407888371e72392a072c0492a92431c827809500b63e3c072865d2015039675a904f00925524863809500b63e3c3148285051a40a406e80d188b63f2202dc29901c9012682780491e62430c02d8f8f283e431c7e4806520521c3412a4065801e0254a0d405b9d6a01247988039209e41f4354802d028a040c862805b1f9203fc8278145218e1a346e9405b80923cc401c907d02fe430420290b3069a040c862904f028a00b47e481e3008e016c3ba95871ff6019410a80d10d1a0c048639161232e1e240dc902881a341f40248f3100721dd47fd8215013a0f8c861852b209e1aa4ad9872910920bcc3da82c480b73f24023904f00923cc4861803920fa030404a823b01a2034c02d81890e5e153484282a3054a40a48cb81bf23aa375452283091405040e0248f3120fa040c0bf90c11202103c10e86ee820701247988fc9209e0514016803920fa1aa408180ffa32e40a406e82a50a1603fa081d0c3218e168485f404981021ad48628eb50e5614ec827907d0d52012c8618049218e14b40818f8f264640a47e486ab054a1acc39d87ad057e1a0418686be8207430c02490c70d6a4314040904f20fa1aa461b810300ee3fea081ceb50a76413c025872d26b21a0426c90c104a61852024c0810d6a431475a853b209e41f4354804b283e3e3c3148c3702063564040872b0ea61d4439e8719009242bc35f86a70282154c1098ffb1366390a35fc72d0b6a3fec1f18bba8d6b41f410c8fc90d6a110c7c746b5a18614ac82786a9283e431c34686b320521c541498237115a2d22359c5f30d564f02354c2830502431ca0f8f8e8d3b05941cd8a508d0f2e045ad88f716f5123631c8c5b1f050d861b0848d088d0d8e04a8aef13723284676836316fd19f67548e731d8a110c72e457f8afe2262226c44d046d19ee69590608cf3544452246439a6e4e74321435583520d5403182b102963e2233bc6712b45196e27c84fb0da6535a329ce691bb905ee787817b2081193e33d82e68c873c5c6014635a22a3b12314ceb5028a3e3a310c3b70bc5186e054882c8b2f18b4339831b0b2e375a30bc4b92c250b4e0e9891505a6372a25bc4b7223d171637984b7261516ee04092628b2f035c35d457b839e122c63b455f87aa544c24a92968a0f3cdc4f38a4514da120c53d43bf805640e47ea90f921be0efc87544eda1863f249f58eb489ab4e949f98a211a960e2a238c2f70ce62b2a237c313138911ae37e961e87373aa484a83a9212106c61cd81b11e550c8e6588322811f45f4047439b83623fda1ccc39b07323a621cdc39b074e40b2230cd2b1889116e15285071ecd0f3e13b82a5079e07d2217c36506e5107e25d861a87b302747a743638df207440438df7061241543e581970ece0cd62cb8182865b490457842d5819a446c1ec42a98b821bdc20f41dd8a7e1d720c6c8372179062e9c1938d20c104be790812e82cb37e46ef413ba5220ed409d823f16f216d209dc23f027616d20aec6a31439)) (q (ReplayFast.packedGroup 6 0xbc1ac80f1016b3dec0168faf20ca14ac0a89060805f00bc7d7407d827609e411f809505861b8406782dd08f2053c19e807d1b6a02d46de414f847e025416186e103d2033c48180b3027609e4a95816f1a7a03543a682b3048a562414a81c104da053c12dc18704b50b0e11f813b1f5e00bc1ac833d2b7603c420484e1163100be8328e9d0182012471f802f110d09e6294823f012a03042a0804903d61b8471f8e9d237e4192138c27103aa025413c8a5723a208cc5e7427984e213bc04a827910ce3e041aa427983aa0254a9884f3058608cc13c435589de025438d92511f0e37dc25787cb104a35e414e8a6c86a302dc125433d8276143a190d2cd1cd90a46148832082a30ea40a38a3c82031b949f540db9ea2000472e81011dd5000619e81511db63d3472e814702b600047a8865d06a1000619e8f551e9a3c3c798815102b63b6c72e8147072a000434083551ea6036c32e84ca86ab00f471e4001828e0a1430a88630eae1cdc000433d82a205ac79841519e62117407c8f3101e203fc0a88f531e3e3d347aa85311e1e0a0c72e833d0c2621747808f5109ae3baa19ec5f108a63d2a16fc03d0b6908f60e781d3128505e6028817881971a0419c80c7062a032c4db80950ef2293c9ff8a291996070c11e8b1a8197031c25a8169038a557c592875f0eca203488d9239076e4a940658bd5015610a4669423d8826328411e8cec816f01441048a5900a22dfc5eb82dd0b86328452881cd016e36c467840b794a232840e68209067a0b745eb809715de02dc1848df7251a1f2c2c78825199a4a1467494211f0e219c9198d7885bb082467640b793722f5c50f8aee80a3025ca2e805103d607a449680b725bd04d65cb82930269014604b82070ba2146c481951d03d22e5c48f80bb00a215fca94426f83d60a4c78b42358f222e5a05bc097150200544818cfd2332081c05b801b28ba547411a81eb14fe155c2138dbc846b07ac7444179812e092c9228ead0dc6193413786d919d104b61048bd7025a0d8c125412d825a025c0bc82ed1b5d05e62778097046654744338209046a574418d8b6d2a6218140bc8ca4846b2dfc27788671176241427784f72a62181440f8823134a28dc638914f2236370a096c097120654740968489248a1d343718d3508ea466411a8249aa522dda11ac097248a1b6c369945d03d611b2104c03d01b5064625e870a82f30f845b44097a2ca526c24e404b80420b7201ec097007a57f4664804a82df47942bb8f16812f025c01e8131a9ba0e7c75c839d1d85025e0258097080608f42f5835901e210242d1823f0982056c6d684f91286292c51b89f5117602ac82a89dc812f012c01e823f00ae08f411a8fa1076613040ad856314a6250c5048a371b3e27d2026c1e9187500f62f4803d0262100c04b823f013a158c9d293b5009a0e4c009953f047a28749f985b713aa17ac6c2949b1ad204d416f941b144205949fe404d8262100c2b193a50bd2054c04b85eb2a7e0ed411e93f313aa25a4ac781af0716436451090ce807b04c41bf803d0bd2249201ec53b02620de4026809708060dfc344823f013a0e0448c823f007a07bc991823d224611cc0b98f1f13b64102026c15b012e08f409884032a7e01341c0891902a608fc04e84db02f20d540b78403047e02749da892320c617aca8e84d516ce3c920b7c36903d252c2026c13107020dfc201843d2a7e16dc2ba804d06d2012a098c04b0bd616e420484f9047e168c6d685ab041208d411e956329360b04433816f1b7a04c20b7c0412ac617a410485b90b5625a4a94851d0812092411a85eb012e45741c38d0302de064433f42498a72012a104c097123208f402585632ac6526c01f869d0982062204bc5db012e012c29c9411050e558cadd815b0cba09cc146840911ca118c22d843510ce150c877903121e617cc1244097812e0e041bc891908060ed402b953f22ce0fa40a982ed046a08f42b7956306d2158ca4d8209282211dc85591f7098229cc3f7884d14f5025ea9f840322ce0ed42f5856f2ac60da42b18d850412025c2a9828d276a0f1a22dc4770ac6500c11f804b08a608f421e815b0982141a21ac5e90bd6012c30185a92b75100e1b2804a8263276c09843cf93363dc406343c7a3ca19521dfc23b193d0dbe01a945085e706340ad411f86b203c208ec11d023e1c820d0c167034105ee0bd8f7a85af14cc29790fa85a71ddc34942cb947e3052162c2ed08e23752161c4eb046d0b064339060857f49446024129896604a215cc6fd0b2d0a3e92889fb2b6909e68e8893511fa46ea136c23f1a59096e56988ff09ee54c440e8cc115c231e43db8df484a713342f34205847e329c04a82b9040908467ac858b169d0816630858f18d9078e04a937a83bb29ec9898d2e837f1be45b941b980b20b4a0c0c04901fe03c406f815188ba06fc09d8459112a0d940a8825a8207117432e8103027614e41b2805704b608240c04103a12e425429590410a82507c991909904ea406c3598fbc81f303e407880ff00920774081845d0372147c84c41dd8d0206fe29c813b08ba19741b285b500ae4fcc0c0c23d282e4c8c04b8d3f23761c9478f4103a12e11740dc40f988b20122078c0ff009200feaec818108b2040c01f845301f23aa482090911f7a424c847814b0d1603c484b901b0526) (q (ReplayFast.packedGroup 6 0x245c677403592062e5a010c0410e1a016ca0f823b004200ec04a823f006a04ec2da941306a2087440840358076010411d805b00ba018422f805b283e01842a88715006a08ec91e8021053201dc173807880c3016c38a803504760084020803b012a300c62f81e3053243745b58ef680bb025403883b506a1016e01d814900c100d6030803b0292008411d8035157e01d463981ad0466010401d8095047e016c0328f2d111e07ac04f805d0b69027e01080410076152402e80799442425c030803b000a0254108858d040900d60698039198a00860208021016600ec02483e300f200d40308145013e02d4a0f815f104e1f5c41980c124520254a0d82750082057c1f18cdf1f523f4c7ea868d1c5d02d611d8730816714ec059941100f20f8c0308041009200ec01a8145013d02ce010813b00f20f8c020823b1a2e337a010c041047600ec04a807907c601840248035028a02cc04f94111526506c14c85150042039c1199176816700ec03c823b012a02cc09d821d112a0d42059c03b00c201e401a814500820f8c024809f283e3e0a04fcf9b2c4a3daa03ec3e113b10186030807980821c32030c0410092001404a80610a5e0b5c29985e10276215c4fa87cd13ba37dc11d8a3680ef061c6c540618082012406080352152018202ec095076a1c3446f8350808308ec11995630082001404a823f0982017417682870cba291450785c300ee132c33c93c680ef00142e18041098202545018a4505da304418d867913ce29cc519913d1e8a54c4939921d031e160c69584a914da198c8e08bfc80bb0104260823b2ac600ec03b923d014201f403c863900b901e601d8041098201f46089563000a02542c1813b00f20d4409c87bb073609c4568407d812a06241cd807d02760d42049c52b005619a203bd5631b0a08ec02084c1067a025403b818900fb025411f84cb212d01de11d804109820cf45bc805d812a19745228a0300ba002460889e709523e1c539405d812a280c11f8a7b09960c2c84b404186b203fc07880f9020611740c0823b0cba09f201dc0c10076419474e8faf01b6010403b828700b9010602090670076036c820807d08863dea03ec0c10076419474e8faf01b6507c02e4041818200ec8328e9d1f5e036c020805da0d2017483040779d3a3ebc02390650182573c024404180f23f9c11d941f00820a6c3588326808300ec06d904102f601da01dc03b0082419c2959064808300ec19e80490a5e419201dd0651d3a03047d78047008200ec83083591f5e3a741b280f11ef605ac03e403b867a419cab1823f2b763614830844b2ac63ebc74e803b0c723dec03ec5a120d101060248e3f275500ee2a0813b2822507c06f4035806a08ec1ac8005012a3a7401d8583027601e419e80f11d16036c73982330082115c760817d0282277454f8ad90426050c89e4041806a00ec74e823b0276558c32e80b680773a7401a8ec300760104763807d1ce60a14ab18e7f04aa326c74b883b051a20cc05a407d80ca39fc12a8e96808300d411d823300763b1422b8ec11d3a558c14d941f052a39fc7548e731d2e05fc1528ec11d521a4474e8005012a05042c7821500c63a2c049936b041e574428d8a2504fe2b1a01dc0350076558c14d941f0cf900ee7618e9d006a3b1cab18e7f04aa3a5c149828d0cf900d611d8035012a00ec74e83b512b100ee01a8005012a010474e8a1302763b142c7803a808308cc01a8005012a08fc74e803b07c6163c762813b00f216d48b28e8b043a0ae476082410862315c0fc84b9153d00ee73f8ec30a961dfc02440358076012411f8041006a01f41f1809f027616d47978b7e813f00ec024803500fa0f8c75e914100ea4eec11a4035809200ec04f823b1d5200d4ae88a20806b3aa4020811b1b421a040f58a070ad216947628f47006600d406d8e730126507c0c3804c813f012401d804103d202cc7978b7f0276027a059c3e3009208fc2da809f9d7a18d4202914080833a7404f8ea900823b1410c821501b63a2cae8823326d5010609d823b008202da04fc005047e01f41f1858f1d8a04ec2da8e9d264a349c32480b680fb0a6c14c828d1d8e1084739403b80920ed404a823b00760b3474e403b8476025401d8e9d0082092a01dc23b000a0254762858f1d3a092c0388ec31cfe0dbc7394005812a08fc0028233047600ec03e80b32ac6286c32483b91bf654ac6d0803928621b7c04f802f0aa222b45f18075029d02d6068861481673614002407d80fa00ec83380b51d3901f6af5800480e30ee4b1980652a5500ee002803b0cb9010611f85dd1b420ee201dc13b283e08fc04a84c1149e05ac386402f858a2b2a002c23b04f208fc04a80050dc2033c017804105ba02cc3cf803b0516024c61d912d0dc61944a948130808308fc04a80050dc2033ca8e802f00fa08cc13c80410166034c038891f0766079c137814914ed01c6038874d0566082c6f390d4816708fc04a80050dc2033c481802f008202cca8e82792a5634f406a82ad0e9a0acc0e0826d271a0542017c3b5005d05461229589052a096a0a7c56b19bd00be38682dc800b00bc1ac814f072a08fc063827900fa3a7483380c12ac63ebc83282730a9614ac2b08db7238e20d4002802d05461e747bd8715282203e4a0f901501be410483482f104ad053e03e8e9d20ce) (ReplayFast.packedGroup 6 0x1eaa218c03d1f2d0e5e16f80d72af503b62d685a5140e06940768396884f134c32d441399a233ac5bd85c10de2213c88743a1807a069c05f91a30485026604c954c824b0e7406d411387422e1c2c0817480af027402b81130cba0ed43868f6d01b5015e1c9811306b2000432e83a100ad044e210809d2b76109c20982df0c72108435886af024a109c1a4849102262872092c0db25aa424409290ec884f18ac16f4421807a16d45bc83b4882702741d080da880b2e84b038b8e880721f40cb961287ef00f42d8939922a10fbe01e861d0d3e0d6c1cc436986d22dfa19bc5ad066d0f0e19780a90785037e0e880de87d32d0c6ca8b1e8043008493243dd80421372025c021009508f6010823c879f00841e7432180420c821b0c02106c10f66010848c87ab008435043c7804211fa1dfc02109d1078601081e087430084392439f804219d21cec0210a190e6e0108512873300842234393804255a21c5c0210b29041e0108106870f00841ee4383804225aa1c0c02115890dfe01089da86fb00845d5426180420982007c021001d03ce01080f286f30084429436f804217921b4c0211a090d8e0108a1686ab008462d43518042256a110c02104410cf60108bfa865300842fd409b8042026a17cc0211e910bc601092cc85cf0084ac342dd8042528a16bc0210e2d0b36010953a858b0084a7b42c3804253d215ec02126dd0ae60108da2855b008479b409d80420272121c02104850a5e010894c851700844bf42878042222a13fc021111909f6010898c84f300844cf42758042263a138c021133109b6010897884b700844b34257804225ca12ac021127509160108976848300844d1423f804224fa11dc02112a908ce0108964843b00844be4211804225ea107c0211301082e0108984840b00844e141e7804227020f1c021128d071e01089a8838700844a841a1804227320cfc0211375063e0108942830f00844b6417f8042272a0bdc021135905d601089bc82df00844ca416b8042266a0afc021137105460108982829f008449e4149804226220a1c02112e104ee0108992827300844ab411b8042252a081c021129d03fe01089d281f3008449c40e78042258206fc02112bd035601089a081a700844e840d18042261a066c0211281032e01089ae818b00844b740c18042273a05bc021136102d601089c6816700844cb409f8042252204ac021139101e65658ea880ef0cac0d0407587d60fdc82c4071852a005c888406d9ab226cc1ad400d84120012005c52b06b2108c68487d31e02002c8928e7c80170d64211813d02b634243e98f010fae202441987db0e821f443fb803307ea14ac1be83ad018a002c00680471b263f041c186852aca14242a385df00e24acc7a3806d01ea3f1c479845508760b8a038c58d283e37047e3406d89261444036881d20fd01861cc902b204e0e84749405d814606649db4041941207e4516403b81161712002c03b00ba001444a8cec800b2df401d8041000a545c576806100ba33bc18a8075047601c42d989b71846293c592846f247e3c9203acb7d15da33bc18a800519ce1bcc020806119c23cec592823b136d01c601d806100e216cc527407180c2001467392f9090e17b466c40658c7229ba01dc071136e2c94063803b184600146738071136e01046708aed05da35dc3b2911b25c6334c3af880d0f6e018403a81d92a2e01946778297190219ac68d8a4d05f20ddc92381f717aa316412283b71ede0af2032c04119c22bb4176800519ce35dc3af880d00ea01940e4805d0de64c0491d8583076e33b417984108077018403a81d900e226dc176804119c22bb40b4805d000a339c18e811519de00ecafb86f31b4a1d5430782f32a3501d6176804119c22bb40b48061000a339c5278075010233b403b831d0bda4cdc01d407780ea01c40208ce115da0bb40028ce7010235dc8a7881f149e0724a8b805d184648fc07e8e751ef6052c278407580e226dc02080052a2e01745928f4e80e308ec030406580c208ec6658041000a545c576805d136e02241ec4061804226dc0028ce7193e1bec0208ce115da545c0b492ed018d01760108aed136e0174677800500ca339a02ec05d136e13646658aed000a339c0208ce116fa023448d83be80bb2bb426c8ccb00b70304044809d01b5001602e8061193e2bb40208ce1096a001402d8a4f1256332a030c04119c22bb406587b919dd016e0e3848307aa0c341f79296800b001402d8cd2808301c4020805daaa633ba020c077149e01d4665806115da01740448041193d01de03884c7235633b203ac071121e33b202ec05d00e3339c03a8cef00e2018203ac06101822c9403a81752b0e036a03ac4cf2402018459280c100ea16bc6764075833e036a038caed00cb107c0634061804226da02ecaed01965414670400595da070c25a81690dea0c346f880050f9626dc3a480ab25e6442409f832880b700144db81cd0dea1a0419c86d7067e1f2c3a48aed0f8220946f78ce70c62332c02d80cd00a601040428767120e10746cc8ce12476157c25a963901ee119a02dc0ab0152334c5ea8d99085220bc670404195da073437a868106721b5c19f87cb000a26dc3188ccb24ba01040558cd28083073437a868106721b5c19f87cb0ece2bb46928d9919ce12eca6584cd245a320201dcce715da))))) (q (q (q (ReplayFast.packedGroup 6 0xf406f800506c20d5405a8057074200f406f800506c2343426c852306ae16b42d2842b03d203b4026851d0af20e44381801b003a37ec1218cfd25d21e0464782c122ca0dfca1e404d80ae02d41d084d9007a00141b0852301da013407540ed87fe07c206fc0570b5a16941f7934e816b258c06f805709b216942d68005016a05c4139804d07c600f4076812506ae148c1aa886702ba090c0b0945d296a240c3fe80eb0892363ca1c803f08c105862c182c317fe0dfc96d8a8e82bb424426c85a50b5a00140b8803d06aa148c118870316ba0b64802840d03c2084c06d41258c720012076c0570b4a16b400280b502e200f41ec82c081bf015c01e80c70b4a16b40028171009a037c0768161024a034a06fc057007a031c2d285ad000a05c4026815d01be348c65c8b1302fe34645388169046207140438123082a2fba06fc03d00ae16942d6800502e2058406f80d282c3015c2d285ad000a05840b8c62d269d037e01e815d271a015c0638087000a013406f82fd02e23254032c4d900c905c601e8cbe82bb02d401e88e1197d037e6948169095e35ba05ac057000a00f4176831d1856037c0ae80c7197e013401e80ed067e1f2c41280b502c300f458c40df85ae037a0aec05705da001418e8c2b02ba01340b08cbb02e2071c56e8cad02ef12bc90c41718b06581ca4d848e82c3015c1768005063a30ac0ae85830df248943e4885102c2555417685831606097c0f341618b0622ac0029531293618620aec04d0b0605041c181bf16e64f1c91285c10f962e2cb228b8c816b049405a95e502fd049604390550156342c48d8d0e81db1bec6964051807a19741aa404d809a4a4402b404d807a01440b880050a023e5ca9980ed0b660132076c1250e120d1c0d18db90cb9013601e812500a205c400285012a663e5c11880571d6605dc0269331093e1144386837c809b015c092805102e200142808867007a08c40bb92d31d664a6c07683470da614ec0f4804d0b6215d4ac284a506424e140b082a102ba114c67a818b807a0df2076c17725a6068c0d281a7094a128c1ff844501d905de01e86db0da2138a0b8c05102e20c740024171824a015c01e9533000a01a42b985710aea561496984a5088a06b40d7824882bb00f42c180c702823e941b185c32a6e2e8c5b08b9104ae2d4437886670c350536343814080d300f429d85b080a30144034803d1c0e0c8a034c051007a090c09280570d62504c0ae83ff08d1014602b8125029a00f412186770ce205741ff8407079600140f480db00920ef40198051233205dcaca87cf0e2a301a028c03d000a015c12185a5066e16b433b8223024a0e3431c8db512220d5c028847529fe01a20aec67712162a2c0d681af02e20e345bb8004829b00f47cb8e070a760dbc2d881af0aea159a092c4cd00ad037e0ea80df073d03b6002803d2a6614ec5bb83f727b902f61ea8b7e80db0274092406981b601246ec8e9d20ca38fc7d7852f27d647d43be80690fb2415c1af83e327dd0016546806d0cba08dc05e806d01da00f41219563143a505c8b1801700ae00147b782af0c9a23ea002c0bd007a090c076806d282e09ec1a2916300ae28740099563029a00141c8803d1fca119423b84e2800b02f401e80ed00da505c13d83bf0486458cab1865d1b6a18ec00283d51cd5001601e8005017a090c8b1815d00da19742c19061227233a411e91d0829b00f431d9532817f45f446940bd80da00f4ab18a1d02ba505c00980bd017e3bec7f28e06817f02fc29d803d00ae4fc41a5916306dd02f654680bd072e015a05eca8d00da197401e8231017a36d4125871d1fca0f5415f40bd80da00f41c78fe52a6501b6546806d22c6062cab180ed068a00f46ac8c8d1a9a191c118814d1b6a001429b86b1173633cc05e8bd305da183c2c183252bba42d48be81df08260ca48f940bd8aea00f47cb9533017905360a68d7e831701b48b180570a6e00f40c781b70e0616948d181a50462062c28e85ff1aaa171c1cc814d0721062e29b80ed00da458c02b81b70b4a468c0d28eb7031e08c40e08a872ac61a7c2d9803d0b06149c1ad8607073236d40c5886717a654dc67441b7aac603b40368537007a458c396801f031e015c1f1870d0dce337a0c7d56300da458c01e80570a6e063c82195331f2e1c244978347034e0f34a4e418f80da458c01e80571ab2188c1ad83aa80db558c17d806d0842169434f86a70802519a036c2fb0d6203b401e95630662063c17b81b7239601b46da418f85f60574130941f0d6200f42c18f8502ca0e1c16589dd13ea063c00286f904bd0cc617d86a70d5e14dc01e805727e20d2c27f81a706dd0bee01e904305be4a448c680ed0a6e00f439683271a720bec84a82df07c60cc41c3956302ba3aa4509903d274e152c7d54387aac6108a198c0ed007a58cc82140ed807a14ec1c38057143a005c21a8601222203b4121892d066215dc2d287fd0c925432076c387143a005c21a91110c02505cab180570a7600f4af680ed26be45fa21ac387143a005ca0b956300ae00f421d84351f2e547447d443b870e505cab18fe500ad0e1e1c382df084e10ea1c3c1530876564c380941b070e508cadd88f4870f1c040a9843b2b26458c01e80d709fe06940d382b31f220e1a21dc53b1aca20dc3009563282e119221ac03d1f2e) (ReplayFast.packedGroup 6 0x2a41e18a9522ea585c39f9363280e01142a58067010a14ac08e8090841333746758f33001902f610480bc854f08241e742a184120f6214fc20908950a5e10484ca818f0824063429584121b82147c2090ab909ee104915884eb08241c5426784120cea12fc2090b250976104836e819f0824067424b84120b32124c20911fd090e1048296847b082455e422f8412303a109c209146108361048c9483ff08245d941f1841228320f3c20914c507861048a7083bf08245f2417b841205ea0b5c20902d5075e1048ae083ab082461f41c7841227920dfc20917e9034e10480d281a3082406841b784122f1a0d9c209188d06be1048bee834f0824554419d841229aa0c9c2091145063e1048bb8831708246944181841222920bfc2091a5905ce1048a4282e3082458c4163841229e20abc2091981048e1048bf6824308246984115841230e2078cc2506ca30ba075cba91f3203fa062c209018e2e0c59380c5119e014c0d440b7816e2dd40438ae480eb03ac03a907280af0bb402b40eb895201d41f583ed20b901e6315815680d30c9c03c4057822e2b2a025c1cb15e23214043832b02ce0f9c091812119ba547462e402585be0004012835908120454078815b2a8e012a012c057004a15d4034402585be0094000405785be10c402b8001080e103c27d84f90346069c36886d505e212940f8838f1a8203aa08ac39301b504260848faf08ae102c8344109a8c2042483083a9022a11747bd82b102b6354a08ac45d06910426820858300121204a319061075208645c483651701025e08a81092b2600148b18ff908b21c3404b8ccd013a536a021c0430759058604785550cbd0576322865e80ab021c06d40538b8602a419781d32842026408c91d11ada02d440e882900a601548aa91750a9e15b4033811d00d701ac0ae87f4823b10dc1eb93e5023a1df20aec0a902ce058c15340918ada019c015805f06a61cbc39987af0ee6024417081fe82af006c0da405b876e5832017c23700b6243c5588209005d0556104824280b7305c13a805b156100be60d8c1904ea2cdc0178e0b183d00be5588c19000209d459b82370c561bf401786b7095248620a6c6c51b21039625d9181103e212c8a7881d0f6e20a4379832b0d3237d40b394cb0cce1efc04186970be623bc1e183d7014e0392099c09d01b504ae04e82db01b504961388c190df2064a08bc62b0dfa11ac2a8800100361aec08480d681db468c8ba81a311d903a604386f70805037e31f84f48173194c741407f8a6a457a037c6f3096d0196aa98000807b00f43964057807a54ca028c2730009001e0748006809b0bb40b9404184ba3c5a01fc2fd05a100ce74491728037054c000c0572522006c0028001006600f429d85b12732526c0f48e07007e04cc020813119fa507c14d8295098206743cb403f807a006c00280010066361429d85b12732381ca9994bb045e0134a098293033a00fc386818a809b00f400d8005000200cca99838f05e2036c6c2949b009713041564033807a14ec2d8857503d2381ca998f971fd20fdc2128d03034e00cc0878a91088202e436994468083000406f403384860ccc1b74001807a000436e801b00ae00cc33985a50b5a0014a8e83df04860104352866f1d760e140f485510ce21b4426c82730736012c1ff803f054206cc9c28475009a4462025ca41009633f2000c00500ae169400d85ad07be00f4019824300820194356805100ae169400d85ad000210fc03f852680030004032806f00ff00f4019805704860014000810f022e02ec1ee80650d5a006ca8e84d907760e2438a803f05ca2902037c00500ae169400d85ad07be00f401982430082149c991860c8003019401e86ad000a015c2d2801b0b5a0f7c0198243008207a4150951d04e6000428e83bb07122a4449040018dfa16b42d284d90c16174c1558359081a0ffc000837f2231019600280570b4a006c2d683df007a00cc121804109b2339435d892d051a189a026c01b0066547401e8161019d0106353869f0dda1e8a019c0050c72001418e91a3034e070402b803d18561e4c38185ad09b209cc00d83e30b0615e41aa958304622d74020800f007e060406d8cdf0066013410980c7051e1012026cd6b201a0f94804404180ae16b426c8005063a468c00d87030b4a069450386bb0cda01941ef8c530541006e002803d0036381c29d93992a6616c42ba8041009a08c4037829b053e0a540eb807f02b6015c01e840d0812126c54484c113c6279403e89e880df00f400d8e070a764e64a9985b10aea01040f48f972692013402b865d00de03b420695291ab60d541a28d6881db00f400d853b273254cc2d88575008201fe1da952880df00f400d853b273254cc2d88575008219740f4958906aa54a2020c057249200f4026801b1c0e14ec2d8857501da0a7c037807f053618cc14a86ff10ce08c4098803d1c0e160c106814d1fe60594020406f852a00f429d829b0dfe015c1f1840d1b6a0ebc03740ed81da492402b40ed8036037a03fc1d902ae05548c2812b00fe30b206fc03d0262197405e40b589be5852026c03d0486361400d803d0e223e5ca998e07009a240c32a84e2809b00f47cb803d0a7607a405d836e803b00f4a998e070a7607a421685b104ce4d9200dc01b016a001418e831b007a0b3200dc0b500ae)) (q (ReplayFast.packedGroup 6 0x456071806f000209e409d84d921ed038e076806f00fe01b413c808b822e08da03fc6f703a64604b0785d90116447c410881d103e20a496386cb0d9217042df85bd2c261edc406878d0fd6065c0cc80a5014e000c1fc83fb069a0e9c29780e3024a125c1e492f70fd244a408a876f04a20b8403f85f8824b40fc3ef83c881c7079410f407f8a5e0e9c1a68125022a087c0f282c9002204e41e487e5224e20cc3e8807f1622038a09cc4970866216c03f41258fd221941e4807f092d04563c58201043d01be07686f70b1a045409281d3027205348c092272c1e1764169881f258e0bfc2de852d0f1a1fac4d3808b00de00ec1fd80a500060e9c10f81bd040105363408c26827303b409281150d0200bc1858c27244d049607683e10271045607683e10d0202cc09c40f18efe420a059c0ed03a600040598ac10b1a03c408a84a9024a2adc32b85bb0bc5049607680b3158203c408a84a90b1a01b4000922d155e0bfc84b411595821bdc0e9918118424b1c2e08a9924622ada078c0b31582163407686f703a62ae49a590b9258e063456540b381da021c70580b3187a246c257802f1b2a0aba059c0b301da382c1e580f104a6304a078c0b301da382c9459231176d02ce0768e0b010e1bdc1f18c35055a02ac96d92e3029a4b2c133837101e20ec2036c0ed05da01b409283e1016609e419292190952309c2578c3d245a179c61a83b70e0d02ce0ea816f022a0c6407681250dee01b417680b3243212bc605928b04622eba059c2ed04fa02cc0b3866b2bca126440e83b70f6e4a4c214821082df045418c812500da0bb407681d5046208bc0ff816e845f1bdc1178087243202ac97184af0e86302c01f8bae845f09f405982112bca02bc01f881c83ff30249458bac824b01b40768115046207fc0b580a9054e072420f92a503661d0c18c803f045d01b611e8139057e04541768ac106322abc0368271157101b615f8ac100da19c408a8125068a00041e5884709a2127c2288410857f0afc09282ed01da1a042c690b90272489c2548ab9064a48b461342bf81da074c09c4125827203b40e98125047a2adc37b85c10156239c03182bf095213446108ac0857f03b411e85c103a61bdc05588e700c604541a28001046e0afc56083250b1a18842f342bf8c56211a158c4a108a61062157c231176d0496076811503a60494176823d15722abc138c16d031b08c454c412585da0c6411e8ab922622b0208ac2ed01da000401786fb26321f2c41287670e921fcc1939273095204940ea847d022a09c409c8ab7031a4b8ca9a83b7010223541e34271abca02cc45e8c3083ab00042d78236831b04e411e920f156d049617680ed005e49cc254831f024a48b4036412588fa00042598236822b0a9c11e8d77022903b65a180ed005e09c40e881d50df20494176833f0f961d9c1578a191576063482a81970669049615f8c43056203b41578a191686075400081171b92491496284a9024a2aea15fc0ed04e200bc0e881d50df22d0c185858d18024f1c3e286c910961a5430782f481db2d0c0ea80ed188616343788271157606340e292ab057d03b607682bf84622ec2076c271157607145a1818d06720754952927d0e863034440806ba2aa19cc07640678a9e011c033802b00d50ac615882bf001e036a15fc18d16850ac68308f7b1d3a056c0a38a18855f00bc0ea8271039608dc46f8c431686163418593c70d92227c6b34077838a01da085c05d021509769f580470ed107ee1f1809d10d5054e0fd83f281af170c48e406598de330a01ec31d1f0500960b8808701a500760008153000200943c28005007a1c340aa801d2af613f406b403d800200943c280650a7200f400095bb0862134c66a825c803b00043c282df003a0f8c8688cde804b0abc012829b00090abea178000855b06cc13c8c432c0a30d2155c19f010e0822012c01b004908264f4858d038d067e0e1858d0485012e025858d001906364058270812f033c5ff8a2524320b0a02ec0130d35012e02e8ceb0096294c495805d19d6012c529809702b503ce111815480970174675813d01e6012c0c68785062e3b2c9e98cf0831b012c079813d194633c46bd82bb184a0964b19404b81e604f402e8ceb0096328c6788d7b05761924a428c24809701746758785064a08c40258bd8830701748b18cea81e70174675916315e2067c0068ca306821f2c3b3906103962e0404380f3032e060c08ec1471d3903ce00686f920aa067a025c05d19d6067c054878517020c5c025405d831a0174529819f001a0aac5ec80f302960472079c0f305562f640c6805d14a6067c0068147023903ce67880f3031a294c277859f04110aae11880f280bb003437b819f0556344404c8cd7033e02a45ec85d703a60034a108821100633c40798709125e337432f863d00b90aae678818d14a633fc2cf80f39702003437b819f19460cb40cf81d3031a294c65182ad226e1f2c3a484f30ece051c27782ab01e6065c0c1caf11a2e060a155c2ab033d0ab60c68b8114a613bc0a58dbf16d90aae5788087170106360c6800f02b5063615584a919e213bc0008661199e056c0c6841a8557067c0e9800d22de208c88d881f229e056c57880f5216e2e0208ec1191701011637b95e51046214488d881d0f6e45544148169095e074c19785c3211a) (q (ReplayFast.packedGroup 6 0x13c002824103f21364056802f09ce035413482471fc212bc03540ad83f207242e186f7122a122c2bd881d23a24a0416785590ab645542c380ad049a1c9a04ac5c31e8a05d41f080ff03921bdc00e81a303b22d1c0178095122a122c257881f23a2453c0c280fd019b001401ec639007900fe1f080ff0b861bdc06681a303b20d0c0178915103a455401f8227133a0902066c5c31e8a05d41f080ff0dee468c18c8241007e207448a95e5005e01ae0668094802b00348b1804b01ca170c054806b0b9a1bdc0e9811919564b1c24284f50952192c13581d900ba249c00a812f16160f84690406b801a458c072804b01da0be458a81c525164a946488743063201aa076c00d22c60394054804b003a1bdc0e9811919564b1c27a84a90e8e03b438d928b146503b600e81d30dee4b1c27a84a90e8e170c05488e711c2076417680ed02da49f49458b0f019a044a076cad5191257944938677191503960258bf115561bdc1f08087225e2fe450788e103b20bb490c84b9095e2f7c5f680cd8cee249a038c6f71955012e0bf81bf01a602a40e9801d004a05c4b0a841f0e86446c090803f1046083418c874711c212a4001848b09e10036006955300960332006c00d00e200748038221026503861f183510265037e0aa82230a961ba2006c07119d2057c0e9800d0dee037c6748aef06d235e425c8ccd0cee0b9c06d40dfa3024b1c5eb823102be074c00686f723024b1c650812d10d90376a0f872f0e72153441f93e519360a8c15287152071033600e8ec521f63f4c8338047019a07cc11180a680e3012c00e8ec521f63f4c8338047019a4f9415182a5206e1c547ce8145005a017c39c883f193643fc0388288819b00747628fd3008e1df42a68737106a326c87f941f18923e7205ec4c1007102ce5fc8b1d19324a2c07f40ab85862a3c067865700c9029e8b18154807300c40d4401f803e0c5c19e82f1014e1c248c6803905ba0bacaf691111a8d00e601c8d4a814f029c00f83171519029e00f83170632458cab1870d0179022e4f080a6803f003c118878505e20b7401c801f057a2a148cb82e90da215441a381d90982279c5398a7b005e000c705808a814f00bc187921914ea503c534408b867202044f5808b005e031c27796171b2a000488d84a90e8e208c5028def028102960178a1124fa28d2001c031018e033406e819d0006071a008c7950009000e0f08001005e021c0b484af123605cc00181e701564c4472280b302c5000e0f08001083a00bc043891b02e612bc0b481d3032606040d4841f02c6136405987471aee39148a491ed04261d7c05280a700061ef43358377249a20342fa9395092e1fa4070801081bb033400080310352037419e80df0b9e0dcc1e5836b06da340a06fc0310352033406e81c70102078401781e72622058c33b82e681bb031c01780db010e071a066c0310352033401780c72aa6058c37a8031035203746cc81e7015641540e340dd806206a4063819d038e554c0b1802f010e120c066c23902e502ce18782fd000a084c04fc6390d8d0236318885510ea488a045c9ff22c627ca044ca7b2aa629ca018c02f07c604aa017c0f9005e06a412a809d011a036a017c02f019a00c407c808903860c3404592730235022e48781028113554c08d802f019a00c407c8f8704a900c6018809f01f212bc25a811b2aa6070a017c25501f200c404f8169048608e4000811b0dee57941f0881d03861edc26c8747047e19ac17e9293005d00c6018808909924d341218031011236640f185c101f20954aa981c3062a067c0668261278d022612a80312aa6067c0e180f90352027416f808d032100c601881c3000216bc081406d9f02384410b403184aa03e408d83e1048500be118814e800b00140179163006100160368005067200c4aa98acb064e097c1ce809d1e5101b6018890f046d008e01180f711f1015e8c0881f1096453c40e87b703a61bdc33394cb0d321efc6fa83012176462c0fe824f26ce1e1a011d181103e453c0e980e501f6008a018c23700da03b412d8089022a015c01781d3118e232437b80b300620bb490b80df024900c6059806d169204a412f8141011627b4076825b011204548c0881f229e20743db81d3118e232409c8b4102762cd46fa802301ba532c01880e4827701b4266808b13da096c04480ed1a2648b42f38b3f167a0edc24382a88273162c2c285892302207c425914f103a20343f68d711aee1994a89923b006203dc041918b1b2e17c442d91270fee1dcc38983c508720dd46c8408b80da050403681391692015c0178237229a2cfcaa78b33024e4db417680ed04b6022408a91811046214440e91551052074c46388c90dee098c1188b1f07d2170c39f917501164d8a09cc2370167015c01781150002401c059412981da01b412d8089022a4604411885100ae00bc37b9363024b08c458f405780da000419c823700ae151409485af08f9015e19c806d04b608dc07680571c11045611b84a900da00042a280e38c5606d2056c227044a02b40fa40b3811201b4118825b073a0fa2045c3c30ada019a044c06d018d01be044861680db08dc037816b01da01b408b81b3083e08f2037c06d0116038c037827901665292071c0e3022a01b4045411580de09e40598c2681c70454071806f00da08dc08b80b3185d) (ReplayFast.packedGroup 6 0x2aaa07cc301004503de07b8e0b165d03de20f80c681df361400240eda632382497587cb095202043f9915b11a903ae1b280bc81cb052ca2240df93e20c0450240db8a560eb2062c8d1018903661ca85b281ab1a0c00240cf87a20ac2046c6f10b1612f404640c381860f5c09f80d90fb9008e0b386f109761d8401140cb8c82553205bcb4b13e502be150800481573c547728f190a5a037a04bc171004a08340df8a4d031501ee18c811680cb00bc94580028083170c19786f10cce0f04978402d9d12155a014c003243200ba00cc073001a0e54111801d212a3aa406d802b005a3f14014825d0032558a016cea9212a00341ca852b01be00b403980db1f760fd466f402da12a01cc75480db005600341ca82232ac6006412e8fbc803301cc75480db002a045c09e814500ca0dfa00ac0730446007400a956300d20c9c513909500323ca477381011e35006600c8015064e289c84a80692ac6001411180290b1a02dc15d82ab1c0a03aa014c01d2139006600a8327144e4254034800500e60064014817b005a021c0eb402d801a0e54111801d1e523b9c2c8931c80534254039800d072a088c15d80030a06381441a80250a9a4fac773401982ae0aec0018e0502410056a4d802d0032361400a4019805a006484a949b1b0a0104014806580923e12019c02b04b900b60f5828d0146504414d801902b61974014ca250586033c0328e0b17fd00660148033005a02bc019802d00924f4c0148019002a42540208f848093240c1378207026901067548073001a0e54111801d06ba051412e80411f8900b6006803327a600a400c83950446001419392b70c8600b2019c00d151a00a400c8073001a0e5400e803305360a3432e837f019e01942c69078806707a4014801900e600341ca8223003a00cc32e819b283e465c4348a21212a3aa46f28f8506ba0ed412e8c4100830aac7734033803a0dfc0678065002a16347944019803201cc006801d02b638140ed9411256e042c4a98a211e3e03ac012858d18820ed2014c00d0a820ed200cc073001a0e54111801d0dc61b74115807b003200cc28c80d50052145c29f81ed03d606c40028105005a1dc4ac980ee80531b8c0198519003201ec11585d10bae00a402080aa8067006403d822b0ba2175c019892d00520104a3480aa805324b400c807b001a0e54111800503de01a41938a27256e00a484a8f85005a051413b860104ba3e9a019c01900f60124254822b0daa1b8c039800d072a088c00e853f03da07ac32c8005064e289c04b802d036249cc08280cb248a1dc200cc07b009212a42e885d50dc60074aa98019006614fc0f5900f05da025c93980cb248a0b1422692190529025e0028f8d248a2d32019c5d50ba20064aa9807b009212a4115892d012e00140198dc9198e032c1818e0880671b5400e826500660c7c63340cb800a3724663828f0a7a2b8a04bd5530baa174400c807b009212a411586d5003a01043d18c6705da526c04b407b845601cc03ac01d1fc50126115822d0ba2175c36e86d500e6003400e80490a82558c4969469294e032c71491450e620c8c5f181a3230a01ec09b84ff00ea19ea065c0490a8224b4ab194690456174402085d70157526c05540498456175c36e86d50dc601cc00e80cb0cb2363402480d501ca0ba451081fb14924254754962523b503960d682b322fa02aa06ac22b0bae1b7437191450e622f8c8c28dfb015709841bf80aa8093088c02440cb845617442ea8073001a0e5400e941f0a7e00cc49686010196187435e862511a646146018fe2819717fca0f801d01aa460c510886b019638a206ac29b064d032e00e8a49212a3aa47c296250a5e0b8c0a28fc31dce05f4442402d8b9242547548f85005a0514142825d1f8d012674e801d0092419c7d7810120c901ce00683b5001e056c0399061001a3a747bd814706ca00e2039c00f0192558c0398d851bce02040ad82310586033c00683b308520dc45478261254d01ce06495630a820034a2e892d00e63fc2064c3b5001902be14680a2815b065414840a3920608d41038f1681430c740024095844604b40bc40159442574445c400d801a028400a400d8e1a0032035c317000901863198004806f00dc1cd404b9cde514c13b8060802b00540ad800d023e1c3201fd49b0009005600a800d012a00fc025804f00b2032c18580fe809f29141858a7a80970074025800d012a09d401f804f212d00fe01f800d012a09d400a91bb049601aa01fc04b002a0074051803f1f06044c099403f8c7200fc00240a38146012c82040a3801a554c04a804b002a028c0568f8d18060b14a8e805910ce455a056d553003a362440d8096814700fc0028d890586289402c8309148902560258ea9003a3b1410a82191d160b7406d404b801a012c098406b80d6032c0178205039a48942e087cb278e2094027829d2aa60682035c059148a54d4532404b801a012c31b404f8b1a0a5c02c80fe809700540aa804b2a3a0e347f6828d2855012e1b882ed002a00341c082c3019e055402580c900b2291437c81d12a6a0cfc54787c51df61e346dd404b8586033c0aa87430e8a1fb43c68d9104360444547403f89d60c3c5714015846200348b1804b002a06840a4827f050e039c2e183e11e8a03fc0ba803f0146065c0578205012a468c176831d0632)))) (q (q (ReplayFast.packedGroup 6 0x2425487031eae045c363808705fa08c40038c911b2a025a01dc00d010e0004a0f803b0462008c74782dd2a9202e407b8165042a37f201dc00d283e056c043815500e63a3c01c8365019100c631c8004804b0554011c023003e1e4c5464023803e008c0008007004a00ac4f180390002001c0328a97145d00ae001802f000e0ca437b92c7230212a43a38079000600bc0038a332516279a012c02f00061a044ff859d1126224401c8001072a050402289fd0c120d944fc805b241d007e0118395000e00940178003003e00ec4ff8a051122224c1948141097600c4180802a8077000c0178039000e00ec19486f702324b1c8c0803d03ba27a44f080871a26029201ec02f0006382c4f3403b8006170c01780a914ea16343788041005d007e00380250006170c01780a90046007c01d803d14ea1bc42c680419bc2278a01ed5ed000600bc01c800706521bdc96391810952361427289e080770bb4001802f072a27fc502889111260ca40a080318dee02a419784bb1bde00ac39f80312c25007e3848003000e00bc0548023072a0cbc1a381c1003e05044ff8a051122224c37b84bb0dd645bc015873f2c26037c018c81d02ce021404180c311f1007e38483470346001c00185c3005e00e4000801f13c608244f4960f0a4a01f4254808100f5007e384865f0c7a0d1c0d283b90382000c0178001000e021c0188a750b1a0c540208f29003e28ba018c02f010e001c6ca8e0b095227840528d851d550096702803102e200c401d8121018e056c07a8315004a531a01dc031004605fa018c0230062001c2e18ba103420ae42e640318062007c1638023072a001c01e803b028212ec122802b8b8602a4b07873f1b2a46042c2802b103a455454a8227008e4644954805e8077076401d805787c2039a01dc58d0b86000405481d31c16583c01d806306ca249c829826a807b1bdc2e181d9175203fc05481d311ce4b1c8c08d0704d6169c4934031806202cc5d44031800e008c018803d16ca00f41f08ad4807b001c72681410dee12ec180816702b603d447c4031a2664534648803d03422e840fc8031162900f60608d1d18d2324c5d180a9024e4bc43cc8077162d00c68ba92532539008e0118e590061008e387823922e206a2003c0a7000d007608e9060800f0554003803d003a015c18c8317000a008c0748aad0dee3814508859f2bda03f45f483d31779008e02b8e050046001c176803d13d6275c0f8926f005d008e00e8007062e001402b8709007a167c32f86490046121c83082b716422a6c0c78e0b0439008e0ef8aa302a2382c5944007807a0174068800707e20552003c061007a0174340802301a201b400281550e120d1c85881a300fe001c0f8808b13d5001e002802301a211bc3a780070c9d01fe0d38141154a12b4a5c823a80f71d3c31788d50a3614848d892b080db00f402e8d8501a1018601e805d01a24db40aa405d8046055401e80570e1203a403d936d068e1bdc5568a11034a0ee42cf8bbd17d236142439281000900f607d8bcd003a082c0d78b2b007a0bb418c8aa717e60714043940f0cae02345f58be124b62f7201ec05d01f62f3400e801f1656082c0008aa7010e3ca41878315000a03c404f803c80bb2cac07d8bcd003a06bc000858d0b1e03c401e8a9717b9015e5f8805d00d900f60368bf28047055400ec07f0046007401e89eb00c2458caa78b211656031c598823302821d8425d805680c301fc011801d007a01b459580c7166208cc0a083fd019d00f64f59553000223840a082ed1656031c119816700ba1bdc90280e309b22c9a00ec02300fe0184aa9801d1c0a01745f8401daaa6007401781f11416275c01e82fd243212a40714061a2c6008c030802f03e2282c5088e0b13ad01868b18e0500da2fc2011c023020201848b18bf28203008c03080f12aa62fc207bd0611c523a7400780e481e3458c46f8bf281d3237c0914061827a018401ec03d00d9018646f859f00462fa4243865d2bda41845de82b700c1008e03f832b0d02199c8b1800101d21bc4011858d05fe03dc06881cf082e1c2400683950b3e197432f860f0c7a227443a886f1b0a20941d185bf02020d9419280f1212904065ed954d041d03de03f802305fe458c07486f10cce0cac07b8709001a197432f860f0c7a227443783a30b822f84553820b05fe16343788001011a421c5ee842f17d503de8b18bf08047050403f916301d22cac18088c51186008c11940e9835e03442cf865d03be183c2438a67034d033e11c8b2680ff2f240db828b00fe00045e280cf1796045c31580e905da19c4aa584a9153a486459140e9953a045c176807f178a0a2c07b8b22819f0a2c03f8bc5153a107c591407fa2c6554c5e58a9d177e06dc1459283121e2f02036c0d117f101760aa81bf007a0524aa9800103b2238455582ed165e486425484b9095e45f40ad805d17be2fb400780cf126100f60a49553007a00140369139037e283c5558b2f0dee03f4006830f010e03a4a8e81ab097222fc5f68bdf016a182497a406d9556052450781bf0dee00f400280fd0b322f9c07d8bcf0e062cbc18780e9035612e45f68bdf0ce201b201ec27301f60524aa980010d0206fc5e78501007a2f7c2558b2f0b1e01fa07dc33902a903de0db81771785034607b823301a20f8411d40f781ee) (ReplayFast.packedGroup 6 0x3e007865d0d46512a007c003000a56b41a2802b231a1974a3295ed0cbe512ca0f85fd0c8e27ec00980171aba35fc025800b818e170c5bd88cb119a27d41948096800b000c8b1800300560004002800b001e004446f80d30b86039c7a280cd02e90046001802b000a002c001800f000200340118011002a163400c941f0cba015a00ccdfd0039005607780fe802303bc069400f81de0682005c003000a00ac000802901de002c01181cb002a003c05081710dee4b1c53e8010801f000c011800f002a00a400081cb02e22c742c6887905de03940a581f700da03da00ac0291629003e0148b15023205c2005c00d000b002c001802b000a008c09e800101de005400792c111ba236c03c8019175202843818031094e1ae200cc003018e008c1ca814101f200da007c003018e0054077802b000a008c05480b505b6003a00ac0ef17410016002800b81de0912002c003005603bc00281d901aa002a002c0051742280c06380cb03ca002446680e100a5003e06380cb03ca2374029400b800601fc09e802b018e170c0548ba10dee074caa68d6d019602648e880b5103a07942b6852b053e45543db83e30a9e152c023800b119a0242005c0030056031c2e191550a9e011c3db81e500fe03645d482ed00d623745b2806702a5002602c8245018e02a404c8ba0800f095c42f803a8007002400380032aa60c448e4805102b656b4211800a800700040798009000e00541ca800322fa056cad6941f001e3814005861f248a1c548d280b300be00645aa400b801e0024ad68007062201a484a805f0016018c03080dd0749005600080f30012001c09e800d02b60504ad6941f001e197400a809b012a30a402a4015800e056ca0f865d001235d428b8529001e1a8cad6800d01e604f48d680151aa20434a8e8d5d16aa02e474e94fb00ee00cc0708043004d005617680092b5a1c3402e4009807e001e00495ad000e0ed4006809d20c253ec5bf4007801256b432e941f076a003400390611d3a53ec01e4007801a519446f865d01e606ec00a93d32c66001c05680930845005605b80830569002600a8021008a03cc004801b01de0e540018073005a507c00e805b00a900b60398e9d072a02ac9488112802b008407980092aa60052010c0450012006c0778003004200b4a0f801d00b64102016c01b005a003c9488b87076a1164a31402d803a1d2c01c402181e60024077937b00924dec21380bc801301141ca80f3000200b4001800900e60084a0f801d00aa00c40c44021800200b40228003001203cc03980ef1d3a0e5401080ab015e044a010c001005a0114001800901e603bc000807300420ed41b284590962044c7894021872a00740278054801300b40778009283e0074501400981de00b48308001008a000c03280f3006a0024807861f015e00840ac8113014a46ec78f403581de00b483092c1008a0004001806500f23a741ca80f3175212042548035003a01ec03a844f08b2023423d8137010e029c02685ef212a412c8f88908806b17dc4ff402d81de03cc0168001008a000c00c8041011646ea016c07901de32d402280f3018e09149bd8ba12a3a021401692c106e2508440e87ed1b222e3c474837b013e00d2022c00d01de01f45bf800d26f6011474e407d81e600b46de8fed00fa092a016c0650112023403c80850162366c01a809f005a029a022c045140502fe02c8a028137108c2e582831c7d025e2b280528127026c04b8093050209240dc409399b60c1c18289e880c3420c0498f1a80173f147dd800b1dcd015674e909500c23c240849048800b0154002402584460092003cbb5000d005600a800680e701cc0034049800e012400240238446008a00fc223003d006600c8006812b0254003406984e601a205dc223018902e613980be806b00d400240b384e60bda058c92d000d029e53f8006814b254c00340a384e60de204dc2730135027e1038006813b09cc961409784e628aa046c0bb000d022eae880048113240c0024087972e0012042d45d0009020e13993de80ff1e4c002407d84b2001203dc293000901e60f5800480ef080c0034075821e0012036c299000901960f4800480c73c8c840800b2141018674e90952092464c81e80b101b5017e78490952092002c81e400380062a32019cf0b20a200cc7d6400380be237c0aa955305da0c6c0f58299051a028c0ad800326f6010616180291449000e0ad955311be055400e802f0082466421480030052279a001d5530005010600e8efb00c20204039804080c301d400e800280bf47241da80050532056c075401d803a3dea001c00313f10176006924a80b7554c0c44003800600bc01c89f301da27fa02acd8524a1011602c8244804b04f40aa80250b6501060178003287e27ca01ec0e513e900ee0e5832f01520b5201bcdef1046214488d881d22aa1bc42e180d72c2e02a48ba9363045214ac2a593e91e0a1e0a014c029001a0154039800f02aa130400f402b8462001a014c0550076000401480211b1900a601d800d013a00a40aa803707360d9c7f24029801a00a418e8a8c805300ec00086c7001a00f401482fd061e00143c98a2f046200aa014c0090952045c34088e10052022201ec03b0e06000435c86c7001a0e54043803d212a04f40b28231001e506c63e81b1069e38a201ec03b0002)) (q (ReplayFast.packedGroup 3 0x56b404092e1170d001e001802b015200240638007022e4db45d1818300e22812003c0030e1200ac0048343001e191c003816105e61974001862b1b6a060a003c9fb000d003e2cd8002800f02a406380070c562e8c0838098800f000c38480a90002031c79c9551000e026405a81070d9a0b6c05d400780062e8c5bd89ff18ca0c6402c800680130024005c01100090026001800b001e00ac01292510011002e001800f0016050434080050056007caf5846e8017000c002800f02820c4c9b68709005656b432f842313f6002a007c0052b5a0ed400780052b5a1c345bf400980160024501400f800a003c008d5ad0769) (q (ReplayFast.packedGroup 2 0x95c0028009000e237c13640098006008c2cf813d2bda050c05183da800f000c384815d0002095c00281870d9e00bc0ec914d05e6023c6da40018016000c00085b30006001c01580a9018e49445d08099017e2dfa000c003000e0d0c7358003000e00ac05480010012031c0028ba902822e8413d80b500de) (ReplayFast.packedGroup 0 0x160034001916300020914001802b0002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31695 : (runProg 6 (evenMask 217) (s31695,get4 s31695 0) p31695).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1.H1 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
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
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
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
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z736 := (m.upC 14 0 [10, 30] (by decide))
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
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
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
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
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
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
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
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2521 := (m.upC 48 0 [56, 32] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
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
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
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
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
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
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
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
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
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
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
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
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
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
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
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
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4041 := (m.poolC true [7, 59] [16] 0 0 (by decide))
  have Z4043 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4057 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4059 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4109 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4111 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4125 := (m.poolC true [13, 21] [16] 0 0 (by decide))
  have Z4127 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4153 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4253 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4255 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4257 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4259 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4273 := (m.poolC true [21, 35] [16] 0 0 (by decide))
  have Z4275 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4277 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4279 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4301 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4303 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4305 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4307 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4413 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4415 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4731 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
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
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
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
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6249 := (m.poolC false [18, 29] [30] 0 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6324 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6465 := (m.poolC false [27, 39] [30] 0 0 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6506 := (m.poolC false [29, 39] [30] 1 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6634 := (m.poolC false [39, 43] [30] 1 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [18, 27, 40] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [18, 29, 40] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [20, 24, 45] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [24, 29, 40] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  intro h40 h60 h78 h82 h84 h86 h88 h92 h104 h106 h108
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u20 := (R u84 Z970 84)
  have u83 := (R u88 (R u84 (R u82 Z997 82) 84) 88)
  have u68 := (R u88 (R u84 (R u82 Z1008 82) 84) 88)
  have u116 := (R u88 (R u84 (R u82 Z1009 82) 84) 88)
  have u24 := (R u88 Z1182 88)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have good : Claims4 f s31695 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3716,(R Z7458 u116 116),(R u1 Z3 1)⟩,⟨Z1049,(R Z4949 u86 86),Z1049,Z1049⟩,⟨Z1957,Z5518,Z1957,Z1957⟩,⟨(R u113 Z2947 113),(R (R Z6543 u40 40) u104 104),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z247,Z3886,(R Z7692 u108 108),Z247⟩,⟨Z1300,(R (R Z5075 u78 78) u86 86),Z1300,Z1300⟩,⟨(R Z2240 u108 108),Z5669,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3177,(R (R (R Z6776 u68 68) u83 83) u116 116),Z3177,Z3177⟩⟩,⟨⟨(R Z481 u42 42),Z4560,(R Z7836 u108 108),(R Z481 u42 42)⟩,⟨Z1510,(R Z5167 u78 78),Z1510,Z1510⟩,⟨(R (R Z2505 u104 104) u108 108),(R Z5812 u60 60),(R (R Z2505 u104 104) u108 108),(R (R Z2505 u104 104) u108 108)⟩,⟨(R u127 Z3293 127),(R (R Z6964 u40 40) u104 104),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨Z691,Z4804,Z691,Z691⟩,⟨Z1800,(R Z5381 u86 86),Z1800,Z1800⟩,⟨Z2750,(R (R Z6143 u40 40) u104 104),Z2750,Z2750⟩,⟨Z3517,Z7119,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3760,Z7584,(R u65 Z28 65)⟩,⟨(R (R Z1102 u18 18) u24 24),Z4982,(R (R Z1102 u18 18) u24 24),(R (R Z1102 u18 18) u24 24)⟩,⟨(R Z2002 u40 40),Z5543,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨Z2995,(R (R (R Z6634 u40 40) u104 104) u108 108),Z2995,Z2995⟩⟩,⟨⟨(R (R Z299 u78 78) u86 86),Z4108,(R Z7725 u108 108),(R (R Z299 u78 78) u86 86)⟩,⟨(R Z1337 u92 92),(R Z5093 u78 78),(R Z1337 u92 92),(R Z1337 u92 92)⟩,⟨Z2343,(R Z5715 u60 60),Z2343,Z2343⟩,⟨Z3210,(R (R Z6825 u68 68) u92 92),Z3210,Z3210⟩⟩,⟨⟨(R u15 Z518 15),Z4684,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R Z1548 u86 86),(R Z5314 u86 86),(R Z1548 u86 86),(R Z1548 u86 86)⟩,⟨(R u113 Z2534 113),(R Z5862 u60 60),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3325,Z6986,Z3325,Z3325⟩⟩,⟨⟨(R u15 Z741 15),(R Z4836 u60 60),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1828,(R (R Z5413 u60 60) u86 86),Z1828,Z1828⟩,⟨Z2781,(R Z6272 u83 83),Z2781,Z2781⟩,⟨Z3559,(R Z7163 u108 108),Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z3810,(R (R (R Z7636 u40 40) u92 92) u104 104),(R u82 (R u65 Z71 65) 82)⟩,⟨(R u88 Z1228 88),Z5008,(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨(R u106 Z2113 106),(R Z5582 u60 60),(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨(R u63 Z3037 63),Z6668,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z353,(R Z4188 u78 78),(R (R Z7750 u40 40) u104 104),Z353⟩,⟨(R (R Z1418 u20 20) u60 60),(R Z5114 u78 78),(R (R Z1418 u20 20) u60 60),(R (R Z1418 u20 20) u60 60)⟩,⟨(R Z2370 u42 42),Z5751,(R Z2370 u42 42),(R Z2370 u42 42)⟩,⟨Z3229,(R (R (R Z6865 u40 40) u68 68) u104 104),Z3229,Z3229⟩⟩,⟨⟨Z569,Z4740,Z569,Z569⟩,⟨(R Z1631 u24 24),(R Z5335 u86 86),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u113 (R u82 Z2577 82) 113),(R Z6000 u68 68),(R u113 (R u82 Z2577 82) 113),(R u113 (R u82 Z2577 82) 113)⟩,⟨Z3380,Z7007,Z3380,Z3380⟩⟩,⟨⟨Z758,Z4879,Z758,Z758⟩,⟨Z1892,Z5445,Z1892,Z1892⟩,⟨(R u63 Z2814 63),Z6408,(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3613,(R (R Z7348 u83 83) u108 108),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),Z3847,(R (R (R (R Z7668 u40 40) u92 92) u104 104) u108 108),(R Z166 u20 20)⟩,⟨Z1268,Z5028,Z1268,Z1268⟩,⟨(R (R u106 Z2184 106) u108 108),Z5624,(R (R u106 Z2184 106) u108 108),(R (R u106 Z2184 106) u108 108)⟩,⟨(R (R (R Z3123 u92 92) u108 108) u116 116),(R Z6727 u68 68),(R (R (R Z3123 u92 92) u108 108) u116 116),(R (R (R Z3123 u92 92) u108 108) u116 116)⟩⟩,⟨⟨(R u1 Z426 1),Z4348,Z7806,(R u1 Z426 1)⟩,⟨Z1491,(R Z5145 u78 78),Z1491,Z1491⟩,⟨(R u63 (R u15 Z2417 15) 63),Z5780,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3256 127),Z6899,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z618,(R (R Z4766 u60 60) u78 78),Z618,Z618⟩,⟨(R Z1736 u42 42),(R Z5359 u86 86),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R Z2670 u20 20),(R (R Z6074 u40 40) u104 104),(R Z2670 u20 20),(R Z2670 u20 20)⟩,⟨Z3452,Z7032,Z3452,Z3452⟩⟩,⟨⟨(R u79 Z794 79),(R Z4916 u78 78),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z1923,Z5484,Z1923,Z1923⟩,⟨(R (R Z2882 u24 24) u40 40),(R (R Z6476 u92 92) u108 108),(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩,⟨Z3663,Z7419,Z3663,Z3663⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3729,(R (R (R Z7471 u40 40) u104 104) u116 116),(R u1 Z7 1)⟩,⟨Z1069,Z4956,Z1069,Z1069⟩,⟨Z1967,Z5524,Z1967,Z1967⟩,⟨(R u113 Z2956 113),Z6556,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z262,Z4036,(R Z7702 u116 116),Z262⟩,⟨(R Z1310 u18 18),(R (R Z5079 u78 78) u86 86),(R Z1310 u18 18),(R Z1310 u18 18)⟩,⟨Z2251,(R Z5678 u60 60),Z2251,Z2251⟩,⟨Z3191,(R Z6784 u68 68),Z3191,Z3191⟩⟩,⟨⟨(R Z485 u42 42),Z4580,(R Z485 u42 42),(R Z485 u42 42)⟩,⟨Z1514,(R Z5179 u78 78),Z1514,Z1514⟩,⟨(R u49 Z2514 49),(R Z5826 u60 60),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3297 127),(R Z6971 u92 92),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨Z695,(R Z4811 u60 60),Z695,Z695⟩,⟨Z1811,(R Z5389 u86 86),Z1811,Z1811⟩,⟨Z2764,Z6156,Z2764,Z2764⟩,⟨Z3524,(R Z7123 u108 108),Z3524,Z3524⟩⟩⟩,⟨⟨⟨Z35,Z3764,(R (R Z7590 u40 40) u104 104),Z35⟩,⟨(R Z1154 u24 24),(R Z4989 u60 60),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R Z2027 u104 104),Z5555,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨Z3002,(R (R Z6640 u40 40) u104 104),Z3002,Z3002⟩⟩,⟨⟨(R u15 Z308 15),(R Z4116 u60 60),(R Z7730 u116 116),(R u15 Z308 15)⟩,⟨Z1356,(R Z5099 u78 78),Z1356,Z1356⟩,⟨Z2348,(R Z5723 u60 60),Z2348,Z2348⟩,⟨Z3216,(R (R (R Z6832 u40 40) u68 68) u104 104),Z3216,Z3216⟩⟩,⟨⟨(R u79 Z539 79),(R Z4704 u60 60),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5321 u86 86),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2541,(R Z5866 u60 60),Z2541,Z2541⟩,⟨Z3333,Z6990,Z3333,Z3333⟩⟩,⟨⟨(R u79 Z745 79),Z4851,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1838,(R (R Z5417 u60 60) u86 86),Z1838,Z1838⟩,⟨Z2791,(R Z6292 u83 83),Z2791,Z2791⟩,⟨Z3575,(R (R (R Z7325 u40 40) u83 83) u104 104),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3817,(R Z7641 u92 92),(R u1 Z92 1)⟩,⟨Z1238,Z5012,Z1238,Z1238⟩,⟨Z2135,(R Z5586 u60 60),Z2135,Z2135⟩,⟨(R u127 Z3051 127),Z6696,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),(R Z4259 u86 86),Z7757,(R (R Z376 u24 24) u40 40)⟩,⟨Z1452,(R Z5127 u78 78),Z1452,Z1452⟩,⟨Z2376,Z5757,Z2376,Z2376⟩,⟨(R u63 Z3238 63),(R (R (R Z6875 u68 68) u108 108) u116 116),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z581,Z4746,Z581,Z581⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5339 u86 86),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2597 49),(R (R Z6012 u68 68) u108 108),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3397,Z7014,Z3397,Z3397⟩⟩,⟨⟨(R u15 Z762 15),(R Z4896 u60 60),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1897,(R Z5452 u60 60),Z1897,Z1897⟩,⟨(R u127 Z2837 127),(R (R Z6424 u40 40) u104 104),(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3617,(R (R (R Z7355 u40 40) u83 83) u104 104),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3861,(R (R (R Z7672 u40 40) u92 92) u104 104),(R u1 Z201 1)⟩,⟨(R Z1282 u81 81),Z5047,(R Z1282 u81 81),(R Z1282 u81 81)⟩,⟨(R (R u106 Z2188 106) u108 108),Z5649,(R (R u106 Z2188 106) u108 108),(R (R u106 Z2188 106) u108 108)⟩,⟨(R u63 Z3137 63),(R Z6733 u68 68),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u65 Z440 65),Z4408,(R (R (R Z7820 u40 40) u104 104) u116 116),(R u65 Z440 65)⟩,⟨Z1497,(R Z5152 u78 78),Z1497,Z1497⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z5784 u60 60),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3260 127),(R Z6922 u83 83),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4786 u86 86),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u106 Z1753 106),(R Z5363 u86 86),(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨Z2700,Z6086,Z2700,Z2700⟩,⟨Z3458,Z7036,Z3458,Z3458⟩⟩,⟨⟨(R u84 (R u82 Z904 82) 84),(R Z4920 u78 78),(R u84 (R u82 Z904 82) 84),(R u84 (R u82 Z904 82) 84)⟩,⟨Z1931,Z5498,Z1931,Z1931⟩,⟨(R u88 Z2889 88),Z6504,(R u88 Z2889 88),(R u88 Z2889 88)⟩,⟨Z3670,(R (R Z7429 u92 92) u108 108),Z3670,Z3670⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3739,Z7488,(R u1 Z18 1)⟩,⟨(R (R Z1074 u81 81) u86 86),Z4965,(R (R Z1074 u81 81) u86 86),(R (R Z1074 u81 81) u86 86)⟩,⟨(R Z1971 u104 104),(R Z5530 u60 60),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R (R Z2986 u42 42) u60 60),Z6596,(R (R Z2986 u42 42) u60 60),(R (R Z2986 u42 42) u60 60)⟩⟩,⟨⟨Z272,(R Z4057 u86 86),(R (R (R Z7713 u40 40) u104 104) u108 108),Z272⟩,⟨Z1321,(R (R Z5084 u78 78) u86 86),Z1321,Z1321⟩,⟨(R (R Z2266 u42 42) u60 60),(R Z5703 u60 60),(R (R Z2266 u42 42) u60 60),(R (R Z2266 u42 42) u60 60)⟩,⟨Z3197,(R Z6807 u68 68),Z3197,Z3197⟩⟩,⟨⟨Z499,Z4608,Z499,Z499⟩,⟨Z1518,(R Z5186 u78 78),Z1518,Z1518⟩,⟨(R u49 Z2524 49),(R Z5833 u60 60),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3316,(R (R Z6977 u92 92) u108 108),Z3316,Z3316⟩⟩,⟨⟨(R u15 Z728 15),Z4816,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1815,(R Z5404 u86 86),Z1815,Z1815⟩,⟨Z2771,(R (R Z6248 u83 83) u92 92),Z2771,Z2771⟩,⟨Z3533,(R Z7134 u116 116),Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3773,(R (R (R Z7613 u40 40) u104 104) u108 108),(R u1 Z40 1)⟩,⟨(R u88 (R u84 Z1213 84) 88),Z4999,(R u88 (R u84 Z1213 84) 88),(R u88 (R u84 Z1213 84) 88)⟩,⟨Z2096,Z5561,Z2096,Z2096⟩,⟨Z3006,(R (R Z6646 u40 40) u104 104),Z3006,Z3006⟩⟩,⟨⟨(R u79 Z328 79),(R Z4152 u78 78),Z7739,(R u79 Z328 79)⟩,⟨(R Z1390 u92 92),(R Z5104 u78 78),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2356,Z5739,Z2356,Z2356⟩,⟨Z3221,(R Z6837 u68 68),Z3221,Z3221⟩⟩,⟨⟨(R u79 Z550 79),Z4720,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5326 u86 86),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2546 49),(R Z5872 u60 60),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3352,(R (R Z6994 u40 40) u104 104),Z3352,Z3352⟩⟩,⟨⟨(R u79 Z749 79),Z4858,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R (R (R Z1868 u68 68) u108 108) u116 116),Z5427,(R (R (R Z1868 u68 68) u108 108) u116 116),(R (R (R Z1868 u68 68) u108 108) u116 116)⟩,⟨(R Z2801 u86 86),(R (R Z6322 u40 40) u104 104),(R Z2801 u86 86),(R Z2801 u86 86)⟩,⟨Z3585,(R (R Z7337 u83 83) u92 92),Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R (R Z139 u68 68) u83 83),Z3829,(R (R Z7649 u92 92) u116 116),(R (R Z139 u68 68) u83 83)⟩,⟨Z1254,(R Z5019 u60 60),Z1254,Z1254⟩,⟨(R u106 Z2170 106),Z5599,(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨(R u127 Z3062 127),(R (R Z6715 u68 68) u83 83),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u88 Z382 88),(R Z4279 u86 86),(R (R (R Z7777 u40 40) u104 104) u108 108),(R u88 Z382 88)⟩,⟨Z1469,(R Z5134 u78 78),Z1469,Z1469⟩,⟨Z2382,Z5764,Z2382,Z2382⟩,⟨(R u127 Z3248 127),(R (R Z6882 u68 68) u116 116),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z590,Z4750,Z590,Z590⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5348 u86 86),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2610 49),(R Z6040 u83 83),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3413,(R (R (R Z7019 u40 40) u104 104) u116 116),Z3413,Z3413⟩⟩,⟨⟨(R u15 Z766 15),(R Z4901 u60 60),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1906,Z5464,Z1906,Z1906⟩,⟨(R u127 Z2847 127),Z6444,(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3632,(R (R (R (R Z7380 u40 40) u83 83) u104 104) u116 116),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3874,(R (R Z7682 u92 92) u116 116),(R u65 Z225 65)⟩,⟨(R Z1287 u81 81),Z5051,(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨Z2212,Z5653,Z2212,Z2212⟩,⟨(R u127 Z3153 127),(R Z6739 u68 68),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u65 Z452 65),Z4456,(R (R (R Z7825 u40 40) u104 104) u108 108),(R u65 Z452 65)⟩,⟨Z1502,(R Z5156 u78 78),Z1502,Z1502⟩,⟨(R Z2476 u40 40),(R Z5788 u60 60),(R Z2476 u40 40),(R Z2476 u40 40)⟩,⟨(R u63 Z3266 63),(R Z6930 u83 83),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 Z657 79),(R Z4793 u86 86),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1765,(R Z5370 u86 86),Z1765,Z1765⟩,⟨(R u113 Z2727 113),Z6100,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3465,(R Z7077 u108 108),Z3465,Z3465⟩⟩,⟨⟨(R Z938 u20 20),(R Z4940 u86 86),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1941,(R Z5504 u60 60),Z1941,Z1941⟩,⟨(R u49 Z2920 49),Z6512,(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3684,(R (R Z7437 u40 40) u104 104),Z3684,Z3684⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3747,Z7578,(R u65 Z23 65)⟩,⟨Z1096,Z4975,Z1096,Z1096⟩,⟨Z1975,Z5538,Z1975,Z1975⟩,⟨(R Z2990 u42 42),(R Z6612 u108 108),(R Z2990 u42 42),(R Z2990 u42 42)⟩⟩,⟨⟨(R Z295 u78 78),Z4088,(R (R Z7717 u40 40) u104 104),(R Z295 u78 78)⟩,⟨(R u82 Z1331 82),(R Z5088 u78 78),(R u82 Z1331 82),(R u82 Z1331 82)⟩,⟨Z2319,(R Z5707 u60 60),Z2319,Z2319⟩,⟨Z3201,(R (R Z6815 u68 68) u116 116),Z3201,Z3201⟩⟩,⟨⟨(R Z506 u78 78),Z4636,(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1530,(R (R Z5190 u60 60) u78 78),Z1530,Z1530⟩,⟨(R u113 Z2528 113),Z5857,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3320,(R Z6981 u92 92),Z3320,Z3320⟩⟩,⟨⟨(R u15 Z735 15),Z4822,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1821,(R Z5409 u86 86),Z1821,Z1821⟩,⟨Z2776,(R Z6260 u83 83),Z2776,Z2776⟩,⟨Z3542,(R (R Z7154 u40 40) u104 104),Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z3795,(R (R Z7617 u40 40) u104 104),(R u82 (R u65 Z67 65) 82)⟩,⟨(R u88 Z1217 88),Z5003,(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨(R Z2107 u42 42),Z5578,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u106 Z3010 106),(R (R Z6651 u40 40) u104 104),(R u106 Z3010 106),(R u106 Z3010 106)⟩⟩,⟨⟨(R u79 Z341 79),(R Z4168 u78 78),Z7744,(R u79 Z341 79)⟩,⟨Z1400,(R Z5110 u78 78),Z1400,Z1400⟩,⟨Z2363,Z5747,Z2363,Z2363⟩,⟨Z3225,(R (R (R Z6849 u40 40) u68 68) u104 104),Z3225,Z3225⟩⟩,⟨⟨(R u79 Z557 79),(R Z4733 u78 78),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1606,(R Z5330 u86 86),Z1606,Z1606⟩,⟨(R u113 Z2573 113),(R Z5980 u68 68),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3359,(R Z6998 u116 116),Z3359,Z3359⟩⟩,⟨⟨(R u79 Z753 79),(R Z4866 u60 60),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1873,Z5440,Z1873,Z1873⟩,⟨(R Z2805 u86 86),Z6336,(R Z2805 u86 86),(R Z2805 u86 86)⟩,⟨Z3591,(R (R Z7342 u83 83) u92 92),Z3591,Z3591⟩⟩⟩,⟨⟨⟨Z159,Z3837,(R Z7663 u92 92),Z159⟩,⟨Z1262,Z5024,Z1262,Z1262⟩,⟨(R u106 Z2180 106),Z5614,(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R (R Z3119 u92 92) u116 116),(R Z6721 u68 68),(R (R Z3119 u92 92) u116 116),(R (R Z3119 u92 92) u116 116)⟩⟩,⟨⟨(R u1 Z408 1),(R Z4303 u86 86),(R (R Z7799 u40 40) u104 104),(R u1 Z408 1)⟩,⟨Z1479,(R Z5138 u78 78),Z1479,Z1479⟩,⟨(R u106 Z2391 106),Z5776,(R u106 Z2391 106),(R u106 Z2391 106)⟩,⟨(R u127 Z3252 127),Z6891,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R (R Z614 u92 92) u108 108),(R Z4757 u78 78),(R (R Z614 u92 92) u108 108),(R (R Z614 u92 92) u108 108)⟩,⟨Z1712,(R Z5352 u86 86),Z1712,Z1712⟩,⟨Z2653,Z6058,Z2653,Z2653⟩,⟨Z3420,(R Z7027 u108 108),Z3420,Z3420⟩⟩,⟨⟨(R u79 Z790 79),(R Z4909 u78 78),(R u79 Z790 79),(R u79 Z790 79)⟩,⟨Z1918,Z5472,Z1918,Z1918⟩,⟨Z2855,(R (R (R Z6465 u40 40) u92 92) u104 104),Z2855,Z2855⟩,⟨Z3639,(R (R Z7396 u83 83) u116 116),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3880,(R Z7687 u92 92),(R u65 Z237 65)⟩,⟨Z1292,Z5055,Z1292,Z1292⟩,⟨Z2235,Z5660,Z2235,Z2235⟩,⟨(R u127 Z3164 127),(R Z6746 u68 68),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z465,(R Z4508 u60 60),(R (R Z7829 u40 40) u104 104),Z465⟩,⟨Z1506,(R Z5161 u78 78),Z1506,Z1506⟩,⟨(R (R Z2501 u104 104) u108 108),Z5806,(R (R Z2501 u104 104) u108 108),(R (R Z2501 u104 104) u108 108)⟩,⟨(R u63 Z3273 63),Z6945,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z676,(R Z4798 u86 86),Z676,Z676⟩,⟨Z1796,(R Z5376 u86 86),Z1796,Z1796⟩,⟨(R u113 Z2738 113),Z6128,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3501,(R Z7107 u92 92),Z3501,Z3501⟩⟩,⟨⟨Z1025,(R Z4944 u86 86),Z1025,Z1025⟩,⟨(R Z1948 u40 40),(R Z5508 u60 60),(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨Z2935,Z6532,Z2935,Z2935⟩,⟨Z3699,Z7444,Z3699,Z3699⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3719,(R (R Z7461 u40 40) u104 104),(R u1 Z4 1)⟩,⟨Z1063,(R (R Z4950 u60 60) u86 86),Z1063,Z1063⟩,⟨Z1958,(R Z5519 u60 60),Z1958,Z1958⟩,⟨(R u113 Z2952 113),(R (R Z6544 u40 40) u104 104),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z249,Z3976,Z7695,Z249⟩,⟨Z1301,(R (R Z5076 u78 78) u86 86),Z1301,Z1301⟩,⟨Z2241,(R Z5670 u60 60),Z2241,Z2241⟩,⟨Z3182,(R (R Z6781 u68 68) u92 92),Z3182,Z3182⟩⟩,⟨⟨(R Z482 u42 42),Z4572,Z7842,(R Z482 u42 42)⟩,⟨Z1511,(R Z5168 u78 78),Z1511,Z1511⟩,⟨(R u49 Z2509 49),Z5813,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3294 127),(R Z6966 u108 108),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨Z692,Z4807,Z692,Z692⟩,⟨Z1801,(R Z5386 u86 86),Z1801,Z1801⟩,⟨Z2753,(R (R Z6144 u40 40) u104 104),Z2753,Z2753⟩,⟨Z3519,Z7120,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3761,(R Z7585 u116 116),(R u65 Z30 65)⟩,⟨Z1129,Z4985,Z1129,Z1129⟩,⟨Z2015,Z5548,Z2015,Z2015⟩,⟨(R u106 Z2997 106),(R (R (R Z6635 u40 40) u104 104) u108 108),(R u106 Z2997 106),(R u106 Z2997 106)⟩⟩,⟨⟨Z300,Z4109,(R Z7726 u108 108),Z300⟩,⟨Z1341,(R Z5096 u78 78),Z1341,Z1341⟩,⟨Z2344,Z5716,Z2344,Z2344⟩,⟨Z3211,(R (R (R Z6826 u68 68) u92 92) u116 116),Z3211,Z3211⟩⟩,⟨⟨(R u15 Z519 15),(R Z4688 u60 60),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R (R Z1550 u78 78) u86 86),(R Z5315 u86 86),(R (R Z1550 u78 78) u86 86),(R (R Z1550 u78 78) u86 86)⟩,⟨(R u113 Z2535 113),Z5863,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3326,(R Z6987 u108 108),Z3326,Z3326⟩⟩,⟨⟨(R u79 Z742 79),(R Z4847 u60 60),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1832,(R Z5414 u86 86),Z1832,Z1832⟩,⟨Z2782,(R (R Z6276 u83 83) u108 108),Z2782,Z2782⟩,⟨Z3560,(R Z7165 u108 108),Z3560,Z3560⟩⟩⟩,⟨⟨⟨Z88,Z3813,(R (R Z7638 u92 92) u108 108),Z88⟩,⟨(R u88 (R Z1232 u86 86) 88),Z5009,(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,⟨(R u106 Z2115 106),Z5583,(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨(R u127 Z3045 127),Z6672,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z354,(R Z4253 u86 86),(R (R (R Z7751 u40 40) u104 104) u116 116),Z354⟩,⟨(R (R Z1419 u20 20) u60 60),(R Z5118 u78 78),(R (R Z1419 u20 20) u60 60),(R (R Z1419 u20 20) u60 60)⟩,⟨(R Z2373 u42 42),(R Z5752 u60 60),(R Z2373 u42 42),(R Z2373 u42 42)⟩,⟨(R u63 Z3234 63),(R (R (R (R Z6866 u40 40) u68 68) u104 104) u116 116),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z577,Z4741,Z577,Z577⟩,⟨(R u88 Z1646 88),(R Z5336 u86 86),(R u88 Z1646 88),(R u88 Z1646 88)⟩,⟨Z2594,(R (R (R Z6002 u40 40) u68 68) u104 104),Z2594,Z2594⟩,⟨Z3392,(R (R Z7009 u40 40) u104 104),Z3392,Z3392⟩⟩,⟨⟨(R u15 Z759 15),(R Z4881 u60 60),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1893,Z5449,Z1893,Z1893⟩,⟨(R u63 Z2815 63),Z6412,(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3614,(R Z7349 u83 83),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R Z167 u20 20),Z3848,(R (R (R Z7669 u40 40) u92 92) u104 104),(R Z167 u20 20)⟩,⟨Z1273,Z5033,Z1273,Z1273⟩,⟨(R (R u106 Z2185 106) u108 108),(R Z5630 u60 60),(R (R u106 Z2185 106) u108 108),(R (R u106 Z2185 106) u108 108)⟩,⟨Z3124,(R (R Z6728 u68 68) u116 116),Z3124,Z3124⟩⟩,⟨⟨Z429,Z4356,Z7813,Z429⟩,⟨Z1494,(R (R Z5146 u60 60) u78 78),Z1494,Z1494⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z5781 u60 60),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3257 127),(R Z6919 u83 83),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u15 Z619 15),(R Z4767 u78 78),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R Z1737 u42 42),(R Z5360 u86 86),(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R (R Z2671 u20 20) u60 60),(R (R Z6075 u40 40) u104 104),(R (R Z2671 u20 20) u60 60),(R (R Z2671 u20 20) u60 60)⟩,⟨Z3454,Z7033,Z3454,Z3454⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z4917 u78 78),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1924,(R Z5486 u60 60),Z1924,Z1924⟩,⟨(R (R Z2883 u24 24) u40 40),(R Z6480 u92 92),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩,⟨Z3665,(R Z7423 u92 92),Z3665,Z3665⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3730,(R (R Z7472 u40 40) u104 104),(R u1 Z8 1)⟩,⟨(R (R Z1070 u81 81) u86 86),Z4962,(R (R Z1070 u81 81) u86 86),(R (R Z1070 u81 81) u86 86)⟩,⟨Z1968,Z5527,Z1968,Z1968⟩,⟨(R u113 Z2958 113),Z6564,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z263,(R Z4041 u60 60),(R (R Z7705 u40 40) u104 104),Z263⟩,⟨(R Z1314 u18 18),(R (R Z5080 u78 78) u86 86),(R Z1314 u18 18),(R Z1314 u18 18)⟩,⟨Z2260,(R Z5700 u60 60),Z2260,Z2260⟩,⟨Z3194,(R (R (R Z6786 u40 40) u68 68) u104 104),Z3194,Z3194⟩⟩,⟨⟨Z488,(R Z4584 u60 60),Z488,Z488⟩,⟨Z1515,(R (R Z5181 u60 60) u78 78),Z1515,Z1515⟩,⟨(R u49 Z2515 49),Z5829,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3298 127),(R Z6972 u92 92),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨Z696,Z4813,Z696,Z696⟩,⟨Z1812,(R Z5392 u86 86),Z1812,Z1812⟩,⟨Z2767,Z6164,Z2767,Z2767⟩,⟨Z3525,Z7126,Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3765,(R Z7594 u116 116),(R u1 Z36 1)⟩,⟨(R u88 Z1159 88),Z4991,(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R Z2028 u104 104),Z5556,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u106 Z3003 106),(R (R (R Z6642 u40 40) u104 104) u116 116),(R u106 Z3003 106),(R u106 Z3003 106)⟩⟩,⟨⟨(R u15 Z309 15),Z4120,Z7732,(R u15 Z309 15)⟩,⟨Z1364,(R (R Z5100 u60 60) u78 78),Z1364,Z1364⟩,⟨Z2350,Z5724,Z2350,Z2350⟩,⟨Z3217,(R (R Z6834 u68 68) u108 108),Z3217,Z3217⟩⟩,⟨⟨(R u79 Z543 79),Z4708,(R u79 Z543 79),(R u79 Z543 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5323 u86 86),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2542 49),(R Z5868 u60 60),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3335,Z6991,Z3335,Z3335⟩⟩,⟨⟨(R u79 Z746 79),Z4855,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R (R (R Z1865 u104 104) u108 108) u116 116),Z5422,(R (R (R Z1865 u104 104) u108 108) u116 116),(R (R (R Z1865 u104 104) u108 108) u116 116)⟩,⟨Z2793,Z6308,Z2793,Z2793⟩,⟨Z3578,(R (R Z7332 u83 83) u92 92),Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3823,(R Z7642 u92 92),(R u1 Z104 1)⟩,⟨Z1239,Z5013,Z1239,Z1239⟩,⟨(R u106 Z2167 106),Z5588,(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨(R u127 Z3056 127),Z6700,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R Z4273 u86 86),Z7764,(R (R Z377 u24 24) u40 40)⟩,⟨Z1465,(R Z5128 u78 78),Z1465,Z1465⟩,⟨Z2377,Z5758,Z2377,Z2377⟩,⟨(R u63 Z3241 63),(R (R Z6876 u68 68) u108 108),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z585,Z4747,Z585,Z585⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5341 u86 86),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2598 49),(R Z6024 u68 68),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3399,(R (R Z7016 u40 40) u104 104),Z3399,Z3399⟩⟩,⟨⟨(R u15 Z763 15),Z4898,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1899,Z5453,Z1899,Z1899⟩,⟨(R u127 Z2840 127),Z6428,(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3618,(R (R (R Z7370 u40 40) u83 83) u104 104),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3866,(R (R Z7675 u92 92) u116 116),(R u1 Z211 1)⟩,⟨(R Z1283 u81 81),Z5048,(R Z1283 u81 81),(R Z1283 u81 81)⟩,⟨Z2189,(R Z5650 u60 60),Z2189,Z2189⟩,⟨(R u63 Z3140 63),(R (R Z6736 u68 68) u92 92),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4413 u60 60),(R (R Z7822 u40 40) u104 104),(R u65 Z441 65)⟩,⟨Z1499,(R Z5153 u78 78),Z1499,Z1499⟩,⟨(R u127 (R u79 Z2446 79) 127),Z5785,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3261 127),(R (R (R Z6925 u40 40) u83 83) u104 104),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u15 Z630 15),(R Z4788 u86 86),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R u106 Z1755 106),(R Z5364 u86 86),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u49 Z2706 49),Z6088,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3460,(R (R (R Z7061 u40 40) u83 83) u104 104),Z3460,Z3460⟩⟩,⟨⟨(R u84 (R u82 Z905 82) 84),(R Z4937 u86 86),(R u84 (R u82 Z905 82) 84),(R u84 (R u82 Z905 82) 84)⟩,⟨Z1932,Z5499,Z1932,Z1932⟩,⟨(R u88 Z2900 88),(R (R Z6506 u40 40) u104 104),(R u88 Z2900 88),(R u88 Z2900 88)⟩,⟨Z3672,(R Z7432 u92 92),Z3672,Z3672⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3742,(R Z7567 u92 92),(R u65 Z19 65)⟩,⟨Z1084,Z4969,Z1084,Z1084⟩,⟨(R Z1972 u104 104),Z5531,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R Z2987 u60 60),(R (R Z6603 u40 40) u104 104),(R Z2987 u60 60),(R Z2987 u60 60)⟩⟩,⟨⟨Z277,(R Z4059 u86 86),(R (R Z7714 u40 40) u104 104),Z277⟩,⟨(R u82 Z1322 82),(R (R Z5085 u78 78) u86 86),(R u82 Z1322 82),(R u82 Z1322 82)⟩,⟨(R (R Z2268 u42 42) u60 60),Z5704,(R (R Z2268 u42 42) u60 60),(R (R Z2268 u42 42) u60 60)⟩,⟨Z3198,(R Z6808 u68 68),Z3198,Z3198⟩⟩,⟨⟨(R u106 Z500 106),(R Z4616 u60 60),(R u106 Z500 106),(R u106 Z500 106)⟩,⟨Z1519,(R Z5187 u78 78),Z1519,Z1519⟩,⟨(R u113 Z2525 113),Z5853,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3317,(R Z6978 u92 92),Z3317,Z3317⟩⟩,⟨⟨(R u15 Z730 15),Z4817,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1817,(R Z5405 u86 86),Z1817,Z1817⟩,⟨Z2773,(R Z6249 u83 83),Z2773,Z2773⟩,⟨Z3536,(R Z7142 u116 116),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3774,(R (R Z7614 u40 40) u104 104),(R u1 Z42 1)⟩,⟨(R u88 (R u84 Z1214 84) 88),(R Z5000 u60 60),(R u88 (R u84 Z1214 84) 88),(R u88 (R u84 Z1214 84) 88)⟩,⟨Z2102,(R Z5564 u60 60),Z2102,Z2102⟩,⟨(R u106 Z3007 106),(R (R Z6647 u40 40) u104 104),(R u106 Z3007 106),(R u106 Z3007 106)⟩⟩,⟨⟨(R u79 Z331 79),(R Z4153 u78 78),(R (R Z7741 u40 40) u104 104),(R u79 Z331 79)⟩,⟨(R (R Z1392 u83 83) u92 92),(R Z5105 u78 78),(R (R Z1392 u83 83) u92 92),(R (R Z1392 u83 83) u92 92)⟩,⟨Z2357,(R Z5741 u60 60),Z2357,Z2357⟩,⟨Z3222,(R Z6839 u68 68),Z3222,Z3222⟩⟩,⟨⟨(R u79 Z551 79),(R Z4724 u60 60),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5327 u86 86),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2547 49),(R Z5956 u68 68),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3353,Z6995,Z3353,Z3353⟩⟩,⟨⟨(R u79 Z750 79),Z4859,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R (R (R (R Z1869 u68 68) u104 104) u108 108) u116 116),Z5428,(R (R (R (R Z1869 u68 68) u104 104) u108 108) u116 116),(R (R (R (R Z1869 u68 68) u104 104) u108 108) u116 116)⟩,⟨(R Z2802 u86 86),(R (R Z6323 u40 40) u104 104),(R Z2802 u86 86),(R Z2802 u86 86)⟩,⟨Z3586,(R (R Z7339 u83 83) u92 92),Z3586,Z3586⟩⟩⟩,⟨⟨⟨Z146,Z3830,(R Z7650 u92 92),Z146⟩,⟨Z1256,Z5020,Z1256,Z1256⟩,⟨(R u106 Z2171 106),Z5605,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u127 Z3063 127),(R Z6718 u68 68),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u88 Z393 88),(R Z4292 u86 86),(R (R (R Z7779 u40 40) u104 104) u116 116),(R u88 Z393 88)⟩,⟨Z1470,(R Z5135 u78 78),Z1470,Z1470⟩,⟨(R u106 Z2385 106),Z5765,(R u106 Z2385 106),(R u106 Z2385 106)⟩,⟨(R u127 Z3249 127),(R Z6885 u83 83),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z591,(R (R Z4752 u78 78) u86 86),Z591,Z591⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5349 u86 86),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2632 113),Z6044,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3415,(R (R Z7020 u40 40) u104 104),Z3415,Z3415⟩⟩,⟨⟨(R u15 Z767 15),(R Z4903 u60 60),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1911,Z5465,Z1911,Z1911⟩,⟨(R u127 Z2849 127),Z6448,(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3633,(R (R (R Z7381 u40 40) u83 83) u104 104),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3875,(R Z7683 u92 92),(R u65 Z226 65)⟩,⟨Z1288,(R Z5052 u60 60),Z1288,Z1288⟩,⟨Z2214,Z5654,Z2214,Z2214⟩,⟨(R u127 Z3154 127),(R (R (R Z6741 u40 40) u68 68) u104 104),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z455,(R Z4464 u60 60),(R (R (R Z7826 u40 40) u104 104) u108 108),Z455⟩,⟨Z1503,(R Z5157 u78 78),Z1503,Z1503⟩,⟨Z2477,Z5802,Z2477,Z2477⟩,⟨(R u63 Z3267 63),(R Z6931 u83 83),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u79 Z658 79),(R Z4795 u86 86),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1770,(R (R Z5371 u60 60) u86 86),Z1770,Z1770⟩,⟨(R u113 Z2731 113),(R Z6108 u83 83),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3467,(R (R Z7100 u40 40) u104 104),Z3467,Z3467⟩⟩,⟨⟨(R Z940 u20 20),(R Z4941 u86 86),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1942,Z5505,Z1942,Z1942⟩,⟨(R u49 Z2921 49),Z6518,(R u49 Z2921 49),(R u49 Z2921 49)⟩,⟨Z3686,(R Z7439 u108 108),Z3686,Z3686⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3756,(R (R Z7581 u40 40) u104 104),(R u65 Z24 65)⟩,⟨(R (R Z1097 u18 18) u24 24),Z4976,(R (R Z1097 u18 18) u24 24),(R (R Z1097 u18 18) u24 24)⟩,⟨(R Z1976 u104 104),Z5539,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R (R Z2991 u42 42) u60 60),Z6628,(R (R Z2991 u42 42) u60 60),(R (R Z2991 u42 42) u60 60)⟩⟩,⟨⟨(R Z296 u86 86),Z4092,Z7722,(R Z296 u86 86)⟩,⟨(R u82 Z1332 82),(R Z5089 u78 78),(R u82 Z1332 82),(R u82 Z1332 82)⟩,⟨Z2328,Z5711,Z2328,Z2328⟩,⟨Z3202,(R (R Z6818 u68 68) u92 92),Z3202,Z3202⟩⟩,⟨⟨Z512,(R Z4644 u60 60),Z512,Z512⟩,⟨Z1533,(R Z5191 u78 78),Z1533,Z1533⟩,⟨(R u113 Z2530 113),(R Z5858 u60 60),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3321,Z6982,Z3321,Z3321⟩⟩,⟨⟨(R u15 Z736 15),Z4823,(R u15 Z736 15),(R u15 Z736 15)⟩,⟨Z1822,(R (R Z5410 u60 60) u86 86),Z1822,Z1822⟩,⟨Z2777,(R Z6264 u83 83),Z2777,Z2777⟩,⟨Z3543,(R (R (R Z7155 u40 40) u104 104) u116 116),Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3797,(R Z7625 u108 108),(R u65 Z68 65)⟩,⟨(R u88 (R u84 Z1225 84) 88),Z5004,(R u88 (R u84 Z1225 84) 88),(R u88 (R u84 Z1225 84) 88)⟩,⟨(R Z2108 u42 42),(R Z5579 u60 60),(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨Z3013,(R (R Z6652 u40 40) u104 104),Z3013,Z3013⟩⟩,⟨⟨(R u79 Z343 79),(R Z4172 u78 78),(R Z7745 u116 116),(R u79 Z343 79)⟩,⟨Z1406,(R Z5111 u78 78),Z1406,Z1406⟩,⟨Z2364,(R Z5748 u60 60),Z2364,Z2364⟩,⟨Z3226,(R Z6854 u68 68),Z3226,Z3226⟩⟩,⟨⟨Z562,(R Z4735 u86 86),Z562,Z562⟩,⟨(R Z1627 u24 24),(R Z5331 u86 86),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u113 (R u82 Z2574 82) 113),(R (R Z5984 u68 68) u92 92),(R u113 (R u82 Z2574 82) 113),(R u113 (R u82 Z2574 82) 113)⟩,⟨Z3372,Z6999,Z3372,Z3372⟩⟩,⟨⟨(R u79 Z754 79),Z4867,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1874,(R Z5441 u60 60),Z1874,Z1874⟩,⟨Z2806,Z6344,Z2806,Z2806⟩,⟨Z3594,(R Z7343 u83 83),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3842,(R (R Z7664 u92 92) u116 116),(R Z162 u20 20)⟩,⟨Z1264,Z5025,Z1264,Z1264⟩,⟨(R u106 Z2181 106),(R Z5615 u60 60),(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨(R (R Z3120 u92 92) u108 108),(R Z6722 u68 68),(R (R Z3120 u92 92) u108 108),(R (R Z3120 u92 92) u108 108)⟩⟩,⟨⟨(R u1 Z411 1),(R (R Z4305 u60 60) u86 86),(R (R (R Z7800 u40 40) u104 104) u116 116),(R u1 Z411 1)⟩,⟨Z1480,(R Z5139 u78 78),Z1480,Z1480⟩,⟨(R Z2398 u78 78),(R Z5777 u60 60),(R Z2398 u78 78),(R Z2398 u78 78)⟩,⟨(R u127 Z3253 127),(R (R Z6894 u40 40) u104 104),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R (R (R Z615 u68 68) u92 92) u108 108),(R Z4758 u78 78),(R (R (R Z615 u68 68) u92 92) u108 108),(R (R (R Z615 u68 68) u92 92) u108 108)⟩,⟨(R Z1733 u42 42),(R Z5353 u86 86),(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨Z2659,Z6060,Z2659,Z2659⟩,⟨Z3434,(R (R Z7028 u108 108) u116 116),Z3434,Z3434⟩⟩,⟨⟨(R u79 Z791 79),(R Z4910 u78 78),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨Z1919,Z5475,Z1919,Z1919⟩,⟨Z2859,(R (R (R Z6466 u40 40) u92 92) u104 104),Z2859,Z2859⟩,⟨Z3641,(R Z7397 u83 83),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3881,Z7688,(R u65 Z238 65)⟩,⟨Z1294,(R Z5056 u60 60),Z1294,Z1294⟩,⟨(R Z2236 u108 108),(R Z5661 u60 60),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u127 Z3165 127),(R (R (R Z6767 u68 68) u83 83) u92 92),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z470,Z4516,(R (R (R Z7830 u40 40) u104 104) u116 116),Z470⟩,⟨Z1507,(R Z5162 u78 78),Z1507,Z1507⟩,⟨(R (R Z2502 u104 104) u108 108),Z5807,(R (R Z2502 u104 104) u108 108),(R (R Z2502 u104 104) u108 108)⟩,⟨(R u63 Z3274 63),(R Z6959 u92 92),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨Z688,Z4799,Z688,Z688⟩,⟨Z1797,(R Z5378 u86 86),Z1797,Z1797⟩,⟨(R u113 Z2739 113),Z6132,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3503,(R (R (R Z7111 u40 40) u92 92) u104 104),Z3503,Z3503⟩⟩,⟨⟨Z1038,(R Z4946 u86 86),Z1038,Z1038⟩,⟨(R Z1950 u40 40),Z5511,(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R u113 Z2940 113),Z6536,(R u113 Z2940 113),(R u113 Z2940 113)⟩,⟨Z3701,(R (R Z7446 u40 40) u104 104),Z3701,Z3701⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3725,(R (R (R Z7469 u40 40) u104 104) u108 108),(R u1 Z5 1)⟩,⟨Z1064,(R Z4951 u86 86),Z1064,Z1064⟩,⟨Z1959,Z5521,Z1959,Z1959⟩,⟨(R u113 Z2953 113),Z6548,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z258,Z4012,Z7696,Z258⟩,⟨Z1304,(R (R Z5077 u78 78) u86 86),Z1304,Z1304⟩,⟨Z2247,Z5671,Z2247,Z2247⟩,⟨Z3185,(R Z6782 u68 68),Z3185,Z3185⟩⟩,⟨⟨(R Z483 u42 42),Z4576,(R Z7849 u116 116),(R Z483 u42 42)⟩,⟨Z1512,(R (R Z5170 u60 60) u78 78),Z1512,Z1512⟩,⟨(R u49 Z2510 49),(R Z5814 u60 60),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3295 127),(R Z6968 u116 116),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨Z693,Z4809,Z693,Z693⟩,⟨Z1808,(R Z5387 u86 86),Z1808,Z1808⟩,⟨Z2755,Z6148,Z2755,Z2755⟩,⟨Z3521,(R (R Z7121 u40 40) u104 104),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3762,Z7586,(R u65 Z32 65)⟩,⟨(R Z1151 u24 24),Z4987,(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨(R Z2024 u104 104),Z5550,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨Z2998,(R (R (R Z6636 u40 40) u104 104) u108 108),Z2998,Z2998⟩⟩,⟨⟨(R u15 Z302 15),Z4111,(R Z7727 u116 116),(R u15 Z302 15)⟩,⟨Z1343,(R Z5097 u78 78),Z1343,Z1343⟩,⟨Z2345,Z5721,Z2345,Z2345⟩,⟨Z3212,(R (R Z6827 u68 68) u92 92),Z3212,Z3212⟩⟩,⟨⟨(R u15 Z524 15),Z4692,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R (R Z1551 u78 78) u86 86),(R Z5317 u86 86),(R (R Z1551 u78 78) u86 86),(R (R Z1551 u78 78) u86 86)⟩,⟨(R u113 Z2537 113),(R Z5864 u60 60),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3327,Z6988,Z3327,Z3327⟩⟩,⟨⟨(R u79 Z743 79),Z4849,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1833,(R (R Z5415 u60 60) u86 86),Z1833,Z1833⟩,⟨Z2787,(R Z6280 u83 83),Z2787,Z2787⟩,⟨Z3566,(R Z7296 u83 83),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3814,(R Z7639 u92 92),(R u1 Z90 1)⟩,⟨Z1235,(R Z5010 u60 60),Z1235,Z1235⟩,⟨(R u106 Z2116 106),(R Z5584 u60 60),(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨(R u127 Z3049 127),(R Z6684 u108 108),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z364,(R Z4255 u86 86),(R (R Z7752 u40 40) u104 104),Z364⟩,⟨(R (R Z1420 u20 20) u60 60),(R (R Z5125 u60 60) u78 78),(R (R Z1420 u20 20) u60 60),(R (R Z1420 u20 20) u60 60)⟩,⟨(R Z2374 u42 42),Z5755,(R Z2374 u42 42),(R Z2374 u42 42)⟩,⟨(R u63 Z3235 63),(R (R (R Z6867 u40 40) u68 68) u104 104),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z579,Z4742,Z579,Z579⟩,⟨(R u88 Z1647 88),(R Z5337 u86 86),(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨(R u49 Z2595 49),(R (R (R Z6003 u40 40) u68 68) u104 104),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3393,Z7010,Z3393,Z3393⟩⟩,⟨⟨(R u15 Z760 15),(R Z4892 u60 60),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1894,Z5450,Z1894,Z1894⟩,⟨(R u63 Z2826 63),(R (R Z6422 u40 40) u104 104),(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3615,(R Z7351 u83 83),Z3615,Z3615⟩⟩⟩,⟨⟨⟨Z194,Z3849,(R (R (R (R Z7670 u40 40) u92 92) u104 104) u116 116),Z194⟩,⟨Z1274,(R Z5034 u60 60),Z1274,Z1274⟩,⟨(R (R u106 Z2186 106) u108 108),Z5639,(R (R u106 Z2186 106) u108 108),(R (R u106 Z2186 106) u108 108)⟩,⟨(R u63 Z3127 63),(R Z6729 u68 68),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u65 Z434 65),Z4384,(R (R (R Z7818 u40 40) u104 104) u108 108),(R u65 Z434 65)⟩,⟨Z1495,(R Z5147 u78 78),Z1495,Z1495⟩,⟨(R u63 (R u15 Z2421 15) 63),Z5782,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3258 127),(R (R Z6920 u83 83) u92 92),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u15 Z620 15),(R Z4784 u86 86),(R u15 Z620 15),(R u15 Z620 15)⟩,⟨(R u106 Z1749 106),(R (R Z5361 u60 60) u86 86),(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R (R Z2672 u20 20) u60 60),(R (R Z6076 u40 40) u104 104),(R (R Z2672 u20 20) u60 60),(R (R Z2672 u20 20) u60 60)⟩,⟨Z3455,(R Z7034 u116 116),Z3455,Z3455⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z4918 u78 78),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1929,Z5496,Z1929,Z1929⟩,⟨(R (R Z2884 u24 24) u40 40),(R Z6492 u92 92),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩,⟨Z3666,(R Z7424 u92 92),Z3666,Z3666⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3733,(R (R Z7473 u40 40) u104 104),(R u1 Z9 1)⟩,⟨(R (R Z1071 u81 81) u86 86),Z4963,(R (R Z1071 u81 81) u86 86),(R (R Z1071 u81 81) u86 86)⟩,⟨Z1969,Z5528,Z1969,Z1969⟩,⟨Z2961,Z6568,Z2961,Z2961⟩⟩,⟨⟨Z267,(R Z4043 u60 60),Z7706,Z267⟩,⟨(R u82 Z1319 82),(R (R Z5082 u78 78) u86 86),(R u82 Z1319 82),(R u82 Z1319 82)⟩,⟨(R (R Z2263 u42 42) u60 60),Z5701,(R (R Z2263 u42 42) u60 60),(R (R Z2263 u42 42) u60 60)⟩,⟨Z3195,(R (R Z6788 u68 68) u108 108),Z3195,Z3195⟩⟩,⟨⟨(R u106 Z489 106),Z4588,(R u106 Z489 106),(R u106 Z489 106)⟩,⟨Z1516,(R Z5183 u78 78),Z1516,Z1516⟩,⟨(R u49 Z2518 49),(R Z5830 u60 60),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3299 127),(R Z6974 u92 92),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨Z697,Z4814,Z697,Z697⟩,⟨Z1813,(R Z5393 u86 86),Z1813,Z1813⟩,⟨Z2768,(R Z6236 u83 83),Z2768,Z2768⟩,⟨Z3528,Z7128,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3767,(R Z7602 u116 116),(R u1 Z37 1)⟩,⟨(R u88 Z1165 88),Z4992,(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨Z2029,(R Z5557 u60 60),Z2029,Z2029⟩,⟨Z3004,(R (R (R Z6643 u40 40) u104 104) u116 116),Z3004,Z3004⟩⟩,⟨⟨(R u15 Z317 15),(R (R Z4125 u78 78) u86 86),Z7733,(R u15 Z317 15)⟩,⟨(R (R Z1388 u83 83) u92 92),(R Z5101 u78 78),(R (R Z1388 u83 83) u92 92),(R (R Z1388 u83 83) u92 92)⟩,⟨Z2351,Z5727,Z2351,Z2351⟩,⟨Z3218,(R Z6835 u68 68),Z3218,Z3218⟩⟩,⟨⟨(R u79 Z544 79),Z4712,(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5324 u86 86),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2543 49),(R Z5869 u60 60),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3341,Z6992,Z3341,Z3341⟩⟩,⟨⟨(R u79 Z747 79),Z4856,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R (R (R Z1866 u68 68) u104 104) u108 108),Z5423,(R (R (R Z1866 u68 68) u104 104) u108 108),(R (R (R Z1866 u68 68) u104 104) u108 108)⟩,⟨Z2796,Z6312,Z2796,Z2796⟩,⟨Z3581,(R (R Z7333 u83 83) u92 92),Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3826,(R Z7644 u92 92),(R u65 Z127 65)⟩,⟨Z1242,Z5017,Z1242,Z1242⟩,⟨(R u106 Z2168 106),(R Z5596 u60 60),(R u106 Z2168 106),(R u106 Z2168 106)⟩,⟨(R u127 Z3057 127),Z6712,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),(R Z4275 u86 86),(R Z7766 u116 116),(R (R Z378 u24 24) u40 40)⟩,⟨Z1467,(R Z5129 u78 78),Z1467,Z1467⟩,⟨(R u106 Z2379 106),(R Z5759 u60 60),(R u106 Z2379 106),(R u106 Z2379 106)⟩,⟨(R u63 Z3244 63),(R (R Z6878 u68 68) u116 116),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨Z587,Z4748,Z587,Z587⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5342 u86 86),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2607 49),(R Z6028 u68 68),(R u49 Z2607 49),(R u49 Z2607 49)⟩,⟨Z3410,(R (R (R Z7017 u40 40) u104 104) u108 108),Z3410,Z3410⟩⟩,⟨⟨(R u15 Z764 15),(R Z4899 u60 60),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1900,Z5460,Z1900,Z1900⟩,⟨(R u127 Z2841 127),(R Z6432 u108 108),(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3619,(R (R (R (R Z7378 u40 40) u83 83) u104 104) u108 108),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3868,(R (R (R Z7679 u92 92) u108 108) u116 116),(R u1 Z213 1)⟩,⟨(R Z1285 u81 81),(R Z5049 u60 60),(R Z1285 u81 81),(R Z1285 u81 81)⟩,⟨Z2191,Z5651,Z2191,Z2191⟩,⟨(R u127 Z3151 127),(R Z6737 u68 68),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4415 u60 60),(R (R (R Z7823 u40 40) u104 104) u108 108),(R u65 Z446 65)⟩,⟨Z1500,(R Z5154 u78 78),Z1500,Z1500⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z5786 u60 60),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3263 127),(R (R Z6927 u83 83) u108 108),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4789 u86 86),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u106 Z1756 106),(R Z5365 u86 86),(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨(R u49 Z2707 49),(R Z6092 u116 116),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3463,(R Z7070 u92 92),Z3463,Z3463⟩⟩,⟨⟨(R u84 (R u82 Z906 82) 84),(R Z4938 u86 86),(R u84 (R u82 Z906 82) 84),(R u84 (R u82 Z906 82) 84)⟩,⟨Z1933,(R Z5501 u60 60),Z1933,Z1933⟩,⟨(R (R Z2906 u104 104) u116 116),(R (R Z6507 u40 40) u104 104),(R (R Z2906 u104 104) u116 116),(R (R Z2906 u104 104) u116 116)⟩,⟨Z3680,(R Z7433 u92 92),Z3680,Z3680⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3745,(R (R (R Z7571 u40 40) u92 92) u104 104),(R u65 Z20 65)⟩,⟨Z1085,Z4970,Z1085,Z1085⟩,⟨(R Z1973 u104 104),Z5532,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R (R Z2988 u42 42) u60 60),(R (R Z6604 u40 40) u104 104),(R (R Z2988 u42 42) u60 60),(R (R Z2988 u42 42) u60 60)⟩⟩,⟨⟨Z286,Z4064,(R (R (R Z7715 u40 40) u104 104) u116 116),Z286⟩,⟨(R u82 Z1323 82),(R (R (R Z5086 u60 60) u78 78) u86 86),(R u82 Z1323 82),(R u82 Z1323 82)⟩,⟨Z2300,(R Z5705 u60 60),Z2300,Z2300⟩,⟨Z3199,(R Z6809 u68 68),Z3199,Z3199⟩⟩,⟨⟨(R u106 Z501 106),Z4620,(R u106 Z501 106),(R u106 Z501 106)⟩,⟨Z1520,(R (R Z5188 u60 60) u78 78),Z1520,Z1520⟩,⟨(R u113 Z2526 113),(R Z5855 u60 60),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3318,(R (R Z6979 u92 92) u116 116),Z3318,Z3318⟩⟩,⟨⟨(R u15 Z731 15),Z4818,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1818,(R (R Z5406 u60 60) u86 86),Z1818,Z1818⟩,⟨Z2774,(R Z6252 u83 83),Z2774,Z2774⟩,⟨Z3538,(R (R Z7145 u40 40) u104 104),Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3793,(R (R (R Z7615 u40 40) u104 104) u116 116),(R u1 Z44 1)⟩,⟨(R u88 (R u84 Z1215 84) 88),Z5001,(R u88 (R u84 Z1215 84) 88),(R u88 (R u84 Z1215 84) 88)⟩,⟨(R Z2104 u42 42),Z5565,(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R u106 Z3008 106),(R (R Z6648 u40 40) u104 104),(R u106 Z3008 106),(R u106 Z3008 106)⟩⟩,⟨⟨(R u79 Z335 79),(R Z4155 u78 78),Z7742,(R u79 Z335 79)⟩,⟨Z1395,(R Z5106 u78 78),Z1395,Z1395⟩,⟨Z2358,Z5743,Z2358,Z2358⟩,⟨Z3223,(R (R (R Z6841 u40 40) u68 68) u104 104),Z3223,Z3223⟩⟩,⟨⟨(R u79 Z555 79),(R Z4731 u60 60),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5328 u86 86),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2549 49),(R Z5960 u68 68),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3355,(R Z6996 u108 108),Z3355,Z3355⟩⟩,⟨⟨(R u79 Z751 79),Z4862,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R (R (R (R Z1870 u68 68) u104 104) u108 108) u116 116),(R Z5429 u60 60),(R (R (R (R Z1870 u68 68) u104 104) u108 108) u116 116),(R (R (R (R Z1870 u68 68) u104 104) u108 108) u116 116)⟩,⟨(R Z2803 u86 86),(R (R Z6324 u40 40) u104 104),(R Z2803 u86 86),(R Z2803 u86 86)⟩,⟨Z3587,(R (R (R Z7340 u83 83) u92 92) u116 116),Z3587,Z3587⟩⟩⟩,⟨⟨⟨Z152,Z3831,(R (R (R Z7653 u40 40) u92 92) u104 104),Z152⟩,⟨Z1259,Z5021,Z1259,Z1259⟩,⟨(R u106 Z2172 106),(R Z5606 u60 60),(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨Z3068,(R (R Z6719 u68 68) u92 92),Z3068,Z3068⟩⟩,⟨⟨(R (R Z401 u68 68) u104 104),(R Z4300 u86 86),(R Z7794 u116 116),(R (R Z401 u68 68) u104 104)⟩,⟨Z1471,(R (R Z5136 u60 60) u78 78),Z1471,Z1471⟩,⟨(R u106 Z2386 106),(R Z5766 u60 60),(R u106 Z2386 106),(R u106 Z2386 106)⟩,⟨(R u127 Z3250 127),Z6888,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R (R Z612 u68 68) u92 92),(R Z4753 u78 78),(R (R Z612 u68 68) u92 92),(R (R Z612 u68 68) u92 92)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5350 u60 60) u86 86),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2634 113),Z6052,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3417,(R (R Z7021 u40 40) u104 104),Z3417,Z3417⟩⟩,⟨⟨(R u15 Z768 15),(R (R Z4905 u78 78) u86 86),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1913,Z5470,Z1913,Z1913⟩,⟨(R u127 Z2850 127),(R Z6452 u92 92),(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3635,(R (R (R Z7382 u40 40) u83 83) u104 104),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3878,(R Z7684 u92 92),(R u65 Z227 65)⟩,⟨Z1289,Z5053,Z1289,Z1289⟩,⟨Z2215,Z5655,Z2215,Z2215⟩,⟨(R u127 Z3162 127),(R Z6744 u68 68),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z459,Z4492,(R (R (R Z7827 u40 40) u104 104) u116 116),Z459⟩,⟨Z1504,(R Z5159 u78 78),Z1504,Z1504⟩,⟨(R Z2478 u40 40),Z5803,(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨(R u63 Z3268 63),(R Z6934 u92 92),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u79 Z659 79),(R Z4796 u86 86),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1785,(R Z5372 u86 86),Z1785,Z1785⟩,⟨(R u113 Z2732 113),Z6112,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3498,(R Z7102 u108 108),Z3498,Z3498⟩⟩,⟨⟨(R Z941 u20 20),(R Z4942 u86 86),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1943,(R Z5506 u60 60),Z1943,Z1943⟩,⟨(R u49 Z2927 49),Z6520,(R u49 Z2927 49),(R u49 Z2927 49)⟩,⟨Z3688,(R Z7441 u116 116),Z3688,Z3688⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3758,Z7582,(R u65 Z25 65)⟩,⟨(R (R Z1098 u18 18) u24 24),(R Z4977 u60 60),(R (R Z1098 u18 18) u24 24),(R (R Z1098 u18 18) u24 24)⟩,⟨Z1977,(R Z5540 u60 60),Z1977,Z1977⟩,⟨Z2992,(R (R Z6631 u40 40) u104 104),Z2992,Z2992⟩⟩,⟨⟨(R (R Z297 u78 78) u86 86),Z4100,(R Z7723 u108 108),(R (R Z297 u78 78) u86 86)⟩,⟨Z1333,(R Z5090 u78 78),Z1333,Z1333⟩,⟨Z2330,Z5713,Z2330,Z2330⟩,⟨Z3203,(R (R (R (R Z6822 u40 40) u68 68) u92 92) u104 104),Z3203,Z3203⟩⟩,⟨⟨(R u15 Z513 15),Z4676,(R u15 Z513 15),(R u15 Z513 15)⟩,⟨Z1539,(R (R Z5192 u60 60) u78 78),Z1539,Z1539⟩,⟨(R u113 Z2531 113),Z5859,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3323,Z6983,Z3323,Z3323⟩⟩,⟨⟨(R u15 Z738 15),(R Z4824 u60 60),(R u15 Z738 15),(R u15 Z738 15)⟩,⟨Z1826,(R Z5411 u86 86),Z1826,Z1826⟩,⟨Z2778,(R (R (R Z6266 u40 40) u83 83) u104 104),Z2778,Z2778⟩,⟨Z3553,(R (R Z7156 u40 40) u104 104),Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z3799,(R Z7633 u92 92),(R u82 (R u65 Z69 65) 82)⟩,⟨(R u88 (R u84 Z1226 84) 88),Z5006,(R u88 (R u84 Z1226 84) 88),(R u88 (R u84 Z1226 84) 88)⟩,⟨(R u106 Z2110 106),Z5580,(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨Z3018,(R Z6656 u108 108),Z3018,Z3018⟩⟩,⟨⟨(R u79 Z344 79),(R Z4176 u78 78),(R (R Z7748 u40 40) u104 104),(R u79 Z344 79)⟩,⟨(R Z1415 u20 20),(R Z5112 u78 78),(R Z1415 u20 20),(R Z1415 u20 20)⟩,⟨Z2368,Z5749,Z2368,Z2368⟩,⟨Z3227,(R (R (R Z6856 u40 40) u68 68) u104 104),Z3227,Z3227⟩⟩,⟨⟨Z565,Z4736,Z565,Z565⟩,⟨Z1629,(R Z5332 u86 86),Z1629,Z1629⟩,⟨(R u113 Z2575 113),(R Z5988 u68 68),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3375,Z7001,Z3375,Z3375⟩⟩,⟨⟨(R u79 Z755 79),(R Z4874 u60 60),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1879,Z5442,Z1879,Z1879⟩,⟨(R u63 Z2808 63),Z6348,(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3595,(R (R (R Z7346 u40 40) u83 83) u104 104),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3843,(R Z7665 u92 92),(R Z164 u20 20)⟩,⟨Z1265,Z5026,Z1265,Z1265⟩,⟨(R u106 Z2182 106),Z5616,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R (R (R Z3121 u92 92) u108 108) u116 116),(R (R (R Z6724 u40 40) u68 68) u104 104),(R (R (R Z3121 u92 92) u108 108) u116 116),(R (R (R Z3121 u92 92) u108 108) u116 116)⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4307 u60 60) u86 86),(R (R Z7801 u40 40) u104 104),(R u1 Z414 1)⟩,⟨Z1481,(R Z5140 u78 78),Z1481,Z1481⟩,⟨Z2401,Z5778,Z2401,Z2401⟩,⟨(R u127 Z3254 127),(R Z6896 u108 108),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R (R (R Z616 u68 68) u92 92) u108 108),(R Z4759 u78 78),(R (R (R Z616 u68 68) u92 92) u108 108),(R (R (R Z616 u68 68) u92 92) u108 108)⟩,⟨(R Z1734 u42 42),(R Z5354 u86 86),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R Z2668 u60 60),Z6064,(R Z2668 u60 60),(R Z2668 u60 60)⟩,⟨Z3437,(R Z7029 u108 108),Z3437,Z3437⟩⟩,⟨⟨(R u79 Z792 79),(R Z4911 u78 78),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z1920,Z5477,Z1920,Z1920⟩,⟨Z2860,(R (R (R Z6468 u40 40) u92 92) u104 104),Z2860,Z2860⟩,⟨Z3647,(R Z7411 u92 92),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3882,(R (R Z7690 u40 40) u104 104),(R u65 Z239 65)⟩,⟨Z1295,(R (R Z5073 u78 78) u86 86),Z1295,Z1295⟩,⟨(R Z2237 u108 108),Z5662,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u127 Z3166 127),(R (R Z6768 u68 68) u83 83),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z471,(R Z4548 u60 60),(R (R (R Z7831 u40 40) u104 104) u116 116),Z471⟩,⟨Z1508,(R (R Z5163 u60 60) u78 78),Z1508,Z1508⟩,⟨(R Z2503 u108 108),(R Z5809 u60 60),(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨(R u127 Z3291 127),Z6960,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨Z689,Z4800,Z689,Z689⟩,⟨Z1798,(R Z5379 u86 86),Z1798,Z1798⟩,⟨(R u113 Z2744 113),Z6140,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3505,(R Z7114 u92 92),Z3505,Z3505⟩⟩,⟨⟨Z1046,(R Z4947 u86 86),Z1046,Z1046⟩,⟨Z1955,Z5512,Z1955,Z1955⟩,⟨(R u113 Z2943 113),Z6540,(R u113 Z2943 113),(R u113 Z2943 113)⟩,⟨Z3703,(R Z7448 u108 108),Z3703,Z3703⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3726,(R (R Z7470 u40 40) u104 104),(R u1 Z6 1)⟩,⟨Z1065,Z4955,Z1065,Z1065⟩,⟨Z1960,Z5522,Z1960,Z1960⟩,⟨(R u113 Z2955 113),(R Z6552 u108 108),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z261,Z4028,Z7697,Z261⟩,⟨Z1307,(R (R Z5078 u78 78) u86 86),Z1307,Z1307⟩,⟨Z2249,Z5676,Z2249,Z2249⟩,⟨Z3188,(R Z6783 u68 68),Z3188,Z3188⟩⟩,⟨⟨(R Z484 u42 42),Z4577,(R Z7850 u116 116),(R Z484 u42 42)⟩,⟨Z1513,(R Z5178 u78 78),Z1513,Z1513⟩,⟨(R u49 Z2511 49),(R Z5816 u60 60),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3296 127),Z6969,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨Z694,Z4810,Z694,Z694⟩,⟨Z1810,(R (R Z5388 u60 60) u86 86),Z1810,Z1810⟩,⟨Z2757,(R Z6152 u108 108),Z2757,Z2757⟩,⟨Z3522,Z7122,Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u81 81),Z3763,Z7588,(R (R u65 Z34 65) u81 81)⟩,⟨(R Z1153 u24 24),Z4988,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R Z2025 u104 104),Z5554,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u106 Z3001 106),(R (R Z6639 u40 40) u104 104),(R u106 Z3001 106),(R u106 Z3001 106)⟩⟩,⟨⟨(R u15 Z305 15),Z4112,Z7729,(R u15 Z305 15)⟩,⟨Z1349,(R Z5098 u78 78),Z1349,Z1349⟩,⟨Z2347,Z5722,Z2347,Z2347⟩,⟨Z3214,(R (R Z6828 u68 68) u92 92),Z3214,Z3214⟩⟩,⟨⟨(R u15 Z531 15),Z4696,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R (R Z1552 u78 78) u86 86),(R Z5318 u86 86),(R (R Z1552 u78 78) u86 86),(R (R Z1552 u78 78) u86 86)⟩,⟨(R u113 (R Z2540 u81 81) 113),Z5865,(R u113 (R Z2540 u81 81) 113),(R u113 (R Z2540 u81 81) 113)⟩,⟨Z3328,(R Z6989 u116 116),Z3328,Z3328⟩⟩,⟨⟨(R u79 Z744 79),Z4850,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1834,(R Z5416 u86 86),Z1834,Z1834⟩,⟨Z2790,(R Z6288 u83 83),Z2790,Z2790⟩,⟨Z3572,(R Z7321 u83 83),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3816,(R (R Z7640 u92 92) u116 116),(R u1 Z91 1)⟩,⟨Z1236,Z5011,Z1236,Z1236⟩,⟨(R u106 Z2119 106),Z5585,(R u106 Z2119 106),(R u106 Z2119 106)⟩,⟨(R u127 Z3050 127),(R Z6688 u108 108),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R Z374 u24 24),(R Z4257 u86 86),(R (R Z7753 u40 40) u104 104),(R Z374 u24 24)⟩,⟨Z1447,(R Z5126 u78 78),Z1447,Z1447⟩,⟨(R u106 Z2375 106),Z5756,(R u106 Z2375 106),(R u106 Z2375 106)⟩,⟨(R u63 Z3237 63),(R (R (R Z6868 u40 40) u68 68) u104 104),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z580,Z4743,Z580,Z580⟩,⟨(R Z1655 u92 92),(R (R Z5338 u60 60) u86 86),(R Z1655 u92 92),(R Z1655 u92 92)⟩,⟨(R u49 Z2596 49),(R Z6008 u68 68),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3395,Z7012,Z3395,Z3395⟩⟩,⟨⟨(R u15 Z761 15),Z4895,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1896,Z5451,Z1896,Z1896⟩,⟨(R u127 Z2834 127),(R (R Z6423 u40 40) u104 104),(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3616,(R Z7352 u83 83),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3854,(R (R (R Z7671 u40 40) u92 92) u104 104),(R u1 Z200 1)⟩,⟨Z1280,(R Z5045 u60 60),Z1280,Z1280⟩,⟨(R u106 Z2187 106),(R Z5648 u60 60),(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨(R u63 Z3128 63),(R Z6730 u68 68),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u65 Z437 65),Z4400,(R (R Z7819 u40 40) u104 104),(R u65 Z437 65)⟩,⟨Z1496,(R Z5148 u78 78),Z1496,Z1496⟩,⟨(R u127 (R u79 Z2437 79) 127),Z5783,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3259 127),(R Z6921 u83 83),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4785 u86 86),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1751,(R Z5362 u86 86),Z1751,Z1751⟩,⟨(R (R Z2673 u20 20) u60 60),Z6080,(R (R Z2673 u20 20) u60 60),(R (R Z2673 u20 20) u60 60)⟩,⟨Z3456,(R Z7035 u116 116),Z3456,Z3456⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R (R Z4919 u60 60) u78 78),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1930,(R Z5497 u60 60),Z1930,Z1930⟩,⟨(R (R Z2885 u24 24) u40 40),Z6500,(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩,⟨Z3668,(R (R (R Z7427 u40 40) u92 92) u104 104),Z3668,Z3668⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3735,(R (R Z7480 u108 108) u116 116),(R u1 Z12 1)⟩,⟨(R (R Z1072 u81 81) u86 86),(R Z4964 u60 60),(R (R Z1072 u81 81) u86 86),(R (R Z1072 u81 81) u86 86)⟩,⟨Z1970,Z5529,Z1970,Z1970⟩,⟨Z2965,(R (R Z6576 u40 40) u104 104),Z2965,Z2965⟩⟩,⟨⟨Z270,(R Z4052 u78 78),(R (R Z7712 u40 40) u104 104),Z270⟩,⟨Z1320,(R (R Z5083 u78 78) u86 86),Z1320,Z1320⟩,⟨(R Z2264 u42 42),Z5702,(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨Z3196,(R (R Z6790 u68 68) u116 116),Z3196,Z3196⟩⟩,⟨⟨(R u106 Z495 106),Z4600,(R u106 Z495 106),(R u106 Z495 106)⟩,⟨Z1517,(R (R Z5185 u60 60) u78 78),Z1517,Z1517⟩,⟨(R u49 Z2521 49),Z5832,(R u49 Z2521 49),(R u49 Z2521 49)⟩,⟨(R u127 Z3300 127),(R (R (R Z6975 u40 40) u92 92) u104 104),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨(R u15 Z726 15),Z4815,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1814,(R (R Z5395 u60 60) u86 86),Z1814,Z1814⟩,⟨Z2769,(R Z6244 u83 83),Z2769,Z2769⟩,⟨Z3531,(R (R Z7130 u40 40) u104 104),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3769,(R (R Z7612 u40 40) u104 104),(R u1 Z39 1)⟩,⟨(R Z1181 u83 83),Z4998,(R Z1181 u83 83),(R Z1181 u83 83)⟩,⟨Z2083,Z5558,Z2083,Z2083⟩,⟨(R u106 Z3005 106),(R (R (R Z6644 u40 40) u104 104) u116 116),(R u106 Z3005 106),(R u106 Z3005 106)⟩⟩,⟨⟨(R u15 Z320 15),(R (R Z4127 u78 78) u86 86),(R (R Z7734 u40 40) u104 104),(R u15 Z320 15)⟩,⟨(R (R Z1389 u83 83) u92 92),(R Z5103 u78 78),(R (R Z1389 u83 83) u92 92),(R (R Z1389 u83 83) u92 92)⟩,⟨Z2352,(R Z5730 u60 60),Z2352,Z2352⟩,⟨Z3220,(R (R Z6836 u68 68) u116 116),Z3220,Z3220⟩⟩,⟨⟨(R u79 Z545 79),(R Z4716 u60 60),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5325 u60 60) u86 86),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2544 49),(R Z5871 u60 60),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3351,Z6993,Z3351,Z3351⟩⟩,⟨⟨(R u79 Z748 79),(R Z4857 u60 60),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R (R (R Z1867 u68 68) u104 104) u116 116),Z5426,(R (R (R Z1867 u68 68) u104 104) u116 116),(R (R (R Z1867 u68 68) u104 104) u116 116)⟩,⟨Z2800,Z6320,Z2800,Z2800⟩,⟨Z3582,(R (R (R (R Z7336 u40 40) u83 83) u92 92) u104 104),Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3827,(R (R (R Z7645 u40 40) u92 92) u104 104),(R u65 Z129 65)⟩,⟨Z1248,Z5018,Z1248,Z1248⟩,⟨(R u106 Z2169 106),Z5598,(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨(R u127 Z3061 127),(R Z6713 u68 68),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),(R Z4277 u86 86),Z7774,(R (R Z379 u24 24) u40 40)⟩,⟨Z1468,(R Z5130 u78 78),Z1468,Z1468⟩,⟨(R u106 Z2380 106),Z5760,(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨(R u63 Z3247 63),(R (R Z6881 u68 68) u116 116),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z588,(R Z4749 u60 60),Z588,Z588⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5343 u86 86),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2609 49),Z6032,(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3412,(R (R Z7018 u40 40) u104 104),Z3412,Z3412⟩⟩,⟨⟨(R u15 Z765 15),Z4900,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1905,(R Z5462 u60 60),Z1905,Z1905⟩,⟨(R u127 Z2846 127),Z6436,(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3620,(R (R (R Z7379 u40 40) u83 83) u104 104),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3873,(R (R Z7680 u92 92) u108 108),(R u65 Z221 65)⟩,⟨(R Z1286 u81 81),Z5050,(R Z1286 u81 81),(R Z1286 u81 81)⟩,⟨Z2192,(R Z5652 u60 60),Z2192,Z2192⟩,⟨(R u127 Z3152 127),(R Z6738 u68 68),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u65 Z449 65),Z4448,(R (R (R (R Z7824 u40 40) u104 104) u108 108) u116 116),(R u65 Z449 65)⟩,⟨Z1501,(R (R Z5155 u60 60) u78 78),Z1501,Z1501⟩,⟨Z2454,Z5787,Z2454,Z2454⟩,⟨Z3264,(R (R Z6929 u83 83) u116 116),Z3264,Z3264⟩⟩,⟨⟨(R u79 Z656 79),(R Z4790 u86 86),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1761,(R Z5369 u86 86),Z1761,Z1761⟩,⟨(R u49 Z2719 49),Z6096,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3464,(R (R Z7075 u40 40) u104 104),Z3464,Z3464⟩⟩,⟨⟨(R (R u82 (R Z915 u81 81) 82) u86 86),(R Z4939 u86 86),(R (R u82 (R Z915 u81 81) 82) u86 86),(R (R u82 (R Z915 u81 81) 82) u86 86)⟩,⟨Z1934,Z5503,Z1934,Z1934⟩,⟨Z2912,(R (R Z6508 u40 40) u104 104),Z2912,Z2912⟩,⟨Z3682,Z7434,Z3682,Z3682⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3746,(R Z7576 u92 92),(R u65 Z21 65)⟩,⟨Z1086,Z4973,Z1086,Z1086⟩,⟨(R Z1974 u104 104),Z5533,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R (R Z2989 u42 42) u60 60),Z6608,(R (R Z2989 u42 42) u60 60),(R (R Z2989 u42 42) u60 60)⟩⟩,⟨⟨(R (R Z294 u78 78) u86 86),Z4084,(R (R Z7716 u40 40) u104 104),(R (R Z294 u78 78) u86 86)⟩,⟨Z1324,(R (R Z5087 u78 78) u86 86),Z1324,Z1324⟩,⟨Z2318,Z5706,Z2318,Z2318⟩,⟨Z3200,(R (R (R Z6811 u40 40) u68 68) u104 104),Z3200,Z3200⟩⟩,⟨⟨(R u106 Z505 106),Z4628,(R u106 Z505 106),(R u106 Z505 106)⟩,⟨Z1527,(R Z5189 u78 78),Z1527,Z1527⟩,⟨(R u113 Z2527 113),Z5856,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3319,(R Z6980 u92 92),Z3319,Z3319⟩⟩,⟨⟨(R u15 Z732 15),Z4821,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1820,(R Z5408 u86 86),Z1820,Z1820⟩,⟨Z2775,(R Z6256 u83 83),Z2775,Z2775⟩,⟨Z3540,(R (R (R Z7153 u40 40) u104 104) u108 108),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3794,(R (R Z7616 u40 40) u104 104),(R u65 Z66 65)⟩,⟨(R u88 Z1216 88),Z5002,(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨(R Z2105 u42 42),Z5577,(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨Z3009,(R (R Z6650 u40 40) u104 104),Z3009,Z3009⟩⟩,⟨⟨(R u79 Z340 79),(R Z4156 u78 78),(R Z7743 u108 108),(R u79 Z340 79)⟩,⟨Z1397,(R Z5107 u78 78),Z1397,Z1397⟩,⟨Z2362,(R Z5745 u60 60),Z2362,Z2362⟩,⟨Z3224,(R Z6846 u68 68),Z3224,Z3224⟩⟩,⟨⟨(R u79 Z556 79),(R Z4732 u60 60),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5329 u86 86),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2572 113),(R Z5972 u68 68),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3357,Z6997,Z3357,Z3357⟩⟩,⟨⟨(R u79 Z752 79),Z4865,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1871,Z5430,Z1871,Z1871⟩,⟨(R Z2804 u86 86),(R Z6332 u108 108),(R Z2804 u86 86),(R Z2804 u86 86)⟩,⟨Z3589,(R (R Z7341 u83 83) u92 92),Z3589,Z3589⟩⟩⟩,⟨⟨⟨Z154,Z3832,(R (R (R Z7660 u40 40) u92 92) u104 104),Z154⟩,⟨Z1260,Z5023,Z1260,Z1260⟩,⟨(R u106 Z2179 106),Z5613,(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨(R (R Z3118 u108 108) u116 116),(R Z6720 u68 68),(R (R Z3118 u108 108) u116 116),(R (R Z3118 u108 108) u116 116)⟩⟩,⟨⟨Z406,(R Z4301 u86 86),(R (R (R Z7798 u40 40) u104 104) u108 108),Z406⟩,⟨Z1478,(R Z5137 u78 78),Z1478,Z1478⟩,⟨Z2388,Z5767,Z2388,Z2388⟩,⟨(R u127 Z3251 127),(R Z6889 u92 92),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R (R Z613 u68 68) u108 108),(R Z4754 u78 78),(R (R Z613 u68 68) u108 108),(R (R Z613 u68 68) u108 108)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5351 u86 86),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R (R Z2645 u83 83) u116 116),(R Z6056 u92 92),(R (R Z2645 u83 83) u116 116),(R (R Z2645 u83 83) u116 116)⟩,⟨Z3418,Z7025,Z3418,Z3418⟩⟩,⟨⟨(R u79 Z789 79),(R Z4906 u78 78),(R u79 Z789 79),(R u79 Z789 79)⟩,⟨Z1917,(R Z5471 u60 60),Z1917,Z1917⟩,⟨(R u127 Z2852 127),(R Z6456 u92 92),(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3637,(R Z7394 u83 83),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3879,(R (R Z7685 u92 92) u116 116),(R u65 Z232 65)⟩,⟨Z1291,(R Z5054 u60 60),Z1291,Z1291⟩,⟨Z2229,Z5659,Z2229,Z2229⟩,⟨(R u127 Z3163 127),(R (R Z6745 u68 68) u116 116),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z460,Z4500,(R (R Z7828 u40 40) u104 104),Z460⟩,⟨Z1505,(R Z5160 u78 78),Z1505,Z1505⟩,⟨(R Z2479 u40 40),(R Z5805 u60 60),(R Z2479 u40 40),(R Z2479 u40 40)⟩,⟨(R u63 Z3272 63),(R (R Z6939 u40 40) u104 104),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u79 Z660 79),(R (R Z4797 u60 60) u86 86),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1789,(R Z5373 u86 86),Z1789,Z1789⟩,⟨(R u113 Z2733 113),Z6120,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3500,Z7106,Z3500,Z3500⟩⟩,⟨⟨Z1023,(R Z4943 u86 86),Z1023,Z1023⟩,⟨Z1944,Z5507,Z1944,Z1944⟩,⟨(R u49 Z2932 49),Z6528,(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨Z3697,Z7443,Z3697,Z3697⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3759,(R Z7583 u108 108),(R u65 Z27 65)⟩,⟨(R (R Z1099 u18 18) u24 24),Z4981,(R (R Z1099 u18 18) u24 24),(R (R Z1099 u18 18) u24 24)⟩,⟨(R Z2001 u40 40),Z5541,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u106 Z2994 106),(R (R Z6632 u40 40) u104 104),(R u106 Z2994 106),(R u106 Z2994 106)⟩⟩,⟨⟨(R (R Z298 u78 78) u86 86),Z4104,(R (R Z7724 u108 108) u116 116),(R (R Z298 u78 78) u86 86)⟩,⟨(R u82 Z1334 82),(R Z5092 u78 78),(R u82 Z1334 82),(R u82 Z1334 82)⟩,⟨Z2342,Z5714,Z2342,Z2342⟩,⟨Z3208,(R (R Z6823 u68 68) u92 92),Z3208,Z3208⟩⟩,⟨⟨(R u15 Z517 15),Z4680,(R u15 Z517 15),(R u15 Z517 15)⟩,⟨(R (R Z1547 u78 78) u86 86),(R Z5313 u86 86),(R (R Z1547 u78 78) u86 86),(R (R Z1547 u78 78) u86 86)⟩,⟨(R u113 Z2532 113),(R Z5860 u60 60),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3324,(R (R Z6985 u40 40) u104 104),Z3324,Z3324⟩⟩,⟨⟨(R u15 Z739 15),Z4825,(R u15 Z739 15),(R u15 Z739 15)⟩,⟨Z1827,(R Z5412 u86 86),Z1827,Z1827⟩,⟨Z2779,(R (R (R Z6268 u40 40) u83 83) u104 104),Z2779,Z2779⟩,⟨Z3555,(R (R Z7157 u40 40) u104 104),Z3555,Z3555⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3800,(R Z7635 u92 92),(R u65 Z70 65)⟩,⟨(R u88 (R u84 Z1227 84) 88),Z5007,(R u88 (R u84 Z1227 84) 88),(R u88 (R u84 Z1227 84) 88)⟩,⟨(R u106 Z2112 106),Z5581,(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨(R u63 Z3031 63),Z6660,(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u79 Z346 79),(R (R Z4184 u60 60) u78 78),(R (R (R Z7749 u40 40) u104 104) u108 108),(R u79 Z346 79)⟩,⟨(R (R Z1416 u20 20) u60 60),(R (R Z5113 u60 60) u78 78),(R (R Z1416 u20 20) u60 60),(R (R Z1416 u20 20) u60 60)⟩,⟨(R Z2369 u42 42),(R Z5750 u60 60),(R Z2369 u42 42),(R Z2369 u42 42)⟩,⟨Z3228,(R (R (R (R Z6864 u40 40) u68 68) u104 104) u108 108),Z3228,Z3228⟩⟩,⟨⟨Z567,Z4739,Z567,Z567⟩,⟨(R Z1630 u24 24),(R Z5334 u86 86),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u113 (R u82 Z2576 82) 113),(R Z5992 u68 68),(R u113 (R u82 Z2576 82) 113),(R u113 (R u82 Z2576 82) 113)⟩,⟨Z3378,(R Z7006 u116 116),Z3378,Z3378⟩⟩,⟨⟨(R u79 Z757 79),Z4878,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1885,Z5443,Z1885,Z1885⟩,⟨(R u63 Z2811 63),(R Z6404 u92 92),(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3596,(R Z7347 u83 83),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3845,(R (R (R Z7667 u40 40) u92 92) u104 104),(R Z165 u20 20)⟩,⟨Z1267,(R Z5027 u60 60),Z1267,Z1267⟩,⟨(R (R u106 Z2183 106) u108 108),(R Z5623 u60 60),(R (R u106 Z2183 106) u108 108),(R (R u106 Z2183 106) u108 108)⟩,⟨(R (R (R Z3122 u92 92) u108 108) u116 116),(R (R Z6726 u68 68) u108 108),(R (R (R Z3122 u92 92) u108 108) u116 116),(R (R (R Z3122 u92 92) u108 108) u116 116)⟩⟩,⟨⟨(R u1 Z415 1),Z4332,(R (R Z7802 u40 40) u104 104),(R u1 Z415 1)⟩,⟨Z1482,(R Z5144 u78 78),Z1482,Z1482⟩,⟨(R u63 (R u15 Z2411 15) 63),Z5779,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3255 127),(R Z6898 u116 116),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R (R (R Z617 u68 68) u92 92) u108 108),(R Z4764 u78 78),(R (R (R Z617 u68 68) u92 92) u108 108),(R (R (R Z617 u68 68) u92 92) u108 108)⟩,⟨Z1735,(R Z5355 u86 86),Z1735,Z1735⟩,⟨(R (R Z2669 u20 20) u60 60),Z6072,(R (R Z2669 u20 20) u60 60),(R (R Z2669 u20 20) u60 60)⟩,⟨Z3451,(R Z7030 u108 108),Z3451,Z3451⟩⟩,⟨⟨(R u79 Z793 79),(R Z4912 u78 78),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1922,(R Z5479 u60 60),Z1922,Z1922⟩,⟨Z2870,(R (R Z6474 u92 92) u108 108),Z2870,Z2870⟩,⟨Z3661,Z7412,Z3661,Z3661⟩⟩⟩,⟨⟨⟨Z244,Z3885,Z7691,Z244⟩,⟨Z1298,(R (R Z5074 u78 78) u86 86),Z1298,Z1298⟩,⟨(R Z2238 u108 108),Z5663,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3175,(R (R (R (R Z6772 u40 40) u68 68) u83 83) u104 104),Z3175,Z3175⟩⟩,⟨⟨Z480,Z4556,(R (R Z7832 u40 40) u104 104),Z480⟩,⟨Z1509,(R Z5164 u78 78),Z1509,Z1509⟩,⟨(R Z2504 u104 104),Z5810,(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨(R u127 Z3292 127),Z6961,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨Z690,Z4801,Z690,Z690⟩,⟨Z1799,(R (R Z5380 u60 60) u86 86),Z1799,Z1799⟩,⟨(R u113 Z2745 113),(R (R Z6142 u40 40) u104 104),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3506,(R (R Z7115 u92 92) u116 116),Z3506,Z3506⟩⟩,⟨⟨Z1048,(R Z4948 u86 86),Z1048,Z1048⟩,⟨Z1956,Z5517,Z1956,Z1956⟩,⟨(R u113 Z2946 113),(R (R Z6542 u40 40) u104 104),(R u113 Z2946 113),(R u113 Z2946 113)⟩,⟨Z3704,(R Z7450 u116 116),Z3704,Z3704⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31695 ok31695)
