import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1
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
private def s25812 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 981897979403911246) (lf 57349) (lf 57349)) (node (lf 1400995) (lf 11275075670) (lf 1400995) (lf 1400995)) (node (lf 8781650092566125297862) (lf 105015709040696) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 3490073) (lf 1098969576328527910) (lf 3490073) (lf 3490073))) (node (node (lf 9731907719) (lf 981877087407915024) (lf 9731907719) (lf 9731907719)) (node (lf 855780147877691534) (lf 102262635364410) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 14832853149) (lf 630578719186059272) (lf 14832853149) (lf 14832853149)) (node (lf 3359063) (lf 7674692309255023198258) (lf 3359063) (lf 3359063))) (node (node (lf 82208726765350394861289480) (lf 119858042454040) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 4362543159) (lf 936853734980976648) (lf 4362543159) (lf 4362543159)) (node (lf 7449731119) (lf 6936804511016068513804) (lf 7449731119) (lf 7449731119)) (lf 927831143100301328)) (node (node (lf 8043618171440365453450) (lf 6715398554930970476572) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 96718788228421268019740704) (lf 1004413778584485924) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 14020102025498824769596) (lf 8560280123490093989908) (lf 14020102025498824769596) (lf 14020102025498824769596)) (lf 13087604822))) (node (node (node (lf 1335431) (lf 119859854442586) (lf 1335431) (lf 1335431)) (node (lf 127005875364007) (lf 819750797746552878) (lf 127005875364007) (lf 127005875364007)) (node (lf 12470404365078690807826) (lf 1004417078730031164) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 3326245) (lf 7674647268860702900266) (lf 3326245) (lf 3326245))) (node (node (lf 13624270987) (lf 819734303461523472) (lf 13624270987) (lf 13624270987)) (node (lf 133603213598867) (lf 113257751511118) (lf 133603213598867) (lf 133603213598867)) (node (lf 876645) (lf 8117333079141820743688) (lf 876645) (lf 876645)) (node (lf 3342691) (lf 936849882932084792) (lf 3342691) (lf 3342691))) (node (node (lf 10403094675) (lf 927841584031383576) (lf 10403094675) (lf 10403094675)) (node (lf 1531963) (lf 1004403881369075724) (lf 1531963) (lf 1531963)) (node (lf 7718199347) (lf 738671705970737172) (lf 7718199347) (lf 7718199347)) (lf 95668450738200)) (node (node (lf 121508719730837) (lf 7084387479601361141788) (lf 121508719730837) (lf 121508719730837)) (node (lf 178127595151426) (lf 122606687125542) (lf 178127595151426) (lf 178127595151426)) (node (lf 2056415) (lf 90164517273636) (lf 2056415) (lf 2056415)) (lf 95668451147822))) (node (node (node (lf 4630683653) (lf 13087244408) (lf 4630683653) (lf 4630683653)) (node (lf 828755251310133384) (lf 95665565466670) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 134155184259220) (lf 127558314950724) (lf 134155184259220) (lf 134155184259220)) (node (lf 3522871) (lf 909828284765110320) (lf 3522871) (lf 3522871))) (node (node (lf 10537246853) (lf 927820696397660176) (lf 10537246853) (lf 10537246853)) (node (lf 4094107685) (lf 8322416736) (lf 4094107685) (lf 4094107685)) (node (lf 7852564549) (lf 990866690986770440) (lf 7852564549) (lf 7852564549)) (node (lf 3424633) (lf 8560235109484052758588) (lf 3424633) (lf 3424633))) (node (node (lf 1237015) (lf 105561169854488) (lf 1237015) (lf 1237015)) (node (lf 9224227824150619963546) (lf 1004396185324437524) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 2007282) (lf 846758097833033748) (lf 2007282) (lf 2007282)) (lf 13087211544)) (node (node (lf 1319055) (lf 981870488190664732) (lf 1319055) (lf 1319055)) (node (lf 15637995657) (lf 1004413778987139114) (lf 15637995657) (lf 15637995657)) (node (lf 8657969217) (lf 828752495953510436) (lf 8657969217) (lf 8657969217)) (lf 107214598307894))) (node (node (node (lf 4764917767) (lf 6715317483540607893520) (lf 4764917767) (lf 4764917767)) (node (lf 11476967565) (lf 100063075106870) (lf 11476967565) (lf 11476967565)) (node (lf 9224371956933029675210) (lf 1004423677142073424) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3260741) (lf 114354578554928) (lf 3260741) (lf 3260741))) (node (node (lf 11745222791) (lf 819740897712504856) (lf 11745222791) (lf 11745222791)) (node (lf 65424633258007) (lf 1004392885984198664) (lf 65424633258007) (lf 65424633258007)) (node (lf 15503777959) (lf 7674584201973245181964) (lf 15503777959) (lf 15503777959)) (lf 3506559)) (node (node (lf 10330428896601853558792) (lf 8053850136) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 12953559197) (lf 1004393987374891044) (lf 12953559197) (lf 12953559197)) (node (lf 8389615707) (lf 828743699860488212) (lf 8389615707) (lf 8389615707)) (lf 107212853395484)) (node (node (lf 6509830173) (lf 100066833334326) (lf 6509830173) (lf 6509830173)) (node (lf 1810635) (lf 127556167467056) (lf 1810635) (lf 1810635)) (node (lf 3326217) (lf 8117459195324550135844) (lf 3326217) (lf 3326217)) (lf 102265521111098)))) (node (node (node (node (lf 90119) (lf 113262784806990) (lf 90119) (lf 90119)) (node (lf 11342749829) (lf 119858042732634) (lf 11342749829) (lf 11342749829)) (node (lf 8781650092016033906830) (lf 1004413779926663224) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 3440925) (lf 846767993974652966) (lf 3440925) (lf 3440925))) (node (node (lf 11342585993) (lf 92368641425424) (lf 11342585993) (lf 11342585993)) (node (lf 8781505959233624260750) (lf 981890277923536960) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 778331) (lf 6567707497755597504520) (lf 778331) (lf 778331)) (node (lf 3359067) (lf 1098976173398458418) (lf 3359067) (lf 3359067))) (node (node (lf 936828446616682632) (lf 11275304984) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 66524816023607) (lf 1044957718224109576) (lf 66524816023607) (lf 66524816023607)) (node (lf 131407076245678) (lf 9002839847275296391180) (lf 131407076245678) (lf 131407076245678)) (lf 981891930814890000)) (node (node (lf 33537050976269) (lf 783712102841171996) (lf 33537050976269) (lf 33537050976269)) (node (lf 869299194305118368) (lf 1004418176631062564) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 1007735) (lf 6936723459416915230756) (lf 1007735) (lf 1007735)) (lf 13087604832))) (node (node (node (lf 1335443) (lf 119859854671962) (lf 1335443) (lf 1335443)) (node (lf 8486322021408760414342) (lf 837765196256067630) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 14698569875) (lf 1044957721713770556) (lf 14698569875) (lf 14698569875)) (node (lf 3326247) (lf 9002857878166480322602) (lf 3326247) (lf 3326247))) (node (node (lf 7453250302387237781643) (lf 7084387473004291375120) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1089973376418857106) (lf 119853210615894) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 843811) (lf 74771354484744) (lf 843811) (lf 843811)) (node (lf 3506539) (lf 8560226100085774745656) (lf 3506539) (lf 3506539))) (node (node (lf 14161207443) (lf 100063611633688) (lf 14161207443) (lf 14161207443)) (node (lf 67623924883483) (lf 122604942295052) (lf 67623924883483) (lf 67623924883483)) (node (lf 16443662515) (lf 738671707312914452) (lf 16443662515) (lf 16443662515)) (lf 107214866432024)) (node (node (lf 8117414157133615939724) (lf 837755300651417628) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1459221259480481796) (lf 1004418176765280294) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 1958079) (lf 990882084149395492) (lf 1958079) (lf 1958079)) (lf 95668451344430))) (node (node (node (lf 11074084997) (lf 819734300642705424) (lf 11074084997) (lf 11074084997)) (node (lf 1044936279962452104) (lf 95665834098734) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 12618104422856248672326) (lf 1004413780866187334) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 3506491) (lf 1044936275599491120) (lf 3506491) (lf 3506491))) (node (node (lf 1140973579) (lf 79173159403536) (lf 1140973579) (lf 1140973579)) (node (lf 7852204069) (lf 122605479125012) (lf 7852204069) (lf 7852204069)) (node (lf 7449944167) (lf 6051198665889813790732) (lf 7449944167) (lf 7449944167)) (node (lf 3187075) (lf 1098989367538040900) (lf 3187075) (lf 3187075))) (node (node (lf 3691175955) (lf 113257751363608) (lf 3691175955) (lf 3691175955)) (node (lf 35738222026781) (lf 860288693830090772) (lf 35738222026781) (lf 35738222026781)) (node (lf 8121147447) (lf 936830091722620948) (lf 8121147447) (lf 8121147447)) (lf 13087244312)) (node (node (lf 1269903) (lf 85770229252124) (lf 1269903) (lf 1269903)) (node (lf 127557309087880) (lf 122607492284464) (lf 127557309087880) (lf 127557309087880)) (node (lf 3187075) (lf 9002839860469435924516) (lf 3187075) (lf 3187075)) (lf 107214598504502))) (node (node (node (lf 11208302727) (lf 702640712478588944) (lf 11208302727) (lf 11208302727)) (node (lf 1400973) (lf 100063880544310) (lf 1400973) (lf 1400973)) (node (lf 9224371956382669815962) (lf 1004423677276291154) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3211591) (lf 134148203774000) (lf 3211591) (lf 3211591))) (node (node (lf 1187857) (lf 85767678558232) (lf 1187857) (lf 1187857)) (node (lf 93696104730989123407855638) (lf 122604673695752) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1621357445551800420) (lf 747674507178983436) (lf 1621357445551800420) (lf 1621357445551800420)) (lf 734172510832263184)) (node (node (lf 3959660571) (lf 8322482200) (lf 3959660571) (lf 3959660571)) (node (lf 516151) (lf 122606552743972) (lf 516151) (lf 516151)) (node (lf 16846315739) (lf 846758098370002964) (lf 16846315739) (lf 16846315739)) (lf 89620667564060)) (node (node (lf 4362346513) (lf 102265856458810) (lf 4362346513) (lf 4362346513)) (node (lf 1712269) (lf 1004403883919212594) (lf 1712269) (lf 1712269)) (node (lf 3293453) (lf 9002920925262728740900) (lf 3293453) (lf 3293453)) (lf 927847087293972544)))) (node (node (node (node (lf 77978150488493595035746308) (lf 113262784905294) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 10847144912192639614982) (lf 11275272304) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 62127843434513) (lf 1044940129259290680) (lf 62127843434513) (lf 62127843434513)) (node (lf 3408159) (lf 9002947947960004640806) (lf 3408159) (lf 3408159))) (node (node (lf 2885787659) (lf 783705505771405328) (lf 2885787659) (lf 2885787659)) (node (lf 62126769446929) (lf 105560633245760) (lf 62126769446929) (lf 62126769446929)) (node (lf 1827023) (lf 9002677715489687502856) (lf 1827023) (lf 1827023)) (node (lf 3408225) (lf 9003001997752602951730) (lf 3408225) (lf 3408225))) (node (node (lf 1204243) (lf 95663283355672) (lf 1204243) (lf 1204243)) (node (lf 8120639513) (lf 860277698176778252) (lf 8120639513) (lf 8120639513)) (node (lf 13577380161132323209296) (lf 936825693676273676) (lf 13577380161132323209296) (lf 13577380161132323209296)) (lf 107212048302096)) (node (node (lf 85835946946058649289785356) (lf 783712105122873372) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 1153027620231119008) (lf 1098983323445657636) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 115457138689183988937637950) (lf 6936741473815424745508) (lf 115457138689183988937637950) (lf 115457138689183988937637950)) (lf 13087604856))) (node (node (node (lf 872488965) (lf 13087211616) (lf 872488965) (lf 872488965)) (node (lf 128104447402149) (lf 864786793483468846) (lf 128104447402149) (lf 128104447402149)) (node (lf 2007251) (lf 111063492804676) (lf 2007251) (lf 2007251)) (node (lf 3359023) (lf 846774590507466800) (lf 3359023) (lf 3359023))) (node (node (lf 1206980094371930122) (lf 7600923328666862616592) (lf 1206980094371930122) (lf 1206980094371930122)) (node (lf 3825623061) (lf 8053981270) (lf 3825623061) (lf 3825623061)) (node (lf 1990887) (lf 9002812823478508863496) (lf 1990887) (lf 1990887)) (node (lf 3482023) (lf 9003056044246666379320) (lf 3482023) (lf 3482023))) (node (node (lf 7748434236364146507923) (lf 102261024309272) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 94905178124558541550600218) (lf 1004423672578670604) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 16846315699) (lf 9002749779680795328532) (lf 16846315699) (lf 16846315699)) (lf 113262784528408)) (node (node (lf 270359) (lf 864776898684125212) (lf 270359) (lf 270359)) (node (lf 12027736550504384708614) (lf 1004400584847409194) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 8658067577) (lf 6936777502612443775012) (lf 8658067577) (lf 8658067577)) (lf 878304194132918326))) (node (node (node (lf 738671712145571973) (lf 79170608758800) (lf 738671712145571973) (lf 738671712145571973)) (node (lf 10994736874783047434250) (lf 864791190456238134) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 51133398278219) (lf 1044943978019749958) (lf 51133398278219) (lf 51133398278219)) (node (lf 3408193) (lf 909830483788398640) (lf 3408193) (lf 3408193))) (node (node (lf 5301723143) (lf 79172354179088) (lf 5301723143) (lf 5301723143)) (node (lf 7852236821) (lf 122608834625599) (lf 7852236821) (lf 7852236821)) (node (lf 6912794663) (lf 7674512144379207122956) (lf 6912794663) (lf 6912794663)) (node (lf 3416479) (lf 1098999263142838340) (lf 3416479) (lf 3416479))) (node (node (lf 12282159239) (lf 7516897304) (lf 12282159239) (lf 12282159239)) (node (lf 68723570860061) (lf 122605479165972) (lf 68723570860061) (lf 68723570860061)) (node (lf 66528440393833) (lf 6936777493816350752788) (lf 66528440393833) (lf 66528440393833)) (lf 878297595318222876)) (node (node (lf 1826967) (lf 819750800967778350) (lf 1826967) (lf 1826967)) (node (lf 12175256455500754599946) (lf 122608163455024) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 3285391) (lf 7674692301558441803812) (lf 3285391) (lf 3285391)) (lf 878307492936286266))) (node (node (node (lf 11208417415) (lf 702640714760290320) (lf 11208417415) (lf 11208417415)) (node (lf 1548429) (lf 864793391358541882) (lf 1548429) (lf 1548429)) (node (lf 68725718605853) (lf 1099000919389798492) (lf 68725718605853) (lf 68725718605853)) (node (lf 3293515) (lf 1098989367538040880) (lf 3293515) (lf 3293515))) (node (node (lf 26939175854089) (lf 85769960259608) (lf 26939175854089) (lf 26939175854089)) (node (lf 101717107859607) (lf 860290892048072712) (lf 101717107859607) (lf 101717107859607)) (node (lf 7449960523) (lf 846753699786522636) (lf 7449960523) (lf 7449960523)) (lf 783715955024183312)) (node (node (lf 10537361547) (lf 864783497901375516) (lf 10537361547) (lf 10537361547)) (node (lf 1564855) (lf 1004403882979688484) (lf 1564855) (lf 1564855)) (node (lf 68727732084829) (lf 9002857866071852417044) (lf 68727732084829) (lf 68727732084829)) (lf 89620667662364)) (node (node (lf 12953329821) (lf 105564391342144) (lf 12953329821) (lf 12953329821)) (node (lf 44535523139655) (lf 1004411580500721714) (lf 44535523139655) (lf 44535523139655)) (node (lf 3522833) (lf 8560280132286187012132) (lf 3522833) (lf 3522833)) (lf 105564055797824)))) (node (node (node (node (lf 1335429) (lf 10939662422) (lf 1335429) (lf 1335429)) (node (lf 127005338443943) (lf 7084369475098456277038) (lf 127005338443943) (lf 127005338443943)) (node (lf 1712273) (lf 105015977476156) (lf 1712273) (lf 1712273)) (node (lf 3178789) (lf 93463052156970) (lf 3178789) (lf 3178789))) (node (node (lf 5033385995) (lf 783705508053106704) (lf 5033385995) (lf 5033385995)) (node (lf 3959873587) (lf 105561438683200) (lf 3959873587) (lf 3959873587)) (node (lf 12987084341976450695200) (lf 7674584199774221926408) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3514795) (lf 7674692312553558081592) (lf 3514795) (lf 3514795))) (node (node (lf 3422773267) (lf 95665565057048) (lf 3422773267) (lf 3422773267)) (node (lf 12886417590) (lf 105012756086796) (lf 12886417590) (lf 12886417590)) (node (lf 7852679251) (lf 9002947933666353479692) (lf 7852679251) (lf 7852679251)) (lf 107212048400400)) (node (node (lf 103914386186389) (lf 819740900531290140) (lf 103914386186389) (lf 103914386186389)) (node (lf 680003) (lf 1004400584578973734) (lf 680003) (lf 680003)) (node (lf 2105567) (lf 9002776810074652622884) (lf 2105567) (lf 2105567)) (lf 837765199141748782))) (node (node (node (lf 1409392645) (lf 13087211632) (lf 1409392645) (lf 1409392645)) (node (lf 101716168319113) (lf 95663954772014) (lf 101716168319113) (lf 101716168319113)) (node (lf 2007261) (lf 115461539381316) (lf 2007261) (lf 2007261)) (node (lf 3359031) (lf 1098976173398310960) (lf 3359031) (lf 3359031))) (node (node (lf 1155211) (lf 864770300809052176) (lf 1155211) (lf 1155211)) (node (lf 7852236851) (lf 119855089713242) (lf 7852236851) (lf 7852236851)) (node (lf 133056343589026) (lf 846751501300236296) (lf 133056343589026) (lf 133056343589026)) (node (lf 3195253) (lf 8560199080687033729084) (lf 3195253) (lf 3195253))) (node (node (lf 10182728842672787832836) (lf 927847081589604376) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 102816351084699) (lf 1099000914021089292) (lf 102816351084699) (lf 102816351084699)) (node (lf 8121131123) (lf 7674611227969055965204) (lf 8121131123) (lf 8121131123)) (lf 10939531288)) (node (node (lf 778263) (lf 85768350122012) (lf 778263) (lf 778263)) (node (lf 1712327) (lf 105014769516586) (lf 1712327) (lf 1712327)) (node (lf 8658034801) (lf 8117369123332002562084) (lf 8658034801) (lf 8658034801)) (lf 927848737836482614))) (node (node (node (lf 2617319431) (lf 79172890460176) (lf 2617319431) (lf 2617319431)) (node (lf 12550758539) (lf 100062001283126) (lf 12550758539) (lf 12550758539)) (node (lf 50033349713947) (lf 1004423676739420234) (lf 50033349713947) (lf 50033349713947)) (node (lf 3522881) (lf 1044938474622779440) (lf 3522881) (lf 3522881))) (node (node (lf 11745239183) (lf 79173159616528) (lf 11745239183) (lf 11745239183)) (node (lf 1499191) (lf 860264503768612872) (lf 1499191) (lf 1499191)) (node (lf 15638257831) (lf 6567779557548658819084) (lf 15638257831) (lf 15638257831)) (lf 3359103)) (node (node (lf 31337759285257) (lf 119854284357656) (lf 31337759285257) (lf 31337759285257)) (node (lf 8389107741) (lf 1004418175557320724) (lf 8389107741) (lf 8389107741)) (node (lf 13872496543863466164280) (lf 8117369114535909539860) (lf 13872496543863466164280) (lf 13872496543863466164280)) (lf 878304192388087836)) (node (node (lf 1318945) (lf 95668786888750) (lf 1318945) (lf 1318945)) (node (lf 13893197963) (lf 114362027737136) (lf 13893197963) (lf 13893197963)) (node (lf 3350935) (lf 9002857874867945439268) (lf 3350935) (lf 3350935)) (lf 102265520914490))) (node (node (node (lf 13745036271621) (lf 837761899331797008) (lf 13745036271621) (lf 13745036271621)) (node (lf 25841409253391) (lf 981886981670387770) (lf 25841409253391) (lf 25841409253391)) (node (lf 1567320846287716380) (lf 630578717843881992) (lf 1567320846287716380) (lf 1567320846287716380)) (node (lf 3539279) (lf 1098999263142838320) (lf 3539279) (lf 3539279))) (node (node (lf 26940249612301) (lf 102265856147480) (lf 26940249612301) (lf 26940249612301)) (node (lf 9076653869361651925142) (lf 891817738707189768) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1957999) (lf 1044912086343614476) (lf 1957999) (lf 1957999)) (lf 837759150552727568)) (node (node (lf 14698111123) (lf 92369446502428) (lf 14698111123) (lf 14698111123)) (node (lf 96716463925156082222497824) (lf 122606552907812) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 14020102025499227619388) (lf 7674755343157132083220) (lf 14020102025499227619388) (lf 14020102025499227619388)) (lf 107214867333178)) (node (node (lf 352291) (lf 113260972736590) (lf 352291) (lf 352291)) (node (lf 100948774286038799349235726) (lf 1044957721042681906) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 3375385) (lf 828753594659766310) (lf 3375385) (lf 3375385)) (lf 105564055994432))))) (node (node (node (node (node (lf 90117) (lf 113260637192270) (lf 90117) (lf 90117)) (node (lf 1466531) (lf 11275206742) (lf 1466531) (lf 1466531)) (node (lf 8191291231262545068174) (lf 122607895085112) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 3522841) (lf 6936777503711955402790) (lf 3522841) (lf 3522841))) (node (node (lf 11342520455) (lf 92368641196048) (lf 11342520455) (lf 11342520455)) (node (lf 1071961176664260774) (lf 102262903799866) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1810589) (lf 8117197971152999383048) (lf 1810589) (lf 1810589)) (node (lf 3424599) (lf 8117414167024857743410) (lf 3424599) (lf 3424599))) (node (node (lf 82209907429036952849072140) (lf 11275075608) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 3825655833) (lf 1004418174752014344) (lf 3825655833) (lf 3825655833)) (node (lf 16040911055) (lf 828739301813977100) (lf 16040911055) (lf 16040911055)) (lf 927848735286345744)) (node (node (lf 1286173) (lf 6862972507520915324956) (lf 1286173) (lf 1286173)) (node (lf 106115557171361) (lf 936838887815766052) (lf 106115557171361) (lf 106115557171361)) (node (lf 1056891) (lf 9003001981259928535060) (lf 1056891) (lf 1056891)) (lf 119858043052122))) (node (node (node (lf 1597575) (lf 119857707090010) (lf 1597575) (lf 1597575)) (node (lf 6715398561535624495238) (lf 819750798014988334) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 12470512451469747699730) (lf 1004418178241675324) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 3162407) (lf 9002812842170206535722) (lf 3162407) (lf 3162407))) (node (node (lf 11476885643) (lf 819734304535265296) (lf 11476885643) (lf 11476885643)) (node (lf 837769598262853778) (lf 113258019946574) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 876647) (lf 801715503818473480) (lf 876647) (lf 876647)) (node (lf 3178857) (lf 990893079265837112) (lf 3178857) (lf 3178857))) (node (node (lf 12013707411) (lf 100061329932312) (lf 12013707411) (lf 12013707411)) (node (lf 33539064487979) (lf 860290892316508172) (lf 33539064487979) (lf 33539064487979)) (node (lf 16577896691) (lf 6567779561946705330196) (lf 16577896691) (lf 16577896691)) (lf 107214061027352)) (node (node (lf 6936696433977169445004) (lf 8043618171436002656284) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 178125514752004) (lf 1004411579695415334) (lf 178125514752004) (lf 178125514752004)) (node (lf 2023663) (lf 891802890870849572) (lf 2023663) (lf 2023663)) (lf 107214061436974))) (node (node (node (lf 4630814725) (lf 702640708586242064) (lf 4630814725) (lf 4630814725)) (node (lf 1044936279962468516) (lf 95665833902126) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 65426781003847) (lf 134153237332036) (lf 65426781003847) (lf 65426781003847)) (node (lf 3359035) (lf 936849882931986480) (lf 3359035) (lf 3359035))) (node (node (lf 1155205) (lf 79171280355344) (lf 1155205) (lf 1155205)) (node (lf 4094107669) (lf 8322482272) (lf 4094107669) (lf 4094107669)) (node (lf 7852564517) (lf 8117504215927661133832) (lf 7852564517) (lf 7852564517)) (node (lf 3449251) (lf 9003002003250161090620) (lf 3449251) (lf 3449251))) (node (node (lf 1677910023) (lf 105561438289944) (lf 1677910023) (lf 1677910023)) (node (lf 9224227823600260169882) (lf 122605479002132) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 2023543) (lf 81368424251412) (lf 2023543) (lf 2023543)) (lf 8321785880)) (node (node (lf 1564833) (lf 981870488727535644) (lf 1564833) (lf 1564833)) (node (lf 1908945) (lf 1004423674591936554) (lf 1908945) (lf 1908945)) (node (lf 8657838145) (lf 7674674287159932289060) (lf 8657838145) (lf 8657838145)) (lf 100066497790006))) (node (node (node (lf 4765048839) (lf 6862891436130552741904) (lf 4765048839) (lf 4765048839)) (node (lf 1400997) (lf 100063611977782) (lf 1400997) (lf 1400997)) (node (lf 8191345281055680184474) (lf 1044949475577888848) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 3293509) (lf 115454224400432) (lf 3293509) (lf 3293509))) (node (node (lf 13892706439) (lf 837755296490422296) (lf 13892706439) (lf 13892706439)) (node (lf 65424633159703) (lf 1004393985495842824) (lf 65424633159703) (lf 65424633159703)) (node (lf 9076870068535266164902) (lf 7748371178268217606156) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3539327)) (node (node (lf 10330428900450345598984) (lf 8322285592) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 105565801365660) (lf 860280998322323492) (lf 105565801365660) (lf 105565801365660)) (node (lf 8389615675) (lf 7674674278363839266836) (lf 8389615675) (lf 8389615675)) (lf 981891931620196380)) (node (node (lf 2214797329) (lf 100066833399862) (lf 2214797329) (lf 2214797329)) (node (lf 1663117) (lf 127558314950704) (lf 1663117) (lf 1663117)) (node (lf 3178765) (lf 9002902910864219226148) (lf 3178765) (lf 3178765)) (lf 107214866939962)))) (node (node (node (node (lf 155655) (lf 113260637388878) (lf 155655) (lf 155655)) (node (lf 92370051022980) (lf 11275206752) (lf 92370051022980) (lf 92370051022980)) (node (lf 1712209) (lf 1004417078461595704) (lf 1712209) (lf 1712209)) (node (lf 3490077) (lf 9002857875967457067046) (lf 3490077) (lf 3490077))) (node (node (lf 756683911430455428) (lf 6715398548333900709904) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 35737416622097) (lf 105559559422016) (lf 35737416622097) (lf 35737416622097)) (node (lf 778327) (lf 6936642379230459625480) (lf 778327) (lf 778327)) (node (lf 3277149) (lf 9002902918560800620594) (lf 3277149) (lf 3277149))) (node (node (lf 936836693155233932) (lf 819750793317302296) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 66524279136281) (lf 1099000913752653832) (lf 66524279136281) (lf 66524279136281)) (node (lf 62129856913457) (lf 846753700323491852) (lf 62129856913457) (lf 62129856913457)) (lf 89619862126608)) (node (node (lf 51129237020685) (lf 8043564128240474112028) (lf 51129237020685) (lf 51129237020685)) (node (lf 1153027620231151800) (lf 1004423674189283364) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1007711) (lf 7674593222366639472676) (lf 1007711) (lf 1007711)) (lf 11275624560))) (node (node (node (lf 1597587) (lf 10939662432) (lf 1597587) (lf 1597587)) (node (lf 8486322024707295297670) (lf 837765196524503086) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 16309182611) (lf 1099000917242314812) (lf 16309182611) (lf 16309182611)) (node (lf 3162411) (lf 936842186350690346) (lf 3162411) (lf 3162411))) (node (node (lf 1155085) (lf 837748701971038224) (lf 1155085) (lf 1155085)) (node (lf 8929061901273685835922) (lf 7516979286) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 942187) (lf 1098953083654111240) (lf 942187) (lf 942187)) (node (lf 3285391) (lf 9002947957855609290808) (lf 3285391) (lf 3285391))) (node (node (lf 12013756563) (lf 100063880069144) (lf 12013756563) (lf 12013756563)) (node (lf 94902964506261946789871642) (lf 891817738975625228) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 16577880275) (lf 7305649324896429572116) (lf 16577880275) (lf 16577880275)) (lf 105564055535640)) (node (node (lf 8117414155484147122316) (lf 837755300919853084) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1630279) (lf 1004423674323501094) (lf 1630279) (lf 1630279)) (node (lf 1827007) (lf 1044925280483147812) (lf 1827007) (lf 1827007)) (lf 107214061633582))) (node (node (node (lf 10000375941) (lf 837748699420622864) (lf 10000375941) (lf 10000375941)) (node (lf 1400875) (lf 837769592020877366) (lf 1400875) (lf 1400875)) (node (lf 12618104422856248672278) (lf 936857586962661446) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3522875) (lf 1098979471933243440) (lf 3522875) (lf 3522875))) (node (node (lf 3154255887) (lf 981863890047156240) (lf 3154255887) (lf 3154255887)) (node (lf 7852204053) (lf 122606552866852) (lf 7852204053) (lf 7852204053)) (node (lf 7986815079) (lf 666609713886167052) (lf 7986815079) (lf 7986815079)) (node (lf 3219847) (lf 990906273405468740) (lf 3219847) (lf 3219847))) (node (node (lf 5838659603) (lf 113258019799064) (lf 5838659603) (lf 5838659603)) (node (lf 68723839311931) (lf 1004403881905946644) (lf 68723839311931) (lf 68723839311931)) (node (lf 7986667575) (lf 990873288056373268) (lf 7986667575) (lf 7986667575)) (lf 92369916755996)) (node (node (lf 1564827) (lf 85769960947740) (lf 1564827) (lf 1564827)) (node (lf 1663051) (lf 105015708942384) (lf 1663051) (lf 1663051)) (node (lf 3219847) (lf 846766894463025188) (lf 3219847) (lf 3219847)) (lf 100066497888310))) (node (node (node (lf 13355786375) (lf 8043483056850111528976) (lf 13355786375) (lf 13355786375)) (node (lf 12684927117) (lf 100063880609846) (lf 12684927117) (lf 12684927117)) (node (lf 1810525) (lf 1044957723190165586) (lf 1810525) (lf 1810525)) (node (lf 3162443) (lf 936857579513495600) (lf 3162443) (lf 3162443))) (node (node (lf 9346855575561) (lf 981870486713761816) (lf 9346855575561) (lf 9346855575561)) (node (lf 93696104730989123407757334) (lf 1004400582565707784) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1621361843598311524) (lf 8117333081340843999244) (lf 1621361843598311524) (lf 1621361843598311524)) (lf 878287698908119056)) (node (node (lf 6107144219) (lf 783718704608559132) (lf 6107144219) (lf 6107144219)) (node (lf 516143) (lf 860285396368900132) (lf 516143) (lf 516143)) (node (lf 16846315707) (lf 7674692292762348781588) (lf 16846315707) (lf 16846315707)) (lf 107212853608476)) (node (node (lf 6509830161) (lf 102265856589882) (lf 6509830161) (lf 6509830161)) (node (lf 1810573) (lf 1004406082942500914) (lf 1810573) (lf 1810573)) (node (lf 3326221) (lf 8117504231320823922724) (lf 3326221) (lf 3326221)) (lf 927848738507571264)))) (node (node (node (node (lf 1106053) (lf 119859854393430) (lf 1106053) (lf 1106053)) (node (lf 88859811120685952352403462) (lf 11275305072) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 62128917192721) (lf 1044957721445335096) (lf 62128917192721) (lf 62128917192721)) (node (lf 3440927) (lf 801734195516145706) (lf 3440927) (lf 3440927))) (node (node (lf 5033271307) (lf 8043564121643404345360) (lf 5033271307) (lf 5033271307)) (node (lf 1369155863667154990) (lf 105561170116672) (lf 1369155863667154990) (lf 1369155863667154990)) (node (lf 70925010313297) (lf 738665108900970504) (lf 70925010313297) (lf 70925010313297)) (node (lf 3440993) (lf 9003056040948131495986) (lf 3440993) (lf 3440993))) (node (node (lf 3422724115) (lf 981880382318559256) (lf 3422724115) (lf 3422724115)) (node (lf 66524816023577) (lf 1004392886252634124) (lf 66524816023577) (lf 66524816023577)) (node (lf 13577380161132323012656) (lf 990868890010025996) (lf 13577380161132323012656) (lf 13577380161132323012656)) (lf 89619862323216)) (node (node (lf 85837127663781805736280084) (lf 783712105391308828) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 565315) (lf 1099000915631702052) (lf 565315) (lf 565315)) (node (lf 2105595) (lf 7453250307880231714852) (lf 2105595) (lf 2105595)) (lf 11275624572))) (node (node (node (lf 1409359877) (lf 10939760736) (lf 1409359877) (lf 1409359877)) (node (lf 101716168335497) (lf 864786794020339758) (lf 101716168335497) (lf 101716168335497)) (node (lf 1728661) (lf 122609103093828) (lf 1728661) (lf 1728661)) (node (lf 3244337) (lf 97861098684464) (lf 3244337) (lf 3244337))) (node (node (lf 1206980094170578948) (lf 864770299064221712) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 7852204083) (lf 8322416726) (lf 7852204083) (lf 7852204083)) (node (lf 1892547) (lf 6936804508817045258248) (lf 1892547) (lf 1892547)) (node (lf 3506545) (lf 936852081955340348) (lf 3506545) (lf 3506545))) (node (node (lf 1220629) (lf 102262098051096) (lf 1220629) (lf 1220629)) (node (lf 94905178124557991190806554) (lf 1044940126306500620) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 16309182643) (lf 747678905225494548) (lf 16309182643) (lf 16309182643)) (lf 10939449368)) (node (node (lf 778273) (lf 927827290917290012) (lf 778273) (lf 778273)) (node (lf 15503843527) (lf 1004403883382341674) (lf 15503843527) (lf 15503843527)) (node (lf 8658067569) (lf 801730898189238308) (lf 8658067569) (lf 8658067569)) (lf 864791194952532022))) (node (node (node (lf 1105927) (lf 981863889643962384) (lf 1105927) (lf 1105927)) (node (lf 10994736881380117200906) (lf 864791191529979958) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 51133398278171) (lf 1044957722384859206) (lf 51133398278171) (lf 51133398278171)) (node (lf 3440961) (lf 936852081955274800) (lf 3440961) (lf 3440961))) (node (node (lf 5301985295) (lf 79172891050000) (lf 5301985295) (lf 5301985295)) (node (lf 7852040213) (lf 122609103093823) (lf 7852040213) (lf 7852040213)) (node (lf 16040927463) (lf 9002677717688710758412) (lf 16040927463) (lf 16040927463)) (node (lf 3441021) (lf 1099005860212703300) (lf 3441021) (lf 3441021))) (node (node (lf 100065692762246) (lf 8053768216) (lf 100065692762246) (lf 100065692762246)) (node (lf 4362575901) (lf 1004411578487455764) (lf 4362575901) (lf 4362575901)) (node (lf 70926621122665) (lf 801722102096216084) (lf 70926621122665) (lf 70926621122665)) (lf 819744752848519196)) (node (node (lf 1564815) (lf 864786797241565230) (lf 1564815) (lf 1564815)) (node (lf 12175328513094792527882) (lf 12818350128) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 3293443) (lf 7748479277853414228004) (lf 3293443) (lf 3293443)) (lf 927843788759089210))) (node (node (node (lf 13356032135) (lf 702640715028725776) (lf 13356032135) (lf 13356032135)) (node (lf 103365502861452) (lf 927843783591706682) (lf 103365502861452) (lf 103365502861452)) (node (lf 68725987057693) (lf 1099005867393450088) (lf 68725987057693) (lf 68725987057693)) (node (lf 3359055) (lf 990906273405468720) (lf 3359055) (lf 3359055))) (node (node (lf 18143082815497) (lf 85770228695064) (lf 18143082815497) (lf 18143082815497)) (node (lf 135802102669479) (lf 1004406080123928584) (lf 135802102669479) (lf 135802102669479)) (node (lf 8255266891) (lf 76970377740300) (lf 8255266891) (lf 8255266891)) (lf 878297594512916496)) (node (node (lf 12550643867) (lf 927833892684677148) (lf 12550643867) (lf 12550643867)) (node (lf 1564847) (lf 860290893927120932) (lf 1564847) (lf 1564847)) (node (lf 70926889558109) (lf 936830091722784788) (lf 70926889558109) (lf 70926889558109)) (lf 107212853706780)) (node (node (lf 12953329809) (lf 105564391473216) (lf 12953329809) (lf 12953329809)) (node (lf 61028331806795) (lf 1004418177570586674) (lf 61028331806795) (lf 61028331806795)) (node (lf 3178773) (lf 9003001990056021557284) (lf 3178773) (lf 3178773)) (lf 107215269396544)))) (node (node (node (node (lf 1597573) (lf 10939727958) (lf 1597573) (lf 1597573)) (node (lf 100616656707719) (lf 819750795464851502) (lf 100616656707719) (lf 100616656707719)) (node (lf 1728595) (lf 122608163520572) (lf 1728595) (lf 1728595)) (node (lf 3195173) (lf 936842186350526506) (lf 3195173) (lf 3195173))) (node (node (lf 5033517067) (lf 783705508321542160) (lf 5033517067) (lf 5033517067)) (node (lf 102816619585683) (lf 113256140816462) (lf 102816619585683) (lf 102816619585683)) (node (lf 106390194929471084095471648) (lf 8117306057544056471560) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 3539297) (lf 8117414170323392626744) (lf 3539297) (lf 3539297))) (node (node (lf 5570256915) (lf 95665833492504) (lf 5570256915) (lf 5570256915)) (node (lf 12416630952) (lf 122604942131212) (lf 12416630952) (lf 12416630952)) (node (lf 7852679219) (lf 8560280119092047478796) (lf 7852679219) (lf 7852679219)) (lf 107212852920344)) (node (node (lf 103914654638229) (lf 819740901605031964) (lf 103914654638229) (lf 103914654638229)) (node (lf 1630403) (lf 860288695038050342) (lf 1630403) (lf 1630403)) (node (lf 2105535) (lf 801730896981262372) (lf 2105535) (lf 2105535)) (lf 864786796906020910))) (node (node (node (lf 2483134469) (lf 10939760752) (lf 2483134469) (lf 2483134469)) (node (lf 128105521160357) (lf 95665028513838) (lf 128105521160357) (lf 128105521160357)) (node (lf 1810581) (lf 122609640030276) (lf 1810581) (lf 1810581)) (node (lf 3408183) (lf 846777889042399280) (lf 3408183) (lf 3408183))) (node (node (lf 10537279629) (lf 864770301345923088) (lf 10537279629) (lf 10537279629)) (node (lf 3422855189) (lf 119855089844314) (lf 3422855189) (lf 3422855189)) (node (lf 7852597349) (lf 7674692286165279014920) (lf 7852597349) (lf 7852597349)) (node (lf 3277173) (lf 8117504244514963456060) (lf 3277173) (lf 3277173))) (node (node (lf 10537312403) (lf 105558888153112) (lf 10537312403) (lf 10537312403)) (node (lf 7010609527555859234970) (lf 860277698713649172) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 8389599349) (lf 9002776801278559600660) (lf 8389599349) (lf 8389599349)) (lf 13087014936)) (node (node (lf 86441664369572614215221262) (lf 85769423863836) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 14027382921) (lf 122606955561002) (lf 14027382921) (lf 14027382921)) (node (lf 8658034785) (lf 8560090981101837107236) (lf 8658034785) (lf 8658034785)) (lf 100066497577014))) (node (node (node (lf 4764803079) (lf 79173158895632) (lf 4764803079) (lf 4764803079)) (node (lf 102816082649227) (lf 100063075024950) (lf 102816082649227) (lf 102816082649227)) (node (lf 67626072694811) (lf 1044957722653294666) (lf 67626072694811) (lf 67626072694811)) (node (lf 3547567) (lf 1098981670956531760) (lf 3547567) (lf 3547567))) (node (node (lf 13892722831) (lf 79173159682064) (lf 13892722831) (lf 13892722831)) (node (lf 31339772796967) (lf 1004379691844468744) (lf 31339772796967) (lf 31339772796967)) (node (lf 16040911047) (lf 6789140486433576091660) (lf 16040911047) (lf 16040911047)) (lf 3383707)) (node (node (lf 84626873552489231146975240) (lf 119854821228568) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 12953559227) (lf 1004423673115541524) (lf 12953559227) (lf 12953559227)) (node (lf 13872528070710259417144) (lf 8560090972305744085012) (lf 13872528070710259417144) (lf 13872528070710259417144)) (lf 864780749122306076)) (node (node (lf 2214830105) (lf 95668786921518) (lf 2214830105) (lf 2214830105)) (node (lf 14698504331) (lf 122609505796144) (lf 14698504331) (lf 14698504331)) (node (lf 3178761) (lf 936838887815807012) (lf 3178761) (lf 3178761)) (lf 107214866743354))) (node (node (node (lf 1188959098322862084) (lf 864783497096069136) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 91277957943850287122137102) (lf 102262098362426) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1567320846489067548) (lf 6567671468958578475016) (lf 1567320846489067548) (lf 1567320846489067548)) (node (lf 3162451) (lf 6936804531906789441586) (lf 3162451) (lf 3162451))) (node (node (lf 44533509398541) (lf 105564391079960) (lf 44533509398541) (lf 44533509398541)) (node (lf 9076653869361651826838) (lf 1004411577682149384) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 7584211023) (lf 1098955282677366796) (lf 7584211023) (lf 7584211023)) (lf 878304191582781456)) (node (node (lf 12550627467) (lf 92369446633500) (lf 12550627467) (lf 12550627467)) (node (lf 96718788228421268288241712) (lf 891817740586237988) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 114852675792889672658288700) (lf 8117504222524730900500) (lf 114852675792889672658288700) (lf 114852675792889672658288700)) (lf 105564391891008)) (node (node (lf 417827) (lf 113260972867662) (lf 417827) (lf 417827)) (node (lf 100949364644900102929465358) (lf 1098983324385181746) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 3408153) (lf 846767993437683750) (lf 3408153) (lf 3408153)) (lf 107215269593152))))) (node (node (node (node (node (lf 155653) (lf 113262784675918) (lf 155653) (lf 155653)) (node (lf 1351717) (lf 11275305046) (lf 1351717) (lf 1351717)) (node (lf 8781650092566125297806) (lf 891817741928415288) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 3375389) (lf 7674647266661679644710) (lf 3375389) (lf 3375389))) (node (node (lf 9731907717) (lf 92368641327120) (lf 9731907717) (lf 9731907717)) (node (lf 1071961176664260750) (lf 102262903865402) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1826911) (lf 9002641686692668473352) (lf 1826911) (lf 1826911)) (node (lf 3490135) (lf 8560136024794692288562) (lf 3490135) (lf 3490135))) (node (node (lf 82209907429036952849072136) (lf 11275206680) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 8120639543) (lf 1004423672310235144) (lf 8120639543) (lf 8120639543)) (node (lf 16040911023) (lf 7674674273965792755724) (lf 16040911023) (lf 16040911023)) (lf 89619862044688)) (node (node (lf 51129237069837) (lf 7084333436405832597532) (lf 51129237069837) (lf 51129237069837)) (node (lf 141300197728441) (lf 936853736860024868) (lf 141300197728441) (lf 141300197728441)) (node (lf 1056887) (lf 9003056024455457079316) (lf 1056887) (lf 1056887)) (lf 119859855032410))) (node (node (node (lf 1204363) (lf 119859854573658) (lf 1204363) (lf 1204363)) (node (lf 8486322024707362447522) (lf 7084387489496965791790) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 12470512453668770955282) (lf 1004423675799896124) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 3211559) (lf 6936804527508742930474) (lf 3211559) (lf 3211559))) (node (node (lf 13624369291) (lf 819734305072136208) (lf 13624369291) (lf 13624369291)) (node (lf 1089973376620322978) (lf 113257751642190) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 942183) (lf 828737101985349640) (lf 942183) (lf 942183)) (node (lf 3211625) (lf 1044936275599589432) (lf 3211625) (lf 3211625))) (node (node (lf 14161191059) (lf 100062001020952) (lf 14161191059) (lf 14161191059)) (node (lf 32439015923739) (lf 1004406080392364044) (lf 32439015923739) (lf 32439015923739)) (node (lf 16846332147) (lf 6789140490831622602772) (lf 16846332147) (lf 16846332147)) (lf 100066497314840)) (node (node (lf 8117288054694580748428) (lf 837755299040804892) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1459221259480481796) (lf 1004413778718703654) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 2023647) (lf 909817289648767012) (lf 2023647) (lf 2023647)) (lf 95668451278894))) (node (node (node (lf 9463472261) (lf 92368640606224) (lf 9463472261) (lf 9463472261)) (node (lf 1044928033423917192) (lf 95665565597742) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 47834326425623) (lf 134155384815684) (lf 47834326425623) (lf 47834326425623)) (node (lf 3391803) (lf 945857082320945200) (lf 3391803) (lf 3391803))) (node (node (lf 1286285) (lf 79172354097168) (lf 1286285) (lf 1286285)) (node (lf 7852236857) (lf 8322482288) (lf 7852236857) (lf 7852236857)) (node (lf 6778560549) (lf 9002947931467330224136) (lf 6778560549) (lf 6778560549)) (node (lf 3506553) (lf 936857579513495620) (lf 3506553) (lf 3506553))) (node (node (lf 3691192343) (lf 113255469662232) (lf 3691192343) (lf 3691192343)) (node (lf 1548349) (lf 860285395295158292) (lf 1548349) (lf 1548349)) (node (lf 8121147495) (lf 891794094777827348) (lf 8121147495) (lf 8121147495)) (lf 10939760664)) (node (node (lf 1826977) (lf 85769423945756) (lf 1826977) (lf 1826977)) (node (lf 1712265) (lf 1044957720505810986) (lf 1712265) (lf 1712265)) (node (lf 2105536) (lf 8117396144929766834212) (lf 2105536) (lf 2105536)) (lf 107214598438966))) (node (node (node (lf 9597689991) (lf 7084252365015470014480) (lf 9597689991) (lf 9597689991)) (node (lf 12684976269) (lf 100063880413238) (lf 12684976269) (lf 12684976269)) (node (lf 9224371956933029675162) (lf 1044957723055947856) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3342661) (lf 120952453627952) (lf 3342661) (lf 3342661))) (node (node (lf 13892968591) (lf 864776894657298456) (lf 13892968591) (lf 13892968591)) (node (lf 93694038668630720082395158) (lf 860280996443275272) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1908841) (lf 8117306059743079727116) (lf 1908841) (lf 1908841)) (lf 89619861536784)) (node (node (lf 10330428900450345582600) (lf 8053981208) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 532543) (lf 1004396186398179364) (lf 532543) (lf 532543)) (node (lf 8255266907) (lf 8560117993903508357140) (lf 8255266907) (lf 8255266907)) (lf 89620667432988)) (node (node (lf 4362346521) (lf 864793394311331898) (lf 4362346521) (lf 4362346521)) (node (lf 1810641) (lf 134155384815664) (lf 1810641) (lf 1810641)) (node (lf 3195149) (lf 7674755351953225105444) (lf 3195149) (lf 3195149)) (lf 102265521143866)))) (node (node (node (node (lf 155659) (lf 113262784872526) (lf 155659) (lf 155659)) (node (lf 1368103) (lf 11275272288) (lf 1368103) (lf 1368103)) (node (lf 62128917192783) (lf 1004418177973239864) (lf 62128917192783) (lf 62128917192783)) (node (lf 3522845) (lf 936839987327434790) (lf 3522845) (lf 3522845))) (node (node (lf 1138699) (lf 6862972500923845558288) (lf 1138699) (lf 1138699)) (node (lf 62126769446959) (lf 105560633163840) (lf 62126769446959) (lf 62126769446959)) (node (lf 778319) (lf 7674512142180183867400) (lf 778319) (lf 778319)) (node (lf 3318163) (lf 9002947954557074407474) (lf 3318163) (lf 3318163))) (node (node (lf 936836693155233928) (lf 837765192095219736) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 4362543129) (lf 860268902083624972) (lf 4362543129) (lf 4362543129)) (node (lf 70926084153393) (lf 7674692288364302270476) (lf 70926084153393) (lf 70926084153393)) (lf 107212048171024)) (node (node (lf 51131384569877) (lf 783712103512260636) (lf 51131384569877) (lf 51131384569877)) (node (lf 9445602264933595545760) (lf 1044940127917113380) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 974959) (lf 765702099828031524) (lf 974959) (lf 974959)) (lf 13087604848))) (node (node (node (lf 7158066364012550996100) (lf 13087146080) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 101716168335525) (lf 864786791738638382) (lf 101716168335525) (lf 101716168335525)) (node (lf 1089990970752647314) (lf 108864469516356) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 3195179) (lf 1098971775351947306) (lf 3195179) (lf 3195179))) (node (node (lf 9887580933094851559428) (lf 837748703044780048) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 4094107699) (lf 8053850198) (lf 4094107699) (lf 4094107699)) (node (lf 876579) (lf 6936777487219280986120) (lf 876579) (lf 876579)) (node (lf 3375473) (lf 8560280143281303289912) (lf 3375473) (lf 3375473))) (node (node (lf 14161240211) (lf 927843783054671896) (lf 14161240211) (lf 14161240211)) (node (lf 94905178124558541550665770) (lf 1004411577950584844) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 16577880243) (lf 7674584206371291693076) (lf 16577880243) (lf 16577880243)) (lf 107215269134360)) (node (node (lf 8117414157133615890572) (lf 864776896805077020) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 47834057990151) (lf 1044957720237375526) (lf 47834057990151) (lf 47834057990151)) (node (lf 9445859000902036996286) (lf 1098968476816900132) (lf 9445859000902036996286) (lf 9445859000902036996286)) (lf 95668451377198))) (node (node (node (lf 11074117765) (lf 864770297587499024) (lf 11074117765) (lf 11074117765)) (node (lf 58827026554891) (lf 8043618185729653817398) (lf 58827026554891) (lf 58827026554891)) (node (lf 12618104422856248573974) (lf 1004418178912763974) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 3350935) (lf 103358656905264) (lf 3350935) (lf 3350935))) (node (node (lf 5301739535) (lf 981863891120898064) (lf 5301739535) (lf 5301739535)) (node (lf 4093943829) (lf 122606687084582) (lf 4093943829) (lf 4093943829)) (node (lf 7047274567) (lf 6936642381429482881036) (lf 7047274567) (lf 7047274567)) (node (lf 3375485) (lf 1044949469739221060) (lf 3375485) (lf 3375485))) (node (node (lf 5838921751) (lf 119852807929880) (lf 5838921751) (lf 5838921751)) (node (lf 4094124061) (lf 1004406080929234964) (lf 4094124061) (lf 4094124061)) (node (lf 16577880247) (lf 1044916484390125588) (lf 16577880247) (lf 16577880247)) (lf 107213659275292)) (node (node (lf 1826971) (lf 85770229383196) (lf 1826971) (lf 1826971)) (node (lf 58829979639883) (lf 122607894986800) (lf 58829979639883) (lf 58829979639883)) (node (lf 3227907) (lf 7305757420083579682852) (lf 3227907) (lf 3227907)) (lf 107214598537270))) (node (node (node (lf 11208351879) (lf 702640713149677584) (lf 11208351879) (lf 11208351879)) (node (lf 1548453) (lf 864793389479493690) (lf 1548453) (lf 1548453)) (node (lf 68725987057755) (lf 1099000918718709842) (lf 68725987057755) (lf 68725987057755)) (node (lf 3195211) (lf 1098987168514752560) (lf 3195211) (lf 3195211))) (node (node (lf 26939175854093) (lf 85768349646872) (lf 26939175854093) (lf 26939175854093)) (node (lf 101717107957927) (lf 860288693024784392) (lf 101717107957927) (lf 101717107957927)) (node (lf 15638257833) (lf 801717702841729036) (lf 15638257833) (lf 15638257833)) (lf 92369916657680)) (node (node (lf 6107389979) (lf 819747501627588636) (lf 6107389979) (lf 6107389979)) (node (lf 1581247) (lf 1004400584444756004) (lf 1581247) (lf 1581247)) (node (lf 16846119099) (lf 8117414150532183326740) (lf 16846119099) (lf 16846119099)) (lf 89620667629596)) (node (node (lf 6510092321) (lf 102265856655418) (lf 6510092321) (lf 6510092321)) (node (lf 120960239353996) (lf 105015306387506) (lf 120960239353996) (lf 120960239353996)) (node (lf 3457297) (lf 8560226089090658467876) (lf 3457297) (lf 3457297)) (lf 107215269314624)))) (node (node (node (node (lf 1138821) (lf 10939531350) (lf 1138821) (lf 1138821)) (node (lf 100617059377319) (lf 11275305080) (lf 100617059377319) (lf 100617059377319)) (node (lf 1712335) (lf 1098983324787834936) (lf 1712335) (lf 1712335)) (node (lf 3490079) (lf 828755793683021866) (lf 3490079) (lf 3490079))) (node (node (lf 2885804043) (lf 783705506442493968) (lf 2885804043) (lf 2885804043)) (node (lf 1369155862660497424) (lf 105561438552128) (lf 1369155862660497424) (lf 1369155862660497424)) (node (lf 70925010313249) (lf 6567779555349635563528) (lf 70925010313249) (lf 70925010313249)) (node (lf 3473761) (lf 846777889579302968) (lf 3473761) (lf 3473761))) (node (node (lf 5570207763) (lf 95663954444312) (lf 5570207763) (lf 5570207763)) (node (lf 106115288719529) (lf 1004393985764278284) (lf 106115288719529) (lf 106115288719529)) (node (lf 111225898279995991730552880) (lf 8117504218126684389388) (lf 111225898279995991730552880) (lf 111225898279995991730552880)) (lf 107212048367632)) (node (node (lf 85837127663781805736280076) (lf 6863008536317934354460) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 581699) (lf 1004396186532397094) (lf 581699) (lf 581699)) (node (lf 2105591) (lf 7674611236765148987428) (lf 2105591) (lf 2105591)) (lf 13087604860))) (node (node (node (lf 2483101701) (lf 13087244384) (lf 2483101701) (lf 2483101701)) (node (lf 128105521160359) (lf 864786794288775214) (lf 128105521160359) (lf 128105521160359)) (node (lf 16443482323) (lf 114354578554943) (lf 16443482323) (lf 16443482323)) (node (lf 3375413) (lf 936846584397054000) (lf 3375413) (lf 3375413))) (node (node (lf 1206980094371930116) (lf 8043645186436697161744) (lf 1206980094371930116) (lf 1206980094371930116)) (node (lf 4094058533) (lf 119854284406874) (lf 4094058533) (lf 4094058533)) (node (lf 1990851) (lf 7674674271766769500168) (lf 1990851) (lf 1990851)) (node (lf 3539313) (lf 1044938474622844988) (lf 3539313) (lf 3539313))) (node (node (lf 1677893651) (lf 102262634922008) (lf 1677893651) (lf 1677893651)) (node (lf 103916399648939) (lf 1044957718492545036) (lf 103916399648939) (lf 103916399648939)) (node (lf 9224480056519836713138) (lf 7674593213570546450452) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 13086933016)) (node (node (lf 221207) (lf 927827291588378652) (lf 221207) (lf 221207)) (node (lf 13893165191) (lf 860290894329774122) (lf 13893165191) (lf 13893165191)) (node (lf 8658067553) (lf 7305712384087305895972) (lf 8658067553) (lf 8658067553)) (lf 878307492667850806))) (node (node (node (lf 1006706695) (lf 79171279847440) (lf 1006706695) (lf 1006706695)) (node (lf 12550791339) (lf 864791192066850870) (lf 12550791339) (lf 12550791339)) (node (lf 67626206978123) (lf 1099000917913403462) (lf 67626206978123) (lf 67626206978123)) (node (lf 3473729) (lf 945859281344233520) (lf 3473729) (lf 3473729))) (node (node (lf 9731956875) (lf 79173159485456) (lf 9731956875) (lf 9731956875)) (node (lf 11363716799950966112292) (lf 122609640030271) (lf 11363716799950966112292) (lf 11363716799950966112292)) (node (lf 16577798375) (lf 6272631652368769122316) (lf 16577798375) (lf 16577798375)) (node (lf 3506557) (lf 9003002008747719229510) (lf 3506557) (lf 3506557))) (node (node (lf 13745439023113) (lf 8322203672) (lf 13745439023113) (lf 13745439023113)) (node (lf 8389140541) (lf 1004413777510744084) (lf 8389140541) (lf 8389140541)) (node (lf 66528306077753) (lf 7305712375291212873748) (lf 66528306077753) (lf 66528306077753)) (lf 878301993364799516)) (node (node (lf 1826959) (lf 95668786692142) (lf 1826959) (lf 1826959)) (node (lf 12175328519691862294538) (lf 14965833776) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 3318163) (lf 8117414159328276348964) (lf 3318163) (lf 3318163)) (lf 927848738104918074))) (node (node (node (lf 7305658333200028598407) (lf 783718703803252752) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1433647) (lf 927843784262795322) (lf 1433647) (lf 1433647)) (node (lf 1567320846489067610) (lf 5460866824533992112136) (lf 1567320846489067610) (lf 1567320846489067610)) (node (lf 3457359) (lf 1044949469739221040) (lf 3457359) (lf 3457359))) (node (node (lf 26939175837705) (lf 95668786282520) (lf 26939175837705) (lf 26939175837705)) (node (lf 7010591510958326464662) (lf 105012487815176) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 7181262891) (lf 936825693676109836) (lf 7181262891) (lf 7181262891)) (lf 819744752043212816)) (node (node (lf 14698127515) (lf 92369446420508) (lf 14698127515) (lf 14698127515)) (node (lf 1581121) (lf 1004406082002976804) (lf 1581121) (lf 1581121)) (node (lf 68727329235005) (lf 1098959680724041748) (lf 68727329235005) (lf 68727329235005)) (lf 95668787241006)) (node (node (lf 303139) (lf 105564391538752) (lf 303139) (lf 303139)) (node (lf 61028197556295) (lf 1004423675128807474) (lf 61028197556295) (lf 61028197556295)) (node (lf 3277077) (lf 9003056033251550101540) (lf 3277077) (lf 3277077)) (lf 105564055928896)))) (node (node (node (node (lf 1138823) (lf 10939760726) (lf 1138823) (lf 1138823)) (node (lf 127005875314855) (lf 819750796135940142) (lf 127005875314855) (lf 127005875314855)) (node (lf 50033618214931) (lf 1004411581171810364) (lf 50033618214931) (lf 50033618214931)) (node (lf 3227941) (lf 1098971775351783466) (lf 3227941) (lf 3227941))) (node (node (lf 13624254603) (lf 7084369458605781860368) (lf 13624254603) (lf 13624254603)) (node (lf 133603213631667) (lf 981897974907617358) (lf 133603213631667) (lf 133603213631667)) (node (lf 12987084341976450596896) (lf 9002749773083725561864) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 3162467) (lf 8560136028093227171896) (lf 3162467) (lf 3162467))) (node (node (lf 5570453523) (lf 837769590141796376) (lf 5570453523) (lf 5570453523)) (node (lf 105565532897448) (lf 1004400582834143244) (lf 105565532897448) (lf 105565532897448)) (node (lf 7986896979) (lf 9003001976861882023948) (lf 7986896979) (lf 7986896979)) (lf 11275624472)) (node (node (lf 103914386137229) (lf 819740902141902876) (lf 103914386137229) (lf 103914386137229)) (node (lf 1663171) (lf 1004403883113906214) (lf 1663171) (lf 1663171)) (node (lf 2056439) (lf 828752495148138532) (lf 2056439) (lf 2056439)) (lf 878307492130979886))) (node (node (node (lf 4630618117) (lf 13087244400) (lf 4630618117) (lf 4630618117)) (node (lf 128104447385737) (lf 981880382721572910) (lf 128104447385737) (lf 128104447385737)) (node (lf 2007189) (lf 122610311200836) (lf 2007189) (lf 2007189)) (node (lf 3424567) (lf 101159633616944) (lf 3424567) (lf 3424567))) (node (node (lf 10537279629) (lf 864770301614358544) (lf 10537279629) (lf 10537279629)) (node (lf 7852154917) (lf 119855089909850) (lf 7852154917) (lf 7852154917)) (node (lf 7047258181) (lf 8117414143935113560072) (lf 7047258181) (lf 7047258181)) (node (lf 3252619) (lf 8560226102284798001212) (lf 3252619) (lf 3252619))) (node (node (lf 10537312389) (lf 105559559241752) (lf 10537312389) (lf 10537312389)) (node (lf 9224227824150620029098) (lf 1004392886789505044) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 8121131109) (lf 801722100888240148) (lf 8121131109) (lf 8121131109)) (lf 10939662360)) (node (node (lf 1319067) (lf 85770229170204) (lf 1319067) (lf 1319067)) (node (lf 1908935) (lf 891817740988891178) (lf 1908935) (lf 1908935)) (node (lf 8658034753) (lf 9002812838871671652388) (lf 8658034753) (lf 8658034753)) (lf 107214598225974))) (node (node (node (lf 2617368583) (lf 756690508969115664) (lf 2617368583) (lf 2617368583)) (node (lf 837765199679471754) (lf 100063611895862) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 104576584825608357357961242) (lf 1099000918181838922) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3178821) (lf 108856349327408) (lf 3178821) (lf 3178821))) (node (node (lf 11745222795) (lf 92369445945368) (lf 11745222795) (lf 11745222795)) (node (lf 30239992635415) (lf 1004384089891045384) (lf 30239992635415) (lf 30239992635415)) (node (lf 16040911015) (lf 6936714439023520940044) (lf 16040911015) (lf 16040911015)) (lf 3408255)) (node (node (lf 10330320810210796666888) (lf 119855089664024) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 106115557187741) (lf 1044957719029415956) (lf 106115557187741) (lf 106115557187741)) (node (lf 13872528070710125199416) (lf 9002812830075578630164) (lf 13872528070710125199416) (lf 13872528070710125199416)) (lf 878307490923020316)) (node (node (lf 2214830097) (lf 864791195288076342) (lf 2214830097) (lf 2214830097)) (node (lf 981897982089117834) (lf 122609640030256) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 3211529) (lf 1098968476817063972) (lf 3211529) (lf 3211529)) (lf 102265521045562))) (node (node (node (lf 1188963496369373188) (lf 927833891879370768) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 91277957943849737030778894) (lf 102262635233338) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 1810651) (lf 6789032397843495747592) (lf 1810651) (lf 1810651)) (node (lf 3277139) (lf 9002839868166017318962) (lf 3277139) (lf 3277139))) (node (node (lf 44533509398537) (lf 113260972589080) (lf 44533509398537) (lf 44533509398537)) (node (lf 9076653868811560468630) (lf 909832137216704520) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 7584210991) (lf 6936777489418304241676) (lf 7584210991) (lf 7584210991)) (lf 864780748316999696)) (node (node (lf 14698111115) (lf 92369446699036) (lf 14698111115) (lf 14698111115)) (node (lf 96718788228421268288241696) (lf 1004411579561197604) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 14020102025499227422780) (lf 8560226080294565445652) (lf 14020102025499227422780) (lf 14020102025499227422780)) (lf 107215269986368)) (node (node (lf 1351843) (lf 113260972933198) (lf 1351843) (lf 1351843)) (node (lf 100949364644900102929432590) (lf 1099000916571226162) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 3424537) (lf 91264028901414) (lf 3424537) (lf 3424537)) (lf 105564056027200))))) (node (node (node (node (node (lf 548869) (lf 113260637323342) (lf 548869) (lf 548869)) (node (lf 1315106069256880132) (lf 119858042503258) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 8781650092566125265038) (lf 1004411580903374904) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 3391773) (lf 6936804525309719674918) (lf 3391773) (lf 3391773))) (node (node (lf 11342520453) (lf 92368641392656) (lf 11342520453) (lf 11342520453)) (node (lf 1071961176664227982) (lf 927847083871420480) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 794719) (lf 6051198663690790535176) (lf 794719) (lf 794719)) (node (lf 3539287) (lf 9002857882564526833714) (lf 3539287) (lf 3539287))) (node (node (lf 720655664502898824) (lf 11275272216) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 35737953558553) (lf 1044940126038065160) (lf 35737953558553) (lf 35737953558553)) (node (lf 16040714415) (lf 8560117989505461846028) (lf 16040714415) (lf 16040714415)) (lf 981874338628845584)) (node (node (lf 51129505521677) (lf 7600842270470639566876) (lf 51129505521677) (lf 51129505521677)) (node (lf 141300197728417) (lf 1004417077119418404) (lf 141300197728417) (lf 141300197728417)) (node (lf 1056863) (lf 747687701318516772) (lf 1056863) (lf 1056863)) (lf 11275624544))) (node (node (node (lf 1335435) (lf 119859854639194) (lf 1335435) (lf 1335435)) (node (lf 8486285992611741450374) (lf 837765194645454894) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 16309248211) (lf 1044940129527726140) (lf 16309248211) (lf 16309248211)) (node (lf 3227943) (lf 7453331375972059414570) (lf 3227943) (lf 3227943))) (node (node (lf 13624500363) (lf 819734305340571664) (lf 13624500363) (lf 13624500363)) (node (lf 1089971177395601554) (lf 113258020077646) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 843843) (lf 846751500763267080) (lf 843843) (lf 843843)) (node (lf 3309929) (lf 1098979471933341752) (lf 3309929) (lf 3309929))) (node (node (lf 12013723795) (lf 100063074762776) (lf 12013723795) (lf 12013723795)) (node (lf 67623924949035) (lf 105012756250636) (lf 67623924949035) (lf 67623924949035)) (node (lf 16443662547) (lf 6936714443421567451156) (lf 16443662547) (lf 16443662547)) (lf 107214597963800)) (node (node (lf 8117414157133615939732) (lf 837755300114546716) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1459221259480481796) (lf 1004417077253636134) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 1958111) (lf 936838887815643172) (lf 1958111) (lf 1958111)) (lf 107214061568046))) (node (node (node (lf 10000343173) (lf 783705503086870544) (lf 10000343173) (lf 10000343173)) (node (lf 1044936279962468488) (lf 95665834033198) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 65426780905495) (lf 909835989198389318) (lf 65426780905495) (lf 65426780905495)) (node (lf 3440955) (lf 990893079265738800) (lf 3440955) (lf 3440955))) (node (node (lf 1171471) (lf 79172890968080) (lf 1171471) (lf 1171471)) (node (lf 3825508373) (lf 122604673818632) (lf 3825508373) (lf 3825508373)) (node (lf 1892455) (lf 9003001974662858768392) (lf 1892455) (lf 1892455)) (node (lf 3539321) (lf 1098987168514752580) (lf 3539321) (lf 3539321))) (node (node (lf 5838675991) (lf 113256140750872) (lf 5838675991) (lf 5838675991)) (node (lf 4362575931) (lf 1004400583371014164) (lf 4362575931) (lf 4362575931)) (node (lf 8121147479) (lf 909808493555744788) (lf 8121147479) (lf 8121147479)) (lf 8322048024)) (node (node (lf 1269911) (lf 85769960816668) (lf 1269911) (lf 1269911)) (node (lf 1908873) (lf 1099000916034355242) (lf 1908873) (lf 1908873)) (node (lf 3162371) (lf 8560118002699601379364) (lf 3162371) (lf 3162371)) (lf 100066497855542))) (node (node (node (lf 10134560903) (lf 7600761199080276983824) (lf 10134560903) (lf 10134560903)) (node (lf 1548459) (lf 100063612108854) (lf 1548459) (lf 1548459)) (node (lf 9224371956933029609626) (lf 1099000918584492112) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3162439) (lf 127550328700976) (lf 3162439) (lf 3162439))) (node (node (lf 7600842263877932630150) (lf 927827290380009496) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 93696104730989123407855654) (lf 105012487651336) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 66528037642343) (lf 9002749775282748817420) (lf 66528037642343) (lf 66528037642343)) (lf 107212047581200)) (node (node (lf 1269787) (lf 8322416664) (lf 1269787) (lf 1269787)) (node (lf 516155) (lf 105014366699556) (lf 516155) (lf 516155)) (node (lf 8255135803) (lf 9002839851673342902292) (lf 8255135803) (lf 8255135803)) (lf 107212853477404)) (node (node (lf 6509830169) (lf 927843789094633530) (lf 6509830169) (lf 6509830169)) (node (lf 14832771213) (lf 860288695843356722) (lf 14832771213) (lf 14832771213)) (node (lf 3244301) (lf 8117477209723059650596) (lf 3244301) (lf 3244301)) (lf 107214866972730)))) (node (node (node (node (lf 286739) (lf 113260637421646) (lf 286739) (lf 286739)) (node (lf 10847144907794593103878) (lf 11275305056) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 53331750412305) (lf 1004423675531460664) (lf 53331750412305) (lf 53331750412305)) (node (lf 3359007) (lf 1098969576328691750) (lf 3359007) (lf 3359007))) (node (node (lf 1812045835) (lf 7084333429808762830864) (lf 1812045835) (lf 1812045835)) (node (lf 62125695688721) (lf 981890279399964736) (lf 62125695688721) (lf 62125695688721)) (node (lf 1827035) (lf 8117233999950018412552) (lf 1827035) (lf 1827035)) (node (lf 3375457) (lf 8560280139982768406578) (lf 3375457) (lf 3375457))) (node (node (lf 936836693155217544) (lf 864786790262095896) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 8120705081) (lf 1004384090159480844) (lf 8120705081) (lf 8120705081)) (node (lf 62129454063665) (lf 9002857861673805905932) (lf 62129454063665) (lf 62129454063665)) (lf 89619862257680)) (node (node (lf 51131384569869) (lf 783712104586002460) (lf 51131384569869) (lf 51131384569869)) (node (lf 1153027620231151776) (lf 1044957720103157796) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 974943) (lf 6567806592340562624548) (lf 974943) (lf 974943)) (lf 11275624568))) (node (node (node (lf 1089541) (lf 10939727968) (lf 1089541) (lf 1089541)) (node (lf 92919941079177) (lf 864786792409727022) (lf 92919941079177) (lf 92919941079177)) (node (lf 1810643) (lf 122608834625604) (lf 1810643) (lf 1810643)) (node (lf 3326251) (lf 828760191729549360) (lf 3326251) (lf 3326251))) (node (node (lf 1206973497100812292) (lf 837748703581650960) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 3825623077) (lf 8322285654) (lf 3825623077) (lf 3825623077)) (node (lf 106994141370981130044981282) (lf 7674647250169005228040) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3457393) (lf 9003002001051137835064) (lf 3457393) (lf 3457393))) (node (node (lf 14161436819) (lf 102260353220632) (lf 14161436819) (lf 14161436819)) (node (lf 94905178124558541550665754) (lf 1004418175020449804) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 16846315731) (lf 8560027921910960783380) (lf 16846315731) (lf 16846315731)) (lf 113260637044760)) (node (node (lf 270363) (lf 864776897878818844) (lf 270363) (lf 270363)) (node (lf 12027736546106338197510) (lf 1099000915765919782) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 2105473) (lf 6789203550022498926628) (lf 2105473) (lf 2105473)) (lf 107214061666350))) (node (node (node (lf 11074183301) (lf 927820693310210064) (lf 11074183301) (lf 11074183301)) (node (lf 10994520702000933650442) (lf 837769593765707830) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 1794139) (lf 1004423676470984774) (lf 1794139) (lf 1794139)) (node (lf 3375425) (lf 891816085010481200) (lf 3375425) (lf 3375425))) (node (node (lf 5301723147) (lf 981863891926204432) (lf 5301723147) (lf 5301723147)) (node (lf 7852236837) (lf 14965833791) (lf 7852236837) (lf 7852236837)) (node (lf 7047274535) (lf 666609715228344332) (lf 7047274535) (lf 7047274535)) (node (lf 3391869) (lf 1098992666072973380) (lf 3391869) (lf 3391869))) (node (node (lf 12282159251) (lf 6443155480) (lf 12282159251) (lf 12282159251)) (node (lf 8389107771) (lf 105013293121556) (lf 8389107771) (lf 8389107771)) (node (lf 16577781943) (lf 1098959680723877908) (lf 16577781943) (lf 16577781943)) (lf 783715955829489692)) (node (node (lf 1237135) (lf 85770229448732) (lf 1237135) (lf 1237135)) (node (lf 12175328519692063694914) (lf 105015977410608) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 3260675) (lf 7453331372673524531236) (lf 3260675) (lf 3260675)) (lf 864793393975787578))) (node (node (node (lf 13355835527) (lf 702640714223419408) (lf 13355835527) (lf 13355835527)) (node (lf 1351821) (lf 864793390553235514) (lf 1351821) (lf 1351821)) (node (lf 53332555816989) (lf 1044957723861254236) (lf 53332555816989) (lf 53332555816989)) (node (lf 3260747) (lf 936859778536783920) (lf 3260747) (lf 3260747))) (node (node (lf 44531361898509) (lf 85769423388696) (lf 44531361898509) (lf 44531361898509)) (node (lf 101717107957911) (lf 1004403881100640264) (lf 101717107957911) (lf 101717107957911)) (node (lf 15638249640) (lf 828739301008605196) (lf 15638249640) (lf 15638249640)) (lf 107213659176976)) (node (node (lf 10537361555) (lf 837761900137103388) (lf 10537361555) (lf 10537361555)) (node (lf 1564859) (lf 860288694903832612) (lf 1564859) (lf 1564859)) (node (lf 138004951417018) (lf 8560136008302017871892) (lf 138004951417018) (lf 138004951417018)) (lf 107212853674012)) (node (node (lf 10805813393) (lf 102265856688186) (lf 10805813393) (lf 10805813393)) (node (lf 1695823) (lf 122607492431922) (lf 1695823) (lf 1695823)) (node (lf 3490065) (lf 9002947946860493013028) (lf 3490065) (lf 3490065)) (lf 981891934036115520)))) (node (node (node (node (lf 1204357) (lf 13087014998) (lf 1204357) (lf 1204357)) (node (lf 96218610196615) (lf 6863008546213539004462) (lf 96218610196615) (lf 96218610196615)) (node (lf 14027448465) (lf 1099000916973879352) (lf 14027448465) (lf 14027448465)) (node (lf 3522847) (lf 846770192460939306) (lf 3522847) (lf 3522847))) (node (node (lf 2885902347) (lf 783705507516235792) (lf 2885902347) (lf 2885902347)) (node (lf 1466419) (lf 105561170247744) (lf 1466419) (lf 1466419)) (node (lf 12987084341976450695248) (lf 6936714436824497684488) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 3490145) (lf 7305757431078695960632) (lf 3490145) (lf 3490145))) (node (node (lf 5570224147) (lf 95665028186136) (lf 5570224147) (lf 5570224147)) (node (lf 105565532897448) (lf 860280996711710732) (lf 105565532897448) (lf 105565532897448)) (node (lf 1990771) (lf 8560226075896518934540) (lf 1990771) (lf 1990771)) (lf 89619862355984)) (node (node (lf 85837127663781805736230924) (lf 819740899860201500) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 614467) (lf 122606686961702) (lf 614467) (lf 614467)) (node (lf 2105583) (lf 8117333094534983532580) (lf 2105583) (lf 2105583)) (lf 819750800632234030))) (node (node (node (lf 4630585349) (lf 10939727984) (lf 4630585349) (lf 4630585349)) (node (lf 128104447402121) (lf 927837187193028654) (lf 128104447402121) (lf 128104447402121)) (node (lf 16443400341) (lf 122609505796164) (lf 16443400341) (lf 16443400341)) (node (lf 3424565) (lf 1044932977064558640) (lf 3424565) (lf 3424565))) (node (node (lf 10537246859) (lf 864770299735310352) (lf 10537246859) (lf 10537246859)) (node (lf 4094058517) (lf 119854821277786) (lf 4094058517) (lf 4094058517)) (node (lf 1990819) (lf 9002839845076273135624) (lf 1990819) (lf 1990819)) (node (lf 3178869) (lf 1098981670956597308) (lf 3178869) (lf 3178869))) (node (node (lf 1946361877) (lf 102262903357464) (lf 1946361877) (lf 1946361877)) (node (lf 103916399648923) (lf 1098983321835044876) (lf 103916399648923) (lf 103916399648923)) (node (lf 2007157) (lf 6567806583544469602324) (lf 2007157) (lf 2007157)) (lf 119859854393368)) (node (node (lf 778267) (lf 927827292662120476) (lf 778267) (lf 778267)) (node (lf 1035941177349128326) (lf 1004406082405629994) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 8658067521) (lf 7674647265562168016932) (lf 8658067521) (lf 8658067521)) (lf 927841589735833654))) (node (node (node (lf 1543577607) (lf 79172353589264) (lf 1543577607) (lf 1543577607)) (node (lf 11745452171) (lf 927841587118587958) (lf 11745452171) (lf 11745452171)) (node (lf 51133398212635) (lf 1004418179181199434) (lf 51133398212635) (lf 51133398212635)) (node (lf 3506497) (lf 990895278289027120) (lf 3506497) (lf 3506497))) (node (node (lf 9731956871) (lf 79172891181072) (lf 9731956871) (lf 9731956871)) (node (lf 11363716799950966112276) (lf 127558314950719) (lf 11363716799950966112276) (lf 11363716799950966112276)) (node (lf 15638257863) (lf 738667307924226060) (lf 15638257863) (lf 15638257863)) (lf 3539325)) (node (node (lf 18143619751945) (lf 119853210615832) (lf 18143619751945) (lf 18143619751945)) (node (lf 68723839311901) (lf 1004417076045676564) (lf 68723839311901) (lf 68723839311901)) (node (lf 13872528070710259515448) (lf 7674647256766074994708) (lf 13872528070710259515448) (lf 13872528070710259515448)) (lf 837759151358033948)) (node (node (lf 8191210140627507527822) (lf 95668786823214) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 14698537163) (lf 108864469516336) (lf 14698537163) (lf 14698537163)) (node (lf 3326211) (lf 8560136017098110894116) (lf 3326211) (lf 3326211)) (lf 981891933633462330))) (node (node (node (lf 1122313) (lf 819747500822282256) (lf 1122313) (lf 1122313)) (node (lf 26941189349415) (lf 981886981401952314) (lf 26941189349415) (lf 26941189349415)) (node (lf 1567305453124927516) (lf 6051162634893771505672) (lf 1567305453124927516) (lf 1567305453124927516)) (node (lf 3490127) (lf 1098992666072973360) (lf 3490127) (lf 3490127))) (node (node (lf 44531361882121) (lf 100066832859160) (lf 44531361882121) (lf 44531361882121)) (node (lf 9076653869361651925158) (lf 122604673859592) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 13355992209000575352874) (lf 990868890009862156) (lf 13355992209000575352874) (lf 13355992209000575352874)) (lf 878301992559493136)) (node (node (lf 12550627475) (lf 981877088213221404) (lf 12550627475) (lf 12550627475)) (node (lf 35738222010417) (lf 105014366863396) (lf 35738222010417) (lf 35738222010417)) (node (lf 14020102025499227619420) (lf 9002902902068126203924) (lf 14020102025499227619420) (lf 14020102025499227619420)) (lf 102265857007674)) (node (node (lf 319523) (lf 105564391571520) (lf 319523) (lf 319523)) (node (lf 43435743043599) (lf 1044940128856637490) (lf 43435743043599) (lf 43435743043599)) (node (lf 3326229) (lf 801731996492890150) (lf 3326229) (lf 3326229)) (lf 107215269527616)))) (node (node (node (node (lf 1204359) (lf 13087244374) (lf 1204359) (lf 1204359)) (node (lf 100617059360903) (lf 819750797209681966) (lf 100617059360903) (lf 100617059360903)) (node (lf 12470512453668972421186) (lf 1004413780195098684) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 3309861) (lf 6936777505910978658346) (lf 3309861) (lf 3309861))) (node (node (lf 11476787339) (lf 819734302790434832) (lf 11476787339) (lf 11476787339)) (node (lf 133602945163411) (lf 981897976518230094) (lf 133602945163411) (lf 133602945163411)) (node (lf 843877) (lf 765686706665242632) (lf 843877) (lf 843877)) (node (lf 3309923) (lf 9002857885863061717048) (lf 3309923) (lf 3309923))) (node (node (lf 10134659219) (lf 864791188308672536) (lf 10134659219) (lf 10134659219)) (node (lf 12886417576) (lf 860288693293219852) (lf 12886417576) (lf 12886417576)) (node (lf 8255332435) (lf 6272631656766815633428) (lf 8255332435) (lf 8255332435)) (lf 13087604760)) (node (node (lf 121506572181645) (lf 819740902410338332) (lf 121506572181645) (lf 121506572181645)) (node (lf 1728707) (lf 1004406082137194534) (lf 1728707) (lf 1728707)) (node (lf 2056431) (lf 846766893926055972) (lf 2056431) (lf 2056431)) (lf 107214061355054))) (node (node (node (lf 2483200005) (lf 10939760760) (lf 2483200005) (lf 2483200005)) (node (lf 128105521160329) (lf 95665028595758) (lf 128105521160329) (lf 128105521160329)) (node (lf 16443482261) (lf 127556167467076) (lf 16443482261) (lf 16443482261)) (node (lf 3506487) (lf 891813885987192880) (lf 3506487) (lf 3506487))) (node (node (lf 1187981) (lf 927820696129224720) (lf 1187981) (lf 1187981)) (node (lf 7852154901) (lf 8053981280) (lf 7852154901) (lf 7852154901)) (node (lf 7047258149) (lf 9002857859474782650376) (lf 7047258149) (lf 7047258149)) (node (lf 3375481) (lf 9002947960054632546364) (lf 3375481) (lf 3375481))) (node (node (lf 85771907383428) (lf 105560632983576) (lf 85771907383428) (lf 85771907383428)) (node (lf 9224227824150620029082) (lf 1004393986301149204) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 13724936103172250681444) (lf 828743699055116308) (lf 13724936103172250681444) (lf 13724936103172250681444)) (lf 10939727896)) (node (node (lf 1319063) (lf 981870487116922908) (lf 1319063) (lf 1319063)) (node (lf 1630345) (lf 1004411579963850794) (lf 1630345) (lf 1630345)) (node (lf 8657969249) (lf 6936804524210208047140) (lf 8657969249) (lf 8657969249)) (lf 100066497658934))) (node (node (node (lf 4764852231) (lf 6420169578360718196752) (lf 4764852231) (lf 4764852231)) (node (lf 12684976293) (lf 100063880331318) (lf 12684976293) (lf 12684976293)) (node (lf 120410684874907) (lf 1004418179583852624) (lf 120410684874907) (lf 120410684874907)) (node (lf 3195205) (lf 111055641018416) (lf 3195205) (lf 3195205))) (node (node (lf 13892706443) (lf 783712100156669976) (lf 13892706443) (lf 13892706443)) (node (lf 65424633258023) (lf 860277697908342792) (lf 65424633258023) (lf 65424633258023)) (node (lf 16577781927) (lf 7453223273088327909388) (lf 16577781927) (lf 16577781927)) (lf 3441023)) (node (node (lf 10330428900450345598996) (lf 7516979224) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 12685107357) (lf 1099000914557960212) (lf 12685107357) (lf 12685107357)) (node (lf 2056315) (lf 6936804515414115024916) (lf 2056315) (lf 2056315)) (lf 927848736091652124)) (node (node (lf 4362346525) (lf 100066833203254) (lf 4362346525) (lf 4362346525)) (node (lf 1712331) (lf 122610311200816) (lf 1712331) (lf 1712331)) (node (lf 3260681) (lf 7674737337554715590692) (lf 3260681) (lf 3260681)) (lf 107214866874426))) (node (node (node (lf 1188963496839159812) (lf 92368641114128) (lf 1188963496839159812) (lf 1188963496839159812)) (node (lf 131403384971431) (lf 102262903668794) (lf 131403384971431) (lf 131403384971431)) (node (lf 14832853149) (lf 6936606350433440595976) (lf 14832853149) (lf 14832853149)) (node (lf 3342675) (lf 846774591044419634) (lf 3342675) (lf 3342675))) (node (node (lf 44533509529617) (lf 11274993688) (lf 44533509529617) (lf 44533509529617)) (node (lf 1515577) (lf 1004413776705437704) (lf 1515577) (lf 1515577)) (node (lf 7449960527) (lf 8117369110137863028748) (lf 7449960527) (lf 7449960527)) (lf 878307490117713936)) (node (node (lf 14698373275) (lf 92369446731804) (lf 14698373275) (lf 14698373275)) (node (lf 96718788228421268288176160) (lf 909832139095752740) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 14020088513050675216444) (lf 9002947938064399990804) (lf 14020088513050675216444) (lf 14020088513050675216444)) (lf 113262785265742)) (node (node (lf 1368227) (lf 113260972965966) (lf 1368227) (lf 1368227)) (node (lf 131405532717255) (lf 1004406083345154104) (lf 131405532717255) (lf 131405532717255)) (node (lf 3473689) (lf 936839987327270950) (lf 3473689) (lf 3473689)) (lf 107215269625920))))))
set_option maxRecDepth 524288 in
private def p25812 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1962325c65b0c95190632d86408c07196c30145f18cb617c20ddc6990375182e34c860a8c9b1a6433b45ef8d3217ba300c6990c01004632680108c43193431045eb8c9a17aa2f0c64d0bc1174e34685d28bd31a342f446af8d621aba33ac6b10ce918de36186368d071b0c34146bb8da21b3a322c6d10c891a7636d869c8baf1b6c2eb46898db61a22340c6db0d0119ce36d86728c871b6c32146398db618e2355c6ab0d751a2e355868a8c671af431945e78d7a179a257c6c9095d171e36485c68cf71b2433d45918dc61642354c6dd0b211a8637085908d3f1b7c2c8469d8db2164227bc6a909ed12be34e84ae8c2f1a8425746158d3e12ba0ddc6150375184e30b81ba8c1f184c0dd45d78c1e06ea008c5d70021174e2e980108b9f173c00845cd8b9a00422e3c5c70021181e0f0848709361a44368860702d2064c36785630af61a3c36d8643057e0cba199c36706650cae1b3832a865f0d9c197433186ce0cc222ec48908b9112624584488897122c225444d891611321fcc48d07f10ff624683fc87a30e5c1e843d5872e0f521e7c397079d10961cc84248933121c24c4497890e125a6a5c1ed1a953d3e1178f549e5b07fc7a74ef189c23bc2794c1eb1e513c462e18f109e4307cc7964f158a663c82783c3931e0d3c161018f048d970d9c3654eed891e3c52141c37305050a261b98288841707f4105440989221022230c48f08c10f761ce83dc8b37080c77644038922100a200c4910801101e248840685ef0dc417b42fb86e20bea17ec37105f90d0e1b78342867b0dbc19e433b86de0cea114c1ff045108960ff8224845707fc11542a384060a8a153c203054d10b61cf842c844707fc11142f586e20bd217cc37105f1037606e859a8557080c15542a584060a92154c20305510976100825c876f0e6c1db438b86da0e2a1c6c36d07190e261b6838888d3123c2344465891e1192231c48f08c5119e24784669ebb0e6c7ae41ad840606b27b6c15f1ed71a4c2fec6c30bf90a16111822909ba0a127b4c4190211184630881ba9ecf01041d44f6589de3d8e25885408d0b1a64342463d8d8618f27b0c2230026082a7afc1f1071d3d7603984e1076d3d6e07080dd0059352e24385c3093133de6a58e57031233da65ec1690325323e0f0869b0326183632d860c893b121c24e4c838d261b0636186c098eb32f4641818d031e31d2641cc8f0312320a7acc4d909dd32f66458c7f031632f27abc069008e022a19fc36f067d3d560248069011518be326862e8047006c011808a9ea7137c7a74f51803e022a7a7c0690451137e26f84dd0b593d3612a833c94670a3c5194e6d9cda39c41f88e768cdb07fc26c82248c6319b4318427b819609ea1a0c36f06813d2e0b981a89e9316c429d857a9e8f07bc05d810a850f0dcc1434f4586da07c41c44f43897a13aa127c1f90122093a7a0c2831e7f141425c43a7897a0e9a63ecc7d194a03dc6774c7d81f603f463e4f3d809e04fa79dc5b30af53ce61b785250a520d0a79bc36f0a4a14a419e46638d1a198a79ac6650bef19342fb4f33896215ba798c4130b7e13f434a8f2f8d621abc2894f2d81b2042a795c5b706f93ca624385bf0826126a793c1f3071d3c961cd8491076d043e04d82508213043c0e081089e4707f4027820a9e4304bc21642e986d20ba278fc5dd0cbd3c461b28f10874b00dc1d2406f873601bc07283b69de30bb47784f1d805a3bcc14f82f89e371b6c3184f198d223c5e3688606844f07fc1134ef183fe3bc21c8c36d0721101624880e508093c562b4842708c93c4e32b86978d321a5a788c1ed07011b2e2b3816d065d06b6299812f054d06ae0d581bd0359177636585dc9e1f172432e4f0d8742175633185d51e13187c10343a187260e821d4c393075118ae784862a9e1703d4057466b8cd63c26364865c9e0f130402083a89e0b14c42b682a88beb1aac2fa4f03828e151c0b1855b1e03180434c86c49dff07040df82870b460bea77ec369028a1524175855b0c721b6c35f4efb827e048408f81d6880b141c2024ee986e60a1233ec2031dd118a624884048bb31764314466d8db61ab2333c6c90cd517262e486668cd31b2431545d18cd219b2003c5d10cf9000600380011df313341d746a589d6172e2e586a48cd3172c33446258d96189277bc26d19e10a061b982808ce317543384ef58c4a1b2c31646238d92188a2f6c6b10bd93bce0a8814f00590e3e1b6838e9de301cc1144eef8c861b6c366437f86ca0dfa776c123054d166e2cd859704ae0a1252aca55061e0c044f14a5593ea0c144ee491f9dd629541888305123d29567758a5506062502775c30f06020c344944ee9824614a41534ee7837e071c0d44ee5838207240d44eaf9d5e0b3c6e24e7d85da0c62103c1f5040d36be0ff84b1053a08aa3d3cdaf0f4e39f267eccfd19ba0af468747a78f4e37641578e869b5f36bc16282ad058236f2770cee1058a0b046d64ee38b36164c0b9833e8f4f0acc1648db08de71bcc3fb86ff051e1e72379c6f30f4e0a2c3884edf9b3e0af47184e7d9dbe36be73e82b9059e36ba73ecdc9056a39f2446c28d05222232770cd9d059e392a76fcdbf1cf60af474f4edd861a0c3c3a046f3851a0a443794edb80da01c40eb4899851a0a4444c43a387260e8a76cc083010e00b276bc1ed06f9) (q (ReplayFast.packedGroup 6 0x81a84dc36f06e64266053825ca12f1a14350509589ea0f4a7d5c22d1e4518fe7d5863e862f0dc41b68316a127123406981baa1232124184884ca11f024408e82070ba6187a846c37106e6422e27080730455422604d84f507a9421e04680b2a10b0dc41b9836d14320c2c4875083825e14cc15550818a520a9283fc091016541f62f3861ca0f70dc41b68318a0f3198c1d45077899a016c1d85075899a3d0a839c37106da247a5cdc37106da0c6448f8b9aa0e30dbc1b882a3002e082a837c37106e6088e0348222a04713f4811506d86aa0d92835c3670ac61a7280cc1c103924062834c34b029a152c14c830105d20d94327c6390c9d419e0218f0ca0cb08040ff82828a5b14c429650638a920a6418282e68afb158c2be50619ac63aac1698dc29fe300b47ad8ff0a0bf0a1c10c84b8a0bb151c0a3844ca02311b42b085b503c23ee41ac9010a03f07ac066901f0939416e05e81ef0351416602c803700fa415e78f83a2a0ab151c0a385bb03ce057c2fc85fd0c021a0434986c5089a12742ad83ab081613941e4505382fe15b423250138b6a404a06bc0d501ae00b22f7c5ef070141460b48563065d413e2a782fca09b16d4236849a85d7152c0a682eaa09711cc0ca5049828e151c22550478c7a191a78ecf1d0b011b5e1a886d6a08b1a4c34a86c10d5e156c2c68510a08702f43174f7f83c205ac2378f7f09313ea61858fa8a0830c2c0a2854905d540fe23688f29f2715847c9503d83ce058a81dc5470aad3ea60a28fa8825304b409481d69f5316ec76bc1e71f5102de24180c10352069c05b8ed6a07307941aa85b7061a0df281bc173068140d64b4846d12b52a9624180c102de00b245fc8bf157e235c2078aa4917f22fc2098411154122fe469840d117d40ce28380e5080d3e3606f8f8ca00705348015031816e0f641f6502fa02a1e9a816c6450ca13e060f68f809dfb1a7435641038b7e07ac081421f81c2087c1434609890e051c77e849c82b705a41b381dd0c12064407680f50c1e17f40ad46098c1218142fe85d701e2056a815c0590421401e2839006a0530a040e782fca04f04dc0ed8192a04b15842be5023851e144a810c28f13213fe67fc819299570af4655501f87f619d633a8694a03b03141af8f4a82df05bc09d81a4a03700240595019818a068a80bc2990d9532fe72d8d0f01ea32fa807c14d201d405609182a2a0271264808cf1d0af5403e24583670a960a6417486410b213e4e2da8f92a01b0a1c10b821f0635402e1cf839d08c5402614c8e30a00f03941435005818a06aa801c54b05d140061b0838e88cf0f6c0be84669fff007c09f4f739ee6064233cc6130cf13ff618a83911fdb16542cb8fec9ff718340ca4ff98c1619227fbc27107d91b5e0b485630dae06527fac5fd0c1d3fce25e83a88c0f11cc3034ff184ae3ba27f7c1c908cd3fae10a82830502168c7f54fed842a0a1c7f5c1cf05f50b5631b82d49f6b0d6c7da4f4d81ca3d327f4c3a91fcf02bc7f2c5eb0cc93f8e33283a89fc3172c32f4fdf808e3be40164fdd808e3f6e77c808a9fb33c7424c4f7d83da3df27e8c2591fa13f5e3058656820713ec06681029f6f08ec7914fb59f6e09541c781bd03823ed27eac1c1071d3f4e340868f09393f4614d802c9f9f0a0411782729f6705a47d94fcd82de05c40164fcb841a091a7d9c3511f653f260ba81a88d5b1ab42894fc7893a3dac0b2452d8a5a16b27e2c1f11e953f0e2758fc18b96186a7dfc597050d3ef67d68f809f77032c27e81029f7311cc2da849a9f6f09542c98597068207247cb4f31851e3cc27dacf970b3e0d027d9c56306610dfe1bf857d1f631aec3284faf8d3e1a0c2264f8f82ea3e3a7b8cf710a253eb632b8fab8d2e12727d4c49d1ed6058a060c0c1027a0692795c5bf1e563ca27d3c2fb123d3e9603b820d04893e8e1be8f6f02c53e8677982fa9f3f15b42344f9d8a9605342264f7989f63de27cdc56b02ee0a841a14f9981b23e5e12a8ee88c233c5c30846d78afa183630686d69f2b01a41134f939e56126a7c8c17508cd3e3e1eb84669f1b0f640544f8b87ae10127c4c3d71f0f05fc2b684669f0b17041bf4f838832042a2f7c5ef0cad3e062e1837e9eff3c640ca4f7d8b860dfc7bdcf1309353de606683fa8d6b196435a4f778b8e19727bac04904153dce78b85fa9ee33d4c24e4f6f8c02195a7aac49b1ea71a5c3594f4d8a0e3ba27a0c0070cc13cae2be8f1d8d761a42317c4191e41185e31786169dff1a743474efd8bae1a3a77cc06500ce075a76bc13b005917c60dd86a08207040c28985f10d691b8e00e808a8dc336842608dac8dbf16d423984988dbb192c34d46db8c860cba36cc12f0a660aa2368c3711e390a160ff82848d9f0dcc7a046c983fe3d4a361c30b1df90e9e01b83a684f70dac13d46bd86e63d321b2c3651e550e961c983a4821f13d408746b183863bfa34cc3951df11a3625f820687030d941c0425383f2094a128c1f904a1126e243849a87630e541d842eb86d20baa108c1f70421083e0fb820e842707dc10943d3872e0f4a173c36905cd0b961b482e4865b0d9c196427d86d609f233bc3651dad0df61b2837c86f70d941bd437986ca0de232dc0410745108e1cc8422875f0e541d7441f8732107a210c39908410fee24683fa8c27196c30946598cb6) (ReplayFast.packedGroup 6 0x3194247894d07ce0314637846f11d12fee05581d5038a01dc08380f510a12f6659a84bd0b3207145ec8b2517f62c3c02083a90cba188c16682b705862c4c58e8b21071e0c7c18c8e7d04720b6458a8b3315b52fee59a8bd9164a07140e6843b087a06a459c82cf05722c4c58e8bf782463cf25f3c39f1e292c362748b0d00f52f665ec84bd07521994310826d040e2c4a5f0cb2d1eba2c525ecc04304da2c4a5ebc4bd20cd2f2e2da8580977b15b40bf834086ff16dc2b0837e9737320c24c4b9183fe07f41214b8d9906155a475c8eb207e23b25c2cfe109d12dfe031820e96f703ec0574b738c8a0cba5b7cb6f057a0afc6434b6f99120b4c64a4b6b895610925b1c1150316114483f84250cf6178a5a4c42300160ec25a2c0f5012602ba234c17508d12cee2678059041d2cde266805b075d08a617682289667133c8154b2b814a029c1a04b1f807600d46404b1984b205ec19d4295841e0a54319862696233d041d44aed95da42e45884b1795f2155a588caed15b22fb415d8b4e8a4304742908424961b0a3c1074b07898a2bf602183a895f319643634a7994f229fc23789aa95db41cc83d405d83ee025402e80108bb317643324ae5878e090a56ccae515b22c441b78371202a0a94294827117222cec1688b7295b32b9c5728aed15f20e4c56f800104c609bc58b8afd163e41c411c823b15b22ccc58c8059074e133c13b865d1603188c1074afd85962c3257cc26f164d2bb65c8826f166d2b9614b8ae5098a130c8514ae5a0ce2b92573c36f06e24202572cadf169e0b4c14b90a295bf0dbc1b890148cdb19942f2c6210d191776049845107a90896266805b09d201ec20883ae80a7133400fc50f09d10006029801f0002081485a40538002081461c8b9a8003014c00f8b9b211a08945c68b7b099a17745bb83e307d212f45bf8b8507e22d9c000850f0b921a8c27445dd80a60894588803d16ed08965cd90b7044a0c7618e803700622c9a18ecaf5007a2b62112cb9b216e007c846831c80a7014c112826f16ed17462f285dd00f50896029822516ee098c5dc4225844a014c00f85d1187e2e6c85b801f15ea2f4c83c8b2701ea1a9c2f490a08ba3014c5bb422580a608945bb42378ba20f4a112cb9b03fe0dcc1b88f6080a7007c5cd8053216e42d45c683a90cbe172c85b90aa80a7007c5cd805317ee08945838ae715f20ea432e86650cbe19a42f585cb09d2143c580826307be0fa45728afd15b213d404d80af051e0942112c05315be2e6c00f8bf7074a197c2e586650bc219742e4908d044a2f5c02d8699099a01ec274841117b241cc5cd801f17ee0e9433285e1046d08960298adf1736007c5fb83a50cbe172c33285eb211a19b41318bbd173642341b8837306da2bb427484c7044a08b448f8c0495db2e6c846850f18960f7c1f48c471656026c785466d80a62b7c5cd801f17ee0e9432f85cb0cca1784846805b099a41d403d84e9051e0a44842866c846f0fa411b4adf9736007c5fb83a50cca17848468c5117c2016c03d80f501fa2ccc1f48c62921f0a3c148890e8cdb08dc18ec3e9079108de5cd908d06e20db45e5822d0639014e00f8b9b211a42d45bd8b6715be016c5b1401f97360dc41b9866d046208d400f805316de42fc59d4053803e2e6c1b883730cda08d4852805316920aec5f34053858e2d1200fc37117360dcc3368235046e007c0298b6b05922bb25b5c053003e0b240298035003e130c1b88b9b06e619b411a909f1801014e00f8b9b06e20dcc26c822b00a619b411b823115be2d9c5bb84c121822d8e1d486650bc201ec85e80fd07d22e1200fc01f17360dc41b9866d046a08c45bb8c01188619f41578bec803f007c1b88b9b06e619b411a90a5087a30541578bfa803f0dc45cd83730cda08c411b90c109b208ac0298adf1722007c85e905700f5007e1b88b9b06e619b4118867d16d61364115801f00262d8c5b9819d027d2d8e1b88b9b06e619b411b823115be42345bd823516de2d9c1b785a903a6070c1b6837707d2101c5c2810d01fa22a4458832307e22d8c84d8b7ea183010c01b8ade968b0abc8528b44a17f0ac48528b6a986302440498bb9213630c285ecb6701ea2c4278fc03707523c7c03d50bb84ba09ca85cc043098a3c32847c0370cca197c2f085cb00fa0c2c7a15079a11a30b4266822d18022fdc275855521712f2e6028bcb163e016c8474c11a0f21a9a5fbcbf703fe0dc41b9822d1ec12fde85d8c11214a2fdc156826d184d42ee0ff837106e612f425d8f61217308b4600826d18320ab485150b7845e41ba85ad0b5097e12f45bb50b5987e13145c650b38c7a183a858c147207618c6780815e84f70a3c811863104f542ae8468b7b099a2d9c274850f078a2e12854c05b00f9423e07a807a987342341b7836d214a42c46168b7717da42a41ca81f5056a0aec1578c4318322d3c60090ab06c62bd421b819d04ce00d402d8c39164e423c5dc50b1a0ce42945b590b120f741ec5b750b186de0db415882ad16762dcc1b18183033a099c5888b63007a42be1d490ad9fca41fa855c23320dd42a65bb82bd17d9429e02d815900f9427e84f8206a14b0dbc1b88373054a0a8c258801f0455428e1b78371188642045f650a1812202ba57cd08d06e20dcc26384cd045601a457c509f8c3e198c1d2509d8c42))) (q (ReplayFast.packedGroup 6 0x185429f84c9099613342b885731f5d1ade27a8263177517fe33d86b70a7e15d41368c1a80bf0e5c04c811d00bd115e22b84550be1147607480ae892712445d78f5d18a91116222843318d1111605584f701a200146388493015630f425d83a90cbe172c28e85550aa611142e7c3b907d9111600280d118e212ec23d8c59187a0ea432f85cb09d22c1433285e10cba172462783c900b62cdc20583b107ea111478f807d01e603d40af8f2f0bfd1476002847b097613aa27bc3c507d9124e01e8c3c88f7124426784cd17563d74627442189223d745d583bb00b22c121f9c5eb1fc509e61fd864d09ed0346002843d16b62d540498b51097a00f41d486650bd61884059818f169a09b43468b3c81331144290409782460aa202ec18f01650016620800521722e3a002c00508720264620805d166a00f41d1805d01a231bc5ae8c41166a00f433285eb012e02cc5e280930b9d034621e800481330264620805d166a00f4002818301a22d7421b8f3d18d6048c5fc83a31e821482068c05d166a00140c580d0813300140688c4100ba2cd401e8099074619942f58093000a1144635843716ba062c059409998b6001404c80d1887231ba04cc05d166a24ec5e28c41007a0e8c33285eb012e2d7402e8b3512762f140488c41007a123c24883dd016600540128183027d025e02e8b35188200f40c5907e80bb01741f48c6480bb3104002843d16ba010421c8c6f0746197433d8667086231ac08a805d07c6316c22883f1084a12ac1e7405d884212446298f5d175a07dc330868b0cba19ec333866501a209e40a38c41000a10f45ae8041087231bc2188c6b022a0e4c56b8485084a12ac28f851d089a1a1c342805d18b60f3c1ea80cf07e6026435086130926076c23b405d89223d745d681f701a209e40a38c41000a10f45ae8041086231ac08a839315ae121449d8bc5077e0174584815700b2184c04b80108843001421c8c6f086211ec6354279884209e22e6c6c10d3d10866208005087a2d74020843918de10c4635811508a2108400385cc8b9f24ec62d454580c613441d74005800a310202fc0070b9d0016639805f00822d742198c6b0a3200f459a8005098210ec63783a10cba19ec212847b88a209e61f18c5a80bf31cc02f82d305a21d1a109c1e70b761264077cc830ab5017e54f8b5d18e630a428c80ef09820ea4330868b0cba19ec31185c90726034456b8485062214ec21d8c6f08a2114c62d893b178a084c23d81db155e07e40a38547083a057c2fc86810bae113404a805f0b8d084e06881e70b76305406885bb03ce2b5c24284910846002c08b815f0bf218042eb86c50ab615142a483b118a63d745d6827904252a7e5ae8c731852146407784c10752198435586650bd614fc54f848f092211442388c5b07c60f748438b34985331cc2478c2881df31cc24780ef185331ac1cf8f1517f210cc15f8b5c97f71a0c30740ef98e613041d4865d0cf61464212811516ba03bc54fc43b18dd03be0688c7309820ea433085190cba19ec20f8425022a2d7408d8111001a051c34586650bd62b5c2428a9f00ee011c5fd813f02c2060c2fc847908ee15cc2ba81e71dae30a42eb819d166a03bc0564a9f89820ea432e867b0a32109408a8b5d02360034068841f028e198433285eb15ae1214247849117f630e42ba853b18522adc54f81e708e6057c4e185f9033a175c59a80cd015930e634586ab098211d482a853e982b3c0c03b9054982701ac7924bfb85920b143a34be38bd23c2249dc48f0922244e05383dc91ff14a41544747927630a22e6c66107450ab6222844307ee0fd42f840d1855a10ec5ae843918e60b4c5c780d10b9a0d641368c288b9b10ec217843916ba31046358c7300823c1c08a892e81a30ab421c85cc819f033c06885c68b9b0ab44b1848311e607842e68b5d18e6258c156846b11fe25a42a385bb09321a4c16587438d82156a2e6c43b055b173421e82ac8b9b31bc24788eb038a073406281a4855b31bc6398c1317f62d742e6826d171e0af45fc848f11d60ab41af8267202a0bb45e285a703aa2eb4144874708da1d0c48a4747891e244c3a1c27717c517365fd8b5d18de123c4758c13033a2cd4639818311fe12444ae87430e8e252c09d8c15171e0af401d8bf9129a31ac20e845118b630e415484b107ba023400e80a71e4a2f14629907f075a173261ccc6f091e23ac1af8c12982b09b4609cc6f091e23ac0e281cd180b03140d44bfb826631cc15f8bf9088225362478be692870e3c18c42ad855a31cc637848f129a40d429d8c130b3207141878391128525364b1853b12c123ae4758945928a255c239895c928b11bc2388962855b31bc4a68c1303a216944a282ad05f225562948540855b2534609867d17f20ab46148361123d2536609848f129a23ac6148bfb171e09ac59a818b12a92fee60982c712ab10f45ae494d85860ab41608b5d17f22fdc5c748ff891e25344a788ff18de11b44aa4945838a07345ae81a5034e09ac4a248ff91fe304c21d843916ba0b2c6394945858e2e3a49dc26d171d24be79a81388a2b3d4c28a45cd8bce17321bdc5c106f523fe47f8be3129e12444a285a703aa16640e28951081a16fc6028b3517f62c24119828712220a3449d838f06b60d841a2892f11d2181c4aa4c05892225144a78951081a) (q (ReplayFast.packedGroup 6 0x13c426584850272015e03f807d03ba015c02a8bfb089913c62488ad11eba2b32264cba3095b08cc0348228892b30747ae8b9e88eb2fc47ae8b9888af12445d48f5d189911562488afb1eba2b8a225c49f075111262488c071eba2e72222c3d507a2124c08c84450232124c2248b60888b12447ae844516f9112615e8b98888b0af45f8441f89222f821fbc6230bb50f561e6812307aa012c062813e819f124406743f583f209dc08743d5800e07d21e8c43d0799007e25f801e813b123c248809d07b90f3608c8b3d000a2f5c5a843ad861a0ab60af82799ede0df208dc11b139907d65ec8b288233001c08c826f165104661378bd8800f00142478491000e24ec08c83e107be0f7404682ad03ea2d945e18bbb04da3fcc13c8bb6855b02ac00281d5038a0734247803d16f230f461b8bd5021609b407d850f119a23440d4846f10dd07d6247849107ba02341ef83e1000a07d45c38c61186e09b47f98c2104f319942f5805c83eb123c24883dd011a0f7c1f0800503ea3fcc33285eb214203ec5b480fb04da02cc5e8818f17bd07d605581c5039a2de461e826d183606a40c781f501f62f520fac0ab000a07540e28bd50216143c43741879fc23d0a0c2cbbf1eba2e520a5c43d0925052616b86370c8d046e55d846f1581046601d8005097e046c33283a90231046e01d85e5000904665ea803b000a12fc003848f092203ac30f85e90cc60f7c1ee83a9011a2dec61b4117830602ca079c123027d03ae01d868c81a30fc42a2400b81ea3fa2003c0070876002a067c4cf099a01865b08f5d16f9002e5a8803d000a12f41d480070cbe172c00783e516ae13a42878b42800f02ac00281c5039a121424880d1000e2d6c5aa8ac9034a2d7c1cb809309762d4401e83a90cba199432f86230cce17842f585cb001e002c1ea84ad09e213cc0308b531eba0efc59f8add00b203cc2e38f4300fa08440a485510aaa154c264815e80c32d7c5ad8b51097600f41d4865d0cce024c05581c5039a069400583d509e613c425683d1001e17241cb83f107ee2d5c06780610762016c1e28adc80c312ec01e83a90cba0eb403085c6819f106c22040618296003c25d803d0752197c2e586610d162b24242848f16b20e7c78a8b47023201842a38f4280c3112c34386830c261a7c0c3849508ed002e00784bb007a0ea433086ab0cca17ac32e85c901260e5c5648485091e114422a8b59073e3c545a381fb0a36002c2a88553095e13c41e686a10d0a033c224844b00c20eba067c491153611bc4d9400f8922133c2668b3f1eba2d4a005c51b0a7e11c40594007888a03440028433000e0e4c25e803d0016003c62b8c5d0a320ea432e8011095e07d40fc8b8104c62f02008c491099e13345d28f5d1891003e01e8005097a0e4c21984850922024c0758ad518da00441d3800f0cba199432f85c90c46199c2f085eb0b960f541e980f308aa033c6268f5d1752133c02c8b33041e416427584e90a9213f40a2855308ad033e266805b07ea033c1d840eb807a177433583a88023001425e843316060efc1d48c4d0cba199c07583d2801711140688007000a10cc05584a30016315c636809309e213cc00884f7160503ae1f883c518bd0046219801101ea2f72067c4eb00fa15442a9909720910046007803d097a0ea433285eb01e6197c2e58ad5090a02b40c28f431e3e15442a980570be1003e25e805501d5002e255844501a2001c01e8005097a02ac24283a90cba19942e4867b0bd60ab45698c5d001e2bfc0088425001a002c08b811b019e13fc13c80f3083a03ae0758f1e883b19e41fd40f3807a061c07980ac84f302ac20583ec819f2cdc20f401195a600f425e83a90cbe172c32e86230b92128c24284910aca114c0088b3718923d745d280591666083c82c84eb1e3e13a42a484fd028a154c07580f30be100462b2803d097a0ea432e867b0b9219942568393015611d420e8011019e024413c447588ea107e2e78c488023124420e841f0022312402c8f5d174909e605584ff07da102c13c44c98c06164223ac4ab09462d2220fc41d075a171a156c44501a2001c01e8005097a0ea432e867b0cce12ac251809308a20f4420f842500160ab423a8b0b077e0f1462a83f118cd11d632f85cb0cca178401e84bd1e8613a42b8807d0b720c4485842ad895603442228007007a001425e83a90cba19ec22884250236107c0a5800b0cce024c1e8865f0b96128c055800f1e8612f41d486610d1619942f085530aaa0fb420c840b055a14ec23a42ad890a123c82a8853019a07ac24e807d0d1e2b1c2eb400f815613da003c433015600146198c45187612ec28c84c909ee174400384f5055a2eec1318b78800f11441cb85dd0cde19c40038615001e10922e8c491099e13342b9cba11eba30ba156cacf000a15442a9803b0a3212ec57b82ad213a19fa156c4f1090a13cc35086850d2e1144049848f0922107c212800b0296046c22683ab0792102c2b8849d055a2a722b8c18701e6174405644c9988a10cc61d8519000a12ec56784850bfe2de40fa84c9094613d45dd85710d4a1ae22b8c53f0aea099c60d44c988a2146425d83970bba19bc33886ab000e185429f841f084a132426584cd0ae215cc0a58fae8bff12ec2288519072e2b3c24285ff083e1094007814b0d6e177433786710d56) (ReplayFast.packedGroup 6 0x36c0eb445583ca057a229c46f0931113639987350971112e0f681e512c11116243848b155910b60f181e711a50b5e14c82d6884b033420884fb07f9108e4d9840d1375107e0b583ba87ab07840c943cf83d6103c82643bb83c20652184c309060e25821d3c5bb2075055e34d86591e2105562dd81e71fa641220a5c2d3057e2db209ac48f0a4e10b203fc4e507a201fc09a8b79057625545f7413589ca046403f84310192015461d811500222bdc01981351806056485385df0bea04e41618c1b04d62ca40c58439187904d608c822d04da306c15b831b05da2fba03fc4e507a201fc0aa814b026a12f40078041022a0ea4332865f0bee172c16384eb02ae0e9a03fc15505fe052c09a8055097a032400784e50232004402081150752199432f85f70bc2172c85384eb15b610e403f818b074f0c4409c41578872055a112c25f1dd1055e589818b171505565eb813500aa12f406484e502aa2c4c5908119002208b40208adb07521974332865f0b9217842e583a682ab052c02a80c902aa2dc40ab801115dd055e00784bd09ca001c01c83a90cbe172c27584e90b7219942f0865d0cf6199c2e481150a6e01dc02d8b37044a0ec478f84fb2076033421c86c500fe19340c283fa82ab015400784bd09ca001c01c83a90cbe172c27584e90b7219942f0865d0cf617240a58115026a14dc064848507762b2c1e78ae100b62cdc85483b11e3e13ec0aa8157088640ec06686bf0d8e184c34e845b0a3e10921e7c133038a07342488233078a10e45c38b8b034a062c4b9840d12f10eee02a800f097a139400380390752197c2e584eb09d216e433285eb0bc2197433d86670b92052c08a8133026a03240e281cd0922004411683a708722c140d2818b030a25cc4bc80b509f6103480f43a7801e13ac27485b9026614dc0e281cd00b642a411283b102ae40ec36284390d2e069424e813712f1052e09a8055097a10c429b80c9001e1394597800700720ea432e86650cbe17242f086210b96052c27584e90b7203ac5c480111606016c85483b1209240ec114c6810d7d052e27280070072015425e83a90cca17840648039214e2c0c1638011171104d627283d104de09c4067c955019e2db41668bea819f0aec15b8b748193139406783cd000e2c5408c8b6108662ea425f8ba101920ea432e843b0cf62eac04e8ba507aa02645cc40cf80aa2e8427280c9097a0ea432e80cf175610e45d783e1174a199c1f583e5162a2e9c168809307e22e7c1e984f504ce2e52067c0551742139406484bd075219942f5865d0cf6199c09a8ba9019e052c1148ba508a2109425583cf07e20fa45d34229826a2ea42728ba1019212f41d4865d0cce19ec33285eb07c6052e0678b15031606140a58ba4830b11445b585dc829724ec83f8b94826b123c1cf8f15173210c415f8bae819f123c08a811317522f9c5cc40c98082010c08c8b60812b01a411982ed045212c4067407f981e2c1402bc033214d015602a84570862015a02ac4e50296018408c83bb00fe032421c814b00c204d41c9805508aa0e9c32e83bb00fe12440c28f5d0cca17ac2fb867b09ca0464019848f1756025404c8ba507ba02741dc8137011a107c5d380f701590eee4aa8057892613940a5806100ae04620c2c4e50296018408c81850926015e168826d00ad0cd6176831a830b2e8c09a839300aa11541d386650bee1974272814b00c20464019843108ae10e4627809502b21124116820b002a061418d82ed00fd061633d848f092202641ee8c48812b025409c818d0316015c135841e80c31244030414b8296115c1cc805508aa00d409a866d074d052e0a584310925052e247839f1e2a0af403f4135892215ca04ac1150226025422b853300fd015e248849480ab015402b8b7d097e419c617405780aa015a067c2a5066a0a1204ac48f02220454216845680ab12447ae83bb174e01542878b9680ab12447ae8ba109ca01541e684bd00820ea432f85cb001e13a202ac05509ca04cc1e84055877e015c5be8ba30926015425884e5012a015c5be82d3092502561e682bd059201fc22482ed0b35015e0088ba280ab304c5d180cf00ae01fc04a844918262e8c27280550592052c1e6405798262e8c02b80cf80222df2064c2bf0925015e15d84e50889003e27284c7099e133400784551826015c08c80cf093e419c2e840959826132202bc4cf099a003c22a84c71746015400880ce80ab0aec163807f095a1122008c22f1ee9003e24f84e50ba200dc0078119019e1754225400f899a133c00784930ba200dc27884cb093e129424282bf07521974332867b0bee178403f894d08ae004408a8423027210940b580568023133c266800f09260afc03f894d08ae174401b849f0752197433d84a5026a10940ab84cd099e17440078493026a01542788155090a132c2528037093e0ea432e867b057e01fc4a6845708461134343861308a6116423d83e1002101fe248847480ab00dc24f83a90cba129c25480550b8e032478f400f899a133c2e8803709e2132c24f84a5094e12a42428491087a003c21c8431075211ec22b865d022a19ec211842508a2114c008893b00fe055c0aa844d0d0e184c02a85c7012a061203fc4cf099a10c422b843908f6129421e800f022a174401b849f0752197433d842508a6108c33285e10bee)))) (q (q (ReplayFast.packedGroup 6 0x12d47854f6d9eda0a341a9835513253db61a9835513993d4e2d4859f0b4e165c7a94f6b8532400a195c32b09393d8645e906b11513d4e26f822a94bb051452e4f418456090a79ac1c9068535560df8d549e5f04dc0ed85b10a763a4a77ac56108e205ac77a4c5b8a7616ec62d4f1990c621842b185491e313c460bf8f109e3b11f48294b7f828a15240f3853b153e03f45bf4f1993661a7a78ad0b114353bbe77790168c6318c42ad4d7783b635da788c47d1dd93c2e29a842b00591b2623f86c8936705142a489b29e1311ac2204f0786360e42780c20103fe080c8144c2183be0d4c1be463583fe07f412042d7828a0b5c14c8c210c693be62588508966f04dc1a981db06fa194c32b85fd0c162cda77ac1930c1b18347a44e93828a152461c4e8b8a821e9a6dac2f905ee05441134d858b6a04dc2398c6a971f051c5c74d77826e18c20b7c0bd09060424085851f02de069402380d69aab073c0854c8f8b3e168c14e8c8f05f92c5e18990390a762c5a695c34d02b532c60de838e992b16c464a4c9d87860422195c2990d261a3c31e864320c609dc1954c9583c2319a648cf6b0931323e0e383429913109c643c3d708c12f060f381450b722a7c09b850f1782057a628c16b18a24092641c04b027d31ce24181aa98df07fc10182f698cf0d646334c6b83b6126434986910bfa3c5c59bcb3702bd319e239853b18b7316c24c4c658ae20d440b48ff898c7140c25c46c9884e12aa156c1e505591ac60a281e706061b22156c13706a60ab2299c203073e14cc25c4585862a3ff410a86b08abb08040ff86808ab315742c2855898bf0a7429a4c5d8a7616ec24b8c5b8d261a4436086bb0aae16247a44c579486292454f8a2298a715840b5857b18a318340c94b03828e2c0a625cfd90af9312636086bb17c714ec5f142e98c7a0ba2623c1470b6a3b5a620c5890aed30e63188556832f04dc0cb4c298b761272610c6390c860b9413b832c82bb04dc1ac856508e61a4c34885fd1e2e05740da83d4832f0d640cb4c158b7614ec609c4730aca0d6478e4c0f9f4a3ea25fdc07704892fe60f3849d0d223c5c09b86c30c6e06d407a819097b3323c24d4ae383ce078c4414ad187c6100a23dc47b15c62f646fa4495892a37bc69682bf1b6d06c60d88ad08bf714ec2d885fb0c021aec3628be38af216242ab4bcb8d762f2a5f0cef915492f76035840297b30afc1698dba8b9b15842e64bc5828a16e47d4903d0a1e2f0630086c501692efe23983570d492eb60a284ac9757170c7bd8552975316ec31fc1e70c7d2e9e2df849c974b16fc24b4ae388f634ba242c48515c52e8e0ed8f7302bd18fe31f904097431524185855a8a2316fc288849c972b05a45c7cff502bd09e60f2813706a609e40b04b8d881a3ea25c2cb6f1dea043a5bfc5bb16f7058c780855696032c0430c4b6f89a22dfa5b5c1df16bb0d5c1b24b5b80762f8c8504b4980762f8c00141b1840a2dbc64882bb196105962b0869e82c305940d88160966f06d40c9419788e6159478c8196966b16d42f2406f9eba01bc1404b2f8b7a2c0a58fcb1f06220c144244b1f914a0c0c42c4b15962a0c441828926962b299c181896490fb221443e8b0d881a220a584c93f06222a5a581c1e51f452bfe15f8d1e95c7378c69582bf1b692b6e36c82fc95af05fc1a14ad580e6089a569cf5d07912b465b78c9c8c9f16f40f2864e959f0794566c37d15f2156a565c53b171a1272564c53b20752b1e54f899a955f228c54fc1e70a9205142dd849d0d2626ce2fe863d0d8226ca54ec563201d26ce256815f057e155a429c5b10a76155a3e7c549028a17c23abc06900ce0bf23a3cce101ea32623a1c5bb03ce127239ac14f05511cce2f090a8841f3bd4107468d83da1a32327d0410c9e0df2368c0fd1e3d1b2609b86c39eda127235cc0031fca0e8235bc15f036a0642355c0f51e3d1a966a58f130aa51a362e18fad0aa51a1e0f983908c4f04dc0ad40ef81de12722f3c5e70c4d02c6058849c816b15242ad40b18d2615243a14003816a000c058468599061272340c0d90501144634a86af0a2119fe13f850887ef00dc02c8b3b07ee01ea33cc1471dad19de01e8675970a0ea2338c0590cba199432f86230bc2172c58641fb837a0cfa02fc1fb00bd19be8328ff08cdb3cfc82f463783ce3f1a304c1e70c110386070900c8c430a3c7dd4607896a1b42301c46d1f2517fe207901e84f713f413d41038822040a2fac1e1209517961a786068bbf41bc364447589a612e2095c12b08e9114e0f08452883f11bc20f45dd897a3d9a2eac03d075117461b590928183120c06045cf8b761b0a253c151094d15ce0218b1e8ae30d44828456583c23ee2240c4811f1d043e0fc810e8aa7170c33b45518266046229fc0c91759147e0de81c902150d2628f853f0fca0d243b8453f86960d5c3ab451f8f9e1ff41a8875a89ff12f41d244f7899a0ec2279c4c1075113c61ec80df0805135626984d50b59132e2398f2a899307c480044ad8a920ba21fec49b0cea0ff2255c17508c912a60e381bf0349129e10d82fa87f3033420783f8894b133c1074495892a0aec1698e8c892b35fc15e8d56890b121415e82bb1aed12166aa82d31d1511ee23d8e9305a6356a23dc2bd0576361211ec23d1ee911d60e681cb08b314b415444578922) (q (ReplayFast.packedGroup 6 0x291a643ce8f0322321c51a4df1826e412a643c91511a221b446a85b903b604dc188909e98cf3a3c0c88a2e946b2afc4694a25946a0d3c512489b83da1272156c89b117906462cb8191055a227255dc3110b7604dc7bf8c671be231ac55d846b190d11d62dd909c855b165c0c884c908ea0bfc18a82ad03d63d4c851841311de16ec85250a383220ab417f83151ea611d42cb81eb099216ec85190ab91de42966338966a147165c2649097851e237c60a891a9ea7165c26484751ea6417e07e8413081e40344cd8b7f139940360f585bb026e05842fe869308a6126423581eb0b76319c09b84871be229a455d81451f1234ac5414f5383d616ec54f8c57051e266c6338a6898af2a7c0f585bb1302319c62b42ad83220bfc2cb84c908ea3a3c1568f19908607842dd8c0f98ce216a156c31505fe165c2648a3f06d60ab482f8597099213e42068a9183ce16ec2438a6f10ce2184439854913663c64349869f093215842358f8910d529be0f385bb18ce2f0445342ad83ce0c5417f8597099216ec54f886118ce229a0c8c4751d1e243c15680c503211b5e1a78a6e83230c440f385bb0156064436b42ad818a3a3c48781e708ea16ec05588bb0559287e124824300d23d4a2bbc6bb0aed0646148828b0322263a50cca190522287a36bc5bb130a319c84842ad855a2a444328c67117918fe2dd8c0f0c7d11d67478917018a42ac36b81e708ea02ac2cb85a31f5e0bfc181838b0722425c135835b037e129c852900c9f5f079c8518ac513960d647d746d7818a3a3c85581e70156165c85b838b06b61b5a85bce8f05fe21c446d90b586b23612855ce8f113118362dd90a711de24cc4b3816908e6158c30685f4a14f0a3c20988df121a179448d50a5852e428c5408ac51396415c7c950a3851e104c4c881971491425e58a888f851e288223ac88f212e11d284fc53b2162230a84ec86f18ce236284bc597113b09c41c546d791ae234c43888af11b62ad42df86d688eb3a3c44c84750c0f0c4448740ef8b76151c07744759d1e226423a9097121d11d674788bb08e9173e146885e88eb223c2d185cf094e31bc74786f30c0e11d2445c5471121173e747888f1132243c51784e5113a222c2e7826f041a426e1e38240913b22e444e8bc1018a2192303cc6f0172030c30348bba13622ec188884ca1370c341878858943328645294985935e0a3c4c2509195320a3c51a508d913a222e44588a29ec33d848488313061622727b0c8bb10b20c1c4524a19851e28621fec5b507f92b461aa835310e5223e062888e959f42342dd84871122151c2ad8acf1ec21afa447c3bd0786134c2cb888f04e20e3c28481c115a102c648a80b1082623bc64a8966a05341e41479028a0f341e44c650939e3221ca54bc28f1482264454b8a20911f3a3c44c82ff09ca02ac487909309ca223c156509789ca424e517908d947628b2447c8910a8e051c546888ea10316f42dc88b8953b1c3c14686fc943f0a2c50f488b851a222a36dc54910a605a42b182990db61afa4c4c53b1505260e4c0898313262a744c4488f90de223c45c46b783b604dc35b507b853215c283cca1d1e5e290a55fca41051e2afa6bbc8d510aa2284797886c952f16fc3584a9191360a345df886e9137226c14688d885af14ec16b488f83be4202156c88f112e217c2e08191826e0ab40da8190951b0a342dc88651aee156a51fc89710be2f0444548b3945a22464598890945f28bc51f4a4588261442516ca2d051e0a2c5464a3b8b76079c781854701fa03ba519c88f10be2efc44d4a2f94660a445174a2d945a0a4451d4a3fa0f62342459c8b3051a2312519ca91051628fa44cd07911322a5c1458a44913322645195079a0f2235a058c5bb016207ac24e86930d8202d4842c927051e242a058c5bb108621240f080b0922f259448c828f10b1243e48b890f109a0a344234c21917230844374a2f851e28ba48bc93f10ae0a2c48b4915922a257c1478854a1030d4c566507b912a0a3445b5079913222ea839c3b500e941c646b905f90de236479788a2a0af2afc562847313952ad646988db08e621c251ec8cb156a0a3c51e5051835210ec0d14d639d56358c1688e98a0970a64632503f828a2962747c08902110a5603182949be332545534c4b88e6312a16bc1370ac60b5a6c0cd811be20aec7475029938a2b047978a60a03f09640544fb9847208bc17d4eff85f208cc17e40a381460972518cfe1152228c47dc8a6f15322a34243849d06d6158c2a38efea01b168c17c8f530485400674682b51bdd3ff66e88e81057a3afa7fcc14505c93fd609b8c6a9fe7188c5994ff19572405c53f4109883204227f4c529054d3f1e7b68fc69fc7036c2014fe18b7616f45484faf957e25944e58d8515892b362de8acc96132c241878fae959f16f45674fd9862232527ebc5470a92296a7e9c1ed03c2079c4724fc795320d644d74fbb83de02ec0834fb99522079c49f4faf861a3ebc4b2402180420074009821b1de601d273dce9f1abe0afc73d4faf92820a3448c495d925624dc80b895c9f5b129c303472d9dba1fec188872c9f4b1fec29d87fe93570d1c1a9835513553e8e0ed8f93826e31927c7c93d03b626b27bdc1470559042605f81089ee7134c26e824494ef05ac0b48a768323077c1a98c211fae0642785c59f0b46) (ReplayFast.packedGroup 6 0x6440588e8f0b2e132444c88bb145e165c26482ad121e167c27c81e7029202d41a2835f18b611ac236815d095622cc567841b0a1e05520aec27d1169052684088b911162c5a05ac5970992243c0f3814914320ab429d908102ba02d41a78563202611ac0d58133036d09f6146889282bb165c26486f30b3e05cc81b8259067e080414d829d02ba12e476c8f7282bb167c0b9833f053a0a6c81b820104b2168c104802d1de612e47dc84db0042120c77241498b2e1324517854906d20ab4840859f09f2121c0f38a9f13662c5c34f88b90ac2103445a8481116102c6747859f0b2e168c058815d062a0e2c1c8834506b607640de81bf05f20a5c36c827d0292245c48a85bb0c1a429c07d88ef126617944b3414982920ba4195828f139a269c4e2853b0ac6404c235846d08ca2702195c98d13260c4462d846b08da11944c542e9a042272a0a4c2e9029204dc1958a7b1582319477a846b08ca28f2195c3110b762fe407d840f157505261478311026e0cac5218a270a7605242b8432b862216e42098bf885d32afc09b832b15020ba4562432b851e16fc2098a290bca292213ec27d122e210c425885b122a14ec2b18473202509f6269827d085a236419588d089a721c4439886d0622316c235846d08ca21aa216c27d0b720c4409b842d08d6119426988d51dea232a269cd8508eb11bc467442d98d6235463288aa84fb22bc46d8ab51f250576747890f02ba22642168a471f8e11d413e898488eb16c4188828b131e3dec516442d921e226418881e3052216e484889850a7604dc16bd0b114590576747890f11320ab445d815d10de3f1c13ec32b145d057629d889d2102057409b81b7a16222420aec5cf10c902d644688a881633a3c27c80b1068a02d41ad815d04fa06dc84283690a920c1421688ef1266259c14c85630b620b5a216c305051e1b6a0dbc1b7085a266c534832b14c110b60f185b9051e26045118137062214ec78a432b862236120dbc4f906d20c2c2a4842d065627344d385b10532158c5d6863b0c7a191434f81b7065d0cae185832b15062dfc53d432b826e0514185832a885b0c2c27c85b9051e260c147830b1e5e05141858a2b026e0cae14c81691a562eb42c58b730c7509f648b827d111e299a13ec1e304fa0a3c4e58a81158a04dc14c82e9a0ae319213ec145060628a44c88a49053204dc2b88d2b0c8e163c174415d89f22c7c0ae827d10ae2124421884b10b616e41b485490532158c16bc5710c8e191431e86a9037212b213ec15d163e09f4451886114de228213ec15d163e09f44378897115a0b5c46c427d89f2057458f8d770b720da424381e71782424a0aec917114a21c445788db03b604dc14c8ab518c902d613e8e8f121e226450c80b1068a078c0ae80b5212109f6747890f14322264185827d145d05762d8854906162c5c7978984816b15241858acd09ca05141858b2f0c9e01dc1068c868163165c05882ff0716247a058c15d016a3a3c7bf815d016a02c40c88e8f0b2e0cac487838b0472134c07d80fd082631fc477835912cd0cae05a815d01620cac82f8597071e06f42dd859f04c60d0454f8c57051e2b1c527834d17f10cae0ae80b51d1e286454f8b7f0826291a0aece8f0b2e226448b842d07160bfc0ae40b59d1e2c7c05a8d77016a3a3c58f832b1e322c7c27c9071081a18fa195c5971d1e02c458f80b504fa0e3c0de81d90b76167c23a88491086211c1318341109605a41a6832a88eb2abc54f8cae84fb16ec4878fd3143228fc2a48145153e26cc3298c210a1e2a3205ace8f163e3d4a058ce8f0b2e02c450f82ff016a0e3c0ec815d08ea3dfc23a80b1143e0bfc05a8597071e07640ae85bb04fa104c82f90aa84fb165c1c781d9032209cc125827d09a7425c4778c1512cd09f62dd8a1f05fe13e4614868f1e36315c14780cb158e09f409b820d17f618da23ac0b1143e0bfc05a8597071e07640ae8e8f1aee02c450f82ff016a165c1c781d902ba3a3c27c84d308ea103478c863f947e0dac54844d38162287c17f80b50b2e0e3c0ec815d1d1e16ec50f82ff08ea134c607884289a718fc657415d9d1e245c7a98abf1f5e03ec07a8abf152e272c0ae8ac4816b02c418c8a1e816306447478c990b2e13942698a33071e07641c582ff0a120fbc05a8f7f148a03f420980b1147640344dd4f7fa0522452522c4f901de02c45228a9f14b502d62cb827309ca134c519838f037a07641c582ff0a12167c6bb85bb08ea3dfc05a85590a76229a7bfc5bb082a1b1435f86970c7212642358f7f21320fb27bfc46b067e3e2414b88eb175a32be53788609933165c74784e509a628cc1c5823f05fe142448b84151ea62afc7d780f501f6326465d82cf056a33144aa8cae9ea7245c46bc8d711a621c446d8ab50b7e04dc1ac8c6a94672264517890f1fa616ec50c830b0a92051405a86c50d8e1a5c3008659185240f407e8a33151a308250cca19211926c61a6834f136132c629d8c419882214a643c319048d28de06680cb146d319e1ac8a7e946b32c41a0490d8a7616c40f4830f20da2be481d4191818a064246fc2cd1afd22760f281db10c906467478191113a245236dc8df1236243436d890a913b319c64381911d1e28d418881e3113a271456081370b6214ec8588aaa913b165c1479079062a2272523d0910516))) (q (q (ReplayFast.packedGroup 6 0x2584283894912ca10342d383730e821cfc148885904aa095c49a8969206a16a44788175018a3eec0f78be085cf2584106821512520a641a3844b0b863bac4c5837d0b12194c31e82e6950f0dd448f906c94df085418f4a1782f210a423149f3808e27ca309c369028a184a34fc54d063e0bea316c2bf1b5918961a782e88a2b0a3c27e85bf1302104c28a44a38b461a1417d40ad9fca02b21f9c3dd07d9081610286331d120aec6ba43d39fca000a1e0c4c5097e3a9218bc4bd0d3d0a261f98002849f0fc41e9420f84020a220d1cfcd0345045e08b8bd3041e098c1378bb914de093c5f68ae715be310c1688b4e849f2c9c000836f06e20dcc191824f142e18b416d862518020c5c000823904762bd459d8c3e863b0094151c015027d083e5bb811706de0dcc18e8bb904ba0094107836f06e20a8a18ecb77068a092c13980ab15b2083e15a8bec822f2f4c0008c1904ce2ee4537811715ea0164138826d164e0c742518b76822f2f4c60c811704ce0004138826d164e2ddc618803b041d045e60c8c3f04e209b45938b77007603ac30f85e9164e30c41b7836d022e0d8a107c20f00c60f04616420f977200041078a6f800209dc5dc4a4f83ca07a442a48919122332c0c68cf088432a1c5c58a6f0aa204640028421081607540e281cd17be143c137810b04da2cc40d28c2501f606244374a4d807a0e8a210cc61187a29bc00284bd150e2e2c08c8041075219741ef8c59149a2cc45278bc301361082527ca8704c22e2a526cc3d14de001425e8a871716046402083a90cba0f7c62c80930842098c5e14421987a2a1c5c58a6f023201045268005001e12f41c981f909ea171c2578421149e313c638806300fd2a0e0fc80910b8d29be61e8a87171608f45828037074619945438b8b04de2cc411e8b050bd629bc5414a87a17230f2541c0af2142024c5e1893b18b12a067f383a494df03d45ef43d387a62c1a526c11502262932527c51b0a3229365fa894d18d10d962db830f06ca194c62486509493212414c884a89470244107449f82f204c2107c4a30942127c10782508947081c5248619094619a41284a499602081a523c905026e25ea174c56305320c1417485490d7e214a174c6390c860ba2522c47303c2404a325c9811e26192a51fc1bf072128b663d8c85057a31da515ca2b143d05f60be8a2c947b3fec2bd4a3b83e60e22515ca3b090e122c40a881709122aa4515898f097128ae244848709162aa41eb8489090e122c554840b076628aa51dc48b090e122423e8aa8946705fc2b6833e94630e7425c4a2d82f200b2515c4010806167c7f74631817a0fb22c7c17f1f3d161e2b484b88373163c0d981b90b0e18c2514c0db080d288e244848b090e2aa250fc48d0916121c54d49f3824a00b24f8c5c920ed093e1918277049d275e26780590cba423c311902a93a716fc24d410f83f2043a4e6c1ed175508ae76d822a8c6718cc16982bd1aa526ee67282bd19fd18ce69482bf1b65187629682a48a5714bc29585ac852703ac30e86330525264e29285230b59263e2b48c8893170c0414c8553205a0cb24c2c4fb0822144a121c2151fd6098c121410583d204124c1c5470ab517be0e78406820b17bc082464b8522192a4c0c5bf12d707ac209849c922f332415f8cd8922b2bfc6c7490d834a02ac5764279861a09e2474c8e913ae221414589f291d323a4148828d10e923a64e9828f10f522f6832802d1eb601a414348b593ea221c1488a10851307fc14448a983d21ad2451d07d20fd227627e869c912f0d84793407f80fe0012449c96b12f60a344b848918316063c6a0488f92e227dc1a889e4911b09fc342488b8b7e16d454c48478b723f82370c30b17591b262b486c88dbb138456a441d891a10721bcc5bb0931058e0b18f6f06f11a16034868488bf029422f81808c2f05140a38a58821f13d430b810e8db716fc7aa85128c1b18344f846d7920a23ec14688f48cff191432544dd89ba19fa35acf850c8b1ad432246a9813642521fbc27707ed1a7e2608df48d0b1374113466b8dc2130c2628e6887a719ac1e9460d94160a344ea45918c1a1642327c30b1d2516467e98f8e86130c242c8831312490f560b5846f07a9192e2e083808c8f05ac0b48a4c8c8b170428946418b7e3dc231fc1ed0b863ef231dc3d7080512b631e863b11c223a40a684ac8c7718f43418bad20ba265a306cfd303ca077c47645e584aa05cc1af83408b9f049429a45a98aca1b747d945918612298a14ac4d1052908a611488528b1716ec56544d38b761a141d3448185ae3db41ac8984885b16a42d3825d0146027c0eb432b86ce152418282990b22190432582e9895a06d419742d7948e0a44848427d8c9203ec30583ba842314ec81c8af90ab106de57c88528323341407a8cb482bb08040fe827282930d6445e40b580c60842058ce8f0b2e02c4264890f016a078c44c8a2f0292291c584815d0322316c2368a470b3e13e40db8a8f090228c42078a86836f2434516419186aa1b5a0aece8f0b2e02c4264890f016a28bc44c81910292291c584853b0b76078c1af815d035604cc16b415d9d1e165c05884c9121e02d451788990292291c584853b0b76078c23584990d261a4436086bb188105262dd81e30b2e13241488413212230a434986c1062214ec81d8a2c816b) (ReplayFast.packedGroup 6 0x190c83d4aa9901220b420888049013103c20988088e9b10243af874d0ece103c2c2875513771d9c3b7871b0bcb0c2c54f44cb8bca1d342f287951f6a1de43c683510ac6132c3c44897873a0e7c80584610392167c77447ed873a0e7c8058461037a1f162c9838e8ec726ec68e47598fae059c805460389f619022f2c5e50b0a3ed43e287df107a189441c45e5881217947da88110ee61f9c066841102d20d9c301468985321dcc015801b0e9204fc0a28137060634ac69e46038e9220d42df8609103d17961ce839f07da102c22185e5201611840de81c90b26167c1c782671dd117967da85b30b0a17940ee860310421f6c3e083511dde262a301c49b0d221aec4c587d706b2180a2f2c7670eb21d8c22ec1eb112d110e7da858508861d643aa86250edd110e23983fd8fb61f0431288308667347466380f51cf10b8637f82e10b3e1fb41fe875d0fe60e7c1ce84610fde0ccc05587ff0fee16fc23781dd08121fac208816b09361a4478b83590be90cce1ce833307d90ff61cf839d05c2167c3f684610fde1fdc37f84090fd6104427c80cd0bca1f443ff83670ace05b42d987f303d61234826846d07fa1a3c344869d088611723f6c7ed127f120c3ae47ed8ffe1bfc23587f70fe63ca434886bb0b7e0d6423e90250fdd1df62a387ec85c31fdc37f84090fd610441ce87f303d60b843ae877d0ffe11cc49f835907da11f430187ee927f0fac13787b59d9642e46f5477d8dfe1fcc17083330eb9110e22187ec866707ac3fb84090fd610441ce839f07ca1ffc23983591e56180c2af8aa885c307ac3fb877d08121fac20880cd127e0b842358a9b0fde11b43ff42e18b7e10243f584fb09361a3c32180c508121fac24683e50ffe2a6c3f785610c060d147728f97050e3ba43e8821504960d9c0b6906b06661ed417085d6927f03141ce893e8813141c2044aaf8fa215842c787ee955311843f7440987360e740728408953705d480546cb9dc63d7a229c16903c216ec22986930d1e1a4436086431e2e1b2c0c982b1057e40ea54bceab1bde0b0475f4a9195220b3c0d74a91952234c415c8d2295230adc1688dbc950f27545054a7182f6407a529c96f12fe18944b64a2183c211bc5ec4633814a0f72102c633040927ee3c58775051a1dea4a4c9490f15276618189dc86af11cc5ae8357179619424eac883051e27524e9cbbf10b923d647a828f108926862878ea52172371a4a4c77b05221bb24a0cdc31d422f5c754493f89060fb244bc34f0c051b864fd840f1415112e0e085971dd10c06225830306011ab642288fb0522241232ac3611e89182e2098b3486030c0449f4589860628822bdc35914e112864ec828f110d119e75080fb1a05112e493830d14a5007e00f8fc101d50fee11c8f7487770674641437d9fca00f407d90a08513149c5184251897a03ec14440af807a024405785e30bd619a4332825109420ea205ec0bd1f050cc60f58c28865f0da42a486a0865b38e415d8d4e85cf061c27f4205840a3772172c34f0532405c823900284fb3f0c07541b5857a0b3c1698d50835f06bc15d82cd1d0d06be6b882b51ab906560a290b30dc1054e1ac853b0b0104a60b483510329049e4d589b113410176049805c81c319543578984816f02dc4a080e110b20a444b240e1816e25041be80d9050e3ba412589071f320b9c49a40b792d225841be83730e821cfc05b885901b207cc1438ee901c206bc2af85630ac224d44ad825b091e05fc0eb8071024e23c42b2840b02160434022802d02523c72093c07103e60d741c4833f05e2049c0a941af92d225841be80d91dd2092c14381f306e63e6449a834f035e23c423985651f6605a420586490216182c05583ba835f0d3c0f985b506c2225c7a38fbb12ca0e242c98599081601a411984670636274c17881af03ae0cc40ba864312b61b3481240e1816e2164070904311e10386347864306fa02dc42c80d91dd2092c4b48fb31f6a24d205bc96912c216d40f58fb5126a158c05b868f0d22190c78b86bb01c223c4239835102d215c40c982bf0af503867da89350ac60df41b08f4505fe0d3c483858512520a640da40b7816e241c2c28928816f25a44b08fb5126a0b941be87410e7e0d3c14c827d11e207c47a2896501c23ca481a8175016d0b961a2836111e20a6413ec4730aca05a413e8570836b1a4c347863d0c860cbc19681b504960b94106828286fb25844b285071292167c27c85bf081a0df44b48589089611ac239903511e205d47c8905b0796216406683fb0ce61ab22c4c96906fa25942838949081a165c1a2858912820d6c2648935166a23c2225c37d12ca141c4a4840d0b2e13e436d81e103da23c47af894086fb25a44b28507129210341be88f10896216414889411f6a2a1a225c44b120d2a1e59a8934889725942838949081a0df4478844b0d02159434d86590d221aec0f085bf042a2a3449a8fb5150e2502546c47313170d442be444b849609542d4893486fb25942838949081a16fc2cf8597099217944a0893508960df41a585630936241c4e6868f0d221a6c17f86430d76196479d8a8705663fac125832c86fb2594148885901b2241c4b0859f06fa1a0410b896908cf11ac3a0873f08e640d4478846702ea03140f78aa48b132584283894912ca10342258f810cae1a5c5d3437d8496)) (q (ReplayFast.packedGroup 6 0xe742438c950e3611fc39b856108da1a7424b84f90a02102c2fa40bb865e03c425a854107360e7c1ea844d025202ec2d8853b02da079c0d9847f090611040998605216211b424c8ed51da21a4c2fe86c102c2156417084fe836716c4015801b073e04fc308844110a611ac5cd416d87aa1d9c07883d5089a04a405d85b1065e0dac23f882d09fa05b40d9868910421734429416d889a04a407883d5017614ec2d8832f096a1504241839f088204cc344816d187102ee3b781f106c218c441c883108fe209c0f3846d093212cc1a787e302e63cc482880bb0e2912ce23f882708da126434886bb204911361ea832f06aa1b9c226876e87ab0cbc25a854107aa04a42db86a087ab12d42a0801b0056060c09f832f06b236141ea8831026e076c2d8853b21621e021eac3591b0a04dc1ea831510623cbc3e043d59ace14ec418432f873a0e7c17f872d065e1d0432a88310ede16d40f3835908e604dc24c86911e2e0f542eb84ca865f0bfc29d83110e76195438d8359148a158c2b0832e81e303c476e80230e460c443d540f1896a150407887410f56008c2db86ca889b11fc413883108da1a92078c4b50a8216c429d80f106aa11342a3903b162e1b1c32c85530e75113625a84b3089a1b9e1aa81e506c903c629d85b1073e008c39187a30f3e079c7ec90b10ea204cc07846cba072195c34b86a10ede11fc418882708da352a350c02b00360e7c0c18b37027e3c2234dc4b50966151c226447f88fe2a6a344c547102d18c62d985b110710cbe1ce839f065d175e1a88cbc81e3120c22040d386d6175c06580d301e118be0a3881e8c570e9c40f46118a8e1d82302d0b1102515de2bb869081e31c6407888108beb1004398458fa17236722c6cd9d217238f2265c7e30b1e209a129c09309ea094c3158b068133010c2628b110131105e31180b4881305cc19d42e193e219720a6c451211102d626880b481e30e6c1ce80f082531ffc3fb814d025224fa0a6c7f302521d7454d87ef08da0534094875d08320e74318414d80461e7427e86ff0de607ac20986da82531fcc09487fb0b621df4011879d06d60e741cf848703c211cc24c868f0d2e1a848358aae8253008c3ce84fd0fed03c620b8fe2817b02fc1394023804603c420487eb0fe604a401180bd01e21d741cf839d029a163c3f787ff0fe63e94808414d804602f407887d10ffe1d7420487eb0fe62cd4094c40d0fed03c605f862e817b008c0f780d90179008e17080f1029a008c241812885570d7436541b1836a06ba094c1290ed610243af84111375008e0a682e101e2008c39385850e3d067e29d8dd880473ed4204846b025206c42c287791f6a10242358129036216143c884b500563ed4154840908d604a40d8854100361614105802305560c44235834f0ac616c429d8f490da61b040cf903b0ec1067e1b08dd9197e067c0d741b18eaa1f343d881f106c20d3c1c487c110120bfc62e87c8829b0b84078812908d610240ee8fb5029a06c415584cb0f721ec424680cd069e04dc1b38169032618142eb81470f79132e0ee84090b0a1e443bf87790f020c4424680cd06ce05a409b8b8e85571f342c28794836305347da8129081200ac25a82d90556060c0d888110fce123434441b183ba11ac0d887d5091a03341ac849b02d611f43eb449b828a0da43089026836307742358df0829b04a4204814d019a1cc20a6cfb5025211ac0a687270b0a008c39481690e920d442b181dd030612d4015801b055204fc10587410a8216c429d81b1147a03d4234c32d1b59053620484691f6a05340b4872888d3121c2468804829b3ed41b481dd0e921ca40a681bb0c9241ea0a6c4b509660534226445d8b460a0a197c7370b1e1ca20b6c147102d04a638687110e2a05b437d85bf08d604a437581e108121c0c206849b0d221aec546871882db16fc23581290dd607842048703081a126c34b84fb091a05b43778585065e1bda0b6c39f073a163c0b6412988121c0c246846b073a0e7c09486f706d21c542dd85490e2213ec20684430d1e1a742af846902d9110e2dd8496879f079c62d40f185c203c41e7441f826e41521fecdf305763a421e7c71108121c0c37785850e1a1c542dc848d0dee0da427d8549079e1a74347840d0e861b9a1e7c39d073e157c230816d8e12158438c41298b0a1bba078c2e102522a6c0f88409096a00ac1ce839f0caa0bfc1e78585054e1504220813306c20e3c2d785971dc605b406283ed15523b940d483c51dd2059c1318a1f07fa12d401582a703d61274349869b0bfa107c22180f101ea058439487410c4a1c9a078ccfd145a0d3c07887b10c261ca21e7ca9b081213247da85af0efe1e343ca87850ef21e243c8848d09f60f3c2b083670d2e1a842a38780888707ac7b8858d09f6162c406441f904a1f7c22e882c82db20f43f38811105221043a487cd09f616e41b3816d091a03342b381e30f9d04a617084cb083e1d3409484430f0a11bc3c4444385c2132c3a68129083e3ed43bc87850f121e443c0834d08a5107e3f68265112d04a62c281dd1f6a02ac2048aa90252110c3ea87b1019a1f9c24385650d221a6c78b841f068a1fb439487d702d6184a20fc5f5083e1d62221c40915523ed401584b50b0a0aac59a84870d121f32094c58503ba3ed405587db0f8220d422181290c0a) (ReplayFast.packedGroup 6 0xa2c14787f482bb2a740634103818e20bc3898515106d03c62098608804f009c0da84b701e2122c3b883530206150406381ff040205ca078c15d018a03c2081c103018e080c0fe81ff040206ca078c2ff06aa06bc08181fd0402031c10181ff01e206ce76f82bd1b2209dc6c440f196d6194435d81df0b6e0d5c0788578835f0d5406384b703fe08042a081af0ed903c610182010abe158c19e87d8804f03c401387fd018e12dc0ff82010ff215040d7c53b02e7396c70582771c51040e063820303fe080470f8e3104ee380a078c02701e2009c3fe840906b21d6a078c48b069102f601e907e804f02f41018201020603c4063827503fa009c0d74103841e040c0d982910f8616cc37a80c70ea607740ae80ab02e61efa0dac4b7040607f47454103896e15040638275040600a40fe8027040200640818a91027e03c40d7c0c52175040e10784b70a820b740638103051e080c10081af01e206d429d8e5a836b080c80487e0835f080c01481fd003204fc0d7853b036a1db439f81371a4d040e101802904020064081871305d214ec37c81af01e204fa16ec70f018e032c10182010e7a20dc0f186250fba05fc078833b10461da40b3848908e20d6424d420f83660a4438b87cb041e20ea148c20303fe0c5417b82f50b2a06fc1c6420f8e8a20fc185883308262a7a0f4c1f11f9106ce3c380c70dda1e2c3c9828f03d613f420981b30eee182c3a581f10db611ac236878302ea30120d9c413018e080c10080f11e6215943a54103840608041a783590df203c437440c7818e080c10081ff065e0a040e490650b3e0d0c3ec85a31e021efc4198625105d031e19781ff04021a040638102832b165c7ea4103865e0654081877b068a083c3bb834b0f2506560818195018e1dea072c59703820e42063c32f0206031c20590650b2e3ed426480e50eed06560f68103018e102c197906509f2065435a878a832b0dd44a44103818e03860fe81ff078a0f0c12240c7865e0654063855d09660b74207870e818f065419780c7040607fc100855d20ca0a042d185970b3e07240e08f0106861bd4070839105fe1b9454f871281c31bf40f681b2818f031c0ca832f040607fc10090650502165c2cf81c9068603843bb877b099203963a58b350f2503861978195018e038483285a31e0208040ff82810382165c27c80e50f861ecc2df839105fe1c943e387430d1e17fc339842502061eec3a186930d820e9c0a382bf0055040e10181ff040238845c28e0481cb0cbc0ca80c720ca168c78080e5063207fc0fe824100ee1cac7d487f881cb41942cb84b7040600a40fe8019099204fc2a0849481c341942d18f01040207fc14081c10b2e03943f487b707220bfc3978a9f1015031e0ca8487065e03940ff82010b86040c16f8291060e3e0407090650502168c27c80c71e0207a43db4307865e065408182df0522080c1008e350646386a16fc2df069620ea16fd0650b463c043e1868d060e1cf2081c32f032a040c10181ff04024194140859f1e6a1f7216ec0e5100d040e2e180e50522040c7be8f8101c21f4c0bf880108da203a070c29101c1040e0728345041e1f4c0ae80ab0205065619780e5100620ac27d848d040607fc100855d20ca0a0438584b30b46165c2cf80c70392070478083430f7e1f641b481e90fe20e3c1a28739105e078c2dc832b05323884194819483d30da410181ff04020a442e081e91c6a386c6ff8325064e0b7416f85f089670cbc07284b306cf0d9c38544b3865e0394223c4130822200a1b3c40d0e01083e101820106760cf40e4859f041d03960728507041d06ee0b4836703ba12342b185b313161b54366864d03761a74223842488ab3b0c6ea82bd1d050cbe22a86570d2e0cbc3cd87a50b8212cc378896b0f4112ce747877488ab11543d6448b818a057223fc4b70a811156197879b20721c82204c20304020d7c204432f8f5a11543cb832f0f3218943d4445588aa080c0ff845b85ee0bd42ca8a3e817b07f410080bc88ab0c543ba4453867606f43e2833c865f080c10080f10e9e12dc1ad833b0f5a06f40e481cd06b20cbc2298541035f080c0fe81af1bb1114e1b680191df50cbe29d87a882ff05fc197444d8b02160c2bf43d583b615c423986490d2e04a21d6c4c5097a36aa1cec04107390e7e0208115073b24bc1d4439b9dbe396a1c0c89119ed0d766868ebb031635aa197c203040215b41a142e183be077437e41b38dea1bf438b86f920d21c120b9c4130c4102ee2e180ba82af199c35441298b6a1262069c1e70c9d02ee0ab889a8057079c3614023869a11bc229401b817620d425a854101762104094801b08d61d2440f848b02e60dd401187af06d60c4431785bb03ce1264349868f0bfa1a0c069815f209204dc3b9847f1052116c44e883c80371d241ba80230056006c1cf8441026604fc0f8847f10520c4431781b30bf2057c0f3883483671ebc41e84fd0b7212240b9836b0d3a159c80e87e682e7151c40f4129817621043a483110c5e12d42a0839f025216f435081e50ee606cc2208133075a11541a283470bfa1f9c32981730702416c38c8291107906ce0f283110c5e11ac41a86a506f21a4c2fe86c102be0b44315416d9a3e34dc15e8d3a81e30d7420440bb81e20cbc05d87410e761a6c42986c50d2e1afc2d8836b0736))))) (q (q (q (ReplayFast.packedGroup 6 0x2f9c0a08b58888f08442238c5516fa30bc2619066888f0ef417143f5972642e462243bb8a32146c1fa8b8886f708442358441129a0412171c211000a038423582e307760dec589800702660afc22083f5929a2db21bdd06706f62ca21ddc21105c60eec5b482bd059e0b4c5e48bd100520f321ddc53f000a08441f480e1001e09a41f1837f0a1e13a435186a70cd2198c1d08bbb07ea30ca1bfcc3721722e1a1bdc2d3000d0b8e00280e11726419c6224211842208ec11c80050a7e0b8c1bd805906fe0eec6228be5167212f435543bb800a04642a8846b088225340fa83bb057e2fba1ddc4bb1e3e0afc07a8bc886ff084411d82e30aa211ac2d281d10882253417e826b0b3207144a1437b8aa211ac220894d02322c2c15f8aea85c709b4171436b891e2f54594818b01ea21cc435846d10d90b8e2cc81c5071e0c640e885a512aa0bf2146caeb09fe2fba108c21108d6123c248820b002a01341e183f2842311ac0e885a5091e154418d82fd17ce2554220419d89da10220b4c00500fe275c27f416397ce303202ac05900a905760a3802a8297079c18884d2828331b41698b88820b04145af8b3d057a2d1a082c14b17fa0aec5c9410380b2016c02a40f1941e14ec50640e1897612fc5c940c78622084203cc0451fb500a609183ba803301e437680c700f21c3c38985b903fa07fc07080190dfa00a4122807705fe009c1a2870516061b92014c0790e1e038406382ff004e0d1438980190dfa0dec32986c10b7213944c1870480330c5437a871708fe080c01481fd0032189429d86f91b5a0aac1bf40e1818e01e4389802702ba0c5437a835b0e2e189437c40c780f21bb431a83c7172101e62eb80c70f8e01e43c78315172213940814079818e206c39f81470c0a11fc01383450ff20c3403c8162818f181423f8141004e080c01481fd0402006406380e105c6150c6d68d9b057e348409f819d0bea03dc30840e1818e11fc30280f106d60bfc0b48027068a01dc07087f5103216f458140e1820a038430541058b72104c3f88027068a2c0c40a40c788fe1814078836b05fe05a406380cb03fa07fc39e872b0b720a3412280770c560412146c47f051a08fc17180590ba10dae223830f06221caa0b4c0f10c0a11fc18f871d0622111a078c605018e032c23f836b004e0d841ad862d0b7211a429d87e50ee205a4419881d01e21d12234c203005207f400c84688c5b009c1b08203005207f400c883b0a7611a609f84688c0b009c063815d051e20dc1b0873d10761da47ec882a8baf009c06386050bae0a3c41b835b107618943ee45d788fe181401381410c220d8423f8029003204fc2eb876908261d922ebc5d70c571cf420987388c231054305c20303fa38d473b82bd1b4d181616c847f02ba247c18c84468beb080c0fe85f199ae33b415e8cfa8ba311fc146820303fa174482c8da08ba300d403e85e10cca2c1c2e1ce69057a38ca146c20303fa07fc1464079804e080c01481fd0402006403c85431b5a36346cd82bf1a4204fc0ce818319ae19ac8578da08a87150c2e0d0b91cd1150e03c82bd05a6130c7098d3d027e06740c18ced1146081a171c20303fa0b8a223c20303fa392c6ce82bd1c5d0d9e6d390b91cc10b8e6498cab19450a366fb8d87057a38020a0c2e3051a0504403840f10550b8e387828d86ce05061718717088e05040638027068a0b8c2a1828d0c7d150e37e85c10dd2170c59a86f885c7050422381eb018e0a3c170c4fd0c810506063844709fa009c1a282e1051e050445487f08283050401383610ec90b860a084470dd21c5c2e0815d0dfa031c27e864520721b920a0c70b088e0b844018833091a0774063828f09fa0dac10181ff0b661f640b4856304f6261477e86b30a8617440a082e305fa1efa2ebc20303fa04dc2e6cd4f1a7a0af4690437f827e0cb2170c833088e05fc013834506b6057417085cd0e0e1bf4238837e8b9b1fc406384fd004e0d1445445c382fe1c1c237816b004e0d141ad86fd0e2e170c4e69011059628822e0c361004d111e01384470ed217041b0815c8b83009c2e083610fe917064158027068a18fa223c82b0b8220ec013834508e63df43fa835b088d1706013815d06b620ec223cb350fb90d9e22383668397072c0e1890c8b0f10640b745838912069226fc20d09be136403f45819bb20afc6d840e381c600b22bfc411161915862b0846d0d3a1a3c0944571885614a409841b7861e06dc836401b803627ca2b2c01b0b0d05f600d817c8347006c0d14553803622f2280c01b1f99132e00d8fa08973006c7e840218036008225bc01b18c505be00d816e896b006c33740d78036035a259c01b0cd9126e00d8aa48917006c79f448980363f7a243c01b0d9d109600d8ef2805b006c0164409803612e21d3c48320390d5e28f80a88697245c67343498c5a366a0f2c3930baa00f47bb416383ca058a197c46507e50b7e0f082de86570c2c5e24329868a2a420f6c1ed0c95083e2de820e83bf12dc0ef43278982175218bc4c5062d0c960f68a4e8647170c445431388fa263a183c01b04ea031c7ad42e98b622f8a16fc5b518950b7625b8f0a852311c4629428b860a26ca107c3131ef5077e2a68fac836b0c14797419783b6065a0d9c5b5182506be1a389b082e7038c839406f9e9a01ba0aec0c702ba) (q (ReplayFast.packedGroup 6 0x1ec02b811900aa00740e885a502c601fc10682fb02d2062c01c81130be6188c1df807b00fe0074601820d03fa169c2d28c2f09c602d416d8bef0a5210220b4c01d00f6015c08c855100aa11ac2cc81c5039a300c594826b071a069c60d8bd5031a0ddc472416380f6015c08c8055003a135c6014139803a123c0c58039027204d408a816317d1015e5bc805580aa010403d8119000a12f402b83a0826b007415882bf182d044e09c81110226045409a8fe917e5015603d8005097a0ea401a80550aa2046402c8169030a10c420b839f12aa2fca0c2c07b0232001425e83a90cca17dc00e811302720ac415b818b17fe09ac590416980f6001425e8035003a11ac220894d00ba0efc2de80c98cbe172c32e8623001e13ac2aa8bfd06d6315202ec01d15de2c2c1598aea80b301ec08c8551003a11ac03f844100b2146c577405980f600140648f4f00d208bc1e280bf00b9015603d8005097a0ea402a801d16e200d4570807b000a12f41d4865f0b961974311800f09d60efc5be83050169015e00e8b710cbe172c03d8005097a003c1e684eb0aaa10f45c94055803a2dc432f85cb00f60014007807f172615547a1403580f6015408c803516f200dc02b403580f6016402a83cd006a015c164843d188901f61648c4480af01ec0028059001e05a427f82e720b219942aa805680b301ec002801d180613fc01b90590cca1ccc22440578e66124a02ac13300b206144a6807b000a007402a8c0317d212f4089839d0316063415d8b2117fe09ac5b84055826601640c2894d00ee01ec00280550bc21994158828c80ab00cc03e805700a9061600e807b1e1230340b48c3a80b301ec099801d08363c2403f805920b2300a02cc07b000a04cc03b841b1e1201fc02c803300fa176c3118b3b030a11441c9893b02d22eec13b8bd4872701ec00e8c0902d230ca0c2c01d00f601fc106848f048e2402086c6670cf6061203dc10d087a01ec622801d180611ac0e881c50b4a0b241598b7917de175c5fb82fb072501ee1e3807a8727407480a407ba17201ec20c82c507262b841368af2872701ec15982c5098242e4086839300b600dc1d28f1f0cba199431185e121520c0c05a85d10bae2db45ba8029162603d45b445d784623c8a2e8cb6104da2e7a20cd0b900f6043421e839317262c2c791803704620e8c5d7865d09a241643118303205501ee00e807b078e2bba03dc10d087a007460b84c10726016c01b83a50cba199431185e108322dc4791823100f62e745e68b6f01ea09dc590826117651066086843d003a305c26083a50cca178401b801d021a10f460b82cf17fe0af45f4839300b601ec01483c3164203dc605410d878e074400e85a508d61064220894d05f207542cc81c50ba22d2c56e83c316ae0e440868b4301fa3d822e8c94d003a146c2decc170a870afc5f4451b929a0b2c1588bfc89af0b2c6224447888e010401b8adc888f2d440198af68833106400e844716e22cf4158895516d9111e00e8447058e0aec262c95517d1111e00e8b4b055e25545a34419803a16640e2826d071a106448f895516962ffc15b8be8883300740e885a505f608c47ac4417891e25121c9c3bd003a301c617841716fa106421e843116a6313402081150726111c33285f702720b0c0c58c1d04d62cb2223c3bd0cb62d4a1c9c3bd02b20e4a20cc3bd082e2df462a83bd003a301c162826d1839105e1de801d180e0b1c5a982c9087a31521c9c3c715f50846248821086ff105c32e436b85b602d2108c4d7076d07d6023813e833b111c61582b517f9033e7db8550803b007410680cf033a01fa067c0cf08d6110420d81f5028216640e2831f04da0e3a0fac0cf003a11ac220841b045a0502067c0cf003a04cc2488f5d033a0f2400383e903e9067611a8f58819f00741e280690466017402280bf0115017623581d5038a123c24883f3002a042c045401d819e0674108801d00ba0f4485c841880bb00140078b7916ea2da425e83a10cca197c2f585cb09d2143c5c383e907be0f440fa8b8100820172171c46d12ed007600e819d019e084421e846b03a216640e281cd0b4a15041f482670a523ce40d282fd06c60f141228f06803b00740678211000a30dc25e9067170d0076235840b1fee102c0ce80cf000a003c10883d102660074218839307c607d400f90b917a900760ce82e3003a3d8c79242e3891e12441ee40cf833a084421e8431077a0f1c1e18393019e0b8c1bf836b167e2d445a18add00c6131436840cf819e0f0c2358ff686d707541e183c7038a06740868211087a10c41de839308d6073404e81a521720dac57b4393891e12445b08b3d16f22e245be8b8703ee01041c9811500c60e8c234c65d0b92171c068808d07ba2e02067c19d087a084423480cf167911a60ce843d21722d4420cc2cd18350b8e85c8c2e833b07540e282e3033a10641e3810c888f0af41678bea86f703dc540419d85c60f1c17183c306f6111c108819d17ca19ac5cb8b6917b62ba45ea8469059e018c5e88f1f005203dc58d419d8b32071417f837b026607542d3828708fe0e3c21982110a36067223fc47f1131146e099846b0b32123c248827107e60dfc00a88bf01e6132423fc90f145e4154459419d80320b8c2d081d10b4a0bf429a819d063511a65f28b69057a2f220a0c48f020a) (ReplayFast.packedGroup 6 0x6062b283dc82f70b1c6d341798386074c085416f8aca11820b4c179093e3bb40e784b282c706040074159858e0b2c6f7414f85a60cb20a0ceed07b904e61698d6a823b0154153410d823a043209ac03916c5046636c8f8717cd04560bd802c822737ac0c58ce0820f336c6e2818b1a4904160a78130820706c4693407183621604693406d80e201b400740e1881a2152067c03706f503262678670817b158c1a88a4480f3003c280801c800b001403c4095800a160a03fc0050c3901f6002845880f700142954061800a264a02ec0050455015e00284d480ab0014296404d800a1222019c0051fb900a600285de803b001477d4013800a16b2007c00503ad002e0f7816e800f104c4fc4005800a09b40054005800e108421d80550282007459e8115001e0e64082848f092200a41e383c5002600145bc8b8716c201042ee81f700c611a2014c01d16d22b84007805b00aa2e4c5bc84c11e3e001c21080fd01ea2e1c1f38b12803b42e400e400f80aa1244019804d1eba0ef41df853f000a0f34014800f01c20b4c01f801d09fe19c45f2403380aa05041cc800b17260eec5be8061167a0ef41df8115000a2b8407081030066015c32e80c880af003c0fb8623095e171c252824d04ce2d92026c05516a60b4c62a402980aa2c2c1698adc803b015462282d316a1004e00580290b56075404a400b80aa004c00583f48027004c60d8013001642e45ba4013859e002c16880571679002e00e80070842002c0098435129a2ff2009c00b0052007402e8bfd17e62fac1fd8aeb0026001403f8bef001e00a4067801d168e00cc25e84ff0ce22f22009c029019e00745a38033022a0e6411d820b17de004c0268211163a2fc40c4805b00fa098c5d8405d801600a406785a1039a0174131834100f608f411d820b088e004c00b804d042223fc62a8b5f18da2ce45e38b0b188a0e5402d8115031201f654185e3017901ee131800b00f6046401c807d000a01546368bc7161631141cc811503f202440818f7709fd01f61fd802880f7002c02a826f16710176083800b891e00a4067805d17ce002c08c82d100f609bc592407b891e00a4067805d17ce002c08c82d11846045428c8399000a12ec007803900f62edc0fc8091022618542e9810300f9044e003842109ea0f8460f407b891e00a4067805d17ce002c08c82d11836123c01480cf00ba2f9c005811905a224ec60f80930072001425d8f6700f601f61fd8af280f7123c01480cf00ba2f9c0058005020619742478029019e01745f3800b02320b446118115073216640e285c703ee14fc176894280bb00745f582d1168d002e014823b0416004c108804d047a033c223800b05a2308c5798c1b164a30741cc81150982016c1d4865d0cca17ac5418bb71276307c5a28bd0801700a411d820b009a08f40678447000e108456e8b51161e13041f0826316aa2d045a1809b001500a600e80290b4207440e685a517d2015460b805d17fe0b3c1688b71169604642eb82fb202a098c1a0405d8b3207141c8802904ce2ecc003842100aa305c1368b7105a62d2c0d083e100ba0d8c6048c0316420c84129401d8052007415c82b7056a01545af8b9300f6154200ec01d057e01f4083c055185501f603e801c819313fc5bc407d84da04cc14b8007084210e4082401d852e00a400e8057169601f459e90b916a101f61e685a703aa071411e823b04be2b74135807d1dd22d045878b43020e09dc07a8874813b004c7ff407b982e3edc5c9405d800e0fac210401d80522ffc5a6801d033a2dd47db8118803b00745a640298b32071417f839103a2169401482f9123d00a603d802900ba16ac2d385a103aa166404e84df0462082c0098017044e3e5c47f409d838a074417f8599072216947d3407b838a074417f85a500f6083417d85990722247a03dc02900ba001c210807b05960acc162807d0bae2e645cf812303423cf203ec5a703aa2cfc5a6823109b2097c1058ee90026089a03dc02900ba169c0ea8baf0bae08c426c8b5f04160b0c0098c2b044a089a02ec02902320b2c02a82c304da30aa014c0070842015421d802880b3011c0794057800e10ec2104055800e10e42104035890625d2014c02917260b2c59e4029858e0b245af401d800e10fc2104007806a10f403d80350266001c2a8801d00522dc45908c17057a0b3c0898be8805300a401a807b0aa20014070800f062213ac3538663074201f45bc403580aa00d403d83cd09ae00a403d805500ae3c244a683cd006a056400284bd0bba016402e83bf0191015602a8057806a01ec00283cd0052003c163831116f2061c2ee40558b32071400e826d071a16940e8807b00fe083417d891f006b00d403d83cd003a300c02a90b916e10156136801d17fe0adc262403580f60f3400e8f09182e25342a14029803a015401a807b000a00a425f803f1e1a300a014c055003a16940e8807b005201fc10682fb006a0f3400384370cfa2c846018c0d17d2026404e8c0880ab01ec01483d1058e00d2014c03500aa0b1c02a803500f60f3400382c905820abc59c8bfd005230aa02ac07b006a007460b80551642015c1e68135057a2fa209ac01d182e0b3c089c02917fd015e00e846b026604d4220894d17d1015603d8005006a12fc00e8c0315fa19942fb8139000d00d601a805515ee))) (q (ReplayFast.packedGroup 6 0x39ac18d8da705b2013405a8dfe809b3d5c1768d49005f0aec71a40298052007c1df8f75005e28ec133824e805f097c18d8f75003e00a40858f21010a0efc03b83ed08720fb4235866b09be00fc1d4865d0cce0134241802e809b0354013810301ae0a6c85d402f868a099c29680f1098a14ec2da897d120e04dc0bd40299eea0efc00f80070806061c200903307da070404585970d0a174c1c7802f0872099c33584ff09be0ea432e85c90cce14b416985d6803f0f1c21b8f75063e250418f8f75009a155403b83ed08d617342e2825b001611f41ab80290d02099c12a801e80533cb406c802904aa3cca0e1c485040a11ec266850f0385096e026808501023554235855500ee0a3420c800b0b0e096c1abc60d11261b5c09b85de84b7171402685550442096c14f840884b705e4016835704b6162403e45cd8b9a23a22f0c2b9059e36da2efc3230dae05ee0b081e71921053e0bd8d488207053c08145db8bb6369a0e9c0071c85013621b831f1eea013407481d2886f10dc186831113e9074e71e8d9d19de390401f80930bbd013618f8f750032146400b83bf0bc2100c2009033039207040e781d30946013452a8d9d1a7e093c16682671c75178618f83ed0872001c6d38e770592390a2efcfe7160d177609281f481c3215c070884e885b100c20090330382073c216432b865612822edcd4905a639da2ebcd451a8e034469945d3802e120c0fa45d18996104c2068ad111610a4609b82908b9b101400345c7a172369a021c14f0b9900ee021803a86430dc419045539d7634540c48d7a86a3168c2a9432b800e0cac2e3403f80860d4201dc03b007e333a2dbc5b72131171e4f08a0b1f5224122e1c0d7021516f678785448b6f28cc48945b1896213ba2d6c42702dd15562aa89fa8aa7146400b855311d116864bc85a112f916ae209841114e90cae47a89d5065621dc14789d08b5326dc437840f1389169e4bd8a1314160b7c4f545a592fa283450a85a913d912862508a10800f21f400386e08b4325cc4b68b8d11b915fe5018a131416311c482400790fa15fc003403999e600e46a14351807a335a14ace971d3a3a647038e250a1e0a5200fc351003d166610f84b48b13168c446858785f60f146aa4285814e00b206cd06f00d2088c06c82848b0708842044581851a108200bc0171ea115ee28284e280df138403745798af20b3415a8d5a8af33a1415d8d6e8adb36cc69482b71b9514ae6a68dab057638da019c52b033200ca081c3290205068e01381a284a300f412844878aaa121a1e8c5b907a115ae0f086de8abb10447bc45558aba00622a8c0870106022400c802c837703340dd454f806e2a022a1c5b920890e5e25e86b882a716c40a9410f872e043a25cc203097114fe69f8d9d05a6392a296ce711cda1aa470e418187c20604197452b83ea0484019401f803e3a742678e06849f36746778e3d1c7e390c70a8e410122093a28dc2cd059e359a28cc0150dc50746016817782ee074227fcda31b4a361c6d3809b1b1913d66a18da1057638ca275cd9d1a7e0aec71744df9cd236841698d4289ab056483044cb89960d5426a44d9859e0ae46dc4419883207fc17a4357805a035c1ab43d591fa279c1ea8972803f3a646df8e9d1c76007c68044d79b8642e475044d586b226b2265c9c906a62a52262ca15121225fc2dd8ff4896725e450789031f4627a21bdc37b1529108663784ca86132584498842112c5094e184825283a3009c0e844af94aa129434689f513ba279431289f6894b277c5078a0d0c4a27a224fc9c90927266431289a48923290c50e8a410c4a289a247ca0f06b225e20e8c1d1067d12262b88540835f06bc2bd4469a11609121a8c9ab111d0a5613b8294829f04cc0a742df86a20b7a1b2c35506c910be217843b020905060a0840888c3375c1698d6e88b307bc2c3445184460efc27144498b6e15e47d89038815b024405644479c2e394c6fd8e4f0136394221fc1c701521092056c03d015a29320e1c1c30342010c66d43f1838606840208cc8846f170c6d0417d814a05f41ee409b89ea026c1f8823701a110de47d830f120d10d648483111429093e27a824e8843189449241d787860fb20acc1d702b20b246bf4419851a0be220bc53b11910fd614682fc80f7018403d43a5874a0c442c443a5874a24621f3c7770f261e1c16f874a87a316ec2d88ac0879b0b6c1a143bb823611cc23689c0874b0c14485439f826e26421ccc95f026e27121cac56d15ad0e4e0308540871b0f64314437b8a762a4a1bbc53b02950dae36c844086930c54124432d83de0692190c28d00250c2e287888485b715ac20442af885e14d2129ca5104a62a4a03dc07b08810a9e03783c885433e6c204428d8a9e1534204425f878a097a098c131060d097e21d83ec84a70c2c49e409f813e039a126caf1176a0fdc613422b87120e2c0e08fbe844f21bc45688d105be2362108c2111a1908962c9833e842303ec07a8cba841708340008055081107f62028ad283ef03241d241d782b234b20eace9f05a6357a0e8c2a1081104e609c8ebe839b06b422041c59b22373c0298dcc838712f433a41b18dba0f220d3d08b0791068625e8676821707cc085419d85da422a0abc2cb1bb1014e25e805307e2055c351414f829e0d220c3c06517b9061616382cb1b59) (q (ReplayFast.packedGroup 6 0x3b146ed8d11097e03ac266801b0c32186c1e885c90b9613a447a810313a900ee00f800b006a04bc7ba83e1077e00ec1f7817b217237b46708ddf1a5a12f401e84cd02260ea432e86650b9217ac80d83ae8077005c28c80191eea0f740ac83e1089e050a004c3bf002e146400c8f7506ea0f2c13a903307ba05641f0844f02863b347628ddb186a34447658d73097e0a4c07584cd0076062c5a4850d0a16186430f80f901da17242f480b30012023c1d88699083a17fc0a3890282870efc006d0b91bda2e0c6708ddf1a5a37ac25e803d099a044c1d4865d0cca19842e485eb0d16000c059847708f203b4004800d011e16d41d88609073904be0058f7506cd00d67ba84370069006e00d8ddb1bda33846ef84bd20ea00f4608401ba1723b347628d11097e006a01ac00b063e135a00dc4cd04f9002e1e3800b003600d40a18f750216035409786870b2628ec1a280db1aaa147c00f807707c20cbc1ad86d908322c542878435094a061432a83e7024a05620c2c32d0b4211cc6c04143806a006c1df800720661284042c311009323d448240359eea002c01a80db002e04bc00d865503ea007c1f0818721723a94233830a806b3dd400f812f0016001c08580d50d0e165c2c985951e4228ec0bf83450a3e006c1df83e107ba0cbc0a18451035a0e5432a85dd07ce0a240e1401b825e002c00d80db077e40cc04280350092022c0338065080e165c251838b162a2c7c1ad81798826129201ac12f0016006c06d83bf010a0fbc00f83bf0032146400b83e1012a00d405a409586da07d40f880951e89021681980db07de38f46778e491c7e00f425e83a90cba17242a28df91e9e3d5c1118685080e073c20c89550a7d006e005801b000e042c06a812f0d0e164c00f851f1eea0f841978433086202d200dc00b025e007c71e8cef1c9200f425e83a90cca17ac00380e91e4228ec0bf81f2801704bc03b818502f2147c6aa801b077e002c22b9033145207bc306889309461b5c191808504f2276485a4085864609e44fb400b9eea10dc0c28085003e04bc00d81850a3e0f84101801f07c204bc2aa843d0866002c0fa80f3004a0f7482983630f4d080e074832d030e00ec1e0824f1d4a341c7568d6504060ea2127c50f148e42e46b041879b8e336c6e0810704a1006e7ba8437003502061588d9a8037061400d812f077e0fbc8198a290d0a061a00dcf75086e0614074812f003e38f41d6803f07521974332867b0bd607cc489844f014e0804074824f008e0204016801b024639142908e2e83e707cc677424f9a7e38f47248cef07c2391c0c58396830b04bc1df800707de061481984371c7a33bc7248e3f007a12f41d4865d0b9215146fc8f4f1eae3e5425885410a7d080e0c583d283e7428470a41879c7a367471f8df90b7a2c1a0c2c3bf206623a20bdc04702f601ac045417f86b642620bacef900c104be18f831b025e05d40a1c3c71eea02141b68d550a3e07cc22b810b01aa05fc21e843b08660fcc19790531dda167404b82fd03fe11642d3850f028603c420689ff0a7627f20bfc01f06da355428f81f308ae042c06a83e107e60cb47768541088210a42e1820302fe0ca41f34175878e04bc1df8007063e05ec18d82ff1eea007c1df903307ae128400c807707c20f4414681750a8225542588f9505fa06fc0e784a9080e165c1c7835b0b4e143c47a89d515c6104c781887e82eb11045f3847b040a121428790b9099a0fc2097c3c7025d02560cc8094825f0c7c097817501b7036c0854175863e0efc097817b003e3dd41eb83ef02ea10e401ac955006a14ac27a83a3217219743328cd71b4634846d485c90bd61a640c5901a82eb010c5f3817482f7005c1b6804703ea022c0f880650066101c2cb8f5e825f0c7c00f8f75000e042c06a8f21010a147c074812f087a10ec219866b07e63bb48298097213217c411b803d075219942f590b921423632097c0070216035428f812f08720fcc7768540825f001c02182030b8604bc0bac3e1088105661b6843b03ea0fcc0f881750129039601680d7853e0bf201cc13702c100d601c8041007a332a00fc01f006a0fb47ba84390876135201ac01f00ee0fb47ba82ff0afe0bfc01a40299b1642e4706401f9eea007c1e38029077e035c7f180e505fe28ec17f843507da19541ad846b087210ec2d3850f08f60a5c259840d07a9039600f83c70052035c0728a3b0caa0d6c4d085a682873b4c85c8df481cb007c1df80d71fc603941f6846b0216035479080850102355428f831b0286009c13990bb0b8612e42174143868a0d6c1b083e70b4e0a3417e82970966103426288fd216a25ca072c3ed003e035c79080850a3e07fc11185c305da10ba06bc0d701ca3dd41f685d308720562072cf7501c9040e76b8147028642e427b8ec481cb035c03b83ed0afe00d621c803501e2036676790b91bdd00d623585bf174a1a4c34886c10d7611ac01a89071962242201ac6371dae04dc0a3803481af007c1df80d705fe013400340d7803e0f1c01483bf000e10042cb840303820e3c1ad8345099240cc25085a707da275447a846b079e1312014c02907da10e421d8f75016b061469082c91a9d013620180e5080100a60148e7519ea39847378e43097a00f41d480930cca17ac28e8f751cc233d401e8e75097a0ea432e8623077e) (ReplayFast.packedGroup 6 0xaea103c573061e081a0d7c1730659049e09389ab035d0f76206841311610f561a7896e87a70d644fb43cfa06200b2149c29308810f066b990b91a590ec607089470822257a1d7c96908e623c21cec18f04250e5e20983ba819f1304067437f806614ec45f437b882611d2109c37f11e502ee45f884700660d9429d837b000a42c4109846d1511019e05d89af00ce19021bdc93d06f62a4c545884721610e5607880d487070f442da85bf15890dfe4e789bd20aa2722071c0df01c50d1e85c82cf1d9d081e10390b90c323ad47048ff31971025e0358097051106c67ac81b0856b0ad485c82bc85db0d1c05d8a2705da29ea1bac40d10cd0dae7eb8a670a962ac2144c2891ff90d5e1ac830c86a3337485c8d0a865b3e3401642bd9b9639fc15e8eb6865740542cd8531206d0ca675990b91ba10c5e21282fc861f0c5c26184bf1da5033e04880ce861b376485c8eb6861705cc01640999d723a1475a80991bad0c0e78284aa80fb01f41aa834714fd0bd664d80f719c90bb627e867e85c70fb41ff83f284fb09f422a412d825a117a15ac2b5059e42e474442cd9a5e0b446fa42bb862e1752154ca4d007b00f4856408f85520aec04742a9859a0aa2049d07f0166024c713414d8746197433286670bd60b8c66f8ce319ca053466a42e3a0fe02cc0498d9285770aec85c8e7e85530ad485c8d52853727241a789a4852706b403242898bc2400213ec4d91be60ad474840718b5221b420889b480d701c40354279924a253c4b1893105ca255a038c0711bde0b44696426b806617441ac85a884cb2bc45e780f51645098671d8cb301ea340212fc53b0d1a27da12dccb901ea342a127c041006e322a108c21101f603f463f422399e2394c07b8ca6842716d42bb81288407222444190b510b907fe473892d166a252a0f9c88310ba222416f887883df21ec44189d3111107562a4821282932b440a4886483a7073c21f419183a6064449e41d386220c3454941c3837e41420c8c30f12c1062e2ce84e2830f07ac0f08842830b11c455b417f88d6084a0bdc47305c505b6061805082c704ec25a410b9b7e42e474a41039dc2040c0858e5a82b331f40c88e42829f0a3417d414395c6180a09cc28d05ed04be1678e988257133c17340818102241c18288f681030c44040411383aa36fa085c2c91b3d040e7708e3a81ab123c06a4101859a0adc6db40f9869a0d6454240d181a2104c44488451fb2217206dc9c710e2104c4e540d1941a104c443409b82da036c15d82d31c450036829800c81172a642368a8e80fb29b41a78a9480e30b3c46f406b82723742002c005127901a67168ec91c1e026c7634033806601a446a8411154501a620684131181019e27e84fb130d01961948070808b15e46eb4017876628c2002c84d081e24e2001c3c7000602fc002831b0006011403b808b00d20194033801700d6105403e822b065501f61328281065501ae00b8003008a022c033800506360194034806b00ee09c41c5822b0b2e101c1954017878a000c02280050636019c32a808b00ca01a403580ab00ee005c1c4838b045607642cb840701f2074c58f8b15074a032c08085ed0d2a2604247401780060114045831b0caa0274135801706b62c7c58a84a50826053a033c06700060114045806900ca23a4134828080cf0f1421b80050636000c022808b00d238f472484bd1bf201ac71f8e43018a027469f8f670cba172406883e31c81005e0818e3c800b000c05f8003000a0efc00c80450116005c03380c5013a01a413483eb051a1d5c4aa836b053a102427185970b3e28d2033c271000500d61548ef900f9005e18f8066800b000c05f83710006011400c8519002e022c21280690216001417a84210b2a168c1c5835b00f900167ba800480672364560840f154d00be6a08e5b057e38c2002c0050006011404580c5013a01a4035801907d209a41f1844709fe0a3416682cf0eae25546a740058216000c022808b00ca006428c8425002e0dc4132838306c20d6c1358385000a00cc01a83c500d20194140806b0226019403587570b46101c0038d49005e369a089c2a9025612c431d85088217000c022808b00d201ac00c8519084a005c16c831f086e1a7c17a84211c9238f46fc8e3f0552167425e81030216027469f837f1ecd042e001903704c2163a081c26b0b1d03e60038e5280cf000c022808b00d2019c1a882fa81db07fc178807881d71cd422d4095812a240a074c1190881036e48a8d9881ab240c5058a0f12f2281c2d981db0521025604a88dc816b0d840d5409591f22cd4484408f9a4e42e46b44003878a000a040c30313c500ee05a853e806b0db41c1835b02c5007e0408d20803712a417c400d89560d8a005cd9f21723932004c15d1409000e09783bf006a002c00f8f7500060bfc00480e90a3e3c8408580db0d0e03541ee859307c2113c197801b078e003401d401b8caa1772004c3c7025e0efc0018f750016005c28c8019006a0bfc00f801b07c20254042903307ba113c0068ddb058e35ca001c009078e00d400f83e11e4203a47ba800b000600ee7668ddb1a223b2c25f8b4916b6063c715817f1d65000e1f08f2101d23dd485c8ded19c237ac25e803d075219942f580032142063c6ca817f1ba100261e3812f077e3dd401a800b003e01dc004803b1d9a)))) (q (q (ReplayFast.packedGroup 6 0x2740f8806c80470914106800f062a10ec09982ff00463ed41558a3321160f2421e840b0736058c13e439b87a209f4475839b05da078c30b815f0bf218e48208a1d04f629821cdc3bb039641542f2835184f6286a011c43d004503e607c89cf069e26a219dc18505370d44005825b01ea42e464b418585360d3463340a387ce0cec66090b91935008e1228273001e0c5421d802705fe117c011827d01460f24144840f1eba036c7c580f911d60e6c10888d6814704cc20583df0866028c0b1c8eb0056271c0aec185158500ae1c1815d14ba00aa011c00f087609cc12282ff062a117c106813308d20f242078f5d1f16058c011827d072e1084108839a80470bcc15a830307fe008c82a850f082e36b2234c245041a09cc099802708160f7c21980a302c5117e01384c903e204ec09e801301ba117610b802c82c7116413e88eb08b6108415a839b02c60d4222dd0551752297c64a8996814705bc23182190145116617981cb0605115e145869283ef03d468b8d111a3212ec0fb4455942a28344f682df12f9055646e897902aa25d2228c9511f3a249a227c43f199a15d46694435886a25e221fc009121110d64ba905511b910be50a8a0d08e625f2210c421031a0a6a210c41105360d6453c441d8a8e4154429893688230d3c1a68212881f0c5423443ff9b76375c15c8df486ef21fc4448887108a0ddc44140098012283a1face19217236321b7cca101ea33aa19dc0f5062f339468d8bd71a25032615f84f30982380c74280c919590bc617883331ada0ae46ac430391aa228431288aa85e7212442c884b0c4a216a178c33305a20afc741419f9392271c14d819e85db235443681b511410b8e7398d1501ea330a0dbc63d0d0606dc82e828b113d0b86108805a84ff16ec13f8200804721bc46688c5004622b215bc5b90a250abe44a88cb1142230c46888ab11a6159c2dc84fd201d05260a48a5a84ff25644778023126508064a890231221072e2f2889f083e21820dbc84910a2292480141ab8bfa1a0c0af905d207d06764a989351ed624a20a4d0231435027e4248f9d10a1022e2dd855680fb32a485c8c92804312040a4401383523d2c051400f82120c7c03e83c9001e004c01084db0a120ffc2cf85a304d2098c1008245033a0fb42048439055d01f618f800f0042098c122841509b9004e007802104c609fc207400f8042098c00783c90b8a004c03e9099081e0804270908b05b60c8203ec013001e0f24010826904c6099c1f684390876103c0ce80648027003c1e4802104c6004c0d5900680273d74207400f863e102c010826304ce080417f8245041a000418c81ab0b8a0bcc178821d0436004c1f284150812159416d809f00f6028c099800f08fe07641f3800b05da01f451282e10115058e07a8c96829b04f40b1402180420314010826f081e08340008021017e030c05c83e904e2009c137814d079201cc27086dd033a00b42048f9b0b8a049c0db8065072602c400541b785fe04cc23f800a8097012c64180f302420cea0d5ca6f063100867b48020833728bc4878899175228620a6c06f0791051e85c8e5c822b17046d640ed809e3eac206405b80b609ca059c22d1de102360468d5705a23a32046c2b7057235fa02fc4b1090d016e111836e8063335c85c8cf28043008421c843d0b8a016c13683d50356049c126839306320b6418f8411045a02c41c08ef71c2e0244018405b8042150429285c5086210f421c827300a2003402d81cb072610e41548175082a40c417183c880b71504291895500320d8c79c81c706320bf408a831e804302cc02d826d00be120c0d58ee71dca04cc2198f23009e3eac09d84830306006417f831908fe0b6414682fd00620c0c046802d02e60084033c3b907e5017e059805b00be164417f8319063e08241168067145e243c44c847f11660c8c09b8547028e03b416b858b0a7603f45bd40ed90e606dc432406780320a3416c859104da03b42658127177a04ac14e8be7081211041f283c9076609ac67a8d490312019a095cb19062d03b6136841c80bf00647d5805f0631028672c8ca71c9a04ac6fd405f851a0fd202dc2730166006418c85c5063e0dc414682451cfa087410d84090842120c02d805100f614042848f8d05b9016e0c1831f043639f41b8801905fe04cc219813b027a066c076847f005a038c1f3808d01423d740a68ca91b4238cc72e8e5f1cc615cc02d805e829b00fc85c814c8843102473e831f06c6045416d8051086614d2059c41101650aa618c831f042a035a059c319063e085412240318062327c63c82a9195100c60598e671bfa38646798b330062179c83f40b3806e0e8c32e86650c4617ac0598ce9166633e220ece5b1dee39646538e4d1bf60c9c2ec8b3287eb2fdc79e811f05f90dbe77b8e59194e385c7268091097a153a132c95507e909361b78001022e2f3c132824c87eb0fd418c4131850207240e7813088230c7c18c8209045a035e22e80d6881f091418f411586c60c6473e821b043a10241e68f9b02290cde0e3833705f9103614184870502168c2cf83070246173a1f8c10900310f9e6d490b91cc9035e2438281039e035c18343d59e6e15021b7c36d06de049a196c35907a90b3e16790b91da50c3e50a835912f9026604c8ec0840f0d441038dd71b12372c64b8b330bb2) (q (ReplayFast.packedGroup 6 0x326050802f03ba0f440648903024b04dc50080f1216103262098c9512ce04dc06440cb992a232420f885a814321744bd841312f10126011804900bf120c8024049801e0c54004840b07920eac01182ff00be0fb40248c75070203f4086808d01ce11bc64a803307ae233a024c0db019601244cc89b901422722024c3d1082601242d483d7072d032e430887310d202862a482291f39017e004840b001e0f2418a83ab05fe11ac1f0847d00ce098c116805f00f202341708359014204dc0658ac308262b12065c1dd1456032430b8a651572290c0d5836902d6032c30740c98826415455940a192c6104c4b3408d821a0f4407381e1192a1264453845710b501e651580db07a200dc02488ed133227244e2898d137e078c1b48549051613f40b24049882607ac24c88ef08ae266a01bc3d101ce2184439884310de21ac42f81e706d2152427e8560805f080c422400980460bfc01b9005005e00244be8a0d142a42d4483400985fe008c01b802f200a002429b843106ee01241ea905304c60e5405181eb09a601e2024c3d1012a012463a8381026e03d421f832d199901264ba814b12f1002617f800f004600dc017900508820ddc20d83d102aa0e040468fb500922a1c09b8fd9001102361c08c7501ea1b6404a82f1026e113a017c023006e4014013800f06da0bfc18a812504c608b4104809f005e043407c80a105c210541ef808d0a6e25542a08f63086204c40ba816f0b5e0b8c0f18093138e2b0c1488ab68127078c24e802b0d2a04dc35789912046272a046c25b049e11040d680b305e22afc1d186650bd60ebc01581370192024c687402fa00a009c1e88459005e14dc4aa85411ec610c4098851701160c240c2849103c60b841ef816f05ce0e6414786211ca2395c70b81351ca9022e0f5833109a61a4c34a86c10d5e022c2a48148805f0f44220841b035a02cc0468415143e04fc18481850922185c017828f073227140ad8a7a827f0cc434986950d061b04357814d04022b2409f414da09209fa09fc6950d5e1a4c31e893704023dac4954125a00a009c1b68273048a0834149853712aa15047b184310a4a040420a83df143e13740b78393024a16bc08680a311d60a6c07c8fb5027e271c1ac8ac2827f0eec015827b073d04961e881251f6a0cfc0b3813f014623ac0f1814d146e058c81d90b10d8e04dc309899882c728e413d8aaa829b0eec2f2814b06a104fe07381cb030e134c428412588b2028c47581e306761794269845b026e265a080c3c102020ca2059c4870856025a04fc45307aa073204bc307050101060f881a2806f0f9421c83c90046025c035808d04c602cc01b804106ed025e1f2848308fa10e41e483ab07c211ac011800f05fe0c540338263045a017c04b8453052e00dc020809f021b235c42c409f87a2039c04f849680830b841688ecf1c2239dc662804103ed039e1768854813f1a4c34886950d0612b435d86af026e054c04f84512046246a01bcd7d1ae634e46468d351a9200dc0fb83f6812f023414b82a50a2e025c08680e706650436157818505c1039e1e483ab0556110c170869305a212b40c48d18812f35f46b98d391a6a35246bc84cf097a09dc087408d811a35ac75f82bf1d01017e02f82a680cf0f2412281fd081d008e21d802300ce009c18d828d08160fb41e48433087a001c1d98017012e0b6c62f409788160f241f68f23000e0ed421e827302660bfc84c90070a0e3e2c19a814d04fa115447584350b4e0e547ec837a80cf008c21d800f00ce3ed47e28f23012e039c250842f07cd039e09982ff07a210fc21a8c95072902661e8817b087d025e219905280cf008c18d8f2304e6092c21d800f00ce025c26481f10b2e004c10f814c812f169418d843d08660b64791813305fe0f4404c833505120f7c04b4099840e0cb421f409784fa23ac04b818519fa0af404c82bb17ae19746d88dcf021a374a04bd05500f305ec502406784e607a421e8067213242ec50b82a280cf027403383c9012e3e2c25883b680cf009c14683df08660ee40b782210af5008e21d8027001e0db40118fab009e039c0f881e91dca3b9c0d4807902e205cc033807481db2b0c5568ab714fa0b9453140e7887a008c027813f024a0484007826301e6114c7d58315087604cc17f80ed01ce0764036840b07da058c1eb81b7066703e417182e111ad06de20583c907560f4417381b7072e0b842098333082226220dbc2f3036e415434988c90ad621a20b1c40b117e00cc0b18c950b52108c209905501c101b60368a2303fe03e405082e311ae00ac4e38a7d0c2e056a171c953125224d44b482e512b507fe1e882e7093a0aac0ff8693082a1a0c1e482e105c60eac20888eb20ba179452542e78612061430b815f0bf217ec3218ff114c907fe1e8849d0d2a1abc15581ff20aa09fe2f2814883ff0f4424e86950d5e1a3c33988eb040207fc13f833301de180c2ae90230a7a14e4273810f06dd0aae0e582f281cf04fc092802501e60274013836d071e00742ca859301ce14d420a840907660f22036c027142e11941e583df07ae164c2b2838f098e076403680f919763acc1738ebc80db0f440368163830a0b84181406d87920eac24e86930d1e1b040db867305c20fe4208841d14e5008e007831506da09cc12280230b3640547da8daf0672) (ReplayFast.packedGroup 6 0x602071c0e3080d01f61e2808900ee0bfc03e809281af035c230830c81af0b3c16640c9877e001a04bc0870aa2095c04b40bf805a038c1c640b782a222e2009c0c5002502ae2a0852506321714190409da02a03cc0f883a6804f141c013809c813f0c640798efe813b167c28182730296100c216817701c5024e0018e610472171a044c089000501f644c890f145e22cc2dd867880eb03941a788e30bca2652028c35307a501264ed8a13051e222201cc8990a760b5c1564037890e3e6c04b40099ae60b4c7674007800e02fc00380c5000e09c4013800907d602e406183e3006e3d947ac84ef0636109482780f301d100de0038009006e0f8c06180b907d20fac138802704d209bc27282ff062a08d42768409077a00e401380ab0b5a00fc08b804900a20a4c29b8057088e0f9c1cb818480af02c407f8401117e00cc2ac86c50d2e015c24f8279026e0b9a02bc413077604a2028c133013a10f407982dd04fa0ad4200839711d6067c45f8033030a185c0da8647174501260648328807f012c04f4039850206541414037800e0024138802704d2171418c831f06e208d427680b90186102414680d70256109417e829f061600d2003c109000d00be4228889110621744408ae3026e05ec2da835918a1001e01f800909ca0bfc003823b1f6e09b41e18037009200ba01bc4830169001e0048037007e0db47ac801300ea13bc2d884e505fe0f0c024834506b60e1402b856f08fa075c1eb800700710126028830f091e01240f5833101de150c5014075806e0bfc017401386c2004c1394037801208d401f831509ca0bfc1e18037068a099c1ad8361022e01f41b380750612185c0498445138e189c53e409383c6127c09b81b902be056c2fd8a7e80eb0e0c0f5849d0d2618f403a80b70126067205bc6930d82150c7eb855a80eb127434986c1050613e4288836b0ab6272c05b86b114cd00de00c800909da00fc18a8409046a0bfc139801300ea28ac03e81171f6a3c4408680370196039a08bc10d0606032c43988610c4a218a03ac03f001208d418a8273002600642768409077a0f0c27282ff06520d9c03a80c91f6a0b6c7888259016203f41f9840703920cfc4aa83470e8d03f621c843b00d5032607c818507a20cc40f580ef0d26150c4a8828b14b501d60338f1100ea23ac08681cb01cd019e03380c7829a234a03ec0c1006203dc03e40c181fa03ec63b90b91901004e26481f10906165c7728287002501d60468149108501461088222809303242098048807f002464e831f0012031c00c85c505fe08d411d84ed063201441338409051a030403a8363090600fc132843d095100fe1b18483007e12a456d8440807f0d8c08b8019027a04ec0cc803f05de06bc01a403f803200fa03ac2db066e0a741a14051877a0f0c139800b08120a34028843d00e90146028812b02cf31cc093412b853a04aa03ac00b006210ec08a8167027a04ec03a4167826610ec1f385750739059627f90b909bd031e18f80090032171427282ff046a13b4063826708120c641b880c1145e2264487847f016222cc099807b0a8e05fa060c28305020aa464781c9038203041b140b3816604c2063c00909da08ec11a83c30032171427282ff08120c641b880c708fe02c4099806100aa0192063c273200e095c12a80c709061b241f940c7824e0844194822701c222fc01980c702a30f7445b40759dce0fb47728075050900fe33582fd046e17c40e381bf02a200fc1d483cd0cca0d8c2f58183210e126a0b1c18d031e33420a5c0272132029c0e84117822e42e45b3414990e221b40ea8860828b294c4be406f8292411c4ae400f8b4e05e40f940098212003c00483f106c20d6c037814508160f24068c0070b4e0ecc068840906260e520a2c06f001e00241f8836106b6099c1a282ff02c60f242d3802f00723d341d9840906260e541c189810d221a5435d86af028a408c0a589da82c7003c004806f06c20d6c1a282ff082a00e601c8a0d024b00e41e8809512f22b8c0924039870600e408681eb093a1a4435d8145885e28542be89ec807302542d3802f15c61d0c34986910bfa1b0478b86bb05d225fc4ff80390d6e03d4301406f801e0024133826d048a0514205806e828b00241368245001e0c541b0835b04ce0d1417f814500df0f24037840e828b083420a8144829b21c446d8b35115d051606683d100ce053418481e3028a14ec24981b5026e42c452c40cd821a058c4b089c714c629f455081e30199058e1c181eb093a1a4c31e816302ca42d416f893482cb23c44ce89a905323fe20b1c969139e1ac4535414583c627245328aa314fe033609b8369028a12340668b94829b0cc434986910d2a17f431e86c11e2e1aec35782e901ca05242f286b7007229a452b80f509f60ada0a4c93720c624aa072c8f30bca267a033c2f3060617944308fd9114d00260848009001e09bc1f483e300ce0f2401382ff0636052400380b90186109414683e307d210141d983b5036203942044149818a02ac0178149120e28544be81971419052606283d10292052c481897903b604920a5c53b03d63254269897482930f44062890912fe04dc21f40c9942625ec64a8a10809321744438c951111008e42e8c15110d0026004802305fe012402f80a1814200bc0648a0d026b104c56290b512c9))) (q (q (ReplayFast.packedGroup 6 0xe240df81bd0b2a0824137801905f63ee410e83c90812077c7c68f5c806f025c104826304de01ec00280190b8a016c27683c7077a08c4204803f123e05640398091050200dc80c81168123247c04940739c7a33bc70a8ca51c96033c721403f807e024202dc5c5012e0824131826f00f6001400c805b077e3d3c039891f013a3f3c01b9019024e00a404fce991a0203ec14a409d923e0014014809398e60082039c03f0125016e04b820904c609bc03d80050032091c1e484e100b60a9c845405b800a091c1e484e1081201cc01f81df1eba00941ec8f8d01be02fc53881710162049c02d4097800a012a049c3710b020a3404882fb05ee0094278840903a600d4271859f165502461b88581051a04ac01284f1006a0bda03dc005081610541f283c507860f7c1f49005004e098c1048247041a01ec1c583890b5e16542c98597037a07041a08ee90032110420d86d900fe019c0478261019a04fc0c2408f962a09ec1d2407b8b8a00141e183c507ca4014013824704c60fa412683df08160064220811900520234204852f00f60cf4058812700ca39ea046c20d043a08640cd407f83a60be203ec1e7030d01e6258854d1b6901ae6e490b91d4d01a60328030809701a4025806b02ae349a035c2c5058634c2034c1130a3637241688d2480cb10dc01f891e807b38546778e4b1c7a00f4193405580aa2a5c16282c91ba1018e7ac85b1090d015654b812f1b85014e1468409096e13b410e83b309c501067578e9a807f01047f6859d0b460c82014c03f0051012e16382c1059235c2022c25708b9008601c80211d3d010e71d8e4b057238ba020cfeb042a095c131824105f6021c212403f807e353c1618e5a807f0b141658d408063181c44c402b9fd6090c10a8263213500a671d8e4b05a234fa013c3c50786092200ec1710151004e1fe8d82801707bc4bc897b03da25c2004c16306b900160028007047e000a002c00700060014004800707f6165c00580c9046625542a0843d003a02c477c801307de13d41d690b9074216f46c3401d92aa021c059809704ce0e3c0de81bf091100260038003000e001400480310112006406482390106021c058801d078a176c08a803f022a176c1f083eb02ca099c013837e803b0024002800b0162001c11c85970992167c2d180890032177402c8535078a024c08a84b706fd0026003800300163ed400285070a0a165c26480070112006406482ff047208cc0418087062a025c012840905ba10ac14b809d088211ac1f08009006622fc29d8115003a0d14133844d00d21b4c85c82d4803b035c186850f069e0d644d34009800e08cc04b80050a0a022400c84090856002c04383150106009416e809d08820f8406482390a2e0f1413a802901fa00241338ddf1bde37946f68d9509a212ec087400b800e000c003800b000a00ac01880890032032404383c5063209942a0842509e23be2005c0070006001c06480050056002c11c83c5010e020c2d18089003202c408a8367003a00fe220837f09e2140c25b853305b900760438089003a1544278837e806308cc342400b800e03241f28003010e020c119823907d60f840158005011202c41b3843b09060594133802704d6002a015c005000e022400c848b0a0e00c401585270a52000c1198097004a021c0448019078a10f40b480b304d20fca018c4390057001c0018233012e00940438083000a022400c848b05ba0a7c18c401d823e04ec04f4013828e368a004d0b900110016003808901920f1400182390466001400e83150056004c1348271018a02e41f18551080200fc50b829312aa040404780330ada13fc0188041038a0112020c185069e0d6423689a28063379c6c08de100a6365a009c007078a00740158003062a0db4002823304720224064807705fe0fb405a8013068a099c1c2835b05060e4c03f844100620f6c21485508063010c23d849500fa023428783bb0731004e0448019078a020c04383ed002609cc053855105263d8c24485ef028100ae00e8005000e000c043808307d600ac1b080408057032400383c507c210041f58003003a10e418a836d000a08cc11c80890056099c1c2835b02ca01fc242847b040a1254266850f217206841a5402b887211ac23e802b00d60dfc03c8357006500ae7da806b06fe035c019830d06b20d3c4d3850f022900760028007000608cc11c808900320324055831906e20a3427184090b8a01ec241808900320dc4190805505b60d8c03240138392101c0be4005800e000c1198239000a004c0038003000a0c54099823304720f1404480c900ee0bfc219805903ea10ec21e8111004a048400e826904e20f8c025840108c600ac45f80330a760ad408a80691bc636646f4805307fd007600c80e507da101c81983d7038200741a2826706b600ac046866b00620fd40fc8091046e42e40f28d8700c6368a046c07d11d6058404688d701da04d406d408d8c021b141e885fb0236143c5d0898314bd01f63b1807901f60232015c7b511d605842fe869300ce078c03e802b01d901f63a182e6803b0e3c11290ba800b04cc0038003010e08cc1e280890032032403b82ff06320dc414684e3087610242e2805506423bfc2af8569037e073c2128407050e007405c807d1dce22fc01980bb068a17ec1928161000903961f6832f0316) (ReplayFast.packedGroup 6 0x14005835b04da07cc0ac801907920344007836705921d1a005c40b001209b41388019001614dc2a08f6307be0f942d6801101aa027401180a28017008421b800906c6001413683df07ca01ac7c3807d001603c4011c46f02f62822010c00908160d6c04a8345082a00fc1888124802b222443c8845110e21ec29d856300b5004644480231105003e6628d1901ea39da004c015003200140078009087a00842a0852512aa1af4012806502160044093826918e500961c58389009608ac06e81bd037e15c4022855102d90086131826f0412012c032843d00961504293895504ea31cc098807f045e3a546808e2504c202ba008c273018a01fa004c009087a0052004c009002a150429289551ec6003c00285370032005c0138439200a004413480c301720f8c79b81df0b5a008404183c71e81008612484e500420f9c00e88eb062213aa010c09109ae015c08b401184e60fb401280a70b6e42642a8833f02da06f402781df071202c448f84ea801300544aa8541001e001400c826304de082400481df027200dc0528f8d045e08c47ae83df0791002621c8c731e6e008411e8011077e0f140048127123e012471d400987160e242cb81c1080e00240248381006a394a024c091013d002607c8185001200d41ac80328013002403a402198e601ec21c8c7300320e2c1c485af0b2e06f40df8571009e008412384e50786024c0488b15163e0e941c08515006a061472940218a6e08341188f5d0792102c033802104c203340458184801f005421e80030092028400280150a6e15044aa85250d7a05b400784370216017c093400f803219541c583890456165c0de808d028a0204252800f036602240854025804a05dc12e4049802a10f40508005002a15044aa852500f2020402488e909d50126001838903f60122050c015000a098c7ba826f1e460284025843707aa31cc0938e951c76357c68082611c4a1ab409b80ac81430054791826f1eea098c00280191ec6102429480791e6e01244748a5502ce38ea024c5370caa020405084a5012a05140d98137009234fa04ec97910ba25fc0bd80a2812f025c4534099a10608742994097812e41041758850812f231c17588a4811b16640468582811f1ed41f380fb062d0236215810480f7247c03d4089869a27ba042c08521720bd2042ccc101ee344a03fc3d5024d01f66e290b91d4501c6044810880db13ec0dd405b86aa112202ac14f03be0874204404f882a013c05f401d803a271c4e7846d1385014627682470432016a027c3b501c5012e1c5844b0711010e03e8378807f00fc22a8fb50941010607085ab126500de146807e806b16a403884130b520dd4038402f84a63d842098300802f0efc00b402d95ca0902015c13d027600b2014c31111d500760ae847308de2af2004c0090aa500560028029002a3c8c0018133003a0e2c1c48f450b2606f421d843302061e9c2328123005e0e5464180c10536015418783c3014623ac1888098803b10dc035800301e2040c35688b520aa14ec5024017877a092200ac029000a006400e838b07123d142ca85930b2e06f40df81c1087610cc232802b002a00d413782631e7a2fdc01282f90a6a10242768017000a0e2c2c98389037a0d040148f45087610cc23281d90266102c20a83c500da07fc10680cc806b10ec01387a700aa01ac020810b024601642ba8c8302b2235408d837b10e500ae1c481c10716165c7da85851dd2098c8174015805200147a2843308760e240e081bf037a0e2c2cb85930b2a16bc00c801504de3cf45fb802505f214d458f840909da008400bc3ed065e005c203402188160f147e5808e802b3d14219843b071207040de838b0b2e164c01381030f4e024409180f300b20d246418015077a101c197401d8052007401b802b04c6013c010840d1e9e08c410c82a6804300a400e8037005600140108029003a00dc015826304de17140998005003200d41958043145e243c01c889914320c8c069402b8b8a001408187a700aa048c035803906fe0dcc0158507023900de00e85c50052001400c891f00ca00c4081826f006a3cf45fb811f083100d61468005094e00dc01a840908760874773814e803b171401480050032102c20a83e5078a0f0c1ef83e9004e091c131804f009601440158219042e102400e8f3d054201ee08b812704c10076772832b003a3ba401685a30b3e173a028c04f04c60014028802197ee00840214051841a001400c81831dca00f400e808d0336077c204404b923e0194146821d00fe1424105403f920e27f45088143141900de20c81c7038500d61b88123053a00d409e843b079d00a601b8003000a00fc1c583891e8a164c2cb81bd0382012c13782631dd20d0401484a1009214ec0428e9f196e34241ac834f01ea218a01fc0370006001421b804b04de098c01f807311d2358c0318f4d01420dfc0c18eb11d4e0944684403f800a00dc21b840b07ca0f7c8028029088222d420d81191cf601440aa4037800a01ec04b826f04c600dc1c583891e8a16542c98597037a06fc0e083411dd200fc1e3823105f600a4048809382b2045a01fc097000a00dc1c5859704c60e240e08ee904de01ec01f805b077e101c01480911ac600cc1bf8e9f1d623424753835904a102461d28b15051e2c7a02dc1a7048d00fe002838b04c6)) (q (ReplayFast.packedGroup 5 0x336a00acf630a6e0d841ad8015117e00cc01a801306220ec405e8040802b3d3410680010a4602c40308387080e07240e782f900b9004e45f8033006a325408383b1217204dc6b0401180160014003800904da255426b843d07820b1c1588db6801f0064034400b801209b40018005005a005c003827104ce0064005843b001e004c7a684f107da0f5c0088015005e064445d80310436104c1f3802b0775005603580390b19004e007800904da001400c801106fe01ac034811480230014003800904da006426b80d906ce019401c400f801600241368003000a10ec0998017000e09c4133834500320d841ad831d00223d3402683d7001e004c00a831101b6007453b81db07ce064c05880911e2e101c02986910382077c1c880470b5e021424c88d2802b0c7400c88eb07ce024402981df008e0214421885510b60b7c4254013801209b41388003000e0014005836106b610ec0088017009a0c7400783d7026601ac009810d003a02141e3808e802700241368003000a00b4106800704e20d1400c853b002601dc04383c7002a109402a401580de05842fc8639012e4104047839714c9004e0ac821301962352008c00904da0014005836106b6001c138800f006a0dfc45f803300d60c4402082df0761003e26b836701b20b2400782b300b236da007c2c9001e1d1c063400f86220b2429d874710b5002e004826d000a099c005800f1e9a00ec018803900d5003e005800904da0014003801909aa00ec1bf806900d5002e004826d000600140168017000e09c4133835b0016013400784d50076026c10290b906960df4526400b80120d6c1b0826d00060014016800704e20064008844107da1b64096800b043a102477684d506fe22fc03580290025002e004826d0006001c002836106b609c400883ed08820064005842707b610a4204855100a10046004826d000e00141b0846b09aa00d41bf88bf0066054c03586d506221a5c02183b0801713541bf88bf00d62c540058b1e801f0f8404c844080170c14188892111c2248c475892b00da2472003c003001209b41e28007004d000e001800904ce00141e385b11eb2018c1e1827104ce002c47484370a8201ca005c01906c20d6c0f98159010203ac0a7400380060024005835f06c200141388437002a0564002800900160d841af8271068a102c1f2800f0a822554291843d003612ba007c00900160d84205800504da10dc0c1827104ce0d14035803d01e2097c45a400b801600140048271001e10dc0ac885d108a221c43d820f10fd003e0058005001209c4133835b001e07cc2a08f6312aa056429182a71b6a0202007c00904e2) (ReplayFast.packedGroup 2 0x38800100160014004826d12aa163421e84f52172007a000c00b00121504293852512aa00440028007000609c4133826d002e00b421c843d041a0fb40008015001e00342e2839301623d3445f80330c66004c0d281d906ca02dc23380fb2172))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25812 : (runProg 6 (evenMask 217) (s25812,get4 s25812 0) p25812).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1.H4 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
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
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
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
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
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
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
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
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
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
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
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
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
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
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2468 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2470 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
  have Z2517 := (m.upC 48 0 [50, 16] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2520 := (m.upC 48 0 [52, 16] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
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
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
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
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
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
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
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
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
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
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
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
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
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
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4117 := (m.poolC true [11, 61] [16] 0 0 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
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
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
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
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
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
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [30, 46] 0 1 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5914 := (m.poolC false [33] [30, 46] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [30, 46] 0 1 (by decide))
  have Z5930 := (m.poolC false [40] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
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
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6205 := (m.poolC false [17, 39] [30] 0 0 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6360 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6376 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 39] [30] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  intro h20 h26 h86 h88 h90 h100 h102 h106 h108 h118
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u98 := (R u106 (R u102 (R u100 Z1749 100) 102) 106)
  have u36 := (R u100 Z1818 100)
  have u38 := (R u102 Z1924 102)
  have u42 := (R u106 Z2136 106)
  have u44 := (R u108 Z2242 108)
  have u107 := (R u108 (R u106 (R u100 Z2270 100) 106) 108)
  have u112 := (R u108 (R u106 (R u100 Z2279 100) 106) 108)
  have u124 := (R u108 (R u106 (R u100 Z2282 100) 106) 108)
  have u76 := (R u108 (R u106 (R u100 Z2283 100) 106) 108)
  have u49 := Z2507
  have u113 := Z2508
  have u54 := (R u118 Z2753 118)
  have u117 := (R u118 (R u102 (R u86 Z2789 86) 102) 118)
  have u120 := (R u118 (R u102 (R u86 Z2795 86) 102) 118)
  have u114 := (R u118 (R u102 (R u86 Z2798 86) 102) 118)
  have u126 := (R u118 (R u102 (R u86 Z2799 86) 102) 118)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s25812 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4630,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u113 (R u65 Z856 65) 113),(R (R (R Z5299 u20 20) u107 107) u112 112),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z2024,(R Z6454 u98 98),Z2024,Z2024⟩,⟨Z3437,(R Z7319 u88 88),Z3437,Z3437⟩⟩,⟨⟨(R u100 Z174 100),(R Z4779 u20 20),(R u100 Z174 100),(R u100 Z174 100)⟩,⟨(R Z1176 u88 88),(R (R Z5705 u120 120) u124 124),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R u102 Z2383 102),(R Z6721 u98 98),(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨Z3716,Z7581,Z3716,Z3716⟩⟩,⟨⟨Z374,(R (R Z4932 u20 20) u76 76),Z374,Z374⟩,⟨(R u26 Z1395 26),Z6002,(R u26 Z1395 26),(R u26 Z1395 26)⟩,⟨(R u63 Z2826 63),Z6971,(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z4018⟩,⟨⟨Z669,Z5089,Z669,Z669⟩,⟨Z1631,Z6204,Z1631,Z1631⟩,⟨(R Z3203 u54 54),Z7167,(R Z3203 u54 54),(R Z3203 u54 54)⟩,(R (R Z4232 u20 20) u107 107)⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4696 u112 112),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z961,(R Z5441 u124 124),Z961,Z961⟩,⟨(R Z2105 u42 42),Z6508,(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨Z3496,Z7416,Z3496,Z3496⟩⟩,⟨⟨(R u65 Z233 65),(R Z4834 u112 112),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1280,(R (R Z5833 u112 112) u124 124),Z1280,Z1280⟩,⟨(R u49 Z2510 49),Z6789,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3774,(R Z7645 u98 98),Z3774,Z3774⟩⟩,⟨⟨(R u65 Z437 65),(R Z4983 u76 76),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1447,Z6056,Z1447,Z1447⟩,⟨(R u49 Z2932 49),(R Z7039 u88 88),(R u49 Z2932 49),(R u49 Z2932 49)⟩,(R Z4062 u76 76)⟩,⟨⟨Z716,Z5127,Z716,Z716⟩,⟨(R (R (R Z1733 u36 36) u38 38) u42 42),(R Z6256 u98 98),(R (R (R Z1733 u36 36) u38 38) u42 42),(R (R (R Z1733 u36 36) u38 38) u42 42)⟩,⟨(R u127 Z3255 127),(R (R Z7205 u88 88) u98 98),(R u127 Z3255 127),(R u127 Z3255 127)⟩,(R Z4354 u112 112)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4732 u124 124) u126 126),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1017 u88 88),(R (R Z5504 u112 112) u124 124),(R Z1017 u88 88),(R Z1017 u88 88)⟩,⟨(R u106 (R Z2187 u98 98) 106),(R Z6560 u98 98),(R u106 (R Z2187 u98 98) 106),(R u106 (R Z2187 u98 98) 106)⟩,⟨Z3579,(R Z7504 u88 88),Z3579,Z3579⟩⟩,⟨⟨(R u102 Z291 102),(R Z4882 u126 126),(R u102 Z291 102),(R u102 Z291 102)⟩,⟨(R u26 Z1299 26),(R (R (R Z5870 u112 112) u120 120) u126 126),(R u26 Z1299 26),(R u26 Z1299 26)⟩,⟨(R u49 Z2549 49),(R Z6844 u98 98),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3860,Z7720,Z3860,Z3860⟩⟩,⟨⟨Z512,(R (R Z5010 u76 76) u124 124),Z512,Z512⟩,⟨Z1497,Z6112,Z1497,Z1497⟩,⟨(R (R (R (R Z3013 u90 90) u114 114) u124 124) u126 126),(R Z7084 u88 88),(R (R (R (R Z3013 u90 90) u114 114) u124 124) u126 126),(R (R (R (R Z3013 u90 90) u114 114) u124 124) u126 126)⟩,(R (R Z4116 u76 76) u124 124)⟩,⟨⟨(R u79 Z744 79),(R Z5184 u120 120),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u100 Z1854 100),Z6320,(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R u63 Z3273 63),(R Z7228 u98 98),(R u63 Z3273 63),(R u63 Z3273 63)⟩,(R Z4456 u112 112)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4755,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u86 Z1108 86),(R (R Z5647 u112 112) u120 120),(R u86 Z1108 86),(R u86 Z1108 86)⟩,⟨Z2342,Z6640,Z2342,Z2342⟩,⟨Z3637,(R (R Z7524 u88 88) u98 98),Z3637,Z3637⟩⟩,⟨⟨(R u79 Z343 79),(R Z4908 u76 76),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1357,Z5964,Z1357,Z1357⟩,⟨(R u113 Z2636 113),Z6910,(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3885⟩,⟨⟨(R Z589 u44 44),(R (R (R Z5052 u76 76) u112 112) u124 124),(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R u86 Z1540 86),Z6172,(R u86 Z1540 86),(R u86 Z1540 86)⟩,⟨(R u63 Z3127 63),(R Z7108 u98 98),(R u63 Z3127 63),(R u63 Z3127 63)⟩,(R Z4168 u107 107)⟩,⟨⟨(R u15 Z762 15),(R (R Z5244 u20 20) u120 120),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u118 (R u102 Z1958 102) 118),(R Z6390 u88 88),(R u118 (R u102 Z1958 102) 118),(R u118 (R u102 Z1958 102) 118)⟩,⟨Z3359,Z7261,Z3359,Z3359⟩,(R Z4506 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),(R Z4640 u120 120),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u86 Z902 86),(R (R Z5306 u20 20) u126 126),(R u86 Z902 86),(R u86 Z902 86)⟩,⟨Z2029,Z6464,Z2029,Z2029⟩,⟨Z3454,(R Z7343 u98 98),Z3454,Z3454⟩⟩,⟨⟨(R u100 Z186 100),(R (R Z4783 u20 20) u126 126),(R u100 Z186 100),(R u100 Z186 100)⟩,⟨Z1181,(R Z5738 u107 107),Z1181,Z1181⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6735,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3733,(R Z7596 u98 98),Z3733,Z3733⟩⟩,⟨⟨(R Z402 u88 88),(R (R (R Z4936 u20 20) u76 76) u126 126),(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1401,Z6020,Z1401,Z1401⟩,⟨(R (R Z2855 u117 117) u120 120),Z6981,(R (R Z2855 u117 117) u120 120),(R (R Z2855 u117 117) u120 120)⟩,Z4032⟩,⟨⟨Z688,(R Z5096 u107 107),Z688,Z688⟩,⟨(R Z1653 u88 88),Z6212,(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R u63 Z3237 63),Z7177,(R u63 Z3237 63),(R u63 Z3237 63)⟩,(R (R Z4240 u20 20) u112 112)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4708 u126 126),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z967,(R Z5452 u124 124),Z967,Z967⟩,⟨(R u106 Z2116 106),Z6524,(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨Z3506,Z7443,Z3506,Z3506⟩⟩,⟨⟨Z244,Z4838,Z244,Z244⟩,⟨(R Z1286 u90 90),(R (R Z5853 u107 107) u112 112),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R u49 Z2517 49),(R (R Z6796 u88 88) u98 98),(R u49 Z2517 49),(R u49 Z2517 49)⟩,⟨Z3808,Z7670,Z3808,Z3808⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4989 u76 76) u124 124),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1467,(R Z6064 u98 98),Z1467,Z1467⟩,⟨(R u113 Z2947 113),(R Z7043 u98 98),(R u113 Z2947 113),(R u113 Z2947 113)⟩,(R Z4076 u76 76)⟩,⟨⟨Z721,(R Z5136 u124 124),Z721,Z721⟩,⟨(R (R Z1737 u38 38) u42 42),Z6272,(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨(R u127 Z3261 127),(R Z7211 u88 88),(R u127 Z3261 127),(R u127 Z3261 127)⟩,(R Z4362 u124 124)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4738 u76 76),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1022 u88 88),(R (R Z5508 u124 124) u126 126),(R Z1022 u88 88),(R Z1022 u88 88)⟩,⟨(R Z2210 u44 44),Z6572,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3595,(R Z7509 u88 88),Z3595,Z3595⟩⟩,⟨⟨(R u15 Z302 15),(R (R Z4893 u107 107) u126 126),(R u15 Z302 15),(R u15 Z302 15)⟩,⟨(R u26 Z1303 26),Z5882,(R u26 Z1303 26),(R u26 Z1303 26)⟩,⟨(R u49 Z2595 49),Z6884,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3866,(R Z7747 u98 98),Z3866,Z3866⟩⟩,⟨⟨(R u15 Z524 15),(R (R Z5034 u76 76) u124 124),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1503,Z6122,Z1503,Z1503⟩,⟨(R u63 Z3025 63),(R Z7088 u88 88),(R u63 Z3025 63),(R u63 Z3025 63)⟩,(R (R Z4120 u76 76) u126 126)⟩,⟨⟨(R u79 Z748 79),(R (R Z5189 u112 112) u126 126),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u100 (R Z1867 u98 98) 100),(R Z6352 u88 88),(R u100 (R Z1867 u98 98) 100),(R u100 (R Z1867 u98 98) 100)⟩,⟨Z3318,Z7237,Z3318,Z3318⟩,(R Z4464 u124 124)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4762 u107 107),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u118 (R u86 Z1112 86) 118),(R (R Z5651 u120 120) u126 126),(R u118 (R u86 Z1112 86) 118),(R u118 (R u86 Z1112 86) 118)⟩,⟨Z2347,Z6660,Z2347,Z2347⟩,⟨Z3644,(R (R Z7530 u88 88) u98 98),Z3644,Z3644⟩⟩,⟨⟨Z353,(R (R Z4915 u76 76) u107 107),Z353,Z353⟩,⟨Z1364,(R Z5976 u88 88),Z1364,Z1364⟩,⟨(R (R Z2670 u20 20) u36 36),(R Z6918 u88 88),(R (R Z2670 u20 20) u36 36),(R (R Z2670 u20 20) u36 36)⟩,Z3978⟩,⟨⟨(R u15 Z621 15),(R (R (R Z5056 u76 76) u124 124) u126 126),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z6180 u88 88),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u127 Z3162 127),(R Z7118 u98 98),(R u127 Z3162 127),(R u127 Z3162 127)⟩,(R Z4178 u120 120)⟩,⟨⟨(R u15 Z766 15),(R (R Z5254 u20 20) u112 112),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u118 (R u102 Z1966 102) 118),Z6404,(R u118 (R u102 Z1966 102) 118),(R u118 (R u102 Z1966 102) 118)⟩,⟨Z3378,Z7271,Z3378,Z3378⟩,Z4522⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4648 u126 126),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z941 u20 20),(R (R (R Z5310 u20 20) u120 120) u124 124),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z2040,Z6482,Z2040,Z2040⟩,⟨Z3462,Z7382,Z3462,Z3462⟩⟩,⟨⟨(R u1 Z200 1),(R Z4807 u107 107),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1202,(R (R Z5747 u112 112) u120 120),Z1202,Z1202⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6747,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3759,Z7629,Z3759,Z3759⟩⟩,⟨⟨Z406,(R (R Z4960 u76 76) u107 107),Z406,Z406⟩,⟨(R u26 Z1410 26),Z6034,(R u26 Z1410 26),(R u26 Z1410 26)⟩,⟨(R Z2880 u54 54),(R Z6994 u98 98),(R Z2880 u54 54),(R Z2880 u54 54)⟩,(R Z4040 u120 120)⟩,⟨⟨Z692,(R Z5100 u124 124),Z692,Z692⟩,⟨(R Z1657 u88 88),Z6230,(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u63 Z3247 63),Z7191,(R u63 Z3247 63),(R u63 Z3247 63)⟩,(R (R Z4248 u20 20) u124 124)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4716 u112 112) u124 124),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1000,(R Z5461 u120 120),Z1000,Z1000⟩,⟨(R u108 (R u106 Z2165 106) 108),(R Z6538 u98 98),(R u108 (R u106 Z2165 106) 108),(R u108 (R u106 Z2165 106) 108)⟩,⟨Z3536,(R Z7490 u88 88),Z3536,Z3536⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),Z4851,(R (R Z271 u22 22) u38 38),(R (R Z271 u22 22) u38 38)⟩,⟨(R u26 Z1291 26),(R (R (R Z5860 u107 107) u120 120) u124 124),(R u26 Z1291 26),(R u26 Z1291 26)⟩,⟨(R u113 Z2531 113),Z6817,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3830,Z7686,Z3830,Z3830⟩⟩,⟨⟨Z455,(R (R Z4998 u76 76) u112 112),Z455,Z455⟩,⟨Z1471,Z6088,Z1471,Z1471⟩,⟨(R u113 Z2956 113),Z7052,(R u113 Z2956 113),(R u113 Z2956 113)⟩,(R Z4092 u76 76)⟩,⟨⟨(R u15 Z727 15),(R Z5147 u126 126),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R Z1789 u36 36),Z6300,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u63 Z3265 63),Z7216,(R u63 Z3265 63),(R u63 Z3265 63)⟩,Z4424⟩⟩,⟨⟨⟨(R Z87 u98 98),(R (R Z4745 u76 76) u107 107),(R Z87 u98 98),(R Z87 u98 98)⟩,⟨(R Z1046 u22 22),(R Z5604 u112 112),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2300,Z6590,Z2300,Z2300⟩,⟨Z3615,(R Z7514 u88 88),Z3615,Z3615⟩⟩,⟨⟨(R u15 Z318 15),(R (R Z4898 u112 112) u120 120),(R u15 Z318 15),(R u15 Z318 15)⟩,⟨(R u26 Z1307 26),Z5918,(R u26 Z1307 26),(R u26 Z1307 26)⟩,⟨(R u49 Z2610 49),Z6894,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3875,(R Z7765 u98 98),Z3875,Z3875⟩⟩,⟨⟨(R u79 Z555 79),(R (R (R Z5044 u76 76) u107 107) u120 120),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1510,(R Z6132 u98 98),Z1510,Z1510⟩,⟨Z3073,Z7096,Z3073,Z3073⟩,Z4132⟩,⟨⟨(R u79 Z753 79),(R Z5209 u20 20),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R Z1893 u38 38),(R Z6360 u88 88),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨Z3324,Z7241,Z3324,Z3324⟩,Z4472⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4766 u124 124),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u118 (R u86 Z1122 86) 118),(R Z5662 u126 126),(R u118 (R u86 Z1122 86) 118),(R u118 (R u86 Z1122 86) 118)⟩,⟨Z2358,Z6700,Z2358,Z2358⟩,⟨Z3668,(R Z7545 u88 88),Z3668,Z3668⟩⟩,⟨⟨Z359,(R (R Z4919 u76 76) u124 124),Z359,Z359⟩,⟨Z1375,Z5986,Z1375,Z1375⟩,⟨(R u49 Z2712 49),(R Z6948 u88 88),(R u49 Z2712 49),(R u49 Z2712 49)⟩,Z3990⟩,⟨⟨(R u79 Z646 79),(R Z5062 u20 20),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z6188,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z3183,Z7127,Z3183,Z3183⟩,(R Z4186 u126 126)⟩,⟨⟨(R u79 Z787 79),(R (R Z5264 u20 20) u112 112),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1978,Z6416,Z1978,Z1978⟩,⟨Z3399,Z7287,Z3399,Z3399⟩,(R Z4538 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4682 u107 107) u120 120),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z950,Z5432,Z950,Z950⟩,⟨(R u102 (R u100 Z2069 100) 102),(R Z6494 u98 98),(R u102 (R u100 Z2069 100) 102),(R u102 (R u100 Z2069 100) 102)⟩,⟨Z3488,(R (R Z7401 u88 88) u98 98),Z3488,Z3488⟩⟩,⟨⟨(R u1 Z212 1),(R Z4811 u124 124),(R u1 Z212 1),(R u1 Z212 1)⟩,⟨(R u26 Z1236 26),(R (R Z5751 u120 120) u126 126),(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨(R Z2477 u44 44),Z6757,(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨Z3763,Z7636,Z3763,Z3763⟩⟩,⟨⟨(R u1 Z423 1),(R (R Z4964 u76 76) u124 124),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨(R (R (R Z1443 u76 76) u90 90) u124 124),(R Z6046 u88 88),(R (R (R Z1443 u76 76) u90 90) u124 124),(R (R (R Z1443 u76 76) u90 90) u124 124)⟩,⟨(R u49 Z2920 49),Z7021,(R u49 Z2920 49),(R u49 Z2920 49)⟩,(R Z4048 u126 126)⟩,⟨⟨Z703,(R Z5123 u112 112),Z703,Z703⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6244,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u127 Z3251 127),Z7201,(R u127 Z3251 127),(R u127 Z3251 127)⟩,Z4322⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4724 u120 120) u124 124),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1010,(R (R Z5495 u107 107) u112 112),Z1010,Z1010⟩,⟨(R u108 (R u106 Z2174 106) 108),(R Z6546 u98 98),(R u108 (R u106 Z2174 106) 108),(R u108 (R u106 Z2174 106) 108)⟩,⟨Z3572,(R Z7500 u88 88),Z3572,Z3572⟩⟩,⟨⟨(R u102 (R u86 Z283 86) 102),(R Z4856 u120 120),(R u102 (R u86 Z283 86) 102),(R u102 (R u86 Z283 86) 102)⟩,⟨(R u26 Z1295 26),(R (R Z5865 u112 112) u126 126),(R u26 Z1295 26),(R u26 Z1295 26)⟩,⟨(R (R (R u113 Z2540 113) u114 114) u117 117),(R Z6829 u98 98),(R (R (R u113 Z2540 113) u114 114) u117 117),(R (R (R u113 Z2540 113) u114 114) u117 117)⟩,⟨Z3843,Z7709,Z3843,Z3843⟩⟩,⟨⟨(R Z481 u42 42),(R Z5004 u76 76),(R Z481 u42 42),(R Z481 u42 42)⟩,⟨Z1490,Z6100,Z1490,Z1490⟩,⟨(R u26 Z2969 26),Z7075,(R u26 Z2969 26),(R u26 Z2969 26)⟩,(R (R Z4106 u76 76) u112 112)⟩,⟨⟨(R u15 Z737 15),(R (R Z5179 u107 107) u112 112),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R u108 (R u100 Z1849 100) 108),(R Z6310 u98 98),(R u108 (R u100 Z1849 100) 108),(R u108 (R u100 Z1849 100) 108)⟩,⟨(R u63 Z3269 63),Z7223,(R u63 Z3269 63),(R u63 Z3269 63)⟩,Z4440⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4749 u76 76) u124 124),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u86 Z1057 86),(R (R Z5639 u107 107) u112 112),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨Z2313,Z6616,Z2313,Z2313⟩,⟨Z3619,(R Z7519 u88 88),Z3619,Z3619⟩⟩,⟨⟨(R u79 Z334 79),(R (R Z4902 u120 120) u126 126),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1341,Z5954,Z1341,Z1341⟩,⟨(R u113 Z2624 113),Z6904,(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3880⟩,⟨⟨Z579,(R (R Z5048 u76 76) u120 120),Z579,Z579⟩,⟨(R u26 Z1519 26),Z6148,(R u26 Z1519 26),(R u26 Z1519 26)⟩,⟨(R Z3095 u44 44),Z7103,(R Z3095 u44 44),(R Z3095 u44 44)⟩,Z4144⟩,⟨⟨Z758,(R (R Z5220 u20 20) u124 124),Z758,Z758⟩,⟨(R u102 Z1901 102),(R Z6374 u88 88),(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨Z3328,Z7247,Z3328,Z3328⟩,(R Z4498 u112 112)⟩⟩,⟨⟨⟨Z152,(R Z4772 u20 20),Z152,Z152⟩,⟨Z1141,(R Z5701 u126 126),Z1141,Z1141⟩,⟨(R (R Z2373 u38 38) u42 42),(R Z6717 u88 88),(R (R Z2373 u38 38) u42 42),(R (R Z2373 u38 38) u42 42)⟩,⟨Z3688,(R Z7563 u88 88),Z3688,Z3688⟩⟩,⟨⟨Z367,(R (R Z4925 u20 20) u76 76),Z367,Z367⟩,⟨Z1390,Z5994,Z1390,Z1390⟩,⟨Z2806,(R Z6956 u88 88),Z2806,Z2806⟩,Z4002⟩,⟨⟨(R u79 Z657 79),(R (R Z5069 u20 20) u112 112),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1627,(R Z6196 u98 98),Z1627,Z1627⟩,⟨(R Z3199 u54 54),Z7145,(R Z3199 u54 54),(R Z3199 u54 54)⟩,(R Z4208 u20 20)⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R Z5288 u20 20) u112 112),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1999,Z6440,Z1999,Z1999⟩,⟨Z3432,(R Z7308 u88 88),Z3432,Z3432⟩,(R Z4546 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4634 u112 112),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u113 (R u65 Z857 65) 113),(R (R (R Z5300 u20 20) u107 107) u120 120),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z2025,(R Z6456 u98 98),Z2025,Z2025⟩,⟨Z3439,Z7321,Z3439,Z3439⟩⟩,⟨⟨(R u100 Z177 100),(R (R Z4780 u20 20) u112 112),(R u100 Z177 100),(R u100 Z177 100)⟩,⟨(R Z1177 u88 88),(R (R Z5706 u120 120) u126 126),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R u106 (R u102 Z2392 102) 106),Z6727,(R u106 (R u102 Z2392 102) 106),(R u106 (R u102 Z2392 102) 106)⟩,⟨Z3719,Z7584,Z3719,Z3719⟩⟩,⟨⟨Z377,(R (R (R Z4933 u20 20) u76 76) u112 112),Z377,Z377⟩,⟨(R u26 Z1397 26),Z6008,(R u26 Z1397 26),(R u26 Z1397 26)⟩,⟨(R u127 Z2849 127),(R Z6972 u98 98),(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z4020⟩,⟨⟨Z671,Z5090,Z671,Z671⟩,⟨Z1644,Z6205,Z1644,Z1644⟩,⟨(R u63 Z3232 63),Z7169,(R u63 Z3232 63),(R u63 Z3232 63)⟩,(R Z4234 u20 20)⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4698 u120 120),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z964,(R Z5442 u126 126),Z964,Z964⟩,⟨(R Z2107 u42 42),Z6512,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨Z3498,Z7422,Z3498,Z3498⟩⟩,⟨⟨(R u65 Z237 65),(R Z4835 u120 120),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R Z1282 u90 90),(R (R Z5834 u112 112) u126 126),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u49 Z2514 49),(R Z6793 u88 88),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3793,(R Z7648 u98 98),Z3793,Z3793⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4985 u76 76) u107 107),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1452,Z6058,Z1452,Z1452⟩,⟨(R u113 Z2940 113),Z7040,(R u113 Z2940 113),(R u113 Z2940 113)⟩,(R Z4064 u76 76)⟩,⟨⟨Z718,Z5133,Z718,Z718⟩,⟨(R (R (R Z1734 u36 36) u38 38) u42 42),Z6260,(R (R (R Z1734 u36 36) u38 38) u42 42),(R (R (R Z1734 u36 36) u38 38) u42 42)⟩,⟨(R u127 Z3257 127),(R Z7206 u88 88),(R u127 Z3257 127),(R u127 Z3257 127)⟩,(R Z4356 u112 112)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4733 u76 76),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1018 u88 88),(R (R Z5505 u112 112) u126 126),(R Z1018 u88 88),(R Z1018 u88 88)⟩,⟨Z2203,(R Z6566 u98 98),Z2203,Z2203⟩,⟨Z3589,(R Z7505 u88 88),Z3589,Z3589⟩⟩,⟨⟨(R u102 (R u86 Z292 86) 102),(R (R Z4890 u107 107) u112 112),(R u102 (R u86 Z292 86) 102),(R u102 (R u86 Z292 86) 102)⟩,⟨(R u26 Z1300 26),(R (R (R Z5871 u112 112) u124 124) u126 126),(R u26 Z1300 26),(R u26 Z1300 26)⟩,⟨(R u49 Z2550 49),Z6865,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3861,Z7729,Z3861,Z3861⟩⟩,⟨⟨(R u15 Z517 15),(R (R Z5011 u76 76) u126 126),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨Z1499,(R Z6116 u88 88),Z1499,Z1499⟩,⟨Z3018,(R (R Z7085 u88 88) u98 98),Z3018,Z3018⟩,(R (R Z4117 u76 76) u126 126)⟩,⟨⟨(R u79 Z745 79),(R Z5185 u124 124),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u108 (R u100 Z1861 100) 108),Z6336,(R u108 (R u100 Z1861 100) 108),(R u108 (R u100 Z1861 100) 108)⟩,⟨(R u63 Z3274 63),Z7231,(R u63 Z3274 63),(R u63 Z3274 63)⟩,(R Z4458 u120 120)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4756,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u118 (R u86 Z1109 86) 118),(R (R Z5648 u112 112) u124 124),(R u118 (R u86 Z1109 86) 118),(R u118 (R u86 Z1109 86) 118)⟩,⟨Z2343,Z6642,Z2343,Z2343⟩,⟨Z3639,(R (R Z7525 u88 88) u98 98),Z3639,Z3639⟩⟩,⟨⟨(R u79 Z344 79),(R Z4909 u76 76),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1361,Z5968,Z1361,Z1361⟩,⟨Z2645,Z6911,Z2645,Z2645⟩,Z3886⟩,⟨⟨(R Z590 u44 44),(R (R (R Z5053 u76 76) u112 112) u126 126),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R (R Z1549 u90 90) u126 126),Z6174,(R (R Z1549 u90 90) u126 126),(R (R Z1549 u90 90) u126 126)⟩,⟨(R u63 Z3128 63),Z7111,(R u63 Z3128 63),(R u63 Z3128 63)⟩,Z4172⟩,⟨⟨(R u15 Z763 15),(R (R Z5245 u20 20) u124 124),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u118 (R u102 Z1960 102) 118),(R Z6392 u88 88),(R u118 (R u102 Z1960 102) 118),(R u118 (R u102 Z1960 102) 118)⟩,⟨Z3372,Z7264,Z3372,Z3372⟩,(R Z4508 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z4642 u124 124),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R (R Z914 u90 90) u114 114),(R (R (R Z5307 u20 20) u112 112) u120 120),(R (R Z914 u90 90) u114 114),(R (R Z914 u90 90) u114 114)⟩,⟨Z2030,Z6468,Z2030,Z2030⟩,⟨Z3456,Z7352,Z3456,Z3456⟩⟩,⟨⟨(R Z188 u76 76),Z4800,(R Z188 u76 76),(R Z188 u76 76)⟩,⟨Z1190,(R (R Z5739 u107 107) u112 112),Z1190,Z1190⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6737,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3746,Z7604,Z3746,Z3746⟩⟩,⟨⟨(R Z403 u88 88),(R Z4953 u76 76),(R Z403 u88 88),(R Z403 u88 88)⟩,⟨Z1404,Z6028,Z1404,Z1404⟩,⟨Z2866,(R Z6982 u98 98),Z2866,Z2866⟩,(R Z4034 u112 112)⟩,⟨⟨Z689,Z5097,Z689,Z689⟩,⟨(R Z1654 u88 88),Z6220,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u63 Z3239 63),Z7181,(R u63 Z3239 63),(R u63 Z3239 63)⟩,(R (R Z4242 u20 20) u120 120)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4710 u112 112) u120 120),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z969,(R Z5453 u126 126),Z969,Z969⟩,⟨(R u106 Z2119 106),Z6532,(R u106 Z2119 106),(R u106 Z2119 106)⟩,⟨Z3517,(R Z7446 u98 98),Z3517,Z3517⟩⟩,⟨⟨Z247,(R Z4845 u112 112),Z247,Z247⟩,⟨Z1287,(R (R (R Z5857 u107 107) u112 112) u120 120),Z1287,Z1287⟩,⟨(R u49 Z2518 49),(R Z6805 u88 88),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3823,Z7672,Z3823,Z3823⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4990 u76 76) u126 126),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1468,Z6066,Z1468,Z1468⟩,⟨(R u113 Z2952 113),Z7044,(R u113 Z2952 113),(R u113 Z2952 113)⟩,(R Z4078 u76 76)⟩,⟨⟨Z722,(R Z5137 u126 126),Z722,Z722⟩,⟨Z1765,Z6280,Z1765,Z1765⟩,⟨(R u127 Z3262 127),(R Z7212 u88 88),(R u127 Z3262 127),(R u127 Z3262 127)⟩,(R Z4364 u124 124)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4739 u76 76),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1023,(R Z5592 u107 107),Z1023,Z1023⟩,⟨(R Z2212 u44 44),Z6574,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3596,(R Z7511 u88 88),Z3596,Z3596⟩⟩,⟨⟨(R u15 Z308 15),(R Z4894 u112 112),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u26 Z1304 26),Z5886,(R u26 Z1304 26),(R u26 Z1304 26)⟩,⟨(R u49 Z2596 49),(R Z6887 u88 88),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3868,(R Z7750 u98 98),Z3868,Z3868⟩⟩,⟨⟨(R u15 Z525 15),(R (R Z5035 u76 76) u126 126),(R u15 Z525 15),(R u15 Z525 15)⟩,⟨Z1504,Z6124,Z1504,Z1504⟩,⟨(R u63 Z3037 63),(R Z7091 u88 88),(R u63 Z3037 63),(R u63 Z3037 63)⟩,(R Z4122 u20 20)⟩,⟨⟨(R u79 Z749 79),(R (R Z5190 u120 120) u124 124),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1871,(R Z6354 u88 88),Z1871,Z1871⟩,⟨Z3320,(R Z7238 u98 98),Z3320,Z3320⟩,(R Z4466 u126 126)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4763,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u86 Z1119 86),(R (R Z5652 u124 124) u126 126),(R u86 Z1119 86),(R u86 Z1119 86)⟩,⟨Z2348,Z6664,Z2348,Z2348⟩,⟨Z3661,(R Z7532 u88 88),Z3661,Z3661⟩⟩,⟨⟨Z354,(R Z4916 u76 76),Z354,Z354⟩,⟨Z1366,Z5980,Z1366,Z1366⟩,⟨(R (R Z2671 u20 20) u36 36),Z6942,(R (R Z2671 u20 20) u36 36),(R (R Z2671 u20 20) u36 36)⟩,Z3980⟩,⟨⟨(R u15 Z622 15),(R Z5058 u20 20),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z6182,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u127 Z3163 127),Z7121,(R u127 Z3163 127),(R u127 Z3163 127)⟩,(R Z4180 u120 120)⟩,⟨⟨(R u15 Z767 15),(R (R Z5255 u20 20) u120 120),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u118 (R u102 Z1970 102) 118),Z6408,(R u118 (R u102 Z1970 102) 118),(R u118 (R u102 Z1970 102) 118)⟩,⟨Z3380,Z7274,Z3380,Z3380⟩,Z4524⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4676 u107 107),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z943,(R (R (R Z5311 u20 20) u120 120) u126 126),Z943,Z943⟩,⟨Z2050,Z6484,Z2050,Z2050⟩,⟨Z3463,(R Z7398 u88 88),Z3463,Z3463⟩⟩,⟨⟨(R u1 Z201 1),Z4808,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R (R Z1204 u20 20) u22 22),(R (R Z5748 u112 112) u124 124),(R (R Z1204 u20 20) u22 22),(R (R Z1204 u20 20) u22 22)⟩,⟨Z2468,(R Z6750 u88 88),Z2468,Z2468⟩,⟨Z3760,Z7631,Z3760,Z3760⟩⟩,⟨⟨(R u1 Z414 1),(R Z4961 u76 76),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1413,Z6036,Z1413,Z1413⟩,⟨(R Z2883 u54 54),(R Z6997 u98 98),(R Z2883 u54 54),(R Z2883 u54 54)⟩,(R Z4042 u124 124)⟩,⟨⟨Z694,(R Z5101 u126 126),Z694,Z694⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6232,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u127 Z3248 127),Z7194,(R u127 Z3248 127),(R u127 Z3248 127)⟩,(R (R Z4250 u20 20) u126 126)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4718 u112 112) u126 126),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1004,(R Z5462 u124 124),Z1004,Z1004⟩,⟨(R u108 (R u106 Z2166 106) 108),(R Z6540 u98 98),(R u108 (R u106 Z2166 106) 108),(R u108 (R u106 Z2166 106) 108)⟩,⟨Z3547,(R (R Z7491 u88 88) u98 98),Z3547,Z3547⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),(R Z4853 u107 107),(R (R Z272 u22 22) u38 38),(R (R Z272 u22 22) u38 38)⟩,⟨(R u26 Z1292 26),(R (R (R Z5861 u107 107) u120 120) u126 126),(R u26 Z1292 26),(R u26 Z1292 26)⟩,⟨(R u113 Z2532 113),Z6818,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3831,(R Z7690 u98 98),Z3831,Z3831⟩⟩,⟨⟨Z459,(R (R Z4999 u76 76) u120 120),Z459,Z459⟩,⟨Z1473,Z6090,Z1473,Z1473⟩,⟨(R u113 Z2958 113),(R Z7054 u88 88),(R u113 Z2958 113),(R u113 Z2958 113)⟩,(R (R Z4098 u76 76) u107 107)⟩,⟨⟨(R u15 Z730 15),(R Z5166 u107 107),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u100 Z1797 100),Z6304,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u63 Z3266 63),(R Z7217 u98 98),(R u63 Z3266 63),(R u63 Z3266 63)⟩,Z4426⟩⟩,⟨⟨⟨Z88,(R Z4746 u76 76),Z88,Z88⟩,⟨(R Z1048 u22 22),(R Z5605 u120 120),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2302,Z6592,Z2302,Z2302⟩,⟨Z3616,(R Z7515 u88 88),Z3616,Z3616⟩⟩,⟨⟨(R u15 Z320 15),(R (R Z4899 u112 112) u124 124),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u26 Z1308 26),Z5922,(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨(R u113 Z2621 113),Z6900,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3876,(R Z7767 u98 98),Z3876,Z3876⟩⟩,⟨⟨(R (R Z562 u76 76) u107 107),(R (R (R Z5045 u76 76) u107 107) u124 124),(R (R Z562 u76 76) u107 107),(R (R Z562 u76 76) u107 107)⟩,⟨(R u26 Z1512 26),Z6136,(R u26 Z1512 26),(R u26 Z1512 26)⟩,⟨Z3082,(R Z7097 u98 98),Z3082,Z3082⟩,Z4138⟩,⟨⟨(R u79 Z754 79),(R Z5211 u20 20),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R Z1894 u38 38),(R (R Z6362 u88 88) u98 98),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z3325,Z7242,Z3325,Z3325⟩,Z4482⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4767 u126 126),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R (R u86 Z1123 86) u88 88),(R Z5681 u107 107),(R (R u86 Z1123 86) u88 88),(R (R u86 Z1123 86) u88 88)⟩,⟨Z2364,Z6708,Z2364,Z2364⟩,⟨Z3680,(R Z7548 u88 88),Z3680,Z3680⟩⟩,⟨⟨Z364,(R (R Z4920 u76 76) u126 126),Z364,Z364⟩,⟨Z1376,Z5988,Z1376,Z1376⟩,⟨(R u49 Z2717 49),(R (R Z6949 u88 88) u98 98),(R u49 Z2717 49),(R u49 Z2717 49)⟩,Z3992⟩,⟨⟨(R u79 Z647 79),(R Z5065 u20 20),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z6190,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z3189,(R Z7130 u98 98),Z3189,Z3189⟩,(R Z4188 u126 126)⟩,⟨⟨(R u79 Z792 79),(R (R Z5265 u20 20) u120 120),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z1980,Z6428,Z1980,Z1980⟩,⟨Z3412,Z7289,Z3412,Z3412⟩,(R Z4540 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4686 u107 107) u124 124),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z951,(R Z5437 u107 107),Z951,Z951⟩,⟨Z2083,(R Z6496 u98 98),Z2083,Z2083⟩,⟨Z3489,(R Z7404 u88 88),Z3489,Z3489⟩⟩,⟨⟨(R u1 Z213 1),(R Z4812 u126 126),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1273,(R (R Z5824 u107 107) u112 112),Z1273,Z1273⟩,⟨Z2478,Z6760,Z2478,Z2478⟩,⟨Z3764,Z7639,Z3764,Z3764⟩⟩,⟨⟨(R u1 Z424 1),(R (R Z4965 u76 76) u126 126),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R (R (R Z1444 u76 76) u90 90) u124 124),(R Z6048 u88 88),(R (R (R Z1444 u76 76) u90 90) u124 124),(R (R (R Z1444 u76 76) u90 90) u124 124)⟩,⟨(R u49 Z2921 49),Z7031,(R u49 Z2921 49),(R u49 Z2921 49)⟩,(R Z4052 u76 76)⟩,⟨⟨Z709,(R Z5124 u120 120),Z709,Z709⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6246,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u127 Z3252 127),(R Z7202 u88 88),(R u127 Z3252 127),(R u127 Z3252 127)⟩,Z4326⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4726 u120 120) u126 126),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1011,(R (R Z5496 u107 107) u120 120),Z1011,Z1011⟩,⟨(R u108 (R u106 Z2175 106) 108),(R Z6548 u98 98),(R u108 (R u106 Z2175 106) 108),(R u108 (R u106 Z2175 106) 108)⟩,⟨Z3574,(R Z7501 u88 88),Z3574,Z3574⟩⟩,⟨⟨(R u86 Z287 86),(R Z4857 u124 124),(R u86 Z287 86),(R u86 Z287 86)⟩,⟨(R u26 Z1296 26),(R (R Z5867 u120 120) u126 126),(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨(R u49 Z2543 49),Z6832,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3847,Z7714,Z3847,Z3847⟩⟩,⟨⟨(R u106 Z492 106),(R (R Z5006 u76 76) u107 107),(R u106 Z492 106),(R u106 Z492 106)⟩,⟨Z1494,Z6102,Z1494,Z1494⟩,⟨(R u26 Z2978 26),Z7081,(R u26 Z2978 26),(R u26 Z2978 26)⟩,(R (R Z4108 u76 76) u112 112)⟩,⟨⟨(R u15 Z741 15),(R (R Z5180 u107 107) u120 120),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u100 Z1851 100),(R Z6312 u98 98),(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨(R u63 Z3270 63),Z7224,(R u63 Z3270 63),(R u63 Z3270 63)⟩,(R Z4446 u107 107)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4750 u76 76) u126 126),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1063,(R (R Z5640 u107 107) u120 120),Z1063,Z1063⟩,⟨Z2314,Z6620,Z2314,Z2314⟩,⟨Z3620,(R Z7521 u88 88),Z3620,Z3620⟩⟩,⟨⟨(R u79 Z335 79),(R (R Z4903 u124 124) u126 126),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1343,Z5956,Z1343,Z1343⟩,⟨(R u113 Z2632 113),Z6905,(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3881⟩,⟨⟨Z586,(R (R Z5049 u76 76) u124 124),Z586,Z586⟩,⟨(R u86 Z1528 86),Z6156,(R u86 Z1528 86),(R u86 Z1528 86)⟩,⟨(R Z3096 u44 44),Z7104,(R Z3096 u44 44),(R Z3096 u44 44)⟩,Z4146⟩,⟨⟨(R u15 Z759 15),(R (R Z5221 u20 20) u126 126),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u102 Z1906 102),(R Z6376 u88 88),(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨Z3351,(R Z7250 u98 98),Z3351,Z3351⟩,(R Z4500 u112 112)⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),(R Z4773 u20 20),(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨Z1154,(R (R Z5702 u112 112) u120 120),Z1154,Z1154⟩,⟨(R (R Z2374 u38 38) u42 42),Z6718,(R (R Z2374 u38 38) u42 42),(R (R Z2374 u38 38) u42 42)⟩,⟨Z3697,Z7567,Z3697,Z3697⟩⟩,⟨⟨Z369,(R (R Z4926 u20 20) u76 76),Z369,Z369⟩,⟨Z1392,Z5996,Z1392,Z1392⟩,⟨(R u63 Z2814 63),(R Z6958 u88 88),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z4004⟩,⟨⟨(R u79 Z658 79),(R (R Z5070 u20 20) u120 120),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1628,Z6198,Z1628,Z1628⟩,⟨Z3200,Z7154,Z3200,Z3200⟩,(R Z4210 u20 20)⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R (R Z5289 u20 20) u120 120),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2001,Z6446,Z2001,Z2001⟩,⟨Z3433,(R Z7309 u88 88),Z3433,Z3433⟩,(R Z4548 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4636 u112 112),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z864,(R (R (R Z5302 u20 20) u107 107) u126 126),Z864,Z864⟩,⟨Z2027,Z6458,Z2027,Z2027⟩,⟨Z3451,Z7325,Z3451,Z3451⟩⟩,⟨⟨(R u100 Z180 100),(R (R Z4781 u20 20) u120 120),(R u100 Z180 100),(R u100 Z180 100)⟩,⟨(R Z1179 u88 88),(R (R Z5707 u124 124) u126 126),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2401,Z6730,Z2401,Z2401⟩,⟨Z3722,Z7585,Z3722,Z3722⟩⟩,⟨⟨Z378,(R (R (R Z4934 u20 20) u76 76) u120 120),Z378,Z378⟩,⟨(R u26 Z1398 26),Z6016,(R u26 Z1398 26),(R u26 Z1398 26)⟩,⟨(R u127 Z2850 127),Z6975,(R u127 Z2850 127),(R u127 Z2850 127)⟩,(R Z4026 u107 107)⟩,⟨⟨Z680,Z5091,Z680,Z680⟩,⟨Z1645,Z6206,Z1645,Z1645⟩,⟨(R u63 Z3233 63),Z7171,(R u63 Z3233 63),(R u63 Z3233 63)⟩,(R Z4236 u20 20)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4700 u120 120),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z965,Z5443,Z965,Z965⟩,⟨(R Z2108 u42 42),Z6520,(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨Z3500,Z7423,Z3500,Z3500⟩⟩,⟨⟨(R u65 Z238 65),(R Z4836 u124 124),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R Z1283 u90 90),(R (R Z5835 u120 120) u124 124),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨(R u49 Z2515 49),(R Z6794 u88 88),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3794,(R Z7649 u98 98),Z3794,Z3794⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4987 u76 76) u112 112),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1464,Z6060,Z1464,Z1464⟩,⟨(R u113 Z2943 113),Z7041,(R u113 Z2943 113),(R u113 Z2943 113)⟩,(R Z4070 u76 76)⟩,⟨⟨Z719,(R Z5134 u112 112),Z719,Z719⟩,⟨(R (R Z1735 u36 36) u38 38),Z6264,(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u127 Z3258 127),(R Z7207 u88 88),(R u127 Z3258 127),(R u127 Z3258 127)⟩,(R Z4358 u120 120)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4734 u20 20) u76 76),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1019 u88 88),(R (R Z5506 u120 120) u124 124),(R Z1019 u88 88),(R Z1019 u88 88)⟩,⟨Z2204,(R Z6568 u98 98),Z2204,Z2204⟩,⟨Z3591,(R Z7506 u88 88),Z3591,Z3591⟩⟩,⟨⟨(R u102 (R u86 Z293 86) 102),(R (R Z4891 u107 107) u120 120),(R u102 (R u86 Z293 86) 102),(R u102 (R u86 Z293 86) 102)⟩,⟨(R u26 Z1301 26),(R (R (R Z5872 u120 120) u124 124) u126 126),(R u26 Z1301 26),(R u26 Z1301 26)⟩,⟨(R u49 Z2551 49),Z6868,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3863,(R Z7734 u98 98),Z3863,Z3863⟩⟩,⟨⟨(R u15 Z518 15),(R (R Z5030 u76 76) u107 107),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1500,Z6118,Z1500,Z1500⟩,⟨(R u63 Z3023 63),(R Z7086 u88 88),(R u63 Z3023 63),(R u63 Z3023 63)⟩,(R (R Z4118 u76 76) u126 126)⟩,⟨⟨(R u79 Z746 79),(R (R Z5187 u112 112) u120 120),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u108 (R u100 Z1862 100) 108),Z6340,(R u108 (R u100 Z1862 100) 108),(R u108 (R u100 Z1862 100) 108)⟩,⟨(R (R (R (R Z3316 u112 112) u120 120) u124 124) u126 126),Z7234,(R (R (R (R Z3316 u112 112) u120 120) u124 124) u126 126),(R (R (R (R Z3316 u112 112) u120 120) u124 124) u126 126)⟩,(R Z4460 u120 120)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4757,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u86 Z1110 86),(R (R Z5649 u112 112) u126 126),(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨Z2344,Z6644,Z2344,Z2344⟩,⟨Z3641,(R (R Z7527 u88 88) u98 98),Z3641,Z3641⟩⟩,⟨⟨(R u79 Z346 79),(R Z4910 u76 76),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1362,Z5970,Z1362,Z1362⟩,⟨Z2647,Z6913,Z2647,Z2647⟩,(R Z3974 u76 76)⟩,⟨⟨(R Z591 u44 44),(R (R (R Z5054 u76 76) u120 120) u124 124),(R Z591 u44 44),(R Z591 u44 44)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z6176,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u63 Z3138 63),Z7115,(R u63 Z3138 63),(R u63 Z3138 63)⟩,(R Z4174 u112 112)⟩,⟨⟨(R u15 Z764 15),(R Z5247 u20 20),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u118 (R u102 Z1964 102) 118),(R Z6400 u88 88),(R u118 (R u102 Z1964 102) 118),(R u118 (R u102 Z1964 102) 118)⟩,⟨Z3373,Z7265,Z3373,Z3373⟩,(R Z4510 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4644 u124 124),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z917,(R (R (R Z5308 u20 20) u112 112) u124 124),Z917,Z917⟩,⟨Z2038,Z6472,Z2038,Z2038⟩,⟨Z3458,(R Z7355 u98 98),Z3458,Z3458⟩⟩,⟨⟨Z194,Z4801,Z194,Z194⟩,⟨Z1191,(R (R Z5740 u107 107) u120 120),Z1191,Z1191⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6741,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3756,Z7617,Z3756,Z3756⟩⟩,⟨⟨(R Z404 u88 88),(R Z4954 u76 76),(R Z404 u88 88),(R Z404 u88 88)⟩,⟨(R u26 Z1406 26),Z6030,(R u26 Z1406 26),(R u26 Z1406 26)⟩,⟨Z2877,Z6985,Z2877,Z2877⟩,(R Z4036 u112 112)⟩,⟨⟨Z690,(R Z5098 u112 112),Z690,Z690⟩,⟨Z1655,Z6222,Z1655,Z1655⟩,⟨(R u63 Z3241 63),(R Z7188 u88 88),(R u63 Z3241 63),(R u63 Z3241 63)⟩,(R (R Z4244 u20 20) u120 120)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4712 u112 112) u120 120),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z998,(R Z5458 u107 107),Z998,Z998⟩,⟨(R Z2135 u107 107),(R Z6534 u98 98),(R Z2135 u107 107),(R Z2135 u107 107)⟩,⟨Z3519,(R Z7452 u98 98),Z3519,Z3519⟩⟩,⟨⟨(R Z269 u38 38),(R Z4846 u120 120),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R u26 Z1289 26),(R (R (R Z5858 u107 107) u112 112) u124 124),(R u26 Z1289 26),(R u26 Z1289 26)⟩,⟨(R u49 Z2520 49),Z6807,(R u49 Z2520 49),(R u49 Z2520 49)⟩,⟨Z3826,Z7682,Z3826,Z3826⟩⟩,⟨⟨(R u65 Z450 65),(R Z4994 u76 76),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1469,Z6068,Z1469,Z1469⟩,⟨(R u113 Z2953 113),Z7046,(R u113 Z2953 113),(R u113 Z2953 113)⟩,(R Z4080 u76 76)⟩,⟨⟨Z723,(R Z5144 u112 112),Z723,Z723⟩,⟨Z1783,Z6284,Z1783,Z1783⟩,⟨(R u127 Z3263 127),(R Z7214 u88 88),(R u127 Z3263 127),(R u127 Z3263 127)⟩,(R Z4366 u126 126)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4740 u76 76),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1039,Z5593,Z1039,Z1039⟩,⟨(R Z2214 u44 44),Z6580,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3613,(R (R Z7512 u88 88) u98 98),Z3613,Z3613⟩⟩,⟨⟨(R u15 Z309 15),(R Z4895 u120 120),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u26 Z1305 26),Z5890,(R u26 Z1305 26),(R u26 Z1305 26)⟩,⟨(R u49 Z2597 49),Z6890,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3873,(R Z7751 u98 98),Z3873,Z3873⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z5042 u76 76) u107 107),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u26 Z1506 26),Z6128,(R u26 Z1506 26),(R u26 Z1506 26)⟩,⟨(R u127 Z3057 127),(R Z7092 u88 88),(R u127 Z3057 127),(R u127 Z3057 127)⟩,(R Z4124 u20 20)⟩,⟨⟨(R u79 Z750 79),(R (R Z5191 u120 120) u126 126),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1885,(R Z6356 u88 88),Z1885,Z1885⟩,⟨Z3321,Z7239,Z3321,Z3321⟩,(R Z4468 u126 126)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4764 u112 112),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u118 (R u86 Z1120 86) 118),(R Z5659 u112 112),(R u118 (R u86 Z1120 86) 118),(R u118 (R u86 Z1120 86) 118)⟩,⟨Z2351,Z6672,Z2351,Z2351⟩,⟨Z3663,(R Z7538 u88 88),Z3663,Z3663⟩⟩,⟨⟨Z356,(R (R Z4917 u76 76) u112 112),Z356,Z356⟩,⟨Z1369,Z5982,Z1369,Z1369⟩,⟨(R u100 Z2683 100),(R Z6946 u88 88),(R u100 Z2683 100),(R u100 Z2683 100)⟩,(R Z3982 u20 20)⟩,⟨⟨(R u15 Z634 15),(R Z5060 u20 20),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z6184,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u127 Z3166 127),Z7124,(R u127 Z3166 127),(R u127 Z3166 127)⟩,(R Z4182 u124 124)⟩,⟨⟨(R u15 Z768 15),(R (R Z5256 u20 20) u124 124),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u102 (R Z1972 u98 98) 102),(R Z6410 u98 98),(R u102 (R Z1972 u98 98) 102),(R u102 (R Z1972 u98 98) 102)⟩,⟨Z3395,Z7275,Z3395,Z3395⟩,(R Z4532 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4678 u107 107) u112 112),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z948,(R (R (R Z5312 u20 20) u124 124) u126 126),Z948,Z948⟩,⟨(R u102 (R u100 Z2057 100) 102),Z6490,(R u102 (R u100 Z2057 100) 102),(R u102 (R u100 Z2057 100) 102)⟩,⟨Z3465,(R Z7399 u88 88),Z3465,Z3465⟩⟩,⟨⟨(R u1 Z206 1),(R Z4809 u112 112),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R (R Z1205 u20 20) u22 22),(R (R Z5749 u112 112) u126 126),(R (R Z1205 u20 20) u22 22),(R (R Z1205 u20 20) u22 22)⟩,⟨Z2470,Z6751,Z2470,Z2470⟩,⟨Z3761,(R Z7633 u98 98),Z3761,Z3761⟩⟩,⟨⟨(R u1 Z415 1),(R (R Z4962 u76 76) u112 112),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1425,Z6040,Z1425,Z1425⟩,⟨Z2884,Z7018,Z2884,Z2884⟩,(R Z4044 u124 124)⟩,⟨⟨Z695,Z5115,Z695,Z695⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6236,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u127 Z3249 127),Z7195,(R u127 Z3249 127),(R u127 Z3249 127)⟩,(R (R Z4252 u20 20) u126 126)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4720 u112 112) u126 126),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1005,(R Z5463 u126 126),Z1005,Z1005⟩,⟨(R u106 Z2168 106),(R Z6541 u98 98),(R u106 Z2168 106),(R u106 Z2168 106)⟩,⟨Z3563,(R Z7494 u88 88),Z3563,Z3563⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),Z4854,(R (R Z273 u22 22) u38 38),(R (R Z273 u22 22) u38 38)⟩,⟨(R u26 Z1293 26),(R (R Z5863 u112 112) u120 120),(R u26 Z1293 26),(R u26 Z1293 26)⟩,⟨(R u113 Z2537 113),Z6822,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3832,(R Z7694 u98 98),Z3832,Z3832⟩⟩,⟨⟨(R u26 Z462 26),(R (R Z5000 u76 76) u124 124),(R u26 Z462 26),(R u26 Z462 26)⟩,⟨Z1478,Z6092,Z1478,Z1478⟩,⟨Z2961,Z7061,Z2961,Z2961⟩,(R (R Z4100 u76 76) u107 107)⟩,⟨⟨(R u15 Z731 15),(R Z5168 u112 112),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u100 Z1798 100),Z6306,(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨(R u63 Z3267 63),Z7218,(R u63 Z3267 63),(R u63 Z3267 63)⟩,Z4428⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4747 u76 76) u112 112),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u86 Z1051 86),(R Z5606 u124 124),(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨Z2303,Z6600,Z2303,Z2303⟩,⟨Z3617,(R Z7516 u88 88),Z3617,Z3617⟩⟩,⟨⟨(R u79 Z328 79),(R (R Z4900 u112 112) u126 126),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R u26 Z1310 26),Z5930,(R u26 Z1310 26),(R u26 Z1310 26)⟩,⟨(R u113 Z2622 113),Z6902,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3878,Z7793,Z3878,Z3878⟩⟩,⟨⟨Z567,(R (R (R Z5046 u76 76) u107 107) u126 126),Z567,Z567⟩,⟨(R u26 Z1513 26),Z6140,(R u26 Z1513 26),(R u26 Z1513 26)⟩,⟨Z3086,Z7098,Z3086,Z3086⟩,Z4140⟩,⟨⟨(R u79 Z755 79),(R (R Z5218 u20 20) u112 112),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R Z1896 u38 38),(R (R Z6364 u88 88) u98 98),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨Z3326,Z7244,Z3326,Z3326⟩,Z4484⟩⟩,⟨⟨⟨Z139,(R Z4769 u20 20),Z139,Z139⟩,⟨Z1129,(R Z5683 u112 112),Z1129,Z1129⟩,⟨(R (R Z2369 u38 38) u42 42),Z6713,(R (R Z2369 u38 38) u42 42),(R (R Z2369 u38 38) u42 42)⟩,⟨Z3684,(R Z7549 u88 88),Z3684,Z3684⟩⟩,⟨⟨Z365,(R (R Z4922 u20 20) u76 76),Z365,Z365⟩,⟨Z1388,(R Z5990 u98 98),Z1388,Z1388⟩,⟨(R u49 Z2719 49),(R Z6952 u88 88),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3998⟩,⟨⟨(R u79 Z648 79),(R (R Z5067 u20 20) u107 107),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1606,Z6192,Z1606,Z1606⟩,⟨Z3196,(R Z7136 u98 98),Z3196,Z3196⟩,(R Z4194 u20 20)⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R (R Z5266 u20 20) u124 124),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1989,Z6436,Z1989,Z1989⟩,⟨Z3417,Z7291,Z3417,Z3417⟩,(R Z4542 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4690 u107 107) u126 126),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z952,(R Z5439 u112 112),Z952,Z952⟩,⟨Z2096,Z6500,Z2096,Z2096⟩,⟨Z3491,(R Z7410 u88 88),Z3491,Z3491⟩⟩,⟨⟨(R u65 Z227 65),Z4827,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1274,(R Z5828 u112 112),Z1274,Z1274⟩,⟨(R Z2479 u44 44),Z6763,(R Z2479 u44 44),(R Z2479 u44 44)⟩,⟨Z3765,Z7640,Z3765,Z3765⟩⟩,⟨⟨(R u1 Z426 1),(R Z4979 u76 76),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R (R Z1445 u76 76) u124 124),Z6052,(R (R Z1445 u76 76) u124 124),(R (R Z1445 u76 76) u124 124)⟩,⟨(R u49 Z2926 49),Z7033,(R u49 Z2926 49),(R u49 Z2926 49)⟩,(R (R Z4054 u20 20) u76 76)⟩,⟨⟨Z714,(R Z5125 u124 124),Z714,Z714⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6248,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u127 Z3253 127),(R Z7203 u88 88),(R u127 Z3253 127),(R u127 Z3253 127)⟩,Z4328⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4728 u120 120) u126 126),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1012,(R Z5499 u112 112),Z1012,Z1012⟩,⟨(R u108 (R u106 Z2178 106) 108),(R Z6556 u98 98),(R u108 (R u106 Z2178 106) 108),(R u108 (R u106 Z2178 106) 108)⟩,⟨Z3575,(R (R Z7502 u88 88) u98 98),Z3575,Z3575⟩⟩,⟨⟨(R u102 Z288 102),(R Z4858 u126 126),(R u102 Z288 102),(R u102 Z288 102)⟩,⟨(R u26 Z1297 26),(R (R Z5868 u124 124) u126 126),(R u26 Z1297 26),(R u26 Z1297 26)⟩,⟨(R u49 Z2544 49),Z6835,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3854,Z7715,Z3854,Z3854⟩⟩,⟨⟨(R u106 Z503 106),(R (R Z5008 u76 76) u112 112),(R u106 Z503 106),(R u106 Z503 106)⟩,⟨Z1495,Z6104,Z1495,Z1495⟩,⟨(R u26 Z2980 26),(R Z7082 u88 88),(R u26 Z2980 26),(R u26 Z2980 26)⟩,(R (R Z4110 u76 76) u120 120)⟩,⟨⟨(R u79 Z742 79),(R (R Z5182 u107 107) u126 126),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u108 (R u100 Z1852 100) 108),Z6314,(R u108 (R u100 Z1852 100) 108),(R u108 (R u100 Z1852 100) 108)⟩,⟨(R u63 Z3271 63),Z7226,(R u63 Z3271 63),(R u63 Z3271 63)⟩,(R Z4448 u107 107)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4751 u20 20),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z1075 u117 117),(R (R Z5641 u107 107) u124 124),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨Z2318,Z6628,Z2318,Z2318⟩,⟨Z3632,(R (R Z7522 u88 88) u98 98),Z3632,Z3632⟩⟩,⟨⟨(R u79 Z340 79),(R (R Z4904 u20 20) u76 76),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1355,Z5960,Z1355,Z1355⟩,⟨(R u113 Z2633 113),Z6906,(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3882⟩,⟨⟨(R Z587 u44 44),(R (R Z5050 u76 76) u126 126),(R Z587 u44 44),(R Z587 u44 44)⟩,⟨Z1529,Z6160,Z1529,Z1529⟩,⟨(R Z3097 u44 44),Z7106,(R Z3097 u44 44),(R Z3097 u44 44)⟩,Z4148⟩,⟨⟨(R u15 Z760 15),(R Z5236 u20 20),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R Z1923 u117 117),(R Z6380 u88 88),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨Z3352,(R Z7256 u98 98),Z3352,Z3352⟩,(R Z4502 u120 120)⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),(R Z4776 u20 20),(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,⟨Z1155,(R (R Z5703 u112 112) u124 124),Z1155,Z1155⟩,⟨(R u106 (R u102 Z2379 102) 106),Z6719,(R u106 (R u102 Z2379 102) 106),(R u106 (R u102 Z2379 102) 106)⟩,⟨Z3703,Z7577,Z3703,Z3703⟩⟩,⟨⟨Z372,(R (R Z4929 u20 20) u76 76),Z372,Z372⟩,⟨Z1393,Z5998,Z1393,Z1393⟩,⟨(R u63 Z2815 63),Z6960,(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z4006⟩,⟨⟨(R u79 Z659 79),(R (R Z5071 u20 20) u124 124),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1629,Z6200,Z1629,Z1629⟩,⟨(R Z3201 u54 54),Z7155,(R Z3201 u54 54),(R Z3201 u54 54)⟩,(R Z4212 u20 20)⟩,⟨⟨(R u113 (R u65 Z847 65) 113),(R (R Z5290 u20 20) u124 124),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z2002,Z6448,Z2002,Z2002⟩,⟨Z3434,(R (R Z7310 u88 88) u98 98),Z3434,Z3434⟩,(R Z4550 u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4638 u120 120),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R (R Z887 u20 20) u22 22),(R (R Z5303 u20 20) u112 112),(R (R Z887 u20 20) u22 22),(R (R Z887 u20 20) u22 22)⟩,⟨Z2028,Z6460,Z2028,Z2028⟩,⟨Z3452,Z7332,Z3452,Z3452⟩⟩,⟨⟨(R u100 Z183 100),(R (R Z4782 u20 20) u124 124),(R u100 Z183 100),(R u100 Z183 100)⟩,⟨(R Z1180 u88 88),(R Z5729 u120 120),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6731,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3724,Z7587,Z3724,Z3724⟩⟩,⟨⟨(R Z400 u88 88),(R (R (R Z4935 u20 20) u76 76) u124 124),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1400,Z6018,Z1400,Z1400⟩,⟨(R u127 Z2852 127),Z6979,(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z4030⟩,⟨⟨Z686,Z5094,Z686,Z686⟩,⟨Z1648,Z6208,Z1648,Z1648⟩,⟨(R u63 Z3235 63),(R Z7174 u88 88),(R u63 Z3235 63),(R u63 Z3235 63)⟩,(R (R Z4238 u20 20) u112 112)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4704 u124 124),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z966,(R Z5450 u112 112),Z966,Z966⟩,⟨(R u106 Z2115 106),Z6522,(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨Z3501,Z7436,Z3501,Z3501⟩⟩,⟨⟨(R u65 Z239 65),(R Z4837 u126 126),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1285 u90 90),(R (R Z5836 u120 120) u126 126),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨(R u49 Z2516 49),(R Z6795 u88 88),(R u49 Z2516 49),(R u49 Z2516 49)⟩,⟨Z3799,(R Z7651 u98 98),Z3799,Z3799⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4988 u76 76) u120 120),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1465,(R Z6062 u98 98),Z1465,Z1465⟩,⟨(R u113 Z2946 113),Z7042,(R u113 Z2946 113),(R u113 Z2946 113)⟩,(R Z4072 u76 76)⟩,⟨⟨Z720,(R Z5135 u120 120),Z720,Z720⟩,⟨(R (R Z1736 u36 36) u42 42),Z6268,(R (R Z1736 u36 36) u42 42),(R (R Z1736 u36 36) u42 42)⟩,⟨(R u127 Z3260 127),(R Z7208 u88 88),(R u127 Z3260 127),(R u127 Z3260 127)⟩,(R Z4360 u120 120)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4736 u76 76),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1021 u88 88),(R (R Z5507 u120 120) u126 126),(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨Z2209,Z6570,Z2209,Z2209⟩,⟨Z3593,(R Z7508 u88 88),Z3593,Z3593⟩⟩,⟨⟨Z300,(R (R Z4892 u107 107) u124 124),Z300,Z300⟩,⟨(R u26 Z1302 26),Z5874,(R u26 Z1302 26),(R u26 Z1302 26)⟩,⟨Z2594,Z6880,Z2594,Z2594⟩,⟨Z3864,(R Z7740 u98 98),Z3864,Z3864⟩⟩,⟨⟨(R u15 Z519 15),(R (R Z5032 u76 76) u112 112),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u26 Z1501 26),Z6120,(R u26 Z1501 26),(R u26 Z1501 26)⟩,⟨(R u63 Z3024 63),(R Z7087 u88 88),(R u63 Z3024 63),(R u63 Z3024 63)⟩,(R (R Z4119 u76 76) u126 126)⟩,⟨⟨(R u79 Z747 79),(R (R Z5188 u112 112) u124 124),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u108 (R u100 Z1864 100) 108),Z6348,(R u108 (R u100 Z1864 100) 108),(R u108 (R u100 Z1864 100) 108)⟩,⟨Z3317,Z7235,Z3317,Z3317⟩,(R Z4462 u124 124)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4760,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u118 (R u86 Z1111 86) 118),(R (R Z5650 u120 120) u124 124),(R u118 (R u86 Z1111 86) 118),(R u118 (R u86 Z1111 86) 118)⟩,⟨Z2345,Z6652,Z2345,Z2345⟩,⟨Z3642,(R (R Z7528 u88 88) u98 98),Z3642,Z3642⟩⟩,⟨⟨Z349,(R Z4913 u76 76),Z349,Z349⟩,⟨Z1363,(R Z5974 u88 88),Z1363,Z1363⟩,⟨Z2652,Z6916,Z2652,Z2652⟩,(R Z3976 u76 76)⟩,⟨⟨Z618,(R (R (R Z5055 u76 76) u120 120) u126 126),Z618,Z618⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z6178 u88 88),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u63 Z3140 63),Z7117,(R u63 Z3140 63),(R u63 Z3140 63)⟩,(R Z4176 u112 112)⟩,⟨⟨(R u15 Z765 15),(R Z5250 u20 20),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u102 Z1965 102),Z6402,(R u102 Z1965 102),(R u102 Z1965 102)⟩,⟨Z3375,Z7268,Z3375,Z3375⟩,(R Z4512 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4646 u126 126),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z940 u20 20),(R (R (R Z5309 u20 20) u112 112) u126 126),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z2039,Z6480,Z2039,Z2039⟩,⟨Z3460,(R Z7361 u98 98),Z3460,Z3460⟩⟩,⟨⟨(R u1 Z199 1),Z4802,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z1192,(R Z5744 u120 120),Z1192,Z1192⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6744,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3758,Z7627,Z3758,Z3758⟩⟩,⟨⟨(R Z405 u88 88),(R Z4955 u76 76),(R Z405 u88 88),(R Z405 u88 88)⟩,⟨(R u26 Z1407 26),Z6032,(R u26 Z1407 26),(R u26 Z1407 26)⟩,⟨Z2878,Z6991,Z2878,Z2878⟩,(R Z4038 u120 120)⟩,⟨⟨Z691,(R Z5099 u120 120),Z691,Z691⟩,⟨(R Z1656 u88 88),Z6224,(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u63 Z3242 63),Z7189,(R u63 Z3242 63),(R u63 Z3242 63)⟩,(R (R Z4246 u20 20) u124 124)⟩⟩,⟨⟨⟨Z35,(R (R Z4714 u112 112) u124 124),Z35,Z35⟩,⟨Z999,(R Z5460 u112 112),Z999,Z999⟩,⟨(R u108 (R u106 Z2163 106) 108),(R Z6536 u98 98),(R u108 (R u106 Z2163 106) 108),(R u108 (R u106 Z2163 106) 108)⟩,⟨Z3525,(R Z7489 u88 88),Z3525,Z3525⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),(R Z4847 u124 124),(R (R Z270 u22 22) u38 38),(R (R Z270 u22 22) u38 38)⟩,⟨(R u26 Z1290 26),(R (R (R Z5859 u107 107) u112 112) u126 126),(R u26 Z1290 26),(R u26 Z1290 26)⟩,⟨(R u49 Z2524 49),Z6811,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3829,Z7684,Z3829,Z3829⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4996 u76 76) u107 107),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1470,Z6080,Z1470,Z1470⟩,⟨(R u113 Z2955 113),Z7050,(R u113 Z2955 113),(R u113 Z2955 113)⟩,(R Z4090 u76 76)⟩,⟨⟨(R u15 Z726 15),(R Z5145 u120 120),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R Z1788 u36 36),Z6292,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z3264,Z7215,Z3264,Z3264⟩,(R Z4368 u126 126)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4743 u76 76),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1044 u22 22),(R Z5595 u120 120),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨Z2295,Z6588,Z2295,Z2295⟩,⟨Z3614,(R Z7513 u88 88),Z3614,Z3614⟩⟩,⟨⟨(R u15 Z315 15),(R Z4897 u126 126),(R u15 Z315 15),(R u15 Z315 15)⟩,⟨(R u26 Z1306 26),(R Z5914 u98 98),(R u26 Z1306 26),(R u26 Z1306 26)⟩,⟨(R u49 Z2598 49),(R Z6891 u98 98),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3874,(R Z7753 u98 98),Z3874,Z3874⟩⟩,⟨⟨(R u79 Z550 79),(R (R (R Z5043 u76 76) u107 107) u112 112),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u26 Z1507 26),(R Z6130 u98 98),(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨(R u127 Z3062 127),(R Z7094 u88 88),(R u127 Z3062 127),(R u127 Z3062 127)⟩,Z4130⟩,⟨⟨(R u79 Z751 79),(R (R Z5192 u124 124) u126 126),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R Z1892 u38 38),(R Z6358 u88 88),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨Z3323,Z7240,Z3323,Z3323⟩,Z4470⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4765 u120 120),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u118 (R u86 Z1121 86) 118),(R Z5660 u120 120),(R u118 (R u86 Z1121 86) 118),(R u118 (R u86 Z1121 86) 118)⟩,⟨Z2352,Z6692,Z2352,Z2352⟩,⟨Z3666,(R Z7539 u88 88),Z3666,Z3666⟩⟩,⟨⟨Z357,(R (R Z4918 u76 76) u120 120),Z357,Z357⟩,⟨Z1370,Z5984,Z1370,Z1370⟩,⟨(R (R (R Z2695 u114 114) u120 120) u124 124),(R Z6947 u88 88),(R (R (R Z2695 u114 114) u120 120) u124 124),(R (R (R Z2695 u114 114) u120 120) u124 124)⟩,(R Z3984 u20 20)⟩,⟨⟨(R u79 Z645 79),(R Z5061 u20 20),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z6186,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R (R Z3175 u117 117) u126 126),Z7125,(R (R Z3175 u117 117) u126 126),(R (R Z3175 u117 117) u126 126)⟩,(R Z4184 u124 124)⟩,⟨⟨(R u79 Z786 79),(R (R Z5257 u20 20) u126 126),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1977,(R Z6412 u98 98),Z1977,Z1977⟩,⟨Z3397,Z7277,Z3397,Z3397⟩,Z4536⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4680 u107 107) u112 112),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z949,Z5431,Z949,Z949⟩,⟨(R u102 Z2060 102),Z6492,(R u102 Z2060 102),(R u102 Z2060 102)⟩,⟨Z3467,(R Z7400 u88 88),Z3467,Z3467⟩⟩,⟨⟨(R u1 Z211 1),(R Z4810 u120 120),(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1235,(R (R Z5750 u120 120) u124 124),Z1235,Z1235⟩,⟨(R Z2475 u44 44),Z6753,(R Z2475 u44 44),(R Z2475 u44 44)⟩,⟨Z3762,Z7634,Z3762,Z3762⟩⟩,⟨⟨(R u1 Z421 1),(R (R Z4963 u76 76) u120 120),(R u1 Z421 1),(R u1 Z421 1)⟩,⟨(R (R Z1441 u76 76) u90 90),Z6042,(R (R Z1441 u76 76) u90 90),(R (R Z1441 u76 76) u90 90)⟩,⟨Z2912,Z7019,Z2912,Z2912⟩,(R Z4046 u126 126)⟩,⟨⟨Z697,(R Z5121 u107 107),Z697,Z697⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z6240 u88 88),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u127 Z3250 127),Z7198,(R u127 Z3250 127),(R u127 Z3250 127)⟩,Z4318⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4722 u120 120) u124 124),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1006,(R Z5484 u112 112),Z1006,Z1006⟩,⟨(R u106 Z2172 106),(R Z6544 u98 98),(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨Z3566,(R Z7498 u88 88),Z3566,Z3566⟩⟩,⟨⟨(R u102 Z282 102),(R Z4855 u112 112),(R u102 Z282 102),(R u102 Z282 102)⟩,⟨(R u26 Z1294 26),(R (R Z5864 u112 112) u124 124),(R u26 Z1294 26),(R u26 Z1294 26)⟩,⟨(R u113 Z2538 113),Z6828,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3842,(R Z7696 u98 98),Z3842,Z3842⟩⟩,⟨⟨(R u26 Z471 26),(R (R Z5001 u76 76) u126 126),(R u26 Z471 26),(R u26 Z471 26)⟩,⟨Z1479,Z6098,Z1479,Z1479⟩,⟨Z2965,Z7069,Z2965,Z2965⟩,(R Z4104 u76 76)⟩,⟨⟨(R u15 Z734 15),(R Z5169 u120 120),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R Z1817 u107 107),Z6308,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u63 Z3268 63),Z7220,(R u63 Z3268 63),(R u63 Z3268 63)⟩,Z4438⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z4748 u76 76) u120 120),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u86 Z1052 86),(R Z5631 u126 126),(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨Z2304,Z6608,Z2304,Z2304⟩,⟨Z3618,(R Z7518 u88 88),Z3618,Z3618⟩⟩,⟨⟨(R u79 Z331 79),(R (R Z4901 u120 120) u124 124),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R u26 Z1311 26),Z5942,(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨(R u113 Z2623 113),(R Z6903 u88 88),(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3879⟩,⟨⟨Z576,(R (R Z5047 u76 76) u112 112),Z576,Z576⟩,⟨Z1516,Z6144,Z1516,Z1516⟩,⟨(R Z3094 u44 44),Z7100,(R Z3094 u44 44),(R Z3094 u44 44)⟩,Z4142⟩,⟨⟨(R u79 Z757 79),(R (R Z5219 u20 20) u120 120),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u102 Z1899 102),(R Z6366 u88 88),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨Z3327,Z7245,Z3327,Z3327⟩,Z4496⟩⟩,⟨⟨⟨Z141,(R Z4771 u20 20),Z141,Z141⟩,⟨Z1130,(R Z5700 u124 124),Z1130,Z1130⟩,⟨(R (R Z2370 u38 38) u42 42),Z6714,(R (R Z2370 u38 38) u42 42),(R (R Z2370 u38 38) u42 42)⟩,⟨Z3686,(R Z7551 u88 88),Z3686,Z3686⟩⟩,⟨⟨Z366,(R (R Z4924 u20 20) u76 76),Z366,Z366⟩,⟨Z1389,(R Z5992 u98 98),Z1389,Z1389⟩,⟨(R Z2724 u54 54),(R Z6955 u88 88),(R Z2724 u54 54),(R Z2724 u54 54)⟩,Z4000⟩,⟨⟨(R u79 Z656 79),(R Z5068 u20 20),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1617,(R Z6194 u98 98),Z1617,Z1617⟩,⟨(R Z3198 u54 54),Z7144,(R Z3198 u54 54),(R Z3198 u54 54)⟩,(R Z4206 u20 20)⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R Z5267 u20 20) u126 126),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1990,Z6438,Z1990,Z1990⟩,⟨Z3420,(R Z7307 u88 88),Z3420,Z3420⟩,(R Z4544 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4692 u107 107) u126 126),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z960,(R Z5440 u120 120),Z960,Z960⟩,⟨(R Z2104 u42 42),Z6504,(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨Z3495,Z7412,Z3495,Z3495⟩⟩,⟨⟨(R u65 Z232 65),(R Z4832 u107 107),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1277,(R Z5830 u124 124),Z1277,Z1277⟩,⟨(R u49 Z2509 49),(R Z6779 u88 88),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3773,Z7642,Z3773,Z3773⟩⟩,⟨⟨(R u65 Z434 65),(R Z4980 u76 76),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R (R (R Z1446 u76 76) u90 90) u124 124),Z6054,(R (R (R Z1446 u76 76) u90 90) u124 124),(R (R (R Z1446 u76 76) u90 90) u124 124)⟩,⟨(R u49 Z2929 49),Z7038,(R u49 Z2929 49),(R u49 Z2929 49)⟩,(R (R Z4056 u20 20) u76 76)⟩,⟨⟨Z715,(R Z5126 u126 126),Z715,Z715⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6252,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u127 Z3254 127),(R Z7204 u88 88),(R u127 Z3254 127),(R u127 Z3254 127)⟩,(R Z4348 u107 107)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4730 u124 124) u126 126),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1016,(R (R Z5503 u112 112) u120 120),Z1016,Z1016⟩,⟨(R u106 Z2181 106),(R Z6558 u98 98),(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨Z3578,(R Z7503 u88 88),Z3578,Z3578⟩⟩,⟨⟨(R u102 (R u86 Z289 86) 102),(R Z4881 u124 124),(R u102 (R u86 Z289 86) 102),(R u102 (R u86 Z289 86) 102)⟩,⟨(R u26 Z1298 26),(R (R (R Z5869 u112 112) u120 120) u124 124),(R u26 Z1298 26),(R u26 Z1298 26)⟩,⟨(R u49 Z2545 49),Z6838,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3858,Z7717,Z3858,Z3858⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),(R (R Z5009 u76 76) u120 120),(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨Z1496,Z6108,Z1496,Z1496⟩,⟨(R Z2986 u42 42),(R Z7083 u88 88),(R Z2986 u42 42),(R Z2986 u42 42)⟩,(R (R Z4114 u76 76) u124 124)⟩,⟨⟨(R u79 Z743 79),(R Z5183 u112 112),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u108 (R u100 Z1853 100) 108),Z6316,(R u108 (R u100 Z1853 100) 108),(R u108 (R u100 Z1853 100) 108)⟩,⟨(R u63 Z3272 63),Z7227,(R u63 Z3272 63),(R u63 Z3272 63)⟩,(R Z4454 u112 112)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4753,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u86 Z1107 86),(R (R Z5642 u107 107) u126 126),(R u86 Z1107 86),(R u86 Z1107 86)⟩,⟨Z2339,Z6632,Z2339,Z2339⟩,⟨Z3633,(R (R Z7523 u88 88) u98 98),Z3633,Z3633⟩⟩,⟨⟨(R u79 Z341 79),(R Z4906 u76 76),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1356,Z5962,Z1356,Z1356⟩,⟨(R u113 Z2635 113),Z6909,(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3883⟩,⟨⟨(R Z588 u44 44),(R (R (R Z5051 u76 76) u112 112) u120 120),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u86 Z1534 86),Z6168,(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨Z3124,Z7107,Z3124,Z3124⟩,Z4160⟩,⟨⟨(R u15 Z761 15),(R (R Z5243 u20 20) u112 112),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u118 (R u102 Z1953 102) 118),(R Z6388 u88 88),(R u118 (R u102 Z1953 102) 118),(R u118 (R u102 Z1953 102) 118)⟩,⟨Z3355,Z7258,Z3355,Z3355⟩,(R Z4504 u120 120)⟩⟩,⟨⟨⟨(R (R Z167 u20 20) u36 36),(R (R Z4778 u20 20) u107 107),(R (R Z167 u20 20) u36 36),(R (R Z167 u20 20) u36 36)⟩,⟨Z1168,(R (R Z5704 u112 112) u126 126),Z1168,Z1168⟩,⟨(R u106 Z2381 106),Z6720,(R u106 Z2381 106),(R u106 Z2381 106)⟩,⟨Z3706,(R Z7578 u98 98),Z3706,Z3706⟩⟩,⟨⟨Z373,(R (R (R Z4931 u20 20) u76 76) u107 107),Z373,Z373⟩,⟨Z1394,Z6000,Z1394,Z1394⟩,⟨(R u63 Z2820 63),Z6967,(R u63 Z2820 63),(R u63 Z2820 63)⟩,Z4008⟩,⟨⟨(R u79 Z660 79),(R (R Z5072 u20 20) u126 126),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1630,Z6202,Z1630,Z1630⟩,⟨(R Z3202 u54 54),Z7157,(R Z3202 u54 54),(R Z3202 u54 54)⟩,(R Z4224 u20 20)⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R (R Z5291 u20 20) u126 126),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z2015,Z6452,Z2015,Z2015⟩,⟨Z3436,(R Z7313 u88 88),Z3436,Z3436⟩,(R Z4552 u126 126)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25812 ok25812)
