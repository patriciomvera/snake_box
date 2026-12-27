import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1_H2_R1_H3_R1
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
private def s28874 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3277149) (lf 1062942977796014122) (lf 57349)) (node (lf 4362346521) (lf 864774695634173976) (lf 4362346521) (lf 4362346521)) (node (lf 15101190345) (lf 819750795330633774) (lf 15101190345) (lf 15101190345)) (node (lf 16846315699) (lf 105014769303560) (lf 16846315699) (lf 16846315699))) (node (node (lf 1155085) (lf 981891931351760920) (lf 9003002003250161090620) (lf 1155085)) (node (lf 92487031301390908245950482) (lf 8043708241229526974488) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 6510272585) (lf 927851479636181044) (lf 6510272585) (lf 6510272585)) (node (lf 16846315739) (lf 107764957872184) (lf 16846315739) (lf 16846315739))) (node (node (lf 29139004465171) (lf 138551552344148) (lf 29139004465171) (lf 29139004465171)) (node (lf 33539064504349) (lf 9297978754052024352796) (lf 33539064504349) (lf 33539064504349)) (node (lf 778327) (lf 864793388674187322) (lf 778327) (lf 778327)) (node (lf 8657969249) (lf 1062942977795899400) (lf 8657969249) (lf 8657969249))) (node (node (lf 14698111115) (lf 1008885487811067920) (lf 14698111115) (lf 14698111115)) (node (lf 98530627489893313900199942) (lf 119852807651372) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16040960235) (lf 8265105225299742343240) (lf 16040960235) (lf 16040960235)) (node (lf 3375405) (lf 846758097832951828) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1597587) (lf 3178857) (lf 97863514652722) (lf 1597587)) (node (lf 417827) (lf 8264925054926368129048) (lf 417827) (lf 417827)) (node (lf 102158438002440724053245970) (lf 8265042160611307880494) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 1135043461982863588) (lf 76970042261516) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 10537246853) (lf 1008913530592428078) (lf 8707854105766852788298) (lf 10537246853)) (node (lf 64325255864341) (lf 8855419023669752184856) (lf 64325255864341) (lf 64325255864341)) (node (lf 12691900407449786155080) (lf 119852807913524) (lf 12691900407449786155080) (lf 12691900407449786155080)) (node (lf 139105067245789) (lf 945863680263340100) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 83572884127876) (lf 684626311687372816) (lf 83572884127876) (lf 83572884127876)) (node (lf 139101174472891) (lf 9298023790048298139676) (lf 139101174472891) (lf 139101174472891)) (node (lf 942187) (lf 1135009369000935482) (lf 942187) (lf 942187)) (node (lf 3219847) (lf 891816085010481160) (lf 3219847) (lf 3219847))) (node (node (lf 85837127663781805736230924) (lf 8265006115321614434320) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 40136939708425) (lf 1080966172666970156) (lf 40136939708425) (lf 40136939708425)) (node (lf 13429788191944845590572) (lf 1008919572671791182) (lf 13429788191944845590572) (lf 13429788191944845590572)) (node (lf 3424567) (lf 7231970434992514236436) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1543577607) (lf 3309941) (lf 990895278289027128) (lf 1543577607)) (node (lf 128654538793098) (lf 6863008534118911098904) (lf 128654538793098) (lf 128654538793098)) (node (lf 64327135158341) (lf 9150566940944269787182) (lf 64327135158341) (lf 64327135158341)) (node (lf 16712130743) (lf 846758100181942292) (lf 16712130743) (lf 16712130743))) (node (node (lf 7600842263877932630150) (lf 927848738507571264) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 35737953558581) (lf 963856087935975452) (lf 35737953558581) (lf 35737953558581)) (node (lf 9224371956933029675210) (lf 1117024657037197364) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 9335178535360133824700) (lf 1098989367538212938) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 12282159239) (lf 7084252365015470014480) (lf 12282159239) (lf 12282159239)) (node (lf 1564847) (lf 1080949679992766492) (lf 1564847) (lf 1564847)) (node (lf 7852597349) (lf 9298059838636526469184) (lf 7852597349) (lf 7852597349)) (node (lf 3326221) (lf 846753699786440716) (lf 3326221) (lf 3326221))) (node (node (lf 8117414157133615939732) (lf 1080943082922999824) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 14698537163) (lf 1117002666804314156) (lf 14698537163) (lf 14698537163)) (node (lf 16040943791) (lf 1117010363385823316) (lf 16040943791) (lf 16040943791)) (node (lf 3260741) (lf 9002956945263654748180) (lf 3260741) (lf 3260741)))) (node (node (node (lf 9740205143287027277828) (lf 3408255) (lf 1098999263142838328) (lf 9740205143287027277828)) (node (lf 16040452267) (lf 9297996766251510611992) (lf 16040452267) (lf 16040452267)) (node (lf 7986667603) (lf 900822184887795764) (lf 7986667603) (lf 7986667603)) (node (lf 140754200477940) (lf 122608700391462) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 5570207763) (lf 1080973874818842696) (lf 5570207763) (lf 5570207763)) (node (lf 103916399648939) (lf 837755296490618908) (lf 103916399648939) (lf 103916399648939)) (node (lf 12839492374438441861204) (lf 9298059833138968330294) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 2056439) (lf 1062926485121237000) (lf 2056439) (lf 2056439))) (node (node (lf 10268885140) (lf 6862972500923845558288) (lf 10268885140) (lf 10268885140)) (node (lf 1614019) (lf 819750793317302316) (lf 1614019) (lf 1614019)) (node (lf 16577781959) (lf 9150666030031676768320) (lf 16577781959) (lf 16577781959)) (node (lf 3359007) (lf 7231970430594467725324) (lf 3359007) (lf 3359007))) (node (node (lf 1319055) (lf 702645108243398680) (lf 1319055) (lf 1319055)) (node (lf 1941645) (lf 1117015860944044076) (lf 1941645) (lf 1941645)) (node (lf 17248952557) (lf 9298239994716249522262) (lf 17248952557) (lf 17248952557)) (node (lf 3457359) (lf 945859281344233510) (lf 3457359) (lf 3457359))))) (node (node (node (node (lf 548869) (lf 3408225) (lf 9002857878166480322602) (lf 548869)) (node (lf 6510092321) (lf 963853888912719896) (lf 6510092321) (lf 6510092321)) (node (lf 1646737) (lf 7379535394676855488558) (lf 1646737) (lf 1646737)) (node (lf 68727329415221) (lf 6375800840) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 15944059559941) (lf 1135014318682636312) (lf 891820485338775620) (lf 15944059559941)) (node (lf 102266796662930) (lf 9298086838244058185752) (lf 102266796662930) (lf 102266796662930)) (node (lf 5839069209) (lf 1008916274136809524) (lf 5839069209) (lf 5839069209)) (node (lf 16846119099) (lf 12818645048) (lf 16846119099) (lf 16846119099))) (node (node (lf 46732801155093) (lf 1117010368419266646) (lf 46732801155093) (lf 46732801155093)) (node (lf 68723570860061) (lf 7896044218846057807900) (lf 68723570860061) (lf 68723570860061)) (node (lf 1827031) (lf 900822185693216826) (lf 1827031) (lf 1827031)) (node (lf 17249050865) (lf 97863514603528) (lf 17249050865) (lf 17249050865))) (node (node (lf 15944730714125) (lf 7084369458605781860368) (lf 15944730714125) (lf 15944730714125)) (node (lf 127008023060679) (lf 138546787024940) (lf 127008023060679) (lf 127008023060679)) (node (lf 16040943787) (lf 8265123239698251857992) (lf 16040943787) (lf 16040943787)) (node (lf 3408175) (lf 801722101290909716) (lf 3408175) (lf 3408175)))) (node (node (node (lf 1409359877) (lf 3178861) (lf 846774593460338738) (lf 1409359877)) (node (lf 10847144907794593103878) (lf 819738698689445912) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1089990970954113218) (lf 927837186387722286) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 138555110105316) (lf 882782499154460684) (lf 138555110105316) (lf 138555110105316))) (node (node (lf 1140973575) (lf 13086916660) (lf 9003074078436385194076) (lf 1140973575)) (node (lf 11363716799950966136852) (lf 9298167903037351002136) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 12691900407449651839000) (lf 138546787287092) (lf 12691900407449651839000) (lf 12691900407449651839000)) (node (lf 141304224719085) (lf 1062957271447494724) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 1677910035) (lf 7379382255796850196496) (lf 1677910035) (lf 1677910035)) (node (lf 138551351550138) (lf 8043681221830785957916) (lf 138551351550138) (lf 138551351550138)) (node (lf 1925349) (lf 9150566947541339553850) (lf 1925349) (lf 1925349)) (node (lf 3293443) (lf 891820483057057800) (lf 3293443) (lf 3293443))) (node (node (lf 103914386186381) (lf 900799095949033488) (lf 103914386186381) (lf 103914386186381)) (node (lf 7047028805) (lf 105558753935404) (lf 7047028805) (lf 7047028805)) (node (lf 16980484325) (lf 8043744299713359953998) (lf 16980484325) (lf 16980484325)) (node (lf 3522875) (lf 8707709960891962720276) (lf 3522875) (lf 3522875)))) (node (node (node (lf 4765048839) (lf 3449251) (lf 891820483057057848) (lf 4765048839)) (node (lf 59927477723179) (lf 819738700702728216) (lf 59927477723179) (lf 59927477723179)) (node (lf 7852499029) (lf 9150666020136072118318) (lf 7852499029) (lf 7852499029)) (node (lf 16577781943) (lf 909808494965243924) (lf 16577781943) (lf 16577781943))) (node (node (lf 10035172900632860393480) (lf 1080971125838446656) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 66524816023607) (lf 1134992876326191132) (lf 66524816023607) (lf 66524816023607)) (node (lf 9224371956382669815962) (lf 8264979114614571089974) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1056863) (lf 129755190755432) (lf 1056863) (lf 1056863))) (node (node (lf 1253401) (lf 9150287701274697891856) (lf 1253401) (lf 1253401)) (node (lf 11806492703664705601592) (lf 8855401011470265925660) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 7852564549) (lf 9150512907644345892928) (lf 7852564549) (lf 7852564549)) (node (lf 3490065) (lf 765688909446594572) (lf 3490065) (lf 3490065))) (node (node (lf 270363) (lf 8855401004873196158992) (lf 270363) (lf 270363)) (node (lf 129207314800843) (lf 117653516222508) (lf 129207314800843) (lf 129207314800843)) (node (lf 8855513644349823500462) (lf 1135026961187029076) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3211591) (lf 93462246801446) (lf 3211591) (lf 3211591)))) (node (node (node (lf 5033271307) (lf 878307490117713936) (lf 7305793462074738245692) (lf 5033271307)) (node (lf 1974447) (lf 7896071238244798824472) (lf 1974447) (lf 1974447)) (node (lf 135804116164807) (lf 1008908577555300404) (lf 135804116164807) (lf 135804116164807)) (node (lf 2056315) (lf 105014769418282) (lf 2056315) (lf 2056315))) (node (node (lf 10134659219) (lf 1135017070347386952) (lf 10134659219) (lf 10134659219)) (node (lf 138001260109995) (lf 85767544537116) (lf 138001260109995) (lf 138001260109995)) (node (lf 139103322218715) (lf 981884780365381686) (lf 139103322218715) (lf 139103322218715)) (node (lf 2023647) (lf 882786895388639240) (lf 2023647) (lf 2023647))) (node (node (lf 3959660571) (lf 7895990169053459496976) (lf 3959660571) (lf 3959660571)) (node (lf 1613893) (lf 95663149137964) (lf 1613893) (lf 1613893)) (node (lf 66528037642341) (lf 7896134315027861192776) (lf 66528037642341) (lf 66528037642341)) (node (lf 3490079) (lf 7305793435686459179020) (lf 3490079) (lf 3490079))) (node (node (lf 1269903) (lf 7379400274593406222360) (lf 1269903) (lf 1269903)) (node (lf 12322848423038629232654) (lf 1135043453861691436) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 7852679251) (lf 9298167939321234718810) (lf 7852679251) (lf 7852679251)) (node (lf 3277139) (lf 1098981670956531750) (lf 3277139) (lf 3277139))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3514795) (lf 891806191687614506) (lf 77978150488493595035746308)) (node (lf 15100813469) (lf 1116976278525018136) (lf 15100813469) (lf 15100813469)) (node (lf 16174882961) (lf 8855274920576303972398) (lf 16174882961) (lf 16174882961)) (node (lf 68727329169461) (lf 6980100104) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 9887652990688889487364) (lf 963877533110681628) (lf 8117513256112264724548) (lf 9887652990688889487364)) (node (lf 1089973376620322962) (lf 1080947480969510936) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 6510256153) (lf 113255335444532) (lf 6510256153) (lf 6510256153)) (node (lf 68727329366077) (lf 882810542942093372) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 83418980840614172431630340) (lf 1080987068958376032) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 35738221912093) (lf 7379562406379015110684) (lf 35738221912093) (lf 35738221912093)) (node (lf 17248821469) (lf 9298059835337991585850) (lf 17248821469) (lf 17248821469)) (node (lf 17249018081) (lf 108856349229064) (lf 17249018081) (lf 17249018081))) (node (node (lf 51129237020685) (lf 8264961079325340647440) (lf 51129237020685) (lf 51129237020685)) (node (lf 8486466157489772093634) (lf 1008906378532012076) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 68727060930667) (lf 8855446071655795523656) (lf 68727060930667) (lf 68727060930667)) (node (lf 3522863) (lf 846758097833099284) (lf 3522863) (lf 3522863)))) (node (node (node (lf 4630683653) (lf 3375473) (lf 882803390479368242) (lf 4630683653)) (node (lf 25841543503883) (lf 927825091356950552) (lf 25841543503883) (lf 25841543503883)) (node (lf 8929206034056095482002) (lf 1008901980485746734) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 8121147447) (lf 990868890211549196) (lf 8121147447) (lf 8121147447))) (node (node (lf 5301723143) (lf 138546787024931) (lf 5301723143) (lf 5301723143)) (node (lf 65424633258023) (lf 783712100156801052) (lf 65424633258023) (lf 65424633258023)) (node (lf 51133398212635) (lf 1135024762163740724) (lf 51133398212635) (lf 51133398212635)) (node (lf 139104664527069) (lf 990900776048754758) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 3691175955) (lf 8043465042451602014224) (lf 3691175955) (lf 3691175955)) (node (lf 138551351550108) (lf 9298059818845317169180) (lf 138551351550108) (lf 138551351550108)) (node (lf 1990887) (lf 9298276008120105762874) (lf 1990887) (lf 1990887)) (node (lf 3178761) (lf 108858631045128) (lf 3178761) (lf 3178761))) (node (node (lf 103914654638221) (lf 8855337954478412857360) (lf 103914654638221) (lf 103914654638221)) (node (lf 13490512069) (lf 1080969471201902636) (lf 13490512069) (lf 13490512069)) (node (lf 7584211047) (lf 8855419053356566134862) (lf 7584211047) (lf 7584211047)) (node (lf 3440961) (lf 7748515297854340235284) (lf 3440961) (lf 3440961)))) (node (node (node (lf 13745036271623) (lf 3391869) (lf 107759119401016) (lf 13745036271623)) (node (lf 1351139265865949226) (lf 9150404799263056248856) (lf 1351139265865949226) (lf 1351139265865949226)) (node (lf 7852433429) (lf 900819985864507444) (lf 7852433429) (lf 7852433429)) (node (lf 8121147497) (lf 81370840555540) (lf 8121147497) (lf 8121147497))) (node (node (lf 1224996691971768328) (lf 109956800512035) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 66524279119897) (lf 7379481341585722294300) (lf 66524279119897) (lf 66524279119897)) (node (lf 53332555816989) (lf 864791189650931766) (lf 53332555816989) (lf 53332555816989)) (node (lf 974959) (lf 1099008059235991647) (lf 974959) (lf 974959))) (node (node (lf 31337759285257) (lf 864770297587662864) (lf 31337759285257) (lf 31337759285257)) (node (lf 12953559201) (lf 9150566931048665137180) (lf 12953559201) (lf 12953559201)) (node (lf 2007269) (lf 1080969471202066496) (lf 2007269) (lf 2007269)) (node (lf 3326229) (lf 846753699786588172) (lf 3326229) (lf 3326229))) (node (node (lf 221199) (lf 9298140877041540218896) (lf 221199) (lf 221199)) (node (lf 1941707) (lf 138546787287084) (lf 1941707) (lf 1941707)) (node (lf 13577380161132323242088) (lf 1117024657037197396) (lf 13577380161132323242088) (lf 13577380161132323242088)) (node (lf 3342663) (lf 1098976173398310950) (lf 3342663) (lf 3342663)))) (node (node (node (lf 10403029131) (lf 83565836787736) (lf 9002893916859104002108) (lf 10403029131)) (node (lf 131954281660560) (lf 9298023787849274884120) (lf 131954281660560) (lf 131954281660560)) (node (lf 999917328870719638) (lf 900825483422728244) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 8389615675) (lf 105014769811498) (lf 8389615675) (lf 8389615675))) (node (node (lf 12013723795) (lf 1117005970372755534) (lf 12013723795) (lf 12013723795)) (node (lf 9224227824150619963546) (lf 1080949679992504348) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 139103053766813) (lf 1135007169977679926) (lf 139103053766813) (lf 139103053766813)) (node (lf 2105473) (lf 1098959680723648520) (lf 2105473) (lf 2105473))) (node (node (lf 6107389979) (lf 819734300642934800) (lf 6107389979) (lf 6107389979)) (node (lf 97926681115941660810297348) (lf 1135002771930857516) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 13282196222757368004680) (lf 9150512912042392404040) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3227943) (lf 891789699013197836) (lf 3227943) (lf 3227943))) (node (node (lf 1826967) (lf 8264843990133075312664) (lf 1826967) (lf 1826967)) (node (lf 16040714443) (lf 95663149187118) (lf 16040714443) (lf 16040714443)) (node (lf 7718199347) (lf 9298240000213807661152) (lf 7718199347) (lf 7718199347)) (node (lf 3277145) (lf 1099008059235991590) (lf 3277145) (lf 3277145))))) (node (node (node (node (lf 1597573) (lf 3228003) (lf 846774590507515954) (lf 1597573)) (node (lf 15101075617) (lf 6862972505321892069400) (lf 15101075617) (lf 15101075617)) (node (lf 50033618231379) (lf 8265006131814288850990) (lf 50033618231379) (lf 50033618231379)) (node (lf 112434676543674628493180980) (lf 666609717040283660) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 86321394720907) (lf 107215269134380) (lf 9003002007648207601732) (lf 86321394720907)) (node (lf 64325524299827) (lf 8855401009271242670104) (lf 64325524299827) (lf 64325524299827)) (node (lf 8120967241) (lf 1080977167783411764) (lf 8120967241) (lf 8120967241)) (node (lf 114852675792889672121417788) (lf 105015977771068) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 86321931657349) (lf 1135043458626453624) (lf 86321931657349) (lf 86321931657349)) (node (lf 68723570810925) (lf 8043645193033766928412) (lf 68723570810925) (lf 68723570810925)) (node (lf 876645) (lf 963872580610719802) (lf 876645) (lf 876645)) (node (lf 9482761497348356702400) (lf 6979780616) (lf 9482761497348356702400) (lf 9482761497348356702400))) (node (node (lf 85837127537679366701088780) (lf 9150422809263519252496) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 8486466157489704943750) (lf 900822184887795756) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 68727060930605) (lf 9298239987019668127816) (lf 68727060930605) (lf 68727060930605)) (node (lf 3375413) (lf 990873288056438804) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1220741) (lf 3482023) (lf 882808885621522488) (lf 1220741)) (node (lf 102816082649227) (lf 1008889885857579032) (lf 102816082649227) (lf 102816082649227)) (node (lf 5704933397) (lf 8265105211006091182126) (lf 5704933397) (lf 5704933397)) (node (lf 113038991888536552793096246) (lf 1098955282677751820) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 11745222795) (lf 900827140072210486) (lf 11745222795) (lf 11745222795)) (node (lf 104465887019158) (lf 864776894657429532) (lf 104465887019158) (lf 104465887019158)) (node (lf 138003542139091) (lf 1135026961187029044) (lf 138003542139091) (lf 138003542139091)) (node (lf 9445872513900345131228) (lf 945866978798223434) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 12282175639) (lf 9297843639466133225488) (lf 12282175639) (lf 12282175639)) (node (lf 516143) (lf 9298086840443081441308) (lf 516143) (lf 516143)) (node (lf 1990851) (lf 8043681241621995257920) (lf 1990851) (lf 1990851)) (node (lf 3326217) (lf 666609714423037964) (lf 3326217) (lf 3326217))) (node (node (lf 121508719730837) (lf 9150512881256066826256) (lf 121508719730837) (lf 121508719730837)) (node (lf 12175256455500754599946) (lf 109956800512044) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16175194347) (lf 9150666037728258162766) (lf 16175194347) (lf 16175194347)) (node (lf 3547567) (lf 9002893894868871446548) (lf 3547567) (lf 3547567)))) (node (node (node (lf 40133852274697) (lf 3506557) (lf 1098989367538040888) (lf 40133852274697)) (node (lf 25841409253391) (lf 837753099212242968) (lf 25841409253391) (lf 25841409253391)) (node (lf 64327135043605) (lf 1080963973643681844) (lf 64327135043605) (lf 64327135043605)) (node (lf 8121032761) (lf 12818251814) (lf 8121032761) (lf 8121032761))) (node (node (lf 1204243) (lf 981894683016511560) (lf 1204243) (lf 1204243)) (node (lf 32439015923739) (lf 8855220867485170778140) (lf 32439015923739) (lf 32439015923739)) (node (lf 68725987057749) (lf 9298023804341949300790) (lf 68725987057749) (lf 68725987057749)) (node (lf 2105591) (lf 846753699786227720) (lf 2105591) (lf 2105591))) (node (node (lf 84626873552489231146975240) (lf 1080943082922672144) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 565315) (lf 9298167905236374257692) (lf 565315) (lf 565315)) (node (lf 7047274567) (lf 8265123235300205346880) (lf 7047274567) (lf 7047274567)) (node (lf 3440925) (lf 990868890009927692) (lf 3440925) (lf 3440925))) (node (node (lf 778255) (lf 9150666003643397701648) (lf 778255) (lf 778255)) (node (lf 1941701) (lf 1135024762163740716) (lf 1941701) (lf 1941701)) (node (lf 1657395039200723048) (lf 8855446079352376918102) (lf 1657395039200723048) (lf 1657395039200723048)) (node (lf 3260747) (lf 6979780646) (lf 3260747) (lf 3260747)))) (node (node (node (lf 11476885643) (lf 900827138058944536) (lf 8707773033276978577468) (lf 11476885643)) (node (lf 63225878470707) (lf 8855337958876459368472) (lf 63225878470707) (lf 63225878470707)) (node (lf 6510272597) (lf 1008911876090232884) (lf 6510272597) (lf 6510272597)) (node (lf 16980599027) (lf 882803389875388466) (lf 16980599027) (lf 16980599027))) (node (node (lf 14161436819) (lf 123151745450051) (lf 14161436819) (lf 14161436819)) (node (lf 35738222026797) (lf 7379517370382741323804) (lf 35738222026797) (lf 35738222026797)) (node (lf 16980353181) (lf 9298167919530025418806) (lf 16980353181) (lf 16980353181)) (node (lf 8658067521) (lf 846770192460890120) (lf 8658067521) (lf 8658067521))) (node (node (lf 14698127515) (lf 927820693310439440) (lf 14698127515) (lf 14698127515)) (node (lf 1630279) (lf 109955995041836) (lf 1630279) (lf 1630279)) (node (lf 7315742795) (lf 1008916274136907848) (lf 7315742795) (lf 7315742795)) (node (lf 3162411) (lf 1098955282677825548) (lf 3162411) (lf 3162411))) (node (node (lf 2214830097) (lf 783709901133545496) (lf 2214830097) (lf 2214830097)) (node (lf 1695945) (lf 1116988373152989230) (lf 1695945) (lf 1695945)) (node (lf 16443662515) (lf 76972189384712) (lf 16443662515) (lf 16443662515)) (node (lf 3490139) (lf 882798990016839722) (lf 3490139) (lf 3490139)))))) (node (node (node (node (node (lf 90117) (lf 3342685) (lf 1098971775351849002) (lf 90117)) (node (lf 6509830169) (lf 900803493190008856) (lf 6509830169) (lf 6509830169)) (node (lf 16174932169) (lf 8264961095818015064110) (lf 16174932169) (lf 16174932169)) (node (lf 16309182643) (lf 105015306240008) (lf 16309182643) (lf 16309182643))) (node (node (lf 15944059559947) (lf 1008913529116033048) (lf 1062952873401057340) (lf 15944059559947)) (node (lf 92487031319405306755432466) (lf 8265069170114444247064) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 8120967255) (lf 109956800512052) (lf 8120967255) (lf 8120967255)) (node (lf 16846315707) (lf 107758515421240) (lf 16846315707) (lf 16846315707))) (node (node (lf 46731190509587) (lf 981902379597906006) (lf 46731190509587) (lf 46731190509587)) (node (lf 68723570860085) (lf 7084387479601361141788) (lf 68723570860085) (lf 68723570860085)) (node (lf 778319) (lf 8265006138411358617658) (lf 778319) (lf 778319)) (node (lf 8657969217) (lf 97860293378056) (lf 8657969217) (lf 8657969217))) (node (node (lf 14698373275) (lf 1080943082922737680) (lf 14698373275) (lf 14698373275)) (node (lf 98531217785703672605851654) (lf 123151745187884) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16846266603) (lf 8855401035659521736776) (lf 16846266603) (lf 16846266603)) (node (lf 3391789) (lf 882786895388786708) (lf 3391789) (lf 3391789)))) (node (node (node (lf 873778601320824964) (lf 3211625) (lf 1062947375842525234) (lf 873778601320824964)) (node (lf 1876101) (lf 8855220865286147522584) (lf 1876101) (lf 1876101)) (node (lf 102158438020455122562727954) (lf 8855337970971087274030) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 138555110105330) (lf 105012756152332) (lf 138555110105330) (lf 138555110105330))) (node (node (lf 702640716170477700) (lf 1116999921649516590) (lf 9003074068540780544074) (lf 702640716170477700)) (node (lf 64325524299797) (lf 9298140881439586730008) (lf 64325524299797) (lf 64325524299797)) (node (lf 12691792315561036808216) (lf 123151745450036) (lf 12691792315561036808216) (lf 12691792315561036808216)) (node (lf 139105067245757) (lf 990899676537126980) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 85771907383428) (lf 6715299469142098378768) (lf 85771907383428) (lf 85771907383428)) (node (lf 139100906021021) (lf 7600959364060951412764) (lf 139100906021021) (lf 139100906021021)) (node (lf 942115) (lf 8265105217603160948794) (lf 942115) (lf 942115)) (node (lf 3227907) (lf 990895278289027080) (lf 3227907) (lf 3227907))) (node (node (lf 86322065875085) (lf 8855301925681393827856) (lf 86322065875085) (lf 86322065875085)) (node (lf 7047028807) (lf 1116994970222805036) (lf 7047028807) (lf 7047028807)) (node (lf 139104396091627) (lf 1080977167783460942) (lf 139104396091627) (lf 139104396091627)) (node (lf 3359035) (lf 7305757411287486660628) (lf 3359035) (lf 3359035)))) (node (node (node (lf 2617319431) (lf 3252619) (lf 103361072824376) (lf 2617319431)) (node (lf 128655344099466) (lf 7084369463003828371480) (lf 128655344099466) (lf 128655344099466)) (node (lf 46734814781461) (lf 8855446057362144362542) (lf 46734814781461) (lf 46734814781461)) (node (lf 16577880279) (lf 882810540257738772) (lf 16577880279) (lf 16577880279))) (node (node (lf 1187857) (lf 107215269298240) (lf 1187857) (lf 1187857)) (node (lf 31339772813337) (lf 1008892084880769052) (lf 31339772813337) (lf 31339772813337)) (node (lf 8191345281055680184474) (lf 1135039055815114804) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 9445872510601273245884) (lf 120953259155548) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 14429642887) (lf 7379400270195359711248) (lf 14429642887) (lf 14429642887)) (node (lf 1581121) (lf 1116978477548601372) (lf 1581121) (lf 1581121)) (node (lf 7047258181) (lf 927847081992372288) (lf 7047258181) (lf 7047258181)) (node (lf 3375377) (lf 882782497342275596) (lf 3375377) (lf 3375377))) (node (node (lf 8117414157133615939724) (lf 1116971880478834704) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 15772278987) (lf 1135017065582231596) (lf 15772278987) (lf 15772278987)) (node (lf 16040911055) (lf 1135024762163740756) (lf 16040911055) (lf 16040911055)) (node (lf 3293509) (lf 9003001981259928535060) (lf 3293509) (lf 3293509)))) (node (node (node (lf 1138699) (lf 3473791) (lf 129749620686904) (lf 1138699)) (node (lf 1071961176664260750) (lf 7379562404179991855128) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 5839151127) (lf 927843783054671924) (lf 5839151127) (lf 5839151127)) (node (lf 16712122612) (lf 129755190755366) (lf 16712122612) (lf 16712122612))) (node (node (lf 3422773267) (lf 1117002666804314147) (lf 3422773267) (lf 3422773267)) (node (lf 103916399583387) (lf 864776894657495068) (lf 103916399583387) (lf 103916399583387)) (node (lf 12839366271999406669852) (lf 8265069186607118663734) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 2056431) (lf 801722100888010760) (lf 2056431) (lf 2056431))) (node (node (lf 10738671766) (lf 7084333429808762830864) (lf 10738671766) (lf 10738671766)) (node (lf 1630403) (lf 837765192095219756) (lf 1630403) (lf 1630403)) (node (lf 135255904018630) (lf 9298239982621621616704) (lf 135255904018630) (lf 135255904018630)) (node (lf 3408159) (lf 846753702739410956) (lf 3408159) (lf 3408159))) (node (node (lf 1564833) (lf 6715317487938654404632) (lf 1564833) (lf 1564833)) (node (lf 14832672909) (lf 1135030259721961516) (lf 14832672909) (lf 14832672909)) (node (lf 1974509) (lf 9298276023513268551766) (lf 1974509) (lf 1974509)) (node (lf 3490127) (lf 990895278289027110) (lf 3490127) (lf 3490127))))) (node (node (node (node (lf 90119) (lf 3440993) (lf 7305793452179133595690) (lf 90119)) (node (lf 10805813401) (lf 981868287690637336) (lf 10805813401) (lf 10805813401)) (node (lf 1974497) (lf 7600896323561772761134) (lf 1974497) (lf 1974497)) (node (lf 68727597867093) (lf 105015977410568) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 24740152582149) (lf 878307490923020316) (lf 8707755023276515573828) (lf 24740152582149)) (node (lf 133053390700723) (lf 963853888913047576) (lf 133053390700723) (lf 133053390700723)) (node (lf 8120885273) (lf 1080973869248479284) (lf 8120885273) (lf 8120885273)) (node (lf 2072701) (lf 129755190755384) (lf 2072701) (lf 2072701))) (node (node (lf 46732801187861) (lf 1135024766928781398) (lf 46732801187861) (lf 46732801187861)) (node (lf 35738221977645) (lf 8264979100320919928860) (lf 35738221977645) (lf 35738221977645)) (node (lf 1827023) (lf 7896107285733515526202) (lf 1827023) (lf 1827023)) (node (lf 17249050849) (lf 1098976173398310920) (lf 17249050849) (lf 17249050849))) (node (node (lf 18143888187405) (lf 7379517363785671557136) (lf 18143888187405) (lf 18143888187405)) (node (lf 118210990497927) (lf 837769590141796396) (lf 118210990497927) (lf 118210990497927)) (node (lf 16846250155) (lf 8855419050058031251528) (lf 16846250155) (lf 16846250155)) (node (lf 3440943) (lf 6936777493816350752788) (lf 3440943) (lf 3440943)))) (node (node (node (lf 4630585349) (lf 3244397) (lf 8707709977384637136946) (lf 4630585349)) (node (lf 10847144912192639614982) (lf 837753097467363352) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 981902380672499858) (lf 8265069182209072152622) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 2023543) (lf 891789698409218060) (lf 2023543) (lf 2023543))) (node (node (lf 3154255887) (lf 123151745187875) (lf 1099008059235991656) (lf 3154255887)) (node (lf 1499191) (lf 9150666008041444212760) (lf 1499191) (lf 1499191)) (node (lf 1794139) (lf 1008923970718318644) (lf 1794139) (lf 1794139)) (node (lf 141304224719037) (lf 1098986074036666436) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 1677910023) (lf 7600743184681767469072) (lf 1677910023) (lf 1677910023)) (node (lf 1135012671898730652) (lf 8265042150715703230492) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 1990885) (lf 9150593969139103825978) (lf 1990885) (lf 1990885)) (node (lf 3318163) (lf 107759119400968) (lf 3318163) (lf 3318163))) (node (node (lf 121508719730843) (lf 7896107262643771342864) (lf 121508719730843) (lf 121508719730843)) (node (lf 4899512329) (lf 963875879145439276) (lf 4899512329) (lf 4899512329)) (node (lf 1135039063399416036) (lf 8265105228598277226574) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3350935) (lf 9002857866071852417044) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13355835527) (lf 3187075) (lf 909834881834975288) (lf 13355835527)) (node (lf 59926403964941) (lf 7896026202248525037592) (lf 59926403964941) (lf 59926403964941)) (node (lf 6241820693) (lf 9298239972726016966702) (lf 6241820693) (lf 6241820693)) (node (lf 16577650871) (lf 945837291984273428) (lf 16577650871) (lf 16577650871))) (node (node (lf 1224988445433233416) (lf 1116999922857476160) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 66524279136281) (lf 783712100559470620) (lf 66524279136281) (lf 66524279136281)) (node (lf 1810525) (lf 9150422830154240180278) (lf 1810525) (lf 1810525)) (node (lf 1007735) (lf 129749620686943) (lf 1007735) (lf 1007735))) (node (node (lf 13745439023113) (lf 9297861653864642740240) (lf 13745439023113) (lf 13745439023113)) (node (lf 96718788228421268288241696) (lf 9150548916650155622428) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 16443613413) (lf 963875879145603136) (lf 16443613413) (lf 16443613413)) (node (lf 3522833) (lf 9002776796880513089548) (lf 3522833) (lf 3522833))) (node (node (lf 270351) (lf 9150548910053085855760) (lf 270351) (lf 270351)) (node (lf 8634058124478159274122) (lf 123151745450028) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1974385) (lf 1080987063388209236) (lf 1974385) (lf 1974385)) (node (lf 3227975) (lf 846770192460890150) (lf 3227975) (lf 3227975)))) (node (node (node (lf 2885804043) (lf 900827137522073616) (lf 7748515319844572790844) (lf 2885804043)) (node (lf 1581201) (lf 8265006119719660945432) (lf 1581201) (lf 1581201)) (node (lf 118211661586583) (lf 1080966172666970164) (lf 118211661586583) (lf 118211661586583)) (node (lf 8389615731) (lf 882810541734133802) (lf 8389615731) (lf 8389615731))) (node (node (lf 10403094675) (lf 113262784577614) (lf 10403094675) (lf 10403094675)) (node (lf 7010609527555859234970) (lf 963856087936040988) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 123709890977949) (lf 1008906378532257846) (lf 123709890977949) (lf 123709890977949)) (node (lf 2023615) (lf 891794094777597960) (lf 2023615) (lf 2023615))) (node (node (lf 6107144219) (lf 8264925050528321617936) (lf 6107144219) (lf 6107144219)) (node (lf 11953940565910847266882) (lf 963865983540641836) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 66528037642313) (lf 8043708267617806041160) (lf 66528037642313) (lf 66528037642313)) (node (lf 3522847) (lf 882782499758440460) (lf 3522847) (lf 3522847))) (node (node (lf 1564827) (lf 702645110390882328) (lf 1564827) (lf 1564827)) (node (lf 12322920488879339945998) (lf 819750793317351470) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 7852679219) (lf 9150666044325327929434) (lf 7852679219) (lf 7852679219)) (node (lf 3424597) (lf 107759119400998) (lf 3424597) (lf 3424597))))) (node (node (node (node (lf 1106053) (lf 3539297) (lf 8707854088174666743850) (lf 1106053)) (node (lf 10805780625) (lf 1134990677302935576) (lf 10805780625) (lf 10805780625)) (node (lf 16175079569) (lf 9150422825756193669166) (lf 16175079569) (lf 16175079569)) (node (lf 112434676557187077582389332) (lf 129755190755336) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 9887652997286160605194) (lf 1008913529384468508) (lf 8707809066472044118084) (lf 9887652997286160605194)) (node (lf 31339638579221) (lf 1116976278525345816) (lf 31339638579221) (lf 31339638579221)) (node (lf 8120868937) (lf 963883575726948404) (lf 8120868937) (lf 8120868937)) (node (lf 114852675792889672658419804) (lf 882808887433527356) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 83418980840616371454885892) (lf 1117015865977405536) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 68723839311917) (lf 7600923335263932383260) (lf 68723839311917) (lf 68723839311917)) (node (lf 15101304993) (lf 7896134307331279798330) (lf 15101304993) (lf 15101304993)) (node (lf 17249018049) (lf 111055640920072) (lf 17249018049) (lf 17249018049))) (node (node (lf 51131384569877) (lf 9150404794865009737744) (lf 51131384569877) (lf 51131384569877)) (node (lf 7896134315035445444742) (lf 1080963973643681836) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 62129722712109) (lf 9150593976835685220424) (lf 62129722712109) (lf 62129722712109)) (node (lf 3162419) (lf 882786895388934164) (lf 3162419) (lf 3162419)))) (node (node (node (lf 10000375941) (lf 3408241) (lf 9002893911361545863218) (lf 10000375941)) (node (lf 58827026571307) (lf 83568521281560) (lf 58827026571307) (lf 58827026571307)) (node (lf 6241820755) (lf 1080959575597416494) (lf 6241820755) (lf 6241820755)) (node (lf 7986896983) (lf 105012756545548) (lf 7986896983) (lf 7986896983))) (node (node (lf 5301985295) (lf 138546787147828) (lf 5301985295) (lf 5301985295)) (node (lf 65424633258007) (lf 85765396987932) (lf 65424633258007) (lf 65424633258007)) (node (lf 104576584825608357357961242) (lf 1008926169741606964) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 139104664527037) (lf 108858631249990) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 5838921751) (lf 8264825971336519286800) (lf 5838921751) (lf 5838921751)) (node (lf 532543) (lf 927827290783072284) (lf 532543) (lf 532543)) (node (lf 1892547) (lf 7600959383852160712768) (lf 1892547) (lf 1892547)) (node (lf 3211529) (lf 1062958370958917640) (lf 3211529) (lf 3211529))) (node (node (lf 121508719763613) (lf 9150485859658302554128) (lf 121508719763613) (lf 121508719763613)) (node (lf 13490503876) (lf 1116998268757737516) (lf 13490503876) (lf 13490503876)) (node (lf 7584211023) (lf 8855446074954330406990) (lf 7584211023) (lf 7584211023)) (node (lf 3473729) (lf 8117450179329202356244) (lf 3473729) (lf 3473729)))) (node (node (node (lf 40133315338247) (lf 3416479) (lf 1062957271447273528) (lf 40133315338247)) (node (lf 11068532865973856059404) (lf 9297978751853001097240) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 64327672045637) (lf 100061195714612) (lf 64327672045637) (lf 64327672045637)) (node (lf 8121131113) (lf 1062930883168428052) (lf 8121131113) (lf 8121131113))) (node (node (lf 1187983) (lf 109956800512067) (lf 1187983) (lf 1187983)) (node (lf 66524816023577) (lf 783712102706954268) (lf 66524816023577) (lf 66524816023577)) (node (lf 68725718605909) (lf 8265006136212335362102) (lf 68725718605909) (lf 68725718605909)) (node (lf 909407) (lf 666609712007053320) (lf 909407) (lf 909407))) (node (node (lf 1677893641) (lf 79170474704912) (lf 1677893641) (lf 1677893641)) (node (lf 17248559293) (lf 9298140883638609985564) (lf 17248559293) (lf 17248559293)) (node (lf 1876165) (lf 1116998268757901376) (lf 1876165) (lf 1876165)) (node (lf 3424537) (lf 882782497342423052) (lf 3424537) (lf 3424537))) (node (node (lf 778267) (lf 8855446040869469945872) (lf 778267) (lf 778267)) (node (lf 1663117) (lf 1008923970718318636) (lf 1663117) (lf 1663117)) (node (lf 13577380161132323242088) (lf 1135039055815114836) (lf 13577380161132323242088) (lf 13577380161132323242088)) (node (lf 3162443) (lf 103358120001574) (lf 3162443) (lf 3162443)))) (node (node (node (lf 11476770955) (lf 83567380365336) (lf 7748524327043827548220) (lf 11476770955)) (node (lf 1466419) (lf 900803493995544600) (lf 1466419) (lf 1466419)) (node (lf 1108007568553951382) (lf 927847081589604404) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 8255332443) (lf 97860763189298) (lf 8255332443) (lf 8255332443))) (node (node (lf 14161207443) (lf 117660831105108) (lf 14161207443) (lf 14161207443)) (node (lf 9224227823600260169882) (lf 1116978477548339228) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 16980386013) (lf 8265105215404137693238) (lf 16980386013) (lf 16980386013)) (node (lf 8658067577) (lf 3758407688) (lf 8658067577) (lf 8658067577))) (node (node (lf 10537361555) (lf 837748699420852240) (lf 10537361555) (lf 10537361555)) (node (lf 11953940565910645915652) (lf 100059182432300) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 13282196226605860044872) (lf 9298086864632337252424) (lf 13282196226605860044872) (lf 13282196226605860044872)) (node (lf 3260711) (lf 990868890815528972) (lf 3260711) (lf 3260711))) (node (node (lf 8191210140627507527822) (lf 8855139800492854706200) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 16040714439) (lf 981880382318608430) (lf 16040714439) (lf 16040714439)) (node (lf 16577896691) (lf 9298276029010826690656) (lf 16577896691) (lf 16577896691)) (node (lf 3359067) (lf 801734195918815274) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 1138823) (lf 3260771) (lf 882803388063350834) (lf 1138823)) (node (lf 8265006124671490523280) (lf 7084333434206809341976) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 63227757748243) (lf 900815588623450158) (lf 63227757748243) (lf 63227757748243)) (node (lf 139104933028083) (lf 105012756004876) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 10537246859) (lf 117660831105068) (lf 1062957271447568452) (lf 10537246859)) (node (lf 64324987412501) (lf 9150548914451132366872) (lf 64324987412501) (lf 64324987412501)) (node (lf 6510157849) (lf 1117005965339246644) (lf 6510157849) (lf 6510157849)) (node (lf 114852565098911132447113276) (lf 891820484734795844) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 702645114753925252) (lf 5756068777307456864272) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 68723570810909) (lf 8265006121918684200988) (lf 68723570810909) (lf 68723570810909)) (node (lf 942181) (lf 1008908577555513402) (lf 942181) (lf 942181)) (node (lf 3162371) (lf 129749620293640) (lf 3162371) (lf 3162371))) (node (node (lf 85837127663781805736280084) (lf 7379562399781945344016) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1646665) (lf 102260219002924) (lf 1646665) (lf 1646665)) (node (lf 68726792429613) (lf 9298276015816687157320) (lf 68726792429613) (lf 68726792429613)) (node (lf 3391797) (lf 81370840236052) (lf 3391797) (lf 3391797)))) (node (node (node (lf 13221666949) (lf 3506545) (lf 891816085010481208) (lf 13221666949)) (node (lf 129205167055019) (lf 1080947480969248792) (lf 129205167055019) (lf 129205167055019)) (node (lf 51132995625029) (lf 8855401021365870575662) (lf 51132995625029) (lf 51132995625029)) (node (lf 16712130803) (lf 105013292875796) (lf 16712130803) (lf 16712130803))) (node (node (lf 13892706443) (lf 107214598209590) (lf 13892706443) (lf 13892706443)) (node (lf 135252682399922) (lf 900805692213264412) (lf 135252682399922) (lf 135252682399922)) (node (lf 121510733439131) (lf 1080987063388209204) (lf 121510733439131) (lf 121510733439131)) (node (lf 9445872513900345131196) (lf 990902975072010314) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 14429659287) (lf 702640709660016656) (lf 14429659287) (lf 14429659287)) (node (lf 1581247) (lf 963856087936303132) (lf 1581247) (lf 1581247)) (node (lf 1089999768121016514) (lf 8265042170506912530496) (lf 1089999768121016514) (lf 1089999768121016514)) (node (lf 3178765) (lf 6936642381429482881036) (lf 3178765) (lf 3178765))) (node (node (lf 121508719730829) (lf 963849490866536464) (lf 121508719730829) (lf 121508719730829)) (node (lf 12175328513094792527882) (lf 963880277192015916) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16175194343) (lf 9298276019115222040654) (lf 16175194343) (lf 16175194343)) (node (lf 3178821) (lf 891794097059708948) (lf 3178821) (lf 3178821)))) (node (node (node (lf 9739988966106397196292) (lf 3539325) (lf 1062964968028782648) (lf 9739988966106397196292)) (node (lf 11142328850567594852366) (lf 8264979098121896673304) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 102762974726246480931749908) (lf 1116992771199516724) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 113643749955258445950943288) (lf 103358321360934) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 1543675923) (lf 1008916274136809507) (lf 1543675923) (lf 1543675923)) (node (lf 67623924949035) (lf 9150368772665060474908) (lf 67623924949035) (lf 67623924949035)) (node (lf 53332555767837) (lf 900819986669961270) (lf 53332555767837) (lf 53332555767837)) (node (lf 2105583) (lf 882782497342062600) (lf 2105583) (lf 2105583))) (node (node (lf 87971199107220) (lf 1116971880478507024) (lf 87971199107220) (lf 87971199107220)) (node (lf 581699) (lf 9150666010240467468316) (lf 581699) (lf 581699)) (node (lf 7047274535) (lf 8855446067257749012544) (lf 7047274535) (lf 7047274535)) (node (lf 3473693) (lf 76972793724940) (lf 3473693) (lf 3473693))) (node (node (lf 86441664369572614215221262) (lf 9298275985030361579536) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1613965) (lf 1008926169741606956) (lf 1613965) (lf 1613965)) (node (lf 1657395039200706664) (lf 9150593984532266614870) (lf 1657395039200706664) (lf 1657395039200706664)) (node (lf 3293515) (lf 129749620293670) (lf 3293515) (lf 3293515)))) (node (node (node (lf 13624369291) (lf 927848735823216664) (lf 945859282820808764) (lf 13624369291)) (node (lf 63225878437907) (lf 9150485864056349065240) (lf 63225878437907) (lf 63225878437907)) (node (lf 5839167561) (lf 1080969471201902644) (lf 5839167561) (lf 5839167561)) (node (lf 16980599019) (lf 105015306682418) (lf 16980599019) (lf 16980599019))) (node (node (lf 1220629) (lf 123158389325908) (lf 1220629) (lf 1220629)) (node (lf 35738222026781) (lf 819740899725983772) (lf 35738222026781) (lf 35738222026781)) (node (lf 1135030266232520860) (lf 9150666024534118629430) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 8658034801) (lf 882798990016725000) (lf 8658034801) (lf 8658034801))) (node (node (lf 12550627475) (lf 79170474770448) (lf 12550627475) (lf 12550627475)) (node (lf 47834058006599) (lf 113254932578348) (lf 47834058006599) (lf 47834058006599)) (node (lf 7315742763) (lf 1080973869248577608) (lf 7315742763) (lf 7315742763)) (node (lf 3244331) (lf 9003074034455920082956) (lf 3244331) (lf 3244331))) (node (node (lf 4362346525) (lf 83566373732376) (lf 4362346525) (lf 4362346525)) (node (lf 1843407) (lf 1135002771930906670) (lf 1843407) (lf 1843407)) (node (lf 16577880275) (lf 105013292728328) (lf 16577880275) (lf 16577880275)) (node (lf 3539291) (lf 909820588183715882) (lf 3539291) (lf 3539291)))))) (node (node (node (node (node (lf 155653) (lf 3318163) (lf 7231970447087142141994) (lf 155653)) (node (lf 4362346513) (lf 927825091356885016) (lf 4362346513) (lf 4362346513)) (node (lf 1843401) (lf 9150404811357684154414) (lf 1843401) (lf 1843401)) (node (lf 2007157) (lf 4228317192) (lf 2007157) (lf 2007157))) (node (node (lf 24740152582155) (lf 1080971123154092056) (lf 1098981670956892220) (lf 24740152582155)) (node (lf 102816619585683) (lf 8855364980474223640600) (lf 102816619585683) (lf 102816619585683)) (node (lf 6510272537) (lf 963880277192015924) (lf 6510272537) (lf 6510272537)) (node (lf 16846250203) (lf 120959097602104) (lf 16846250203) (lf 16846250203))) (node (node (lf 29139004497941) (lf 1008923977362178134) (lf 29139004497941) (lf 29139004497941)) (node (lf 33539064438813) (lf 7379535384781250838556) (lf 33539064438813) (lf 33539064438813)) (node (lf 1843423) (lf 9150449853951027707962) (lf 1843423) (lf 1843423)) (node (lf 8657838145) (lf 882803388063301640) (lf 8657838145) (lf 8657838145))) (node (node (lf 8043618171440365453450) (lf 1116971880478572560) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 98531217821732469624815622) (lf 131948911951916) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15906726059) (lf 9150548940839411433544) (lf 15906726059) (lf 15906726059)) (node (lf 3457325) (lf 1098959680723795988) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1089541) (lf 3309929) (lf 1098976173398360114) (lf 1089541)) (node (lf 1867908) (lf 9150368770466037219352) (lf 1867908) (lf 1867908)) (node (lf 102158438020456222074355730) (lf 9150485876150976970798) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 136355885498596) (lf 846753702135431180) (lf 136355885498596) (lf 136355885498596))) (node (node (lf 1171471) (lf 109955995041827) (lf 9003002015344788996178) (lf 1171471)) (node (lf 11363716799950966136882) (lf 8855446045267516456984) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 12691900401952093700120) (lf 131948912214068) (lf 12691900401952093700120) (lf 12691900401952093700120)) (node (lf 139105067180253) (lf 107764958167108) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 85772108734596) (lf 6862873421732043227152) (lf 85772108734596) (lf 85772108734596)) (node (lf 139101174472861) (lf 900805693018800156) (lf 139101174472861) (lf 139101174472861)) (node (lf 106994141370981130044981282) (lf 9298122885732774887482) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3260675) (lf 103361072824328) (lf 3260675) (lf 3260675))) (node (node (lf 103914386186389) (lf 9150449830861283524624) (lf 103914386186389) (lf 103914386186389)) (node (lf 4899528713) (lf 1135009369000722476) (lf 4899528713) (lf 4899528713)) (node (lf 16980484331) (lf 1117005965339295822) (lf 16980484331) (lf 16980484331)) (node (lf 3391803) (lf 7748479269057321205780) (lf 3391803) (lf 3391803)))) (node (node (node (lf 4764803079) (lf 3277175) (lf 1062952873400696888) (lf 4764803079)) (node (lf 1053944579064422538) (lf 7379517368183718068248) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 64327135158293) (lf 9150593962542034059310) (lf 64327135158293) (lf 64327135158293)) (node (lf 16577880247) (lf 882786897200971796) (lf 16577880247) (lf 16577880247))) (node (node (lf 9346855575561) (lf 963877535526600768) (lf 9346855575561) (lf 9346855575561)) (node (lf 66524279136309) (lf 1080949679992438812) (lf 66524279136309) (lf 66524279136309)) (node (lf 9224371956933029675162) (lf 1135043453861691444) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1056891) (lf 1062970465587028060) (lf 1056891) (lf 1056891))) (node (node (lf 14429905047) (lf 702640712344371216) (lf 14429905047) (lf 14429905047)) (node (lf 70922862567481) (lf 1134992876326518812) (lf 70922862567481) (lf 70922862567481)) (node (lf 7852630117) (lf 8043708263219759530048) (lf 7852630117) (lf 7852630117)) (node (lf 3408145) (lf 765688906225369100) (lf 3408145) (lf 3408145))) (node (node (lf 8117414155484147122316) (lf 1134986279256752144) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 15772377291) (lf 113255335444524) (lf 15772377291) (lf 15772377291)) (node (lf 16040911023) (lf 1008926169741606996) (lf 16040911023) (lf 16040911023)) (node (lf 3342661) (lf 1098959680724336660) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1812045835) (lf 3506559) (lf 134148204068920) (lf 1812045835)) (node (lf 1581231) (lf 7600923333064909127704) (lf 1581231) (lf 1581231)) (node (lf 7986667591) (lf 102260219002932) (lf 7986667591) (lf 7986667591)) (node (lf 17181909238) (lf 134153237332006) (lf 17181909238) (lf 17181909238))) (node (node (lf 5570256915) (lf 1117002666804314179) (lf 5570256915) (lf 5570256915)) (node (lf 138001394393259) (lf 900805692213329948) (lf 138001394393259) (lf 138001394393259)) (node (lf 12839492372788973043740) (lf 9150512902146787754038) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 2056383) (lf 81367618715656) (lf 2056383) (lf 2056383))) (node (node (lf 10738671764) (lf 7379481334988652527632) (lf 10738671764) (lf 10738671764)) (node (lf 1663171) (lf 864786790262095916) (lf 1663171) (lf 1663171)) (node (lf 66528037642343) (lf 9298276011418640646208) (lf 66528037642343) (lf 66528037642343)) (node (lf 3440927) (lf 8707709956493916209164) (lf 3440927) (lf 3440927))) (node (node (lf 1826977) (lf 6862891440528599253016) (lf 1826977) (lf 1826977)) (node (lf 1062970471896088716) (lf 1117024657037197356) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 2105585) (lf 8855446081551400173658) (lf 2105585) (lf 2105585)) (node (lf 3162451) (lf 103361072824358) (lf 3162451) (lf 3162451))))) (node (node (node (node (lf 155655) (lf 3473761) (lf 882798992432857130) (lf 155655)) (node (lf 10805813393) (lf 1008889885857513496) (lf 10805813393) (lf 10805813393)) (node (lf 1843345) (lf 837765193840148526) (lf 1843345) (lf 1843345)) (node (lf 68727597867061) (lf 107764957872136) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 24740957921293) (lf 900827138327379996) (lf 909834883848290372) (lf 24740957921293)) (node (lf 133053122240658) (lf 981868287690965016) (lf 133053122240658) (lf 133053122240658)) (node (lf 6510256201) (lf 1117002666804314164) (lf 6510256201) (lf 6510256201)) (node (lf 68727732084845) (lf 134148203733048) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 83418980732527781374738436) (lf 1008926176385433690) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 35738221977629) (lf 9150422815860589019164) (lf 35738221977629) (lf 35738221977629)) (node (lf 1843297) (lf 8043681238323460374586) (lf 1843297) (lf 1843297)) (node (lf 17249050817) (lf 103358120001544) (lf 17249050817) (lf 17249050817))) (node (node (lf 51129505521677) (lf 819734302656217104) (lf 51129505521677) (lf 51129505521677)) (node (lf 127008023109831) (lf 864791188308672556) (lf 127008023109831) (lf 127008023109831)) (node (lf 15772246187) (lf 9150566955237920948296) (lf 15772246187) (lf 15772246187)) (node (lf 3457327) (lf 7231925398996240449556) (lf 3457327) (lf 3457327)))) (node (node (node (lf 1409392645) (lf 3260781) (lf 9002857882564526833714) (lf 1409392645)) (node (lf 1400875) (lf 864774695634239512) (lf 1400875) (lf 1400875)) (node (lf 1089988771729391762) (lf 963865983540953134) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 8121147507) (lf 909804096918732812) (lf 8121147507) (lf 8121147507))) (node (node (lf 5301739535) (lf 123151745310772) (lf 5301739535) (lf 5301739535)) (node (lf 31339772796967) (lf 9298239960631389061144) (lf 31339772796967) (lf 31339772796967)) (node (lf 51133398278219) (lf 1080981565829988404) (lf 51133398278219) (lf 51133398278219)) (node (lf 141304224653533) (lf 1098986069003329604) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 3691192343) (lf 684626313834856464) (lf 3691192343) (lf 3691192343)) (node (lf 1135012671898730652) (lf 8855337961075482624028) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 1876163) (lf 9298167921729048674362) (lf 1876163) (lf 1876163)) (node (lf 3326211) (lf 1062957271447273480) (lf 3326211) (lf 3326211))) (node (node (lf 88521223348365) (lf 8043681215233716191248) (lf 88521223348365) (lf 88521223348365)) (node (lf 57729259970569) (lf 981890277923356716) (lf 57729259970569) (lf 57729259970569)) (node (lf 1957999) (lf 9298122896727891165262) (lf 1957999) (lf 1957999)) (node (lf 3375425) (lf 7305793440084505690132) (lf 3375425) (lf 3375425)))) (node (node (node (lf 13355901063) (lf 3219847) (lf 945863679390810168) (lf 13355901063)) (node (lf 59927477723149) (lf 8264961083723387158552) (lf 59927477723149) (lf 59927477723149)) (node (lf 7852433477) (lf 9298276001523035996206) (lf 7852433477) (lf 7852433477)) (node (lf 9150697582724241866934) (lf 990873288258060308) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 1224996691971784716) (lf 1135014321366990912) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 35737953542169) (lf 6862972507520915324956) (lf 35737953542169) (lf 35737953542169)) (node (lf 53332555817045) (lf 7379562420672666271798) (lf 53332555817045) (lf 53332555817045)) (node (lf 1007727) (lf 134153237332072) (lf 1007727) (lf 1007727))) (node (node (lf 1677910037) (lf 783705503087034384) (lf 1677910037) (lf 1677910037)) (node (lf 11806492703664705601568) (lf 9298122869240100470812) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 1941733) (lf 981890277923520576) (lf 1941733) (lf 1941733)) (node (lf 3277077) (lf 801717703244398604) (lf 3277077) (lf 3277077))) (node (node (lf 778273) (lf 9298122862643030704144) (lf 778273) (lf 778273)) (node (lf 1663173) (lf 131948912214060) (lf 1663173) (lf 1663173)) (node (lf 62129856946281) (lf 1117015860944044116) (lf 62129856946281) (lf 62129856946281)) (node (lf 3260743) (lf 97860293378086) (lf 3260743) (lf 3260743)))) (node (node (node (lf 5033517067) (lf 107212048072720) (lf 882808888037507132) (lf 5033517067)) (node (lf 1974465) (lf 8855301930079440338968) (lf 1974465) (lf 1974465)) (node (lf 135804116066455) (lf 1116994970222805044) (lf 135804116066455) (lf 135804116066455)) (node (lf 8389615723) (lf 882798991828877354) (lf 8389615723) (lf 8389615723))) (node (node (lf 12013707411) (lf 963883583041880142) (lf 12013707411) (lf 12013707411)) (node (lf 9224227824150620029098) (lf 981870486713958428) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 16980353243) (lf 1080963973643927606) (lf 16980353243) (lf 16980353243)) (node (lf 1958079) (lf 81370839941128) (lf 1958079) (lf 1958079))) (node (node (lf 3959644179) (lf 9150368766067990708240) (lf 3959644179) (lf 3959644179)) (node (lf 11953868501719538221060) (lf 1008901980485435436) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 13282196226605860044900) (lf 8265069196502723313736) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3162407) (lf 8707745985290935238668) (lf 3162407) (lf 3162407))) (node (node (lf 1237135) (lf 7895909108658213191704) (lf 1237135) (lf 1237135)) (node (lf 12322920488879339913230) (lf 900815587817979950) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 7986896947) (lf 9298276025712291807322) (lf 7986896947) (lf 7986896947)) (node (lf 3178841) (lf 1062957271447273510) (lf 3178841) (lf 3178841))))) (node (node (node (node (lf 1138821) (lf 3162467) (lf 1062942977796407338) (lf 1138821)) (node (lf 12953329817) (lf 783709901536215064) (lf 12953329817) (lf 12953329817)) (node (lf 1080987069697294480) (lf 9297996778346138517550) (lf 1080987069697294480) (lf 1080987069697294480)) (node (lf 112434676557187077582389300) (lf 129749620613128) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 9887652997285959254020) (lf 1116999920441557020) (lf 9002956971651933814852) (lf 9887652997285959254020)) (node (lf 64325255864371) (lf 1134990677303263256) (lf 64325255864371) (lf 64325255864371)) (node (lf 5704851481) (lf 981897974504865844) (lf 5704851481) (lf 5704851481)) (node (lf 114852675792889672658419772) (lf 909830485197799484) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 83418980840616371656237060) (lf 1135030264486920288) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 68723839311901) (lf 864776895999770652) (lf 68723839311901) (lf 68723839311901)) (node (lf 1153045214564941984) (lf 8265069188806141919290) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 17248952513) (lf 115454224302088) (lf 17248952513) (lf 17248952513))) (node (node (lf 51131384569869) (lf 7379535378184181071888) (lf 51131384569869) (lf 51131384569869)) (node (lf 8486430125394151096454) (lf 1116992771199516716) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 68727060930661) (lf 9298167929425630068808) (lf 68727060930661) (lf 68727060930661)) (node (lf 3277107) (lf 909808493555810324) (lf 3277107) (lf 3277107)))) (node (node (node (lf 1155205) (lf 3441009) (lf 891810589734125618) (lf 1155205)) (node (lf 90068884478223274941366282) (lf 963853888912785432) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 5704933445) (lf 1116988373153251374) (lf 5704933445) (lf 5704933445)) (node (lf 7986896951) (lf 76972794044428) (lf 7986896951) (lf 7986896951))) (node (node (lf 9731956875) (lf 138551552344116) (lf 9731956875) (lf 9731956875)) (node (lf 93696104730989123407855638) (lf 819740897712635932) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 104576584825608357357895706) (lf 1080983764853276724) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 139104664395965) (lf 1062958370959122502) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 10268893331) (lf 8855121781696298680336) (lf 10268893331) (lf 10268893331)) (node (lf 516155) (lf 7896134290838605381660) (lf 516155) (lf 516155)) (node (lf 1990891) (lf 900825484228100160) (lf 1990891) (lf 1990891)) (node (lf 3227913) (lf 129749620686856) (lf 3227913) (lf 3227913))) (node (node (lf 103914386137229) (lf 9298059812248247402512) (lf 103914386137229) (lf 103914386137229)) (node (lf 1663051) (lf 1135012667535654956) (lf 1663051) (lf 1663051)) (node (lf 7584210991) (lf 9150593980134220103758) (lf 7584210991) (lf 7584210991)) (node (lf 3506497) (lf 882786897804951572) (lf 3506497) (lf 3506497)))) (node (node (node (lf 13745036271621) (lf 3441021) (lf 1098986069003108408) (lf 13745036271621)) (node (lf 1351139265865949196) (lf 7084387477402337886232) (lf 1351139265865949196) (lf 1351139265865949196)) (node (lf 51132995510293) (lf 963870381587218484) (lf 51132995510293) (lf 51132995510293)) (node (lf 66528306077753) (lf 105014769303590) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 1187981) (lf 109964249694280) (lf 1187981) (lf 1187981)) (node (lf 1531963) (lf 8043564128240474112028) (lf 1531963) (lf 1531963)) (node (lf 51133398294557) (lf 8855301946572114755638) (lf 51133398294557) (lf 51133398294557)) (node (lf 115457138689183988937637950) (lf 765688905285599240) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 3825410069) (lf 963849490866208784) (lf 3825410069) (lf 3825410069)) (node (lf 17248559265) (lf 8855446047466539712540) (lf 17248559265) (lf 17248559265)) (node (lf 7449944167) (lf 1135012667535818816) (lf 7449944167) (lf 7449944167)) (node (lf 3375389) (lf 909804095509299212) (lf 3375389) (lf 3375389))) (node (node (lf 188431) (lf 9150593946049359642640) (lf 188431) (lf 188431)) (node (lf 13624713357) (lf 1080981565829988396) (lf 13624713357) (lf 13624713357)) (node (lf 1657386792662171752) (lf 1135043453861691476) (lf 1657386792662171752) (lf 1657386792662171752)) (node (lf 3195211) (lf 107756703383590) (lf 3195211) (lf 3195211)))) (node (node (node (lf 13624254603) (lf 878301993096364056) (lf 891816087292264508) (lf 13624254603)) (node (lf 32439284441139) (lf 7896107267041817853976) (lf 32439284441139) (lf 32439284441139)) (node (lf 1108007568553853078) (lf 105558753935412) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 8255332411) (lf 860290894866645042) (lf 8255332411) (lf 8255332411))) (node (node (lf 12013756563) (lf 119859854393428) (lf 12013756563) (lf 12013756563)) (node (lf 1548349) (lf 1134992876326256668) (lf 1548349) (lf 1548349)) (node (lf 15101304989) (lf 9298122883533751631926) (lf 15101304989) (lf 15101304989)) (node (lf 8658067569) (lf 103358119854088) (lf 8658067569) (lf 8658067569))) (node (node (lf 10537361547) (lf 864770297587728400) (lf 10537361547) (lf 10537361547)) (node (lf 15369576645) (lf 102258474123308) (lf 15369576645) (lf 15369576645)) (node (lf 13282196226605860028488) (lf 963880277192114248) (lf 13282196226605860028488) (lf 13282196226605860028488)) (node (lf 3309863) (lf 8707854071681992327180) (lf 3309863) (lf 3309863))) (node (node (lf 1318945) (lf 9150287705672744402968) (lf 1318945) (lf 1318945)) (node (lf 13893165199) (lf 1008901980485484590) (lf 13893165199) (lf 13893165199)) (node (lf 16846332147) (lf 9298276037806919712880) (lf 16846332147) (lf 16846332147)) (node (lf 3391835) (lf 6936777505910978658346) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 1204359) (lf 3309923) (lf 909824986230226994) (lf 1204359)) (node (lf 319523) (lf 7379481339386699038744) (lf 319523) (lf 319523)) (node (lf 102158438020456222141603906) (lf 7896107279136445759534) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 139104933028069) (lf 765688908842614796) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 86321394720901) (lf 95663149137955) (lf 1098986069003403332) (lf 86321394720901)) (node (lf 33538930286613) (lf 9298122867041077215256) (lf 33538930286613) (lf 33538930286613)) (node (lf 8120967193) (lf 1135020364117164084) (lf 8120967193) (lf 8120967193)) (node (lf 114852675792886373586534460) (lf 909834889686761540) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 702645114753925252) (lf 684626311150501904) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 68723570745373) (lf 8855301932278463594524) (lf 68723570745373) (lf 68723570745373)) (node (lf 876647) (lf 1080966172667183162) (lf 876647) (lf 876647)) (node (lf 3187075) (lf 134148203675656) (lf 3187075) (lf 3187075))) (node (node (lf 85837127663781805736280076) (lf 7600923328666862616592) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 4899528773) (lf 963872580610506796) (lf 4899528773) (lf 4899528773)) (node (lf 13429788193594314408036) (lf 963883575726997582) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3424565) (lf 1062930883168108564) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1613957) (lf 3539313) (lf 909830483788398648) (lf 1613957)) (node (lf 102266259726474) (lf 1116976278525083672) (lf 102266259726474) (lf 102266259726474)) (node (lf 64327672045651) (lf 9150548926545760272430) (lf 64327672045651) (lf 64327672045651)) (node (lf 16712130791) (lf 81368088772628) (lf 16712130791) (lf 16712130791))) (node (node (lf 11745222791) (lf 1116999922186387510) (lf 11745222791) (lf 11745222791)) (node (lf 1107989974220161174) (lf 927827290380140572) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 138003407855819) (lf 1117015860944044084) (lf 138003407855819) (lf 138003407855819)) (node (lf 9445872513900345000124) (lf 111057654505546) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 12282159251) (lf 6420169578360718196752) (lf 12282159251) (lf 12282159251)) (node (lf 1564859) (lf 981870486714220572) (lf 1564859) (lf 1564859)) (node (lf 1876069) (lf 8855337980866691924032) (lf 1876069) (lf 1876069)) (node (lf 3244301) (lf 9002677717688710758412) (lf 3244301) (lf 3244301))) (node (node (lf 6936696433977169445004) (lf 981863889644453904) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 12175328519691862294538) (lf 1008916274136809516) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 16175194319) (lf 1008923970718318676) (lf 16175194319) (lf 16175194319)) (node (lf 3195205) (lf 8117513229723985657876) (lf 3195205) (lf 3195205)))) (node (node (node (lf 9740205138888510980100) (lf 3359103) (lf 1098993765584617528) (lf 9740205138888510980100)) (node (lf 11142328850567594819598) (lf 8855274908481676066840) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 1761367) (lf 1135007169977434164) (lf 1761367) (lf 1761367)) (node (lf 140754200477940) (lf 105015977410598) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 1812111379) (lf 1008916274136809539) (lf 1812111379) (lf 1812111379)) (node (lf 94905178124558541550665754) (lf 9297942725255005323292) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 68725987057693) (lf 8855337975369133785142) (lf 68725987057693) (lf 68725987057693)) (node (lf 2105567) (lf 891789696731021320) (lf 2105567) (lf 2105567))) (node (node (lf 87971199107220) (lf 1134986279256424464) (lf 87971199107220) (lf 87971199107220)) (node (lf 614467) (lf 9298275991627431346204) (lf 614467) (lf 614467)) (node (lf 6912794663) (lf 9150593972437638709312) (lf 6912794663) (lf 6912794663)) (node (lf 3490077) (lf 1062926485121597452) (lf 3490077) (lf 3490077))) (node (node (lf 1319067) (lf 702645107706527768) (lf 1319067) (lf 1319067)) (node (lf 1941725) (lf 1080983764853276716) (lf 1941725) (lf 1941725)) (node (lf 16175194349) (lf 9298167937122211463254) (lf 16175194349) (lf 16175194349)) (node (lf 3342667) (lf 134148203675686) (lf 3342667) (lf 3342667)))) (node (node (node (lf 13624500363) (lf 107212584943640) (lf 990895279094595644) (lf 13624500363)) (node (lf 92484965266054652776169490) (lf 9298059816646293913624) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 8120885333) (lf 1116998268757737524) (lf 8120885333) (lf 8120885333)) (node (lf 16980599003) (lf 1062954527366152242) (lf 16980599003) (lf 16980599003))) (node (node (lf 29138736029715) (lf 131954482479188) (lf 29138736029715) (lf 29138736029715)) (node (lf 68723839311931) (lf 8264961085922410414108) (lf 68723839311931) (lf 68723839311931)) (node (lf 794719) (lf 9298276005921082507318) (lf 794719) (lf 794719)) (node (lf 8658034785) (lf 891806189405683720) (lf 8658034785) (lf 8658034785))) (node (node (lf 14698111123) (lf 963849490866274320) (lf 14698111123) (lf 14698111123)) (node (lf 47834057990151) (lf 5637570604) (lf 47834057990151) (lf 47834057990151)) (node (lf 8255266891) (lf 1117002666804412488) (lf 8255266891) (lf 8255266891)) (node (lf 3260715) (lf 801722100888158228) (lf 3260715) (lf 3260715))) (node (node (lf 6509830173) (lf 819738698689380376) (lf 6509830173) (lf 6509830173)) (node (lf 1974479) (lf 6863008546213539004462) (lf 1974479) (lf 1974479)) (node (lf 16577880243) (lf 81370235961352) (lf 16577880243) (lf 16577880243)) (node (lf 3178845) (lf 990885382684344362) (lf 3178845) (lf 3178845)))))) (node (node (node (node (node (lf 286725) (lf 3375457) (lf 846770195413827626) (lf 286725)) (node (lf 6509830161) (lf 83568521216024) (lf 6509830161) (lf 6509830161)) (node (lf 1974473) (lf 7084387489496965791790) (lf 1974473) (lf 1974473)) (node (lf 68727329415253) (lf 12818251784) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 24740957888523) (lf 1116999920173121560) (lf 9003074060844199149628) (lf 24740957888523)) (node (lf 133603213631667) (lf 9150512885654113337368) (lf 133603213631667) (lf 133603213631667)) (node (lf 8120885321) (lf 981894675969933364) (lf 8120885321) (lf 8120885321)) (node (lf 16846250171) (lf 120952655151160) (lf 16846250171) (lf 16846250171))) (node (node (lf 46731190542357) (lf 1080981571400237142) (lf 46731190542357) (lf 46731190542357)) (node (lf 68723570860077) (lf 837755298235498524) (lf 68723570860077) (lf 68723570860077)) (node (lf 1827035) (lf 9298023806540972556346) (lf 1827035) (lf 1827035)) (node (lf 17249050873) (lf 891810587452260360) (lf 17249050873) (lf 17249050873))) (node (node (lf 1286173) (lf 1134986279256490000) (lf 1286173) (lf 1286173)) (node (lf 118211393167559) (lf 136347495333932) (lf 118211393167559) (lf 118211393167559)) (node (lf 16040943819) (lf 9298122893429356281928) (lf 16040943819) (lf 16040943819)) (node (lf 3359023) (lf 765693304271880212) (lf 3359023) (lf 3359023)))) (node (node (node (lf 872488965) (lf 3342697) (lf 8117414167024857743410) (lf 872488965)) (node (lf 10846928735012479320070) (lf 9297942723055982067736) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 133605361377491) (lf 9298059828740921819182) (lf 133605361377491) (lf 133605361377491)) (node (lf 138554908754148) (lf 882810539720867852) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 1140973579) (lf 109955995164724) (lf 1098999263142936668) (lf 1140973579)) (node (lf 93091568025198314593337364) (lf 9150593950447406153752) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 12691900407449786056728) (lf 136347495596084) (lf 12691900407449786056728) (lf 12691900407449786056728)) (node (lf 139105067180221) (lf 107759119622212) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 1237015) (lf 7084234350616960499728) (lf 1237015) (lf 1237015)) (node (lf 105565801365660) (lf 7896107269240841109532) (lf 105565801365660) (lf 105565801365660)) (node (lf 1892581) (lf 8265123232001670463546) (lf 1892581) (lf 1892581)) (node (lf 3285391) (lf 1062952873400696840) (lf 3285391) (lf 3285391))) (node (node (lf 121506572230805) (lf 9298023783451228373008) (lf 121506572230805) (lf 121506572230805)) (node (lf 57729259986953) (lf 900825483422728236) (lf 57729259986953) (lf 57729259986953)) (node (lf 16980517101) (lf 1135020364117213262) (lf 16980517101) (lf 16980517101)) (node (lf 3506491) (lf 846758100785922068) (lf 3506491) (lf 3506491)))) (node (node (node (lf 2617368583) (lf 3424633) (lf 1098981670956531768) (lf 2617368583)) (node (lf 33538124898317) (lf 7600878297068635340824) (lf 33538124898317) (lf 33538124898317)) (node (lf 6241820741) (lf 9298167915131978907694) (lf 6241820741) (lf 6241820741)) (node (lf 16577781975) (lf 891794096455729172) (lf 16577781975) (lf 16577781975))) (node (node (lf 18143082815497) (lf 1008913531800387648) (lf 18143082815497) (lf 18143082815497)) (node (lf 35737953558553) (lf 1116978477548273692) (lf 35737953558553) (lf 35737953558553)) (node (lf 9224371956933029609626) (lf 7379535399074901999670) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 1056879) (lf 1098999263142862940) (lf 1056879) (lf 1056879))) (node (node (lf 7896026202252887867526) (lf 8264843985735028801552) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 11806208975238779568160) (lf 8265105201110486532124) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 7315693637) (lf 8265069192104676802624) (lf 7315693637) (lf 7315693637)) (node (lf 3457297) (lf 7231889365801174908940) (lf 3457297) (lf 3457297))) (node (node (lf 8117414157133615890572) (lf 8265105194513416765456) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 14698504331) (lf 1008919572671741996) (lf 14698504331) (lf 14698504331)) (node (lf 16040714415) (lf 1080983764853276756) (lf 16040714415) (lf 16040714415)) (node (lf 3162439) (lf 9003074038853966594068) (lf 3162439) (lf 3162439)))) (node (node (node (lf 2885787659) (lf 3539327) (lf 1099008059235991608) (lf 2885787659)) (node (lf 1433745) (lf 864774696976515096) (lf 1433745) (lf 1433745)) (node (lf 5839052823) (lf 981886979388424244) (lf 5839052823) (lf 5839052823)) (node (lf 17181909236) (lf 93462716678186) (lf 17181909236) (lf 17181909236))) (node (node (lf 5570453523) (lf 1117002671837872200) (lf 5570453523) (lf 5570453523)) (node (lf 102816351084699) (lf 927827290380206108) (lf 102816351084699) (lf 102816351084699)) (node (lf 15101305051) (lf 963870381587464246) (lf 15101305051) (lf 15101305051)) (node (lf 2023663) (lf 846758097832804360) (lf 2023663) (lf 2023663))) (node (node (lf 1269787) (lf 783705505637187600) (lf 1269787) (lf 1269787)) (node (lf 1728707) (lf 900815587817930796) (lf 1728707) (lf 1728707)) (node (lf 62129454243913) (lf 927851480038883400) (lf 62129454243913) (lf 62129454243913)) (node (lf 3473695) (lf 9002857861673805905932) (lf 3473695) (lf 3473695))) (node (node (lf 1269911) (lf 7084252369413516525592) (lf 1269911) (lf 1269911)) (node (lf 1695823) (lf 1135039055815114796) (lf 1695823) (lf 1695823)) (node (lf 1990771) (lf 9150593986731289870426) (lf 1990771) (lf 1990771)) (node (lf 3227987) (lf 1062952873400696870) (lf 3227987) (lf 3227987))))) (node (node (node (node (lf 155659) (lf 3490145) (lf 8707746001783609655338) (lf 155659)) (node (lf 12953329821) (lf 1080947480969183256) (lf 12953329821) (lf 12953329821)) (node (lf 16175079625) (lf 8264979110216524578862) (lf 16175079625) (lf 16175079625)) (node (lf 66528305913909) (lf 107758515421192) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 9887580933094851559428) (lf 107212853379100) (lf 9002920942854914785348) (lf 9887580933094851559428)) (node (lf 133053390676114) (lf 1008889885857841176) (lf 133053390676114) (lf 133053390676114)) (node (lf 8120967253) (lf 1135017065582231604) (lf 8120967253) (lf 8120967253)) (node (lf 68727329366109) (lf 134153237332024) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 83418980840616371656237074) (lf 1117012567442522202) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 68723839311925) (lf 9297996768450533867548) (lf 68723839311925) (lf 68723839311925)) (node (lf 12987084341976450695200) (lf 8265042167208377647162) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 17249018097) (lf 107756703383560) (lf 17249018097) (lf 17249018097))) (node (node (lf 33537050976269) (lf 7896026197850478526480) (lf 33537050976269) (lf 33537050976269)) (node (lf 118211393151111) (lf 100061195714604) (lf 118211393151111) (lf 118211393151111)) (node (lf 1941613) (lf 9298140907827865796680) (lf 1941613) (lf 1941613)) (node (lf 3506479) (lf 801722104512135188) (lf 3506479) (lf 3506479)))) (node (node (node (lf 4630618117) (lf 3285391) (lf 7305793456577180106802) (lf 4630618117)) (node (lf 32438747504683) (lf 900803493190074392) (lf 32438747504683) (lf 32438747504683)) (node (lf 1089990970752647314) (lf 981880382318870574) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 8121147479) (lf 945832893937762316) (lf 8121147479) (lf 8121147479))) (node (node (lf 5301723147) (lf 136352529055796) (lf 5301723147) (lf 5301723147)) (node (lf 30239992635415) (lf 9298275989428408090648) (lf 30239992635415) (lf 30239992635415)) (node (lf 67626206978123) (lf 1117010363385823284) (lf 67626206978123) (lf 67626206978123)) (node (lf 141304224653501) (lf 909835982755938374) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 5838675991) (lf 7895891089861657165840) (lf 5838675991) (lf 5838675991)) (node (lf 138551150198940) (lf 9150485866255372320796) (lf 138551150198940) (lf 138551150198940)) (node (lf 1925351) (lf 9150666026733141884986) (lf 1925351) (lf 1925351)) (node (lf 3350935) (lf 1098986069003108360) (lf 3350935) (lf 3350935))) (node (node (lf 103914654638229) (lf 8265042144118633463824) (lf 103914654638229) (lf 103914654638229)) (node (lf 7047028745) (lf 1008911876090232876) (lf 7047028745) (lf 7047028745)) (node (lf 7584211051) (lf 8265123242996786741326) (lf 7584211051) (lf 7584211051)) (node (lf 3408193) (lf 7453367392674450538516) (lf 3408193) (lf 3408193)))) (node (node (node (lf 108861718642823) (lf 3375485) (lf 990899676335603768) (lf 108861718642823)) (node (lf 1351112876580225036) (lf 8855256894083166552088) (lf 1351112876580225036) (lf 1351112876580225036)) (node (lf 5704818709) (lf 864791188308672564) (lf 5704818709) (lf 5704818709)) (node (lf 2039929) (lf 105013293416468) (lf 2039929) (lf 2039929))) (node (node (lf 1224996691971784712) (lf 927851487487967304) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 66524816023605) (lf 7084333436405832597532) (lf 66524816023605) (lf 66524816023605)) (node (lf 68725987057755) (lf 7600923349557583544374) (lf 68725987057755) (lf 68725987057755)) (node (lf 1007711) (lf 134148204068959) (lf 1007711) (lf 1007711))) (node (node (lf 1677910025) (lf 79168327221264) (lf 1677910025) (lf 1677910025)) (node (lf 11806492703664705568800) (lf 8265123215508996046876) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 16443547845) (lf 1008911876090396736) (lf 16443547845) (lf 16443547845)) (node (lf 3293461) (lf 6936777489418304241676) (lf 3293461) (lf 3293461))) (node (node (lf 221207) (lf 8265123208911926280208) (lf 221207) (lf 221207)) (node (lf 1810635) (lf 136347495596076) (lf 1810635) (lf 1810635)) (node (lf 70926084186217) (lf 1135030259721961556) (lf 70926084186217) (lf 70926084186217)) (node (lf 3293511) (lf 846774590507466790) (lf 3293511) (lf 3293511)))) (node (node (node (lf 9597722763) (lf 963877532305375248) (lf 8707746011679214305340) (lf 9597722763)) (node (lf 1974417) (lf 9150449835259330035736) (lf 1974417) (lf 1974417)) (node (lf 1108007568553951430) (lf 1135009369000722484) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 8389615707) (lf 990885382885965866) (lf 8389615707) (lf 8389615707))) (node (node (lf 14161191059) (lf 1008919579315667022) (lf 14161191059) (lf 14161191059)) (node (lf 9224227824150620029082) (lf 1008892084880834588) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 14832853149) (lf 1116992771199762486) (lf 14832853149) (lf 14832853149)) (node (lf 9445859000902036996286) (lf 1062930883167813640) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 6107127827) (lf 9297942718657935556624) (lf 6107127827) (lf 6107127827)) (node (lf 11953940559313576148996) (lf 1116988373152940076) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 13282160193960349040712) (lf 8855365006862502707272) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3211559) (lf 9002893890470824935436) (lf 3211559) (lf 3211559))) (node (node (lf 1564823) (lf 8043483061248158040088) (lf 1564823) (lf 1564823)) (node (lf 13893198023) (lf 927837185984856110) (lf 13893198023) (lf 13893198023)) (node (lf 8255332403) (lf 9150666047623862812768) (lf 8255332403) (lf 8255332403)) (node (lf 3211609) (lf 1098986069003108390) (lf 3211609) (lf 3211609))))) (node (node (node (node (lf 1204357) (lf 3195235) (lf 9003074050948594499626) (lf 1204357)) (node (lf 15100813465) (lf 6715398552731947221016) (lf 15100813465) (lf 15100813465)) (node (lf 1728595) (lf 864786791604420654) (lf 1728595) (lf 1728595)) (node (lf 112434528969722038816768052) (lf 134148203995144) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 9887652997286160605188) (lf 100060054863916) (lf 8707854102468317904964) (lf 9887652997286160605188)) (node (lf 33538661834773) (lf 8265105198911463276568) (lf 33538661834773) (lf 33538661834773)) (node (lf 8120868889) (lf 1008919572671742004) (lf 8120868889) (lf 8120868889)) (node (lf 114852675792889672658288700) (lf 990895278490615868) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 86321931657363) (lf 1117024662070427760) (lf 86321931657363) (lf 86321931657363)) (node (lf 33538661785629) (lf 7896071240443822080028) (lf 33538661785629) (lf 33538661785629)) (node (lf 843877) (lf 9298086856935755857978) (lf 843877) (lf 843877)) (node (lf 17248821441) (lf 120952453529608) (lf 17248821441) (lf 17248821441))) (node (node (lf 85835946946058649289785356) (lf 837748701165731856) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 8486466154191170060422) (lf 864793387331960876) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 62129722662957) (lf 9150666034429723279432) (lf 62129722662957) (lf 62129722662957)) (node (lf 3326259) (lf 945837291111645204) (lf 3326259) (lf 3326259)))) (node (node (node (lf 13221601413) (lf 3457393) (lf 1098976173398753330) (lf 13221601413)) (node (lf 90068884532266470469812234) (lf 981868287690702872) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 7852433491) (lf 1135002771931168814) (lf 7852433491) (lf 7852433491)) (node (lf 7986667575) (lf 1062926485121916940) (lf 7986667575) (lf 7986667575))) (node (node (lf 9731956871) (lf 837769590745808950) (lf 9731956871) (lf 9731956871)) (node (lf 93696104730989123407757334) (lf 837755296490553372) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 121510733439179) (lf 1117012562409111604) (lf 121510733439179) (lf 121510733439179)) (node (lf 139104127525053) (lf 1098987168514957382) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 10268893319) (lf 9150269686876188377104) (lf 10268893319) (lf 10268893319)) (node (lf 516151) (lf 8265069172313467502620) (lf 516151) (lf 516151)) (node (lf 1925315) (lf 7896107289032050409536) (lf 1925315) (lf 1925315)) (node (lf 3293449) (lf 134148204068872) (lf 3293449) (lf 3293449))) (node (node (lf 121506572181645) (lf 8265069165716397735952) (lf 121506572181645) (lf 121506572181645)) (node (lf 12175328519692063694914) (lf 927851479636181036) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 7449731119) (lf 9298167932724164952142) (lf 7449731119) (lf 7449731119)) (node (lf 3522881) (lf 8707745989688981749780) (lf 3522881) (lf 3522881)))) (node (node (node (lf 40133315338245) (lf 3473789) (lf 108858631045176) (lf 40133315338245)) (node (lf 1433647) (lf 7379535382582227583000) (lf 1433647) (lf 1433647)) (node (lf 64327672045589) (lf 1008906378532012084) (lf 64327672045589) (lf 64327672045589)) (node (lf 8121131065) (lf 105015306240038) (lf 8121131065) (lf 8121131065))) (node (node (lf 1319057) (lf 963880284506996808) (lf 1319057) (lf 1319057)) (node (lf 33539064487979) (lf 8264925057125391384604) (lf 33539064487979) (lf 33539064487979)) (node (lf 68725718605853) (lf 9150449851752004452406) (lf 68725718605853) (lf 68725718605853)) (node (lf 2105595) (lf 76969572139016) (lf 2105595) (lf 2105595))) (node (node (lf 3825410057) (lf 1008885487811002384) (lf 3825410057) (lf 3825410057)) (node (lf 1153027620231151776) (lf 9150593952646429409308) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 7986815079) (lf 8265105220901695832128) (lf 7986815079) (lf 7986815079)) (node (lf 3391773) (lf 945832893065134092) (lf 3391773) (lf 3391773))) (node (node (lf 516111) (lf 9298167898639304491024) (lf 516111) (lf 516111)) (node (lf 1810629) (lf 1117010363385823276) (lf 1810629) (lf 1810629)) (node (lf 1657395039200723052) (lf 8265123247394833252438) (lf 1657395039200723052) (lf 1657395039200723052)) (node (lf 3244363) (lf 120952453529638) (lf 3244363) (lf 3244363)))) (node (node (node (lf 11476787339) (lf 878307490654584856) (lf 909830485801779260) (lf 11476787339)) (node (lf 32439150206995) (lf 8265042148516679974936) (lf 32439150206995) (lf 32439150206995)) (node (lf 9076798001593970114710) (lf 963875879145439284) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8255135803) (lf 882810542271004722) (lf 8255135803) (lf 8255135803))) (node (node (lf 14161240211) (lf 123151745450019) (lf 14161240211) (lf 14161240211)) (node (lf 35738222026805) (lf 7084369465202851627036) (lf 35738222026805) (lf 35738222026805)) (node (lf 139103322218653) (lf 9150593966940080570422) (lf 139103322218653) (lf 139103322218653)) (node (lf 8658067553) (lf 93462246801416) (lf 8658067553) (lf 8658067553))) (node (node (lf 12550643867) (lf 900799095143563280) (lf 12550643867) (lf 12550643867)) (node (lf 1026930679425286276) (lf 105557411659820) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1925227) (lf 981894675970031688) (lf 1925227) (lf 1925227)) (node (lf 3326247) (lf 1062926485121990668) (lf 3326247) (lf 3326247))) (node (node (lf 2214830105) (lf 9297861658262689251352) (lf 2214830105) (lf 2214830105)) (node (lf 8781650092016033906830) (lf 1080959575597154350) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16443662547) (lf 105012755791880) (lf 16443662547) (lf 16443662547)) (node (lf 3440987) (lf 846770192461004842) (lf 3440987) (lf 3440987))))) (node (node (node (node (lf 1204363) (lf 3342691) (lf 990889780730855474) (lf 1204363)) (node (lf 352291) (lf 783709903683698712) (lf 352291) (lf 352291)) (node (lf 102157552558725185994768402) (lf 8043681231726390607918) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 1135043461982863588) (lf 801717705861644300) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 10537279629) (lf 95663149309998) (lf 9003074065242245660740) (lf 10537279629)) (node (lf 64325524332597) (lf 8265123213309972791320) (lf 64325524332597) (lf 64325524332597)) (node (lf 8120770585) (lf 117653516222516) (lf 8120770585) (lf 8120770585)) (node (lf 139105067245805) (lf 909834883244310596) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 85772108734610) (lf 6420151563962208682000) (lf 85772108734610) (lf 85772108734610)) (node (lf 106115557187741) (lf 9150449837458353291292) (lf 106115557187741) (lf 106115557187741)) (node (lf 942183) (lf 1116994970223018042) (lf 942183) (lf 942183)) (node (lf 3195139) (lf 882808885621522440) (lf 3195139) (lf 3195139))) (node (node (lf 85837127663780156267462668) (lf 864770298930003984) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 57729259987013) (lf 1008908577555300396) (lf 57729259987013) (lf 57729259987013)) (node (lf 13429734148749317144620) (lf 981897974504915022) (lf 13429734148749317144620) (lf 13429734148749317144620)) (node (lf 3359031) (lf 1098959680723943444) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1105927) (lf 3277173) (lf 945859281344233528) (lf 1105927)) (node (lf 128655344124075) (lf 1134990677303001112) (lf 128655344124075) (lf 128655344124075)) (node (lf 51132995624981) (lf 9298122879135705120814) (lf 51132995624981) (lf 51132995624981)) (node (lf 16712130775) (lf 81370236256276) (lf 16712130775) (lf 16712130775))) (node (node (lf 13892968591) (lf 900827140743299136) (lf 13892968591) (lf 13892968591)) (node (lf 135252682399894) (lf 85767544471580) (lf 135252682399894) (lf 135252682399894)) (node (lf 120410684874907) (lf 1135030259721961524) (lf 120410684874907) (lf 120410684874907)) (node (lf 9445872513899808129212) (lf 1062960569982378058) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 14429642899) (lf 702640710196887568) (lf 14429642899) (lf 14429642899)) (node (lf 1564855) (lf 1008892084881096732) (lf 1564855) (lf 1564855)) (node (lf 7315726437) (lf 9150485886046581620800) (lf 7315726437) (lf 7315726437)) (node (lf 3260685) (lf 76969572352012) (lf 3260685) (lf 3260685))) (node (node (lf 8117288054694580748428) (lf 1008885487811330064) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 99740291233317385788735498) (lf 1080973869248479276) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16040943823) (lf 1080981565829988436) (lf 16040943823) (lf 16040943823)) (node (lf 3227973) (lf 8707809040083765051412) (lf 3227973) (lf 3227973)))) (node (node (node (lf 9740205143286557491204) (lf 3383707) (lf 120953259130936) (lf 9740205143286557491204)) (node (lf 11745452175) (lf 9150422813661565763608) (lf 11745452175) (lf 11745452175)) (node (lf 5839151175) (lf 864793387331960884) (lf 5839151175) (lf 5839151175)) (node (lf 140754200477940) (lf 107764957872166) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 3422724115) (lf 1008916280780783688) (lf 3422724115) (lf 3422724115)) (node (lf 94905178124558541550600218) (lf 819740897712701468) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 68725718556701) (lf 9150485880549023481910) (lf 68725718556701) (lf 68725718556701)) (node (lf 2105535) (lf 76972793364488) (lf 2105535) (lf 2105535))) (node (node (lf 87971199107220) (lf 783705503489703952) (lf 87971199107220) (lf 87971199107220)) (node (lf 680003) (lf 95661001654316) (lf 680003) (lf 680003)) (node (lf 16040911047) (lf 9298167925027583557696) (lf 16040911047) (lf 16040911047)) (node (lf 3522845) (lf 1098955282677432332) (lf 3522845) (lf 3522845))) (node (node (lf 1319063) (lf 6420169582758764707864) (lf 1319063) (lf 1319063)) (node (lf 1810573) (lf 1080987063388209196) (lf 1810573) (lf 1810573)) (node (lf 1974511) (lf 9150666042126304673878) (lf 1974511) (lf 1974511)) (node (lf 3359055) (lf 882808885621522470) (lf 3359055) (lf 3359055)))) (node (node (node (lf 7453250302387237781643) (lf 963877532842246168) (lf 8707854098070271393852) (lf 7453250302387237781643)) (node (lf 92487031319406406334308386) (lf 927825091759816728) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 5839167513) (lf 1135012667535654964) (lf 5839167513) (lf 5839167513)) (node (lf 16980598971) (lf 105015977410616) (lf 16980598971) (lf 16980598971))) (node (node (lf 46730922074131) (lf 136352529055828) (lf 46730922074131) (lf 46730922074131)) (node (lf 33539064504365) (lf 9150404801462079504412) (lf 33539064504365) (lf 33539064504365)) (node (lf 778331) (lf 7379562422871689527354) (lf 778331) (lf 778331)) (node (lf 8658034753) (lf 93465468026888) (lf 8658034753) (lf 8658034753))) (node (node (lf 12550627467) (lf 981863889644191760) (lf 12550627467) (lf 12550627467)) (node (lf 98531217821735768226848834) (lf 117653515960364) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 7181262891) (lf 1135017065582329928) (lf 7181262891) (lf 7181262891)) (node (lf 3309867) (lf 81367618863124) (lf 3309867) (lf 3309867))) (node (node (lf 2214797329) (lf 837753097467297816) (lf 2214797329) (lf 2214797329)) (node (lf 1695889) (lf 7084369475098456277038) (lf 1695889) (lf 1695889)) (node (lf 16846315731) (lf 12818104328) (lf 16846315731) (lf 16846315731)) (node (lf 3244381) (lf 93465468141610) (lf 3244381) (lf 3244381)))))))
set_option maxRecDepth 524288 in
private def p28874 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4e415e5183886e11442268fb0885b0d9c216518182d2066a8bfc445212145f60fe881303361d7e3dc875ea2f705c433b8419096545e633f82ec8333023487c8198a2ef125c247847d152d16e62dd85b90a7545d619f81390571211e4248846a2e73ee421c9094a2e33f0c84c8443214945be36c86e10d7110b6301842c9a0b341458f8b0d05f22b1a8b6c5090c8e0e2423a442d81f210b28b5c3b307de0e62682cd0517660bec5d1516980661c728b3c505042e1c2c28a42ef867a0bba8b2c2170a29458e7b7820b03ce07028b0c0ef085d0a0611082809a0b0c141888d04a2bf0d9c077842ca2bb19fc177515b8e1a0d5a8acc367085943de2ac80450ae2017c412c8250e6f201439b4787a1ee1e1a8abc0ab04b90bc619e82f0a2ab0cf433f82f0a2a705dc0e151518b1a01f4121514f8de6183434b514d8aa208928a5c5430ae145262e285c10a75129622f84a486db0d641b65147843e019c11b477984961de28a2d0bf0765450e4ea808d16ad450624f8d80a27f122c24284891b2544f64fa8937011a284289dc15702a63ce289cc3ad0a860dc21f8c3f1079544de77b81531f0d316e52191372272313c1698c5aa2730b1c1658c7ca26f290c51e8a29059228b289ac039023544ce37086d70cc944c637a8696a25f04ec239512d805e4492895c1dd2253079c0ae5127867a17d42fc82eca24b151c1b947798a8e15ec1ac821f00ce00bc11b877906e51f0e40287c2a24707740f38162a2431544310474f900a1d3a88fc0350449447635a86228ef71f143a8c7ab0ea11dc6085819a8e8f0cec38b821906ad18d638686be8263081c38084fd0b6a0ce405582d5100e203442f88390ec21e1c42e8747106e446c12e80cd019e175c2ec822d0ab6010c03380270af614fc11b877f0ef62014421872910321dc40088525045604c431a81db0daa059c33482f0a23716d419c80ab04b54466428885310650d3637b833304120c4c1a651178b6a16642eb51158df20d2a889c4fd0e02143a888c5450d2216823c9c15308a204420b2c84b0f2505860b081df02c910c607c8430856b0cdc15a510f8e661ef286ec33321b94436015836ea21711e42428a94a213217c3c3510789fa143c0cc91059012440e4298756a203085487fc13b02c543f687b87dea1f719ec33c853aa1f3074406650f38cfa13c435f50e989fa082486e850f21c71ed4407c811101d4376104834ea19f04e410a8162a11f19dc0b882dca11b141c19e86890ddd071e30180f9051907160e281dd038d3e0e2928f830b41412e14d845901be044a7f7c55d00920e127f6c21302c51cce42687328ccf00cc0da81228cc7199c36c86629fd71c2435c4faf8d1e16827c1c829109620527b7c20b02bd3d0e05181a3035a07ca730c36f0b4220ae3df87e9908620aa3bcc7e90ef1397e325814505791f4e3e987e990961eea3e7c549006211641b947778c960514239476f8d2e033c42888530e891d36417874c8e771f4c425873a824b19f4262411f824a005c08f471d80e6028a343c68705d9015e07580e903e5001e02b80ab000e1c741ed90dd004a0894015853d0aa2153484f90530caa3fb42ad90f30edb15c4390cf6f0ed91c768748f42800f02ac02b8055015a030c0528007219d1b0e28585c707ed1b060d181ad01361dda004c6c10dae1b0a003c00707b600ac014800900061c741e98faf0af20eec3ea87210ede43cc7c1471d804a1c741124777a18e07ca38ec55100560024001871d07a6423c2bc83bb0faa1c843b790f31fdd1c76012802b0e3a1fa40d181b5035a026c3bb850b07f214b472f8fdf1faa07cc14f8135145d1dde2968e611cbe3f7c7ea81f3053e04d4518471d8a7e0024001855b21e61db43b7871d0e4220843ea85710caa0f4c871904a800f0f6c003472f8e5e1dda113c8050f9d001e0128225005200ac7da8009000614ac1e99051211a15e41dd87d50e421dbc7f580070002089c15582ad0c5240c2867c0ab21d2433a87bc85f106143d642587d2a19f015c7a1c02b004e3d0c86747c78e3a1f1a879c0070002156c11450f18f8e3dbe42588209e873dbc7a150ef90961de2876c0a3003e048a395c7cf0ae21cac41250eb827607ca3f4c02b00520094051801f1f06009409147278e4e1fa2874c02521c9208e3908822a1cf15c428f86128f2b1c9c3ca47c98e421f22872c5530449438e2bc83ba9edf0004003855b04521db438e88210056009c0128f53044a14f42a885710caa3dba3f3c7d710861f9a1bbc36106ed433e013802b004a433a870c7d3109620a286fc6f50bb1437601590dd004a089286ec5530a9a426a86dc0ed02451f6e39587daa1b31e1441c875aa1af212c3b6508d8aa6423286ac8430ef5434e2ad8570a1a303bc09150cf844a154c7b550cd81a2432e40690c990721d1a863c13f0286008a862c141027a008a09ac137026a008a66bc0ab019d075e0eb81d10ce20b7c34c87a310be213a528c333069918a6076828c8c4718a429586229487294466b82d1058a290a66bca5119ae0b0c5374a51859e0b041668a50a187124424784791535430617f8d009377270c4df8483137542fe1cb83f9073142f607690bb8bf20a3285cc1df03ce070a85bc20b0272058a85ac1e103d2070a859c6df0dae05dc17750b18066048a857c435088e3ef2856c2090695) (ReplayFast.packedGroup 6 0x26145fc808d0e0a47ba89ccaf303fa47fc17a9139130a099c135832717f231f433f85b5238e46ec3da84cb09a21f8c65b91e90306326c26380b3240f0ed41f5513995e61c048ff81fd05ea481c26584d1196e19f49058c7d170e023489c520ba3fe2bcc1328321170e2fe46369209811a4812903caf305ea44145c35139864e47b48f49138a40b02ac11780cd2236480e8848742a40302cc1f651ff95e633145c3833104d60994136898517f233040fc808d015616d437a91fd8b32441a8fdc4dd220947e60fd84dd237547de34484c8a20b07f404690dd220a20340e890c9019946e62d991b8a3eb10141fd8c8d193616cc8f9c0ad07da0e9c2ec51f18a560a328f7c0ab23db29448e080cca3d746c42eb51e98782479e0c184c6a3cb1a643afc75f10b5478e0b8867705bd47868cf80cca3bf0a1415c51dd82720afa8edc3c1098545ae8b5850ea1f343e40ce51d9a38229428ebc6f914a147560bc84c6a3a716cc1f544b58cde12d28e8c7ab10b1473e8d68c8ca39b0f04263510583fa44128e5d0f7237546ce66286f5170e0ca42cc86890bae131c2d991b2a3871bd48e190dca35719c442e85b5045e20c488487a32356096a0ebc6710d32075c427910904b547261e0911783061a2426346c78dce11d22edd117147917562ed86c70ba9471e0fd91c4a3872024406882f106e470a8e2c70314a1470e34c86cd0bad47063a487b484ab294412a91bf8f0a1eca8dec70514a1441686e91050339436686c824ea3771c1452890e3a1c6143a8dcc0ad07d546de41b85d8a36b136c65351b38782326a1bdc5b306f60fb28d8c7b7107946be38d87baa35b123465351ab83a20b7a8d4c16b0cde106425951a7819e02b41fd8c9aa34b143c8d1c80f10751d2e3a580cea3431f7c3a1519fa1921d6a8cec66f096545ee88c8698a2e707b40b1516b8d3220bc4045157a1ba432c0675139815a326a892c7c30ed1445e2488ca6a22b1ca43b450cda19a4372886c1db1039441e06685d70e971d2c41e50f789b2329a874c38708e9439e05680cea17f1ea440950ad81f2180c147504b802600740914faf8d2e151434c4131867a04c2360c5090d8106660fc81989e8700cc7a14e6186ca45aa1f8c36507e1219e1ac8e6090cb15048734863874e43da430c1fd220d217e8c191728f2700a43c9485d8dea445a429c5451f5d214619990e8909b13fc8bd484b805644e2424c33922ad210e199911490730d64892481186b24432402c031209509f6110827c869f0ccc1a7425b8672096a11bc21f046d08d610f8234877f0d741df450f89fa143a1bfc35b06fd0e161ad8384856f0cdc15b422b843a08aa114c21d0451097619c825c87770d741dd428384420a0a13fc22104fd1fe619990ac86970ccc1a5434986660d221a3c333068d1ee61b190be86df0d641b7436b86b20daa1b9c35906e510861af842087030d6c1c0438386b60e0a20ec35f083910961af8424883f0d7c20f44b589fe12d21f5c50307d51d963dc87648f6f1ee43db47a98f721ea23c8c7b90f211d2e3dc874a83b720440ed475d90221d723f1c8110fc51eae40887f88e9320443a440118f5600423a0c7ab0e811ce63d587388f2f1eac3cb4729900a1ca241bc839106d1f8641c87e08f1b20e43c6478590721e123f5c8490fd51e76424879c905f214c42847f590a61fd23d2c8530f491e6e429879a8f07214c3c1481b90be206a396c85f0e591fce42f87f28fbf217c3ef47a390be1e8a3cfc85f0f3d18e64178638907f20bc41f4801905e20023f8c82f0fe11ffe42187fe8faf210c3eb473d90861cf23f7c84d0fdd205642588148e37212c38d47e590961f9236ac8630da9211643386d4903f218436a481d90ca1b5240dc85d0da918e642286388a4b206c29248199032149240bc8170a49205640a85248ed7207c2924769903a14920edc76903b51d9e3b381da8ecb1dac0ed47618eca076a396c76103b5004639680108e531ca400847258e4a0042391c72300211c7e38f80108e371c6c008475783fa13f4287880910a61d5c0b4819b10a219c434b880710be1e8c14d82dca2f30fbc1e542dd866a0b7216fc33505bd12ce27f84b287d3140c1f443ed8a060fb21dcc35d07710ef61ae83bc876f0d741db442386be108a857c44f215d141e19e9178824b141c092515b8676456a8b2c50522c944be284912ea2bb0cf48ae516186ce458286ec2072225423e38290dc8863180c21847cf86b21f3a7f7c335211d1a1e1ad8fee8a170cf434342638682098a1fbc50b07ed130628384c087970d941e542bb867e0aea15fc33f057d10a61b3842885e70cf417942ed867a0bb2175c33d05d510ae1b3842a872f0d8c1cb44778a1211da23ac50908e911ce284847285730cfc15c42bd867e0af21ccc36307310e561b1839487230d8c1c8439386c60e4a217c367085d11be284846e88e31424238435786760d5a28ac5050a29132628384c8898b141c26244c38a0e130a263c507098d1dde28487769cbf0cfc72f519b8372047a3a9c8490ea546660e88196a32f3cfc7ed824b1f911d8e3b181daa32b00c41b851938ef60dc28c8c4d3194d1e8642487a0a31f05dc0de48418f8621028c6cfe71f96092c7a0518b84be462603b8240a30f1d3c42040bd8cfe19e414840b9817a02e4011437186b20dc28c2c33f0c82)) (q (ReplayFast.packedGroup 6 0x121453d52938932120454d529181ee03cc0f9528f893612446be528d8932123c539528b84020c3c37c82cd06954a2619e817703e54a1e0bc83c5098d4a1638085990cde133c34c524f8266493a941c22f23c51e963d287aea3eb47d41b752818b0a09028dec20923790b7e3d182dea41f13b4907527f82ee457293ec2c1132549ee2fc8624a4f305ac26a8770997b06040c18cbd05e149de33b9252a4eb05a433b84d105be490c0ce4a3d903628f287cc1f90e921d7487c5273815a07e4909d2132197432c06645db8e02081c2ed4c6d98da0332938c54b0c4149be021822aa4db162c121526b820a07dc0cd526983fa484a933c66f0d314996921819aa4c704f415c526181561d2c42e47e18fc2203292fc2751fdd49760768288a4b7051423a4789905e1e2292cc13b08e9495e26c91c283af08bc0eb516b8dee45aa92ac36706ca130a929c22f2236490416f5251845e446a927c637056906061e38181098d33162d987430e921f7c41d8cc4a49b1bd40fc8599249702348835249a342033a923c0cf233e066a922c75f0339490e3ae87a6a4831e943c451e582d219c48f2819ca38716648e151158086156c88a523f8066028a3abc4dd0ead48de09d90e8a46b05ac259522f9046205a910c16d05b9486604892178e821f128fac57123cf208c3de51cd867a48ba8dac311191946b62b08396a34f19f48e651398272057a87bc17909d6070a660c5290a6a189265ec241047a16348f34cb78a9a089264dc22d05e13236528819d18fb1d743da4985815a0332360c5510c49176e2d980ad220d104e407850e8823176c4c28411191a104c36049858bb610344c24b8782d22e1a579c7870bad05ce0b981750045261665e8af30412261463e4af395e632f25c3c30923e92bce2ed83ff19362bcc059913895e7176c1ff8c9b081232346608cb721ee2bcc106809f130a31f48de8b87246a4882579ccc10bb6102464683ff193643dc579898518fa485c8de50f78b661c043da87b30fc620dc662c3ed074617624c2c26b0bb7176c2058984995f05e40e14ca78bee457a636d0c90ecd2fe63ef8a3d9062175a4c2d1b50bb6084427a89850de214524c2c5db130a32dc51e8205243128f64c285db198246d427a8211196e469c5c38a3d04ca31f48e29237244128f613888af8e2e14522edc5db080e3234360d1ad1979176e65e8bf9170e33043808985040e46d491f90f7198a329c63e85db01021b040ef820b147a126c64683f9193602b406690c90f66423c2428c5b195e192c15f46c1899646d49208985040e46d41a080810142026c65b83e1001222bc0e086c123da0be4636915d0cfe42f435f90c50db20afa360c0a1115e029405686c1193632bc1fc84811919176e65e91b52486082c2ed5243996e32f491f84cb248646d2653d1b5196e083c386924507c243cc6535245899632dc921c1c3248305e4653523f97f22e1c6608701130a081c8da8cb7115e437440987b704ca31f491a885123760d3417c8cc518da05dc8aa823b247e02841f0914d001148fe33f817722ba42e48a9820b18b60afc14386d90c921afc2d4853aa47b0f9491dc54f0c492fe65c38cc1130a46d465b8bf904e2083c91d915b198948ee3808207244e43dc86e52278b6a02ac403880d2212432441b911b244e033291cc6d90dc21afa91bc703196e469c1f091c505f20c4c6368cc50e1619fc35f5235899613e48dd8313198948ce32186eea46316dc1f5522f8d060bbc916c5fd0ddd48ae2db825aa453083c8a952278496175a912c0390449488e0178094a443454c17c8c6ca43f02ac2da9106a3af0c548eb521da342033290dc0ab019946d68da8af2a427137437b850ea36b261465b91b5242648663a38c7ca427102c66081f90e06469c90b91c4a36b261465e921318fa46d490bc311170d47e618a91f8a42b08b488d51b5930a32f40fc91b52375484e0fc8cb704da09946608b8717f21c0404680ab0b6a481488380cd18da163c2cc90c9198a203433f90dd099618d2905c16923eb19c416f51ef8b0a08fa875c50921d5464637c91e8996f32dc8c851e994a21a648e7c82f0f5d32de2058cb6a323464465e51cb8232045c01151b3845e0b7a8c8ccb7080e473a89cc26717f132de8e58cc122720bd465b8325081a31f44c28703040a482a65bd1cb23de3314660913905ea32dc10291f518f932de6608cc50dea44e48e584f505ea2e1c2cc91e918fa0ca48e281770f5e1ecc41788370bae46cc3668cb723221a628f4ccc122720bd418f91e8a4230164067520ba38a469e3d988370f6a1f8c3a491a6a39732f48e591ad081232328e5ccc1197a472c4c285db05ea44e41928c7d04122e1c8dd84cb0e0205249058c9b241e329e65b84cd194d483e33e920d82f24732905d1c50f6620dc3da87e30e9216cc05683ed0bae17648f680cf0b2e022c43151ff841246ea8e5ccc5197a330489c82f5239609ac63e820923fe132c2678cb702f247148d891b2a3ff31f410482f52375472e6628cc1197a0bd44c2820723fe472c63e51ffa2720bd48fac31f170e47a663691ab04ca2fe289cd1e9198244e42058cbca3d344e465e91e923df10344c251e985ea2bcc0fc920b18fa471c3d988370f6a1f8c3a48703227232f40fc91a7a3ea469a89ccaf305ea07f489c8cc104da09bc1348b8718fa) (ReplayFast.packedGroup 6 0x1c1c32e538b841e0d5a9c3c16b270d4e260fe819aa70f07f40ce538585920b1c55353838bd60a02310c5f90c414ce699c8b3ea7030c8c35e537f8d6616aa9bec1b5023d4dee2428c9ea6f3435c398537781da4dd60198120a6e7010c2b8872104514dc60398240a5d7152c97547d18e721f4299fd371267e28e29b8c483093a28d29b7c7c306dd00de01b8376a6db193c312536ba2960daa866c20721994ba610f853f25d147c607691f124494da626e8dc4a297479c8a546138d1e184a8fac3a923e94d9e1ac845310a620ac89653658c1e374a9b1c01f02354d86076811aa48f07e4923535f875a204297cc3ad25f14d7615f828ca42f2d0c04689c2a4171614121418d805e0634063808e895f12c4257910ca28316142d547f781da0a3a1c1d2df242e20e2024c0490aba0e0a3d4cd75090a35e22f7c49d2281011e2f587510a920d6414d880501be186430b81f702d617bc141828109ae12cc184812d0fee1fec3d087a90eca0adc023920aa6b71f4c41c48538496214a990d3210f894d6603e858d079502c600d80a2815f02bc058871aa6af4cec97181bea6ab154488f535385c20ca29a8c2e1064d461e07681209547461c30c49ef93de4d4454f84dd15454d4626884d715514d3e2fc8626a45702cc9155345a68a143a3bdc77b02194d3625187ef8fde1ef29a5c7030b6608149a4d1b7069d4d1e38090dd268b468c2ec53438e060d228dbd1b70f65210e10487050cde133c18788432683473c34b533f891632aa99ec0ed226910ae077842a88630d9c218533b8a9a489227bc70b09ee4aa299ccb45099e2cf294cc68903060bc28f4c6f90cde47a22cfc5470b3d17be2f78671050527be4f7929913e11c3e3878664a5b7479c2b752d7a5b64b5a99bc04904514cd63a6873ea66714d412153318cfa1302048c06901214cbe00a824081cb0d7c07280650e354cb62ad804304514cae034857907754ca62bd824b228d4c9e33f86baa64b156c93753238ab20e9c2b853218ea2044294dc64b253512de25b9160a63f127c5ab4c8d83f6323298ec2ad1d154c6e07385f108454c662a58626a62f054c02f5315801e0a0a989c2fd16ed4c4637f834e80d74c440894047843a01ac0238010a6231d343e08372a61f1cbc3e2530d867a0cfc985c2890516005c29582248b3f0dcc415859ea6130b2c1698cd0a5cf0cf419f92e680b7010c0a8805aa4bb0cf419f925ca60f035496748538af6214a982c6590ae14c0e03483baa6034c0401580271c4d4c06706802f1bed4bfe2ac856ea5fb17dc8ac52fb80ce01a473582451d394be601587c50f7a1ce4411805f0596452a97bc2cb05a62e3297ac7a10ec1398e7318df6a5e7194c6be52f1808a017a977c5350c414bb6009801d02414bae3598626848b0cf41a0858d00fa0912917d22f0ae14ba62bd8814a5b7122c24e89c6a5af272c49b848513a9399649182c9124d398e1a0833b0bc603541384c7d98fa066a72ec15700bd0dfe2ac837e9cb301b42bf83bc9caf01a404a4e559ac20b2c66a4e3b867a0d0496a4e1b97660b1c5ca4dff867a0d048f74a2b8222461c30b41bb9caa38ec0dd8e5d1cae07bc19e81e3067637fc0ad8e5902a228b451582f913f506ee72a8e1b03de0cf436f81e303d60cfc375833b25ae06ec0ad8e59064e316c0df86b50cbd06ee372833d0dbe0cec88f83270aa206ec35c4e1b867a0cec73183291cc64b8c70d8e3b067a078c0f5833b1cba06f40c792d91caf0cf419f8e569cc738ec19e833f25b639747318e5785460a5c7328e5725cf17e41454e63a5c6386c71d92db1cba063c0f181eb037a0cec7318ae2a5b74b8c19e81e303d60cec35b92da9cc74b8c19e81e303d6397473181bd15c20be455952e38a9a447a731c33d05f60c445ba4e558072395465b8e629cab39549708e65067e0cf492e8e570dca1b7c19d858f25c6397435d82990d2231fc57a92e585f631ba971ce55067a0cec1934e55a5c20cfc19e925d1cae00e437286df06820cec11285290a9a08fc7318e5525c606e435c8328a5c7163c73286e5067a1b7c72e86bb05321a4416b8c6ea5c300e48a652df80ce025296ec3a906dd4b6e0df8326a5b32b8c57082fd15e94b5e19e833b06514b56039823ca5a70e9c2ac804507094b461cf855922954b3e1a0833b04e14b360778120a59728e451bca37099e28fa964cc51145e0b1c63852c78bee4582962c5b50bad210e1878842a5870cd4338881aa5834b0463882fd18c14b06181830f19fd4afe17e81330c6e09d416082b510861e7c3d652bd8e0647b610291eca45b2b94647830918c11806300922ca57719c434c5231816648c295cc13b02b94ade04f820d03854ad6021802b00be443c1b652b383061a2426240b78e22198205ac0b5016e008a958c71125514abe8e0834ea55b05a433882dca5571bdc267850ea553084428a4985840e26128f2c30923c9378e24e84851bc54a9e2d985d6a54b135c26a8dcea4eb07f493a42b7859604b431882b6a5474a8c831865721554a8e329865920cd450624584971b7944fe89f8aa714ee121c54b513fa27e45046ed529597c22ef424f8a0ca51b4a34549848d14f54a4e9499294a543126c24c89f4a527126c949529f8b66206a94ec5990d394a6e0a28476a533133c4fb52978cde45aa94ad2951b0a127453a52958906))) (q (q (ReplayFast.packedGroup 6 0x7f410189e6990f323c64484cf190d51eea3d83a9075e3c7aa3dd06d07563c92a3cc31b1ac951de24b848b1ae94fd65398a7508fa29ea54dca9b0912127c24a8dc095374fd4549847b153551d626884db1aed356626a8d58a8e7007c14753f7a7ee31eaa38c55f07210a5e14b9024a8df411c7c8829b203150464f3831b14e14a4ea08810b15251e6e3cd87aea27f4a4c89f5435a5ee50d2587c2f7061a0c3c587546d94d607dc58d546b85a60b3c5174cdf859e337a60ec49909063072a34c499090634da679c63119e534a60b581691a51519e186830f16b951962fc9120a8c701c403781f28b131624120546184ea493aa2fc07903e5360e6c18ddf0902365a6c1c4990906360aa2ec4831515516e4f8810b14714a3e9478dcd092a364aa2cc49d092e353aa2bc16b03b52fae1658beaa8ab162411f545389ce4aca3acc1690c1e042c9cb8759032d5146082810915f51c7601a871ca89f0c3493c544d89221234501540985862e322dec7e30f6916ee09c8fec803b085c20785bb0b7a1b6c37392590a2a502400e54498a6214d42e4543f859a1042a19d43315660bec5ba5433861a0bdc55b53ff82fe09023b0d3ff0ec10a1e37186e7050e512415e541f89be507aa01d4331422500c5f05433a86650fc5e5544b83721ae2a24c1e705e5511e1c3846ea5874b0c3388309109e1a5a932c501235219bc3fa881e8b874ab4184816924c916fe2e185be9f7f2b1418a8be69f6f3efc21a8fb6a88b0c6c55c5443a8862f045088495179d510ea21849f092e2ee2a21ca030926281aa20c6db0dce199297bc36706c611ba70dd2f71c3550fea199403140d50f6a1e8be109022f5aa1ec499090e2f4aa1dd43b090e11ec5e7543b9792124c5eb543989362f2aa1bc09713f6281c08589dca86b431c23a5433892e123c50646ed8bee189200ec391072a4ae400e86ed034e048aa18c179037d50be17e8671285b182c34b542b83fa2502a14c4ed098d509e19186baa81711d4a05846ea84b366c6bf860f191d508e305860d14655086337816b283f1a5c3af819aa83b1844208541ba8360b4c16789faa83728041688b76a8330c545615417820e067a8eac17909de131a278c4f123a9030600f801d01815056a0b941515e1505e0828107194950560848b40812f505404b8ab2a82b04140838b7ca2fb45f4287541386420a3a113c227266d50460a481052739503ea078d97092a3742a07c49f092e35eaa06c2d3058e33eaa05c13f085d1cce09693b48e3f1ccc38f540980260e52a03c4c7098205f48ac50e38e0a438c3fc5405890a36faa01c491093a2f3a80ac2cd058e2dca346c68d1035403e0a282be9e03405478083ad201d4cde2ae9336a80305ac9229266a117422c799839d1e59422e1d583a521154f9e9f384c68343042c0cfc19f039206829ffc7a127691e4e06f87928eaf1bdc3ab53fd93120b144ba53fba7f64ff449082c512454ff616582d112e14fee4c98411058624da9fcd3f9082231641658a3aa7f34fe416882c5149d4fe667d82c315554fde53682d11ac14fd6243849315154fce8318f1b075a414a9f8c4ed0d714fbe24d8a6ca7d34fa45558dd1092237ba9f6ca6f1aba12446a9510f83060bca030d10f00c14fae02193d68e43156c99687210add4fa69f48aa5091e2a429f4c49d092e372a9b2c60d26c94f9e0c18179065d4a36947928c8eb31e743ac53e58c6204b488640b1802602c29efd3df172a0b045d953e38e6e1dfa113c775044e1a1a9f0c2c913f94f7e16282cf17194f7624c8a028237015c08d53db96fa2f443068bcea7b3007c051409782122afa049c0970006024a9ebc02b00ba4f568878810a7a705dc17745d1906e17429e8c7c326bd4f3e9e7830f05ee2e929e7cb9706062ed29e6c6110c1e2fa29e5d37900b90a0e2f580df05054b6e96d836ea7934c3c99651f58a8647d21f8c58707e1219e2a388668c27151430952dd805e4b7294bc4cf252d4a7637a929c997b1a2465e51ab860e46aa3abc3030ead4eee22693baa18745dc8615395840e4e529c3c4d1270d4dfe2a5937ea78f00bc1b952a589a24a92947c49d251d4f1618e91faa377081c8dd51a989aa46a211ac24b046905060a082bea7870c448e352ad86124ab2943c4ef250d475e0fd91d6a1ef084487b51a789da469a9e0c21721fd4836277920ca25b0d64896484b86b2212a3fcc7050ff14efe194833102ee0bca9afc54326bd08d6033857b04694ef61d5844f06e14eee2a483ab06e14ee601c81b902454ede02b8122a4b7192c92d53b58c620ad29d9c50f0fc20fb29d8c1790989109e3408426a75f01341c953ad83ce077c0df442782f2109c27784c4a757157c1ca46ed8dda1b9c284814308ea4ea602581f2a74f4e9c246849b12594e9e494849113510fa605683e8a74b4e8c6ca8dcf092a2aa29d1d3a31afe124453e53a3891a126c54a42298ab608a29d0c601051d21fe43f853aa73f07ec102820112354e764fa810916854e6e9cd939d18ea0414533539d8216041c516539b93ce2b8c0848b14a733311405589d4a187430c55390c308fe376a9cbc275054d47ce2d980ad0f6a1ecc3a487e3106e47cc06745bf8b7e14ea9cac0ab219643728dac1fd0e0a46d2428c70510a14e4e2cc86f50bad4e4605685b307d922be10c88aea71f1b6c37186b8a71b) (ReplayFast.packedGroup 6 0x13fc27e868f09c1543628084fd02a610e4251950d2a2f1f943f655158a0613fc2bc83b686ff140c280837eaa271fc4251551180d20ee2a87c19109c5543627f850101c2107a8b6c3b90ffb43d43fe437586c20dd48b6550b808a0e02a84c659075e15d2a83c57907794be6013805ca4df156c02187bb25f2435c93750e5807a4392871c20921c51d8606e80db01be1d82a82c61b0c3a16fa806c33f0c821bba805c63f0cbd3bee805900d074e3beaa81cbc316f254063068bc0a84b191c23a526d85ca49b245ad425283a320c3068d7c915322a448089190c1e22d2454d41d11fe1834454541d8c1650722fdc5ff0bf61bba321c6430dde17fc23b54ff8bea17cc37754fd83f20c74046819ca9f7154431354f98cfe0bcaa7bc66f09a61a4aa7ac20529e70c4c528524b83f2492aa78d1030f5e0d1aa77c63d0c7614eaa05c6cd0d294abe10292af019d19e633e86790dc24e3430e940b071243eaa76c7070d711ade35b81bea9d7186c9c654e988d601341cb54e78c7e11d2a72c39128e2538e2b086eea99f4b04a6754e18aa60ddaa6fc7110a29535e08c8117068202e40f9817523952386a6b826511c10f2e0e181750795536e8a88262a5df0814a5f48e18422102c27a88e129ae13dc28a86db0a0a536ca698119022e4bbc19480b9251204d411c8262a9bb11f46c354db8422536689181c2a9af13d420588af081a09c2025c04b072553562da94769a030c0c1878d00a9a74eb40af54d1840a2942a67cd4105ee3442a5cc2050e0647cc52847878b6a175c3c3825ca8ef1beca3b54a7845e47aaa2ec4d308324292977c36506c214dc29685ab07c94ae695780cca183152c97785aa9737430495c8b7d05ee2e6a95cc30b05f23192860cba9218231d2470c4f50816084428288af0a2a13dc36f871107f6101447083630136028409a92b928ba012c8e548e18db2496436f809f0136028404094b9294e2384a66d4cb16f22e9c1878bc2a997532c6388313191d532e18583191a8123864709490a94f027c04d80a1014a5174a538134a97352e404f809b014204d40ae945d022e02e413854c988f623faa2ec09b28ba0572a59c5b3297d47668ec80d0a94f21ac05688ce91c321ac45f92bd11c1529605692bca5734ae49d7815ca92b149c29785aaa6272dd49898b88a80307e418e808d280152062c185aaa3d748ac91887e30f1d045638191eb0691043e08a8005021d517604f8f42a77b5294a404b1989b6133458c53bb80524ef296ec54325b9016e014805aa73b07fca4a52878df64e72399c2cb0e6548062db9200a01f00ac9dd44f18cfa13c2325c64b201d49fe3429286a28b0c8c93f44af89fe12ba6c2d4a9228935d66ba94a71b2611e46c250c387e64eaa2f7d0c30bde52cc6e645ef8bde5172a1cca0728722ee2a53cd75091e529a6bacd791afa120c6ba54c7940e2f2c2428bc8a98b11e42488a08a3070e1c92d485f90be460c22784351f815016a028dca8fff353c58a84d11a9912fe3ff87be80f701ec25f8184a80b501454894c388f22a62a02c4912809469638091a50bad46c68d894baa98347fc5d354af974e21445de4b99a95e2e62a5fd1b1238952b676b83ad1ea53b7676e839f1dbd46c68d894aca97b10e422590a487771f4c1dd54b9a97223fc23d8908a973121c24988f2a94f11f46c054a19b0211fc53b53458e024d12a4fc2c9148d524609a816280c3204401580608c07180ca484b9997322c6a67fd1ff14010bee17d8b11174e0c1467f546da94e51b270dce1b140146de38191b7238d1f863f092309733340c1828bae85f7527c18882fb1731527e55d82f91609520e1658ccea7c3386c9f08a10a8fb05ac0b48d0ca8b3520ca5053eda7da5164a5c546da8fa51b2a41c2d3290551de2b585d8a7eb2a6c9fa94771afa11fc6c25385a70a527c1698a4c9f7b3ef42208fb2a71305ac2689388a51f4a349478a77151e124c55354bb8e060d3a679c62f19e552e6a5c8a6aa347468c2ea4f7187423dc2a5cc48f14cd52de947928d14d552bea578b0b05f22b0aa5ac1531f2152ce6e08485152552c6508849b178152be18882fb173d45de2f7917728bb517454753ff8a0e4ffc8ae54ad8e06175aa55cb2b093a27a29eed295093a4f72a54c36306c20ecaa53d47d040207ec4f854a5a94a0bf418a8b0aa94b34b417d8b58a94719bc0b584d70965528657f82c713e942fe93490bf170d527e9c28cf6a9172abc1638cfca76b1b9ca4546218a961882921c3011fde490c93c42dd8996454a03fc1e703da01fc09a41cfa76a073c16e549d934e0c6c4ba549b83be14528b6d16d0a75526618083031641525e18d8d2ca92b08040fb8940a9270f7c457519f905e1a4a064d19f0191521ea438a62a92303e421753fd89d21ae293ed27d27fa26941688926a7fb0b341678936a4fb10444ba82d31241399673293fd1349399673282cf059225c2732d27d0821264e4c98e6505a60b2c4c44993934a24dc1638992a91f1bdc9d9548da91a0c3c18a893ea91b252c1868986a9170fcc92c528f82924a34947849f092e35e2a44c49d091630e296bc14925ad521e1688c70a90b0c0c58252ff873e4bfaa41c9e70592278a1a5c6ff0695520658d8d030612357aa3fc0ef02394e7637e86ff1ab54a4e949939ca81b293c1648a6c9cab503472a547d8412)) (q (ReplayFast.packedGroup 6 0x21a41bd88772952105244cc36306ce222e09d847090ef1014aaf88c1119216cc05688bf00b221dc470888b2ac623349268898aac7085c462c70b09e614521bdc8c910d22314380837b118d232e10b94de918b21a4464955f118202b41b0836306f6231c10380cf198a0ecc45f437baabe23042d980ad2ac6033c20287430e9222fc3ef883b06f651dc46288cb2acb18fc97b556383f207fc44588e110ed558618492baaabf171c1b18365017e0fdaaaec367091a1254249847b1106244c9198904a4ab05e492a555ba40648aa361c49d090a1b0c47f863f11e51b0e24292f711e517fe05f86c2885317fc21452e5862a39da587ce77161e4b92a18c20b2861441e24c848d1aa51ab64fd849b16f112f637784bd220d1a9635686a50ddd5566aac849f093228e2aaccc89093a28baaabc499194555560fe84d122f9554e26e81fd22d5554637b95508b0716042c186eeaaa302cc2dbc5b72765553e2d980ad276555362a5954b8bee189a4a5c31112955526a0a89f3021628eaa2fc7070cc9293e527945f058e0b0c63d552d89223762a89c61b0c3a14eaa6bc7130ad95266538830314a9517e51d82c114d930161618c04a8af082ca6b815ea64f1c34993544ba09a10dc82a4a4f98b2293c1668cd4a80f3ee42248fb2a7071ad4a7d53158ac218fc1cc52fba5c2198a90cd12d005e486297ac03106dd4b662a4854320c949762a1855b25b5299e16e8a66a4930b5c98a8236a46b42b472f5233827618fc239520983fa134428742818bd60a541405193a326043a8a5c3ad22964d7a89cc21522711e2683387891ebd47662ad93049cbb010c72e441b808a0d7c3e3871b08364b4a8d1c3ef275d01f603e858d0481441e2fd842e8f9b544c3e647d18fa24bc2855c4190d9a48d2843c0ad03f60ccc28194bb26961ed4a2b9086a12719048ee50878f6620dc3da87e30e921c0c10292a70b6602b429f83eb019a15e404680830b424384a835009840a0c4404691d89d5747040654ea5825a4bd43994e9d82d20c240ce4e918e2654b2740c5290a6a189a73bd2d9161e52645814e6b98de31fc17c8b889c87114c9e34e278d160ca270dc509246538368a890e507c928ae2f480e11455072e236839881a3395455540cb8196072c0684ccb866e04b43b24cbd8df205ac26b8c8c8ee702b4924939085bb1dcc503826b125a0b744f5808d04ca287c6658a8f278a4e5454a827f1979332e1328a1f04d624b416e89eb011a07e43a3827f243629643a483211076217454a43c5878a501a65eca59099613441908cbd15192ffe2db948e97fb19fc31a42dd85ba1dca5cac5270a62189a45bc31923850b7630a8a9505ba2a4c389820f06ae0c7c5038a5904ca46ac50f4897a34643723c4c24b20050b765038615152a28cc18c94230de6083c135826d04ca24b45488a1f0f12296418f874705ba2a3a3c4c5990ce208bc34a878922351e56843824b2011073e18181ce8ee709b454842dd8b6a166405582072356441c913850f14b2020416e46e58e264e2a30ac20f064a456a03bc23d00ee517a2b6c6410cc909fe0fc920884fb3ddc32a8f7a84ef424c70d42458a8e150c2a490aa845706ec9868e771d4a3834740855b00860ab411587730f2a09dc122827d04fe037c2f58e4325c23aaa122c2451d024c3473b829526aa3aaa13bc24503763a942ad930d1cee3a041568e0d008608ac3b9879504ee4d547558295270509160dd8ea50ab64c3473b8e81055a3834021822b0eea1b9410e833f1c4e4c0497d88b704ee1ca41ae88971d3a08bc1228e6a84ef06ec752855b261a39dc74082ad1c1a010c11590d710421dcc41f86e50dbe0cfc375827704f6037c72192e11d56197c32a8541172a18548d5856c916f389c97d930103763a942ad930d1cee3a041568e0d008608ac3ba821d067a1b7c19f86eb116e1ca406f8e4325c23aac32f865519951b960dd86e5067a1b7c19f834106763a045fe930d1cee0ab45ff8b6105f23a4492e933b25c20ca4a258326a4bb383474081ef03c60cfc1a08e4302b6054450b4bfd9d0206ec0f7833d03c60cfc1a0833b17fa301c15682c71cee286492e815aa7c300b40c78094a1270d0c9f04fb79f6e113c21c9092aa8f08041028932a9c315ec2d042818ab60ab42b8882121ae0594115800d0501502e10f80670e354cd601e94e08f3f4cd4088479981aa48fa152c6f90b32502c08a41cf858a09d4338860d039e1e6415241cf8f3e1e8c0e745d38d2a1b342e9554589a621329bbd14502ee454c9bb81c0a46b135491a5543815631b2aa0c63f08dd54fe2748124aa7b13b40c0553b82763dbaa9cd52b0d2954de25f84e29c833a5c74984551c8149169228696aa6b041465155338d0214ec1e484c6a76317d42fb93b0aa5f060c8fb842d2a5d54c60c1952f8d120bbaa96c21506ad54ae42d87b714a143a631f90e8a3ef060c8fb468589fe13f46e246818d021a1429d437780760dda9b1c01526c554a628184fd1b41549e01a80a28007140c27f8002aa4b06443ec95239002138aa90c7c906fd547e01795110fa60dba2eec5dd0ddd0efe28184ff00da15fc1df551d8a0613fc28084fd1bae0e1c6d7551b8a0213f46918bd3060e37723fed5150ffa1382a8cc4ff09fa13bc27a8d8880071f2c3e387d70f760ee4001836eaa23140c27f951089c3) (ReplayFast.packedGroup 6 0xd22447c4dd10a1223622684372121222622484470866425226ac4d509be136c6f4488783fa07ec0fc89a0910b1c0c9a4488391063c7c1d3906c91070e841cf8f2490ff47cca5d487d80b24aba43dc54906e121de11782751fe521d627988ca90df1b8c35e486d875a4042435c7110cc91fee32082be8e3f0c7c9c546c3842a19b6386832106ad14e601593d48a6f19b433588168a5b1b8435e44618e3e017a1bdc20129750d9e878932286cb04149c44363861246021b0c16f2339047617582ed03ba1b5c1ab4021a33e202200cc01911320084361802100322264ab2886c80430d8c1b3801908e2077c1bd92f70db2145444c9565110621d4489401986f604741b288cb0a5a006429b8914803314b41bd811d06ca232c47d84611126008400c88c9121a13541b0453786f604741b288cb0a5a23ec23080210032230c1b0c12306c10d961b2887d080a14b444283648a67504c8ad452d86ca120423c853286cb23cc2308891023a0dec29c852d06ca0d9cac28905115e085c28a887729be1bc436b870b03f62424260890b0c3e240c18a84df0c1652f4a10436186f60d841b38463a15e3ecc21c909088c311841bd92b108c60dec958853708f211eca5488de8a6f0dec95888fb090214cea5488d488c30474230886b06f6495429c852d06ce1894299847d1226243c8b3891911525172299c8e111f5118608e87fb11c2241208ec37b0a7214b429b853308c221ec43f8905023a4ac4437411d90f6224429b85330a5a14e443f837b00420d8400c836711e6047408390af1f6622062198fb090f721ecac1487d90fa239c23e88d490fb121ca644879862a32f2437c909092e23ca252d44b089a10d482e4463a952118a233c20b225206f2210c4a508be039c2f8951708410dee1bd846710d61fec44c86c310db1244ac346c38d8621f2435c479090623fa3fdc8f3091e2422233c37b0a1a5594a54886b08c723ccaae88d688c3143429c852d0a6e14ccac188f3092221fa1bdc8870ff621bc233837b10f6132c27984e7080a240447a88d50cde05ac24388ff1d222204206840b07f621dc231886d11fa23ac19981fb0e0611823fdc46706f621ec29c802105ea4ee427984052af21fea437d29b08cf0decaaa837b08fa11ec233840511cd119e0c3886f06f611ec43d84f3080a23a4440846690df14e4010836106ce4ee49c1885e86f70dec44c886e86f714e429685370a660decab2889b11e50dee1bd957710f90dee43c890906f6225243cc4970926101443c488791f6221c48295651132244c24b8882910f221c47d847d122641cc3314887ab06008400c84f902460582442cfa51225220617a83151d2221da435c48108f223523fdc7fb08f6121c26588ff120213d427391851102236445d840d08160fec0b5866f066e04cc43688fd11d607e437a8461815a16cc23047fb8a0213cc27a84e711d2235444088d9235211f40b587fb11ce461445c840d07f60cdc099886b119e07e405687649103223423d888e90f7101443d887908f621f243dc47f0912235243ac4972b150dee1b192f70dce0d941b3847103da0fdc0f386e1099221d419b862b1132559445e88ed120e21ec4408407119a0dec489890f1232245c45184fd0cde2074407920886f707dc1b1836507ee0cdc24e82cb121a23bc488891509fe05ac2d9866f27ca206c05987ad06f62282440c8df093a239a43dc883110e220443d9567111221e437e866f080e4824442929f100d23b644c9581080a23b443e5581aaca10144769588917b13cc44c95652b02220c45e8886ab035604ac5c6c311f5562646a849f11fd561e2478886920f5594483849b093e244a483c8992aca220c24c888691db55944768497092a239a476c8992aca221c249887890df21bc27a8890913721fc24a840511ad21beac289050816241c279840d07f6242c43788ed015a16cc926889aab0b23cc24694a911ad560eac188fb090a21f2ac1c47908fe220aaaac4f5111e11ec202888c912b13d444a48d991ea11ec46c529b89ea223a7d2c47d11f5119e01083610032119c7d281231f4141ce29c852d0c4d3e96010801906ce119c21a81231f4941ae0b5955488cf0d841b38439089e41aa231c36306ce118c233907298fb31f4a68446189fe076c3b1881d0fea118245ec48f10f90dee988837a90eb0d8c1b388992aca4a6c43a88bd092e22eaac0d565092e12442798912aaf355e4146557f8c821982abec1fb02d6066aabdc66f0df21a5a646c08d191955e6265813902be084c10b821510da23ec8dd8876aaef23fc24f840511a955d632082baa5cb05dc17544258a0213fc21240c9833e07e40644b0fa5ca2c3aab9d26f26bd557e320870e91e3151c40848a38b6a16cc478955f11454f569ea805eaadb1b8436b8660895b12b472c48c78cbe22fe37086ba90ef55cc46388772ada102445f5573881a55b61bd82710816231c203956caae302acab7c2070199118623084b2a197081c865850eaadb21dc45f41d7860e075aab5c5b523491dc618b877086f7099c1bd5569840e4692ab3c36306ce1404281887b111623b295dc5992575233646689130e02245a466c6fb0dfa24421bdc26506f523261b283672661230e46184df09ba23ea461c88f09b2224a460c24d130921de24688c286f709a41bd486982161844a0f437baabe)))) (q (q (q (ReplayFast.packedGroup 6 0x3ba47da8eed07423eea774cee9075a0e7c7754ee99dd20e9c7d646498c92191429d42e385c607ca7b6d3a91a753d1e1d68f469dc33db477083ad1eed53ae66682c51a7d538e7b194e31ec141c61658a6a9dff055ca75446d809a11b277ed4f10cb2195c8424efb8caa41c2551caa3022521b677d8eff10da3bf277fc39f07423bfa799cf3507463ccaa7ecd7928ea2c92a7ad0110cbd41a60468b109e43220c7909068a95b52b47ad54f1a08e194c82142818caa150414040a380e2028aa77ccd9059629c2a72d2fb02c1252e4a594e4a98f531c7b154eb82aa3b9aa5ad4b51e195326a7594c9162153ae189831116614eee9dd831306222d124a5c31312954eee6aa831d16291dee227815327761dec3e2800d0e7241caa72c941063a269a790d075075a3c82a71c3ad1db1537e354944a90cb194c2268865201d250e4a1831d1369534ea25853aa9930c746a052db8a864b6aa63c6551ecd49160b5866f248953162a7954aa97b52f4a6289210216246aa62c107021224faa5ec92d12f604144a254b3841a52a60bb81be9edf04d47b74beb88222fac50a54a1aab6335aa48c2c519a52dce9ef8b7316ee50f61648410a81b55642084e5583d6078c0df40d19caa50340684ce59a920b1c6724c5598ee28d41638c54a35b1fc425046018c020a323cfc4891bb9131e34084c6886342b488b8430812300b43cf8090990b321424c848719552ca680f80df1f311986a1e8bc11776120c5de417f89ba133c594417b82fe05ec011463b8cc218ec146446d88da46b23f0c7e124d1518e190807d2531517619f813903e54a261069288a3a3499c8e8919ca32b111c25150d38e1613a428a50c388d212e425d86ef03ca430a34dc60b09be1a6a05cc0b904c53f0622589ea9f7b15048694fb18a92465221ec01f024104fe239912f027e048221dcfbd08763f042298fb0887710ec21e8fb89f7b3ef47e154598cfe0c8435e4e81841e05dc18f81bc8beb152c98c8e810be617d42ee85aaa8af18fc332512998f20c8463441e583ca44a22afc1e50abd17760f285dc8237079408d458383ca160a25ec1e509791a960f286a48033079400c407783ca01da321c1e50c854e860f293a0a89f0794a3145fb83ca17eaa25c1e529fd50be0f294e4a01b079480653b783ca4eda300c1e50c014a260f29288a523079494851cd83ca47327a1c1e51e85015e0f280568ddf079437741f383ca07caa16c6f3285923fe0fd830d29e223faa14c20b29a55086535847914d1504e0f29129072950062488caa990b32242418c849b8312046e053e5891e11f465553dd9946120c64f4a75a94211e42488a74a75334dc2428a62a6df28e49a4c47914694ba62f492e8a68314c4312533f851a005c8a6532192460b044935317851a005c112438384960e0a97bc2c319a5464e6ca850914f91ba6018919288bf117c34346dd8a8600c41b94509890a126c6c345058f9e00c499041f195f633a42688cea83cb079436e86e90cc907960f885050a1207940b185eea5bf2cec2418b4297f316cc3808bf923714aee0208460a3fb02b42d991fca217373c8858dc2a53f121c6de49d1937a13644e845e189ea4ac22eec5e10bb94a6e2d285a9202149de93b8a1f093a30d293bc48f0922289292ac497092236d21b6c03106d90d9e1b392d2a427194c1d4836b10cb1f043de883f104621920c1c1830d124a64177807d038e47da8e7c25b0d9a46ca334c66905e5472e0469212a36b19f49f848ef82d623ba8d4c7010bb1431605590c4a1c353848708e58a33f13d4457518589e622ba8c0c4cb115d45f688194fca2af139c4575149a98e5314506847f17a544a602693a8a21b135ca0050fb8dea18341678695239e4d0a878c08d23d9431e18891fe91d719c447550c5840e455a000c001001a0442848c67d0d751d2e37386db0cbd15d60ff80590e9651da2b9c03b2599145e2ba85170ae541ce01493168abf157ca7140198032515a82ec0192a25413600c95328d0300643404173803205ca33cc0190cf1404600c94ee9fdb0064a824fb38032524203fc01900fd16fe00c85be816b006405a4fa58032472a7cbc019229116e600c85b89c87006487d4cbd8032431209ac019026932be00c90c680470064011453b803214ea587d1cf0d352bce99f8410923313448da49178c9e4f72451c30711452236224888c922b0d0c5874913805e0db20e5c5610395244633e9428921f1524721490d826e3fb2485c2092a8d242631d94ea8173006405c404789fe011a3acc2c50eb1241e0fe917c920b135ca10490386865162480c6f9285d23fe0fd944e8b3b151c2ce48fd82e249da47dc5b5297d23d60fe911291e716d43808af3223523be26b926a91db00bc96f48eb82d221a2474c20f195d239e3f1920091bf08548ad42db8276539a158c2db055e0ac488648d9a9f20c9a46bc6f929e9235605692ae919f16cc8d8487f840a1c0c43f48cd8e0608148f991d691930814a5d48c383da098a45ec205296522ee2d988b9841252fa454c6f50b321a52451c6f525751a762e0826288731a7421a84391f251a767cb844f20991a6e34e86c50d3518d6192863491434dbc3ba42eb85de0bac2c59370913728ec2cc8a3e9133365459584d71b111dee018877a912b00c4070877b8ef60dc2449cc8910a231c2448c6f92682) (ReplayFast.packedGroup 6 0x43f695390fd272144362cc86f5221957263d988372b7d4ea69d48f5ea3db0c2c8f655c7893a125c65155c5891e299a90ed391015a48722c4c2610b11570e31f9148ab83120424d8a34a99f1234a6755bd863256f49c955bf8b321752adec6cd11514e1e0469386ab7703d417847158e2a4e2a22bc457051d56e6180831b1a614a1e9438dee96a7135426c8b5285fb31a417e8cbea15f56e46a0831b162122061878dce88c742bc231844b11013f0e7e18eeca86714d4a1955b9861e0c3459854cf893628ca681cd030606357a960d2c1299e323aadbcf9704c556be23c8491153953166ee847f1551501e5a3847f13e14eee3d291e297a34eec5e88ba9062a2afa931c6a90d3e3dc20d9c1e7280d06ae0d981ab03e506c6331863f2a82517ca6241a9836206a40f95171867e498c22bc0f12b5d0e261c48e42887f015c090443ba2e210ec22b843eab531c4438586228adb1c442b65597890a30b236fc6eb0dbe197aa2cc54b0b061a7c2d55405a8b2501244cd0bb0bf203d407888990515561e5398c83020a2c92a96c70d2b5153d6a24944a8f531ea4539543f85a650fa484c9091f2e0272a00c31d062231fa363c47f2801190e3638642a0af53d4828839d20ad53d61d183a9209146463669190a9871c1ca7a54b1a9622e9a7b8c33f1ee151ce8ac885ea8b35164a618aa4a8b311fca964b3b89b61364598409d8e0e02724f5cb3f167612144f554338a5616aaa03c1df03791dee1d5877a90cb0eb443250f1862243c2475c30311d522562218894a3bf477ca195295aaae4a528efc30b2b2d0db622a836c870700bc1c14ea58df6561a09ec13d23bd31f63869458839701340e5479785c214ac29494730485011e3cb8046945707e463e4869863621a2222c4451455148e19b8ea48837148c20d42a586260a929bbc32326ed1d8619b87608eb30c043ac4c8d862232327e1c4471f853bb677694069f8711347e1526b82d249aaaa5d5b72b720c3c18a8aee857b32f415e547994c604145885095a8f22c7a21fc43f2a964252adccc7906362c6aadbcb591abe0c3465f44c9a2be1322adac649057d56ce1688d52a9d70b3c1668a9294f70b3453d4cdfa9d60b0466f538585a60b245294cd3a70a334a97bd2f72b6356c451c82c1149956c616382cd18ad291696482c1059a2912ad7c0f503e54a7e94f8dccaa8f410c78683ad207145fe6e78d1b05fa353a0e7cc47180631145fa81cf181d355e53584891aad441e8838d3f091e34d28b8d1712a8e45fc21d55ab8a1a35d46e0c48d09323702ad3cae518e20c5464740218dee008428755a1974e2f041678b78a89b18fca2f541ba8362844a1f8bb29c37386c3775445971256ac5bb5313a79e4c4a94ad295288a2ed2a0cd419175d027680894f50d3e1bba04cc099013a008a944c33125120ca25ebd25b17772eec5eb95a7141950e6a1c944d141a12545de4be1ab4256bc5de849317c156be246848f178156b6563831517d156ae18a8ab2ab5319f437755a797ae12245e955a38dc61afaa0cd41917c552c65e1831515754a56187830d15912f5e5dd8481093628221a4c6ff06912f265e48bd717c211f45e94bd7ab4611e45eb4bc9979e2f245e54bbb94062ef42428bba91b323641984917922e52c494a55a5a56610b434455a3891e2f262418bc8ab432ee45e784991795567e78f903902a23e82aced55715c60c4c57a559b860a2b8aaccc42d10bd565e17c831115c1565626e8b24952b2a3454784cf1529187ea25861e8c87190ca12853a8713191c1c44899867a07ca0bfc89902fe51d45984b53899a2d4aac9cf4504923d422c5c58b047d3be677c824b1db13d1e8298f5304963fe276ac24d04923d247a38ed49e9309341248f48ab235644126824720015646822824b1fed3b7676e886d0496422aac7cef704963c6aac6cedd211609347904e77827619320b9ce7706220c741828d06809f013c0b9532fa65e0892ac5c7090d75555e185831706322c82a78c4112aae320a769c1ff128d301676994f097d71274651450588b2141250bcbeb142e0b446024a17942e2892ac4c4690ddd561e37e86f31be15616a258624ab07217c16e4fc39dda3f0aac0c2cf05822bfaabccb1f15c60b1457b55778b324a5a171c2e300ed443e2c185aa942f0b1450b42e58b160b92344c689221d559e389945685cb0b9411f423d847a08fc00a852904495526a0a954915213da691281a51ed148d691a8776a243512c8905565811a2bc2aaec7132afd556e0f283969ee319243774f698a4e504a76ecf691dba0eb47b855598a624562aaac3dd115d3da67b48f6b074e3b6aaa5c4550875551e21d845922e14d5e0f081e926ad4bde63c92f714d5545e6ca95171b35386e70d86470a7554ce6478a7d05863382a8bc49d14f95246a488d5ca9df264416489a0a84325d449082c712e14de69bc8a671a9612146a74563a9de35921c4c3890ac54de6a10849108fe355a838d37900bd334e66990711ab9265e4e2897b138626340e7899693a3274426684cf1389544e1018926aa0b13648b5474ba0ba1d2a89dc11f042a4eda777c15702aa3bba769d13b02aa3b4aa7fc5fb25224562a78d13b1dad4ea63298f5a9f77082c0df4fb59b9a375426e8b429f5b2d7426c8b569eef270c24e89be9ddb113c228844b21313bae2af83949dd3)) (q (ReplayFast.packedGroup 6 0x252c91285270736082c7a19123216e43fcaad958d19bd252e38a813d14ea3a1417d81a304d2447c293852926e221b61cd820b1e8642dca3d90ff19be556c436471593960bea2d3c5a71f560b3c1608cee85f7178c4ce813d14ea3a1408c82fb0e2a09b456781a5027a252c53a4acf8416536238ace85133a04f453a81170232068c33387151297252c112499d94ea188c0a48407116a419c82a90651fba3c7429f802b00864f5217dc26d027a29d417d8e85034e48944a5c5271283082c85b834518a1169e7d58cd1058a354a17dca75027a0bec0dc816085f709b426582fb290d0d1687f8f4307660794af042fb8816101ca6594ae827b178c09e42eb9dba337a09ec26d068a04f417d8a74827b0bac09e83fd129609b41cd8a750b4e45d4325839128764d4476e45a789960d14205894b05ea2504137826d14ea058489192250a56169c193494b868a102c136813d0e12252c53a4963811a55e24a5c16128f64b8435d867f173212646824941939604f2441c9631911169e07d8b731cca40b431491ff29f255e4116808d21b2067a09ec26d11060d1453a85a7080e31448ee864512820c9c09e894b05f5258e6c982cf1a75252e9dc816092831b842d386c12b15220e1a282eb04da29d413785cb0b4e102c74784071106132c17dc16125c20bea441d4af20d23be4188885116550d162f1834490234a8c1268efc8fc3195c32c8f78868b102c3f0826d11060bac1a283e50fc209b4134807d0b6e0bd476a8ee1048e3c023f0c2eb068a0f941da83fd0816101c8b4826d04d201f419887e12992204499043458816132c8b4840707fa40141368345110716dca0c8883093256b2441c499176516de198947a868b132c8b4900504da0bac137826906623b6c441894b049a02348458379068a401c58d4345840e258c189834516722b7405685b691073c8444183911282450ca77808d16360b2457e4941a3fe25040468963840e2c845678bff162525064d38963128226744439550a00f0c4c1888b58a00b0bac137826d200a2ef4a5894c0a00b532477c833126413c9e10391ca9df341a48ff95e290233c9c77c824b200e40144088fca8fc32ef45b38bb715761f845e1516984d209b417585cb1d1e45a41f2840700fa0cc4a359591139652c28b4c40b0996172c1368407066251ac4e594c9295d2ffe0568bfe9d1f52b496d42eb8bc60f7c742826d25c20bac17dd60100110bae7428a7504de00cc051826d0662177c2f282690816101c8b491891e860bec175917523ba1b8417893a085d72f841988c510066028ca3d817305d6473431442fb9d0a09bc91f92e104da0f7c03a840b080e0ff404085cb1396577c0bf9117065a0bea742c16114e90bee17d8efd24e5167611593011cd23a2c7428e8f0af61672835c70520d540b69ec841118f20b2462b4fab882231d41648c529f173eac15082951f153eae7d582932059580e018802b1dcd524672186ba817707940f994130176008a9ecd49105820b3c67b4cdf84da2dca628ccdf082231441648c70a313005c9ec42e3a3120b8aaf9d44f247d579e5498a67059e28ca990cf611e823d8c4088ed89ed74c84a104edf91861fea76dcf6b1dbe0ea476d4f6b87560ebc7b5459d88a61a3c2ce55a799de0b1c6a94a75881629d2964c1732625333631e95e6948b4b245228a6305863332a9cc1c107be06f2834d0691335527637c953890db21b4124908a85d7028c1758172a90f172ca35d04320723c341d695f294f7521ca358a7b082116762ce8838a91b5234a4e8940a15f42bcad354e3811a240e4818af713ce0b2c58f4ee1a9c63b547705487a90e34fa539cd7d14e60b4c69a52dba5b63d6aafcc29b2035167e017859ea5b73b5c7a9802b1e7e156c7ad92db1ea5577e827905f1e2e577c7eb55f7abf2580cafb8a6aac070b441668d5cac033fac33f8326abff07149708008abfb3d84802824b20dd57ee14c82a31f1157e62088c7905a628e2afbc2cf154d57d653882d11ac93c9e841906f1e4e20447f355f3a0863c3481c8fd32bbf00ac92e55c183f224caad8c20703fa246aaafc3051a614f9618e830716191676415859c9edb135c6f34d57955212645574a7584da29d4203928f0e1e557c31f93e514d33db46ab849b090229a29f2ca452b62570424d848114970b045254a75880e272c53a870f0c7e1ea253ac407251d2956aef8a71060e29524e5c9cb20a20ebc78749cb87520eac78c49bb9376272c4e3847d13a91ea653a87a89397123c23c89caa7bb10449f293dcabe31044247849714712816a528a04abdf0f5c45755ed88024c52794c3af1e513d0e0f181ef83de058a71dc03300e638ec09a8f42abd70d4caebc2e50ddd45ce0f09172a7bb4f7420854db8b8e17fc05f94daa75f575c7c9845120a90e463258391275e158415f48118a862042af4d32d27a34f443ba41cb8576072c15c4811a4de2042af2c5c72bc9579e31f839688db0aec23682b8a4e735c46cd8d93136649cc59755e5817e098aaf1c9af011a2caaaf0c3b308060e62aefc31305f22982aeec3b3227d035e1ff80d72825576e2a1854720c53bb6aeb8eecabb300ac0188ee4abaf11342278f9eabab3e747c3824b1e71574e2cc8aaeab275644ac98f5caba3093460255cf8b3236528d6c7c10ca646b2ae6cdcf092e37caae5c47b151d) (ReplayFast.packedGroup 6 0x3562026c04d028d48a6101820914593efe0f794389b83570c9c64d75a7de34f245cc5b30b3222e25cbc1ef081a10249474b039f7e2ec2356c6ad1705131e4889495098d24368ef8b03172e3702109d3cb264907be91481ef25c205820f7c1610812084c0f7890d21fe49141cb45bb892610420f7c1ef04d6084c2dd840921fe198c47095ab1aea40b482b52458a4e489291fc6db0dc61aea365c6cb0cb507be91f821303dd48fe109816122e6340a09ec13d1ae948b6331945f0c4d48a62049334a427157c1cb51fd9a6a21446bc51ef80863c328e6c0692a0d472e2bd882aa3470c345be5169a83a4f345c45081a2d2136c26c8ac8a04f41048138fe321020a0483e516997c6137c561513b8a9e0dda88fcbb9183634246bd91ab1afd115e293934085cf136c483407980f20b9c99984569ab3356458d4477834a11da122c245223e42742a2909aa23f14fc2a0909e905715142d0882b0f9d436694a90d8a1f743ec55d830d174d43ee1858317162133ee16082cf19f52fae5f5841098b350f462c50d99f5a51125cbcb9706022ae285acc7917060c4457750a584c65794a38509984ce01f284ac6e10dae5162581cb031b81417e82f8f9b03223d6a833c65910c540166c88dd9090e37ba346c5cd0d19180648586009343242c80281ff1341411e0fb95c0a00f4f94aaf8b5ca00b242c3008a6aa00707fc1714feb95862f8c1848b9e9f6b150c1b54fada80256727d5c48516951806103951285130a2430041198b060462783c08d16b936ae6588485197d34069cf89e69967527c53246b789fa14042818daa8c9b19648fa42f785ee193223ecd0108210bf6247847d168d0bde17e849105ed177e35b85df197e134c6594ce59e0e33927c5c6f523f9142e28593ce9ef30c7c914494b8a1a252a7b9c71128ad3db619d952c9ed31be4a79468186424c9a158c3350561011e018804689931a042644f4389ae49125a9c30f21f5279619d913a85cb4ce45a982e49207091c7fe46b78d6e328a0d3c9032aaa0f742f7854d244a069c0e149039e86163c20283f928da500c2f793e927da279432587031206264c046831104a93d0e1ee92e3267607124f2d3e913ca16cc5a89255150e123c5414da5a3de31f48a04b5194fe368424e8da487130e245ab8b5d099e2d42783c2d3290530ae2d98c2a9e033be40ca81931e713bee7af9047048e400a6f6cc351a3e37548d58dd09a0f531c7a84ba5811a2bba581c31723be0bfc58148c391860afa589c5890ddd142e18582ff0632341a1c4cb1309ba13446f6428b851a56ec14543038a9a4c5a0d3c2650a9a089488f8015038a192c94081a706761694437870d0711069e2a68225002e50cc2d5828d0a16348459c81a706060c5c180831b17493be67c8904103223d42770cefb20d93b562ff82709d1f150422692129d0b16149ff91ee8bb7176c6484ddb840656c207ac28d051603d48aa4dc1a3be317cacd8b769103127468d41c3882257c4440404fa16a42e402781c29aab19547de41a58db206926a9c2072855148e055852288833c7478784411e2934867c5946e85730aec15c86d929353416830865320bd340e01c93b69a032b8c16989e0933b26742084bb38ca63ef25cdc54326d50a2619e828881ef1b6407b85610f7127969f48bb327d90c0e5cd8303093a279266fc39f1e0d03ae07581c4995b11f44974bff8922298a5f5c48319592ece48591b0973712744fb4b738d9a469259cd5b916ba0c0c58641a7834e0c04a4b4b139eda37ca57ecfb5159f3eb426d84df1be50e261c48e1a897317ec25c40eb824203ac0e145cb8b9635fa53ad30f2649298624b8a2093a348b44e894851661274618d83011a212676a33909485ef526417b830f14c1252e75286f70e0237d2437c6db10dd14b636c852c827b04f4ad5849308f6376a4a0c3f90b9122362da811491130694239470989224d2221ec015087912e68b084b92b121c22440cbeb146521b64e88980885319f42144715831e3dca1c4c6e307111c262fd915e85f7222417d46b79952133c650464d9a02355417b8d208bbf133426c8cb885fb0bf4681830f05ee34b22e5c4cf1aed167636c80f688cf22046a743458eee17ba17ec2fd18f10bee4469099086a4292175c17909850b965ac84d3169d03de37086e71c3501ee07b807a85c70ce4aa141a796b20c0c58541a58dc21b9c3758e1a827b370494f41198abe14ea05dcb3f011a26fa03fc07f29ca29d203fc07f267601fc05d8a75027a082c89581190d6e119a08cd2e300ff04f405d861514ea3a1408b811905c60bac134922525c2149c0d393b922de3fac0d291dd05ca337c10590ff02c60d144a0807f23463b720d3ce8514ea04f405d87090c2a0bac912852725c209a417195ff0d76069c33f858b10da2502175ce8514ea04f4175820b01760b8c19181b925c2172c134823d0b3a102c20383fd1ed2415c87f8d7485d704f405d870921e63a1430a922525c214ac35d948722c219fc2528b9a85c706dc0da9355001102ee742933b14ea04f474282fb0736082c1368715129606940da8329067a09a491285270a5602ecaad85e50bbe42dc66f864d2bae3b7205dce85129629d409e8117023209b438a81a5244a14a4293826906520cf40da82fb0736082c09d864b01760b8c175494b8e2a29d409e8e8505f6))) (q (q (ReplayFast.packedGroup 6 0x4b9c7278e7b02a20ab416b8a4084270d040dd41eb8a8640920f1c1bb067a0cfc19d8e0b1c0e380413b86df25ce380c15682d7171506f60f181eb067e0cec745807f259e030c0f782131736382c70382771bee1b7c04092e1037a39d46fd4df7973603546fb4b9b818606ec11583418a8640ca109c22b037639f498683411c262e6c0158043075a084a1a0c54303760cf41a090331bee382c96a82491c0139f62a181bb1cfa09348198e0a9d173b2474c81e303d60cfc19d807f1d124b3c0f780d51c66093413b86df25c206f473a8e4e9cfb06ec70995731d152e6e0dd931d1cf91e4e124824d1e95148e75587c50ea21e4a02ed35f0f8a1ce43dd90d7075a156c021932d264a2e6c95a852300b9411e1d6925c8e2b1c540c981911ec51c5638a907c90830f941fc9358905707ec98846198c32148441546198a8a1864420912ca06f1a442a2857b29c220a487781650bd64922819c043204b0eb49eb4fc7891e0b7279ed4551e793f169c985990dea45ea5ddd5cf1b211b2e48b863f177509762da825c8d8b1b143654fb98ab20e8c2b84fad81aa013265ec6b319793e7e2a192fe9c8700ac7214ac1817e2b02775d5571f5938ee0f78e3a97fb1c2c77549a186422ff21c6c647071918064d0850d0c01354e0fe904685b30824286946d03de354a158c2d90561011e22c80469f0b153cac24f3d867657aa06bc40901ad3c063b695f29df3152c9314ef1a0ba53b2775c67d27f92096412907280f701ec1f24e858076434272ec6fb0dea366a484c1f703f207ec4934255811a0952321ce85080a0fec38585a91de2085c0ef95551bfe161472e8909196e004c00a920b0cfe3bac32193f49cbb39741384ef1918a3a162a6914082ff47240bf4e5d84ce16141208015196d21be1ee832710dd33267808ef91eb2063c7cc4cbd9bfe537c2fc82611d0932be117830524e9075e37a81d68dfb32bc37e86ff1a7532be6c987051a7d2d464bb808d15c9265e2a585aa8db300b49f0818f001e043217fc55b0c990bde7e282ff1f723bc49af82f71f090bfe77882ff07b23f1a17fcf9f1f8a0f6c79e853f004e3e1417dc3af23b2209472e42f7a4de3e7a165c1e903c206fa025d5e5009642920dac2ff11f904fe7f09573207d03a669582cb199101369128529009a1c740d6876d01d2462c02b40e9809a1c749ba81ad00e64092026c03321da489429392e10eda00cc0db81a3035a026c81980e90cc60134954840507f61b64a09943527e9013604d90e50066013409f40e9836a00cc8c392e4809b32f465780e9009a577209fd2e125c606d40db800921ca00cc04092cd0bde4a3c0e182fb0eee11c409f8997070e1b6420393e927164fb417b94a516a140ce04d81ad204b00cc7d94fd18756151c29c476da60e0f6c03f451f875e147c28d93048ceb1db4992427b8cea09ec9104e6b807215448c394e524f501ae018806a98bf12ac30147a58f4a497a285c50b1cd61a2c98983070626317a7d8c9bf23fe267a79bd0bd0c753cbe8f78fd2813b510404e4f0b866e0ccc5c641d78b6a16640eb459d8d6a4e320f6c59d08dd057e0f081ed02bd26ae4d989ab090626ba755c4591f6139d60c7801c9c870eac72e4ac98c824e3208bc1ef022e4622563d037204a3c2c87290332ae63f42374c153089e0eac374409580ce435439e87e92652025418494e0958b2b1479b83a91e5d2b161d583af21392b0ea808bc292173aac4644297abf60a5c7cf42d3abce0b4ca7595b285a710441698c74869f242c1a748bf8db222fa22bc4570aa2534a560d0a50bfd2afe00486bf08ae15447214abdab6e09c255dc3fb26b112fe25f8372957355b435c4ab78c2a09c255ac41113f62e145bc8b5f0aea253a559cdf3249a2d5a4eec663251d172e8fe85cb1af124ee87e8b508e1f0d7c97446799f4a17ba13ad1bf04a1007655f801d1586101455d8679157e0074561840515762afc00e8ac31ee609d233cc493158d09d623d8ac0803b4c844ee81ef1276081c286848f08f212345638ac1157618fc16d813b21d20de455e80ad003a2b24840948f0b661c3c562401da6422774919863f003a1c1c33c900d0dde2acc0e38ab506760cf455c8ab723be0c9c13a8e74954715042f580df15454c8699393208aeb02ac2da8574a64f4d042028aba95630e4492d401da64e2aeca208ac7003a127c4ee401da8822b1c9938abb0932121c5618ac1156200745624ab1a8822b1c9938abb0b5a1b9ca3b883b0fc64d2449d8ab113ba4ccc243933927212ac69a4893b28822b1c2d69327157651dc41d874900b207fc2ba90e701562ac29a4d441158e4c9c55d856b0b5a07bc4ee826b157208041698884a683125455f533995820de492c5327a64e10145615327a64e51045635321a6422b0a999cabd0dce277499c933315854ce620093b51576121c560533389322aec91b848315814c9e2478abea643124455f4ab19562171c55e530f8936284a936c2bb0bf214ea589d26d16254c062bd82369497292c51a52db99760b3455246998df21a6294fc6db2b454a0627592a89e6326cc0468b2e85070a6c141447589f207121c6c38d08e90e761d5839d1e6149cea558b2ea48b3f9caf4906e946f126c51b5229a45228e41008c789b833704a014e1b89a232826accd3b06222caa58cc6af0d4e169470d41479632) (ReplayFast.packedGroup 6 0x548a43dc4590fa754443e993c68b870ea48d6887a873f385c1cf8ed107c20f641e88e391d5a3b04a8890f50f764d7c767439f8a0613f41cf889f1d820f341f78ead0b860f3c2028ec7088e36822e1c39f113e3b041f785c30b1e140c27f84fd1ad635b45fe840b1ae635bc2cc8bb6913f170c44f8ead0a8e547ca8a8e390fae1efc97a80d5009a0bda44fc39f07624cd22e1cecf0736385c1d6889e873f3adc2e1839b1d9e0e7c44fd3351d59227601788028b87385c2818501008a0e043e587d7113a170c71c489d8a06140402283810f8e1eec3e587d7004e4cac7608803079a3ab2401c54706dd170ea8a83d31d8116f63e9951488ef071485c916108ed16e68979259042e1c4462e88ca80ef08fc79e80770a5e14d409c8e7689cb173c2e183630bd61d5440a85570d1912c646485bd27210e7610292b886eb0dd41d4839c86eb0dd41d283a31e550dd67949088865739a450f816d0656305c1668bf086cb572446b432b82da30d45f88e69143e0b0ca6b8c0082db0cac6188c3502da305c3898e69143e1214a2b8c2c865705b460b832b230a30da195c3651c66259c0568e69143e101460d86eb081630cc37a8cc482db38cc4b38e69143e07fc73883470f6a1d240b6832b18360164873836587f630a2195c40502db2fc47348a1f1862126c60d8e7102da163c1fc8c2911760caa0b6ce69143e565c71989671cd2287c0ff8e71068e1ed424d8c1b10a22da43f187490f5a05b41fc8c3509961c1427e83331c66259c7348a1f03fe30a4056898521ce43c4040814f15a61cb41ba836529ce30bc1bc84b107d10dd671989670e0a30a405690f115a639a40ef93771cc60cae2038c3282db38cc4b38e69143e07fc73883470f6a126c60d885109962da427e87e30e921d743d8879d0f5a0ccc1a1889d113e3034195818706ea30a4056898521ce0204042808b00a2053c396816d02e20044617880306ca139471390b886eb306c7198343080609c21b2d27f186a38cc4b3842729ce43a41ba837918520f941da83e8865730341a18e69143e30d4719896715a6047c242810506ca384c616859d185e132c31f832b0cfa1c1ca7686ef0c0a186c30e8fed272e16e46148c0118664e441bc925a9ce32fc41858b689cd3539461a4e4f87b60eca61acc35080e393a61acc351c6609c261acc351cd249dc6184e69880a393a61ace4f080a30c410a8c3521fe120c6164e4f9c9e39a461a8c1b093230c2734cc351836121c9e08c2c9ccb2a3ca9a8b3e9cc730dc6148313117138ce1338e329cab08b41274c5398a629241608a3298a70b341638c529c6738cc72a8409183539560f7849b143d393e50f8c35093e306a719c40d1861388e65293651ba1384e180926a9c1716648d241bd8c9606f2703c40526690a267b8828884ef09dc701d4e313252d465a88e0192ee31c464594a5190137fe00e81fb03f225426fdc97b194a31d4a528c90887f04142ce405b80b610fa04ec05b0139115e02d845683db016c0f64b1380b62c4a58cc05b163137de02d921280f3016c03c4d0380b6340a08cc05b023103de02d80f68973016c25c4dc980b63e1206bc05b01ad06ae02d81aa9a03016c8874ce580b642520d4c05b0351336602d94f48c3f016c30f4cb380b6556a630c05b2241317602d90c28beb016c2fa41e580b607922afc05b0abd177602d85dc8237016c08d458380b6160a25ec05b09791a9602d86a480ef016c03b4c4f80b6513a5dcc05b28952e6e02d942e9717016c9db4b0180b643aa54bc05b2521015e02d80568ddf016c37741f380b607ca549c7a9152612542448dbc9527572c54b4a4180b653fa48cc16b123113564d48bb9011a2c92172c2e5254a13549b48dc894530a4c563469988aa1a622fdc05b289217ea4cbd2b51e7d24262088b79090e2dfa3c9c97719162b94630827f17d91db65df808d16591bae0ff92108dbf023458f40f581ea141a15ec08d1309006609c8018850b005c14282bc8c330a8c34886188d8b0934888459d9f4e1b1433a8fa90b3a3e847c8853f1dce0f6c1d88f3b02ae3e8c01390668d8b167499a8fa08b3b3b9c2ce8fa68d33114c17b46759dce3e9c1ec8fa10b3b3e44ab98f80896b3be44cb44b3859a2e9a1a0d0fb16f231c41888ae4867f1e4c80b82471ef50cf651f831513c10cee19d833d189e0c5462e433d86360c3466c433b95ee2b7c1878b008123135c337816b03f61ed43d7875d0f5620bcabe819d096a12cc34c914f01c2166404842d78d8a1a52164ccc5019d08ae2ad8674837b06f49848a490592299a0ded5a71525016e0de933500b5084e93992a1263e27c20f5cce519662a1a0dec40708124b3a0ddc909273a340202dc05b037a0cfc19d807f1c0e4b3c0f782d718b606ec9aa86de83770cf419f86eb06760c9c62d83290b3a395202dc22b0376010c03f92cf018607ac96781ef018606ec74482d71c9e016c10987391cf61f1497387cf1d990b5e19f833b25c21b7c62d421383760ab419f8151052628a20f1cc5b03de39920dec1bd045637fc03f92cf018607bc0f182131c1638041238e62842708ac0de807f259e030c0f781e31bfe084c7348e7f048e1db47114213845606f46ff807f259e030c0f781bb03c655cc74c8e71048e1db471941e39bfe06ec19e833f0676078c1098e991ce23a2413b86df25c2)) (q (ReplayFast.packedGroup 6 0x2a0c64b82c3088e3a1a2a2c1d906d20ecc27e846f0a0636842708d6d0a0613f424a8a8305b6124c6da44b78a064952238c4e1096e397a237c06308de0f04963446f87de0f3c27084ff09fa11bcaa0847111161b840f384c51b8a379c24b8a9e89c313fc28084fd0d6e0f046eb44bf8612507a25bce6b00c5128624a9528884b17dc97541d983b210941cd9334884b076470783af1d4d076621283f9096e001420f90e5084a1284722850309fe07340ec86c909fa36bc0bc84bf136e13bc0e29431037e0bd4541820f1a8e53443da874902a6033a25fc41f21ca13f425b85031c8a07bc54181531c1d12de202842489433914202850309fa0fe459b8063031e064428184fd1d463a4c35a8db707ba101c2048ea90e562f1a212c5030a0213f421284499b020fec6b4443d89d605e410881be884b107c8728e45000a10f42248ea303221092224c50309fe11241fd84e71ad5112621e84fd21ca107c7228b2b1af2042c644443daa32107c28184ff089208440df81790879112620f93ad00c6140c27f84fd1b1235b49d881790aa20e361c6904c887b0fec6b54437aa221cec72b44258a0613f4212840507f22cda212c50309fa2c8c1fd8b2a883f4b84031439f876244ea121c37f097e3842002c063048638640028e2907b244ec71b83cd07360ec47168e2b1c6a10dca8a4005873e1094717841f000a090c70c806309fe140427e8e351bf2212c3dd87c10fca1fc498d84a11c3e193c85e8623023e10f4976877709ee19e2212c2431c32001401c92cc883f00141218e1900c6111c21a8e311c5e4b1c277811e800b001471884470292140427e839f232a1fc43e08fb51c690016002839f875238d2002c4ff0a0238d42a1839f0fda1fc487a87e50f821094717843506e2001420f44258486386403185f7096e38b4a8a83dd1c6d0e7e03182431c32052428084fd0946129c21a864f1c5e4b1c276862281cf17c4073842485070ea42a183708487090c718850109fa112c1418e29006238d42a183a906e21f043f884a302a637e2141c2431c62112c6fc84e11c560ec434783af1c69090e12183d71c51090e22783d71c5200c41ee83cf1c6e1a14716406388920a0c12180630a8a38dc1cf83d7079a38c43fe8e2c889315141418243073e0f5c2248e308a8b0f6c14144e18a0213f40a983a50f9a12fe28185012a150a0e1cf8545097e0a0c2248ea285070a0c25fc577105a15142e1802b09c201342a285c30aee00ac1cf86c500c60e7c72684bf1ca5170e1cf80631d52151475187fd1d3e090c1e98e288aef15141218063073e15dc7148ea91d46170c3fe83d31d3d170e2bb85450b863a8a2bbc39f089a214c41685450aee227c0268e4c913f018c2a28ec500621a141e98eba8aef018c1cf8577006212fc70a457790a620b41cf8577009a3942416c82d01aa214e1218df8905b1514121882d10a512fe2a484be905b00ac1cf844d1059214e06a8e28905b0354270c39f0a92090c0318e371c6212fe25f84e0832701d403981928fab00ac0188dfc8d8b116428084fd201e054c1d5934c8d0b4d6ca8a45458486018c1cf83df079e38dc7148e2d0a8a545487a87bb05060dcc0158df8886f54843ea438181de4ee2121c43707020e7c1218685079e15143e985771d791a3e28184fd1af20fec6b34685805e15141b987c1100213842bb8ec287031a141c093348d0b1b1474f84370486018c1cf8503113e3a8c34784e1100220b44298e6d0d0a2aec5fe83c11b4d1a1634283c12a51227e44f86c5886e0e7c121850326561f6440084e107024cd4751850309fe1b14273887b87f6367a362c50309fe13f46d08dc507fa13b46e58dcf0b322f2a21bc381073e170c21b844d266a3a8a21bc243073e10dc226887b07ae03bc362889f879e3a7a362c5030af24cac87a882927721b14749487b889a11441eb8e44886f0f5c22684371d411fbe27f850109fa37742768dd68e57166404689d28b8711241cf43b980d2140c27f916d02c9090e03182431d520ee4031839f0892170a1dcc06304863aa41e68ebf0aa601a403182431d520e0428184ff07721f6440083771ca605942e1c3d71d89090e031839f005e090c76543818fde0e6c031839f07023aa41d88eb51d960dfc2a086530f8e20847dc43818fde0e6c28185010b861cac7538eb31c2201141c087cb0fae4cac1e68ebc8e570ec475345c38fde0e6c1cf85030a0213f4329872b0762383c2e184491d460f3c74f932b0fb21fc425381571d051cae1cf87ef0ca60e6c281850109fa1cac74d887b09421fb487a932b079a3aba43dc39f08920f5c758472b8ca615141cd837f0ab21caa3f7c39f089a170e28184fd080a0efe1fc8da0850711341cf4243889a090a0c9ce6d077e3a7a031c19300c60f641f0839f0506152422687d31c6a15de28084fd0ca60ea425087ef1f690a0e99d8e448327018c1e8933b1c91018e1ec83d107c20e7c44f8063005a064c74f84590487140427e85c283270e7c1f083d107b2114444f854100c621ec4b3416589fe13f4a8740638a0613fc27e8e291c5a11641ee87cf1c621eec3e0816521ea20041df83b9076e138c70e80630aee064c1218e2505aa0b841418e1e913f38d422884ff09fa287c74f83dd0f9e3aec44f87c0943f259c2a487d292cf13fc27e83dd2a225494751489f8322) (q (ReplayFast.packedGroup 6 0x3afc75d8547088e0daa0b9c3e10009059600283e107a63aa4a8a8e9e824b0f6c002c165079e04940028e5103b207340c083a90d1d00160e68173115e060409281d9000a1b4c28183fb0816069421e868f1666350c1968da2834b05cc20583fb039a0694457816503b20014369850309fe2aec6b58d451b620bac196c18f075246da175c18103b2001489687c1100213fc27e84e3070639ba0e9c2c710f907362028172834b06941e88164834b060400281d9005e13fc27e8ec51d960e34a9b8282830304940ca81d882cb04940ec818102ca0656227835482cb00140c081952a221f644008164832b060409281d9000a13fc27e8ebb1c9206540c884e310021f0436e8ebc82cb076400287d30a86049476181651ca106060b984e7030205cc28184ff10f5065609281d9089e39220c0c12503b200140e68e492a2243d43dd92dd1ca105ce27e84ff02e606945a780050a0636bc1ff89cf011a2f6a0b9c1a5000a140c27e81731b420ffc05d8bca82e7060409281d902e610d47254173832a06040b984ed00c6140427e81070216188c6559233147106560c0817309da0f741e781a5000a0764017850309fa2cdc59f8b5905d60ff45aa8599084a10dc2218eb8830305cc03185f709da53ea0b9c17304de0694002850309fa0ff459b8577136d05ce0d281d906d2018c0ca846f23920fe41e083ff07ca152c67284c7030213040f4920b0bee16fc1fb847303a611a48608d010e2605cc19683b883a71b3c0e9850109fa348ca8d89c71bb22b049298c3888e7152c35485a50abe14ea237c195034a001428184fd166e02344db81ef08122a0c2508d6c832b065428184fd07fe2f1a0cac1a503b20da4031850109fa11bc239841507820f942a5801d17a633940ca84c1077217dc35992710b5618fc3898582877304940ec8369000a3a5433a8e4107723a5a239c50309fa0fe45e34195824a00140c781951c9911be0d281d906d21b4c28184fd178e2f7c5d7895723920f045cc83e50b1e4bba1c6c125000a394c0c88ec4834b049403181a507fa0e341ee81c508de49fc9bf446f80c60e3409283dd038a1acc17a858f034a0ff430286d30d9e13fc36484fd1bca37a434a8857106e4e4c5ed438d834a0ff40c381d909fe13f41c683cf09de13e46f28de91b8a113c212c125000a07640178e491ca6166421b438d834a0fe40ec836909fe13f41f283ef07820dd46c442eb824a07642278e52834b13f42818125034a0f3c0ec8da105d60d562238e4c85d713f42818da1039b113c0ec41a589fe13f42818daf02f207641b4806309e213bc25f84c2824b12dc237812501f607641b480630c0a1b3c0e981cd0d9213f417585f722be069423983ff071a10941f284cb06aa0bd48cd911d05b60fcc25c8713097a1a5c42c885b0eba1edc0cd8a51163512f60e986c909fa2d644eb8a2b1abd0d5609281d906d210941f284cb00c611bc25b82eb0bee457c239838d07fa069427e83550bfe1384a9884bd16b22c2c5aa8ad703ae0072270d25b21790d5625b82eb024a07641b480630bee457c239838d034a0d54a9890bd023e424c3114355896e0bac09281d906d210941f284bb08e60fd403185f722be11ac0f983f30972132c237838d07fa069427e84bd16b22d5427083552779138600281d9005e1b4c3678e951f8a10da212c06305d60694aa6438d8bee13bc0bc83e50a96109485c838c88e7069403182eb08de04940ec83690a0613f46db8473097f55341f2447389fa11bc2818da1096e1b3c0e981cd0d9213bc59b8869192d069603182eb0bee457c25b812503b20da433e891109da079c1f2854b0d5216940d2853b02325092175c0fb024a11bc25b82eb097e130426186e103ce11ca25fc4b7024a47dc237800503b200bc36986cf0a0613f426584ed09de12f459f8b3716b22c2c1fe8b55097e10dc1838fc4897f076409284351d7112f625b84ed099611bc07d800500c61814367850303a6073436484fd097a066c3ae88590d2e36dc1ff89d7011a2f8a25ec4b709de13b423784fd097a34b418e8fea897b11bc25b84ef09fa13b41828fea85d747dc03186050d9e074c0e686c90a0213f46de8d2305d61fbc27784bc85d747dc27e85011a46018c30286cf03a60734364933105d6377425ec4bf168d12de23784ff09fa12f46c48dc5096e125454f44bd89fe13f4237850307f236ba25bc46f09fe13f46e2846f09fa13fc2808dd700c64b1c9198de70a0636bc445838709263622238c7e701cd11be031850309fe1404237821707f611c49638da9246623143114471880a018c237821708e217dc8af84b721a6188a238c12508de0fec07d84e723ee238499884c108e21b8489744b78c7e16e2237c50309fe10141fd846f09ce12da237c0632b5211ba25bca811ad612546cf447180c61814367850303a6073436485011b3a2cd46d684bf1a25049609283cf00c656a42389165023d11c603183cf024a56a495443c7ab520f1c31188cb08df4aa408f43c789ee459c08f4125879e018c28184ff09fa13842378da11b5e15141e38471150612dc31f92ed023e0e549d58179172a049438380ef097911c61e3846f03de10540ec836900fd0f1e2a284fd08de140c27f8daf078e1384002838b081226dc2388fa5166e15de0468bc688e3140c23784fd079e11c46718da103b2) (ReplayFast.packedGroup 6 0x4e6c00144b785b2221c58d44b3a072091c7fc44afa86e047c001429d823e50dca0d8002836306c41d94121853e0a7417b40ff8292036407f81210005129e0e6871a887b371c0b58c8c856b316c0014291a82a047c2ce4237953a120455441b79556365c02c89d8825b33943548bb908e5030e61594be80ff157c1d9400380fe000c1eb8f928007000c7ce83dd00fd000e0018f3907be01fa001cee51f3600bc2a383591c7a0eb49af87bb0f8a435c39c84a7018e03147bf821d0ab6411c0219325265a452c02f812d0c62095c001822d00fa446c7ca878b0f1e01a43d081950e36038c15a40039f360eb47bf855b22964d7c3dd90d7264a18c401790470b9a173c10e8547094e031c3df87e90f8a1d0487780810b1e0d6403f84cb1c7a3e1caea857b00ce08dc47694e1000606da03fcee5095e3e7421e8f3921ca3e4c0178f9b096e200c3de88230f76435c2a3835900fe129c7bf80c3043a156c992932d0ae2095c32782710ca60bdc8a680170c460a444d0823d1f0d12be7cd83d11f2a3b942c7843d1e7243947c98f991c7a12dc7bf844780d24d7c3e28741031a1eec87a90d70a8600bc2ad8043208e4fac9928229229614e437d80c5025a18c42da81db095e15f41de41658f220592148c2ab21de15ec994881505aa09e42f382911f1110f61ed8f93088e0f847ce839b2bb2200c3de8823087a12ca25bc3ad1dc912ce9aa82f6888f3e6c1ed8f991f26111c1d4935505ee198c97944a7a7d63dfa21ecf9b17663dfa091c123087a27a2251d59905a5128638291ec88ef0b044fe441f98e629941618cce8233107c2d485a50232027ca61441f89f2046404f80748283439403f411988ee13e425083230232050420f90b9057d128627b8477246a17ba08cd239023214b223bc61518b511d60b4822f239d11c6139953085af1bd4238884705ae196c42b86d10ba111c637a883510aa174a237d3930632446494e44698b320072224c42d0c96071a221c3dd0d7910f6083810b145d048e083810915c903ae01c855129f603ac091443796f2323c2cc8c8a883f028404d841e88672de4212c4b31405107e1428022883b1bfc1ce43f581ce188a1f1c3e307560ea479a43e3a1360ebc79643d5a61e2f8a1e3c21728b90ee68d18ba8876f17e4360839f873e17e430e864124590e7e2fc933e871f1b9c8ee438d93ea279c16789e08717154404f927a865b0f8435986b125c20712175c1ef156d04662f9854b01d7189404fc61d065a1a7c04f85a32022177204fc32d0d3e1c1c04f929b0ddd027e19686b30d3e1ac430d861d0e0e3e5c55b86e70232160427b81ef041a027c23a92b701d605e4204803b08ee0baa196c61d0c360cb41bfc6e724590cb69aa832d0d6a1a8c30e870709ee039c31f863d244a50a4872914d00260f947308df705d50dae9bc836b06fd006e009801b1f664bb21bfd2f718aa11e4629436ba6f24bdc1668c5308f2292a1aac6c726dd0cb69aa92e108e90bae1ba87a88007000c272405d80060172171c00320050ac6001868c8487000c17141f380060ac20edc003147907660018cca839b000c3b041b780064b0a0d6c00318d9069600187628347000c3b341958006076a0c9c0030e590606001876482e7000c36a4165800621120a1c003103d04d6001881c824b000c40d40e78d561a8c37740b5a8ae452204cc67f270101d63838ab880e319fca13406f849640aa031d0f103a2323201bc0331b2a2cac26f8d7880672cecaca8d7e800b2f0c4ae80591425000e03180330006113c01880050a0213f403783ab02a6128c3f887c106e2151c01b406f9c22018e019806302a6055470440638066000c22780310a0213f41d4934d050500de1f08eca8007000c0028125006e383c01b8ea7006e018c1d7855102ca018c019950d1d4217dc0a9850109fa1f643f8936d094d00de002803700c500ce001800500c602640198e451c8e00de2a783b1006d00ce04c800500de06b4019801f21620012019c005035a050c0318195000a06b40ee81430066018c0f78217016a01d401180ef00e244ec1ea817280eb050c031839f0286018c038807f0bee457c1c5838f082901be04c8143000a06040378075034607947d24075813206040f78005006601bc09a8f0080e300140198ea102ca1f6439380e721b639e2037c00500c601bc03a807128ba2c0485e8ca7034a0f8c0c98ea108e239e20d2c50309fe140427e84c31b520fec6eb41818286018c0c08195873e001401992cd26c23a8473c847102c906060a180050066018c28184fd036e4b3402d81811d423a8c1fa8433078e36820c0c39f00c505ce261951c8287000c002812587b63a6a04cc125013205ca05ac3df0009026600280630bee457c02680ef006607bca3f81a3035a026405a814303e505ce0c08405030200141fc81732a5106066fe83ab000a13f40c081731af106066fe83ab0302000c72381250a0613fc0d28d6b1ace0654289851118b906960018e47000a0fbc72483e11ca616f447841818a06140427e844882e70f7c0ca4125883e392c3ea8dfd075604940ab8e3e824b140427e8435094613fc28087ed0fe21f943e0841d0a360dc2001c12506f20dd41218181000a05cc1ef83d3000506060928ea707460dfc3e587d702c9000e3e387bb03021f2c3eb850309fe000c28c83b68303)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3d041408f4e8a8b0c34185801c88d70c6c4774137826e056a14bc63d0cc90a16090829681e703cc2354073802a01ca00fc01f050914d62a786ec80f307a403c452d99b214ea04ac24901290ac62e782b08a4716a458c451b9b06401203cc1dd00f114660568da289c7138c4d9446b88d65564a744505a1ca2b12259d191297d12b6793926903a245f440444a7811a46e423ad1a11309111e18e81fd09ba166470586cd2aa50dee30286f506f510be316812486f70dec15843bda3d207248e843a38fc60fb41bc908a80a7014c05492ae86f718ac32e42e3862e4412157c60b0a010a8e188808d04a50a6e2da820106f622143da83a311cd0a2e0a98002817308b43444073803e01cc05c4289a87e2abc1678a3e8507113c00142338136082c7d942318a860a0a110ccdb1a6a0b04641420d89b247fa0f6c13121b9076e9fb943f14760b3c55541cd842213d48a9418d840a07fc5364189a2ea19143fb416d82da335463d82c51ac105b667d8c58822729448e2928681ff07ec102893e81c727d41668b1e81bb2ee498c408f8e2255fa043c5270a6218f4916406d83de047c106805a80d744243d18474808f0814280402d8bf610ba007c0c1152d000607185e30002003c9bf853525d5003e00092e10006038c2f18ce507b201b402383d10b1e01ac0438cc9096611540078ff7043e019c797802d01c2037c81f90190bee0a2c02ec64b086100b61ac802d0e461c9438d873d0e9a1eec047810d00b2244a007c06b048e3fec00782471cce03747ff400181c60f6402380010966038c2a6805d244a000a043c903208101760008efb008e038c035806d07a2163c07d87cf19921f143a8880502260174007406b9dee091c786405d80023bec03680fb1992152402e8ff705461ba202ec04300023bec071804707a21f3c3dd90f5005e0d64123940b207a038472c8c5f207d003e7e482471fa5000607183d900da011c2a6922500063bb4016800f03220624043818b209e3ff478b9061043e1f3c3dd87c50ea20004139905f00ba3f5a000c35900062ca480f871b0536054c000400f81c61534912800307b20f4403680470b1e03fc007806b0132044c14d90651fba3a348308f1d01ba4162089ce731e06407480f90211f9a03761d68446813357e482a406b81c6178c1ec806d0a9a489407f8225002e004c35786a71dda163c2d282890b5a01ac985828f0c9656d429887b9275a415c4378b2504ca2502035c2f501320c845a081151629003e2a6868b244a3bb40078ae9275a0c8c2d295b52615003e001802d1dda044c007905120aa2a8c80d400f800600b496c806b001e037406f8b291e063f34810818d00b9044e001802d1dda1cfc3a0874d0f8a044c06f8b29158e243c80d40ff81c615342f1948107b201b49128eed07a2163c9f380ff277e09941a98d010c5605b40e694291d020b7489b8663255208bc4408dec839b05b459e8b4516820ce42da866f0dea076a07fc54d044a005c00985e3292a50cc1ec92251dda0a3c146864b0f72415c07f83b3164903fe2a6922529663a049ab8abc80db0f74071404781c60f740718f4507b203fc1e88f55267615fc0368f591ebe3d4c71080030f9e1eec3e287c121ea20fc1de84ad09563d5c3018f4d01be0a6c023850481ff0f647a983dd1eb24b8400184551dae4b8460283ab132d038e07f80e321ca3d4a071c0ff1dae073407f8f5d0a8e0d647a2857b043e00ac1d681ed2baa4b843c491970ab6010c81984a70a2608cc9968f4d046217ac1578815222a1cc407182e300bd07b60e683ad005603fc7ae854706b23d1410f81ed0f12453400b9197008608847a680df0a264cb4118871b06dd144e1d6802b0a8e2282253d3d1264908861db94652176193c155822a83db03fc0e683ad1e8a3d7475587bb03da3d34289919683db0a6c29141cd9eb603fe07f878921ca45349708f47002e009400191972bb6563c0e68fff0496418a0e6c35900860eb41b790d7264a0aac85d81cd0496502c06f9022839b0eb4021821d06b240047f990331006037c04291ae81ff03fc8728f4681ff0d641b4802f0442129c78d900120c64fcc10f8067039a57548f8803904660aac3ba91970e6e010c0f6805f01fe1ca20e6c4a72002019c10f836927e6418c78d802f06b23aac3dd87c50f7a435c39c8823232e57a402193251f7a096438d92f9018e0732253c22104963bdc7ff935f0f76435c119800326be1ef441187bb21ae0eb42a4802f06b2465c10e903300864c947de80c7010a03142534233a3e20aac99291968443152401783590466092c77b8ff3044217ac7ff935f0f76465c2ad90470b262052119d0230bd6400410f8f1b0a9200bc1b4835920c64fcc8cb95e90ab608cc40a836f8f760dba289d0d70ab64c9438782ab038e3d5a288cbc3177a223c5d34503979e2f2c24e8a068a031be4a95957a89ff084427a81c089fb0bdc8b493da8277085409d816289cb00e40b044e39b36364c59793c51b2d13862da80ab19ae480c12d413b82761d1c748813c898f1f8c09a40eb81de17dc07541ed94ea212a0d1c1a30f1a096a0f0c5a90d521acc1fc83d107f6131c0f685bf07ee07841ab41ed8b52169430d85f703da04f2263c3d11da90a0e1d491d923ce0a0a0afc15f113112fe08f80030247048cac344bd992e233c65d44b9823e) (ReplayFast.packedGroup 6 0x6540b4816b1a36371400f908d2aba4bf48fb94630b0e2e541e085c8875b126c641439f87f23242121c953016a251404b89bf04862714223802c86970f7463e4243816a539438982430c8255fc1cf82ba848725ec1a18a67131a0b0c2fd40b5812e5394121802d0dca0c7c19280b486030ed45fc40b58686299c38982652ace0cac24280b5221646ac68c4243812e00b45e5871304ca1c7c30a832b1a3646ac6e740978bc2025a0d8d1ab0655025e1218097080a2c9204bc02d06865394533918503620c04a5e805903fe09941959261012d090e016834329ca299c8c281b1060252f40ff810504850c065a28105195106c6a72811f230a0d0c5338003036232a4161856d19e106c6a72811f00060d0c53381b115d20b0c2b68afa836300b4a72834314ce07dc0d8897b04872df40468f8b07f632420d8c34329ca299c3a3811f00064614161826506560cbc0d8898d12a600b41a194e514ce217441d875d2aea192c235842d28a626f20d8c02d04ca0cac2da80ab0ada49345c7419d8c0a198a0aec11f063500b60ae81b1033a2d0432e89c1054e02340fc8ca5062e0c0446584cb21f21ed40168d5104860d1a016c19d0362057418088cb0cba132c1538b41194a0c5c4e0808d005a05ac2738dc686030674652815d03622a4433a82c30ada33b20aec3ad0cba27046e5819d16820a9c046815d1aa21c1418894d10f6a1d244c28da30602374c48c8dc70cfa06c43838675289a0d2c7f6861b0c3a1bbc8089123010e0f242648160875b05746a8824319490d2e33181b0848706c416682c11522424c676415d84ca0c046e981b12ace05745488dbf025e06745a0865d13820a9c04681f90656090c0b4816b1a3a371ca3183212a5d06c60ce8b41054e06c418e8dd10de61a2c32e89c1011a07e4180834b1aa2388c7a191571b8d0d2e0d88301033a2d0432e89c1054e02340fc88d70f6a1d241fd851901990c060ce8b41054e19744e084ad1b9506c66e98dd1033a32941d68dcb03620c040aec19d02ba2d020d8c2a7033a2d0418b8dd10cba270404681f91aa20b3c1a584990f6a35ec3a481b0875b0a9c0ce8ca51ba246146a886ff059e0eb48b38674875b06745a0865d1382132c274843c86032a4408f954907590676180819d1af6126c6e585e1093e37420cec19d0603168c54841b1930a189a0cec19d080a372a0cec19d0a1a05249f495672809067628681491aa212746e881b12809026e00d809b285105768c28dcb02ba085432e89c103f235ec153808d0cda34740b484991ba2424c6768265289a0cac2ee8dbe82bb19744e08679042a19b468e865d13820fe46d180ad02d20cd418091851b9607e40d6956f024e1d14881819701f60572016c65d138207e40ce875b2192486c01643018602329233cc08d1799026e04d80a11edd19d608f9549000519760f78a91081235ec206849b1b950fa618991fe8363168c548944d1ba6198c30291331ee6372c652928b059a1ed442187e307f210246e38da3138247541da83e906f206c2313c3f91b4514265dc8626846f464c11b85090f3d19165778ae9099a2bb2316c01b21b515ce2b9801b1d0910fe1328bec86370c6c21f46039aa6376c76945ff8e0e231a2fdc11f297a000a1d6c2d100050cfe1d6833f1ecd17c68918cb2875b0cfc3ca43a18742337c78443a187420eb481a410f8ea2113c087445f874a1f4422f45ef8aa24d3a2eec1330485174e26f808d282d12b626e84ac8ba3081404693c306221ed43ae8749019a170e0e881970b7b03ec0b04515892e35fa17ec2fd16ae11e45a545019dfe52d2233c467194512be0098cb688f7139465b447189de4722153c471054e2f545e6847917bd11c65e682a717aa101423d8bbe854f2f342de8bdf001e12bc50788e117620a9c5f288cb21262e4c5c2801d058223fc2738bdc854f2ec42578a0f03de2564470801d03f2170c5f38b0309be475c30587b10a021e745ee8515170a0cc408582cf08e20a9a2e1c4af2ac6283a2decbcd0b8616f4247945f17c9170e31f85c28b7b2f9c2de84d9179916f65e685c30b7a559c5d88b0323fd170e2478be48b7b12bc2c18a0e895f2f34257849117bd12be5e684af0bc216f2257cb850292192c25745bd892e2f92257cb93058612ba28ac01d17ce2ec437c81fb174223ac5c245058c7e511a142c2851a4113f654c8a9d0b32282210ccaab2ba62842016c2650655003e00788e109ca00b48b989e4805b0584007c2190e2e14543a3919b04321c5c28a918509ea099410c87170a2a1d1c136800f07f616f2007c40504ca09ac136866309fa524c136826b04ca1014af7802d180a198c10c87170a2a139c1fd800f10be485c24f84d4805b086438b85152b06139c1fd800f801e00b227ec01d156a13f45018a111426508c28244fd820a13f22dfc32f0e8d075e49a8939123a24940eb891e8b7b33649c141c18036082c0e043c7a24645cc1e345b9813e1c1c27c85ab8cba4a6c8b745a3803605822c1c01b2a7516062d9846e8aff006ca14457d848e09344794577892e0caa2afce4f08290a7e11695e480df0a7c14a8ff500de3d3a0c4c189057d006e97d801a828720bc0a14299853240da2a7c3ef07c9006e00d88e1027b082c87f813c8037082c87f801b21ca48942938d848a93372c6d0934b1a9d058e10581628503)) (q (ReplayFast.packedGroup 6 0x43940f785990456299453185b304ce4e4c50d883b01660e8a115c26b081a07bc534849b15622912069c26b081a07bc6af8a7108121862061c06d081a08ac16680c3197e102424d8c8e818708ac10080d700da0c4c11b80d307fe030a11bc0d704561034135806d059a09bc24d8409086e0ffc33c422b81ae10340f7826f07fe08ac51f889b147228ec5188313117508ae0f783ff01ae01b4135840d04de0b04185822b149e4bdc52988b9148d08ae0f783ff0812035c036840d07222ac411b822b0f52189c87284fd211508ae31390e5081a07bc0698a770b32422a06bc06d03de035c11589fb058217744fe422b80da035c2ee901481af09ac20681ef175e2804204849b0865034e20681ef04de4b6a036c26b04de035c036840906ce034c14d822b0c062c72115c26b04de07bc6ba84470c3208aa14dc26b066210340f78b1b14d605746af40c38b32030a069c26b03de1034036946d21b2034c26590e306ce0ffc204833107aa099c14d43d5881a07bc137829115490a6e8718435081a07bc13780c30b561664554829b188d0d9e06984cb07fe1024135806d21b210340f7826f0a220d9c8718a0d04ce15221b3c65d175d034e204826b00da436406a862721ca10340f783e501a60d9c00e8511175e2ed426e865c81a7439431380d507ca0ed4069836781aa0d9a069c26b03de1034036946d21b20d1c3da87e307fe102400e851101a62f1c918826716d9034e44783d480db10242b3806d21ca189c06a836707c901b627784cb07fe102433680d7081a07bc137806d01a614642e586110b922a942c08a828b9709ac206826f1c6600b46a7859911191726084800281a71024135840d03de438c06993a503de13241378203092200b42cc85c881a72ffc2e5406d81a600e40364435881a09bc5dd84348cdb035c135840d03de1024a66856706160c64538849b1abd1446288801c897b43640bb850a81af102413784bd086e19b413590e501aa000406994ad20ae093406b81e72512551a06bc0d70a4e14bc133932e897b19b4135840d03de48a4137840907fe19e434284bd18f11a160f794ce8cf3532c6448c71191622ec640466d881a07bc20486ac8cbb126c67f462d84722c4a21ac26b081a07bc1378a771a7636546c894cb0869189e204840d03de189c2fa89dc8c4f16942d4809d172d182600094028187103413380c28c0707bc11584090c061824223861989363502304c49b174d180e24d8b108bcb4e942cc94388bbb10340f7840907fe0e445eb45c984de00b4ab58e32812f3c6c78780971dad170e17c93ba8b5736cc2cc8db689fb07bc137848109f9159e2068fbe8a930a9c5e3829b16d9146620681ef274913a68d58a5a818723ec06144c9891a299a23ed10b2b5e531220dc37522662e6a1b3d09900010d861f2836722f10d6e00d8118803f09ac00f40458af215641ad853f102a01141ad90f50e36106c1b0950688d718b48c341178cce045c9be44679b5628fa21ac20109650fae22c861887932ee4a7d43c38d6617d21dfc1ef165e26cc69f8d970ba22f021c6c7070b550e0e2f2871886fb0f0c1fb43678b1a1a72163c36715c627841638ade86cf0d9c4f382c113c50d9e16682c315ed038e23e838d05a2038a02dc1af00b50ba66568936848719f4a9e4241823e1402115ca711402111c4f3416f89b2299a0acd45b020e0424577412f9fbe10d47f040fd80362362073c5b50df6176204bc3831ded022e12b8240802300442dc80fc8023373c00880fd1946022c68d801f137e353c04b909319d5025e00d8205257e54ec6de4011951e328c00f8d4f011645fc6e789bf005a2f2c04b801081773fb407340978b3222f41df408b803e09c4651801f1a9e022c1858bca811702ec016801f1a9e1c0c4df808b0292328c166834f0f6a1f8c3d68205066623dc47c864f012e04bc0ac85491b4216cc45e94a5015a23549c883eb06fa14fc034802703264c8c41090f50e3605bca8341598116007c6a78ca3059a02ec320802d0e0605241a787af0f0602fc2e3826302b255d417486ee82b32f2c116802d0e0e05646e740978116025c6de9183045502ee00f8d4f0116328c166809701762f2c18583f9045700b400f8d4f0e0626fc0a4834f0f6a1f8c32785491b4222f446a93910a7e0d9a05dc08b19d600b400f8d4f0e06052465182cd069e1ebc3c187b50eba1ec43d087ad0c6e493c1158b3f020a0c345e58b3f137e081487880bb233108ae1398d4f0e060ccc8a28dcf08ce090c6e2822b0d11090e33781250b663684af2822b845a2f2c0acc59904a103f659f8097005a007c6a78703137e2f2c87880ad077d02d61158848812f00b400f8d4f1796328c008808ba9ca2a3a029c5c321e100464df8205061647143d988370f5e20bc3da87490f621d4c6bc870311ee23e416680590dd6014c48581d5014e02ec04581590b7203f46e780112b7a0d949c985410c12159c2d7876a803f025ca7280b52ace27aca728097016a0d0c53386030486559c00f811f079204149bd443d818a065a1e4c0030686299ca6b848519ce0b0c64f401f823e0d0c5338713005a2cfc651810500060b0c6758265065616d4055801f22361fec0ef8357179608bc68d8321249a373a00fcca3023e2cfc1a18a67020a000c1618ceb04ca0cac05583390c8236f409787130f1e) (ReplayFast.packedGroup 6 0x2482351c06d12a51a76036894e8d2f01b44ab468f80da2472346c06d12a11a26036895a8d0b01b44cc467980da2652336c06d12491986036893c8cbb01b44a6464d80da257a313c06d12dd1866036896a8c2701b44dc460f80da24aa301c06d1271177603689d48ba701b44d445cb80da26d22e4c06d125116f6036898a8b5701b44d645a180da25922c0c06d135d159e036898e8abb01b44e1454980da267a297c06d1375148603689c88a3f01b44e9451d80da268a28cc06d12f1144e03689828a2301b44c844fd80da26ca264c06d137d12ae0368968895301b448f446b80da25b222fc06d12a91176036893e88af01b4499445580da24ba227c06d124511360368936885701b44ed442380da2622206c06d12351026036894887ff01b44a343d180da27621d8c06d124d0e9e03689a4874301b44eb437d80da27321bbc06d134d0dce036897e86db01b44984323961e4d0a17fc31f21661c7a17dc4f5097d056619a8158856314bc1cb837c809b01348728f1e848305241204231807211aa026cf0d0062013476c802f05fe3bd2097cce5197a11ca095c599018d01360188f0d00da01342ce83df07b63c8c78f84552c0608c477a40eb8a420dcc30385a0818f0504084406186b2449444e400d8a7e0da4a3d889d0f7a208c0068f0d23b23bd2006c36928f605240b0889d0f7a208c3e087f1107e1f143a087bb0fca00bc29f80610a72031c005800d00863f4c72d851f0cb21934a84851d0aae173c158922310ce04ac1b480fb1fd22414075813f025e108a158c59925c221947f4412b889a04ac30982b1100e23d214cc3a1206240bc1d38f0484d728741178a5684cf123ca7e4249840e07fc1338d3b11c2298a0fbd1071a75034e08f80d283df136c1954147843e0942084c1ef14f2051c1248c8b021234f416685e10ce9042601681ef14f2322c084814704921d1c0fb826b000606e4958426b828e092464581ef14f20b0c2b68cdc83ef0a9c14c8d9903de29e459681f704d609944d88c230eda102214cc2991a7a092427b81ef14f2322c166867485334614124cd91005a0a640f7d4e5028f00b46cb824905f6051c1348d9706462cb40a38d3d10561ed43a481ef136207ec1fd8d6f015a1db4066414786da46146cb8c8b005a183c1918b2d06da051c53c81ef13621db40fc874705ea0d0c6cc83ff1e86455c6c54147828e365c1688c8a828f365c01682fb028e46146cc414786462cb46cb802d0d16182c1b681470e8e29e40f789b10eda322c311810b1ebe045c001436d9b2e0bec01643239b2e00b412488e105f7123c6c84299892229e2124d40f14f105568a28323071600220a3c02d165a2efc18e81f7081a0fec4d88d6f015a1db48f085d2821f314c5338cd1058631d2086c1470ffd0386124829881b314fc01382fa80bb006c8b14031a0860ec4836805d06ee1674018844f10721f1439c8f251c863f9202ec3b120da0ddc2ce815521060f741f0907d0e2a017408780d880bb0ddc84183dd07c2167438a83d120fa0ec4836805d01b31f14a3d836c80bb0ddc2ce829320520a8484283b120da113c0aa80310ea2043406c80e12176017483d43b19e4a0ddc0b0859d02a20f6c2ce83d720fa1c540e28fc086ef01b4792804d1ec6009c99d90831fca010c254907700d2115c0ab837707360ec402f90750e62157422f87c721ea0e1483d950708ba12ac215437786ee115e99d90831e4a3f94021845689533c9499d90831fca010c1e68457a0da055c7e843778aa60dda21ac797044901de10a807688671264208442d8a264cb220dccc108ad102690d8745220600b418e84df033e042c64543ff9cba0ffc3798d3f04da365a1ffcd4104da36621fec06d1335068e19c81a284d301b41ea826904e10f561df807994f6220c47083412b42314453d864b042e23848ba842d23ba1b9c0f7826907aa0ff403c8263014a07a420482cf07fe35c2204c99b1a7a2c448348d331a6a099c2d9924d019a35043a2953f220649e469c407998a229ec8ba807904be51721ffc2cf1366365c79894a487fb02fcaf2807928b90f5653d88e103de09a41fd8b50877f09a4628850d0c9629ec1ea83bf28d20b3c64243d598a242dc53d426f891e0caa134c3d504de0ff41348c1d18490ff6137840b04d23082137c26f08161bf41ff80ab07aa0ff46288139081243c40b18b2f164e120c59544099a7e34dc2418d3a87ff102c1ea866084df102c1ea826f13550ff6205913f07ab31441fe8ab0874716f40cf436787f635c214dcf8b07f634ca119c0a10465099e0fc8205162108de10288d72382439a115c9832aca0a9a095c44d095100ee0b091730076168c5c54129825204ac394419587be445a0acc169032903565b9802081a7048c2ce40c3a8f231c203ec545216901b603681ef00fa0ffc204826b21ca10340618707289a106c3d440c3a81a44fc5588a4280fb030c06988510996102431390e5081a07bc06a826707ca01f4000943881a7102406940d7823e000c0ac8e6481a701b40f7840d251e513454940c384d607bc20680c314d6353c20484951a75030e0f780c304d610242648a628187126c248826b081234d2036c26b0c4e439420681ef04de01b406b80c301a608ac97b8d5b08120ffc1c88599211634ea115c3ff01a609ac0f7826f081235d4204826b0c4e))) (q (q (ReplayFast.packedGroup 6 0x7c04e80b90a8a2c5418b83b8817302e435a84cb02460b6438380bb0dde007c061863f0c7a403430d809f035604340b084b921c6035a086c63d0c7e06ac82280310996193c07d811f01da457c825814907ae406481f810d2072108481d8ccd262a100c01680110b9e438c3968b15001a1c620d5c3d70356412c0868d85044104361cd810c83570584087410d9bee3c8205cc12305b21c1c05d86ef003e030c31f900d013a186c04f86bf05ea02e40878161021e03ec8af81ab03f6043416081f083f707ec1608ceb19d241ac57d41fb8212152458a8cd11a96353c6a68303066e04cc240816b0eaa440c69a8193101202b486e8d43080600b20d5d123098902e697d809f003e027416c870701764034377863f0246030c35f83b702c20bd408f84b901ae17ec4f580030ff2041413687b10f6a1ebc54587a10eba1e0ca3082e5140e4e1c0468a8d0172093a091c2d901761c1c377863f201a027c0d584f31196047c6298003080a381c1fd81231736415a0d5c2d90e0e02ec806801f013e21d408784b88177187430d837e813b007c04f8ae918ea06ac00f8c75013e2ba40fd86c905b2186c30e87070d16027403f8ca3057600b48dd91c7099613443da87ad0f661afc65087e3221220dc19686ef017616b47cb8c910e7652fc8d4832b2372023429f90e122350cb631f83c520210aee04e8ca3080e0aea04ec40b003e10141fd809c8607353c6a69389162909b6a288a48803f09b400f42e594b2041458342d98dc2517a15dcc830902513464f41ab86222df20d4c1a903560f9215ac07f2bfd0a761a5868084930814124407180fe01c2148c07f0c69055603f8154851f01fc192870d21e5024618a809084ab00ac1b740ed81da3cda120c149052101ae182806a83c3192493641a7849a0faa097cb2b011a1602096c66305ca1d945a18dd50aba2f3c9e28dcc82131c5416c83ff096d03f6884925081e3540c30684e2816f2f4404ecc83005a1b2464894b918e901fe07e809d01e2178c202827100fe198c05b854d07b20fe41ee83e1076636940e5847b26763f0c16e850300020b441618cee81fb03c4202807f0cc611ec0e140f1813a178c138807f2aaa11ec4ee40dda24603f204ed2e3013a01fc8728cb708f64cec00980dd07f6277206ec09d00fe198c13280dd06ea29ec03f86630bc62774a2186430001037603f80b70bc60e441c983952756316c3239495275e1a942918285038a3324574409d80fe198c2f1858f080a09941ec83f907ba0ecc1bc847b26763f0c01693ed0ec21c0c49d407f8786030c2a585e300fe037438685a522b6077c132809d0a6217dc66c888903c212bc1cb409d8a96030caaa80dd0b4a456c0ef807f013a1a7c09d853b08e6509489f40dd87b2037406185e30e26430206ec0b70186152c2f19141023a01fc09d938b01e204241ba83f301b904264e880d281e3030c2f19555082a01fe06183d90bea0fe413285e319ca152c38685a500fe14b2061c3d90bea0cb406180f1121a152c2d2809d0d3e1acc35880b70bc6163c1d98473025a17dc2f985ad04820aec970847b056a118c0dd8a67297e5522078c54b0bea030c2d2809d0d3e1acc35480b70a0e32f429d923b00fd030e2fa86b3065a02dc2f183d9018624341a08507025e0dd2061c5f5065a11ec0dd92e10d66178c2c7859d0a0203c406189e914061724084870304a903c61ec947a816f178c2a68cb7002e02dc2fc90bb01e209c47cb84b50b0a169446186410c4103c665b8017016e42ec2fc94d701e2188a05bccb7002e004c99d847b21ca4b8c2f181a7016e0c0ca4a94330c9636141cb828f22b251cc1ba8e812b06135460240b7834e02dc331847b069642b41a2930a834f02dc331933b08f6439497185e307ba3f0c22482d313ba0d14a0181a726160b8400040b7880a0f1c2a69317060613dc00792e30bc617e42fe80b70c8611ec62d800105390c0e2f19433060503c62d485a52b6a077c0788532878f15b41fd8ab1078e4fd23bbc13b251d1db66138c2116ce16849e28ad08ed732a40168ae919464f1436447678fc24ea23b2cd050cb2195c8534763899e470a38cc86103a2432a25dc5811842362468788fd1779108e38c8763059a0b0c21141858e26199203dc185097601ea0c0c339015606023b0c7610da90ffe10283fe836b288454f81b514b501b6036886c845701b411542e980da0ba23b1c06d1ed51d860368f7689c701b4271401180da00422fdc06d0bf5157e036855e83af01b40eb44d580da135207fc06d01fd1d6e0368942896f01b425b40c180da03023a9c06d242d078603681e0836f01b40db400580da00123a6c06d1c011cfe0368dfe8e7b01b4701427780da09da39dc06d1bf51cde0368792837701b40dd472d80da3ec21a7c06d069d180603686008e5701b46a941a780da069a394c06d23111c9e03690688e4b01b4a46472380da450a058c06d01611c7603695268e3701b438e471980da5082051c06d01451c5603688868e1f01b496b46ff80da49f237ec06d13251bb603693fa8dd701b49d346e980da4e6236ec06d227909c60368270882b01b420a421b80da086a36ac06d12591b4e03689348d9f01b44b046c980da25ea363c06d12e51b1603689868d8301b44ba46bd80da25da35bc06d12e11abe036897c8d5b01b44c046a780da) (ReplayFast.packedGroup 6 0x6040cc8233006506660c084cb0a1a15fc01b41818b96081c0639113101a432440491030b46058459880fb03322f0a033c1f104b901063809209101a20dc86488070f464424409816b09a2081c19c85b50156060412e911b2ae2431496293470082156c03380890a7e04a40d24441891e174a1e2c3c5086505060a0873681e30504078443782821daa05bc141016d08ae0a0822a805b0504016401182820042219c1410ce910c60a0855e83af05040eb421982820862153c141054d044e0a08112831b05040c641db8282076a0b6c14102d910860a0954884830504120441582822e120dbc141036d103e0a0843685d70504175440b82821d32203c1410e75100e0a0911e87ff05045f543f58282146a1f5c1411bd90f860a0894a87bb050466c43d982823a92068c14101a10f5e0a08a4e87a305049f443c7828250121e2c14127f109c60a082708787050420a43b982821b4a1cbc14115e10e560a08c6a8727050452e438d828234ba1c0c14117ed0dfe0a08a2286ef050464c436f828236e21b5c14115090da60a08aaa86b305045aa435582822a921a5c14118750d160a085208683050428f432d82821472181c1410a250b960a08b1c85b7050451d42d982823582164c14119750b060a089f28577050462442b182820f42146c14118210a0e0a08cc284f705046ef426d8282310a12cc14115b108c60a08aa0844305046f5421d828237ba0fdc14114d9069e0a08b48834705045ad419582822ab20c7c1411ac5062e0a08de082e705046f8414d8282312a08dc1411be903e60a08cb481ef2fa4783842a81d70ebc2ad8043104a15c2070cb390821033e2a891270c4902be10d811a812f0ddc5da808d1641012617a8048812b02a40674093803e0e32034c3d30329019619890d9009901869a882e106b60ca2024c03d21b100be32982a4802b04242d186008017002c8728f0e8017002c03f8f1a80170da47798f190ab60874787854706b2002c7d695d907a63c4c2bc828310721eec40a85e726aa3c742f585e91e063c5407c83df0862192c146400b9de63c642ad821d1e1e151c1ac8ed70016025c00192e104623c742208f0308a603bc2f58f172772013412686911f0615e41e78f1280173c3c78c8ef31dae0254116855b043a151c702912d0f761ef43e390d721ea208c0058f1120ae1a1c0248f9f25a24cdc31785b30b9e48ac8f5878d00d215e4a8381730ce60182005cf0f1dae44b43e287410ea21eec86b8f191de600bc04a822d0ab6087407085cd0b9e0ea48fa86510c9e194c78e92e100060054026824d031e4f8436c80930016029c03281ff029a068c1144015a5c2000c2a883791e1e38148a6927b00260054781858901be02bc789858d01ee0fd2057d0f5005e151c1ac80690af24caca838061015e19cc26383ec81c33bcc78c855b0f7a208c7878547075215ba04bc0fb05063c3a04acf0f01c203ec14180e11e1e3b5c77b824b0af6025478c80670a8e163c896859f0ef2025c90c87bb0f7e173c0c7818b032243bc3f4823529c202ac338876e81c3000c04a92e11e3902567798ed71dee019c2bd824b043e3c3c017858f1e32156c07582352602096416a8095034e11648e5804d012e1a2c0c3832e812b3bdc7878ed726ce3c5c033824b005e151c2c7800301c244b404b87bf02d20254923921881c31814220823107023c0c070804c81d7151c1ac877f21de43543e1882901d620620afc5f10ac21992076c0ed02be5662081c10308c104a60ec8193264a04a43ba41f1808606962bd8067004e017c23087310e6a43bc40a809504f64c02091c12318f210140fd412398ea1b040f88ae303f2069463d81230b6602b4380848f09b64ecc248847908220de451682db18ed07ee0fd8c7f18e21b040f88ae303f2069463d81230b66088486f883b0e921f8c87383a5272108860d28c7b03f631fc37a8c710d8207c457181f9024602b41d782c883e331d42d18a2d03e2124463c41f18bc2168c51684970821048e63981f107f2069463d80d30442168c1fd8122844331c4516849518e907c663981f10822100463c848f18e907c62088c7107f6126463c41a584da102c63c81f10816069463f86c118f2168c57184ad16ed069611081a504db101c63841a5834a31e2110c40f03f731c463a80d30b7507c624d8a2c835711d49c841a581a610ca091cae318f21b0463f93c516ed043600f870727e103d6285832928f501d600f807481a7007c331409f803e1c1c8da409d8d5a31e43818062807b007c38385ff2ada110a00fc61d044a027400f8017007a00e4a2f863f25fa118a04ec14128820274350861d0e0e1bbc31e863f07ae36140098224813b027435086b50c3a027c38380f51fda0f5c377863f28f6034c808816122e6412c158409da882027207ac4f30829030e8ad911b03ba326a04ec6a10d6a02743a38e910e0e1bbc31f801f013e0d5405c8317229102ee04687010e3102e6a038479092227b204ec0b902c20274279809f0d421c1c377863f201a007c1b5870901ad02e604f811f0d421c1c80680ed0d6a448c177890c813b027c2a2861d0d421c1c37790110c7e403435a801f0c36027c48680f5045a163411d952f013a0c5c58b847904e2102c58d409d803a2d94785868d0e7e2e345d58bad015604cc0b581a503461fd4855401f813e)) (q (ReplayFast.packedGroup 6 0x2b437b92ab099e4a5c40390cb04960b7a0c0c019030232743b18c94830316cc0ce883b03024e4c65c419d80321c04103880f0bbe143a0c0c0ad0b66006438082070f4e20ec9c992a70bb222c44598c6f0b2e164c19a81710cee478c7f78135049617b42ab81ab035a14943288465056618e20b3c01900a6081c07382f5072e2bb4570813791fa04a61328aca81cf0bd418f8321072e2bb4abb8af480a70bd400c81230e0a46f43da880f0e92014c19391ff01ce04a4322920906e60af464a41298032048c8ff84cb237a1ed43f19117076a04a426d86c9011a101a094c45d072e46e457340e785ea0064091805323fe132c8de87b5101e0c9c8e4801902461c14322920909b6328204ec3ad1465014e02985a30385014e2dc805329ca027400c82db01cb1244016409d85ea006409191bd0f5e20bc8ff809d1952067415240c3893628fa029d4e505ea006409181190652014c21191bb18a6027626c8055892228fa029c2710c8255d417094411185006602a80c3044e28e40728cbf00a60d6c00c85b9205900661058137003209c2029cb830186048c356820505921c0c04e82f514a21ed43ae822714722bbc0c08052813b039465f80550186089c51c8b83059201fc01e902d22ea477445f92390716132c04e8aee81cb0154061822714721ab4091820505921c0c5c18365062616647b494bf0f5e1b3441786950caa539420840c388a203940618cbf17060b2435685b5015621748d5924d106231a45779109271605dc88d86d7193503965c182c9018632fc2cc86f50d5a0394634831f15de06040fc921f08a103965c182c90186116465f40c388a21ab430a8aef03f22e0c0c083430592486c902874318d244a403ed1090cfe030a02ac47300fa28e4113826500a90216132812280ab01f451c82b702460154ab38cab08fe328a02ac6ad17ea02ac03e8a3903fe0b2402a80cd0e8644247d6911b045a00045c140558592104437d86ad17ea02ac2da833900fa28e40ff808500aa122c0738cab106a20c441e864b0f42442462b911b0c621ccc0ec822d03e6049413981670cd231a2042c2c908221bec15b81230d5a2fd4055878717060b240c085990c2a32fa02ac2c90ad20adc09186ad17ea02ac2da8339001601f451c805100aa07fc23a839b115622b403f8039170643940c080850c2a32fc2cc939320a620c441e92cd04aa04a4072905a856f0adc03ec07d00362bbc13282c90d5a2fd42da80ab170609fc9268c690d8632fa23ac6ad0016322402c8a3929ca104403e9101190901f6356801b15de07e407d82c902461c0c46487b50eba2e0c03e8181233243c2239c003001605840a98a38856f0d0c51c822788f60e6c091814905921ab45c1827104ae11d462b92f711921ec43d0848108220adc2458473044e12c2240c6ad059223243d7882f0cc6034c30282a5197d11d623d84750c9612040a48af302a6198c9708002890311ec0ab847488f7048c16486ad03fe322424f841101a632fc5c18599062652fc366819d293911d609182c90d5a07fc0a4800b2bee11d486487b3238a0bd401e8cbf11ae2e0a23ac6ad03fe439c239c3f9192d118e87c883a88b346ac228c26517e905660fc8158889317bcaba444385ea00f221dc26517f50fc636391ab0d3903fe07f820511c21a9a1a3d32d008641c215cc4f300fe1c2c15c803d157d0ae603f870b22ca13dc08f8093230a0d1c62d843b1c0e1c2c32583f1076e0ae221dc3fb080a381c8c2834700ea29cc2d3839106e90d1e17a84f7230a10141fd81bb023e17ec21984b9097e000c1a3870301a647cc21d8443093e114453f4443837612fc25c8433068e1c0c3d887b3108e20dc21d94770ad61b4432d443ba5261042214c3ab20a10fc635c842908750b9e08582e687af158c9c2948a879f076caba83d685972fd451082c318050a460d1808d056107a6001865705ed03869648e9101c105d61e9829104e210f416581e902ea05e41f8826285970a44138843d09ee01fc16586e3079e161c2e28ef10796046430443cb80363eea165c2cb0036082c27c81be859704641e5843d09ee0b2c8cd80930c110b2e1488271087a098c1e782ca87970f3c15a4291841e0c9414783cf052219ec1e983f9079510f627c815522a10ea61d4865308790bee134808d05f510f628b85991d1d0e7624e95cc85f727dc2cc82c084d3180c2cc83b8825704ac0194181974a1ab20a7c2170e2200cc14b93c10be200ec1ba4033818e172c0198d95029e29f44708b31039a350438182691196132c0c04269839a09a40e68d41006636540a78a7d11c22cc42e580c705f6366c8498f7307f633846c38d730266421a17dc0331b2a053c53e8d7f278253720e6c033001e36520a7c14f029200cc6ca8c8f2a660b442b68d9a829f05240198d95029e0bec45741b9810200020a7c14f0662053c0058153000600cc6ca81b9256214546cd414f8b9607fc0058153029e0e746a094cd0b96031c0e68b31210e35cc01983fb1b2907360198d95039a00cc6ca80c7087a172a1cec5cb018e350446487b50066365468892c103322cc4194839d087b0204a5283fb1ae50e762e580c711921eb419980331b2a3d4487b80c51b1e05c40c9423384ae09c20f8c085014e0e72019c033274506663ae8169087a05620c0c0631785026e265809a8067) (ReplayFast.packedGroup 6 0x444c40987b7237a048a03dc05316bd01b6247801880bb11e40164055854e014e00c805501ca014c0918055003201741cb80e7218d017602a82db003253942c183fe80a7014c208801900aa123c016405380aa014c01e8e910e260a0c16d938b072e0c74120405580ba014c02a803d0385017602a806d07f20172036c01900a600f407c841080bb00640298055007a1044247805d013e1c045748c91015a43c4036405d80a6015427c805c80db237c0914055814201b400c8055081e1234654405580da006436282070e02015486e922717f6204c3db880d2192028405386c5118246f4042405580da32a4362807b0032014c26585df02f2070402a40a180a6028426580b3018604a40e081790bbd04a6059806d147e00642488ca88167014c01e81c300a6028426580b300ba006401e8411091e01fc91c86c927ba2ba491b808d0bb502ce02980b3007a104400c80f9891e53c2059c0a1018601b401984cb0032014c05940c380da01ec36240b380ba030a050c06d0032014c05080b3007a00cca7280c28167028400c809f040e1c0486e9227082212645f68265077e224a050c019013e55a42d9806d00a60284208803d014f0fe464e40a18032027c86e88130f6e55a42d98897093a120c32c908f02460fe451891011925027e036805300321b1401e80b2813b05d4278406d80da0064345809d0d7a1234364406d80320fe404f851900da16cc10181671c15027e345805300f6027c105801b2a72079c0b1406d8032111c34580530a32117435385b30416006c9c99539106605dc0bc882f0d8e01b4451409f813a166400c809f02460c4c92b88bd073d027e04e807b07f2014c00c809f23860284ae386e5082102862658019040e014c51892cb1f160204474409f8032081c02986e50822099424e8a31142a15f47c5409d8b3201ec00c820700a6027426583df2386035418983070246083c04f801b1d22463ca0e8c64813f006486e82070e02489c00c843f0936099450a409d813a166403d801900a601fc04f81c50036029c05091c30626091c09190131ef23832050c0a10031029e00c807f1eea028651b8c86813f02741e183e700f60064029807f01020f6c1e9809f190e126c02e92ca813f166438082071c16225c85090cb219a425c2d780a707764d7a04ec3c300f60064029807f02f211c427783c10382476c04f80a1259a54e404e820f0a16495a04fc4ef02f206040e2407b803201ec57a809f09b210da04fcaf50e02081c86e91c3244e04a486c407b803202349e2807b197224642688123272a10ea03dc09f00324f14046870100a60f0403d8c6f23ee445ca9884cb038e441438c843721b203ec0839139147d01ee00c93c5060a01ec882409f80324f140468701193a02b4865807b89b632a2029c01905ea01ec0c380f9088e014c362832f220a132c2688cb92392445c64e83b5094d014e0298353026e027c00c807f033a02ce208848f0d91027e09b80b300a603e403d834305ea006403f910509b6027c208849d234e448c533413780a60c8400c80f90e0201ec17a813705ea1b1c1b981690cee482440387a3236605c2059c053064203e403d82f50032050413280b2826f441426d8e1a816702cc09b851881671c04059808d220a02b44c284d10e86319c0358bf281671b1c1b9864d241202cc03588068283014c190807b06a601fc0a08081011a1464363819d236a13b40f9864d07ba529c1da923c8283014c190807b05ea050428c86c703e61934059806b045e1e041274141803201ec17a80f9220a01fc04f84110cfa014c1a984cb0d720c840c3849904ca050409b84a703560ed41bc93310a6a0eca09bcc6304fe2fba07cc07b0032014c1328381060602ac0c3822b03fa12b490d82830e860c84035839481cf136c016407b80f6006402983970c2a0a0c17a831f072a1bdc0d680e704ca0e0409b80f9099e4a0c20987a6826f4834016848f2266104203dc053036201ec22e86150d8901ee0d880190e0206b4073805306a20bd403f807b0c2a0c7c637826517f623f4902922719720204287817909960f040c081be80f706c402982f515ea0c84570807b026e2bb203dc1b115ea19f4029832101ce0d4c1a8801900fe469c1e08243236a13b40ce81e702fa130429a807b0f320fe40ad8ae5093627820d8c1ad01ce0bd400c868b0b324a5c0ec91c3099606c457691c9065d06c6029831f00320bd40ec925703e606c463241f384ca014a0ecc1ad00320bd42cc805308ba0c7c36386712a0a1b220d6c0530032081c181845d0c2a0c7c36283f102e3099432640e780a60bd400c80e70606146422e85b30c2a0c7c36286c70ce23f140b3c4d90d91039e00c820701ce059c1cb8ae70b6605c426584ed1c162bd20b8c019072e014c1a9807f02e2067457a832f0b320c0488b419d803e46d20b8c4110032123c57441678032014c17a861502ce05c464e9257192105c60b38171010200640bc80530c2a0d4c1a8807f09de0f2c0df8181076a2fe42cc8019147e119c24e945708210606261857307c905c60b38053063e185400c82071f1631bc902843a82cf014c18f861500320bd41ca83770506059c26c802c82cf1bdc0568671040e143c865916b100e092c884922b04ca0e02073c019040e014c17a80e702ce18540c0839506ee03e4141867102e2)))) (q (q (q (ReplayFast.packedGroup 6 0x8420684d109ae115c15c8602808f1b540238457077200842068701008a0db49048809220613440b5872b0ee20062023c2b90c0609a41dc86f50042103418e804506da135c9338857106e027a022c045001e0ee402283fb0c1e16cc010840d0d1e0ae4301831d04d20ec40dd94be808b011433e86d508ae01fc08680a0808b008420684570d1e0ee422386028043014413280b700a21c4c0238021013a180c02284570e3e029c0eb4051808e008404e868f0c06006418c804500a20ec2010c0b70772011422b870100320db401086030232007c01e870700e20bd4192866d07622b241a787a5089d0086010868b00a500861b680190042184436a4021808a115c267866f016e011c1dc87010d26008442c885703921eac41b919d082e030c22a850500c5030e022845708f21b5205bc045016e115a053c4d90da9027e42e82650951011e02286eb08ad011600786d50572180c00c83b1061e029c02280470c22027c1b684d3112248d4211409f89d60ae430192b1013d029e15c86030ce219b4053831f0e8d014602886d4816f028436a40b388ae123c36a40a7808a1b52050c48f0899027e22680450cda19c400c83b107721a3c2cc8b52808f1a2c023805384d21a3a023c0470c0a11543318052808f11540298711008a19b4338804707721bd434a88590f565514940836c80c74a9c3074053808a19b4338804707620ccc1dc86f5089a182c3178695109e049424385b30b9210043074045808e0ec413880510422011426584d306da49fc95980532b4a462c1308a410e220ba2029c3b9008a134c1b684710c1e16cc1d880470d1e01442cc85e100a6192c37e4053822a0ee2022c3b1008e01440298f730762011c138805100a61c441088455008a0db427591172b4a4acc2c6918b04c22902022c68f0772166420c804480a70ee43478599008e0ec4226860b0dfe0c8a028c20d08ad011e1d883130d1d01161dc86f5077a0ec200cc019008a003c09140458032101402284110032178402880630e06014c04f804700b20284a5c8ae720122dea050c0470292027c053805100a6018c1a1831515ce21fc24482c715620282023c09f00320114208871106860ae40598217212600ec05b804705ea03848999123278203b417740478032011420880b31196139c265809f014e0144031870300a60814a5c94d109662b9c64a87b50b2a21e40b580470eba1eac044819b088a528a059c09f00a2018c0298019057228c419e94b8814f006415c80a707f63272053c05300c60114208805100320ae40a78a3f014e01643818205068602b4a5c84890ee6074c658837924b60cea053c5e1003102161a1827080a3014404f8c8080a3006415c8c8f00c6014c028836516f101460428a2f114a229c00c82b9191e0114031805300a2235c5bc4051815a16cc381820506661ed43d687b30e921f8c41b90e707da4a9c02885590b2a164491785710cd6208409287c70c660e12042c0190572323c022841100a6018c1028343029223844658ae5215e132c8eb84b30f6a16543a487e321f20fec0448c810b6602b487383ed10c646da022c05300c608141a180190572027c04280a7114a32042d980ad016605244708ae5215e475c8db88bd08161ed404480830e921eac3f190e723a60fb4978873121ea011426b91cc8167014c04f80a71902018c2d988a5114e02143278703040a0ccc1a18a7b145e232446a8885096246c43d685690aca164424592d30f9214dc2178816814f027c327805300c60d0c24f80a7146221fc2438c5b0c9628d2053c01900c60214029856b06ca193c9e089088143014c64988cd15d5021600c82b90066127c2438a3f278232c2031c063010a031a04fc3fb00310216208807b892600b2031c01905720a0c37c805300f6238446583970996018c20a407b818e0b6c24a802c80a7014c00c800f02460ae404f86c480a70c0c00c83fb0a3216cc029800f0246080415c86c5297e166434e405380321a9c02993c10d5d014e00c80530d4e232c273805300321a9c84986b70c6e1b24470845d001e048c199830305721b1437a837307f649942d9851880a7006415c86c500a6021435388e100f5027e189869c810b0064208849f080a1af203dc45d09be1b22029c41100a6027c042830300320ae436282650c9a16d434e83f10b324e4c18f883300f6117204fc05305ea02163a3801880f720bc34d86c880a70c0c00c82b90d8a048c34e8599062612cc10080fe80934374404882f2206201c3d182070e0219c474e956106c642fc95683091f5e44c404480df046a09e43bf877d0e9e20fc088849d0c2d006600c805316f9006600c804900a612444fd806d8b46007202ac03d064a0072024c08500a62e24024801909b6015403d90c500da07f438091130b6a203441b91a9100e442442492c5219255c488d8411013e1c4c19c880b0fd6014c2ad914b0a7e010c10f87a3075e1244075837b034a0d7c22d409f803207f402a9113030e014c09191ff23f20bd401e8725116622c4098891480f7014c34e404980f60214132812300da104400c81fd00aa136c88988130f6e061c04f80492375027e09191d70d8902160368411003207f402a84db2226201c3f9805300fe00f4383801f033a402c042832117022dfc4268b74810b01b4208803d05ea00640fe805509b6) (ReplayFast.packedGroup 6 0x2a066c05105ea01e40db80cd01a2037e1fd913e819b037c1d380210c2608042d994bf019a126c15c85dc81bf016453794b9150d03460288271019201e42e380bf2bca536c1fb82e11cbe0f341d583a518b64122064c0c9001606dc03c807f0196033499a93f2819b166410c80590855032e15c928e8193014413880c90c96012c236935302324d42064c37905ea0144138807901a2032439e811900c60f5caf283fb0b3208b466982510f0a1ecc1a694b681931bf406882710192032c02c8a6f0e060814a5c8a5103d61ebcaf287831ca9032637e80d104e21d0c3a287df0f064e44127829f03d5029e15c83c281370f0c10884f52951018e1bc839101a20f5c37e806303d501f62a28317163d0146132807900a2026c053807d0bba1024064821509360082064c44708561c048ad82f506420064342816905ce157203ec0a700f2014404d80c90b6a02ac03e8ab30e02081c9138afd0a1d01f603c8051014e032404d80cd0e462d5c0fc827f243634ac3a1832100f9033603c8051014e032404d848d00fe081c38092270a1e132c4d08d1f0ea64812064c09b188a2b6c223849b189a289446f82f5018707bc88240b7806a3a02053c051251e014409e409b843a0ac415d80ab014e18541f0849b00a6006c04d80811d0212341f5409b8136432a053c2b101560a440d1956f095a1d0c08d806b071a0c8446f849b00a5014603c8051014e02dc15d829103460ac40fc874705ea486c3a29103003200b426f81a0816f006403c8051014e22bc26580c3016e2b6c2da846f0c222d0a061c46b0b6a11bc308855c816f166437a81f9011a443490f84e71881029e3a382f5057231345ae80f7085607e405580cd0e8a440c0538059016d029e15c8c4d085607e405580cd0e8a440c00c874705ea029c05bcaaf115e132c1d140a7820a460406440518e2e0ae403c88e10e3e029c0288aaf189a10ac698822f00b207fc27040a78e2e1c7c47082b100a60aec0db838d03fe08bc1fd94a106dd01463a387170e3e2384286807900a2029c23580590016285c32584891879029e8d5868500b207fc9304079814e003c05382b92996031c05382b9025601e427e80b71a7d023e03f8fdb0162418a03cc0a700f20ae4095807f21ca53942b68a451fb6418c82995db016101e6138850d001601e400582b929ca2914224808e816f22f41b340a7814e034c01b40b3abca0f0a058c27104ae156c9b940a79afa02c40538d9309fa081c063870121ba489c61282651a7e0efc42840b19b2613f410388e511c6031c095803309b2225c70580d50b6216bc2a08607245d029e6c984cd09b63634597867d241a0f0a051d2e10e621ce486b8827264a355415582ad23e22b1a01bc3c3006e09c4af2822d0146031c01986f5025634ec2c0831304ea5342051c03704e2579411694cb018e00cc37a812b04a21e143c188570f6620cc1a685d70baa1b3445486050ca6198c69f4037814e00dc05180b0814f028c09582650066031c058876d014e217401a8831106644243c180b309f64a64116911b0eb60942059c12b018e01fc83f8f750eb615f409740b18dca1dda053c0c72356343c2238b048147028c13282f5006604ac06380a7063e02c425d80b3250a133c94b866f109e470c0e487a30b4246cc33c40b3818e307c8d58d0c81634394095807f09de0f0431188b508060f9484f90a9022e1a62053c0190066031c3b6832f01e216d423784cb02fd028e1a980a18cc651041e4409f989a2d74698827f0855027637e81eb01a23e2c1eb406987820f0a031c6f50b3243f201ac09d063e1ca405880630e2644cc01a871b05e6535c85d863a806b00d40bd4063813a018c18f87290ccd018e0b0809f00c6027418f80b10642101401a871d044a43941a883b3189e149c1ef80690f7205147e1812d0789027ea49928e80e327bc038409d813a05dc1078fad2a710276394871b006a047405182f10dc21b5c341835703be4d72048d4d72175018e031862280e3008418b91051552443454f40638e1a0c8433f807f0d76018c1c5914480c70c848ad81dd0e364552029c09100c60654153805305820c74010808d03f201c41fd836b015a03343a291030842067a048c063032a0a9c02982c1004212b41aa405380e2018c0ca82a701220d5402983e903f5014e04880532ace0f1a029c09106aa014c016409189ea22bc27a807100c6065401682a7004206340fd8f6906261ed43d787e3105e0244118866f285a4ac41b44091862613d4016802107f60dac05685e106d22404a1683930d9a481c88b407180c6065401684df09b20b041aa85e100c6065401684d906aa1014063802d09260da2031c02d057201fc1aa806309b6133416082310cfa0274086928c80c70ae41aa802d00a6008415c8355040e01fc016803d003e1c1c17a819d23fe08c40fd832506420b041c98019023e10cc2109243052a0bda029c48f06d101461328325063e003c55484e91441011e18c8018808b2abc15c8aa680430084206804506da05ac1dc8047076206ec38186d500a20ae4301866f10d20062028c45700a6011c1d88051004210348fc91ff0886180a029c44d008e014c30182b90165014e22683b907620084022836d081a014c04891d680a7008420683b1062a01141b6844d037601441574047808e1a3a028c04506da)) (q (ReplayFast.packedGroup 6 0xbc003839b04ae0b3416780530a2e5394410829121ae4cb47a04063831e0b34167805329ca046a014c027068d0096003840500c63e5c04a8069000e0e6c12b8019044a01941988eeb244a0094018859d0052054414985f9068e3f3a031c09500d2018c26582610db61b9c01780070736095c03f85510446197c00c83311dd6026c014833f23fe01bc03c91dd26c102560348063099617042e286e700fe0ae43a580950aa248fc17a809b23fe01e48ee86ff01c644140ed409b803257dc8ee93d8812b17142e0874b057201a403184cb04c23e5c00c8095205a078c03c830b2375025636d807f050e0784193949080f3006481681e302da0b8cabc4063a1ca09842e386e30db61b9c017800700fe018c32f938f00d20cc403c82f1259257f4018804d2ae6463203cc07f067e0e6c0f382bf00f244ac8f885a705da4b2481384532bf901e60dd8277013901a6130802f0001018e13085c10b8a00bc003839b00fe4b842a881e11f2e17e4031861b253e23648958c5b0001018e2fb92e100fe0cc489392c92b2601fcafe8031009a1674ab98543027e05447f18f4103222252014c121006201342ce802902a20a841a38fe88097001c005839b04ae01fc8298fdb20c6150c9e48370805f3eb4040800702c20994017800b0006054c029802107b60ecc202837907f2180490e8a65150621442258a7e805f09947d6816126aa198c1ed83df1f860b4a003c265009e001c0178fad02c2193c24f849300a615ac1ed8063037a2a6a017c007005e002c1d583af266a4142017c265009601a4872802f086a4d4c9a884e5023101a61328007009e193c00c90e5059e0dd476d846d1486078c2d1896280b30edc9a9404b800e012c9aa805880c710a40054059a66a0322025c007009e01fc77e92a3049a1d9c025800b07560ebc1ed90508097013c77e807f254609343b38fad02420062017c001000e01fc76e804b2bca0994027864f07860ae49e08062800f09940038059000e532c027864f057207da003c0a90492013c32783d5005e01a415c8d3b0786579411680790e4e001c588407985720f0c69d804f09f2483c0aa807880d300bc05480c7006601a469d92571a6901a6019802f0152092406380690e4e0a6a034c8e114c6013c24b8d34805f031c027864f07aa02a4464809b005e00cc15c87af0f060f0caf2822d05460254034843d1656099c8dd4095805e00cc15c80c7009e193c1ea80a911921ebc3c1809b0786579411682530166020406586fb0f6620dc2eb85ad00fe0f9404a907921461aac6e4409580fe00bc01982b9018e013c32783d5015223243da87af0f06026c1e195e5045a094c059808107ca032c3d988370baa15a437d85d70aaa16bc0a38749117a092412b835d26061f743ed872f0ed2179c04a923b1fe1025699680950451032e063804f0c9e0f5405488c90f6620dc04d86530ba900be04d80c7009e193c1ea802e8153026c027864f07aa031c1fe80a90b020ae4019802f86260d243d988370f5e20bc01785d481531104027409b809e193c1ea80c702560ae41e195e5045a026c27c920f02aa02a42c083fd0b5619e410480ca815304ac0aa82b9018e09240548d3b1b12343c065c5c3297502a60958155009e120c03c80a9093a0be452b85831a1502a6027864f220d01e6124864f220e031ca5d87ad091e1e8c03c409b82560ae4027809b1656123c592409b809e193c1ea812b01960ae4084809b01be001c1889106800f013c06386fb220a132c26d94751a6a234c4688069222e52ec485841d03e2127468487b503aa02a400384610332040464140df8212013c06386fb0c9e34ec46e88db1ab2044c6bc890b083a07c43da81d10152001c3ae84970206065a065c2b90882160204dc12b0572013c04d808109f215fc15c80bf809e193c94740b38572013c27c809b825e123c26a40799aee478c68440518c5a08ec808404fa66a02cc02880cb04e2013c03c807f0cc60dd406992e1229a03d40b083310026026c66695e5017e0fbc4359353035203cc06f84391f6e17941e740df809e032c02880d304e2198c198807925c203d404d95e526a655d41ba807f229a004c666886b02c2043c01685e527e503461d085990681014602792fb266a0142048c54f07850146068804f229a005c04880d100321544027801f0e26003c03c805107860fcc28440d18cc6013a066c2a11451032e059807921ca032603f8edb28f609341f140b3809e4d54331407d850a0062027c07900fa013c99a947a80a33ba482b82930531013e06482b900a209c4059804f22e6058471d805104e2032415c8079266a168c891807d00fe0dd476d832707861c8c11c91a706c2132c8ff86df074d0326064807d00a201e499a85b68193168c027407d809e168c028807c80b30c2c00c404f80a201e402780cb0192033402c83a7062610aa066ca6f06262aba064c0c9006201e41d7804e80fb01f400c40a7862229ba027c0cb00a20324026800b009e029c18994b6814f2abca1f8d64809f0fec064804d00a2029c4ce83c309ea08440058063019a071401c804e819b01344ce8fad097a13fa064c0d1014e0344066805101920bd403c80df00fe3cca06fc0df01c20ac416c8237023503862cc8d65297210aa06fc36f0b3236ea068c0cd0192014413895e529b60b8406f8e5f18b6) (ReplayFast.packedGroup 6 0x432c079805d900e05a4044808301b6241a021c71327160d0c02180b914cd010e38986650c56014c010807f008e02340218aa90b320c7404d8f65006a296a021c021278a11f200dd4e50036168c880840500860d640d18483034d010e00d91010086017408d848303150176880805f00ba09ea02fc2a7220212b424183448087006c153816125c23eb42028341043a02343b3401b880a01b401a80430036017c5ac83a11be62f8c046816125c21d9a02fc01b008e16d4038816125c2017c2ee86e91565017e2cc807f2545006e00d80b6808701b416a9101080a0e6c0238075010a168c00e84dd004e1a24241845e804f16d40559569218a4e5486e8591004e201c884825d04b6010c8a393e300bd0216880852f0b464f1417e92de80eb1c04880809f0b4601d4103922721ba02145678dd4810b120c2478dc280eb0df4241842a80db011c880840500da01d4042809f97b2120c5f44085808e440404285a30186120c04f40c3969a09fc1be40859a62120c6924075808e1014036910100ea02145ce84831745021603a91010b46111c5868483161101d602391ab00e344045e4406da19e440403f807100da2e7c695859902c24b84951406d80e201d40368b9119ee33cc04d406d979208bc04d85a300da18c45ab407580e246ac34b40718742377467c8d2d17c602ac09992510f1e168c0ac8b5880cf02ac2da90dd268e4314403853f0aca44243d18067223501b688d9241170d011e023800f04e101260a9800a808f09c40368047009201d4190807129ca289cab3810e80e301d4a72807100da012418f82f5008e27e44ef837f23f60082038c101008d01b602380c301aa01b4a6b827080db03dc02380c30d1601b406a8019010a1b940c180ff02ba0dfc03889f881ff096400e8ad5099e22dc3304085808e03dc0428101143503de02380c301aa3a4413840c380da09c40238075022602a43728e910e022dc43138add144e023419584db020e1c6203ac04704de030a023c08518320cac07b8047022a01d406188df14c1011e5b6804701ee0cac0428c1900921864136807f0b3200d47b2808d15ae1b9405b80c30036298207bc32b010a3064024861904da0bd418f832115ae311c00c8b6d011a137c0858611033e1d7c94e40c3988a030c07f407581fe311a036c27100930424086807501ee27e4081800f2202424c5b58b6116da0a9c5b8865d00da1d5c26e84790091040e084810d00ea03dc07f8b6d16de1014195849316cd03fe137810281ef27e415c861511be007400c82f516da0a9c0b4870105ce0caa03ac10d021203dc03a821501fe044609c818902b503fe07b82b90212043403a94e501fe1864622861515ae02340fc801918061d6419540ff84de030a03ac615057201fc010837f1442277c93b8305220a132c03a40f7821a042408880f70b4600841bf8a21144e081c2cc832b0ce20c1ca8240f78222043407b802106fe288451393c513bd03de08880f729ca040c62240f78222042413780ff188e18641368ad703f202342cc80f723c904468cf85be821b04740868111022a15dc626411d82220ae408681150aee311208bd59300163eb407a4115801e034c623411381a60532088c14924ee034cab3810d021f121461f410d820204240888307001e04343388149021e559c33194d71872181460188a910aa1e8400c82cb28c1043e345800f188a043ca444111801e04045b6410fa46a073a086c26d01aa559c242834a82130424609826f181e043456688e10aee2862086c10d18120424609826f080a303a086c10f0212304c0868c15051a1b3c2b58b63008e023423195be821f043407b8c14821b042460982b904de303a084c10929ca2862084c1090202303a084c2b9001e305408485e115990426603828d0d9e0c542028c0929720fec605410381aa3132061c271057649dc08185a311be2b6c17a80c316dd035606a810388d609c4241849d0956440401040d584de03542d18a250203124419540d582022b6c12c82070656182c26c846901a9040613782bb278a2dba07fc6fb0de6053207cc2070406008207bc4df065503d60ab828a81e727fc1848a1281e3001c13840ed84e2001c5f040eb89261322073c3370c6e04d206dc0c50326052c06d92ba81cb50245004069806201a402640e19eb63cfc7af85410161037e0f28398819f0e0c30f40cd84e2009419886ab0835032e138802f00f23d42064c019019a439417b82951f1e3df47c695731dc502ce0d18291071a0aec657822081530c8401e409d804209fc029409b8b6a0ce437a867102ca494204aca21012a014c010808d0e563e2c13f921b1552296c3a1829d0642442488d822d019d025e0299105004102561fc8a8280f3095c018804d00f243940344079809a00bc018806f004e001c1cd82570a7e439403c95e901620d1c77092e12b3d01e6872802f00620134037824b00c600f415c8fdf1f96097c03c814902a2086c13b859d22e244d203cc00d0cb21b72037c007073601fc7b28f410a7e19640584063805e095c03f90e500ca0cc4775803100c63d947a0842d1ec1018e03183311dd600c403290e50032095c0348599012e0b3416782fb29ca03da034c07f2489018e1988eeb0062019400c802f00c601a4196806f011a0b92037c0070736095c03f8f651e82166c39040698062))) (q (q (ReplayFast.packedGroup 6 0x186ae8850080bb01a47778a5480a3552c24d805080b741147978fd120710146a08830f061a27da025d06f01b23d82006cfe71fbe00347a0404384ae010a023cedf008d001e00380468093018c023402f805e011a013c257004d006e12b801a808301e4023403f80de011a01cc25700ed009612b823c8047095c11f40159ea200c4822800d2071004600882b901a60054011941b02321bfc01a80e2804700640b085a3244a14ac024806122ea4f7c0f180352b0255e200ad0e50022034c13882b90016008c00a825f004a00e402d80ae804b095c1cd8003005a00841fc9403005e0094014802babb61dea00ac0110572034c011827105ea00549be92e100023702011c00b21ca0ecc1388257073605240b085a309ca48947d692e1064e14f42958049047200a4015803f004603bc252804106e2012c3de92b510463f741d48fd880830de41538bc9070e010201fc39b007e14e2014cf5320a200a47ea4049a2e6058413880dd04c60e3c3144015805a579402e401186520cc413890e505ea168c1d983790092198c970914d0aa24d54009801700e20054036935300a255d4378801125ee108c1e783f9010e53ec3dc84271082132c8ff954f083d0046331837921ca00b41fc808729f61ee42fb842708722a54008406da882198c0368edf217501c6af6886a8093006487283b30662168c0c38271080a0e0c024935304c2097c630824500e200e402d4071a1ca032400580030ef60262024c329066205dc13882f52bca01249be9225035e149c06f864b14861822024d5e521ca0124016805d8c120204017805c8093316c32581cb28ca128a016c0490005004601680112226214440387df0a924e446a1406d81a644cc9df40438292010c138406b880a500a021c0430275017e132802680bb00840298a05140101563658664808b1d9c0704035808a02340fc806b00aa00bc02382712436017401a87430fbe10c41bc92011a2a12b468b405784ca006a02ac06b004b011402a839b011a01fc0c3805704e2009412b80631eba3cfc0058f5b085a14fc7a980b10aa6193c067876680af0154022808d030e099400d804702923014970933d0cc61d9c02f8351226a030402b405f808a02340c3805f063a401c6f9811b2a620e249ca405f809a055c7a84045808a09c4036808d005e198c3b3801900d6017c1b782d9043a02b4250405f80d601540228009011a01b417a8271005e017c87283b306f200e43b3866303f2061c90e8d49257a174405280ae80d70fe402a405f8ece198c0b08c0500a629bca5283f9150d0026022806d011a00f40048271030e00bc0658767180a05840534009830e01fc046806d008a48fc00484cb007a09c407d805f01961d9c18882d90176357202fc0730f310116036807f0d02015404681f9030e011417a80190cc6099402380270292041490d87452206065c0cf84cb22de4e3c7b6811f03d234a2022c06d00fe017c0358009099600f434588df1dfa025c022405f80da1c3403f86bb0d0201541cd808d030e017c01881490a0209947d6933d0b160cfc140959280bf01b403f800909961c3435d88bf212200f4340808d030e0c141ab826503be011c2c582bf022e017c0748767272a02ca036c055011a4b840368265004e4d54602406da1ca01549708161011a09c40178c0500a6007c0fc818707660fe41bc921d14ca0c4406680ca80d70c5c00c406784ca011a02ec08d03f202ac90d806b0e85015602e808d03f2001c023805524361d143c180ab0e8601ac02780f100fe019c17a83210d6a43949aa824f003208f4000809105a20b1476e826b219e331a033c0f100aa237c05f405d811a0154078870d009e001c03f81870d02017445f86bb22b6162c0ef82bf00be0cfcac98d070caa3d2413e405f9f5a1ca405e807c80bb061c046805501e201fc3408007008e02ac0fc921b0e8601ac3868339009e0d4402e871d236a313c093819302d651f424c8d2680bb1d9c0274055809e0f640038047011a07e490d80550e9220eca6a807a80ab001c02380c70256487a021c02704e101063518ba909622f12013c01b004e0bac10a816122e6340a013c01b080a01fc0238053004e010402189f1013a02540548a5a8087008403f828f09f200644d081b48083014c0108343008e03e4380922721ba132c4d080932b8a014c010804714be09fc90289f501020c9415a402780a60084386807f073628344388873004e284402a819d0082282a013ca0d091e281a00dc4050736011c00d802100a6009c0218a0d142621c44398a1100be16d4ab480672729010e1a1804700860174ae28aae80bb008402980470e0203e491390dd068605ba021c0530b6a0084055833915522a9c37a859922ee192c52686310136296c01a806d1ef213bc16e8a9f0c1619bc0a194f6804f011c00d80530b6a008405584050e26559c02180270cca18ac02e8aa90dea166404d8a5b0e3e01b692589f080bb559c23e802100a60bd41a1925714cd009e17a864f00a600841cd8a09141a284c438887301f2009c00e831f13fe19c402e805f89b2281a02ec7010b6a55a486290dd268a1654403880f2212039c05a40278e0202ac19c84dd24d2009c862805d2195010e3898053008e0084055840507360ce41ab938b03ea010c00e8a0d142621c4439870109ba07b48898027218a) (ReplayFast.packedGroup 5 0x5401a8005001a004430a8b5715fe192c7d540119be633f43258de2801b000c0078067004e0014ab394d701a633d42428cf8800b003c202868b001e0044002800f07a243940018713052e559c331914d00263612002c00300ce00542cc868b001e01fc00681ff000a3eb442e92611062055c88492150001003e001800f002d006e0078002802f000c00a804f006a007400b80c70036185424c8358803712640b940178006007400a8035009e193c00380190036085409d801f0c2a1b0c01c811100522cac5828af9040e005c9024029806a013c00394d5093220c407e8b0a803f000c0e68499090e2d642c18ddc8037000c00e8015009e193c003801b0c2a545c2ba8d56803b005401a804f0c9e007400f80c707ea12642c18358803f0054345807f0b3243941f18036803b02fc00a401b802a00d4027864f0425005e16281b8802b000c0078003002a005c0338029004d0056001801700ce009c00a956701a62f8c2428bd8802f2f840018015002e00f47488be3261e073200bc0030e2600541a880170c7e1b2c0af803b0cc6000c00f83750399005e0c28002802b000c00a8017005500560018017002a019c0218916802f000c00a80170dca0074345801900ce006c97d831a802f000c00a8e910e26015200ac003002e0054015c68b00ce006c014c1492805005e5f0801580060d4c34580a080230524006c0570005002e1ce80031f8e2aa2004c4910ec10016777802c80070064001800511c20ae494a833100fe0584872947b0011001603f82330032000c002839b0022448c2d1816121ca4b847d694e5001222fc8ee91f122ba243400a804127bd00267d6801921ca000c94a806500620054006804b0146390a002c00302c24b8433180ec800708cc00c807f21ca005c002839b002200fc017804700160114970800301ea188c0108029057200240154045848a0114408808f049a00c40588fd2808f1bfc0ed80530b320c64034403f80324394035800581e2506c48b800b13960ae40028ba714065334561928b02a61e6c15440178032439403f82330cc6034c899935525c215441128013008e0e6c00883b306f201c402680170016000c0168021005200d401540178aa2089400b92e126aa439402481c50366132c3fd803f21764f4a026c0d3003201fc026800b005a280402d830f14250136069866300321124026404781e2011c00589cb01ea280a023c0f12882034c3318233084a01342b695750ff6011c02c81b300a251ea029c0530572046400480e280a70a24afa404d81ca405423b403f8c0201740308a550042014c018804d07f216642e785cd007e2a2455480c52765)) (q (ReplayFast.packedGroup 3 0x85409d86c30072044400780230cf24c2c00e4023800a0054027849901d5007e24e849f0b01003600a804f000a008c00f8015009e006418c860d0b320032011c3a1093200ca00fc003000a0054027801905a2008416290cf001d007600a88770031005e0018015009e001400c82d1058a008410a86c30222003e28884990b79003616b856b006d001600784050009002e1688010800b000c0068005001e00640088149093a0b44005861501ad002e327800a801b003c00680138292004602f8002801b000c00a800f0032019c013800d05560b0c0168fad23e2489429480010116008c17f9362801b000c0078067004e) (q (ReplayFast.packedGroup 2 0x1c002800d0022052401692e10cc600242ee400d800e004c002801900420b0c00680030032001401082c3090a003c37695670acd003e00180050c96535c387400d800600142ee94d70a21001e0028007001a006c1a0400d802a001c0638499009d001e00d8003002a013c3278007000a003400b801f0042) (ReplayFast.packedGroup 1 0x384050006005400380090016004401692e11f5a1274033800500fe4a8c00080d10d020092005c00700160062004c007080a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28874 : (runProg 6 (evenMask 217) (s28874,get4 s28874 0) p28874).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1_H2_R1_H3_R1.H2 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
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
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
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
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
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
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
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
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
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
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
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
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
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
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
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
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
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
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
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
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2522 := (m.upC 48 0 [56, 16] (by decide))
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
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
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
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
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
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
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
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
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
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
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
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4057 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4059 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4263 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4341 := (m.poolC true [22, 41] [16] 0 0 (by decide))
  have Z4343 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4381 := (m.poolC true [25, 35] [16] 0 0 (by decide))
  have Z4383 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4405 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4407 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4417 := (m.poolC true [25, 61] [16] 0 0 (by decide))
  have Z4419 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4423 := (m.poolC true [26, 28] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4561 := (m.poolC true [35, 41] [16] 0 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [35, 47] [16] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4581 := (m.poolC true [35, 59] [16] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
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
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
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
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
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
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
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
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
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
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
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
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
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
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5981 := (m.poolC false [3, 27] [30] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6053 := (m.poolC false [5, 27] [30] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6121 := (m.poolC false [9, 27] [30] 0 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6249 := (m.poolC false [18, 29] [30] 0 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6301 := (m.poolC false [20, 27] [30] 0 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6401 := (m.poolC false [24, 27] [30] 0 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6489 := (m.poolC false [27, 57] [30] 0 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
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
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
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
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [18, 29, 40] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [24, 27, 36] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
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
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 40] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h44 h82 h84 h86 h88 h90 h92 h102 h104 h106
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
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
  have u38 := (R u102 Z1924 102)
  have u40 := (R u104 Z2030 104)
  have u108 := (R u44 Z2242 44)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have good : Claims4 f s28874 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3746,(R Z7432 u92 92),(R u1 Z3 1)⟩,⟨(R u15 Z764 15),(R Z4941 u86 86),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u104 Z2061 104),(R Z5436 u106 106),(R u104 Z2061 104),(R u104 Z2061 104)⟩,⟨(R u113 Z2956 113),(R Z5970 u68 68),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z247,Z4104,Z7729,Z247⟩,⟨Z1259,Z5031,Z1259,Z1259⟩,⟨(R u44 Z2247 44),(R Z5543 u90 90),(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨(R u127 Z3162 127),(R Z6454 u92 92),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z465,(R Z4672 u106 106),Z465,Z465⟩,⟨Z1506,Z5126,Z1506,Z1506⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z5656 u106 106),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3272 63),(R Z6791 u68 68),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u79 Z659 79),(R Z4822 u90 90),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1787,(R (R Z5335 u86 86) u90 90),Z1787,Z1787⟩,⟨(R u113 Z2727 113),Z5775,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3527,(R Z7057 u83 83),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3793,(R (R Z7575 u92 92) u116 116),(R u65 Z32 65)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4962,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2107,Z5469,Z2107,Z2107⟩,⟨(R Z3013 u90 90),(R Z6053 u92 92),(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨(R u102 Z291 102),Z4356,Z7813,(R u102 Z291 102)⟩,⟨Z1304,Z5048,Z1304,Z1304⟩,⟨(R u44 Z2263 44),(R (R Z5567 u90 90) u106 106),(R u44 Z2263 44),(R u44 Z2263 44)⟩,⟨Z3209,Z6547,Z3209,Z3209⟩⟩,⟨⟨(R (R Z509 u90 90) u106 106),(R Z4737 u90 90),(R (R Z509 u90 90) u106 106),(R (R Z509 u90 90) u106 106)⟩,⟨Z1530,Z5147,Z1530,Z1530⟩,⟨(R u49 Z2518 49),(R Z5692 u106 106),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3320,(R Z6830 u68 68),Z3320,Z3320⟩⟩,⟨⟨Z697,Z4855,Z697,Z697⟩,⟨Z1822,(R Z5360 u86 86),Z1822,Z1822⟩,⟨(R Z2778 u38 38),(R Z5819 u106 106),(R Z2778 u38 38),(R Z2778 u38 38)⟩,⟨Z3575,Z7118,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3848,(R Z7639 u92 92),(R u1 Z90 1)⟩,⟨(R (R Z1072 u81 81) u86 86),Z4979,(R (R Z1072 u81 81) u86 86),(R (R Z1072 u81 81) u86 86)⟩,⟨Z2144,Z5501,Z2144,Z2144⟩,⟨(R u127 Z3051 127),Z6127,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z349,Z4524,Z349,Z349⟩,⟨Z1395,(R Z5082 u86 86),Z1395,Z1395⟩,⟨Z2342,(R Z5584 u90 90),Z2342,Z2342⟩,⟨Z3228,Z6627,Z3228,Z3228⟩⟩,⟨⟨(R u79 Z555 79),Z4757,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5175 u106 106),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2543 49),Z5716,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3380,(R Z6921 u83 83),Z3380,Z3380⟩⟩,⟨⟨Z720,(R Z4886 u106 106),Z720,Z720⟩,⟨(R u102 Z1899 102),(R Z5380 u86 86),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u127 Z2847 127),(R Z5841 u106 106),(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3637,Z7162,Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R Z167 u20 20),Z3882,(R Z7684 u92 92),(R Z167 u20 20)⟩,⟨(R u88 Z1159 88),Z5001,(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R u44 Z2192 44),(R Z5522 u90 90),(R u44 Z2192 44),(R u44 Z2192 44)⟩,⟨(R (R Z3120 u92 92) u108 108),(R Z6256 u83 83),(R (R Z3120 u92 92) u108 108),(R (R Z3120 u92 92) u108 108)⟩⟩,⟨⟨(R u1 Z415 1),Z4580,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1478,(R Z5103 u90 90),Z1478,Z1478⟩,⟨(R Z2369 u38 38),Z5616,(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨(R u127 Z3253 127),(R Z6729 u68 68),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R (R (R Z615 u68 68) u92 92) u108 108),Z4801,(R (R (R Z615 u68 68) u92 92) u108 108),(R (R (R Z615 u68 68) u92 92) u108 108)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5314 u86 86),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2634 113),Z5750,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3460,Z6982,Z3460,Z3460⟩⟩,⟨⟨(R u79 Z744 79),(R Z4907 u90 90),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u104 (R u102 Z1966 102) 104),(R Z5413 u86 86),(R u104 (R u102 Z1966 102) 104),(R u104 (R u102 Z1966 102) 104)⟩,⟨(R u88 Z2900 88),Z5861,(R u88 Z2900 88),(R u88 Z2900 88)⟩,⟨Z3684,(R Z7347 u83 83),Z3684,Z3684⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3759,Z7443,(R u1 Z7 1)⟩,⟨(R u15 Z768 15),(R Z4946 u86 86),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u104 (R u102 Z2069 102) 104),Z5444,(R u104 (R u102 Z2069 102) 104),(R u104 (R u102 Z2069 102) 104)⟩,⟨Z2972,(R (R Z5983 u68 68) u92 92),Z2972,Z2972⟩⟩,⟨⟨Z258,Z4120,(R Z7738 u116 116),Z258⟩,⟨(R (R Z1282 u81 81) u90 90),Z5035,(R (R Z1282 u81 81) u90 90),(R (R Z1282 u81 81) u90 90)⟩,⟨(R u44 Z2251 44),(R Z5547 u90 90),(R u44 Z2251 44),(R u44 Z2251 44)⟩,⟨(R u127 Z3166 127),(R (R Z6482 u92 92) u116 116),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z475,Z4688,Z475,Z475⟩,⟨Z1510,Z5132,Z1510,Z1510⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z5665 u106 106),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3292 127),(R (R Z6815 u68 68) u116 116),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨Z676,Z4827,Z676,Z676⟩,⟨Z1799,(R (R Z5339 u86 86) u90 90),Z1799,Z1799⟩,⟨(R u113 Z2739 113),Z5779,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3538,(R Z7095 u92 92),Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3810,(R Z7585 u116 116),(R u1 Z37 1)⟩,⟨(R Z940 u20 20),(R Z4966 u90 90),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R Z2130 u106 106),(R Z5481 u106 106),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R (R Z3017 u90 90) u106 106),Z6063,(R (R Z3017 u90 90) u106 106),(R (R Z3017 u90 90) u106 106)⟩⟩,⟨⟨(R u15 Z305 15),(R (R Z4396 u90 90) u106 106),Z7851,(R u15 Z305 15)⟩,⟨(R Z1314 u18 18),Z5053,(R Z1314 u18 18),(R Z1314 u18 18)⟩,⟨(R u44 Z2268 44),(R (R Z5571 u90 90) u106 106),(R u44 Z2268 44),(R u44 Z2268 44)⟩,⟨Z3214,Z6563,Z3214,Z3214⟩⟩,⟨⟨(R u15 Z513 15),Z4741,(R u15 Z513 15),(R u15 Z513 15)⟩,⟨(R (R Z1548 u86 86) u90 90),Z5152,(R (R Z1548 u86 86) u90 90),(R (R Z1548 u86 86) u90 90)⟩,⟨(R u113 Z2526 113),Z5700,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3325,(R Z6839 u68 68),Z3325,Z3325⟩⟩,⟨⟨Z705,(R Z4861 u106 106),Z705,Z705⟩,⟨(R u44 Z1832 44),(R (R Z5366 u86 86) u106 106),(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨(R u102 Z2796 102),Z5823,(R u102 Z2796 102),(R u102 Z2796 102)⟩,⟨Z3596,Z7126,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3861,(R Z7643 u92 92),(R u1 Z104 1)⟩,⟨Z1085,(R Z4984 u106 106),Z1085,Z1085⟩,⟨(R u44 Z2148 44),Z5506,(R u44 Z2148 44),(R u44 Z2148 44)⟩,⟨(R u127 Z3062 127),Z6139,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R Z375 u40 40),Z4544,(R Z375 u40 40),(R Z375 u40 40)⟩,⟨Z1401,(R Z5087 u86 86),Z1401,Z1401⟩,⟨Z2347,Z5594,Z2347,Z2347⟩,⟨(R u63 Z3235 63),(R Z6702 u116 116),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z565,Z4766,Z565,Z565⟩,⟨(R Z1628 u24 24),Z5180,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u49 Z2549 49),Z5730,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3397,(R Z6943 u116 116),Z3397,Z3397⟩⟩,⟨⟨(R u15 Z726 15),Z4891,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1911,(R (R Z5397 u86 86) u106 106),Z1911,Z1911⟩,⟨Z2855,(R Z5846 u106 106),Z2855,Z2855⟩,⟨Z3644,(R (R Z7295 u83 83) u92 92),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4008,Z7688,(R u1 Z201 1)⟩,⟨(R u88 (R u84 Z1215 84) 88),Z5006,(R u88 (R u84 Z1215 84) 88),(R u88 (R u84 Z1215 84) 88)⟩,⟨Z2229,(R Z5528 u90 90),Z2229,Z2229⟩,⟨Z3124,(R Z6302 u92 92),Z3124,Z3124⟩⟩,⟨⟨(R u65 Z434 65),Z4588,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1491,(R (R Z5108 u90 90) u106 106),Z1491,Z1491⟩,⟨Z2377,(R Z5633 u106 106),Z2377,Z2377⟩,⟨(R u127 Z3258 127),(R Z6738 u68 68),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u15 Z621 15),Z4807,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1712,(R (R Z5320 u86 86) u106 106),Z1712,Z1712⟩,⟨Z2658,Z5762,Z2658,Z2658⟩,⟨Z3465,Z6992,Z3465,Z3465⟩⟩,⟨⟨(R u79 Z748 79),Z4911,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R Z1999 u40 40),(R Z5417 u86 86),(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨(R u49 Z2920 49),Z5865,(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3703,(R Z7352 u83 83),Z3703,Z3703⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3763,(R Z7458 u116 116),(R u1 Z18 1)⟩,⟨(R u79 Z788 79),(R Z4950 u86 86),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u104 Z2075 104),Z5451,(R u104 Z2075 104),(R u104 Z2075 104)⟩,⟨Z2984,(R (R Z6019 u68 68) u116 116),Z2984,Z2984⟩⟩,⟨⟨(R Z270 u38 38),Z4168,Z7755,(R Z270 u38 38)⟩,⟨(R Z1287 u81 81),(R Z5039 u106 106),(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨(R u44 Z2255 44),(R (R Z5559 u90 90) u106 106),(R u44 Z2255 44),(R u44 Z2255 44)⟩,⟨Z3195,Z6494,Z3195,Z3195⟩⟩,⟨⟨Z483,Z4712,Z483,Z483⟩,⟨Z1514,Z5138,Z1514,Z1514⟩,⟨(R u104 Z2494 104),Z5671,(R u104 Z2494 104),(R u104 Z2494 104)⟩,⟨(R u127 Z3296 127),(R (R Z6820 u68 68) u92 92),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨Z689,Z4834,Z689,Z689⟩,⟨Z1812,(R Z5348 u86 86),Z1812,Z1812⟩,⟨Z2755,Z5783,Z2755,Z2755⟩,⟨Z3543,(R Z7107 u92 92),Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3826,(R Z7594 u116 116),(R u1 Z44 1)⟩,⟨Z1026,(R Z4971 u90 90),Z1026,Z1026⟩,⟨Z2135,(R Z5490 u106 106),Z2135,Z2135⟩,⟨(R u63 Z3025 63),Z6087,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u15 Z318 15),(R Z4417 u90 90),(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1356,(R Z5073 u86 86),Z1356,Z1356⟩,⟨Z2304,(R Z5576 u90 90),Z2304,Z2304⟩,⟨Z3220,Z6587,Z3220,Z3220⟩⟩,⟨⟨(R u15 Z524 15),Z4746,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R (R Z1552 u86 86) u90 90),Z5156,(R (R Z1552 u86 86) u90 90),(R (R Z1552 u86 86) u90 90)⟩,⟨(R u113 Z2531 113),Z5707,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3351,(R (R Z6853 u68 68) u116 116),Z3351,Z3351⟩⟩,⟨⟨Z711,Z4865,Z711,Z711⟩,⟨(R u104 Z1845 104),(R Z5370 u86 86),(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R u63 Z2811 63),Z5829,(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3616,Z7131,Z3616,Z3616⟩⟩⟩,⟨⟨⟨Z146,Z3874,(R (R Z7649 u92 92) u116 116),Z146⟩,⟨(R (R Z1098 u18 18) u24 24),Z4989,(R (R Z1098 u18 18) u24 24),(R (R Z1098 u18 18) u24 24)⟩,⟨(R u44 Z2152 44),(R Z5511 u90 90),(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨(R u44 Z3079 44),(R Z6159 u116 116),(R u44 Z3079 44),(R u44 Z3079 44)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),(R Z4561 u106 106),(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨Z1410,Z5092,Z1410,Z1410⟩,⟨Z2352,(R Z5601 u106 106),Z2352,Z2352⟩,⟨(R u63 Z3241 63),Z6711,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z579,(R Z4788 u86 86),Z579,Z579⟩,⟨(R u88 Z1646 88),Z5185,(R u88 Z1646 88),(R u88 Z1646 88)⟩,⟨(R u113 (R u82 Z2576 82) 113),(R Z5735 u106 106),(R u113 (R u82 Z2576 82) 113),(R u113 (R u82 Z2576 82) 113)⟩,⟨Z3420,(R Z6971 u92 92),Z3420,Z3420⟩⟩,⟨⟨(R u15 Z732 15),Z4897,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u104 (R u102 Z1953 102) 104),(R (R Z5402 u86 86) u106 106),(R u104 (R u102 Z1953 102) 104),(R u104 (R u102 Z1953 102) 104)⟩,⟨(R Z2880 u40 40),(R Z5850 u106 106),(R Z2880 u40 40),(R Z2880 u40 40)⟩,⟨Z3651,(R Z7331 u83 83),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z4057 u86 86),Z7696,(R u65 Z225 65)⟩,⟨(R u88 (R Z1232 u86 86) 88),Z5011,(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,⟨(R Z2237 u108 108),(R Z5532 u90 90),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u63 Z3128 63),(R Z6338 u116 116),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u65 Z446 65),Z4644,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1497,(R Z5112 u90 90),Z1497,Z1497⟩,⟨Z2384,(R Z5637 u106 106),Z2384,Z2384⟩,⟨Z3264,(R Z6747 u68 68),Z3264,Z3264⟩⟩,⟨⟨(R u15 Z634 15),(R Z4813 u90 90),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1736,(R Z5326 u86 86),Z1736,Z1736⟩,⟨(R Z2671 u20 20),Z5766,(R Z2671 u20 20),(R Z2671 u20 20)⟩,⟨Z3501,(R Z7006 u116 116),Z3501,Z3501⟩⟩,⟨⟨(R u79 Z753 79),Z4917,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u104 Z2006 104),(R (R Z5424 u90 90) u106 106),(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R u49 Z2932 49),Z5870,(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨Z3729,(R Z7397 u83 83),Z3729,Z3729⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3769,(R Z7567 u92 92),(R u65 Z23 65)⟩,⟨(R u79 Z794 79),Z4954,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z2084,Z5460,Z2084,Z2084⟩,⟨Z2990,Z6031,Z2990,Z2990⟩⟩,⟨⟨Z275,(R Z4272 u86 86),Z7765,Z275⟩,⟨Z1295,Z5044,Z1295,Z1295⟩,⟨(R u44 Z2259 44),(R Z5563 u90 90),(R u44 Z2259 44),(R u44 Z2259 44)⟩,⟨Z3201,(R Z6522 u116 116),Z3201,Z3201⟩⟩,⟨⟨Z496,Z4732,Z496,Z496⟩,⟨Z1518,Z5143,Z1518,Z1518⟩,⟨(R u49 Z2510 49),(R Z5687 u106 106),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3316,(R (R (R Z6826 u68 68) u92 92) u116 116),Z3316,Z3316⟩⟩,⟨⟨Z693,Z4847,Z693,Z693⟩,⟨Z1817,(R Z5353 u86 86),Z1817,Z1817⟩,⟨Z2768,Z5787,Z2768,Z2768⟩,⟨Z3563,(R Z7114 u92 92),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z3830,(R Z7633 u92 92),(R u82 (R u65 Z69 65) 82)⟩,⟨Z1063,(R Z4975 u90 90),Z1063,Z1063⟩,⟨(R u44 Z2140 44),Z5495,(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨Z3042,Z6099,Z3042,Z3042⟩⟩,⟨⟨(R u79 Z340 79),Z4432,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R (R Z1388 u83 83) u92 92),(R Z5077 u86 86),(R (R Z1388 u83 83) u92 92),(R (R Z1388 u83 83) u92 92)⟩,⟨Z2327,(R Z5580 u90 90),Z2327,Z2327⟩,⟨Z3224,Z6607,Z3224,Z3224⟩⟩,⟨⟨(R u79 Z544 79),Z4750,(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5171,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2537 113),Z5712,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3359,(R Z6889 u92 92),Z3359,Z3359⟩⟩,⟨⟨Z716,Z4881,Z716,Z716⟩,⟨(R Z1893 u38 38),(R (R Z5375 u86 86) u106 106),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u127 Z2834 127),Z5835,(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3620,Z7136,Z3620,Z3620⟩⟩⟩,⟨⟨⟨Z159,Z3878,(R Z7666 u92 92),Z159⟩,⟨Z1141,(R Z4995 u106 106),Z1141,Z1141⟩,⟨Z2156,(R Z5518 u90 90),Z2156,Z2156⟩,⟨(R u44 Z3091 44),(R (R Z6246 u83 83) u92 92),(R u44 Z3091 44),(R u44 Z3091 44)⟩⟩,⟨⟨Z406,Z4572,Z406,Z406⟩,⟨Z1464,Z5099,Z1464,Z1464⟩,⟨Z2360,Z5607,Z2360,Z2360⟩,⟨(R u127 Z3249 127),(R Z6720 u68 68),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z586,(R Z4796 u86 86),Z586,Z586⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5189,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2597 49),Z5743,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3454,(R Z6978 u92 92),Z3454,Z3454⟩⟩,⟨⟨(R u15 Z739 15),Z4901,(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R u104 (R u102 Z1962 102) 104),(R Z5407 u86 86),(R u104 (R u102 Z1962 102) 104),(R u104 (R u102 Z1962 102) 104)⟩,⟨(R (R Z2884 u24 24) u40 40),Z5857,(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩,⟨Z3666,(R (R (R Z7340 u83 83) u92 92) u116 116),Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4084,Z7710,(R u65 Z237 65)⟩,⟨Z1248,Z5018,Z1248,Z1248⟩,⟨(R u44 Z2243 44),(R Z5538 u90 90),(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨(R u127 Z3151 127),Z6411,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4659 u106 106),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1502,Z5117,Z1502,Z1502⟩,⟨(R u102 Z2394 102),Z5649,(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨(R u63 Z3268 63),(R Z6782 u68 68),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u79 Z648 79),(R Z4818 u90 90),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1765,(R (R Z5330 u86 86) u90 90),Z1765,Z1765⟩,⟨(R u49 Z2706 49),(R Z5770 u106 106),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3517,(R Z7035 u116 116),Z3517,Z3517⟩⟩,⟨⟨(R u15 Z760 15),(R Z4937 u86 86),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u104 (R u102 Z2057 102) 104),(R Z5429 u90 90),(R u104 (R u102 Z2057 102) 104),(R u104 (R u102 Z2057 102) 104)⟩,⟨(R u113 Z2947 113),(R Z5955 u68 68),(R u113 Z2947 113),(R u113 Z2947 113)⟩,⟨Z3739,(R Z7424 u92 92),Z3739,Z3739⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3749,(R Z7433 u92 92),(R u1 Z4 1)⟩,⟨(R u15 Z765 15),(R Z4942 u86 86),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u104 Z2062 104),Z5439,(R u104 Z2062 104),(R u104 Z2062 104)⟩,⟨(R u113 Z2958 113),(R Z5978 u68 68),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z249,Z4108,(R Z7730 u116 116),Z249⟩,⟨Z1260,Z5032,Z1260,Z1260⟩,⟨(R u44 Z2248 44),(R (R Z5544 u90 90) u106 106),(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨(R u127 Z3163 127),(R Z6455 u92 92),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z466,Z4676,Z466,Z466⟩,⟨Z1507,Z5127,Z1507,Z1507⟩,⟨(R u63 (R u15 Z2421 15) 63),Z5659,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3273 63),(R (R Z6806 u68 68) u92 92),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u79 Z660 79),(R Z4823 u90 90),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1788,(R (R Z5336 u86 86) u90 90),Z1788,Z1788⟩,⟨(R u113 Z2731 113),Z5776,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3528,(R Z7058 u83 83),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u81 81),Z3794,(R Z7576 u92 92),(R (R u65 Z34 65) u81 81)⟩,⟨(R u84 (R u82 Z906 82) 84),Z4963,(R u84 (R u82 Z906 82) 84),(R u84 (R u82 Z906 82) 84)⟩,⟨Z2108,Z5470,Z2108,Z2108⟩,⟨(R (R Z3014 u90 90) u106 106),(R Z6054 u92 92),(R (R Z3014 u90 90) u106 106),(R (R Z3014 u90 90) u106 106)⟩⟩,⟨⟨(R Z294 u86 86),Z4364,Z7817,(R Z294 u86 86)⟩,⟨Z1307,Z5050,Z1307,Z1307⟩,⟨(R u44 Z2264 44),(R (R Z5568 u90 90) u106 106),(R u44 Z2264 44),(R u44 Z2264 44)⟩,⟨Z3210,Z6555,Z3210,Z3210⟩⟩,⟨⟨(R (R Z510 u90 90) u106 106),Z4738,(R (R Z510 u90 90) u106 106),(R (R Z510 u90 90) u106 106)⟩,⟨Z1536,Z5149,Z1536,Z1536⟩,⟨(R u49 Z2522 49),Z5694,(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨Z3321,(R Z6835 u68 68),Z3321,Z3321⟩⟩,⟨⟨Z702,Z4856,Z702,Z702⟩,⟨(R u44 Z1826 44),(R Z5361 u86 86),(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨Z2781,(R Z5820 u106 106),Z2781,Z2781⟩,⟨Z3589,Z7119,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3854,(R (R Z7640 u92 92) u116 116),(R u1 Z91 1)⟩,⟨(R (R Z1074 u81 81) u86 86),Z4980,(R (R Z1074 u81 81) u86 86),(R (R Z1074 u81 81) u86 86)⟩,⟨Z2145,Z5503,Z2145,Z2145⟩,⟨(R u127 Z3056 127),Z6130,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z353,(R Z4528 u106 106),Z353,Z353⟩,⟨Z1397,(R Z5084 u86 86),Z1397,Z1397⟩,⟨Z2343,(R Z5585 u90 90),Z2343,Z2343⟩,⟨Z3229,(R Z6691 u116 116),Z3229,Z3229⟩⟩,⟨⟨(R u79 Z556 79),Z4758,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1606,(R Z5176 u106 106),Z1606,Z1606⟩,⟨(R u49 Z2544 49),(R Z5725 u106 106),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3392,(R Z6922 u83 83),Z3392,Z3392⟩⟩,⟨⟨Z721,(R Z4887 u106 106),Z721,Z721⟩,⟨(R u102 Z1900 102),(R Z5381 u86 86),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u127 Z2849 127),(R Z5842 u106 106),(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3639,Z7169,Z3639,Z3639⟩⟩⟩,⟨⟨⟨Z194,Z3884,(R (R Z7685 u92 92) u116 116),Z194⟩,⟨(R Z1181 u83 83),Z5002,(R Z1181 u83 83),(R Z1181 u83 83)⟩,⟨(R u44 Z2193 44),(R Z5524 u90 90),(R u44 Z2193 44),(R u44 Z2193 44)⟩,⟨(R (R (R Z3121 u92 92) u108 108) u116 116),(R Z6286 u83 83),(R (R (R Z3121 u92 92) u108 108) u116 116),(R (R (R Z3121 u92 92) u108 108) u116 116)⟩⟩,⟨⟨(R u1 Z423 1),Z4581,(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1481,(R Z5104 u90 90),Z1481,Z1481⟩,⟨(R Z2370 u38 38),Z5628,(R Z2370 u38 38),(R Z2370 u38 38)⟩,⟨(R u127 Z3254 127),(R Z6735 u68 68),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R (R (R Z616 u68 68) u92 92) u108 108),Z4802,(R (R (R Z616 u68 68) u92 92) u108 108),(R (R (R Z616 u68 68) u92 92) u108 108)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5315 u86 86),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R (R Z2645 u83 83) u116 116),Z5751,(R (R Z2645 u83 83) u116 116),(R (R Z2645 u83 83) u116 116)⟩,⟨Z3462,(R Z6989 u116 116),Z3462,Z3462⟩⟩,⟨⟨(R u79 Z745 79),Z4908,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u102 Z1968 102),(R Z5414 u86 86),(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R u104 (R u88 Z2901 88) 104),Z5862,(R u104 (R u88 Z2901 88) 104),(R u104 (R u88 Z2901 88) 104)⟩,⟨Z3686,(R Z7349 u83 83),Z3686,Z3686⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3760,Z7444,(R u1 Z8 1)⟩,⟨(R u79 Z785 79),(R Z4947 u86 86),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R u104 (R u102 Z2070 102) 104),Z5446,(R u104 (R u102 Z2070 102) 104),(R u104 (R u102 Z2070 102) 104)⟩,⟨Z2977,(R Z5986 u68 68),Z2977,Z2977⟩⟩,⟨⟨Z259,Z4148,Z7739,Z259⟩,⟨(R (R Z1283 u81 81) u90 90),(R Z5036 u106 106),(R (R Z1283 u81 81) u90 90),(R (R Z1283 u81 81) u90 90)⟩,⟨(R u44 Z2252 44),(R Z5548 u90 90),(R u44 Z2252 44),(R u44 Z2252 44)⟩,⟨Z3177,(R Z6486 u92 92),Z3177,Z3177⟩⟩,⟨⟨Z478,Z4692,Z478,Z478⟩,⟨Z1511,Z5134,Z1511,Z1511⟩,⟨(R u127 (R u79 Z2447 79) 127),Z5666,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3293 127),(R Z6817 u68 68),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨Z682,Z4828,Z682,Z682⟩,⟨Z1800,(R Z5340 u86 86),Z1800,Z1800⟩,⟨(R u113 Z2744 113),Z5780,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3539,Z7096,Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3813,Z7586,(R u1 Z39 1)⟩,⟨(R Z941 u20 20),(R Z4967 u90 90),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R Z2131 u106 106),Z5484,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z3018,Z6067,Z3018,Z3018⟩⟩,⟨⟨(R u15 Z308 15),(R Z4405 u90 90),(R Z7852 u116 116),(R u15 Z308 15)⟩,⟨Z1341,Z5054,Z1341,Z1341⟩,⟨Z2295,(R Z5573 u90 90),Z2295,Z2295⟩,⟨Z3216,Z6566,Z3216,Z3216⟩⟩,⟨⟨(R u15 Z517 15),Z4743,(R u15 Z517 15),(R u15 Z517 15)⟩,⟨(R Z1549 u90 90),Z5153,(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨(R u113 Z2527 113),Z5703,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3326,(R (R Z6845 u68 68) u116 116),Z3326,Z3326⟩⟩,⟨⟨Z707,Z4862,Z707,Z707⟩,⟨(R u44 Z1833 44),(R Z5367 u86 86),(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨(R Z2801 u86 86),Z5824,(R Z2801 u86 86),(R Z2801 u86 86)⟩,⟨Z3613,Z7127,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3866,(R Z7644 u92 92),(R u65 Z127 65)⟩,⟨Z1086,Z4985,Z1086,Z1086⟩,⟨(R u44 Z2149 44),Z5507,(R u44 Z2149 44),(R u44 Z2149 44)⟩,⟨(R u127 Z3063 127),Z6147,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z4548,(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨Z1404,(R Z5088 u90 90),Z1404,Z1404⟩,⟨Z2348,Z5596,Z2348,Z2348⟩,⟨(R u63 Z3237 63),(R Z6703 u116 116),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z567,Z4767,Z567,Z567⟩,⟨Z1629,Z5181,Z1629,Z1629⟩,⟨(R u113 Z2572 113),(R Z5732 u106 106),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3399,Z6945,Z3399,Z3399⟩⟩,⟨⟨(R u15 Z728 15),Z4892,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1923,(R (R Z5399 u86 86) u106 106),Z1923,Z1923⟩,⟨Z2859,(R Z5847 u106 106),Z2859,Z2859⟩,⟨Z3645,(R Z7296 u83 83),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4012,Z7691,(R u1 Z206 1)⟩,⟨(R u88 (R u84 Z1225 84) 88),Z5008,(R u88 (R u84 Z1225 84) 88),(R u88 (R u84 Z1225 84) 88)⟩,⟨Z2230,(R Z5529 u90 90),Z2230,Z2230⟩,⟨(R u63 Z3125 63),Z6310,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4624 u106 106),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1494,(R Z5109 u90 90),Z1494,Z1494⟩,⟨Z2378,(R Z5634 u106 106),Z2378,Z2378⟩,⟨(R u127 Z3259 127),(R Z6739 u68 68),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u15 Z622 15),Z4809,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R Z1733 u38 38),(R Z5321 u86 86),(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨Z2664,Z5763,Z2664,Z2664⟩,⟨Z3467,(R Z6998 u116 116),Z3467,Z3467⟩⟩,⟨⟨(R u79 Z749 79),(R Z4914 u106 106),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R Z2001 u40 40),(R Z5418 u90 90),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u49 Z2921 49),Z5866,(R u49 Z2921 49),(R u49 Z2921 49)⟩,⟨Z3710,(R (R Z7359 u83 83) u116 116),Z3710,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3764,Z7484,(R u65 Z19 65)⟩,⟨(R u79 Z789 79),(R Z4951 u86 86),(R u79 Z789 79),(R u79 Z789 79)⟩,⟨(R u104 Z2076 104),Z5452,(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨Z2986,(R Z6022 u68 68),Z2986,Z2986⟩⟩,⟨⟨(R Z271 u38 38),Z4176,Z7757,(R Z271 u38 38)⟩,⟨Z1291,(R Z5040 u106 106),Z1291,Z1291⟩,⟨(R u44 Z2256 44),(R Z5560 u90 90),(R u44 Z2256 44),(R u44 Z2256 44)⟩,⟨Z3198,Z6495,Z3198,Z3198⟩⟩,⟨⟨Z484,Z4716,Z484,Z484⟩,⟨Z1515,Z5140,Z1515,Z1515⟩,⟨(R u104 Z2495 104),Z5681,(R u104 Z2495 104),(R u104 Z2495 104)⟩,⟨(R u127 Z3297 127),(R (R Z6821 u68 68) u92 92),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨Z690,Z4836,Z690,Z690⟩,⟨Z1813,(R Z5349 u86 86),Z1813,Z1813⟩,⟨Z2757,Z5784,Z2757,Z2757⟩,⟨Z3553,(R Z7108 u92 92),Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3827,Z7596,(R u65 Z66 65)⟩,⟨Z1027,(R (R Z4972 u90 90) u106 106),Z1027,Z1027⟩,⟨(R u44 Z2137 44),(R Z5491 u106 106),(R u44 Z2137 44),(R u44 Z2137 44)⟩,⟨(R u63 Z3030 63),(R Z6090 u116 116),(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨(R u15 Z320 15),(R Z4419 u90 90),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1357,(R (R Z5074 u86 86) u90 90),Z1357,Z1357⟩,⟨Z2318,(R Z5577 u90 90),Z2318,Z2318⟩,⟨Z3221,(R Z6591 u116 116),Z3221,Z3221⟩⟩,⟨⟨(R u15 Z531 15),Z4747,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5165 u106 106),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2532 113),Z5709,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3352,(R Z6854 u68 68),Z3352,Z3352⟩⟩,⟨⟨Z713,Z4866,Z713,Z713⟩,⟨(R (R (R Z1868 u68 68) u108 108) u116 116),(R Z5371 u86 86),(R (R (R Z1868 u68 68) u108 108) u116 116),(R (R (R Z1868 u68 68) u108 108) u116 116)⟩,⟨(R u63 Z2814 63),Z5832,(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3617,Z7133,Z3617,Z3617⟩⟩⟩,⟨⟨⟨Z148,Z3875,(R Z7650 u92 92),Z148⟩,⟨(R Z1100 u24 24),Z4990,(R Z1100 u24 24),(R Z1100 u24 24)⟩,⟨Z2153,(R (R Z5514 u90 90) u106 106),Z2153,Z2153⟩,⟨(R u44 Z3085 44),Z6163,(R u44 Z3085 44),(R u44 Z3085 44)⟩⟩,⟨⟨(R u104 (R u88 Z389 88) 104),(R Z4563 u106 106),(R u104 (R u88 Z389 88) 104),(R u104 (R u88 Z389 88) 104)⟩,⟨Z1413,(R Z5095 u106 106),Z1413,Z1413⟩,⟨Z2354,Z5604,Z2354,Z2354⟩,⟨(R u63 Z3244 63),(R Z6713 u68 68),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u44 Z580 44),(R (R Z4792 u86 86) u106 106),(R u44 Z580 44),(R u44 Z580 44)⟩,⟨(R u88 Z1647 88),Z5186,(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨(R u113 (R u82 Z2577 82) 113),(R Z5736 u106 106),(R u113 (R u82 Z2577 82) 113),(R u113 (R u82 Z2577 82) 113)⟩,⟨Z3434,(R Z6972 u92 92),Z3434,Z3434⟩⟩,⟨⟨(R u15 Z734 15),Z4898,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u104 (R u102 Z1954 102) 104),(R Z5404 u86 86),(R u104 (R u102 Z1954 102) 104),(R u104 (R u102 Z1954 102) 104)⟩,⟨(R Z2881 u24 24),(R Z5851 u106 106),(R Z2881 u24 24),(R Z2881 u24 24)⟩,⟨Z3661,(R (R Z7332 u83 83) u92 92),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z4059 u86 86),Z7699,(R u65 Z226 65)⟩,⟨Z1235,(R Z5014 u106 106),Z1235,Z1235⟩,⟨(R Z2238 u108 108),(R Z5534 u90 90),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u63 Z3136 63),(R Z6401 u92 92),(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4652 u106 106),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1499,(R Z5113 u90 90),Z1499,Z1499⟩,⟨(R u102 Z2388 102),Z5639,(R u102 Z2388 102),(R u102 Z2388 102)⟩,⟨(R u63 Z3265 63),(R (R (R Z6767 u68 68) u83 83) u92 92),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u79 Z645 79),(R Z4814 u90 90),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R Z1737 u38 38),(R (R Z5327 u86 86) u90 90),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R Z2672 u20 20),Z5767,(R Z2672 u20 20),(R Z2672 u20 20)⟩,⟨Z3503,(R Z7031 u116 116),Z3503,Z3503⟩⟩,⟨⟨(R u79 Z757 79),Z4918,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u104 Z2009 104),(R Z5426 u90 90),(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u113 Z2940 113),Z5871,(R u113 Z2940 113),(R u113 Z2940 113)⟩,⟨Z3733,(R Z7411 u92 92),Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3771,(R Z7568 u92 92),(R u65 Z24 65)⟩,⟨Z810,Z4955,Z810,Z810⟩,⟨Z2099,(R Z5466 u106 106),Z2099,Z2099⟩,⟨Z2992,(R Z6038 u83 83),Z2992,Z2992⟩⟩,⟨⟨(R u102 Z282 102),(R Z4292 u86 86),(R Z7766 u116 116),(R u102 Z282 102)⟩,⟨Z1298,Z5045,Z1298,Z1298⟩,⟨(R u44 Z2260 44),(R Z5564 u90 90),(R u44 Z2260 44),(R u44 Z2260 44)⟩,⟨Z3202,Z6535,Z3202,Z3202⟩⟩,⟨⟨(R Z506 u90 90),Z4733,(R Z506 u90 90),(R Z506 u90 90)⟩,⟨Z1519,Z5144,Z1519,Z1519⟩,⟨(R u49 Z2511 49),(R Z5689 u106 106),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3317,(R (R Z6827 u68 68) u92 92),Z3317,Z3317⟩⟩,⟨⟨Z694,Z4849,Z694,Z694⟩,⟨Z1818,(R (R Z5356 u86 86) u106 106),Z1818,Z1818⟩,⟨Z2771,Z5788,Z2771,Z2771⟩,⟨Z3564,(R (R Z7115 u92 92) u116 116),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3831,(R Z7634 u92 92),(R u65 Z70 65)⟩,⟨Z1064,(R Z4976 u90 90),Z1064,Z1064⟩,⟨Z2141,Z5496,Z2141,Z2141⟩,⟨(R u127 Z3045 127),(R Z6106 u83 83),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u79 Z341 79),(R Z4444 u106 106),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R (R Z1389 u83 83) u92 92),(R Z5078 u86 86),(R (R Z1389 u83 83) u92 92),(R (R Z1389 u83 83) u92 92)⟩,⟨Z2328,(R Z5581 u90 90),Z2328,Z2328⟩,⟨Z3225,Z6615,Z3225,Z3225⟩⟩,⟨⟨(R u79 Z545 79),(R Z4752 u86 86),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5172 u106 106),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 (R Z2540 u81 81) 113),Z5713,(R u113 (R Z2540 u81 81) 113),(R u113 (R Z2540 u81 81) 113)⟩,⟨Z3372,Z6890,Z3372,Z3372⟩⟩,⟨⟨Z717,(R Z4883 u106 106),Z717,Z717⟩,⟨(R Z1894 u38 38),(R Z5376 u86 86),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u127 Z2837 127),Z5837,(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3632,(R Z7142 u116 116),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3879,(R Z7676 u92 92),(R Z162 u20 20)⟩,⟨(R Z1153 u24 24),Z4998,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2161,(R Z5519 u90 90),Z2161,Z2161⟩,⟨Z3093,(R Z6249 u83 83),Z3093,Z3093⟩⟩,⟨⟨(R u1 Z408 1),Z4573,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1465,Z5100,Z1465,Z1465⟩,⟨Z2361,(R Z5610 u106 106),Z2361,Z2361⟩,⟨(R u127 Z3250 127),(R Z6721 u68 68),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R (R Z612 u68 68) u92 92),(R Z4797 u86 86),(R (R Z612 u68 68) u92 92),(R (R Z612 u68 68) u92 92)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5190,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2598 49),Z5747,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3455,(R (R Z6979 u92 92) u116 116),Z3455,Z3455⟩⟩,⟨⟨(R u15 Z741 15),Z4903,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u104 (R u102 Z1963 102) 104),(R Z5408 u86 86),(R u104 (R u102 Z1963 102) 104),(R u104 (R u102 Z1963 102) 104)⟩,⟨(R (R Z2885 u24 24) u40 40),Z5858,(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩,⟨Z3668,(R (R Z7341 u83 83) u92 92),Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4092,(R Z7720 u116 116),(R u65 Z238 65)⟩,⟨Z1254,Z5019,Z1254,Z1254⟩,⟨(R u44 Z2244 44),(R Z5539 u90 90),(R u44 Z2244 44),(R u44 Z2244 44)⟩,⟨(R u127 Z3152 127),(R Z6438 u116 116),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z459,(R Z4660 u106 106),Z459,Z459⟩,⟨Z1503,(R Z5120 u106 106),Z1503,Z1503⟩,⟨(R Z2397 u106 106),Z5650,(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨(R u63 Z3269 63),(R Z6783 u68 68),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u79 Z656 79),(R (R Z4819 u90 90) u106 106),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1770,(R (R Z5332 u86 86) u90 90),Z1770,Z1770⟩,⟨(R u49 Z2707 49),(R Z5771 u106 106),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3521,Z7036,Z3521,Z3521⟩⟩,⟨⟨(R u15 Z761 15),(R (R Z4938 u86 86) u90 90),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u104 (R u102 Z2058 102) 104),(R Z5430 u90 90),(R u104 (R u102 Z2058 102) 104),(R u104 (R u102 Z2058 102) 104)⟩,⟨(R u113 Z2952 113),(R Z5958 u68 68),(R u113 Z2952 113),(R u113 Z2952 113)⟩,⟨Z3741,(R Z7426 u92 92),Z3741,Z3741⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3756,Z7434,(R u1 Z5 1)⟩,⟨(R u15 Z766 15),(R Z4944 u86 86),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u104 (R u102 Z2067 102) 104),Z5441,(R u104 (R u102 Z2067 102) 104),(R u104 (R u102 Z2067 102) 104)⟩,⟨Z2965,(R (R Z5981 u68 68) u92 92),Z2965,Z2965⟩⟩,⟨⟨Z250,Z4112,(R Z7731 u116 116),Z250⟩,⟨Z1273,Z5033,Z1273,Z1273⟩,⟨(R u44 Z2249 44),(R Z5545 u90 90),(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨(R u127 Z3164 127),(R Z6478 u92 92),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z471,Z4680,Z471,Z471⟩,⟨Z1508,Z5128,Z1508,Z1508⟩,⟨(R u127 (R u79 Z2437 79) 127),Z5661,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u63 Z3274 63),(R Z6808 u68 68),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨Z669,(R Z4824 u90 90),Z669,Z669⟩,⟨Z1789,(R (R Z5337 u86 86) u90 90),Z1789,Z1789⟩,⟨(R u113 Z2733 113),Z5777,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3531,(R Z7067 u83 83),Z3531,Z3531⟩⟩⟩,⟨⟨⟨Z35,Z3799,(R Z7577 u92 92),Z35⟩,⟨(R (R (R u82 (R Z915 u81 81) 82) u86 86) u90 90),Z4964,(R (R (R u82 (R Z915 u81 81) 82) u86 86) u90 90),(R (R (R u82 (R Z915 u81 81) 82) u86 86) u90 90)⟩,⟨Z2109,Z5471,Z2109,Z2109⟩,⟨(R (R Z3015 u90 90) u106 106),Z6059,(R (R Z3015 u90 90) u106 106),(R (R Z3015 u90 90) u106 106)⟩⟩,⟨⟨Z300,(R Z4381 u90 90),Z7839,Z300⟩,⟨(R Z1310 u18 18),Z5051,(R Z1310 u18 18),(R Z1310 u18 18)⟩,⟨(R u44 Z2266 44),(R (R Z5569 u90 90) u106 106),(R u44 Z2266 44),(R u44 Z2266 44)⟩,⟨Z3211,(R Z6558 u116 116),Z3211,Z3211⟩⟩,⟨⟨(R (R Z511 u90 90) u106 106),Z4739,(R (R Z511 u90 90) u106 106),(R (R Z511 u90 90) u106 106)⟩,⟨Z1542,(R Z5150 u106 106),Z1542,Z1542⟩,⟨(R u49 Z2524 49),Z5697,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3323,(R (R Z6836 u68 68) u116 116),Z3323,Z3323⟩⟩,⟨⟨Z703,Z4857,Z703,Z703⟩,⟨(R u44 Z1827 44),(R Z5362 u86 86),(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨(R u102 Z2787 102),(R Z5821 u106 106),(R u102 Z2787 102),(R u102 Z2787 102)⟩,⟨Z3591,Z7122,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3855,(R Z7641 u92 92),(R u1 Z92 1)⟩,⟨(R Z1075 u81 81),Z4981,(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨Z2146,Z5504,Z2146,Z2146⟩,⟨(R u127 Z3057 127),Z6131,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z354,Z4532,Z354,Z354⟩,⟨Z1398,(R Z5085 u86 86),Z1398,Z1398⟩,⟨Z2344,(R Z5586 u90 90),Z2344,Z2344⟩,⟨(R u63 Z3232 63),Z6695,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4761 u106 106),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1619,(R Z5177 u106 106),Z1619,Z1619⟩,⟨(R u49 Z2546 49),Z5727,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3393,(R Z6934 u92 92),Z3393,Z3393⟩⟩,⟨⟨Z722,(R Z4888 u106 106),Z722,Z722⟩,⟨(R u102 Z1905 102),(R (R Z5390 u86 86) u106 106),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u127 Z2850 127),(R Z5843 u106 106),(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3641,(R Z7171 u116 116),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3885,(R (R Z7686 u92 92) u116 116),(R u1 Z199 1)⟩,⟨(R u88 (R u84 Z1213 84) 88),Z5004,(R u88 (R u84 Z1213 84) 88),(R u88 (R u84 Z1213 84) 88)⟩,⟨(R u44 Z2197 44),(R (R Z5525 u90 90) u106 106),(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨(R (R (R Z3122 u92 92) u108 108) u116 116),(R Z6290 u83 83),(R (R (R Z3122 u92 92) u108 108) u116 116),(R (R (R Z3122 u92 92) u108 108) u116 116)⟩⟩,⟨⟨(R u1 Z424 1),Z4583,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1482,(R Z5105 u90 90),Z1482,Z1482⟩,⟨(R Z2373 u38 38),Z5630,(R Z2373 u38 38),(R Z2373 u38 38)⟩,⟨(R u127 Z3256 127),(R (R Z6736 u68 68) u92 92),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R (R (R Z617 u68 68) u92 92) u108 108),Z4803,(R (R (R Z617 u68 68) u92 92) u108 108),(R (R (R Z617 u68 68) u92 92) u108 108)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5316 u86 86),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2652,Z5752,Z2652,Z2652⟩,⟨Z3463,Z6990,Z3463,Z3463⟩⟩,⟨⟨(R u79 Z746 79),Z4909,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u102 Z1975 102),(R Z5415 u86 86),(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R u104 (R u88 Z2905 88) 104),Z5863,(R u104 (R u88 Z2905 88) 104),(R u104 (R u88 Z2905 88) 104)⟩,⟨Z3697,(R (R Z7350 u83 83) u116 116),Z3697,Z3697⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3761,(R Z7450 u116 116),(R u1 Z9 1)⟩,⟨(R u79 Z786 79),(R Z4948 u86 86),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u104 (R u102 Z2071 102) 104),(R Z5447 u106 106),(R u104 (R u102 Z2071 102) 104),(R u104 (R u102 Z2071 102) 104)⟩,⟨Z2978,(R Z5990 u68 68),Z2978,Z2978⟩⟩,⟨⟨Z261,Z4152,(R Z7745 u116 116),Z261⟩,⟨(R (R Z1285 u81 81) u90 90),(R Z5037 u106 106),(R (R Z1285 u81 81) u90 90),(R (R Z1285 u81 81) u90 90)⟩,⟨(R u44 Z2253 44),(R Z5549 u90 90),(R u44 Z2253 44),(R u44 Z2253 44)⟩,⟨Z3182,(R Z6489 u92 92),Z3182,Z3182⟩⟩,⟨⟨Z481,Z4696,Z481,Z481⟩,⟨Z1512,Z5136,Z1512,Z1512⟩,⟨Z2454,Z5667,Z2454,Z2454⟩,⟨(R u127 Z3294 127),(R (R Z6818 u68 68) u92 92),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨Z686,(R Z4831 u106 106),Z686,Z686⟩,⟨Z1808,(R Z5341 u86 86),Z1808,Z1808⟩,⟨(R u113 Z2745 113),Z5781,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3540,Z7097,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3814,Z7587,(R u1 Z40 1)⟩,⟨Z1023,(R Z4968 u90 90),Z1023,Z1023⟩,⟨(R Z2133 u106 106),(R Z5488 u106 106),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u63 Z3019 63),Z6071,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u15 Z309 15),(R Z4407 u90 90),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1343,Z5055,Z1343,Z1343⟩,⟨Z2300,(R Z5574 u90 90),Z2300,Z2300⟩,⟨Z3217,Z6567,Z3217,Z3217⟩⟩,⟨⟨(R u15 Z518 15),(R Z4744 u106 106),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R Z1550 u86 86),Z5154,(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨(R u113 Z2528 113),Z5704,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3327,(R Z6846 u68 68),Z3327,Z3327⟩⟩,⟨⟨Z708,Z4863,Z708,Z708⟩,⟨Z1834,(R Z5368 u86 86),Z1834,Z1834⟩,⟨Z2806,Z5827,Z2806,Z2806⟩,⟨Z3614,Z7128,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3868,(R Z7646 u92 92),(R u65 Z129 65)⟩,⟨Z1096,Z4987,Z1096,Z1096⟩,⟨(R u44 Z2150 44),Z5508,(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨Z3068,Z6155,Z3068,Z3068⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z4552,(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨Z1406,Z5090,Z1406,Z1406⟩,⟨Z2349,Z5598,Z2349,Z2349⟩,⟨(R u63 Z3238 63),(R Z6706 u116 116),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u44 Z569 44),(R Z4784 u86 86),(R u44 Z569 44),(R u44 Z569 44)⟩,⟨(R Z1630 u24 24),Z5182,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u113 (R u82 Z2574 82) 113),(R Z5733 u106 106),(R u113 (R u82 Z2574 82) 113),(R u113 (R u82 Z2574 82) 113)⟩,⟨Z3417,(R Z6959 u92 92),Z3417,Z3417⟩⟩,⟨⟨(R u15 Z730 15),Z4893,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u104 (R u102 Z1951 102) 104),(R (R Z5400 u86 86) u106 106),(R u104 (R u102 Z1951 102) 104),(R u104 (R u102 Z1951 102) 104)⟩,⟨Z2860,(R Z5848 u106 106),Z2860,Z2860⟩,⟨Z3647,(R (R Z7320 u83 83) u92 92),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z4024 u106 106),(R Z7694 u116 116),(R u1 Z213 1)⟩,⟨(R u88 (R u84 Z1226 84) 88),Z5009,(R u88 (R u84 Z1226 84) 88),(R u88 (R u84 Z1226 84) 88)⟩,⟨Z2235,(R Z5530 u90 90),Z2235,Z2235⟩,⟨(R u63 Z3126 63),Z6311,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u65 Z440 65),Z4628,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1495,(R Z5110 u90 90),Z1495,Z1495⟩,⟨(R u102 Z2382 102),(R Z5635 u106 106),(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨(R u127 Z3261 127),(R (R Z6745 u68 68) u116 116),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u15 Z630 15),Z4811,(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R Z1734 u38 38),(R Z5323 u86 86),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R Z2669 u20 20),Z5764,(R Z2669 u20 20),(R Z2669 u20 20)⟩,⟨Z3498,Z6999,Z3498,Z3498⟩⟩,⟨⟨(R u79 Z751 79),Z4915,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R Z2002 u40 40),(R Z5421 u90 90),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u49 Z2927 49),Z5868,(R u49 Z2927 49),(R u49 Z2927 49)⟩,⟨Z3725,(R Z7360 u83 83),Z3725,Z3725⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3765,(R Z7486 u116 116),(R u65 Z20 65)⟩,⟨(R u79 Z790 79),(R Z4952 u90 90),(R u79 Z790 79),(R u79 Z790 79)⟩,⟨(R u104 Z2081 104),Z5453,(R u104 Z2081 104),(R u104 Z2081 104)⟩,⟨Z2987,(R Z6023 u68 68),Z2987,Z2987⟩⟩,⟨⟨(R Z272 u38 38),Z4184,Z7758,(R Z272 u38 38)⟩,⟨Z1292,(R Z5041 u106 106),Z1292,Z1292⟩,⟨(R u44 Z2257 44),(R Z5561 u90 90),(R u44 Z2257 44),(R u44 Z2257 44)⟩,⟨Z3199,Z6503,Z3199,Z3199⟩⟩,⟨⟨Z485,Z4720,Z485,Z485⟩,⟨Z1516,(R Z5141 u106 106),Z1516,Z1516⟩,⟨(R Z2503 u108 108),Z5683,(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨(R u127 Z3299 127),(R (R Z6823 u68 68) u92 92),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨Z691,Z4839,Z691,Z691⟩,⟨Z1814,(R Z5350 u86 86),Z1814,Z1814⟩,⟨Z2764,Z5785,Z2764,Z2764⟩,⟨Z3559,(R Z7110 u92 92),Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z3828,(R Z7602 u116 116),(R u82 (R u65 Z67 65) 82)⟩,⟨Z1046,(R Z4973 u90 90),Z1046,Z1046⟩,⟨(R u44 Z2138 44),(R Z5492 u106 106),(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨(R u63 Z3031 63),(R Z6091 u116 116),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u79 Z328 79),(R Z4420 u90 90),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1364,(R Z5075 u86 86),Z1364,Z1364⟩,⟨Z2319,(R Z5578 u90 90),Z2319,Z2319⟩,⟨Z3222,Z6595,Z3222,Z3222⟩⟩,⟨⟨(R u79 Z539 79),Z4748,(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5166,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2534 113),(R Z5710 u106 106),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3353,(R (R Z6881 u68 68) u116 116),Z3353,Z3353⟩⟩,⟨⟨Z714,Z4867,Z714,Z714⟩,⟨Z1871,(R Z5372 u86 86),Z1871,Z1871⟩,⟨(R u63 Z2815 63),Z5833,(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3618,(R Z7134 u116 116),Z3618,Z3618⟩⟩⟩,⟨⟨⟨Z152,Z3876,(R Z7651 u92 92),Z152⟩,⟨(R (R Z1102 u18 18) u24 24),Z4991,(R (R Z1102 u18 18) u24 24),(R (R Z1102 u18 18) u24 24)⟩,⟨Z2154,(R Z5515 u90 90),Z2154,Z2154⟩,⟨Z3086,(R Z6234 u83 83),Z3086,Z3086⟩⟩,⟨⟨(R u104 (R u88 Z395 88) 104),(R Z4564 u106 106),(R u104 (R u88 Z395 88) 104),(R u104 (R u88 Z395 88) 104)⟩,⟨Z1447,Z5097,Z1447,Z1447⟩,⟨Z2355,Z5605,Z2355,Z2355⟩,⟨(R u63 Z3247 63),(R Z6716 u68 68),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u44 Z581 44),(R Z4793 u86 86),(R u44 Z581 44),(R u44 Z581 44)⟩,⟨(R u88 Z1652 88),Z5187,(R u88 Z1652 88),(R u88 Z1652 88)⟩,⟨(R u49 Z2595 49),(R Z5737 u106 106),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3451,(R Z6974 u92 92),Z3451,Z3451⟩⟩,⟨⟨(R u15 Z735 15),Z4899,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u102 Z1957 102),(R Z5405 u86 86),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R (R Z2882 u24 24) u40 40),(R Z5852 u106 106),(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩,⟨Z3663,(R (R Z7333 u83 83) u92 92),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4072,(R Z7702 u116 116),(R u65 Z227 65)⟩,⟨Z1236,Z5015,Z1236,Z1236⟩,⟨(R Z2240 u108 108),(R (R Z5535 u90 90) u106 106),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u63 Z3137 63),Z6406,(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4656 u106 106),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1500,(R Z5114 u90 90),Z1500,Z1500⟩,⟨(R u102 Z2389 102),Z5642,(R u102 Z2389 102),(R u102 Z2389 102)⟩,⟨(R u63 Z3266 63),(R (R Z6768 u68 68) u83 83),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 Z646 79),(R Z4815 u90 90),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u102 Z1750 102),(R (R Z5328 u86 86) u90 90),(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨(R Z2673 u20 20),(R Z5768 u106 106),(R Z2673 u20 20),(R Z2673 u20 20)⟩,⟨Z3505,Z7032,Z3505,Z3505⟩⟩,⟨⟨Z758,Z4919,Z758,Z758⟩,⟨(R u104 Z2010 104),(R Z5427 u90 90),(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u113 Z2943 113),Z5872,(R u113 Z2943 113),(R u113 Z2943 113)⟩,⟨Z3735,Z7412,Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3773,(R Z7570 u92 92),(R u65 Z25 65)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4956,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2104,Z5467,Z2104,Z2104⟩,⟨Z3002,Z6043,Z3002,Z3002⟩⟩,⟨⟨Z284,(R Z4341 u106 106),(R Z7767 u116 116),Z284⟩,⟨Z1300,Z5046,Z1300,Z1300⟩,⟨(R u44 Z2261 44),(R Z5565 u90 90),(R u44 Z2261 44),(R u44 Z2261 44)⟩,⟨Z3203,Z6538,Z3203,Z3203⟩⟩,⟨⟨(R Z507 u106 106),(R Z4735 u86 86),(R Z507 u106 106),(R Z507 u106 106)⟩,⟨Z1520,Z5145,Z1520,Z1520⟩,⟨(R u49 Z2514 49),(R Z5690 u106 106),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3318,(R (R Z6828 u68 68) u92 92),Z3318,Z3318⟩⟩,⟨⟨Z695,Z4851,Z695,Z695⟩,⟨(R u44 Z1820 44),(R Z5357 u86 86),(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨(R Z2774 u38 38),(R Z5817 u106 106),(R Z2774 u38 38),(R Z2774 u38 38)⟩,⟨Z3566,(R Z7116 u92 92),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z3832,(R Z7635 u92 92),(R u82 (R u65 Z71 65) 82)⟩,⟨(R (R Z1070 u81 81) u86 86),(R Z4977 u90 90),(R (R Z1070 u81 81) u86 86),(R (R Z1070 u81 81) u86 86)⟩,⟨Z2142,Z5497,Z2142,Z2142⟩,⟨(R u127 Z3049 127),(R Z6121 u92 92),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u79 Z343 79),Z4464,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R Z1390 u92 92),(R Z5080 u86 86),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2338,(R Z5582 u90 90),Z2338,Z2338⟩,⟨Z3226,(R Z6619 u116 116),Z3226,Z3226⟩⟩,⟨⟨(R u79 Z550 79),Z4753,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5173 u106 106),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2541,Z5714,Z2541,Z2541⟩,⟨Z3375,Z6900,Z3375,Z3375⟩⟩,⟨⟨Z718,(R Z4884 u106 106),Z718,Z718⟩,⟨(R Z1896 u38 38),(R Z5378 u86 86),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u127 Z2840 127),(R Z5839 u106 106),(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3633,Z7159,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3880,(R Z7677 u92 92),(R Z164 u20 20)⟩,⟨(R Z1154 u24 24),Z4999,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2189,(R Z5520 u90 90),Z2189,Z2189⟩,⟨(R (R Z3118 u108 108) u116 116),(R Z6250 u83 83),(R (R Z3118 u108 108) u116 116),(R (R Z3118 u108 108) u116 116)⟩⟩,⟨⟨(R u1 Z411 1),Z4575,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1470,Z5101,Z1470,Z1470⟩,⟨Z2364,Z5614,Z2364,Z2364⟩,⟨(R u127 Z3251 127),(R Z6722 u68 68),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R (R Z613 u68 68) u108 108),(R Z4798 u86 86),(R (R Z613 u68 68) u108 108),(R (R Z613 u68 68) u108 108)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5192,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2610 49),Z5748,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3456,(R Z6980 u92 92),Z3456,Z3456⟩⟩,⟨⟨(R u79 Z742 79),(R Z4905 u86 86),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u104 (R u102 Z1964 102) 104),(R Z5409 u86 86),(R u104 (R u102 Z1964 102) 104),(R u104 (R u102 Z1964 102) 104)⟩,⟨(R u88 Z2889 88),Z5859,(R u88 Z2889 88),(R u88 Z2889 88)⟩,⟨Z3670,(R (R Z7342 u83 83) u92 92),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u65 Z239 65),(R Z4096 u106 106),(R Z7727 u116 116),(R u65 Z239 65)⟩,⟨Z1256,Z5020,Z1256,Z1256⟩,⟨(R u44 Z2245 44),(R Z5540 u90 90),(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨(R u127 Z3153 127),Z6442,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z462,(R Z4664 u106 106),Z462,Z462⟩,⟨Z1504,Z5123,Z1504,Z1504⟩,⟨(R u63 (R u15 Z2411 15) 63),Z5652,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3270 63),(R Z6784 u68 68),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u79 Z657 79),(R Z4820 u90 90),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1783,(R (R (R Z5333 u86 86) u90 90) u106 106),Z1783,Z1783⟩,⟨(R u49 Z2717 49),(R Z5772 u106 106),(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3522,(R Z7055 u83 83),Z3522,Z3522⟩⟩,⟨⟨(R u15 Z762 15),(R Z4939 u86 86),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u104 (R u102 Z2059 102) 104),Z5431,(R u104 (R u102 Z2059 102) 104),(R u104 (R u102 Z2059 102) 104)⟩,⟨(R u113 Z2953 113),(R Z5959 u68 68),(R u113 Z2953 113),(R u113 Z2953 113)⟩,⟨Z3742,(R Z7430 u92 92),Z3742,Z3742⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3758,(R Z7441 u116 116),(R u1 Z6 1)⟩,⟨(R u15 Z767 15),(R (R Z4945 u86 86) u106 106),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u104 (R u102 Z2068 102) 104),Z5443,(R u104 (R u102 Z2068 102) 104),(R u104 (R u102 Z2068 102) 104)⟩,⟨Z2971,(R (R Z5982 u68 68) u92 92),Z2971,Z2971⟩⟩,⟨⟨Z255,Z4116,Z7732,Z255⟩,⟨Z1274,Z5034,Z1274,Z1274⟩,⟨(R u44 Z2250 44),(R Z5546 u90 90),(R u44 Z2250 44),(R u44 Z2250 44)⟩,⟨(R u127 Z3165 127),(R Z6479 u92 92),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z472,Z4684,Z472,Z472⟩,⟨Z1509,(R Z5131 u106 106),Z1509,Z1509⟩,⟨(R u127 (R u79 Z2443 79) 127),Z5662,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3291 127),(R Z6809 u68 68),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨Z671,(R Z4825 u90 90),Z671,Z671⟩,⟨Z1796,(R (R Z5338 u86 86) u90 90),Z1796,Z1796⟩,⟨(R u113 Z2738 113),Z5778,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3536,(R Z7070 u92 92),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3800,Z7584,(R u1 Z36 1)⟩,⟨(R Z938 u20 20),Z4965,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z2121,Z5472,Z2121,Z2121⟩,⟨(R (R Z3016 u90 90) u106 106),Z6062,(R (R Z3016 u90 90) u106 106),(R (R Z3016 u90 90) u106 106)⟩⟩,⟨⟨(R u15 Z302 15),(R Z4383 u90 90),(R Z7850 u116 116),(R u15 Z302 15)⟩,⟨Z1311,Z5052,Z1311,Z1311⟩,⟨(R u44 Z2267 44),(R (R Z5570 u90 90) u106 106),(R u44 Z2267 44),(R u44 Z2267 44)⟩,⟨Z3212,(R Z6559 u116 116),Z3212,Z3212⟩⟩,⟨⟨Z512,Z4740,Z512,Z512⟩,⟨(R (R Z1547 u86 86) u90 90),Z5151,(R (R Z1547 u86 86) u90 90),(R (R Z1547 u86 86) u90 90)⟩,⟨(R u113 Z2525 113),Z5698,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3324,(R Z6837 u68 68),Z3324,Z3324⟩⟩,⟨⟨Z704,Z4858,Z704,Z704⟩,⟨Z1828,(R Z5363 u86 86),Z1828,Z1828⟩,⟨(R u102 Z2793 102),(R Z5822 u106 106),(R u102 Z2793 102),(R u102 Z2793 102)⟩,⟨Z3595,(R Z7125 u116 116),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3860,(R Z7642 u92 92),(R u1 Z100 1)⟩,⟨Z1084,Z4983,Z1084,Z1084⟩,⟨(R u44 Z2147 44),Z5505,(R u44 Z2147 44),(R u44 Z2147 44)⟩,⟨(R u127 Z3061 127),Z6135,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z364,Z4540,Z364,Z364⟩,⟨Z1400,(R Z5086 u86 86),Z1400,Z1400⟩,⟨Z2345,Z5588,Z2345,Z2345⟩,⟨(R u63 Z3234 63),Z6699,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z562,Z4764,Z562,Z562⟩,⟨(R Z1627 u24 24),Z5179,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u49 Z2547 49),Z5728,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3395,Z6936,Z3395,Z3395⟩⟩,⟨⟨Z723,Z4890,Z723,Z723⟩,⟨(R u102 Z1906 102),(R Z5393 u86 86),(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u127 Z2852 127),(R Z5844 u106 106),(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3642,Z7172,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3886,(R Z7687 u92 92),(R u1 Z200 1)⟩,⟨(R u88 (R u84 Z1214 84) 88),(R Z5005 u106 106),(R u88 (R u84 Z1214 84) 88),(R u88 (R u84 Z1214 84) 88)⟩,⟨(R u44 Z2198 44),(R Z5527 u90 90),(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨(R (R (R Z3123 u92 92) u108 108) u116 116),(R Z6301 u92 92),(R (R (R Z3123 u92 92) u108 108) u116 116),(R (R (R Z3123 u92 92) u108 108) u116 116)⟩⟩,⟨⟨(R u1 Z426 1),Z4584,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1490,(R Z5107 u90 90),Z1490,Z1490⟩,⟨(R u102 Z2376 102),(R Z5632 u106 106),(R u102 Z2376 102),(R u102 Z2376 102)⟩,⟨(R u127 Z3257 127),(R Z6737 u68 68),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z618,(R Z4806 u106 106),Z618,Z618⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5317 u86 86),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2653,(R Z5761 u106 106),Z2653,Z2653⟩,⟨Z3464,Z6991,Z3464,Z3464⟩⟩,⟨⟨(R u79 Z747 79),Z4910,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1977,(R Z5416 u86 86),Z1977,Z1977⟩,⟨Z2912,Z5864,Z2912,Z2912⟩,⟨Z3701,(R Z7351 u83 83),Z3701,Z3701⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3762,Z7451,(R u1 Z12 1)⟩,⟨(R u79 Z787 79),(R Z4949 u86 86),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u104 Z2073 104),Z5450,(R u104 Z2073 104),(R u104 Z2073 104)⟩,⟨Z2981,(R Z5991 u68 68),Z2981,Z2981⟩⟩,⟨⟨(R Z269 u38 38),(R Z4164 u106 106),Z7747,(R Z269 u38 38)⟩,⟨(R (R Z1286 u81 81) u90 90),(R Z5038 u106 106),(R (R Z1286 u81 81) u90 90),(R (R Z1286 u81 81) u90 90)⟩,⟨(R u44 Z2254 44),(R Z5550 u90 90),(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨Z3194,(R Z6490 u92 92),Z3194,Z3194⟩⟩,⟨⟨Z482,Z4704,Z482,Z482⟩,⟨Z1513,Z5137,Z1513,Z1513⟩,⟨(R Z2478 u40 40),Z5668,(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨(R u127 Z3295 127),(R (R Z6819 u68 68) u92 92),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨Z688,Z4832,Z688,Z688⟩,⟨Z1809,(R (R Z5345 u86 86) u106 106),Z1809,Z1809⟩,⟨Z2753,Z5782,Z2753,Z2753⟩,⟨Z3542,(R Z7104 u116 116),Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3823,Z7588,(R u1 Z42 1)⟩,⟨Z1025,(R Z4969 u90 90),Z1025,Z1025⟩,⟨(R Z2134 u106 106),(R Z5489 u106 106),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u63 Z3024 63),Z6079,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u15 Z315 15),(R Z4416 u90 90),(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1355,Z5056,Z1355,Z1355⟩,⟨Z2303,(R Z5575 u90 90),Z2303,Z2303⟩,⟨Z3218,Z6571,Z3218,Z3218⟩⟩,⟨⟨(R u15 Z519 15),Z4745,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R (R Z1551 u86 86) u90 90),Z5155,(R (R Z1551 u86 86) u90 90),(R (R Z1551 u86 86) u90 90)⟩,⟨(R u113 Z2530 113),Z5705,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3328,(R Z6847 u68 68),Z3328,Z3328⟩⟩,⟨⟨Z709,Z4864,Z709,Z709⟩,⟨(R u44 Z1838 44),(R Z5369 u86 86),(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨(R u63 Z2808 63),Z5828,(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3615,Z7129,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R (R Z139 u68 68) u83 83),Z3873,(R Z7648 u92 92),(R (R Z139 u68 68) u83 83)⟩,⟨(R (R Z1097 u18 18) u24 24),Z4988,(R (R Z1097 u18 18) u24 24),(R (R Z1097 u18 18) u24 24)⟩,⟨(R u44 Z2151 44),(R Z5510 u90 90),(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨Z3071,(R Z6158 u116 116),Z3071,Z3071⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z4560,(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨Z1407,Z5091,Z1407,Z1407⟩,⟨Z2351,Z5600,Z2351,Z2351⟩,⟨(R u63 Z3239 63),(R Z6707 u116 116),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u44 Z574 44),(R (R Z4785 u86 86) u90 90),(R u44 Z574 44),(R u44 Z574 44)⟩,⟨(R Z1631 u24 24),Z5183,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u113 Z2575 113),(R Z5734 u106 106),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3418,Z6960,Z3418,Z3418⟩⟩,⟨⟨(R u15 Z731 15),Z4894,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u104 (R u102 Z1952 102) 104),(R (R Z5401 u86 86) u106 106),(R u104 (R u102 Z1952 102) 104),(R u104 (R u102 Z1952 102) 104)⟩,⟨Z2870,(R Z5849 u106 106),Z2870,Z2870⟩,⟨Z3649,(R Z7321 u83 83),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4028,Z7695,(R u65 Z221 65)⟩,⟨(R u88 (R u84 Z1227 84) 88),Z5010,(R u88 (R u84 Z1227 84) 88),(R u88 (R u84 Z1227 84) 88)⟩,⟨(R Z2236 u108 108),(R Z5531 u90 90),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u63 Z3127 63),Z6335,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u65 Z441 65),Z4636,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1496,(R Z5111 u90 90),Z1496,Z1496⟩,⟨(R u102 Z2383 102),(R Z5636 u106 106),(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨(R u127 Z3263 127),(R Z6746 u68 68),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u15 Z631 15),Z4812,(R u15 Z631 15),(R u15 Z631 15)⟩,⟨(R Z1735 u38 38),(R Z5325 u86 86),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R Z2670 u20 20),Z5765,(R Z2670 u20 20),(R Z2670 u20 20)⟩,⟨Z3500,Z7000,Z3500,Z3500⟩⟩,⟨⟨(R u79 Z752 79),Z4916,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u104 Z2004 104),(R Z5423 u90 90),(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u49 Z2930 49),Z5869,(R u49 Z2930 49),(R u49 Z2930 49)⟩,⟨Z3726,(R Z7361 u83 83),Z3726,Z3726⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3767,Z7488,(R u65 Z21 65)⟩,⟨(R u79 Z791 79),Z4953,(R u79 Z791 79),(R u79 Z791 79)⟩,⟨Z2083,(R Z5457 u106 106),Z2083,Z2083⟩,⟨Z2989,(R Z6027 u68 68),Z2989,Z2989⟩⟩,⟨⟨(R Z273 u38 38),(R Z4263 u86 86),Z7764,(R Z273 u38 38)⟩,⟨Z1294,Z5043,Z1294,Z1294⟩,⟨(R u44 Z2258 44),(R Z5562 u90 90),(R u44 Z2258 44),(R u44 Z2258 44)⟩,⟨Z3200,Z6519,Z3200,Z3200⟩⟩,⟨⟨Z486,Z4724,Z486,Z486⟩,⟨Z1517,Z5142,Z1517,Z1517⟩,⟨(R u49 Z2509 49),Z5686,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3300 127),(R (R Z6825 u68 68) u92 92),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨Z692,(R Z4842 u106 106),Z692,Z692⟩,⟨Z1815,(R Z5352 u86 86),Z1815,Z1815⟩,⟨Z2766,Z5786,Z2766,Z2766⟩,⟨Z3561,(R Z7112 u92 92),Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3829,(R Z7631 u116 116),(R u65 Z68 65)⟩,⟨Z1048,(R Z4974 u90 90),Z1048,Z1048⟩,⟨(R u44 Z2139 44),(R Z5493 u106 106),(R u44 Z2139 44),(R u44 Z2139 44)⟩,⟨(R u63 Z3037 63),Z6095,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u79 Z331 79),Z4423,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1366,(R Z5076 u86 86),Z1366,Z1366⟩,⟨Z2326,(R Z5579 u90 90),Z2326,Z2326⟩,⟨Z3223,Z6599,Z3223,Z3223⟩⟩,⟨⟨(R u79 Z543 79),Z4749,(R u79 Z543 79),(R u79 Z543 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5168,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2535 113),Z5711,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3357,(R (R Z6882 u68 68) u116 116),Z3357,Z3357⟩⟩,⟨⟨Z715,Z4879,Z715,Z715⟩,⟨(R Z1892 u38 38),(R Z5374 u86 86),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u63 Z2826 63),Z5834,(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3619,Z7135,Z3619,Z3619⟩⟩⟩,⟨⟨⟨Z154,Z3877,(R (R Z7657 u92 92) u116 116),Z154⟩,⟨Z1129,Z4992,Z1129,Z1129⟩,⟨Z2155,(R Z5517 u90 90),Z2155,Z2155⟩,⟨(R u44 Z3087 44),(R Z6242 u83 83),(R u44 Z3087 44),(R u44 Z3087 44)⟩⟩,⟨⟨(R u104 (R u88 Z399 88) 104),Z4568,(R u104 (R u88 Z399 88) 104),(R u104 (R u88 Z399 88) 104)⟩,⟨Z1452,Z5098,Z1452,Z1452⟩,⟨Z2358,Z5606,Z2358,Z2358⟩,⟨(R u127 Z3248 127),(R (R Z6719 u68 68) u92 92),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u44 Z585 44),(R Z4795 u86 86),(R u44 Z585 44),(R u44 Z585 44)⟩,⟨(R Z1655 u92 92),Z5188,(R Z1655 u92 92),(R Z1655 u92 92)⟩,⟨(R u49 Z2596 49),Z5739,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3452,(R Z6976 u92 92),Z3452,Z3452⟩⟩,⟨⟨(R u15 Z738 15),Z4900,(R u15 Z738 15),(R u15 Z738 15)⟩,⟨(R u104 (R u102 Z1961 102) 104),(R Z5406 u86 86),(R u104 (R u102 Z1961 102) 104),(R u104 (R u102 Z1961 102) 104)⟩,⟨(R (R Z2883 u24 24) u40 40),Z5853,(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩,⟨Z3665,(R (R Z7339 u83 83) u92 92),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4080,(R Z7709 u116 116),(R u65 Z232 65)⟩,⟨Z1241,Z5017,Z1241,Z1241⟩,⟨Z2241,(R Z5536 u90 90),Z2241,Z2241⟩,⟨(R u63 Z3140 63),Z6410,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4657 u106 106),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1501,Z5116,Z1501,Z1501⟩,⟨Z2390,Z5648,Z2390,Z2390⟩,⟨(R u63 Z3267 63),(R (R Z6781 u68 68) u92 92),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u79 Z647 79),(R Z4816 u90 90),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R Z1762 u106 106),(R (R Z5329 u86 86) u90 90),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2700,(R Z5769 u106 106),Z2700,Z2700⟩,⟨Z3506,(R Z7034 u116 116),Z3506,Z3506⟩⟩,⟨⟨(R u15 Z759 15),Z4920,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z2029,(R Z5428 u90 90),Z2029,Z2029⟩,⟨(R u113 Z2946 113),(R Z5954 u68 68),(R u113 Z2946 113),(R u113 Z2946 113)⟩,⟨Z3737,(R Z7423 u92 92),Z3737,Z3737⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3774,(R Z7574 u92 92),(R u65 Z28 65)⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z4959 u106 106),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2105,Z5468,Z2105,Z2105⟩,⟨(R Z3012 u106 106),Z6051,(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨(R u102 Z288 102),(R Z4343 u106 106),Z7768,(R u102 Z288 102)⟩,⟨Z1301,Z5047,Z1301,Z1301⟩,⟨(R u44 Z2262 44),(R (R Z5566 u90 90) u106 106),(R u44 Z2262 44),(R u44 Z2262 44)⟩,⟨Z3208,Z6539,Z3208,Z3208⟩⟩,⟨⟨(R (R Z508 u90 90) u106 106),Z4736,(R (R Z508 u90 90) u106 106),(R (R Z508 u90 90) u106 106)⟩,⟨Z1529,Z5146,Z1529,Z1529⟩,⟨(R u49 Z2515 49),(R Z5691 u106 106),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3319,(R Z6829 u68 68),Z3319,Z3319⟩⟩,⟨⟨Z696,(R Z4852 u106 106),Z696,Z696⟩,⟨Z1821,(R Z5359 u86 86),Z1821,Z1821⟩,⟨(R Z2776 u38 38),(R Z5818 u106 106),(R Z2776 u38 38),(R Z2776 u38 38)⟩,⟨Z3572,(R Z7117 u92 92),Z3572,Z3572⟩⟩⟩,⟨⟨⟨Z88,Z3847,(R Z7637 u92 92),Z88⟩,⟨(R (R Z1071 u81 81) u86 86),(R Z4978 u90 90),(R (R Z1071 u81 81) u86 86),(R (R Z1071 u81 81) u86 86)⟩,⟨Z2143,Z5498,Z2143,Z2143⟩,⟨(R u127 Z3050 127),(R Z6123 u92 92),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u79 Z346 79),Z4516,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R (R Z1392 u83 83) u92 92),(R (R Z5081 u86 86) u106 106),(R (R Z1392 u83 83) u92 92),(R (R Z1392 u83 83) u92 92)⟩,⟨Z2339,(R Z5583 u90 90),Z2339,Z2339⟩,⟨Z3227,Z6623,Z3227,Z3227⟩⟩,⟨⟨(R u79 Z551 79),(R Z4754 u90 90),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5174 u106 106),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2542 49),Z5715,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3376,(R (R Z6920 u83 83) u92 92),Z3376,Z3376⟩⟩,⟨⟨Z719,(R Z4885 u106 106),Z719,Z719⟩,⟨Z1897,(R Z5379 u86 86),Z1897,Z1897⟩,⟨(R u127 Z2846 127),(R Z5840 u106 106),(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3635,Z7161,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3881,(R (R Z7682 u92 92) u116 116),(R Z165 u20 20)⟩,⟨(R u88 Z1158 88),Z5000,(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R u44 Z2191 44),(R Z5521 u90 90),(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨(R (R Z3119 u92 92) u116 116),(R Z6254 u83 83),(R (R Z3119 u92 92) u116 116),(R (R Z3119 u92 92) u116 116)⟩⟩,⟨⟨(R u1 Z414 1),Z4576,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1471,(R Z5102 u90 90),Z1471,Z1471⟩,⟨Z2367,Z5615,Z2367,Z2367⟩,⟨(R u127 Z3252 127),(R (R Z6728 u68 68) u116 116),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R (R Z614 u92 92) u108 108),(R Z4799 u90 90),(R (R Z614 u92 92) u108 108),(R (R Z614 u92 92) u108 108)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5313 u86 86) u90 90),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2632 113),Z5749,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3458,(R Z6981 u92 92),Z3458,Z3458⟩⟩,⟨⟨(R u79 Z743 79),Z4906,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u104 (R u102 Z1965 102) 104),(R Z5412 u86 86),(R u104 (R u102 Z1965 102) 104),(R u104 (R u102 Z1965 102) 104)⟩,⟨(R u104 (R u88 Z2895 88) 104),Z5860,(R u104 (R u88 Z2895 88) 104),(R u104 (R u88 Z2895 88) 104)⟩,⟨Z3680,(R Z7343 u83 83),Z3680,Z3680⟩⟩⟩,⟨⟨⟨Z244,Z4100,Z7728,Z244⟩,⟨Z1257,(R Z5029 u106 106),Z1257,Z1257⟩,⟨(R u44 Z2246 44),(R Z5541 u90 90),(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨(R u127 Z3154 127),(R Z6450 u92 92),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z463,(R Z4668 u106 106),Z463,Z463⟩,⟨Z1505,Z5125,Z1505,Z1505⟩,⟨(R u63 (R u15 Z2417 15) 63),Z5653,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3271 63),(R (R Z6790 u68 68) u116 116),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u79 Z658 79),(R Z4821 u90 90),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1786,(R (R Z5334 u86 86) u90 90),Z1786,Z1786⟩,⟨(R u49 Z2719 49),(R Z5773 u106 106),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3524,(R (R Z7056 u83 83) u92 92),Z3524,Z3524⟩⟩,⟨⟨(R u15 Z763 15),(R Z4940 u86 86),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u104 (R u102 Z2060 102) 104),Z5432,(R u104 (R u102 Z2060 102) 104),(R u104 (R u102 Z2060 102) 104)⟩,⟨(R u113 Z2955 113),(R (R Z5966 u68 68) u83 83),(R u113 Z2955 113),(R u113 Z2955 113)⟩,⟨Z3745,(R (R Z7431 u92 92) u116 116),Z3745,Z3745⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28874 ok28874)
