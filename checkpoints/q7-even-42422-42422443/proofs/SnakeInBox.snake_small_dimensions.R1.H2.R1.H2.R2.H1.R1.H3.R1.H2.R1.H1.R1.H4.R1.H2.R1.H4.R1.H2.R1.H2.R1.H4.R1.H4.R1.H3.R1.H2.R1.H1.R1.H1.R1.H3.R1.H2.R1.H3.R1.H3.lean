import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1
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
private def s20511 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 774711497837576220) (lf 57349) (lf 57349)) (node (lf 1062952877763674252) (lf 1117005965339246668) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 12691900403601495457864) (lf 134153975529546) (lf 12691900403601495457864) (lf 12691900403601495457864)) (lf 3293443)) (node (node (lf 13624500363) (lf 783718699776720936) (lf 13624500363) (lf 13624500363)) (node (lf 136901614297257) (lf 891820484734795844) (lf 136901614297257) (lf 136901614297257)) (node (lf 66528037642341) (lf 1099008059235991640) (lf 66528037642341) (lf 66528037642341)) (lf 3293509)) (node (node (lf 10182981046450943836164) (lf 94564040409132) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 55531042054213) (lf 8560036924712169029644) (lf 55531042054213) (lf 55531042054213)) (lf 1957999) (lf 3252619)) (node (node (lf 11611218053) (lf 7379562420672666271798) (lf 11611218053) (lf 11611218053)) (node (lf 1495237412451287052) (lf 8707773011286746021908) (lf 1495237412451287052) (lf 1495237412451287052)) (lf 16577781975) (lf 113254932774979))) (node (node (node (lf 873778601320824964) (lf 94563637493788) (lf 873778601320824964) (lf 873778601320824964)) (node (lf 133603213598867) (lf 108858027065352) (lf 133603213598867) (lf 133603213598867)) (node (lf 942183) (lf 8560172056890246201400) (lf 942183) (lf 942183)) (lf 3457297)) (node (node (lf 81000834017453136196747268) (lf 7379562412976084877352) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 7010609527555859234970) (lf 127550328922200) (lf 7010609527555859234970) (lf 7010609527555859234970)) (lf 132506789388457) (lf 3391821)) (node (node (lf 12282159251) (lf 837765193840148526) (lf 12282159251) (lf 12282159251)) (node (lf 98530627489893313900199942) (lf 7305757406889440149516) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 1974385) (lf 878294295977984016)) (node (node (lf 127005338443943) (lf 864793388674187322) (lf 127005338443943) (lf 127005338443943)) (node (lf 1974479) (lf 134151559610406) (lf 1974479) (lf 1974479)) (lf 136905641238713) (lf 131954482479188))) (node (node (node (lf 1543577607) (lf 900822184887795740) (lf 1543577607) (lf 1543577607)) (node (lf 11363716799950764785684) (lf 9932890132) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 7852597349) (lf 909830484728037436) (lf 7852597349) (lf 7852597349)) (lf 3522847)) (node (node (lf 11745239183) (lf 9150512894450206359592) (lf 11745239183) (lf 11745239183)) (node (lf 106115557187757) (lf 12616957960) (lf 106115557187757) (lf 106115557187757)) (lf 7315742795) (lf 3424599)) (node (node (lf 12550627467) (lf 900819985864507444) (lf 12550627467) (lf 12550627467)) (node (lf 40136939708425) (lf 909804096448970764) (lf 40136939708425) (lf 40136939708425)) (lf 16846332147) (lf 878301994170105896)) (node (node (lf 128105521160359) (lf 927847081589702720) (lf 128105521160359) (lf 128105521160359)) (node (lf 117661905731730) (lf 129754318340146) (lf 117661905731730) (lf 117661905731730)) (lf 2056437) (lf 8855193839290336739344))) (node (node (node (lf 79791760605864921497911300) (lf 117653516156956) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 9076653868811560468630) (lf 1564760) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 7449944167) (lf 8707809066472044118084) (lf 7449944167) (lf 7449944167)) (lf 3178809)) (node (node (lf 3422724115) (lf 8855256905078282829868) (lf 3422724115) (lf 3422724115)) (node (lf 11806492703664705601568) (lf 108857557303304) (lf 11806492703664705601568) (lf 11806492703664705601568)) (lf 62129722662989) (lf 3342691)) (node (node (lf 221199) (lf 109956800512052) (lf 221199) (lf 221199)) (node (lf 1663051) (lf 108861583835156) (lf 1663051) (lf 1663051)) (lf 112434528969722038816768052) (lf 900827140743299136)) (node (node (lf 1053944579064430763) (lf 1117002666804346952) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 48934106587159) (lf 129754989428796) (lf 48934106587159) (lf 48934106587159)) (lf 115457138689183988937637950) (lf 7379562399781945344016)))) (node (node (node (node (lf 155655) (lf 92364077334556) (lf 155655) (lf 155655)) (node (lf 131403384971431) (lf 136347495596108) (lf 131403384971431) (lf 131403384971431)) (node (lf 12765696389844703002698) (lf 134154512400466) (lf 12765696389844703002698) (lf 12765696389844703002698)) (lf 3211529)) (node (node (lf 24740152582155) (lf 900812289283096616) (lf 24740152582155) (lf 24740152582155)) (node (lf 16711688377) (lf 1044942872669577284) (lf 16711688377) (lf 16711688377)) (lf 66527500509225) (lf 3227975)) (node (node (lf 10182981059645553156100) (lf 963864884029325356) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 97926681115941660810297348) (lf 103363488743436) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 7584210991) (lf 3506553)) (node (node (lf 125355869667460) (lf 900819986133090358) (lf 125355869667460) (lf 125355869667460)) (node (lf 12322920488879339945998) (lf 1062930883168370708) (lf 12322920488879339945998) (lf 12322920488879339945998)) (lf 2039929) (lf 13086916684))) (node (node (node (lf 4630585349) (lf 1116987273641295900) (lf 4630585349) (lf 4630585349)) (node (lf 133053390676114) (lf 127550328922120) (lf 133053390676114) (lf 133053390676114)) (node (lf 1925349) (lf 9002956965054864048184) (lf 1925349) (lf 1925349)) (lf 3277077)) (node (node (lf 79174300680324) (lf 864783493472190504) (lf 79174300680324) (lf 79174300680324)) (node (lf 9224227823600260169882) (lf 9395339272) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 136905372803241) (lf 3440975)) (node (node (lf 12416376981) (lf 900815588086579246) (lf 12416376981) (lf 12416376981)) (node (lf 118211393167559) (lf 8560136003903971360780) (lf 118211393167559) (lf 118211393167559)) (lf 1657395039200723048) (lf 963877532305375248)) (node (node (lf 1035923583082487942) (lf 9150485882748046737466) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 1974417) (lf 107763548586026) (lf 1974417) (lf 1974417)) (lf 136905708339384) (lf 1117010368419266646))) (node (node (node (lf 11208351879) (lf 105558217064476) (lf 11208351879) (lf 11208351879)) (node (lf 31339772698647) (lf 945837291984273428) (lf 31339772698647) (lf 31339772698647)) (node (lf 7852564549) (lf 945859281747066940) (lf 7852564549) (lf 7852564549)) (lf 3522857)) (node (node (lf 13892706439) (lf 1080956277062582312) (lf 13892706439) (lf 13892706439)) (node (lf 105565801365676) (lf 14093533192) (lf 105565801365676) (lf 105565801365676)) (lf 16846266603) (lf 3211609)) (node (node (lf 33537051025421) (lf 102259682132020) (lf 33537051025421) (lf 33537051025421)) (node (lf 57730333745221) (lf 8707809035685718540300) (lf 57730333745221) (lf 57730333745221)) (lf 16577880243) (lf 927848737165393964)) (node (node (lf 32438747504683) (lf 1080969471202000960) (lf 32438747504683) (lf 32438747504683)) (node (lf 64327403610195) (lf 108863999754296) (lf 64327403610195) (lf 64327403610195)) (lf 2056381) (lf 774698306382430224))) (node (node (node (lf 1006739467) (lf 113255335444508) (lf 1006739467) (lf 1006739467)) (node (lf 66524279136309) (lf 15570108511) (lf 66524279136309) (lf 66524279136309)) (node (lf 6912794663) (lf 1098986069003272260) (lf 6912794663) (lf 6912794663)) (lf 3350935)) (node (node (lf 10403094675) (lf 837764094328520748) (lf 10403094675) (lf 10403094675)) (node (lf 12953567416) (lf 1098993765584617480) (lf 12953567416) (lf 12953567416)) (lf 110016382146554406048989228) (lf 3178861)) (node (node (lf 1269903) (lf 1117002666804314164) (lf 1269903) (lf 1269903)) (node (lf 99740291179273090748661770) (lf 127553281785876) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 16712114405) (lf 927848738507571264)) (node (node (lf 1417261) (lf 8855365006862502707272) (lf 1417261) (lf 1417261)) (node (lf 135254360342726) (lf 115461874925636) (lf 135254360342726) (lf 135254360342726)) (lf 2023663) (lf 900799095949033488)))) (node (node (node (node (lf 1138821) (lf 783720896249823260) (lf 1138821) (lf 1138821)) (node (lf 1071961176664260750) (lf 1080981565829988436) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 778331) (lf 129757942218856) (lf 778331) (lf 778331)) (lf 3326217)) (node (node (lf 24740957921293) (lf 6863008542915004121128) (lf 24740957921293) (lf 24740957921293)) (node (lf 33539064487979) (lf 1062958370959122502) (lf 33539064487979) (lf 33539064487979)) (lf 108807751488355205353373736) (lf 3424585)) (node (node (lf 5838659603) (lf 9150548925446248644652) (lf 5838659603) (lf 5838659603)) (node (lf 1026930679425286276) (lf 115458116829196) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 16175194319) (lf 3416479)) (node (node (lf 30239724216359) (lf 927841584031563830) (lf 30239724216359) (lf 30239724216359)) (node (lf 13893197967) (lf 103365233573926) (lf 13893197967) (lf 13893197967)) (lf 66527500640313) (lf 131948912148547))) (node (node (node (lf 10000375941) (lf 105557411659804) (lf 10000375941) (lf 10000375941)) (node (lf 33538661834773) (lf 12818939916) (lf 33538661834773) (lf 33538661834773)) (node (lf 1990887) (lf 7453367414664683094076) (lf 1990887) (lf 1990887)) (lf 3375389)) (node (node (lf 1171471) (lf 900812290088566824) (lf 1171471) (lf 1171471)) (node (lf 35738222026781) (lf 1044912086343319560) (lf 35738222026781) (lf 35738222026781)) (lf 9150666052579048063144) (lf 3162451)) (node (node (lf 1507478) (lf 9150485876150976970798) (lf 1507478) (lf 1507478)) (node (lf 8486466157489772093634) (lf 7453367388276404027404) (lf 8486466157489772093634) (lf 8486466157489772093634)) (lf 16175194345) (lf 13086851100)) (node (node (lf 31338833174537) (lf 1116994970223018042) (lf 31338833174537) (lf 31338833174537)) (node (lf 63227757764691) (lf 134151828045866) (lf 63227757764691) (lf 63227757764691)) (lf 8255266907) (lf 79168327090192))) (node (node (node (lf 13356032135) (lf 109956263641116) (lf 13356032135) (lf 13356032135)) (node (lf 101717107957927) (lf 12819152934) (lf 101717107957927) (lf 101717107957927)) (node (lf 1908965) (lf 7453376426261984362564) (lf 1908965) (lf 1908965)) (lf 3359023)) (node (node (lf 9346855575561) (lf 819749693805723692) (lf 9346855575561) (lf 9346855575561)) (node (lf 516143) (lf 16375513096) (lf 516143) (lf 516143)) (lf 16040943787) (lf 3391835)) (node (node (lf 10477894764999764770828) (lf 105558217064500) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 12101532535098123534404) (lf 8707908114877520871436) (lf 12101532535098123534404) (lf 12101532535098123534404)) (lf 9224480056519836713138) (lf 107214061273134)) (node (node (lf 102816082665643) (lf 105559156752448) (lf 102816082665643) (lf 102816082665643)) (node (lf 64327135158293) (lf 129754720993336) (lf 64327135158293) (lf 64327135158293)) (lf 137455329968316) (lf 864770297587728400))) (node (node (node (lf 9597722763) (lf 131948912214044) (lf 9597722763) (lf 9597722763)) (node (lf 35737953542185) (lf 16376127604) (lf 35737953542185) (lf 35737953542185)) (node (lf 15638257831) (lf 1044943972181147718) (lf 15638257831) (lf 15638257831)) (lf 3473729)) (node (node (lf 14161207443) (lf 8855301941074556616748) (lf 14161207443) (lf 14161207443)) (node (lf 614467) (lf 1062977062656868360) (lf 614467) (lf 614467)) (lf 16175177963) (lf 3441009)) (node (node (lf 1564815) (lf 136347495530548) (lf 1564815) (lf 1564815)) (node (lf 113263322349706) (lf 846758099712180244) (lf 113263322349706) (lf 113263322349706)) (lf 8121147447) (lf 1080971125838446656)) (node (node (lf 59927477723149) (lf 1080973869248577608) (lf 59927477723149) (lf 59927477723149)) (node (lf 1108003719927611542) (lf 134153572876356) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 8658034801) (lf 9150485859658302554128)))) (node (node (node (node (lf 1204359) (lf 864785690750451740) (lf 1204359) (lf 1204359)) (node (lf 32439284441139) (lf 81370235961352) (lf 32439284441139) (lf 32439284441139)) (node (lf 876645) (lf 1062947375842787378) (lf 876645) (lf 876645)) (lf 3326221)) (node (node (lf 42334217805837) (lf 8855256902879259574312) (lf 42334217805837) (lf 42334217805837)) (node (lf 103916399648939) (lf 1062960569982378058) (lf 103916399648939) (lf 103916399648939)) (lf 136904835915977) (lf 3244363)) (node (node (lf 1237139) (lf 900815587817979950) (lf 1237139) (lf 1237139)) (node (lf 56630151028807) (lf 134149814779916) (lf 56630151028807) (lf 56630151028807)) (lf 16040911055) (lf 3473791)) (node (node (lf 88859811120682653817520134) (lf 1080963973643927606) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1071970524325265550) (lf 115459861659686) (lf 1071970524325265550) (lf 1071970524325265550)) (lf 113643749955258445145505848) (lf 963883583041880142))) (node (node (node (lf 13221666949) (lf 136347495333916) (lf 13221666949) (lf 13221666949)) (node (lf 64325524332597) (lf 945832893937762316) (lf 64325524332597) (lf 64325524332597)) (node (lf 1990851) (lf 8707746011679214305340) (lf 1990851) (lf 1990851)) (lf 3522845)) (node (node (lf 5301739535) (lf 92364614500392) (lf 5301739535) (lf 5301739535)) (node (lf 35738221977645) (lf 1062940778772611080) (lf 35738221977645) (lf 35738221977645)) (lf 9150666052578913616040) (lf 3473749)) (node (node (lf 3959660571) (lf 95663552102446) (lf 3959660571) (lf 3959660571)) (node (lf 8486466157489704943750) (lf 9002893890470824935436) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 7852679251) (lf 13086965788)) (node (node (lf 10920940896786378440712) (lf 7896107289032050409536) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 102158438020456222141603906) (lf 111062620389426) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (lf 2056379) (lf 1116971880478375952))) (node (node (node (lf 22541129293829) (lf 1080973869248479260) (lf 22541129293829) (lf 22541129293829)) (node (lf 135802102669479) (lf 12819300408) (lf 135802102669479) (lf 135802102669479)) (node (lf 16443547845) (lf 909834882774548548) (lf 16443547845) (lf 16443547845)) (lf 3162419)) (node (node (lf 1224996691971768328) (lf 94563637559340) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 1564847) (lf 107758045659144) (lf 1564847) (lf 1564847)) (lf 9224444023324234301610) (lf 3318163)) (node (node (lf 10478020867438799912972) (lf 1080969471201902644) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 13490512069) (lf 97866467393556) (lf 13490512069) (lf 13490512069)) (lf 66528305913909) (lf 13086916660)) (node (node (lf 129205167038635) (lf 109956800544840) (lf 129205167038635) (lf 129205167038635)) (node (lf 64327135043605) (lf 111063291478076) (lf 64327135043605) (lf 64327135043605)) (lf 1007735) (lf 1116971880478572560))) (node (node (node (lf 11476787339) (lf 774711499985092648) (lf 11476787339) (lf 11476787339)) (node (lf 11511056563710617616424) (lf 882808887433527356) (lf 11511056563710617616424) (lf 11511056563710617616424)) (node (lf 16577781927) (lf 1062960569982320714) (lf 16577781927) (lf 16577781927)) (lf 3178821)) (node (node (lf 1220629) (lf 8855337969871575646252) (lf 1220629) (lf 1220629)) (node (lf 1663171) (lf 666609716570521612) (lf 1663171) (lf 1663171)) (lf 132507057823917) (lf 3539313)) (node (node (lf 4362346513) (lf 131948912214068) (lf 4362346513) (lf 4362346513)) (node (lf 42336231399437) (lf 882786896731209748) (lf 42336231399437) (lf 42336231399437)) (lf 16712130775) (lf 963880284506996808)) (node (node (lf 15906218155) (lf 1117002666804461640) (lf 15906218155) (lf 15906218155)) (node (lf 66526426865737) (lf 134153707094086) (lf 66526426865737) (lf 66526426865737)) (lf 3187075) (lf 1116971880478769168))))) (node (node (node (node (node (lf 90117) (lf 819747494782369820) (lf 90117) (lf 90117)) (node (lf 1433647) (lf 117653516222540) (lf 1433647) (lf 1433647)) (node (lf 1549304248486510664) (lf 14093582418) (lf 1549304248486510664) (lf 1549304248486510664)) (lf 3318163)) (node (node (lf 7453250302387237781643) (lf 9150368779262130241576) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 16711622839) (lf 909834883244310596) (lf 16711622839) (lf 16711622839)) (node (lf 66528037642313) (lf 9003074085033454960744) (lf 66528037642313) (lf 66528037642313)) (lf 3342661)) (node (node (lf 10182981059645553156114) (lf 1080958476085723180) (lf 10182981059645553156114) (lf 10182981059645553156114)) (node (lf 97926681115943860034904130) (lf 93467883945996) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (lf 7584211051) (lf 3424633)) (node (node (lf 15369347241) (lf 864791189114060854) (lf 15369347241) (lf 15369347241)) (node (lf 1495254455082844172) (lf 945837291514511380) (lf 1495254455082844172) (lf 1495254455082844172)) (lf 16577781943) (lf 113262784528460))) (node (node (node (lf 1089541) (lf 963864884028997660) (lf 1089541) (lf 1089541)) (node (lf 102266796662930) (lf 111057050353672) (lf 102266796662930) (lf 102266796662930)) (node (lf 942187) (lf 9002893914660080746552) (lf 942187) (lf 942187)) (lf 3490065)) (node (node (lf 81000834017453136398098436) (lf 864783492532666408) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 9224227824150620029098) (lf 129749620613208) (lf 9224227824150620029098) (lf 9224227824150620029098)) (lf 136904835899593) (lf 3457357)) (node (node (lf 12282159239) (lf 7379562416274619760686) (lf 12282159239) (lf 12282159239)) (node (lf 98531217785703672605851654) (lf 7453331359479384997900) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 13577380161132323242088) (lf 878307490117713936)) (node (node (lf 127005875364007) (lf 900822185156345914) (lf 127005875364007) (lf 127005875364007)) (node (lf 1695889) (lf 8707755006783841157158) (lf 1695889) (lf 1695889)) (lf 136905708437736) (lf 136352529055828))) (node (node (node (lf 2617319431) (lf 102259682131996) (lf 2617319431) (lf 2617319431)) (node (lf 11363716799950966136852) (lf 882786897200971796) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 7047258181) (lf 8560199080687033729084) (lf 7047258181) (lf 7047258181)) (lf 3162407)) (node (node (lf 13892722831) (lf 1080956277062533160) (lf 13892722831) (lf 13892722831)) (node (lf 12953559227) (lf 13153894408) (lf 12953559227) (lf 12953559227)) (lf 7315742763) (lf 3473751)) (node (node (lf 102264984453258) (lf 100061195714612) (lf 102264984453258) (lf 102264984453258)) (node (lf 57730333745223) (lf 8707773006888699510796) (lf 57730333745223) (lf 57730333745223)) (lf 16443662547) (lf 927848736896958504)) (node (node (lf 15637881001) (lf 105558754033728) (lf 15637881001) (lf 15637881001)) (node (lf 1089988771729391762) (lf 134152364916786) (lf 1089988771729391762) (lf 1089988771729391762)) (lf 16846332093) (lf 9150341744470226436112))) (node (node (node (lf 9740205152082650513412) (lf 6040420380) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 1515577) (lf 778328) (lf 1515577) (lf 1515577)) (node (lf 7986815079) (lf 9002956971651933814852) (lf 7986815079) (lf 7986815079)) (lf 3359035)) (node (node (lf 5570207763) (lf 9150404810258172526636) (lf 5570207763) (lf 5570207763)) (node (lf 11806492703664705568800) (lf 1062958370958917640) (lf 11806492703664705568800) (lf 11806492703664705568800)) (lf 62129722662957) (lf 3178857)) (node (node (lf 188431) (lf 963880277192015924) (lf 188431) (lf 188431)) (node (lf 50033081294923) (lf 111060607123476) (lf 50033081294923) (lf 50033081294923)) (lf 13724904574675183108148) (lf 105558217064483)) (node (node (lf 1053937981860438154) (lf 927851480038883400) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 103367511432038939215151126) (lf 134153036005436) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 2056439) (lf 864770298393133072)))) (node (node (node (node (lf 155659) (lf 92364614205468) (lf 155659) (lf 155659)) (node (lf 131403384971407) (lf 117653784674380) (lf 131403384971407) (lf 131403384971407)) (node (lf 12765570287405265141786) (lf 15570108504) (lf 12765570287405265141786) (lf 12765570287405265141786)) (lf 3227913)) (node (node (lf 42332338626571) (lf 92364077432872) (lf 42332338626571) (lf 42332338626571)) (node (lf 16711622825) (lf 1062957271447494724) (lf 16711622825) (lf 16711622825)) (lf 108807456308923179341512744) (lf 3260743)) (node (node (lf 10000416900) (lf 1080958476085788716) (lf 10000416900) (lf 10000416900)) (node (lf 97926681115943859833552900) (lf 107761535320076) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 7449731119) (lf 3539321)) (node (node (lf 15302197380) (lf 900819986669961270) (lf 15302197380) (lf 15302197380)) (node (lf 12322920488879339913230) (lf 93469628776486) (lf 12322920488879339913230) (lf 12322920488879339913230)) (lf 66528306077785) (lf 117660831105100))) (node (node (node (lf 1409392645) (lf 95662612267036) (lf 1409392645) (lf 1409392645)) (node (lf 1089973376620322962) (lf 129749620613128) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 1990885) (lf 1098979471933505592) (lf 1990885) (lf 1990885)) (lf 3293461)) (node (node (lf 94567664820362) (lf 8855301938875533361192) (lf 94567664820362) (lf 94567664820362)) (node (lf 1548349) (lf 828739301008310280) (lf 1548349) (lf 1548349)) (lf 132506789159081) (lf 3457359)) (node (node (lf 1228948) (lf 7600959373956556062766) (lf 1228948) (lf 1228948)) (node (lf 127008023060679) (lf 8707709956493916209164) (lf 127008023060679) (lf 127008023060679)) (lf 1657395039200706664) (lf 1116999919636250640)) (node (node (lf 1035927981128999046) (lf 102260219150394) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 131955221397648) (lf 11409227818) (lf 131955221397648) (lf 131955221397648)) (lf 136905574121656) (lf 131954482479194))) (node (node (node (lf 13355835527) (lf 105558753935388) (lf 13355835527) (lf 13355835527)) (node (lf 93696104730989123407855654) (lf 81370236518420) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 15906709733) (lf 9002956967253887303740) (lf 15906709733) (lf 15906709733)) (lf 3162411)) (node (node (lf 13892968591) (lf 1116985074618417192) (lf 13892968591) (lf 13892968591)) (node (lf 532543) (lf 720904) (lf 532543) (lf 532543)) (lf 15906726091) (lf 3277145)) (node (node (lf 33537319477261) (lf 102260219002932) (lf 33537319477261) (lf 33537319477261)) (node (lf 48933166948361) (lf 9002956940865608237068) (lf 48933166948361) (lf 48933166948361)) (lf 16846315731) (lf 107213927120940)) (node (node (lf 32438747488267) (lf 1116998268757835840) (lf 32438747488267) (lf 32438747488267)) (node (lf 48933972369429) (lf 115461069619256) (lf 48933972369429) (lf 48933972369429)) (lf 2007277) (lf 8855211853688846254096))) (node (node (node (lf 2885787659) (lf 113255738097692) (lf 2885787659) (lf 2885787659)) (node (lf 35737953558569) (lf 15838576703) (lf 35737953558569) (lf 35737953558569)) (node (lf 16040927463) (lf 8707908145663846449220) (lf 16040927463) (lf 16040927463)) (lf 3375425)) (node (node (lf 12013707411) (lf 7379562415175108132908) (lf 12013707411) (lf 12013707411)) (node (lf 1597507) (lf 127550328864776) (lf 1597507) (lf 1597507)) (lf 13429734148749316948012) (lf 3244397)) (node (node (lf 1564827) (lf 113254932774964) (lf 1564827) (lf 1564827)) (node (lf 99740291233316286277107722) (lf 129752305074196) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (lf 136355885498596) (lf 107215269298240)) (node (node (lf 33538124898317) (lf 9150512912042392404040) (lf 33538124898317) (lf 33538124898317)) (node (lf 118211594469526) (lf 13154058308) (lf 118211594469526) (lf 118211594469526)) (lf 2023615) (lf 7896107262643771342864)))) (node (node (node (node (lf 1204357) (lf 94561490010140) (lf 1204357) (lf 1204357)) (node (lf 1071961176664227982) (lf 131948912263252) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 778327) (lf 134155988795496) (lf 778327) (lf 778327)) (lf 3178765)) (node (node (lf 42333143965709) (lf 7084369471799921393704) (lf 42333143965709) (lf 42333143965709)) (node (lf 67624059232307) (lf 945866978798223434) (lf 67624059232307) (lf 67624059232307)) (lf 136905372803303) (lf 3457353)) (node (node (lf 3691175943) (lf 1080958476085837868) (lf 3691175943) (lf 3691175943)) (node (lf 125357547602052) (lf 9395961868) (lf 125357547602052) (lf 125357547602052)) (lf 16175194287) (lf 3359103)) (node (node (lf 30239724199943) (lf 100061195894838) (lf 30239724199943) (lf 30239724199943)) (node (lf 16040714439) (lf 107763280150566) (lf 16040714439) (lf 16040714439)) (lf 113643749955258445950943320) (lf 131954482479180))) (node (node (node (lf 1155205) (lf 109955995041820) (lf 1155205) (lf 1155205)) (node (lf 64325524299827) (lf 9396019212) (lf 64325524299827) (lf 64325524299827)) (node (lf 1892547) (lf 7748515319844572790844) (lf 1892547) (lf 1892547)) (lf 3391773)) (node (node (lf 1140973579) (lf 8855337967672552390696) (lf 1140973579) (lf 1140973579)) (node (lf 33539064504365) (lf 1062926485121237000) (lf 33539064504365) (lf 33539064504365)) (lf 8855486620552901755048) (lf 3195219)) (node (node (lf 1507476) (lf 95663149383726) (lf 1507476) (lf 1507476)) (node (lf 7896134315035445444742) (lf 7748515293456293724172) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 16175177961) (lf 113262784528412)) (node (node (lf 57728185999399) (lf 900825483691229248) (lf 57728185999399) (lf 57728185999399)) (node (lf 47834460741651) (lf 101167015591986) (lf 47834460741651) (lf 47834460741651)) (lf 8255135803) (lf 900799095143366672))) (node (node (node (lf 891803995751956615) (lf 109956800512028) (lf 891803995751956615) (lf 891803995751956615)) (node (lf 101717107957911) (lf 1044926379995160614) (lf 101717107957911) (lf 101717107957911)) (node (lf 16443613413) (lf 891820484265033796) (lf 16443613413) (lf 16443613413)) (lf 3457327)) (node (node (lf 1224988445433233416) (lf 837764092583641132) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 1581247) (lf 101160975794184) (lf 1581247) (lf 1581247)) (lf 16846250187) (lf 3473755)) (node (node (lf 10478020867438799962132) (lf 927847081589604404) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 12101460469257547055112) (lf 9003074034455920082956) (lf 12101460469257547055112) (lf 12101460469257547055112)) (lf 2007157) (lf 107215269134388)) (node (node (lf 96218878664843) (lf 1080969471202066496) (lf 96218878664843) (lf 96218878664843)) (node (lf 64327403610181) (lf 134152767569976) (lf 64327403610181) (lf 64327403610181)) (lf 1056891) (lf 900799095143563280))) (node (node (node (lf 10403029131) (lf 136347495596060) (lf 10403029131) (lf 10403029131)) (node (lf 66524816023605) (lf 16375513183) (lf 66524816023605) (lf 66524816023605)) (node (lf 16040911047) (lf 1062958370959065158) (lf 16040911047) (lf 16040911047)) (lf 3506497)) (node (node (lf 12013756563) (lf 9150449846254446313516) (lf 12013756563) (lf 12013756563)) (node (lf 680003) (lf 81373255860236) (lf 680003) (lf 680003)) (lf 132507057873069) (lf 3457393)) (node (node (lf 104463940632718) (lf 113255335444532) (lf 104463940632718) (lf 104463940632718)) (node (lf 1053955576127045770) (lf 9002857866071852417044) (lf 1053955576127045770) (lf 1053955576127045770)) (lf 7986667575) (lf 109964249628744)) (node (node (lf 1351139265865949196) (lf 1117002666804412488) (lf 1351139265865949196) (lf 1351139265865949196)) (node (lf 48934106603593) (lf 13288276038) (lf 48934106603593) (lf 48934106603593)) (lf 8658034753) (lf 927820693310636048)))) (node (node (node (node (lf 1204363) (lf 900814488306286620) (lf 1204363) (lf 1204363)) (node (lf 30240126951443) (lf 1564680) (lf 30240126951443) (lf 30240126951443)) (node (lf 942181) (lf 7305793459875714990136) (lf 942181) (lf 942181)) (lf 3375377)) (node (node (lf 80999653353768227677749252) (lf 9150404808059149271080) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 138001394393267) (lf 115461539430482) (lf 138001394393267) (lf 138001394393267)) (lf 136904835915945) (lf 3260747)) (node (node (lf 1237127) (lf 95663149187118) (lf 1237127) (lf 1237127)) (node (lf 43435608825863) (lf 8707664920497642422284) (lf 43435608825863) (lf 43435608825863)) (lf 16040911023) (lf 107215269134371)) (node (node (lf 88859811120685952352403462) (lf 1116992771199762486) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1695945) (lf 11140792358) (lf 1695945) (lf 1695945)) (lf 136905775554793) (lf 1080977173353726030))) (node (node (node (lf 1613957) (lf 100060658843676) (lf 1613957) (lf 1613957)) (node (lf 64325255864341) (lf 76972190007308) (lf 64325255864341) (lf 64325255864341)) (node (lf 1089999768121016514) (lf 9002893916859104002108) (lf 1089999768121016514) (lf 1089999768121016514)) (lf 3359007)) (node (node (lf 5301985295) (lf 1080956277062467624) (lf 5301985295) (lf 5301985295)) (node (lf 35738221977629) (lf 11408850952) (lf 35738221977629) (lf 35738221977629)) (lf 1925227) (lf 3539285)) (node (node (lf 6107144219) (lf 1080959575597416494) (lf 6107144219) (lf 6107144219)) (node (lf 1646665) (lf 7453376395475658784780) (lf 1646665) (lf 1646665)) (lf 7852679219) (lf 131954482479132)) (node (node (lf 1333122668064743432) (lf 900825484630753344) (lf 1333122668064743432) (lf 1333122668064743432)) (node (lf 102157552558725185994768402) (lf 115460666966066) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (lf 16846315707) (lf 6346436645261274316816))) (node (node (node (lf 40133315338245) (lf 1117002666804314140) (lf 40133315338245) (lf 40133315338245)) (node (lf 9076653869361651925158) (lf 12819333180) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 2007269) (lf 8707773037675025088580) (lf 2007269) (lf 2007269)) (lf 3309875)) (node (node (lf 9731956877) (lf 1080958476085526572) (lf 9731956877) (lf 9731956877)) (node (lf 1581121) (lf 1062957271447273480) (lf 1581121) (lf 1581121)) (lf 1941613) (lf 3514795)) (node (node (lf 270363) (lf 1116998268757737524) (lf 270363) (lf 270363)) (node (lf 15638012103) (lf 101165002326036) (lf 15638012103) (lf 15638012103)) (lf 13724918087124272316500) (lf 117660831105076)) (node (node (lf 102816082649227) (lf 963880277192048712) (lf 102816082649227) (lf 102816082649227)) (node (lf 12544308436063486623764) (lf 115461338054716) (lf 12544308436063486623764) (lf 12544308436063486623764)) (lf 1007727) (lf 7379517363785671557136))) (node (node (node (lf 13624270987) (lf 8855211866882985787432) (lf 13624270987) (lf 13624270987)) (node (lf 106115288719529) (lf 909830485197799484) (lf 106115288719529) (lf 106115288719529)) (node (lf 15503777959) (lf 8707908148962381332554) (lf 15503777959) (lf 15503777959)) (lf 3195205)) (node (node (lf 29139004465171) (lf 9150485875051465343020) (lf 29139004465171) (lf 29139004465171)) (node (lf 1728707) (lf 8707529812508821061644) (lf 1728707) (lf 1728707)) (lf 16175177901) (lf 3178869)) (node (node (lf 319523) (lf 136347495596084) (lf 319523) (lf 319523)) (node (lf 59928551710733) (lf 8707745989688981749780) (lf 59928551710733) (lf 59928551710733)) (lf 16712130743) (lf 109964249743432)) (node (node (lf 12684992653) (lf 9150666034429723279432) (lf 12684992653) (lf 12684992653)) (node (lf 12691900403601495457864) (lf 13556711498) (lf 12691900403601495457864) (lf 12691900403601495457864)) (lf 3195139) (lf 927820694115958800))))) (node (node (node (node (node (lf 155653) (lf 864783491727163420) (lf 155653) (lf 155653)) (node (lf 11142328850567594852366) (lf 6040485964) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 1549304248486494280) (lf 127557442535506) (lf 1549304248486494280) (lf 1549304248486494280)) (lf 3326211)) (node (node (lf 1155085) (lf 819747494782468136) (lf 1155085) (lf 1155085)) (node (lf 12953526441) (lf 945863680263340100) (lf 12953526441) (lf 12953526441)) (lf 66528037642281) (lf 3162439)) (node (node (lf 10182981059645083369476) (lf 1116987273641558060) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 97926090784102505085681668) (lf 97865930522636) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 7584211047) (lf 3449251)) (node (node (lf 11544100996) (lf 864791189650931766) (lf 11544100996) (lf 11544100996)) (node (lf 1695823) (lf 8707809040083765051412) (lf 1695823) (lf 1695823)) (lf 16577650871) (lf 5637767203))) (node (node (node (lf 872488965) (lf 94564040146972) (lf 872488965) (lf 872488965)) (node (lf 133053390700723) (lf 115455096930312) (lf 133053390700723) (lf 133053390700723)) (node (lf 106994141370981130044981282) (lf 8560181064089500958776) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3522833)) (node (node (lf 95117487743115) (lf 7600923341861002149928) (lf 95117487743115) (lf 95117487743115)) (node (lf 9224227824150620029082) (lf 1062977062656868447) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 136904835899561) (lf 3359055)) (node (node (lf 14429642887) (lf 864786791067549742) (lf 14429642887) (lf 14429642887)) (node (lf 98531217821732469624815622) (lf 7748479264659274694668) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 1657386792662171752) (lf 107212048007184)) (node (node (lf 819750800968704134) (lf 900822185693216826) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 1974473) (lf 8707908129171172032550) (lf 1974473) (lf 1974473)) (lf 1121531563521933496) (lf 117660831137878))) (node (node (node (lf 4764803079) (lf 102260219002908) (lf 4764803079) (lf 4764803079)) (node (lf 1499191) (lf 891794096455729172) (lf 1499191) (lf 1499191)) (node (lf 7852630117) (lf 8707773033276978577468) (lf 7852630117) (lf 7852630117)) (lf 3309863)) (node (node (lf 11745222795) (lf 1116985074618368040) (lf 11745222795) (lf 11745222795)) (node (lf 12685107373) (lf 13288128520) (lf 12685107373) (lf 12685107373)) (lf 7181262891) (lf 3490135)) (node (node (lf 15944730714125) (lf 864793387331960884) (lf 15944730714125) (lf 15944730714125)) (node (lf 48933166964745) (lf 9002920912068589207564) (lf 48933166964745) (lf 48933166964745)) (lf 16443662515) (lf 1080971124227833896)) (node (node (lf 127555698237606) (lf 963875879145537600) (lf 127555698237606) (lf 127555698237606)) (node (lf 133055068520594) (lf 103366441533496) (lf 133055068520594) (lf 133055068520594)) (lf 2056429) (lf 774698304234946576))) (node (node (node (lf 9740205152083120300038) (lf 131948912148508) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 35737953558581) (lf 15570108479) (lf 35737953558581) (lf 35737953558581)) (node (lf 7047274567) (lf 1044942872669519940) (lf 7047274567) (lf 7047274567)) (lf 3391803)) (node (node (lf 5570453523) (lf 7084387488397454164012) (lf 5570453523) (lf 5570453523)) (node (lf 106115624304824) (lf 1062960569982205960) (lf 106115624304824) (lf 106115624304824)) (lf 62129722466349) (lf 3211625)) (node (node (lf 86441664369572614215221262) (lf 109957203165236) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 99740291233317385855918146) (lf 115458653700116) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (lf 13724918087123332661300) (lf 105558217089088)) (node (node (lf 1053944578930204810) (lf 7896134315027861192776) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 103367511432038939215052822) (lf 108864805060676) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 2056431) (lf 864770298930003984)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1080956277062172700) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 855780147877691534) (lf 1117024657037197388) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 12765696389844703002650) (lf 15838576728) (lf 12765696389844703002650) (lf 12765696389844703002650)) (lf 3260681)) (node (node (lf 42333143932939) (lf 1080956277062271016) (lf 42333143932939) (lf 42333143932939)) (node (lf 1116998273120780456) (lf 108858027212870) (lf 1116998273120780456) (lf 1116998273120780456)) (lf 108807751456828358694338600) (lf 3342663)) (node (node (lf 1237015) (lf 1116987273641623596) (lf 1237015) (lf 1237015)) (node (lf 125357748953282) (lf 108861046964236) (lf 125357748953282) (lf 125357748953282)) (lf 16175194347) (lf 3187075)) (node (node (lf 15302230148) (lf 8855337975369133785142) (lf 15302230148) (lf 15302230148)) (node (lf 13893198023) (lf 97867675353126) (lf 13893198023) (lf 13893198023)) (lf 66528306077753) (lf 13086965836))) (node (node (node (lf 4630618117) (lf 95663149137948) (lf 4630618117) (lf 4630618117)) (node (lf 33538930286643) (lf 666609717040283660) (lf 33538930286643) (lf 33538930286643)) (node (lf 1876163) (lf 8707908139066776682552) (lf 1876163) (lf 1876163)) (lf 3326229)) (node (node (lf 94567463469188) (lf 9150449844055423057960) (lf 94567463469188) (lf 94567463469188)) (node (lf 35738222026805) (lf 882782497342062600) (lf 35738222026805) (lf 35738222026805)) (lf 136904835670185) (lf 3490127)) (node (node (lf 12349259924) (lf 900815588623450158) (lf 12349259924) (lf 12349259924)) (node (lf 118210990497927) (lf 9002857861673805905932) (lf 118210990497927) (lf 118210990497927)) (lf 132507192107241) (lf 107215269134364)) (node (node (lf 1035927981531652230) (lf 102260621803578) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 1728595) (lf 127554758180906) (lf 1728595) (lf 1728595)) (lf 2056315) (lf 756683904920027152))) (node (node (node (lf 11208417415) (lf 963875879145439260) (lf 11208417415) (lf 11208417415)) (node (lf 93696104730989123407855638) (lf 1044916484390510612) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 16443580645) (lf 1098981670956761148) (lf 16443580645) (lf 16443580645)) (lf 3309867)) (node (node (lf 7600842263877932630150) (lf 9150666016837537234984) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 516155) (lf 15570108424) (lf 516155) (lf 516155)) (lf 15906726059) (lf 3342681)) (node (node (lf 33537050976269) (lf 1116994970222805044) (lf 33537050976269) (lf 33537050976269)) (node (lf 57729259970569) (lf 1062926485121859596) (lf 57729259970569) (lf 57729259970569)) (lf 16846315699) (lf 107213927170092)) (node (node (lf 90068884478223274941366282) (lf 927847081992372288) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 64327135158341) (lf 12348751928) (lf 64327135158341) (lf 64327135158341)) (lf 2007229) (lf 9150359758868735950864))) (node (node (node (lf 5033271307) (lf 117653516222492) (lf 5033271307) (lf 5033271307)) (node (lf 66524816023607) (lf 15839256684) (lf 66524816023607) (lf 66524816023607)) (node (lf 16577798375) (lf 9003074065242245660740) (lf 16577798375) (lf 16577798375)) (lf 3408193)) (node (node (lf 14161191059) (lf 864785691555921964) (lf 14161191059) (lf 14161191059)) (node (lf 565315) (lf 129749620555784) (lf 565315) (lf 565315)) (lf 13429720636300764741676) (lf 3285391)) (node (node (lf 1237135) (lf 5637767220) (lf 1237135) (lf 1237135)) (node (lf 99740291233317385788735498) (lf 134150351650836) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 2023543) (lf 963877535526600768)) (node (node (lf 59927477723179) (lf 963880277192114248) (lf 59927477723179) (lf 59927477723179)) (node (lf 135254360342678) (lf 127556503011396) (lf 135254360342678) (lf 135254360342678)) (lf 1958079) (lf 900799096351686672)))) (node (node (node (node (lf 1597573) (lf 819749693805658140) (lf 1597573) (lf 1597573)) (node (lf 8781505959233624260750) (lf 1117024657037197396) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 778319) (lf 134156257230956) (lf 778319) (lf 778319)) (lf 3244301)) (node (node (lf 42334217707533) (lf 7379517376979811090472) (lf 42334217707533) (lf 42334217707533)) (node (lf 94902964506261946789871642) (lf 111057050468426) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (lf 132506789404873) (lf 3539273)) (node (node (lf 5838921751) (lf 9150666019036560490540) (lf 5838921751) (lf 5838921751)) (node (lf 1630279) (lf 127552744914956) (lf 1630279) (lf 1630279)) (lf 16040943823) (lf 3383707)) (node (node (lf 56628540203047) (lf 1080963973643862070) (lf 56628540203047) (lf 56628540203047)) (node (lf 13893165199) (lf 108862791794726) (lf 13893165199) (lf 13893165199)) (lf 113643749955258445950943288) (lf 136352529055820))) (node (node (node (lf 13221601413) (lf 5100699676) (lf 13221601413) (lf 13221601413)) (node (lf 64324987412501) (lf 882782499154460684) (lf 64324987412501) (lf 64324987412501)) (node (lf 1990891) (lf 882808886963765308) (lf 1990891) (lf 1990891)) (lf 3473693)) (node (node (lf 1140973575) (lf 9150485872852442087464) (lf 1140973575) (lf 1140973575)) (node (lf 33539064504349) (lf 9932275720) (lf 33539064504349) (lf 33539064504349)) (lf 9150634525732254580904) (lf 3277139)) (node (node (lf 1269787) (lf 927837186387722286) (lf 1269787) (lf 1269787)) (node (lf 8486430125394151096454) (lf 882782498684698636) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 132507124990184) (lf 13086916636)) (node (node (lf 57727112241161) (lf 7600959383852160712768) (lf 57727112241161) (lf 57727112241161)) (node (lf 63228026200147) (lf 103366038880306) (lf 63228026200147) (lf 63228026200147)) (lf 2056435) (lf 79169937702928))) (node (node (node (lf 22541129293831) (lf 963880277192015900) (lf 22541129293831) (lf 22541129293831)) (node (lf 135802102669491) (lf 909820589593149482) (lf 135802102669491) (lf 135802102669491)) (node (lf 15906676933) (lf 8707755023276515573828) (lf 15906676933) (lf 15906676933)) (lf 3506479)) (node (node (lf 1224996691971784716) (lf 864785690750517292) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 1564859) (lf 909834881834975240) (lf 1564859) (lf 1564859)) (lf 16846250155) (lf 3490139)) (node (node (lf 10478020867438799962124) (lf 105558753935412) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 12101532535098123534344) (lf 91269397528596) (lf 12101532535098123534344) (lf 12101532535098123534344)) (lf 66528306159701) (lf 109964249595956)) (node (node (lf 129204361732267) (lf 1116998268757901376) (lf 129204361732267) (lf 129204361732267)) (node (lf 48933972254741) (lf 107764756545596) (lf 48933972254741) (lf 48933972254741)) (lf 1056887) (lf 79169937899536))) (node (node (node (lf 11476770955) (lf 117653784674332) (lf 11476770955) (lf 11476770955)) (node (lf 66524279119913) (lf 882806688410271800) (lf 66524279119913) (lf 66524279119913)) (node (lf 16040911015) (lf 8707809069770579001418) (lf 16040911015) (lf 16040911015)) (lf 3522881)) (node (node (lf 14161240211) (lf 900814488574951468) (lf 14161240211) (lf 14161240211)) (node (lf 1614019) (lf 7231790286609372577804) (lf 1614019) (lf 1614019)) (lf 15906726061) (lf 3482023)) (node (node (lf 2214830097) (lf 1117005965339246644) (lf 2214830097) (lf 2214830097)) (node (lf 128656485138570) (lf 7453367392674450538516) (lf 128656485138570) (lf 128656485138570)) (lf 16712130803) (lf 927851487487967304)) (node (node (lf 12684992683) (lf 8855401035659521736776) (lf 12684992683) (lf 12684992683)) (node (lf 66526426882133) (lf 127556637229126) (lf 66526426882133) (lf 66526426882133)) (lf 8657969217) (lf 79170474967056)))) (node (node (node (node (lf 1597579) (lf 94563100622876) (lf 1597579) (lf 1597579)) (node (lf 92487031301390908245950482) (lf 778248) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 827427) (lf 7748515317645549535288) (lf 827427) (lf 827427)) (lf 3408145)) (node (node (lf 81000834017446539126980612) (lf 7379535391378320605224) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 103916399583387) (lf 115455096979538) (lf 103916399583387) (lf 103916399583387)) (lf 136905372803301) (lf 3293515)) (node (node (lf 1499287) (lf 1116988373152989230) (lf 1499287) (lf 1499287)) (node (lf 47834057990151) (lf 8560117989505461846028) (lf 47834057990151) (lf 47834057990151)) (lf 16040714415) (lf 109964249595939)) (node (node (lf 100617059377319) (lf 7379562422871689527354) (lf 100617059377319) (lf 100617059377319)) (node (lf 16174932169) (lf 127554489745446) (lf 16174932169) (lf 16174932169)) (lf 136905775554745) (lf 117660831105108))) (node (node (node (lf 1105927) (lf 100061195714588) (lf 1105927) (lf 1105927)) (node (lf 64325524299797) (lf 1044912086343999500) (lf 64325524299797) (lf 64325524299797)) (node (lf 1876069) (lf 7453376421863937851452) (lf 1876069) (lf 1876069)) (lf 3473695)) (node (node (lf 9731956875) (lf 1116985074618302504) (lf 9731956875) (lf 9731956875)) (node (lf 35738221912093) (lf 11945787400) (lf 35738221912093) (lf 35738221912093)) (lf 7449976939) (lf 3359063)) (node (node (lf 6107389979) (lf 1116988373153251374) (lf 6107389979) (lf 6107389979)) (node (lf 48933166964805) (lf 8707754992490189996044) (lf 48933166964805) (lf 48933166964805)) (lf 7718199347) (lf 136352529055772)) (node (node (lf 12416524455) (lf 8855337980866691924032) (lf 12416524455) (lf 12416524455)) (node (lf 102158438002440724053245970) (lf 11946098738) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (lf 16846250171) (lf 7084306408210998558736))) (node (node (node (lf 40134926016521) (lf 113254932774940) (lf 40134926016521) (lf 40134926016521)) (node (lf 9076653869361651925142) (lf 13154902084) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1876165) (lf 9002920942854914785348) (lf 1876165) (lf 1876165)) (lf 3424565)) (node (node (lf 9731948684) (lf 1116987273641361452) (lf 9731948684) (lf 9731948684)) (node (lf 11806208975238779568160) (lf 1098986069003108360) (lf 11806208975238779568160) (lf 11806208975238779568160)) (lf 62129722712141) (lf 3162467)) (node (node (lf 270359) (lf 109956263641140) (lf 270359) (lf 270359)) (node (lf 15638012101) (lf 103364025614356) (lf 15638012101) (lf 15638012101)) (lf 13724918087124272316468) (lf 136352529055796)) (node (node (lf 129205167055019) (lf 109957203198024) (lf 129205167055019) (lf 129205167055019)) (node (lf 1761367) (lf 12617187388) (lf 1761367) (lf 1761367)) (lf 974959) (lf 819734302119346192))) (node (node (node (lf 11476885643) (lf 9150359772062875484200) (lf 11476885643) (lf 11476885643)) (node (lf 12953526455) (lf 103360469073980) (lf 12953526455) (lf 12953526455)) (node (lf 1908841) (lf 9003074068540780544074) (lf 1908841) (lf 1908841)) (lf 3227973)) (node (node (lf 29139004465157) (lf 927836086473424940) (lf 29139004465157) (lf 29139004465157)) (node (lf 1613893) (lf 91268860657676) (lf 1613893) (lf 1613893)) (lf 15906676909) (lf 3277173)) (node (node (lf 352291) (lf 136347495645236) (lf 352291) (lf 352291)) (node (lf 59928551661581) (lf 9002893894868871446548) (lf 59928551661581) (lf 59928551661581)) (lf 16577880279) (lf 1117002671837872200)) (node (node (lf 15906349229) (lf 113255335444556) (lf 15906349229) (lf 15906349229)) (node (lf 1549287205854937160) (lf 127556905664586) (lf 1549287205854937160) (lf 1549287205854937160)) (lf 3219847) (lf 1080943082922999824))))) (node (node (node (node (node (lf 90119) (lf 900812289282998300) (lf 90119) (lf 90119)) (node (lf 11142328850567594819598) (lf 131948912214092) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 67626072694859) (lf 129756465823826) (lf 67626072694859) (lf 67626072694859)) (lf 3178761)) (node (node (lf 15944059559947) (lf 864783491727261736) (lf 15944059559947) (lf 15944059559947)) (node (lf 136902151184553) (lf 107758515585092) (lf 136902151184553) (lf 136902151184553)) (lf 62129453998121) (lf 3211591)) (node (node (lf 83418980840616371454885892) (lf 8855364991469339918380) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 97926681079912863791333380) (lf 101164465455116) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 7584211023) (lf 3473785)) (node (node (lf 15302230184) (lf 9150449851752004452406) (lf 15302230184) (lf 15302230184)) (node (lf 12322848423038629232654) (lf 9002956945263654748180) (lf 12322848423038629232654) (lf 12322848423038629232654)) (lf 9150697582724241866934) (lf 5637767235))) (node (node (node (lf 1409359877) (lf 1080958476085461020) (lf 1409359877) (lf 1409359877)) (node (lf 133053122240658) (lf 6376062984) (lf 133053122240658) (lf 133053122240658)) (node (lf 1892581) (lf 945857082723811384) (lf 1892581) (lf 1892581)) (lf 3178773)) (node (node (lf 95117487743109) (lf 864783493069537320) (lf 95117487743109) (lf 95117487743109)) (node (lf 9224227824150619963546) (lf 747674506507681800) (lf 9224227824150619963546) (lf 9224227824150619963546)) (lf 136905372803273) (lf 3408207)) (node (node (lf 14429905047) (lf 864786791604420654) (lf 14429905047) (lf 14429905047)) (node (lf 98531217821735768159698950) (lf 846753701665669132) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 1657395039200723052) (lf 107212048072720)) (node (node (lf 1035927981531660455) (lf 8855337977568157040698) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 1646737) (lf 103365502009386) (lf 1646737) (lf 1646737)) (lf 136905708437688) (lf 1080981571400237142))) (node (node (node (lf 4765048839) (lf 900825483422728220) (lf 4765048839) (lf 4765048839)) (node (lf 31339772796967) (lf 909808494965243924) (lf 31339772796967) (lf 31339772796967)) (node (lf 7315693637) (lf 9002920938456868274236) (lf 7315693637) (lf 7315693637)) (lf 3424553)) (node (node (lf 11745222791) (lf 8855401018067335692328) (lf 11745222791) (lf 11745222791)) (node (lf 12953559213) (lf 13556596744) (lf 12953559213) (lf 12953559213)) (lf 16040960235) (lf 3178841)) (node (node (lf 33537051025429) (lf 900822184887795764) (lf 33537051025429) (lf 33537051025429)) (node (lf 57729259986953) (lf 945832893468000268) (lf 57729259986953) (lf 57729259986953)) (lf 16577880275) (lf 107213927055404)) (node (node (lf 1400875) (lf 105559156686912) (lf 1400875) (lf 1400875)) (node (lf 48933972369477) (lf 107764488110136) (lf 48933972369477) (lf 48933972369477)) (lf 16846266557) (lf 7379472327789397770256))) (node (node (node (lf 9740205152083120300036) (lf 136347495530524) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 31339772813353) (lf 15570821224) (lf 31339772813353) (lf 31339772813353)) (node (lf 7047274535) (lf 1062957271447437380) (lf 7047274535) (lf 7047274535)) (lf 3506491)) (node (node (lf 10134659219) (lf 7379535393577343860780) (lf 10134659219) (lf 10134659219)) (node (lf 12953567420) (lf 115454627168264) (lf 12953567420) (lf 12953567420)) (lf 13429734148749317144620) (lf 3309929)) (node (node (lf 1269911) (lf 1080973869248479284) (lf 1269911) (lf 1269911)) (node (lf 99739700883462732043010058) (lf 9932832788) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 16712114419) (lf 107215269232704)) (node (node (lf 1053944579064422538) (lf 927851480441536584) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 135804116066455) (lf 111063828348996) (lf 135804116066455) (lf 135804116066455)) (lf 2056383) (lf 900799095412162576)))) (node (node (node (node (lf 1106053) (lf 1116985074618007580) (lf 1106053) (lf 1106053)) (node (lf 1071961176664260774) (lf 1080977167783460942) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 12765696389844702937114) (lf 16375513176) (lf 12765696389844702937114) (lf 12765696389844702937114)) (lf 3293449)) (node (node (lf 15944059559941) (lf 1116985074618105896) (lf 15944059559941) (lf 15944059559941)) (node (lf 1531963) (lf 1044943972181205062) (lf 1531963) (lf 1531963)) (lf 108807751488355205487591464) (lf 3375433)) (node (node (lf 3691175955) (lf 8855401020266358947884) (lf 3691175955) (lf 3691175955)) (node (lf 109964384813188) (lf 111060070252556) (lf 109964384813188) (lf 109964384813188)) (lf 16175194343) (lf 3219847)) (node (node (lf 1368103) (lf 9150485880549023481910) (lf 1368103) (lf 1368103)) (node (lf 16040714443) (lf 101166210285606) (lf 16040714443) (lf 16040714443)) (lf 66528305946681) (lf 131948912148515))) (node (node (node (lf 4630683653) (lf 102258474123292) (lf 4630683653) (lf 4630683653)) (node (lf 64325255864371) (lf 765688908842614796) (lf 64325255864371) (lf 64325255864371)) (node (lf 1925351) (lf 7305793462074738245692) (lf 1925351) (lf 1925351)) (lf 3326231)) (node (node (lf 94567664820356) (lf 900812289551695912) (lf 94567664820356) (lf 94567664820356)) (node (lf 35738222026797) (lf 909804095508938760) (lf 35738222026797) (lf 35738222026797)) (lf 9150666052579048063176) (lf 3539279)) (node (node (lf 12349259924) (lf 8855337970971087274030) (lf 12349259924) (lf 12349259924)) (node (lf 118211393151111) (lf 7305793435686459179020) (lf 118211393151111) (lf 118211393151111)) (lf 16175194349) (lf 109964249595932)) (node (node (lf 1384489) (lf 1080966172667183162) (lf 1384489) (lf 1384489)) (node (lf 50033618231379) (lf 129753781469226) (lf 50033618231379) (lf 50033618231379)) (lf 8255332443) (lf 774698303697944592))) (node (node (node (lf 13355901063) (lf 105559156588572) (lf 13355901063) (lf 13355901063)) (node (lf 93696104730989123407757334) (lf 1062930883168428052) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 15638241477) (lf 9003074060844199149628) (lf 15638241477) (lf 15638241477)) (lf 3457325)) (node (node (lf 1187857) (lf 783720898799976492) (lf 1187857) (lf 1187857)) (node (lf 516151) (lf 15838576648) (lf 516151) (lf 516151)) (lf 16040943819) (lf 3359067)) (node (node (lf 85835946946058649289785356) (lf 900825483422728244) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 57730333745161) (lf 1098955282677694476) (lf 57730333745161) (lf 57730333745161)) (lf 16309182643) (lf 878307492130979886)) (node (node (lf 90068884532266470469812234) (lf 963875879145603136) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 46734814781461) (lf 127555697705016) (lf 46734814781461) (lf 46734814781461)) (lf 1941693) (lf 783705505637187600))) (node (node (node (lf 5033517067) (lf 6040485916) (lf 5033517067) (lf 5033517067)) (node (lf 66524279136297) (lf 15838576735) (lf 66524279136297) (lf 66524279136297)) (node (lf 15638257863) (lf 8707773038774536716358) (lf 15638257863) (lf 15638257863)) (lf 3440961)) (node (node (lf 12013723795) (lf 864785692092792876) (lf 12013723795) (lf 12013723795)) (node (lf 581699) (lf 134148203937800) (lf 581699) (lf 581699)) (lf 13429734148748914294828) (lf 3375473)) (node (node (lf 1564823) (lf 131948912148532) (lf 1564823) (lf 1564823)) (node (lf 128656686538946) (lf 7231970434992514236436) (lf 128656686538946) (lf 128656686538946)) (lf 8121147479) (lf 107215269347392)) (node (node (lf 59926403964941) (lf 109957203263560) (lf 59926403964941) (lf 59926403964941)) (node (lf 135254360244374) (lf 129755526299716) (lf 135254360244374) (lf 135254360244374)) (lf 137455464202430) (lf 8855337954478412857360)))) (node (node (node (node (lf 1138823) (lf 837764092583575580) (lf 1138823) (lf 1138823)) (node (lf 1466419) (lf 76972189384712) (lf 1466419) (lf 1466419)) (node (lf 843877) (lf 9002839868166017318962) (lf 843877) (lf 843877)) (lf 3260685)) (node (node (lf 42333143932933) (lf 819747496258879528) (lf 42333143932933) (lf 42333143932933)) (node (lf 94905178124558541550665754) (lf 1044946171204460618) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 132506789404841) (lf 3162443)) (node (node (lf 10256777044238822162438) (lf 864786790262145070) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 47834058006599) (lf 129751768203276) (lf 47834058006599) (lf 47834058006599)) (lf 16040943791) (lf 3408255)) (node (node (lf 88859811084653856798556166) (lf 1116992771199696950) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 16040714383) (lf 111061815083046) (lf 16040714383) (lf 16040714383)) (lf 113643749955258445950812216) (lf 113262784577614))) (node (node (node (lf 1220741) (lf 5637570588) (lf 1220741) (lf 1220741)) (node (lf 33538930286613) (lf 909804096918732812) (lf 33538930286613) (lf 33538930286613)) (node (lf 1925315) (lf 8560172059089269456956) (lf 1925315) (lf 1925315)) (lf 3490077)) (node (node (lf 3154255887) (lf 927833887450169384) (lf 3154255887) (lf 3154255887)) (node (lf 33539064438813) (lf 11140382728) (lf 33539064438813) (lf 33539064438813)) (lf 9150666052579047833768) (lf 3375445)) (node (node (lf 1946378259) (lf 963865983540953134) (lf 1946378259) (lf 1946378259)) (node (lf 8486466154191170060422) (lf 8707745985290935238668) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 1990771) (lf 117660831105052)) (node (node (lf 57728185999369) (lf 900825484228100160) (lf 57728185999369) (lf 57728185999369)) (node (lf 50033483997203) (lf 107764085456946) (lf 50033483997203) (lf 50033483997203)) (lf 2056427) (lf 79170474573840))) (node (node (node (lf 40133315338247) (lf 109957203165212) (lf 40133315338247) (lf 40133315338247)) (node (lf 101717107859607) (lf 12819251250) (lf 101717107859607) (lf 101717107859607)) (node (lf 1941733) (lf 7748542345840383574084) (lf 1941733) (lf 1941733)) (lf 3522863)) (node (node (lf 1224996691971784712) (lf 94563100688428) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 1564855) (lf 945863679390810120) (lf 1564855) (lf 1564855)) (lf 15772246187) (lf 3539291)) (node (node (lf 10478020865789331144716) (lf 105559156588596) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 12101532535098123517960) (lf 93468420816916) (lf 12101532535098123517960) (lf 12101532535098123517960)) (lf 66528306045013) (lf 13086851124)) (node (node (lf 102815948431499) (lf 9150548936441364922432) (lf 102815948431499) (lf 102815948431499)) (node (lf 64327403610133) (lf 108864268189756) (lf 64327403610133) (lf 64327403610133)) (lf 1056879) (lf 79170474770448))) (node (node (node (lf 13624254603) (lf 7379472340983537303592) (lf 13624254603) (lf 13624254603)) (node (lf 66524816023593) (lf 909828286174543928) (lf 66524816023593) (lf 66524816023593)) (node (lf 16577781959) (lf 9002956974950468698186) (lf 16577781959) (lf 16577781959)) (lf 3547567)) (node (node (lf 14161436819) (lf 7896107278036934131756) (lf 14161436819) (lf 14161436819)) (node (lf 1630403) (lf 7453151215494289850380) (lf 1630403) (lf 1630403)) (lf 16175177957) (lf 3506545)) (node (node (lf 4362346525) (lf 6040485940) (lf 4362346525) (lf 4362346525)) (node (lf 59928551710789) (lf 7748515297854340235284) (lf 59928551710789) (lf 59928551710789)) (lf 16712130791) (lf 109964249694280)) (node (node (lf 11611234445) (lf 1080973869248626760) (lf 11611234445) (lf 11611234445)) (node (lf 66526426882121) (lf 129755660517446) (lf 66526426882121) (lf 66526426882121)) (lf 3162371) (lf 1080943082922934288)))) (node (node (node (node (lf 1597587) (lf 927836086473162780) (lf 1597587) (lf 1597587)) (node (lf 92487031319405306755432466) (lf 107758515421192) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 876647) (lf 882806687940509752) (lf 876647) (lf 876647)) (lf 3440913)) (node (node (lf 81000834017453136398098442) (lf 9150422822457658785832) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 138001260109979) (lf 1044950569250971730) (lf 138001260109979) (lf 138001260109979)) (lf 132506789388489) (lf 3375437)) (node (node (lf 1761431) (lf 819750795330633774) (lf 1761431) (lf 1761431)) (node (lf 98531217821735768226848834) (lf 7231970430594467725324) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (lf 8855513644349823500462) (lf 107212047613968)) (node (node (lf 96218610196615) (lf 864793388137316410) (lf 96218610196615) (lf 96218610196615)) (node (lf 13893181585) (lf 129753513033766) (lf 13893181585) (lf 13893181585)) (lf 136905775456441) (lf 13086965844))) (node (node (node (lf 1006706695) (lf 864793387331960860) (lf 1006706695) (lf 1006706695)) (node (lf 11363464596172608782356) (lf 12819005460) (lf 11363464596172608782356) (lf 11363464596172608782356)) (node (lf 7315726437) (lf 7748542341442337062972) (lf 7315726437) (lf 7315726437)) (lf 3490079)) (node (node (lf 9731956871) (lf 8855364989270316662824) (lf 9731956871) (lf 9731956871)) (node (lf 33538661785629) (lf 12348489736) (lf 33538661785629) (lf 33538661785629)) (lf 8255283307) (lf 3408215)) (node (node (lf 12550627475) (lf 864791188308672564) (lf 12550627475) (lf 12550627475)) (node (lf 57729259987013) (lf 7748542315054057996300) (lf 57729259987013) (lf 57729259987013)) (lf 16577896691) (lf 107213658423336)) (node (node (lf 15637749927) (lf 9150485886046581620800) (lf 15637749927) (lf 15637749927)) (node (lf 133055269986498) (lf 127555295051826) (lf 133055269986498) (lf 133055269986498)) (lf 16846332141) (lf 756683907336044560))) (node (node (node (lf 9740205138888510980100) (lf 5637767196) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 9076653869361651826838) (lf 13154115652) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1892455) (lf 945863679793578052) (lf 1892455) (lf 1892455)) (lf 3424567)) (node (node (lf 1543675923) (lf 7084369473998944649260) (lf 1543675923) (lf 1543675923)) (node (lf 96718788228421268288241696) (lf 909835981346619400) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (lf 62129722712109) (lf 3309923)) (node (node (lf 270351) (lf 927851479636181044) (lf 270351) (lf 270351)) (node (lf 127556839325892) (lf 107762072190996) (lf 127556839325892) (lf 127556839325892)) (lf 13724918087124272185396) (lf 900827140072210486)) (node (node (lf 837765199746654346) (lf 1080973869248512072) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 48934106587207) (lf 127555966140476) (lf 48934106587207) (lf 48934106587207)) (lf 909375) (lf 837748701165731856))) (node (node (node (lf 13624369291) (lf 7379481348182792060968) (lf 13624369291) (lf 13624369291)) (node (lf 12416639145) (lf 1062952873400983612) (lf 12416639145) (lf 12416639145)) (node (lf 66528037642343) (lf 1062964968028831826) (lf 66528037642343) (lf 66528037642343)) (lf 3260741)) (node (node (lf 46732801187861) (lf 94563637755948) (lf 46732801187861) (lf 46732801187861)) (node (lf 46734412161093) (lf 6789149493632830849036) (lf 46734412161093) (lf 46734412161093)) (lf 1080994218402152620) (lf 3309941)) (node (node (lf 417827) (lf 1117024657037197364) (lf 417827) (lf 417827)) (node (lf 1495254455082893380) (lf 7748542319452104507412) (lf 1495254455082893380) (lf 1495254455082893380)) (lf 16577880247) (lf 113254932774947)) (node (node (lf 15906218125) (lf 113255738097740) (lf 15906218125) (lf 15906218125)) (node (lf 1549304248486510676) (lf 129755928952906) (lf 1549304248486510676) (lf 1549304248486510676)) (lf 3285391) (lf 963849491134988304))))))
set_option maxRecDepth 524288 in
private def p20511 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x45e3178116801b181400646018c0200322fdc5fb001917de2fb800c9b2b00e41894295859a0a5214bc2cd052d1036208840c87c7104c1f143e588260f921c3c415070d0e2e20a838a86cf0bc41b3436b85e20daa1b2c2f106c935de17a8d769ad30b546b44c8b85ea322a6adc2f51ab5355616a8d549ab30bec6ac4d2b898a34aa682c2f91a0933b617c8cec999b0bb46664ce9859a33a267dc2f919f5336e1778cda99c70bd46714cc585ea3312661c2d9198532ee16a8cba997300dc65c420f85b2083a10ac2d904290c4617a8310861f0bd4187431385ea0c4a186c2f506190dc617c837086df0be41b7425b85ae096a12fc2d704bd098616b8260877f0bec1df42a985aa0aa2151c2d505450a8616a82a087830bec1e0433785ee0cda12ec2d704b90ce617b8338866b0bdc19a433185ee0cc2199c2f706650dce17c837286eb0be41ba43c585f60f126b8c2f71ae12de61418b789b27116c6854cd185ae3342650c03519411a7601c869c9b23261c0d5847106bd363e076810a9b1b03b40738d331a0d362e01783089b133474184462b8db218ac08246478e0a191a6c3c11f02551b1636d86c48cbf1c1432f46fb8df608726c2c5130a69360e0d281a71b03003c213818a9aff15846bec3091af71a0437f4d7981c2358a691cd230dfd35de22a83129aeb13c427b843a9ae701441af4d7180a211ec19c4b83818e0314010430985da0c225bcc2d70af6047412e4b7796f20f241eb83d316ed2de65c183d1079a2de25c1cb8307b2317a1e1c2fb07850cae08f832a9adf05dc158813902a518e633b86389adb054c0f881509ad704f42d983af081935a62dc82a29acf33d40a84d6588e212d2634c50f0a1a10ea381c7050e05318e23884b0968b0ddc1be8b44831311740c44b7d96fa31a41e58c629ac70bb401781051a3a0c221e1c54f0785358627d85d08657160419583ee9abf2fc45b683cf18110f0e07b83c2881704ec1d7840a9abb0be426b843a854b0b541524d5b80760c4a6acc0ed078926c623c84750bdd08760bf821c90e721cc4d882b113a9355e17d80ed078535562dc82a49aa70bec1e14d5188ca01142468d4f80c63536373860f8db2183a6a5c11d04bd352623881a6996714a4328ccb30ca1351e05b8206854f0b541534d4585aa16e41534d4389ae02040f2421385b2084a581c45b031907b65818b0903da2c5a6a0c443091934fe1078d3d8a36145c21d4d3b87be1002182c2ed0609073e0be806b039d31c61af8393067131963f38851012223d2629cc7118ca0d1c629464b83de192a638c34d068231c269cc34d08860c2269bc5e30b5134d65c981b517d934ce08f83ec9a6300b46944d2f82ce04aa696c2d50a8215141514d2b82fa01bc0e74d29888e0c2a325c37d088e130c176817d00d600b40e7864b06151a0636c86809a4f059c0984d2588ba00ec0c54d238db218aa690c0330309347e019818c9a3b1a0c316c6690c59062601d8188930f11ec4c346c381fe054a172c2d305c91aae20986a50d561c5437a861b0d8603540ae83e49a37142416880b70409346622284ec9a2f19643134d15815e17ba689c59f0bdd34461eb81049a1f01bc0e64d0d83a607541ba46598e1a1962685c03703150936167824c8c13182433d4d0980520c1a683c2f70096032c19c4d0580ee0dc2681c7150ca118ce38886329a03047c0984cff8a5233f665986a4815f16dc2da843a815702ac00880ae99f701dc1b94cf989a60dba174c2d305d133de22685a1096133d60b080d499e704ec2074cf18a1214a2677c5090322081a676c07706e933ae08e827d026133a62d9813d052d339e16a85bd19cb14342f74ce380720c42670c54f01ee089a66fc0c101b918a6212862909d9337611a83d901c2041a66dc469008e0c92304c70f0c1133660da80628dd317e433c46298dd21c3436e45ff8cfe17fc314810099af0a740b94cd5860e13b4667c67d0dd71c04375464b999e192a669c5ff0dfa158a668c585024e097234bc697199f1c3433c4ccd889200bc1ec830a9997161409383ec99931bb431446138d2e1c343094cc78b3617ba662c0350621330e2898212998311440c34cbd85f232f2277c4710382095e12b804d809a06aa275c4ef083213aa65fc12902e532f626b808106e532ee2de82a281cf03a40738172997306f40c24cb188ae063237dc6590e1a1bea321c48d1962190a108c2d9042132de28e8398996b1784294871319671c5437746858e1a1a5a2fcc5f90d0932c638686e28d4718d437a86a28d3b0bd434e4caf8e1a192a656c5e50ba132ae08f81728d6b17fc35a46e5891a17f62fe86e499531234210855a9943113c65046878bfa1a1a653c58b1631193622e818c8c07180c3264ca589da1a5c38686e899472c240fe8b1699430bd41ae83108d3b1164189420d85b20832301c6030d39327e38686428c43119c24641238dea1882090c1230242008264ec11b02320082173c2d305cd326e05b80d6930f01440d542e185960b8244dc0eb044d099e133827304ca09c444d42679936261c13388ac993709a413a889299330acc4d04c9781d632562a28226992704740984c9186fa30c2647c4410b1a156a570c33f069a0d245704c8d809201340b9412f84fe04740974c8b806a0c4a644c0310215321e17683d5060932160f881ed1605) (ReplayFast.packedGroup 6 0x74428d8d45096e05044be837106c62ff23aecde7123a25fc6fa87d919be0294053895b0bea1d746f086330cda0b8c1318c9d0261379e4bf8df512b617d43ec83a312ea0e9c4b48de70176141c33986710d5a1b841c5852906860d1c5654de78fb20e8c4ba80bb12fe37d44ad85f50a0e25c41718ded0d5e1a9432b86ef1bf1378606080b10eba02146f3894d1ba207442f2820d054e067c09f8de09bf314a423e8263040e063c6fc4e1b823e0fba31dc1230c75386636886a69c2f1bbc2934e15890e01746cb4e1388fa0d7a708c3150715383e35283889c1b06fc6c94e0b86f22fba704c57d0bdd381e1b1850b071138162a485ee9c07142c1024e01899a115c27f4dff806e06326fec02d014137ee26a81e69bf306cc0e2888e9a5b02dc2848d308fb325c441c87d91a5a25fc1d089750fb202e405882e712b620e44b8809302ea035430e86331bf2379c4a64df982ea02c4173895b0172024c06a861b0d4a37b42eb85010a16375448e82bd11ba07446e781691a89379e09c82b102a934b605882e712b6024c0ba85f51a5a37540b08de69a5b024c696891d01620b9c4ad8175057a0ac446e894d03a235140b48dcf0a0214744ba80b91bda368c06a4d2d81620b9c4ad85f502ea02dc2848dd91bee34c415e82b10c36048c31184db11ba253468186710dee16e468d86fd05c614a42e881c7036634b444781830ad537de05b80d49beb02c41734df38bca0a9a6f8c459062137360bc80951ba9372e36083e4839302440e440b19b9a02c41d4897e92f700d418740b19b9a25c405888dd09ca20e415583a312ea141c4bd895b0bea372a4bdcdc912f537be10682130a2e07926e6cdcd12fe20e405888dd0fb202440ba897b055625c41d089750172035430d81230d4a19c46e4895b05c2175c6f6c38906c625f26e6c0b111ba25c427285cf1b99072605b81c901aa346c6f2cd030c3502c60588de507521f626f4c5b306c6103a6f2c0b11bd220e4162894d02720b1c4ad8177055625c404980d50c3a18cc6f24de981720e844ba40b19bd220e4163897f058a0e8c4ba850712e2256c2fa894d027205dc1558db51b9619cc356863702aa02141bd8389016203726f5c0bb071537a64bf8839058a253409c82c712b60aac3ec88391bcf36d4339863702ee37964b8809302a904de09b81529bc713e421d4de1814e02940104ddf8ae604541f24ddd823a09726d7c5071b5d376e05c838b068e14a26ecc0b71ba9375e01880a89bab0b8432780d49ba716ec09f8221055137460608dcf83a208426e6c9711072237404c80ab162d372e6da8dab0a4d372614282e89aff05546bf80d49b8f05b40954dc599ea05526e1c4710351115622a830c9b83193c1704dbf88ae061a6dec507071136ee02e80d69b7311ec19b4db78c5a1b32295c5e907dd149629585d70a4936d60bb8db38bea0b82327c6230ce507ce17081f30c9e19c26d8c11d051936be05c83889aa31b84294497b9072223c155897b1aa21f626d6c317071535460ba897112fa024c09d81550c6a048c6a8896900ba03626a8c39b1aa203526d5c6750df125ee2e7897112f60e9c4b482ff1a4a366c5858bef01ba0dec1d180bd06e22f9a1aac31706a936a61d7840c9b4f0ea41d1897f12ea121c6d2c5070a511b5e31286d69b471a9430d4da18a2608426cfc51d0421357e5bb8d5e9b3b2b2c56183d315a1366e0fd8d209b33113c1864d9781ae34a42944d8d8126055406c8d7f824618d26b5c6b50cfd354605c89749a9700dc6a3c451031534fe300863c9a73112c2584d3181aa149c694c6250df134462248d7e9a1f0ca41f74d0d8172035a684caa9159e07bc55d4cf9962a30440f78bac99e703dc2a7822899cb06ac66ec12b19ab003c654c0190215326e16c8d8c990f0bb466a4b7d888232a238cc2d71a951c5e16c8d3e8e2b0d1c6a8471396ee2df2205c41108151c460138d108e1f10446b5470d86fa34c2382c0291a711c062db8ce48dfb0b446a346f585da34a2379c2ed1a111bb62628d0e8db70be468646d9882233ca36ac2f919f10db60178cdc85c70b2c171420585a208120e6c17d03990bc6178836c8cef05e464d431f85de0c7a192c2ef0649093e167824e833305ec0cc419782f6065a0cdc17b0335081e168820686d30bc41b4424b859e092a10fc17f043d0b7e16582de85bb0b2c16e430785da0c1a1dec02f190d0c0e176830286170bb418542f385e60ef2190c2ef06410c8e1778322864f0bbc19343b985e60ee21ddc2f30775103e208840e871310541c4440988221022317c6770c5d19d633b86748caf19dc32b46498cee1922312c6770c49059636d81648c6f1b6c31b46ad8db61ab2334c6db0da9188e36d8622822f19a408b400d8cd2003230cc6690c31184633486108c031b6430046e18dea1bca349c6f50d25194e37a86528c9f1bd4327465d8e0a1972360c7050d811a4638286908da31c4436846a18e221a82332c7110cc9190638a86408c0b1c5430246cf8e2a1b3a35ec7150d791a9638a86a48cc71c5433146df8dda1bf2365c6ed0d951a6638086988c2b1c0430a46c98e1e1b22212c70d084917de38685f68d631c3435845e18e32178236ec7170bc1190638985e0884b1b74212463f8dc2109231ec6df0849059631f81648c7718f40b2462f8c820592302c63b02c9)) (q (ReplayFast.packedGroup 6 0x206a066c01b00320332093c12704c131ee08a83e28ccb0b3c3324c739b960e2a635c00f0669314e0b1838a95d7314c575429d853a05ca5a8c8270576236a576c3770de9097e093825e95c731ec5a8837918d5056e07883c482b305645768ae3067a2b6a0acc15918aa0d14633415986820d2c639415782ae056c0ac4f0f812621e2786c31507dd341e6b88d0704193c2e19a80c704193c2600083068c8b2264132888c8c1f01440d44197832e010c322860f00c93c1e02180609e0b3a0c2cc4aeb95d62b8456c429d82d20a7410648f38bd216a2471cd730355237e46f88e304ca23ca781c285051212da6f7c65f1c510c9633c85f906490a7614e807d1bdd237e134827311bd3c0618b83e49dff05b406e4efd8bd2168a304c19d1d49028e2b88598813f028c001809e80c300a403086090de53bee38186f096472c8c1bb8b1e9df30de45954c7d82d20372636cc6d18fa0de45a94ef781de089a6bcc2351af13bd629d8ef381c2087a74dce9b060d3bc601b81849ddb002c0504c87888e321a6ecc1791bb13b8e1e98eec9d7b11ac7714e07805a3af22b0c2350ac137a605d8e06827b04f46f44df782f237da677c2d119dd36d615e8db49c4f06d47134ea5823a3a92386c2ed0e191c1617687048ddb05f43764ec788863b1a777c34b07aa0c22776c44906960c22775cdef03bd3ba601b810a9dcf039c0854df98b0a37e2772c46b08da17ba771c4c7089610ea770c47306693b7e02581729c73364c68584511c713b7670282289bb7141c05c86730ce2188c35686e11bb6035a76dc2c705cd145628a843a9db302e476bc50707153b5603f83749da3116c7684ed388b600cc768c1bd03151bee00083088ac3038429d86fb0ac13b3e075810a9d9b06f4692468d8c221a32731c17d087e398a765c1af1a4935060d7818a92eb25d46a04ec9851e192a6adc45d1ab50c2e185897f01413b1e1a686f2832f119c02181b5032d399e1a68e669d8b25fc1834ec38a8a03ac1144ec184fe04c275fc1fb1d713af61bc830a9cff39fc3414ebb8a8a08a275cc45b1a3d380e05d8e02960700dc5814eb787fa3ad6364867a9d6717d428381791aa3354417146658b6619947104d519aa219c2758c4571a153abe07683c099a7334c33f4ead83fa36fa755c4571bfd3aa620b83089cf7111c73d4ea785120ba26dcc0511b713a9613f825e9a2f345c10f4ea386063a6e4ba848a8c5718ac74d4ea188e23a3a74fc46f0669185e66486169d3b133427f4e9b8dfe158a74cc4cb06e53a5e2c5855a9d2b135c1ba4e9380da0dec04e436980da13041b44e9188ca0d1c02283229d1f09440d54e2788ce389a1b4c37b06d13a3612882269d17047c1f54e8986fa0c1a652c06d09820dec65283689d0f00c4085801b0159165e2f982df1d06165a41cc17710713a162f9859705c63a0e33a870a9d0317cc1714e7f8c5a041232dc0e1005e196a73ec013003602a273dc30b199e13a254dc3d5079e2a6a73cc2d505ae387273bc0611ceb35342454e738a86354a738c6090611360e01483090c120182528ca511b0606f471f4e6f9a1604aa733c1b70052399a6c1c2d705b2360a6bcc3d91af138e616b82d31c7139b602280629cd701ac04e4e699cce0c1a72ec0451cb9399e3418e658c22018a731c4c3084939860de8d0a9a47038411a85611a461c42726c2d505ae39322b0c441046a1582179c2f30d6a1a2a2b0c53b0ac1397e2fb8e5d8c0e018a72dc47b00a206b2253c4a70b45396600b80a89caf1d740a94e55889e3652729c38d19793946232831e86d701bc262836a8ac3162c1eb85609c9f1164645422b85aa0b5c07b854f045539362a282249c97115c0ff8d1e9c9311342b54e47868e1194722c0450649390e19f84651a81390623783368cb70874315865a9c7338e41464e3f82de04c271ec5431ab138ee0b7812a9c7317ac2d14e3788b6062a71ac5f51bab05e46ea4e33895214d2702c54d1c09092e2b8821904d2092a718c09302ea0552717c56f07ee164a716c5e90a690c16021802900c618241824e2b817a02fc010464f8c9e0b8a714c573022a093a143c28705d1199633286dc9c2f15c41274da5890a36926f3c56f0b2d03c607a80f102e531e663c8b4d06f2319a6bdcd7b0ab5371608a8de692fb25f418346c382761b0a25cc6411c2d12de25b842709711b6e0ba86230c6e37120d0c51d1aee032c10986db033e068419b83988c7718ec06a4e27808606626f6c51d1bd938960b682609c4711746ca4e21843233a270fc219052d387607582229bf3049c1f74df59706084a6f6c0cb0425379e2b9824c9b97372c3544de19b46035a13dc27b05d1199e31b86669a1f047c6874dd1842e09726d3c13b0819367e0e88d778196367a5b8c09d12ff1864341413781f604da4bec48d12eb17f433d4971831e11f40e24035806a35da4b4cc4d16e20f6461a495b88ee0cda4a6c4fb0155247621484350ad5237622d8186911f06140c380110852078a41cc2e10fb305543aec6370ce51be605c80d481631f641d480b08a37114425a40b19bea256c0588177107102c64bf8df512b617d43ec83a312ea141c4b880b111ba139429386f90cea36cc15e8838816320e46f3891d12fe37d44ad85f50fb225c41d18975074e25a4058875d111e121c6d386f90cea36cc158894d1ba2) (q (ReplayFast.packedGroup 6 0xc1a7d5c41508223eaa6b5c3cd061235ac7d9c411082614e41dc4fb187922a1a37ac41108260f3429c86f51ad60ee27d7c3fd008a1b1c2fc83209f5b394420186cb0d150d9620a841109820d92728c415082639427d5c06d06cd3ea6208841301c60eea7d3c5791a653e9602283208afb0f141e0857d1c35399e0218e668c9b00ec3264fa3998211446ff81c30265139e22284e69f43159c2b485149f3f0b5c2bd85ee9d2b15b42f4824f031e084a6f1c4f31bc538562fa8e148103020474a4f9180a23e427cec49d092610ea7cdcc8d03591f167cd87c501321ec27cdc093012a204a6e5c0951b9513be2778f891b093e4623d833499cb16041f744ef85a6144c17482e71db60e947cd85c90bde3b946898f9d1f220704277825919c93e462898cc31f22083a7cecdc9085e10a425a4f9b85860b9a7ccc33d15893e5e1d6840c9f2b005c06281ab19853e4e09d8e308a8f152c2a385ee87e315f42f7854b07e13e4606281e49f1f07d47c54f8d9d3e11bc025805119853e2e0e18cc08ccf0864333453f8a8214fc2f74f898b9e0b9a7a0c1c11ac9379e0bc85f31bce0b8a154c5b9055136ee0bc8dba9a53112c2574cf18aee15d421d4c2b8bea19dc6948cf0984f13d47a045278a0e149a327c1790c9d307e6138c2b079a307a096c11d0af62de4141812d1d86169a7c3c2830e313e162bc85a28c273a4c30983688c9f193c06b421b84360932677c49919dd33d667a814e99df128c0574651890a17c405b8cf10ca233ba033c5dd0a5101962bc83ee8003019c00080649c2b142405b8e14933b26745658c0b069a2faa4cec99d069e0d245614f8386623cdc7c0c4770bdd252e1fb894a9edb36e4109851d1e6d36ce0bc8db29e9b05e41704efb8906142477d8e2e840f14241038651193317c47a6494b8a0e17c424185290de21bdc360894a98a7193c06a494b8d5a314a477c543077d23a6477894b11b20ab4474494b85720abc4a548ef91de32644aa4f5f890616627aecf6d1ebe3d726e0cdc101b13dfe218804a9df73bec2944f059e0a0b8a7bec039061d3c7e2f28534893f17940848534892b125424f80ae99a33c7c6684f7b8bc6168a7bbc5e30b82168a250c49d092602ba130c11d04c1125e35686548213125c25080ae8207042400281029ee70bdc7b94eef890e1492771cbed162a0de45fe4deb804e3bba622c52d188933a62858dea98e300a4771425f8b0a097a307c47b0c1d265e6748c70867f2f3c5e3833f1791225e44b89971eee272a4cbc26b04ee265a7bcc26b13253dde13789829eeb0e4c7704f558a5a3d527b9c47308753dc666783029edf3d142c7859118253db67ae83d307aa2db25c3cc0d16d630445e0856118292dde0dc86470cdd1c4e3898b7707aa0f1c5c34f6b889613fa7b2c921124e0ac44164d7d93860af442f4891889200bc1ec8d7d0ac911d623a81a68a47148c7a5480391220ac44014ba59eca3d2a578cabf179e06d45c74ab188d611442594aa7956206cc5534897917a228c136889695732e9457881b315712e960db81b117493be62288ef89ed33bfc0984dab88e60e4c28f45239b56148a6d9cf651b653d9e5e78bc7069a2afa7b2cdab1e91011e0238d3e9ec711d40d44f61982a0f645b54f5f981e0f645b34f5d97e22fac1eb8b5e9eb72fcc5f5834115953d665f98acb068e302a7abcacb181606d45cd4f5588d6112c2594f5385623d4a798c2091e612ba61e383d315d12e8e022804317453cfe022804317292b862a78f3e91d72bac475899d959a0d2c5f648eb869e2b8456148e791ce211c47582b713392e9e5d381ef17c132160f58c85175d239e7aa82bd0562239a7aac81b055e21027a9c13910713d462f68f4f81e20f027a6c4830a513d2e2fa82e29e9317d42934f47857a0b727a2cbcd1816163460745238bea148a79ecdab1b6533a617b82f506bd154607685508d8717a479e4667856a33a433386c29e87133c1c7836e9d0703e40994de79d06379a7a0c4fd08753cfe07b83c49e7b0e4c70d4e59801e396279dc2b51339310610c8c16964f2c9c620837918692dee1bc8b7a9e73006c1144f3788e60cc24c7c273131d273e2f985f513f526e64dc89cf07ee0fd44db4c7198e211cc1af4f3581d63cd2622c44b18893cd679a8e2a8fb305dc15d87d91e453cd621c82269e5f17b42f28f2e9e67133c1b94f2d80e601c40b9429d8bda0824105829c99af17b47968f1119ad012e025833498a715bc18b8c5307c93cc626881e298d708646e249d78bd231ac70d49cf937e0fcc4ea49b993ae26e41fc89ce98d711cc6354f2f936206b267dc4cf19f53cb626881e09e570aec3614f298d5a19ca793cdc701b93c9608e8ec099530e9428785110bd2386c635cc6b19513c8e0bb82bb05bd3c8621884350a3d234e79088130562234a790c2bb055a205a78fccf319951b7636886dc9df311ac2584c4588d612ba28cc4c709fd145628c85149873311477c8c38970b2e141e38b7a9e3b005400e80ac9e37067c0294f1985f60bdc1f44f17895a16a2488c26d0145243608e82830261242648483f707e62432484c90907f22442639c0b918e532a619883351952361a78ac28b0b513c4e0498b349e1b047c7864f1180f2078a09ec13d1c3237a205dc0bb18e7045418b857318e50e0e17f83828ccb10443324dcb8126) (ReplayFast.packedGroup 6 0xbdc17c82fb16760f7c59f4437886e1e2c3ce872f0e520e8c3cc87310e460d8c3d2473189c21e72394c77905fe0bd439480930e3a173458f472f874a1e9c1d387290f161cbc1cd87988e5f05d404980b901aa186c35287a506c636f221bc2ab086d1cb61bc8c468e4b312c1e38c3a8e470bd417c82fb187e0f1c618471f85ea0be417d87350e621ce41f983f5075e1cbc39e83a7074a0e6c7de871f0e761ccc04683630bea315c8088b3e8e431e7c1f9877a8dd30bdc17c82fb18ea0f7c63746a7874e1c9a336c66d0d4e0de43744437886e0aec3ad471d85ea0bec38dcb4b16660f2459c46f398ae0f7c62846e985ea0bdc17d8c3307be30ba353c2f705f62c841ef8b248d43395c7a6466d85ee0be417d8c3d07be30fa2d2c6330cda0b720a9c1770276054a2b6c0911071138600f82f5002a0bec2e6810b0e2513765a78b34887315ec12d44379f7a02321dbcc79076e31641bd8b34876f0ddc1be8b40863706fc0d542eb863610e400f842d05d60bd400a82f705f20bec5658beb18063d6c5f98bfb008a00a438e9013035e0edc3af818d0eaa089c5de80e5043239740f48caf0bee34ac0368bab03ee2c4a203c37916250ede00a801f021604bc809431b885a00546a082f705ea0d7c18d84ab076e101c216843705ea0be45f58bfb09ba0de46068b1303fe13fa203c4ab095a11f43ca839b074e17c42708783082a1c942b6801d002a1cc4054878d080e023476d8746880f0be417d82cb18062fec2038cb48adb1424283875120121e0a270c56d0ade3c643c544dd85ea0be45f5837717f510ce3748308876f0bdc17a835f063612ac3c982f907361e6c5fd83630f550ed622381ef09d2333c379437f8bc6169a18dc2f705ea0d7c18d83a508663a9c046837f0e82099439f437f85ee0bd41af890d08650c6e1d2847d08661d14753808d074e0e6c3a18eb30e410c662d280978bc61742046c319076e0ed43b783190ece025c3a783a907461dc43b483631bd21a9c350872d011a136c18d837e876b021418c83b5076f0e9c3b043b58ede0c643b380970e9e0e8c3b48de906c61a9c350838106370bfc3b543198e460c643b780970e9e1c8c05b872d0ed605d409d80d50c3a18cc0a880ff0ea50c663b380930e59025e80780971db63c7466f4097a0121da480787670ede0d8c3b583a70ece1da417a82f705f20bec3b68760811b1c6c17582f505ee0be417d876b0ede0bfc1b18c5118b6315c598831b0632137427083b5076e025c0468d3e8e9717c405c8507090a365a3a4c25903551d1e216843705ea0be417d84ff0eae1d243a6874b201a1d1a3abc2f505f20bec04887570f561e6c3c987a106c6402a3abc09102ea2d0c272878d0f0604ec05c80d50c3a18cc0aa82bf0ead2d0e17a82fb166e2d0c7fd878896870bd459b82f916860bec7fd879f06c61e5a807d00f1b92404e2168015031538666de8e190db11db617f8c51062e3a2c3b6501181720de41be8dbd19fa149a807c76f20121da4391801d05ea005417c82fb0ed61d9c054872d201b0d8c049900b967e2d041e38b30a013147417b82f901960e62803c2f705f63a2a65bc0cb196d401621384310926319a621c3791885400e6f68ee1042540062e285ee9fff151c1e24ffd85fe0d4a799c4c7099217ba611cded1e6632f41074b738ace15a421d496992d2308c5b783d316e5308e1ea83d71875307660e83c918453fee5a683c716912d3e5a58b47079a2d3a0efc1e303be13541524ff988ee15e419c4ff7960616aa7fac02f060d0dce06180bd06e53a6e22184671d353fce2bc85a89fe315e41f6493f84de24fa0ccc53b045e06626c4cd89020532161558c8503d9049e2c2812692eb0d344ba8ec69763305458c81ef17613fbe0218fee9f8f3f1c6b84fef8362018a6e5cdcb0f8d3fb626983749fd71274678407b80f60e441b8468d8d1a39b27f4c431085612ba7f3c37d1ab62eda7f2c38d066936661ae8d989d2317e47484fe3870a3a427f0c54307893e1e2bd8f869b8305e415e80911b813d7e2b783f71ebd34b614282e49a3705d40498d2c996732cc68d4fdf85aa0b4c0fe82c89cff00bc73f4fdd886210ac25a4fdb88a613fa7ecc09910710a5615d80b082bf04e414a40d987ce0ce2069c0d302be0362033c5f10cde19c438186e100ce166271ac0b91c69378605c8de11db10a5e2ec82969faf0b1c1724d8388860d346c14fd599fa37a27e9c0cb0a8e056a7e8c5e51f9f3b9467b41c982ea07220dcc48503713f3626583749907111c221844919052d2e1e383d316953f2e2178429096110ce219842d09613f262178429095d3f1e66589869f8b37e4307825e98ff0b6428985ee98cf31a429a40a1805605340504b8988ce122a5c2cb851712319c1e78c7e970b2e141ea83cb18c102ee28580ba843b130c276419988ce091c0d9848d0dc6327c32c8199001208727e1c03b061d05f60be806b0bed011e0bd804696e32dc43794e4787be391a368c0b70c7517562ea85d3075e0f8c35fc40d0da21afa7e0c46f06613efe04989fe9f7b0a241724a7d87aa29f27ddc5431a653ee622c830c8ebb2a841eb8a4c85bf1d7416f4d6b889235aa7dbc0330315000e20a8411000513160168fab0d2e0c1a037c415082201bc26282f09f6b10bc27f43678016026a001c6890bf21a6433c83670006)))) (q (q (ReplayFast.packedGroup 6 0x124c2cf876c99df389466144918922169a598c3d91661339e6ff81328b7b16f42dd87a699b717c42cc4cd788a237fa668cf3309fd32d62f485a698bb339c62e43ef8bd605bc1f744d98bc6136264ec7830b45136626c857e98f71ea419c4c7982e2037263accd11ae131be3d483368b0f14fc2b584270b0d31b601b8f3498d317242f741ab809206aa62ac185030e003c62a4c678a260b643c185ee98c326c40d54c5d8b7610ea2c0ce090b0210ea5c0c43503c92dee0b6813095f703c46a94af796f62e0257acaf515f60ddc57b45838f320cd22bfc5830afe10ea269c4d30bdd16762ce85ee8b8f171c2f74c5b930209a44df43e7809e0f9a62cc099012a1eca62bc8f31c6506662c684410331125624a85d098ab109c0d5474988f21d22628cff70e65312e5818132988f3aac0994c3f9ae20d7a61ec1bf1981309e7f18cbc8e4f13dc39385bf184d1d0e638858b0e8619ea110c221087530c63c1876c93af162c1e989d718e130be29f843a9853010c2338e768eef3c843bb4c27936210ea60ec5a90b56114c3c148df96260d0c58648d191be234446a826d0161300e21781e687f71b2c1fd4b779c0a089a4adcb7705c5128e25187508283050409f80208e8717f424743e787ce256a28bc5091931128e13581910e851266141857b0b52169c24c84a3095a00543b68517081d2fce1458c92970703040b941db83b605046f9821096ff0a646794b7d871a35c207bc0f70a9e3a32310c4410c41221e2248d8a86db0f641b68d1d0de501f603e8172910b2c54585834d15511d3e1338885016209b444342df82ee0ac416f8d6e8b4b05dc15d85a50e9d2dce3d4833496df002c002809c843f14f410f4b4b889235e25a4c1f71a412d16218856a9687070c6924b3f83823a8259ec451037e342a18dc47106352cee23884b2967300bc6c44b3587be336a2b1c5631667108c68c4b319cfe3332597ce671d8d2c960c78f86964310d421584fe963f12a42d485ab02662c0c34fc5770aea17a43bc8e32881f0a0c2bd8f870b5211c40d4830f99aa04ca186c30f061a003c2138334870304ec1b183810d3e1a9436783890bb6103a587c51d05b23f4a2b9c57318f52b7e3078df88f3b11443ce43038b160d2418189d78cfe19ec36f85fd16f924462bc85a68f571dac09547a9809e3b7a3d3c4a3093210ea3d2c0930db51e8e0488dd48f4302e40bc80951b9a0d8c06a85d71c1e186a3cfc13b057e38c23cec1c31a151246238844d198e14fc26a843a891f124420b848e8f37009c031479988e63e0200ac01516e51e5e00a8c268f2b00548024793802a37d23c6c0151fd51e2e00a8c66893f005424f4109802a04223c4c01519dd128600a84a08f070054678477d802a3e8224ac01509291dee00a8f9c8ef300546f14515802a14523bbc0151d791dd600a8e2a8ee7005469e4771802a35d23b7c01518d11c5e00a87168edb005468a40af802a02ba090c01502411dae00a8c9c80430054010443b802a10ea3b4c4831c5d0936337866b0cbe198c126476782d617ba394c5090e511d862f68fd08ebf17c47af44c586f213123adc1791c29086e087821a8ea302e46dd4477818e3c6a14ec29d0ea1036623b80d88a97152c1df475982f23d2a3abc01517051d561318f6e8ea71b0c4eb475189a2335a3a7c1771e551d362548f148e8f17cc48847459aee341a3a1c1790c36048c68186710dfa175c17147418ce60b7239fc11f00c91cf615482c88e7702e4327470f82f217d4387473984ee1214389429786c63862126c29704991cde2f9864e8e6b0a24680472f862e1a9435e838b0bba3c02395c5070e251c9e297853e8bff00bc2ff4723805e038c2ffc5ff06111c867be812a88d3375c6c3404788d2011a38fc16d1cdd1c765878be706fa2ffa389c5f51aa11c3e6ed8f4a8de7112418446e9824619c416e40ad8ae602b236ec5091faa3d22353c4ad038919b66748da30ced138633b8de50df910b62ac82731bcd0bee0148e6885f304ec15e8fd885ef31b45a28c5d06f62ce217ac26305d104460888e5e85d715bc36e870e815b0ebc63d408d879a369a00fc5f11df500761bd80d4802b0bac0569007011a10b400e801505ee0be417d80a9019e007c3bb8727062e1c841b186f306962b7a00fc2fb200e0234216801d002a02b405483a307e61dd43bd9007011a007c00a810b05e90bee216801d002a0e9c05442f585f20bec1d783630de60f545bf40ada00e0234216801d002a02a41d3877307e61e22046c42d003a005417a808d09c20b1c05644e185ea0b9c04642f58f161d6c216801f003a0bd400a82fb0e6e02a4644879d05760e9c07f87130ef2173417f8b6e886f30741e983c7185110b621b842d09c21ba43c4866d0f3e1c74353839b01261e5c1b187228e3b1ddc1fb87a31f7a023415d87588dd310b421b87890b9e1ba2270c735085b10dc270871f086e0fd41f9842d0efa0e9c39587950dd2024c2e5871c885b007c21680150316042c3994437a00e1e74397877907f21ea421b87368e5f401c39787368e670a2c0994731862e33a2394c5f50a511ba617a82f705f61ba439886f306f61ccc59946e985ee0bec39486e906f22d241ef8b3c8e4f1c9c1d187968e670f7c59746f385ea0bdc17c82fb0de51cc61be83770e451ca617a82f705f631841ef8c548e47) (q (ReplayFast.packedGroup 6 0x954077876702e511d61cd8c3e8093183c0d2847500920e62434cf331b5617ba420c95110920ad44cf47e5855a21023efc9b305762142130c26105191ede42d83f510a91e3676a89b08e872d3c1e383d306f231da2c0c4fd09ea17146d587430f3216040278cdd06711cb63968b2c8ed71bcc2248d7a8e9f112c61947438b8a40043cc851e8dbb24b43f489f30ca2262a2afc46d200104f609e8f650abe05dc15886dd135d04f64e88927134204f44e646dd974a142428389348da31f943db82b10fbd0a7e42989b713e227644968c2d0fd103be0b9829f01dd159600c8e8e8abf212c438885f10d21b74437452d9f4e332c14643ed823e0fb42f185e90b0113e644d8227023204aa168c2d10da113ce3a78226832b13cc4a68195183a1592279c195092613e42af852d09e61de43c685a71c7e14fa2afc895032913e60ca84a915fd122e245894304e609944cd448b9286261413489d484cf010c233848a832b13e42b282e9032a0714133894c89f313e40ca8521026607145e68bcf157e2f1c3a18d9317a513e64a68195038a0ba43b5855f15e2323444b826789e613e462c8266929b06546264897838a0ba47168ab90e320df444b476b875225342b2c565032b1dac0ca8133030238fc5bd8ee698cb39f464449438162255413689428ed7335c09940af815e1742029c76b00a531662bf8718844326cc4f088510442268a4c7c9b313b21f9c4f089db085a257203ec98f18b101e603c807c98b302c44a0826d129d2e3e5c78c64989b071457f4b8f98b2372a4d8c39102e51aae3558ce88f5b1eb440480910f7d06562998194912b12a40ca416d86fa05b243fcb6b16ae07bc5794565838a06520b6c02d1cf5020e0b68082832b346c78f8e2d032a063c5288d2718fe26c20cacd1b1c5a16a4174871904ce0e945bd8cc31a3638b438c8f6715e2148443f8895178e2afc5c78bcf032a159401480430917353c2454c1f9e5a02a221bc437183d31262a383be986b313461a83cd1891346e6a58132991b2b0c0d88b92914300cc6a3427584ea22844448273116930b62fa8d1a963b16ac34e8132921324245754b019602026404a87b69603217c04887f49363059c64643f1823e16041f885e91f763dca13ac9b1137e09d44a74aff9de204ca553cee508751eb604c80950f59085628e80cb0429157e2af8aa7036e06c45804143802e00640a187a895572fbc5ea81f116151db6014805e8acb110c2238c2c8abf2c7455581b515fd0fee33f858b07f501962b2841b0abd01364c3804d00c9166e2cd876c88f3120c60543e99996261c1f483eb08f20132092cfc5034a183c0d3812519c930ce23784b281df03bc11444e9883e13a25bac3d3079230ca26cc5e909b12bde5ae8be3046a2ed2077c0ef1aa12bd657a8af706f60df45ba4d8b86ea10d41e24cd196d2304c11a8bbe8e9f03cc077874f0449133e267837498c327f4612c5f50e751c766c5871c89a73c8429f44cf899e134a610ccd1005e00b4579452b9f3e3182291c5090a45114e22985a287e314ac1f84c1b9836308419e8c2498370d0c1a48c1a9b17362c7058b169b170ddc6c54d979fda17ba6c5c37b161536265f58b1306fa30320d1c1d5034515862b08bb49af32f740f88b128eab1d547a28bcf0b162f4a6bac77304253346585802b16bd3006432848510cd114e2298cd09707282445c8485140d275e2138fb48347068c21d46ed8c1e11ec3a2460397e230041bc8b1886d71bb4301836a880f2fec2038bea91a70d344eb474386921d0a24cc2d709311e8e1a28e6c8eef0af43d1442d87ea10b2391c3cf0e450ed61be83b4855f234c15c82ae8ed314b43bb436d805e0db20edc5f10ed1031606281da88ef0b645c140d9823611da027c04f01b135c62148375003610ac1e24c5b853210ac0fa84291e7207920b3c18f02cd1a860ba86a096e300a45b843b589860ed22bec5f11b4915b615e856c81eb03d42be41d9827e0762445c88b18b609cc4d888bc98b7228c13a89ca9117222c4d88950931f316c132898e849b086409c824c8d3f1a7c2d441d983b20a9a6a8c0f302e529b6536837d146130762798c1c844317cc16f41d983b208841524ae5894216846b04aaf927e2abc1bb8ab2927f0df41bc8ae48177260c49289c5136602ec4e04109821217ba3b8c4f70ee202bc704425f927e097a2c0c5810bdd35067788f269a7f144c23a47838f0632742df85ee80ff01fc1b84c8d991a06a214dc29b1db934f60bb82e295bf14fc72449b184e209dc05844e9888e3dc4274482f831e069c0b3ca511361049e3cc8c6e82432b7c093408382ce020c09042b7856e20c2157c2af057a20ba151c2a7027e2ddc1514ac5869e2b120c8c8af032224a21f8c3f119ca10ea3a7c2d502e5099e133874e802b00542e84d2b80623b9a648c04f023e0ce2614c5a513b90bbe0da8c28832306444c4404785de011a591cbd506962b024fccc911645143629a850d13f132461bd8c909a3b049c49fcf911bf11d3e3a780b104ee24fa642c34d159d2e9e5ef8ac1036a2e420f6cc85174e07b20f0cf9503c1345652e8a1b069a299a5d4cb1503e230425cac4f109ee32724fcc50f002a3bf24d4cba9161607bc5f7445f888610fc5f7433588be119c2328335172924c64d4893113f204f44f54d07960a3f9c5e04cf1893a) (ReplayFast.packedGroup 6 0x3b40fd8d33019e036c1d1833281b7179c1cf8339168a1742067cd1502d60b4c1af80c314b501d62dc85d08097012c5bd81331a563da2025c04b00ea3492061cd55017d029e07a8e8a814b1e6419b404b814a012c03a8d20814b012c03a8d408097029405383a901d201d41318f271a1626c421384290186012c1b98edb0e5a1c744ae89b310a230a44ec40bf8dda30cc15d87e4817b0f2456b40a7817a029606d80a5014e34ac3d540bd873e01d406e80bf1b8e342c6a58037084e0d7c3ba833901da3b6c29640759ab602f406d8d2b1e4a033c5fa8d2b1a5e361c14281af1f463ae468f81bd006610ac3d584f915f601d46af873d054223a461840bd874e02f477f8720817b0e9c1d18767017a0a2c1428f251f4631f406e8eff08ee371c3ab8eab006e37fc3ba8427085203b45b98f1106e63a2c0f6890911ce27e447a40bd8ece0e8c1458f250752037466f80e9040231f405e8dc7030631b42698d55180602ba3b3c767050a3c9463e80dd1dfe11dc6e38c6d1bfe313439e4767875203a4145828504c6070c06e8dc703021d9c07685cd01ba02fc1d183a70b9201ec2c18e8b1372267438e895c93730ea457589b9133a1c7461c8c290f6d2bae5758c0f076e27842ac89d88eaf371c27c80eb086a3c443ab4aaf80863022556caaf155901260408048929b2da44a68ab498ef0ccc6c083308fbf1f7c4ae4c59898613b2626c4291e21310e375821c987f264c504826d1385161e2c385ee987711646714c3993b227f45038a03129628225a2c427168915ae063856a8c2f185c0804c3788be320c5f64c3195822e440218c3098673cec4234c3197aa2b046c18bde985b2da41a68ab489db11142768ccf1999239e6aa88e6983b1cb4720899c96472c8c5ee4c098eda00a47384bf5814e02943d548e591ca0ad440c499b93361c124fcc9f918712f962248cd285670acc15b4bd388823a5a5d9cacd068a2fd2033c48300cd1d5e3ab84f8974b2fbc60a8bc106da2daa5bbcedb16eb37247784b5b80f601fc6554b4f9bf2354a56ac1b5182505b6261816c955b2b6c56a837b15592cb60ce8dec964f172c1d28b268e9f1d3c5bb4b2997422d5411a8b8c835736840d5820e964f173c0794aef836a2e624b4caa9036a2bf24a1c1fd128525166c981329287172c4a141d9803607640f3494389f603ca27ac4f51861236625685aa91ab33546ee8f2e8e4f13c4393458d83661632447c1f5111d17960ba8d7e8537179414d483f8a06141421242b3857e0abc159883e8f9338ec097408381060972181c0930f9107ce22083d3060503ce4a18eab01e504be697835f1b0e31ea079c9431b7e250c59084db1a5e04cc097828508ae193474e81f301e635a446a41f383e6357c4b48ce11aaa0ada079c227044a03cc6a248d595ee3d7447442b7855e251415b88d483e720dc46c87d712f2255458081750bea0af40f94ae78122235a3d8c0950f6116362c6862093373a4433c4237846e266a55cc35f07360ce2530cd950265250e4a189d5826627365bd8e3f136300dc77349a1978a2f4c1198bb2846f26845b6823717c5268611c823b16b9266e5e28bd3047a2d6a4c2c175012634c24bfc97f04490a8e26482d519760a8c4bfc2d704aa3cca104c2091b8525360da8b548093261c65b80489287356c07442119b8e0842498cca71629225e5ef858b17c50986130828c8f4f004c218ce8d08623a3a3b4c58b0c411d3e16a822283a7074c106474597da2da46098b4b177d03a6074872d0e9e03a419d846f0e8a34a23a7c99d01d11d16074833b05161d3a396cf5b0e5a0d2c7cc472d95860d145f2429f9aee0a7a063cf6d018e032c19945818e2e374c106429f8e8a3e442138f0a81d303a422585810e5a12cc7aa846d053e40040ff8c78853f03a422585810e5a2cec25b8edb0b423d5426d876903f2083c14f47698f3a3d72396c1ff0b9603a43ce858109ea225c2c487a70f1214dc3968f5d18420e6c3b48d1314ba1dac538472d81d2160444b872d1a8e003c4868d90912f1e7477c8d3908da38ec800475784461534153472d8f3a07e444b4725878e3022301caef079a2b9a029c053004116060e180e88aa319d43ac420d8eae0832074cedb01d1101e008818a81d3172c2e780e88443203c04987c2827b2dd439240e983fe04f407480dd1d62371a09ec0e9030207e414583a301ba02f474c8c7d19be136c6a28dc707460e9c3b3826301f203b411089310aa2101c09e45518e5a2c9a074c1ff0aa203a42c08eb112851606074835f07361604095811d009e168c14645819d6203a62a8828b030216044a1826301f2136c14f810b003603a407580ed1f9a355411084078c06101a2c0c1af0aa21602396c72d0b162ca46218c368b030e6c1af858114ba29845388a6711a6286a4a1c4db1eba0a7a3a1c5471ab1180e3a1860307922fa22a8c94308ae15424a1c943129a07e46bb83aa929b11d47588d86928713f40de855183f2154444bcdc7041922564bf8ec68e5b1cb461d456b9aee020465b44d389a615aa376c947129e0ac4419457f92aa268415a884a84c315fc13042818dda0a023a2cd771f221c5c7bf820c8aa300dc730855085031c5c2188744835b06b414081a88aa3083c38b820d0bd217943ab80eb0aa121be3ab821087db34cc2f583ec8ecf1dd406e425384a6))) (q (ReplayFast.packedGroup 6 0x389a376c0371d9d0c2e016830a8503349422d81f505020d7a369cbb716be08d45f842539c0a094a34ac1411a891a4e6af89f2807b001c01e81cd040606a2347cd2508a213ca12ac2550e9d16ce1b18daf06a733f42be42eb8be609dc78242cd859a16cc20882ea856321041588843055a20d2158c2b10576252219cc4ab1f860ce216cc2d906a6031c2a383e88bdb0f6444345eb837e2cea0e0c477038235dc6e144f389e612da2eec34b1fdd176602589428b0f070c6a344cf899e006c7ff44a598222b3c4cd8bf6892f125c67440af8936129405745658b8214fc55345618672352a279cd65032913762b3878a88a7128478f4427968a116c6174409938626ac156896c87df104c2088a0a871f1dec7bd4303860623fa1c3c71b09b9094e12984f286af10ac21385651d190d4e6f68f8c862304ec6d440d78a663daa00ec04b0f5e17b4410801d104e0e9440d831110520e8440f881d06a6035c7fe83f310461cd42bc8fa7103210240bc838e81af035c1a9c01d104e0c4441483a1103e0e9440d8315062e17aa188c81d06ae207c410801d104e0e9440d83f90bda0bfc1888ffd062e208c08f872115b10c461a9804b0156208400e8827074a206c1ab881f07f2035c18b8823023e0fbc672872106222d6c1db40d78d2a189434786a500961ebc1ab881f0172007441385ed19d22044277881902f2035a1a9c821003a209c1d2881b05fe012c3d78357103e02e41fc85ed062a0d4c34786a50dda0e1a1abc01d0742209a00ec82100961ebc1ab8819003a20a4229881b07f21584033445388a60e6c40f4453803a20a41ab88190bea012c3d781790bda1cec3a58586803b012c3d78357103205e440e85ed104a007440d839b103e34341b1861b0d4a36ba00ec357103214842f6804b0f5e0cec1d5801d185620445878fa70ad5007600e847d090e3ddc4008f9f08a50d5e410881d0bb2141c40f839b103617742eb85ed10261b4c414848307f20d5c2ac86930e0e164a369c289050e2bfa2ecc5d91d4e20a22ecc6d3090a176440046d38be2208440e85ed00961ebc29486f10dee1a44356835710360e6c36946ed86c620921abc2ff07f20d5a127c24f031e37b232bc28b163d17b62f6882700961ebc32b880100ba206c1cd8aff103a207c41282630172141c1b183890d5e1a9433a86ef0eb215f440c82891051195e2f688270bb33c94229406780ce1d62229c82100961ebc40a845304c60a2c14288291032195c3ac88230ce61764356839b103a1b4e412881f0cdb0d8c6d7445382662084680882308a619b441484ad1b32206c40e88251d5e0fcc17f86a9875e317a336c815104200742c4865710320b4c172881315be0b0c2ac8269102e387462044539042340440a801d0cda206416982e510260b0c40b8e1d04321aa441484530ab209a460b46a98b9a16aa336cd011046205432b8ff71051195e02587af07ea09b43ac866f0d8202b441245ed9042012c3d783a5103601744008dc91032176441185ed0cae2c7c41446579042012c3d783a5103601744008dc91032176432b881510420e9402587af103601744008dc91032176441185ed1925195e411856f00961ebc1d2881b00ba20046e488190be60fcc0bc826d022a0b8c33786c10e060f941a387468bdb012c3d7828b105210b440945d980961ebc0bc881b10423404131828b04fe20a440a881307f215c42ac8e848b0f20041368f251029114e2e1858688130ea43d7801d0bde31fc16983ef1022206418a866c871f16b41d487af0742207c40e83ad104a0d8c20486d30246343200ec38f1052007440d845307ee1764411445388a6209c28988110a22207c1d487af071e20a400e881b0a0217a42ec88230ade0c5c3988c730d521abc40a86c10cae18941f286fd02ba063c6868ea500ba20022ecc4531952209a229c38f1052007440d85010bd2326437b86ad00961ebc2ec894b0dda3b621c7c01d0eae012c1d5804b01561d5c00e85ed0bd20e3c40e87190b46114c7dc871c8e331d9c28e881100961ebc3ab882708fa30ac38c476780961ebc00e881b0bd20174400828b0efa169a397c0b91a1a1cbc30d4757803a206c2f485310b463ee44ce47199d4e2062376cf0d104517ae39f8822803b00741d28826803b20842f485210bd6386c1ac8d331e86012c055881d003a361c4098e3d164e156417b45eb803a208c1fa839b103e3d0c40e882506c62fea00ecfa3104e20a42f4804b0f5e16a41318289103217d40bc87590ce619c431186ad0dc2012c3d785010736207c40e80b90712007429345d9903e147440880b70a3a204428888270a0217a41cd86c31036208c64c82070de2063c381875f04c61c6440a826910251586139881289f3132c7ed44d3966e0d2c559447786b63a7a111c223044a006c5c0444f805a3b146fe43a39e7a1ca21cfc46f06b63f92054c04b01510dce0788fe08673070c0df8194866f08d477a433383f23802188c52f0ee10ade27d80e8856705d40498150855f3d845f742a18ac22f8a0b8cbf115a20d34609416f990a2fba0b5c039089e0c4207acbb306862b1206ec2af0566239415b40db985a2d7a067c5d90b29012e0258e3b019e3a1c63c40cf819e012c0b781310f3a38ea067c04b02de04c471d8e39009605bc0988e3b1cf205c42f5828b01ba322466a8e4b1ab6) (q (ReplayFast.packedGroup 6 0x3d5c2c5876a85ab2b4456a8ba085832e3455e81b5177d075e01081d70319079e0de83570315076621d81e70b7607620dfc1bf18c50ade0258b8e825f056409742a783a2160211cc48905d508ae406809110f508361628074827f2c04181801c818b074406282a7027e0604010819f0419084631c86ba841308e43a3420580961efa0e0c00f002e1eaa0ccc45d191505161ef814482b3356c10481c114a2056452c81b308fa29740c78d15038a286c0cc8b2f14e2081472682d483332974016815914b207042218a510332163452b86e7045639e4340874b0611025604a80930039056602582110382297423e8d1502b202ac5188a6d164e2e3a0acc159056e2974536821194a2070452e844308fa345450d80430ee908260ac8a30840b297475f8fdf14d9070671d8a670f3a38fa0d1c44312f905663778e3a828b0bcc72241018bea34f206fce6b013a01a4102409b9a4a0adc6df408b869e303202fcfb7040100f61a7879a8047012c3e1400b8016070c6928bee80172b3c06f81c31a4a1e74011800b007a30341a58ba4807b17342d081c308a20b9c48e826080171e740e18e3b0b0e004c228800b028a3052005c587002600f40e182c101be33040f4800f114234941ec8449181a0d2c2f3800b180e1c74670854f073e2d3a01ec1c311422c5a011c2c101be161c00781c3114234943ce847106362cfc6e1824500462d342698b1b07aa0db407085ff16a6106c67b865b0a2608c45958f8f0421008e2c3800f167e008c0e18cc103d2037c160803d00be306469288a10116080404d81c102b20db202fc34b07aa017a04dc5cd1901022e01e8587001e0c6c0e18dc30582037c66081e9004634943ce84510412068c04582d900bf040402f80070012185c04d41018c1a182c664861506ce040216cc33b02b20b643f2408b88623d8201ec1c31a4a33042c3800f0046037c1608761167e11c417681e91142022c3888c0d07aa20042ff81010832107431385f7195e011401e8baf17ee394c38e480181c22f023b0c1e90e2230341ea83bd0d0618b430c8eed02011c461a58c0c8863150c5c242c18f3a2daa07dc4510386168421840df8f3a2dac2c3800f038622846928c0d01be03ec1608ab315b608d40708b4b166205641cf893e858308d40708711199219fc6388bee81f70b0407d44318ec23f2c2b240fb8386228407d8be08583173460a40df81be2f043ce81c31c76161c0098cc1114211441608c15058a3aea160c145189e05345a9414584aa15142e085ef0ede3f3a06fc1c31142037c07dc14d162d037e5f08bc1181a2b3c2c3800f0026070c2188f8f1982008c4508d25194620040a2826302ea03440498a6f17de29ac5d78b9f199a0bb4021867902fa037c07d80e302ca301c3398cf305ba0b044a8480187ae2fbc5cf834b08922aba246c3d909191f9619d84b308de05623ddc1b50c41146e0e1851a8f5b0df42a546ff837a2bf2321c1bd130d158e1a681b51d35152e0f88444899f152c6af4445888a158a148c58b1739041e0a6802b01c214ec1488d17020d123629d8be50de510f6609853b177d0bbe7a184ce80c3010c0da8029069a0bbc27280608483090c12082631ba108fe1328219047d033e2e980ce864b23ac55f8bc717922f3c763804508ca0c92079c04b01e508de765848c81ef2d9c22e8b5f01ee1bfc3408c71156903de3d686430f5a11745af8b6707a610f42c58553069201942ad8237084214e407b47ad88ba2d7c5b383d316b214ec5e9464398b62d5c22e8b5f16ce0f4c21e845716d6162c214855b0a722d94679828f0c962bcc6cd81af03e60ddc6768b6281ef2d9467080f7048a2d543218ab488030f7420047578986009464343139ae20c4c00880131b1518ae070853b0c551c8e6ad8bfd06ee2fb236cc04b0bb918c60258e588c070cf43ab4469823e3cb423445e786961c8a2eec1fb0155131e01485dc81df179c0774389895a0e2212ac5e904a90a6e2f3829a8547131c1514469809611a22cdcae90c05143e21a897e81df153407743898516314219ac44d0b350b4e2bb85a882db02e409d8363056618c435286cf0712176c36c412f80f2078a08dc28b0b5504666e48d25023103d607a8f5882333e243d685350a1e2ddc1698511025e04ac648811902361eec6758dc91a7e3614173852111d61f940b68801111e14d428885211b3630846848cf91e7e018c22f83351ce920066cd888f1a1233e40da8969076b07bc5c5416d8a4220044a68f571b36223c0b683cb07aa3d747398be882db0ed45548abb02da2b0a1dac3b5036a25a45c5816d1725200676d88768fcb30445678ba3173e2dac22f81b5171235343cd43b5962a2eb41da8bec8f773e243d68ca90a691eb61748edb1f1500e601c8d8e889f1eb400e8f0f0f750c1e02587e6811302242fb400b80560c1c341862d0016113a3d7c02b01420534005c00b0201056e676843500f6056a3bac1b505f517ae22885ea8ee30d342218061000e2dc23b3cd1315fd1d5e1ef89ec8e9f012c593455f889631142af84ae8e972a6c51f4747976a2f8c1178bc48e632e4456080430e611cd619d8c1c8e632b045f08bd51646111c17d4239934208b411c8bc28e37012c055471981da3222377c04b18c90b5e34e819485ab294416a82d705a6295c52d82471006224a321c1b50c86) (ReplayFast.packedGroup 6 0x249c14f893c88d324ec49e80f712660e6c49a82e900961f3c14288810b6624e211cc179047103de23480f7023216022c1c04b0f9e20b448d879f1271160602583aa88d324f407b8927126617cc02587cf02f224d405c829f05c619cc31180d5012620b207bc93d125a11a41fb8937023e1c84499839100961f3c2c08927074224ec2418d0104c61d6433886e10a4a136c3918fc902b203da2c0c93d125a11a41d083f7126e047c39083910b020a146804581926624f4496893b0906012c3e78881096e01743918eef0dee188c06980851dc50e4608f838d0722029c0b94565857a20b2234c46908f30e8449d4469925a11a44938dc90a4212dc23c893c88d3012c3e7892d127a019c14fc2731235074623e806882870aec48d40c181823e4414f900303a2050a0acc15908d10bbe0ac82ee82b705640ad40fb82b203ea2afc1590abd01e60ac8078884f0564213454f82b21592052c1590149094e0ac825286e705641b9454b82b226c227ac15909e9151e0ac8c1e8a7f05643a1453782b221a2295c1590f1913b60ac8c4889d7056456f43f182b20fc20a1c15902850cd60ac833489cf056457d44d382b214aa261c15919e112fe0ac85c6897b05643c1412782b2049a255c15918d112a60ac8c6e892305642c1445d82b21672222c1590e4d10f60ac8b72886305643d4442b82b21e62212c1591ffd108e0ac9000883b05647a7441982b23b721dac1590a7d0dee0ac8f8286eb05647cd436d82b23b9a1b3c15919550d5e0ac8ee481e30564078433782b21c0218dc1591a250c2e0ac8cc68607056465f40e782b2039a179c1590bdd05ce0ac817285d70564790854685b3168c2d4828b11b90b567c38c3d050615ec2d442c18a0e36cc71a837b1b5d08ce118823316d90a9e0ac876684ab178c62e422982b212447f9418b8022062a10ec1bd0306060415341d380961f720d9c17502ee066e02587e28317006c0e9410989f638b4084417b875212ac4a18e2c8213056427d81090a69052e254869e81d303a45b44149961605345ea4117841202c2083c95112de25ac61287d481ef05643c6871c81d303dc5b640df82320a32034c1af01d2349469a810700d22c547258b4900663edc6908c11175a38dc21481e909860b54377894d09da33b43914069820e03a40d7817b15e201a404d8c1080d3062c5d380e9020e2e740218a6514d206bc6928d35036600a422381f10e1a0df433c86830cfe19f464f862d0c321b7c3758c430f5e25346858d9308560b543d68d1909d608cc20f8423097a12fc5df855b113617c4122819b1966186404f8b6f01be02740a4814b0caa194c03481650bc215bc08b418b810a041c07481af1a4a34d40d98ead18221c3433c8659031608a45d68cf9043908a60d781850022061c2148ef1129a23740838c5b03ca0b0421e8cd1051e3bca10ec70d0d0618641be80291cd601743ab418b8e1a19f4375837d088e07a40fa821d1759041e07481af1a4a34d40d981b508861c1433f867d0dbe1bac083894d1de23ac46c981e9173e0b540c5896906fa34642758423090a156a0c5c1070dde2532083c0e9035e349469a81b30e0a19f4375834d036a08a416a810715fa392c6cd8b491a422e7c5d38b8b03d208f42618891090a139a083c22905aa03a40d78d251a6a06cc38286830c32184433c834d088606d40c582d9174e3ab45cf82eb00aa2d2c5c6825501c6041c5bf8cf31d922e2a12ac02905da06bc12a817d05e6061a175c1af1d5a2e7c1758255030e2d2c3b68b8d000e316c1da8b7085e7316c5c542eb80121db216cc34d088608f40a68b38831703a40d78d251a6a06d41be8379173e2e5c22b84cb031600441ba422981d206bc6928d3503661c1434186190cf2110c0da845b11ba3edc4b482291732038c12a8ba7029a179c7ab425583d200a417681fd03ea2e7c5c5837d02fa01547354229835e38dc0098fe0836706cc4a683d51ead06ce0d78d9305aa0f4c7ab417b836e06c45ce410795de3012074c1af1a4a2b0c0748ad11b26253408383d51595041e56681af156e06cc578810701362b3a083cacd035e03a45688e37006625a446e81e91b2625346928ac308860df4386867d0dd6041c5d381f5043a2aea083c1af1a4a2b0c38686830c3218b41be88dd03d21eba074c1af159a3494561855305b225341ec82eb002600cc4b480e9159e0df4386817b0cfa108c29b853b0a721bac55e8ac904520a3c3258abb16fe2e9c0f88d1881d30564566855305b22534175803312d2004c00881af156e06cc5788d2515860f642218dbf1d5a07a407481f9174e2aec11e814d020e01ac55e830b04aa0de4563852f1b2d05ee566855305b22534175803312d206bc55b8d2515860f6422182ed08ce05ec1be870d0cf219fc33e86591cc6109436f86eb1576130456382f31a86061c1478337157a316c5d3823d0a950bce0f482f285d706bc6928ac303160614214845703d22b3c1758aa903ee2aec62c837719da2b1a175c1af156e2b340c58457159e06140f48d2515860f64176846706fa1c3433c867f0cfa1b7c37582eb1cc62aec179c1f5174e08f422242eb835e06140c58457159e3494561837d0e1a19f437581e916650b660d78acd1a4a2b0c16a8ef11d6207a46ce8acf0dde25a41be870d0cfa1bac59981af159a3494561802d133a))))) (q (q (q (ReplayFast.packedGroup 6 0x297c206833b1f8510f6226830b06ae12d21f7c411082621d41f780930ffd10365198d5b081a10f4521839b082a1044435802b029a173453c443d881a356c519804b087a2764521885101fe257221ec411087a024c42b443d88221fb2206ca5f0d3a00aa1aece5106ba28a21ebc34908860c221e4c44306923adc18443c38daa0bca015cd5b00550d7620a84131f4900ae0158a5e81af28645278a47065a0ddc001402b81ae29cc1ae8a270056292c1e183c90bda19e42fc8d05065a0e3454643c986820d34546839f154100ae513802900562a8c539840d06760d041a68a8d154211bc38c8a9d079a0f2454a838d07ad10365398d6b0e322a721fdc029005e28621ecc33b06960cf45148a21071a11bc1ebc07f08790e7e1c6839f00fe10c21aeca73143a0f4c1ae43c3805629cc5518a4b152a00bc1ec83c881af035c1e18a3486bb104c1ae43c984ba1a5c57643c381ae28ec06b8a7308260f4c50b835d98e20d2c75b42378096375a06bc23706ba035c1be83c18822281206bc0d707810d7611b80d714e60d741cb83c307920f5c7e18a4287933f0c54343c387a60f64525839781da3ba21aecfc3078600b41e98a9d06fa1bd2189c41508260d147d74237805608dc54580d71f8508de06b802b14e611240168aa307a611dc54c8313046e2a42189ca7307a6104c19e8eb70de508de20a8411071a28ac1a589e681af00ac1898237151600b406b8a9115460cec0158a7307a61bcc33c85f907f508de19d802b14e60d641ae8a91154a2a8c72884650882162c2fc86e3046d0da620983fc86270e5c19d8a73082a104c206847914be0d745478aa114520114190868b0d121ad4365869906d22a5c25e8313079236546b88a9e86270d747d98313153d12f655084130eba0ff223cc35906b62a22206c397081a0d6452f440d94e60e5c2068d5b15011036531858b0676104c7d6439794e600ac20a8411072e0f4c551837d073627fa1cbc0d7005a0cec0158a730de619e42fc839706fa2a441fdc32d14550e5e1cd8103882a10444ff40d7867629cc22484c500561054208835b072e035c5528103152d0e5e0158a73082a10441e9839681af29cc22484c5005a00ac20a841101ae0e5e5518a9502070df41c689fe80571d3c015406f950e01961a28a1e80573f0c52f85d908ae0bc45398e4b1f8600ac03283970a7e01bc51d810314710e5e521806f14590bc62978518820729cc1e98e4b1f661ad433f840c80df112423b83d314c501967e183fb0bb2392c5398413146e2a0c0168457152a0f4c06b8a970a66157c2e785191c021714511831b14f62954488834b03d623da015cfc307f617647258a7300ca28cc015806f15060f6454a80d788260e5a037ca731c9617641fd8fc314660194220847914bd019620982f100ca28dc51e844b0a66035c74e8fc9145e16240378a3b0d361b2c1ff406585e2019454b85330896035c28c84c91f920c6c2c48a9514ee173c11d810314f50bc61ec83d7150d0196032844908ed01960368a890a66112c20a841101ae146425d84c91f920bc42c4831b0d3629d436f823b00c911e61ec847687f7132c2ec80d714e6115c27f8a6914c6162c64e83fb069e287223bc3791f561a5c703446988921bcc688867b08421b92206cc71142d0fee20a83a113d50f0e7d88a8487833f0c52f439786920fec3794103882605341ff8db702050d9601684471d110cb620a8413008a0d04190425d86ee0d92077c5e301de0972191c6a50d9e0e2c2ed840c83771c8c57141a7883a13b41cb83ab0a263d4406683c082971d647948ed8828705e462941259b6204aa07bc39b06b61f2202cc0f700961f3c09282630512249c0bc805905ba0aac0a1405980b224b402587cf01ee049414588810512249c13186730c461d4449a84790cde191c02e84870375050e07b812512360a24493882d05760164496804b0f9e0a2c440805d1581049607b8ea7024a220407b81430b5234dc2bd84688287012c3e7892702f2049402c892d1102017423e882d123609c415d82dd0cde191c0dd412580b224b407b804b024a233c0a5893b015624cc09f84e5028611f429286f70c6e160a0a5c125119e3724493804b0f9e0e842b2893312721e8449a41438b563ee4442412581ee04940a5893a824b20b407b8ea7124e17d402587cf126624e4049813b028620e202cc3a5127603dc753892700b20a2c1418881123e246c092893706561cfc2bc8d0f065a069c23b8068824b012c3e781790bea098c171866f0cbe03dc6358e291242063c034847d0b3e16f4389850105e501661d2893b01ee3a9c49385f5097a0164440873303021a9c278891b031e396c48f82650e7e0c8a02cc3a5127603dc75389270bea06bc02c8069031e183c092858d064724dc02587cf01ee3a9c493817905c62f245e6866f07be197c5e58e29078613da02cc04b0f9e03dc753892702f20e9425e894312760cec23e835b06ba16347598713157e2f445e48bc70a0a015402c8323088e10ca2c6c271123513de5bc891e89e33b3c5bc44bd897a03dc7d182d8897b03dc2f185e9097a12b415344bd81ee178c16a8389110211a64178068858313dc27884bc853f322c1af40f7853e0e9407b429f927611a4493804b0f9e0a7c3ac86730d5a20b407b891b0576012c3e7839b12660b0449a429f88d2) (q (ReplayFast.packedGroup 6 0x1c4c39d866f036a37ba08dc0ef1012012c3da83a50742214442e805d023620ac27788490ea2186c09186a50ce206b4193c271106906b602587b502f202e417181ad0bae36b4430411b874221741d2885101de202408d829f8232212208dc50b00961ed402e84a309c22c9441d40ef85160a1c424832701de0e941d0874d067221442f1811b06f63ee447540ef85160a1c4248327053e013c1cd81a101dd013e145804b07563c5c39984ad11b204c434e804f06bd0a7e14f804b05160a1c4248327071215ac1d5429f850e212402580ef07120eaa0dcc2f505d22144432804b0f6a09f41428f03107620242b8805d053e1c2c32481b9031e01a214fc483053e336a193c5791f4e08542d385a90a860cdc3bd426d9092097c43383a50429097e424803980961ed408f803907420e9442e885104be06b402e812b10123df419c899c84bf098c136825f1075019e139883480733404432804b0f6a098c01c839b10a2019c14fc3f910bd00e602587b510ca098c3ac86730d5a047c42e8ed91d661c3c18a88511c263a2c01c812a842b012c3da88650e7e0c5410a882b01de142405b885d053e0e2a10ac73f062a012c3da8865042a217476c829f9a021abc1318550842b3e9c08f851d0a7e04aa077c39b10a2219402587b502f220ac284875b10120a2c5f9883b106a0994040871308fa3fca040c39b10a2219402587b50eb219cc33886230dc20204415875b0cee1ca4404834f05162f32040c04b0f6a21943ac866f0cbe218428e80cb01020bcc7cf883b022a3a52040c0cb010220ec141811d01dd0206065851d00961ed43ac866f0cbe1b041cd88611c52063c10a829f01020e6214fc85110c20c546ef83f310bd06b60bc80b90e76343439b85d70c36219c3528e110e7d05161d2885080e7024c0a1406588ca0512018c4e71abd00ae018802b0672315c14580318056019429a88f30056019429a851119f638b43ca8d8500620ea472c86ef035a01a42d1829f12f623ac40388b1111222bc07f807280cb14c46508327075214c40158e5900c90c9e2618194853f0d7c22c829e864317cc0a141e5837a183a018c031075239f2018c32100620d6c2988e4103ca10946994031864200ac193839d06423fe401884a6864f3dd429a43218752396218fcee11d3e14d20f2c5e30af202920f0c1e103c90b662f482d88627234400e88ed1202235c2d288fe860312b4724416782ce06a217ec0b702850b461c983308007000c168425d800612e211bc0030c750596001816482b7000c3024103800618ba07bc0030c81035e2e182f280e72d7c5b1837716d501c624f85d080df114c7cf406588a6134a01ac77702c215b2018c02b0ad21372016c3c717b500ae01a852f005600b42df845c805b00ac2228194805714cc5ca400394c600b40158413000603dc01783d5006201940378a29069600cc768806907fa294c36680431cc901be032802d005600cc0e18e3680cb3a0c0014031800603dc1ea802f08260f22001c003005a00ac01880651486291422c8359198900c6016802b00de150c5208d5700e200b401880ed19aa0082038c07100e60d9a037c06514920fec50c834b08260f1c1fe841108261b1c36586b10cfe0ee420d830880cb1bbc0164005889a0bc44eb85bf061634a2001c00314de392c016400381ee0194002800302060194001844709b60014016832d0bf219e40378a9d152637ac03b8237149101be19685f90cf20194016806f1bd6056c38c80d6820700b4512815b144501be016815b1529019603284c500dd000e20a8413088e0ddc12e80030d0a0c8433c8f0881ef297c032c02b08b2322c0164005805a00ac7278065000a2a1a032c005005a01941e586ef01ed0196002841302061acc36482fd00ca0ff217ec1030d661a1c016802b08b23284662833b06b9040e002802b082a10442098fa907760ee40048421064e1a2c365836906760d141a181031876287a081c02d1486328452640f7805a00ac7278a42800b1054208841301ee0f1c19e810307760ee400283128207105420986b30d6a1a1c33f831f0642105c37d40f7805a03dc1e786ef149503de07b86790bf20c0207bc41108260d241dd83b9000a106c1848341144d00b620683ef01ee040c17e802d14960f3c7d483498d661a1c180c32d144d00b617e80f7020628cc206802d082a104420983c7067a0c041dd83b90627002420d843306410c0620680f702060cf417e83c7146600b420a84130d661ad4343867f1d520c7a17ec0f7020600ac180834907de10345248a9d07aa0c4c51240f786020fbc20682fd071a01fc36a8431085603dc248410382062a321a4c07b06e5040e20683ef148a0f541a48301146600ac1e0839b074a0e9c1bc8a9106fa040a1e0c41113dd0d26180840d06920f621bcc94309f10c062068a3300560c0423c83c0860328cc2068411060212f41bc8862897b0fbc20684bd148d0c0601585cd07de132c5ae8a330056172c1808a4f03e21322265c40d1466053453e44c987de28cc206802d082a291c3098a4e86030fbc2068a33082a1044048809313fe0e6c4ee8301099205345238ca5149d132620a8a7f194a29ea262c33d14c512f61ea8a9488f30de41be85cb15310fbe51984150822012c1f787fb1f7e21aa1f7c04b146600ac71e83ef1d1611de1ca854a881b) (ReplayFast.packedGroup 6 0x9dc46388c305722f341f988b30546223215cc22b115609dc46388c300961f04141888d1132045415188b307e622ec4648093027617543ec42a3918603fc02587c1073622fc45d816d119109de461804b0f8222ec464809304ee0a8c01183f911660e6c45f80b902da0f541c042a3919208ac45588c31f4e2b845bc888d113209942d2427780961f0445d80931192056446182771f4e15e41778b41111a0d8c07f88bf15f21b0c29f4277919204ec02587c11176024c11588ab004622342f982730fb108ae76d801d04560afc446422b80963b6c0558ea70f8208ac464813b0bca02e445f839b116612dc7e1888484df22e413b8a08829f02446da82bd0eee19cc0b086371d06053a033cf8b09f6019c24a83391a4a09ba033cf8b15ca0ce47ee84fb0b0e114428d88a10022004c3b781e11e8211b410085b91bf610640338cef051909be0a28149867222820a2c5cb0b9a15846108f8b03d2002c22682010a620ed413785e308da051421d8d5d067612ec38e8c87007205245af426f866e0a8a09ec13d186900b65ee802d17a9084623780f283cf11b4079409583ce003c3d3401d803a012c3e58095120605d44858211121e244c137839b120e02e41b180d50dae102a137c21100961f2c04a80ab1216243c48983af11f20fcc0d38b4684431d4c29f42119b0e2dd402587cb11e2084448a82d511c2236c00e81750572099416e8673012a1b6a108c8f1065a007402587cb1226025409d8b511071030606085d0812b0254048890281e309bc3e28220819b03340784151842205420aec6c50c460f8c0b1815d01a902f62cd80bc846708cc57b419f9a4e0dd2010c021033e1e4a1bcc3a901550ae615d82b9003906262288f8b031213ca193c2b5064d0dde014856285a311cc16841bf88a206fa1b9c09102ea359a170c5e911a90b0e2218ea281870aac06142a3889a153a0cbc1b5032d0a5626682a284432b9c3ea41c9813215643e24099812a1f3404c87b8809335dc0248dec804722f4170887d044223342728023116a203c04c88c501620a541c182bf0d46055a011c023117a072444184ef119a012c3e182e110fa139440788cb05860e6c46042c38a0e02e414b85d3130907260e483a70f8507260e483a511990726170887d00460b9c161880f0392227a170cedb00450a56058880f01fe2312011c8ad044223342fa880f02ee0a541708673004622f214ac80f052a22b2011c7a50045088640788bd07521f0c11083a1118202e446288cb07020bfc1d288b486d313ec29a421184220f6a1aec677069e0e8a1abc057016a193a1a4cd9916390d0e3b98f62867f24c4589433d871a01fc36a8431092105162988144866b02c44df82bb10b502f656c80bd15b90bd617a871c8663126c19a42eb88a20d5c25840f185d60f12066c0cd01e10cb62f985f111e106ee55681bb069e0eda193c1391c3d0bd665e84d70a55020e26c8082859b0b3463842f1869e1882166c6830c22131a160c45108de06aa153c1fd19610a7e08e8ef681e7112c0d540c18b9603042e780f284df00e43d8801c8183173c2e585c51ac20ea406080ab0e9e2e3c58340c18b8a0cec13780c108960782060c2a709fa0cec5e680c114c2306a060c29f09f617142118537072603041d542a78676115422b833f05e2108c14fc3e7026109be137833b0b8a112c1ab85cb053e32d427a429f8b9616ac22a85cb1222012c29980ab16420efc21b813f160d09be2e585aa84db304460a858b1819097e1cd83c284ab11c419a84ea84732f645ea837717c108560fa8b02841f10bc21481aa83c30d5c0d541d58be20b320dcc5d90c9906b61ab842b06bd06ae25a8339095d046e08d80370265046e19c8d4681df03bc28984c301de14cc289806f01de127424983390a2606ac19a837f18ce075408d40ef8a2603ba090cccb15c204845878d1c8317062c6114145867210f208dc49d09260a9c0d5825509aa0782086c2ff1e2503be160850c80cf083c0fa82e6808f1704179403980ce06b40778047101200e4430856f07521ed41d2885104720a7a077c067007221840d683f70289019e01c8861035a03bc0d68589008e2024600886500ce00e4430856f19b61c2c38386750dc2043442481b9073615f442e410d80ce1d6410a4047835a372442485f300ce00e4430856f00961ed40bc82e30cde1c0c02383a510a20fdc2cc86c102360d1c6ef83e510760434760411b835a00e44308dc91092011c1d2885107ee019c02587b502f2046c41d827f15a5046e0d6803910c20e9442883f7022a046a023cdc9109206b401c88611e4a20ec02380ef87ea217a023c03910c2019c0d685f300961ed40bc82e30cde197c6e28e290e0621943af88510ce21b8433986ad0d8215bc74285991bbe15cc29d844101ca0e6c42e80ef017236bc2938143098201b4012804680cf019c17a884880cf019c0d6403984be0a7c01c81ac84bf09b40d681b904bd09b6136826f19d620ea137c1ad04da0e9443285f1073621742c485711b922024600857d04de1bc441a885f0e0615642ca421580961ed20d6c08110cd046e1d487b507421cbc42e40ef8f6a21942fa873b10b90206077808110920a247eb8afe8103046c0778809042a06b442e8327010106b608d821510c221942fa804b0f6a05e407788090a0e243441d826b1e96))) (q (ReplayFast.packedGroup 6 0x19cc31b8170806b21c402587fd01360074048817512f20afc36d8673026e274c16e80350136099416a8998826f026c078c15510e100d604d801d006a37244e94035942a21c402587fd0be600d204dc09b1db6274a04dc09b026e2fcc4cc826512f1026e16d804b0ffa026c508815f142a15bc0b4866f0cbe04e405b80f100b104e60af8a1502d219bc32f867301362844165804b0ffa21c40ba8f25133204546e28165042e04d409c8269135d057e145809b1422012c3fe887102ea25e415d815f0e66126446c8d27192e26641348115135e093416e415f90e225e415d809b00961ff40b88081009e18d404981a102bd026e04d80fd85163fcc25680fc8137361c07c8a1502d219cc31b887100961ff4509809b010105c6438804b0ffa284c7c9808082d317cc4388f2312f10556040801d12f20afc02587fd0126284c09d804b0ffa05d40aa86350246179406980b9141e0e6c4f8805d1b9208aa0afc1231bee016209bca1504e625e2078c04b0ffa058c05c80f1141e2664245824e81e302dc05c8059165a283a06dc5d30bb614a204dc13b056500163a7809b01b6001206ec4670345001622b804b0bb213fc2e780ab05ce1d3c14a850f01ba2c245da8b8f01e200147558232800b1d3c002832c825b02bc18c40fd85161cfc7d389111fe6150c2b483310a2a0c3c770408184ce05c409b812d0102016407e821d081103f60b8812d01fa04dc0b482c5135600e40ce8a0902e2098c13389c3039205e416e866b0cc619cc356866f0cbe020402c896d03d20864710824b02be063c0bd836b03162ee20b4c12d02e209fc4c9826304ce270c0e4817905ba19cc356866f0cbe020402c896d026e05ec10e8bb5043226aa07ec27f132502060e4896d04ce270c0bc817104c6020409681af0f0a1e1c01c82bb05ba19bc339866b0cbe1ab4331819d141209fc4c98571043605a407e817b038a26ac125821903262af40af81cb1cbd07160b8826304ce270c0e4817912da00e415d82dd0cde197c33986ad02f603e469781c482f704b40b8827f1326072413181370102276410b8ce11b8a280c6998e8b02f60c541948a071db227f20e2c269026d05a60968171039209fc4c9826304ce270c0bc896d00720aec16e866f0cba04dc0e280371d9e0db40b4823f135609a61628d54838b04b40b881c904fe264c1318267138605e44b6803905760b74337865d026e2d74162823f135506760b8828b025905c609b8fd702e204dc096826b00b2012c3fa808113b2270c2ec8269140e06747598bcf13fa12b40df8dec833b270c02587f502f204b4040813713b217641348a071e9619cc356866f0cbe09ac02c8bd1157e06bc23e843f038a356c0c7819d178e264c17d8e29008a280c1928ed9065227f2135c9c302e2012c3fa8179025a020409b85d904d2281c7a586710dc214242fa852900961fd40968081026e17640b88269140e14244e181791e9619ac68189710df909a60f481af0a420ce46ad8bcf17a22f1c27482c282e302044ec812d074a3c9461f814f8736013a09bc039026e281c47f812d029e05c414389c282e302044ec83a70fea17d401a414f826e281c50485f1007223fc04089d9025a012c1cd87f5027e27f405c8a05006a04ec4e185e5055634b209bc3a90fea04dc47f808113b200e409f817504ce270c6be82dd0ce6188c06a80b9073a27f209bc137138604b413d828713262824134896c826f072409b8a0701020e944ec413791fe00e42fa817904c6053a040c171140e099c4e185f500961fd401c8081006a23fa040c17104ce012c0408039140e282424189c30fea05e42fa812d026e098c13f82e30e1e1c4c4b689930cd627f42ed85090cc601641938d9f135504de13380811412270c4b68273179a0fdc6808a02810325b40968bf3132605c402780810516162413389c300961fd40bc8a070bea1e143c3826505760b8c1ab8bcd0cde19cc32f86370c461b6c09b8087011e17ec36483ff1c52063c6f6835d00b1099e6e4812c82e305c432b812c82e304b46e489c3141217cc19c833b02e20da41d08ca91e6e3f0c47541718072270c1d487f511fe1ddc05c83a113f904b645c8171025a099c75389c300961fd4486899304d60e941cd8c61140d099e09681711172012c75387f5138605e41d2839b121a281c4fe89930a0e09ac7a587130cde06d40e8865f130e38a439f8a02825b22e44ec812d00ba072602587f4825b27640b888b900963a9c04087f5138605d40e48a070756121c3ad85f500b2370428e80cb1bda23fc0c78dcf12b604b47bc41c982e23a9c4e1804b0fea22e407783a100b227f4251840f132505c645c8a0902e20ea43fa81c913b201741d089fd017204644e1826f0e6d07261d281719706012c0b889c31db61c6c09f8fa3162905c602587f5007205d45048a070be22e0c45c826f0e723acc28489fd00b20e6c6f689d9031e01744ad40db8b96115427d804b01560ce414582ef04ce036c0b8888501e204fc07f81c90071099e22a84fb009602ac19c82ef0a422e3c0d78c2116162c54554844304ce1bfa196cac117be0d3c5ee42ef89f63aaa15ecd2709510ae61a68cd88547116c7db4277868a1a3459a422b901a09dc46382a3004615bc46183f500961f040ba888d0ab208ac45582bb04e6165a151c2a3045622ac48686448547) (q (ReplayFast.packedGroup 6 0x1bdc09689530736253c28b809b016104b64ac821701f719b44ab40c5858a16e406240af96060b5c66a8b45015e06ac0d440af8466014c0c08ecf05c1026e4ea800504c60cec02f82ab002a0a2c14185c9038a02bc0d3809b02f20b7433786730cbe188c05e8d5f0102051441b880b10da01740f080d3041a04fa05ec0150676017c2e480af038a335439a409b8676069c36c82ab013603ec1c3809304d602f207dc17513a2229c040813b00ba3632057cf850ea60c6a04dc03910960bfc427833b109a069c1f986a880bf005404d8005012e017c05785a28137017c00a80190259017e00a80190ba216e42da837f1ef616dc1c7878900323e2c22882550bd609bc38f8d74802b159c2b4809b03f217042e585cd00be00540e281ac80bf159c2b481cb03f2172c2e6842f09a2017c07d81fd0312322c0ac8631157107f607d82d880bf23cc180805f15fd072e2e0845d05e615e42bb830b039607e62e085810efa07e422e89cd0e6507e62e085810efa11744a241cb838a349c06f409b8ede026c0e541e78afe0ab415d884483c3211441e826518d507661ad8068839708643c541b582ea09320cac00503d9062600282008183162c060402f805e0622092c00517dd002e002800a822f0864199410981f60a02032c34700c9006e00d81d881e708d431540c1836a0bc203ec57904510186223806080a70ce408440198b96001400c85a70aea15dc3cb827280331d3c060844b043203cc02982e70396030410c81bf022e112c23e8019000a136c7f4821103ce1c5c12d8fc30e5a000c4a7807d123206540bc8522822f00142e5801903c20822060c5cb0032001413981fd0b561d5408b4019800a324c22b80c1044e08940098019031a0a9c0fc86948183115c10c843509fe00142a485450b4e1534670874f05d207f47e180c109161bb46af4099813200e44828091024909ce0028c4684e30864033853484df08046fd80110b0d09ae02e88a2814b0ad44d1402d9c9e170431880a511de173401685cd05ce393c07d88eb0dde02fc697812b1aaa151414f40df957210c41af402d97ae2f745ea8bdb005a180a055c521015601c406f40cd82c6385a025c04b019902660258098834f012c0d3413f809604fa134c04b089d041e025810684cf012c2a3426180961b72125c04b0da1087e025898e843b012c3eb421780961f420cac04b0fa5060e02587bc82ef012c3f4416780961f6a0a4c04b0fe5049602587f88187012c3fb407180e2000a015c149074a0de476d821900560ea472c80c312f639f46c28f1f02ce06546448124818725ec1d48e5904320e84038831f11d502ae02580ab0185048e46e8c1481870e8408c87e1136626d408c8847129e26dc07f816d137502ae649826300e2012c14180c30f661fc43e98177057604843f487eb0ab202aa061c3a119260a0c13182db00e205e409081230be6030c19a86e88287024c429412382f201c416d827505c619cc311812313c6214c12689d8824705e403882db04ea0b8c339862301860ea40bc82db131e050c126812313c9050e42a842d1065048e216895e8187216c4f0824d13d502ae2b783f50b2d01c60388339043238b478f8c7f0306048a038c219067214d465483a91e863f0c05582db0cae1e2c06180710bba1c744c740c384320ce429a8f4319523f0c32b80ab05b60ea42e68545131e1c7411c86ef1a5e030a091c0ab05b60ea45c7865704960e8410e81230fe21ecc3f385f305f21fb2091c179042e050c06a85f30246216c3388f46843b1f1c47d8217064102ae6e48233067208641d489230fc214d4423821d0a2226cc049821f137501ce19c82191c59000e0398ea7137a216402587ef02ea01cc055858113be27dc049813b1a0227d41308bf3131a0454001856b125d09864fb8859006a08ac4b382710b4901ce42c807305d202ae0558261051226f2130c26110b20aac131817705ba19cc02587ef0f4a277a039c073137902ae01a896704c2098c42c80ff01560b1c16289bd134e273c16f40ab93f600d44b3855904c2012c5c780ab0b9a2c62130c85912ce098415d82bf137a3b6c00e4261806a259c07f8b5d006e042c7e180ed005901ce03989de82f705e40bd42558066161a127c91d084d02560de809480e701cc15d896680e7273c02587ef012637646ea892f017227a416d824b00961fbc04989cf00e605842b68f53003a367c4d34073809601cc3f7424d81261be2039c07313bd092e1318c9300f908fe10c85348467086419c8d84843f26d46f48da30df108760ba8179108d086600284fb188d085e05b80b91255083e00281e188ae07f467341cb83f23a720e4c3d3080907161a4828b1a4906ae2898255076a1de46c2419d86de0dc4214840683270cec19e88ea831731d472d4189846212320bdcf3d0a49027e44a809e82e3039410f405388da11ac25f4017801e005c00c8b7b00a505a607d813282bf150415241458f4a1d0207dc44d01f62d0c0e18fb7028904e6283813882ab02e42838cff1b7904e62f88528826f11c422881aa81e3012c73e409b89420c2a033c33b00de019c19c868e80cf0cec037820f0672019c0c48d4708a20b1c0098d6503c20a6c130406f8a6614c419c806f01de130c6a48d99032900d601a80f11db600d602587fd10e205d44e9803512f20aec115827105ba) (ReplayFast.packedGroup 6 0xa1400681b3020e0aec16e866f0cba2b0c13180f906ca19ec12185fd156e2b2c3b48acc80af06f400f847507ba0d7c23d8d730736014c02480390252098c1d2833b01f2238c3a4827d001a06cc08382bb05ba19bc32e8ac306ca2b2c33f86cb08060ff42ac824080a7007c3ce805308ea0d7c23d803703ca190c2c28c9b0215014e00f879d00921d3c19d8acf173e014c34181251d8e3042029c043004a18440348062809f162c6388eb50391012600f86ef0e9e388c38e401f803e01ec2a5401f9efa2734377801f000a1c7200fc049003e16047be84770e5901264e68053003e03e4001830713c2013c142827d115e26242c08651009224a2027c04f007204ec4ee4053803e2734094890d038a0a2c2c08053026a05cc06480cb072a069439688af1a9601a2029c9cd0512007c07c80bd009f003401c8003060e1f7c2fa86a0803f2734094801f009e08847f8404f939a007c145890d007204640d9800d04c6013c4ed89890fbe0b74337865f1c5203bc0c8404f939a02f400fc9cd0232007c3a9853f0a5a01cc699401f939a3df4055872d07420b447e0823e801b007c4e483a11382271c00b89b3009e271418b819b01720034451805d007206cc686861b0d4a0e2c2ef861f0d2204ec191815b022a0f844c18355121a12244e5401f802e26cc0cd809b002e26cc00688a3090e148402789c5139612dc1fb8c0a802f013c4e2808f0101003601c804f138a005c4e5856f0336020404783f51366007c4768091001a08cc1d08925138202dc18b86aa801b00e40cd801f11da024402789c50102023c4d981b3002e272c4e48483001a035430d86230d9e1bdc06d8311138d00364e4804f138a020404789b3002e272c0cd87650ec600e40d9801f11da024402b81db09060fd42b7816102c6003430f861d0c461b0431986f707c614941e88d6c801b066c05980b502c2005c4e580811392013c4e2808f13661d943b180390366007c476809100ae076c2ab85550ebe014c24183f50ade06bc069805b00fa1bdc64c80db0a06141441f863f0cc2003413c89c707661afc056407d812218dc0ae83d106e5015e24183f50ade1c24383862302ba1b8406980d507660ec464c852500ae016c05986010a061414271863c80a702442ac80ff057e076c38486370c4633d200fc04f138a0204047801f046606842c0401f809e2714040808f1366005c4e5892500a62724046801e80a7013c4e28081011e26cc00b89cb07ea00e41d0805313823cdc06383170ab203fc05d8bf916c209fc0574017802e26cc1d2814e802f013c19d828b038a01f415e801701b21cd200bc28b002e01f624d82d2802f013c48681c505160cec15e819f002e1cd2027c04f121a028c03e89b3009e16140cd89cb1bf23a94304818f1f2224941d080b7040e2722051c07d0242013a03ec04f03360e6c6fc89c1062a01f44e583a51e4a272445183531db102362ac80c680fb2434027c04f139203ec19c8ca9047d013e04089c7007204ec29081b3033601f449280b713060b3c02789cb0be2033c1cd89b30906145c10383f90de21bdc38181650492028a027c04f033501f607d8233011a27240d78983033603144e3807d06760e6c4e08daf0d5e00e40cd80b9059e1d8c3b281b30276343406a8103004a021c08980f680fb031407d82331392066c4d9807d139617c424181551382032c1b3810f065e029a03ec23300fa1602062c9c701f608cc0888039033602340d989c10172035404888ed1306020406280fc82230d840658cb7065e043e4e383670102043c0a080371b0d043e01c81b3130603f64cf8667018d01f628e8ded1aee0a2c03e408d938e020401c89c90c461bdc30d86cf0c3e1c0c34880fb130604b407e89cb0ae2033c1cd8391136632dc1fc8483062a164c06d808d06a1033e067858081f7066c040804f051a340207bc10f1cbd033e2c4808f138a047c01c89c702760e6c4e083a5139203ec2ac80f71146222c242857d0de21bdc38186690262033c7cb852c81ef00e407f808f138a056408f819b0736270405c89c7074a04b44e4874f03661d8c3b28f25130604c46c38667133e03dc06a809111da0b1410680c5031238f449281c707d6380c18a849681ef15c416785070276186c30e862301ee18cc2d785b10dee141c2938529090211fc6b68628811f066c1cd89c1017200e44e3813b074a272419d81b30ec61d941d780fb009a03fc4e583f50ade15640a883db011e021c35b86bb0d721af419186250dc20f8c18e8d0d0afa0442096c9c9033617c44e5804f813626cc026c12d018e0e941cd804f121a051409f804d026e33540e0413f874a0e6c02781c5027d05160c188a5100a03fc0a2413f9a9604fa0a2c16d115104fe0b48f5c825b0e941cd804f114604b46a5890d009a335409b404d8e7e0cac02681d8826f07141af8ab91eee10aa096c1c5021b00547ae40c7818e00ac10b8831074a0e844a8894f0126019c58a8885061a237a063c0fb073625644a78217013602c42418831129e254410b809312aa0fe4063810d1b322c5207dc21712ae25644a889530cda1abc31281b5106103d605c8296818f25440158959042e05d404280c712a61be430d86a501f5031e4a8802b025a0e6c10b894f013605646f680c7026e03d2096c959042e05d40428917016e035430d86230d4a)))) (q (q (ReplayFast.packedGroup 6 0x9c01e86110d061c14019403b87aa00ce6ad8b0a804f00fc5888aa9004e2c4c58a8041008a3b3401d81b9160e37c40038591036e10fc38a8032808b150c22d8b1315520d3c5858443008a2c1c76881bd012a003c3a48343160a03846b1823101ae2c22022c02707ae19fc365834f0b221012020cb13162a0d3c0138b19067e348c5828095160e356c11d81b708d22c2a01fcd5b16162c5458980f918420f5c33c867f0dbe00fc58c86830c2218b42fc813301c60eb45898b151552391c0828b0d007a06f404a860f07d236e446e8b05021208c4584403d962a01a457e8043007900fe589853917a500ce1ac8b0c805f00ac0e18ab1063612da016c71d0101005e0fa801680532e6c1488ba08017002c72780330dde04cc6c38d2f0b0e38dc1458b4501be00b2005c6ef005200ac01a81fb05ce00cc0ff808500be002c03a819900b2014c0408267047204740f388730496122c06385f105f900a60cc8f5c801707dc01981fb03fe32b4078886e801307c45544007959e001c01f869d000e00fc22d8029001630440048e61005e2f4201fc029001609b2004c00b00d22e7c608800900b900be2c88c0c8053001c01486ed178100a6014802f182900a60058c111ab62fbc004803f17a22cbc5cf8ec70cf617f40db8e4317ee014400386ef162e009401481a308c2118c20f848f0cf21964657803714d60e5c22d8c07008208545f08045178203ac0eb8ec2808b08b40b882e50526031c2fa825c8083001c58181e908b61bbc58b8037175e01ac0e681cf04060a3c72d818b1d860e34041403f9ab600245f780070dde2c5c012803700163044014803f182a364c76881af01ba2e7a01fcd5b0012002c6088bef1d8e19ec2fe80290f762e7c04a8bc1005f303429d800b1822356c0048bef1d8e19fc36f845f07a6156a005c00b1b320022005c0070dda00ac014803f005e11f40058bd10bd62e7c0d8804517ee0b04228846f0966000c5e08439048e059c4a0822d02f637244c0403f805e2fbc606835b17ee011402081af000e364c01f8c148083002c5e8403f800e0b3459e8b9e805f395400340298e222fbc19d800702d6022c60840078266001c0058c10800f356c56780091ab605bc23e8bef02662b3c00382af00522f0404a8b9f00d20c12014cd5b02de2fbc5b5800716963052003cd5b08be05bc5f78b6b1fea19e42fc802905da04cc5678027000e06bc0e880550546025458b8bc102fe03842fb817d00da2ebc5ff8e5300cd001e6ad845f02de2fbc5b58ff50d0618445678027000e2e7c02182b8800f04cc2a98d5b08be05bc5f78b6b1fea1a0c30c8611159e009c0de8ed302462c5c0f48063000e02842e68be08053356c0b78bef02662b3c5b58009005202540de8bc1007e2c5c1518d9b182a00bc5f0403f82662b3c6ad8009005202545e081bd08be05bc5f78b6b1fea1a0c30c803f00d62ebc5a5812303d207d404f814d17c100fe5b58d5b17de2b3c013809d03d22d2c09140299ab6117c0b7847d17de2b3c5cf80691e0d00265f78c0d06960024377871d007e00a460a8c710cf219fc33d85f90d9617f403780411822002c1cf8bd117ee163c69d40418b1603047238b9f17ee10045be4029807e1bbc0148e3d16061bb46038bc101ca14f40208c1100ca2fdc72985cd040101066c981af1c7a301c1cf8e0d17ee09dc5cf403f87a60f1c60a8e3d180d002601580090b020e145b58bef07aa0d2c099800b0256304425283e7009e0e4c0238c1480132dac5f783d506960024099800b18220d7c22f8aaf173e11ec0de8257025500265b58bef07aa0d2c0148077061201cc3418bf70c220d6c608800900c606bc03481b7130e2f441228251170e2f0415180e1162e024c2ff400997de0f541a58a6b001200fc02085ff012605d458b82370066014c36c8147047101de22f8c1117de11240b48c1480e700ac5f783d5062a01cc252835f070a1602039c02b17de0d0401483d506121a0c308867f0d96002c5e88fef173e06fc2c48404808b2fbc0228341005230343d182fb0c0e184420b85f90d0639141de83df16d601be1cb8c0680cf01b45ff8c2717ed0176021845f17de05bc17d405b80be093a02bcc0b17d62b2c1bb8b9a8057015c69282190056017402d871c80bb04641d289d500ae349402e801f1b0e020463b810d043e019c475405d8a2208fc138806f0155016e02d805d023501c6155805e80bb01740388511047d01c60388d9900ba0e341ce872d015501c602e85110985017602b819c80b73d0c11f4057874a3f0c19c8521133a01c2029c0770151005e14c822318b6061c13d82c880031e7402b8025003e0d7c18a839b00a6012401c8263074a0cec00b81af051609fc142800d0366016c0f48001010e01cc3ac814b0cde25ac3bf87811322280432f857100b901ce3c7879112de28344ca8e810ae219bc32f805d8436397c02080431c2d0006012814901860004395860b0ee218547498be680b700e404c8e810cde19cc338865f0d5a1b8402e814919d2016a02ec09101a2007476b88fc80b7052406181d30272141c0cb80cd0715005e00f835f062a0e6c00b8069072e3f1a00bc03904c60e9413488b70456081476c86af0cea040476d801680af007c1af83150736014c0248039074a0cec02b805b00d222dc115820502ea378202dc263035e) (q (ReplayFast.packedGroup 5 0xfa009c03500b2142402f869313da258413089a513de262c2f8856f00261992001c00b1ab6017c00c801b0b8224745a2805b08b61404020803d08760fc41cd8545025634bc396811d1aaa000c00b808104c2004c4fc40178032008400b400b80161c6a010c02100721edc1db402181fe2d7457a80a4802f000c058896312ca07544a34013817e34b40154011828605da007ce811e9600ca004c13d13f20202002c1e90e360012003caf316322d2c582400583d2001466b81e9000a3e2c099400583d2012c4ea80050c9a001c4ce8009048a09fc67588dd1de206140c38d2f002203a401381f1001e025412c874505421cf479884aa801f2754002800703d2012c004827f11ba3bc40c380e9004e07c41418069002e225c011400993aa07a43268005006e0024581845b11ba34bc6e3818d05160a1400780110026325401082c90552371c0f48025123a078a012cded1aea084c0ee854307da265c01d402183d207b40ef8eeb02be35d2004c1e913aa00dc034864d133a0014003804b186e00846108f5d002e2aac00483090d0618440318035008613940288b90802f01a44ea8005000e07a4326804b004a00a400b887f176233e4013837d03e500a67ae8c21186e01a44ce80070e8a014c0278ba100522ca4234404f861219ec2fe8b8909ca013c18280f315a1014e55e8d07060a2e3201bc1bd18a900964d48bf115862fb45af80171a462eda010c1e913aa19344ce8005009600dc7788cb9025237fc0d7842900aa00845858bf115862e4c5f680250086353c0604021835e00845d88cf911a63422010c1e905ea01e414e812f004203b4029808080ab06bc002819515560bd4028873080a70f4c392404b962601541078007181610fc565805d0676012c5e681b700a6356c3aa8c0f17d636244ba8365084219fc36f8c8f0aba0f347ae822f0dda0e5c5dd405383d2312a025c05d06762c4c565802500aa083c00381ef1756302c0f4864d17d6362400b82ed06ca2ef433c868102fe014c6078b0311ba2d9c0de80e100962e6a029c17f03d219345f582ed181610fc29d8b4b16ce32e45cd805300ad017658981e90c9a267415b4055962635e45ee800703d6045c5d5405388ce137c31e400980122b02028c00703e22ea40f98b18809f2db45b481f316bd009e0f48f8b004d012e0308043011100ae44e8807056a2222001c02b000500d60158034808f00ac025401d80560072022c02b05d501060158daa807f00ac25b403d8056147a01dc02b0b0100ce0158a0c803717347a1805a802b1bbc002803708b62c0c00a85cd02162d1448e820100b6039c105801a804f2c4c58a8aa90076) (ReplayFast.packedGroup 3 0x34bc00184ab0b9a17246ad8d5f000e06b406f81c30b3e0112003c0811ab61b642e685c9024e00bc47589610022001c369400980061b646ad8f430b9a00646e38d87083a357c01640039ab6000c004803b1b0e15aa005c01d11fa24142be887880130e6c02f80190016361c00980970ba232b4267808104be002457a40139a5e361c5a2816901bd00264fc80350ba20bdc2d68016800700646ad800b0006025c2e88cad0b5a004c1cd825f008e00246af803501020bdc57a8017847a20dc10e897701ea25ca009c019000617442da80750016356c02f81331b8e361c095841d006204740408013002e064c0dd40178386))) (q (ReplayFast.packedGroup 2 0x18dc00081568017000c0058edb1de1002e005828d13a9002e4ea8003003e0e6c00480490072001c1318019000a03e41418ceb001a06cc00786730ce218dc3708d6f00160834158815313590046007820d0ce60ac431b81531ade26b2004c07b00fe0c0a003c003002a2752001cd871b8e1074004813304a6) (q (ReplayFast.packedGroup 1 0x7c1cd8009009200e400082851e4a0a2c006831303660042000c9d50006007c1cd80090092020401c826301f2002c0e28289009a01c40d982dd0ce6) (ReplayFast.packedGroup 0 0x389d504c60064002800301f2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20511 : (runProg 6 (evenMask 217) (s20511,get4 s20511 0) p20511).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1.H3 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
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
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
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
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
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
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2513 := (m.upC 48 0 [49, 16] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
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
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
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
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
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
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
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
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3930 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3934 := (m.poolC true [35] [16, 32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4589 := (m.poolC true [37, 38] [16] 0 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4609 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4611 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6319 := (m.poolC false [20, 36] [46] 0 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6382 := (m.poolC false [23, 43] [30] 1 0 (by decide))
  have Z6383 := (m.poolC false [23, 43] [46] 0 0 (by decide))
  have Z6389 := (m.poolC false [23, 51] [30] 0 0 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6393 := (m.poolC false [23, 53] [30] 0 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6463 := (m.poolC false [27, 36] [46] 0 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [18, 23, 40] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [23, 24, 36] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [23, 24, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [23, 40, 43] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h24 h48 h68 h76 h82 h88 h90 h102 h108 h112 h126
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u80 := (R u112 (R u79 (R u76 Z791 76) 79) 112)
  have u18 := (R u82 Z864 82)
  have u49 := Z2507
  have u113 := Z2508
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u126 (R u112 Z3293 112) 126) 127)
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have u111 := (R u127 (R u112 (R u79 Z2437 79) 112) 127)
  have u110 := (R (R u112 (R (R (R Z2503 u80 80) u108 108) u111 111) 112) u128 128)
  have u104 := (R (R u112 (R (R (R Z2505 u80 80) u108 108) u111 111) 112) u128 128)
  have u40 := (R u104 Z2030 104)
  have u46 := (R u110 Z2348 110)
  have u109 := (R u126 (R u112 (R u110 Z2377 110) 112) 126)
  have u106 := (R u126 (R u112 (R u110 Z2386 110) 112) 126)
  have u78 := (R u126 (R u112 (R u110 Z2390 110) 112) 126)
  have good : Claims4 f s20511 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z5057 u78 78),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z1126 u88 88),(R Z5794 u102 102),(R Z1126 u88 88),(R Z1126 u88 88)⟩,⟨(R Z2266 u12 12),(R (R Z7545 u24 24) u88 88),(R Z2266 u12 12),(R Z2266 u12 12)⟩,Z3325⟩,⟨⟨(R u65 Z239 65),(R Z5215 u106 106),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1429,Z6535,Z1429,Z1429⟩,⟨Z2658,(R Z7848 u108 108),Z2658,Z2658⟩,Z3639⟩,⟨⟨(R Z481 u12 12),(R (R Z5385 u102 102) u109 109),(R Z481 u12 12),(R Z481 u12 12)⟩,⟨Z1726,Z6929,Z1726,Z1726⟩,Z2806,Z3854⟩,⟨⟨(R u82 Z902 82),Z5598,(R u82 Z902 82),(R u82 Z902 82)⟩,⟨(R (R Z1946 u40 40) u46 46),Z7150,(R (R Z1946 u40 40) u46 46),(R (R Z1946 u40 40) u46 46)⟩,(R u127 Z3061 127),(R Z4591 u102 102)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u81 81),(R (R Z5081 u78 78) u106 106),(R (R u65 Z34 65) u81 81),(R (R u65 Z34 65) u81 81)⟩,⟨Z1280,(R Z5995 u68 68),Z1280,Z1280⟩,⟨(R u49 Z2515 49),Z7649,(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3395⟩,⟨⟨Z272,Z5258,Z272,Z272⟩,⟨Z1494,(R Z6679 u108 108),Z1494,Z1494⟩,Z2686,Z3672⟩,⟨⟨(R u79 Z550 79),(R Z5447 u106 106),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1787,Z6983,Z1787,Z1787⟩,Z2859,Z3984⟩,⟨⟨Z950,(R Z5656 u106 106),Z950,Z950⟩,⟨(R u112 (R u104 Z2064 104) 112),(R (R Z7319 u24 24) u88 88),(R u112 (R u104 Z2064 104) 112),(R u112 (R u104 Z2064 104) 112)⟩,Z3112,(R Z4664 u106 106)⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z5128 u78 78),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R Z1313 u18 18),(R (R Z6115 u24 24) u88 88),(R Z1313 u18 18),(R Z1313 u18 18)⟩,⟨(R u49 Z2543 49),(R Z7707 u108 108),(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3467⟩,⟨⟨(R u79 Z334 79),Z5290,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1528,(R (R (R Z6795 u24 24) u68 68) u88 88),Z1528,Z1528⟩,(R u49 Z2706 49),Z3719⟩,⟨⟨(R u79 Z658 79),(R Z5511 u90 90),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1822,(R Z7011 u108 108),Z1822,Z1822⟩,(R u113 Z2943 113),Z4204⟩,⟨⟨Z1005,(R Z5717 u102 102),Z1005,Z1005⟩,⟨(R (R Z2131 u106 106) u109 109),(R (R Z7499 u24 24) u88 88),(R (R Z2131 u106 106) u109 109),(R (R Z2131 u106 106) u109 109)⟩,(R u126 (R u110 Z3209 110) 126),Z4781⟩⟩,⟨⟨⟨Z164,(R (R Z5159 u78 78) u102 102),Z164,Z164⟩,⟨Z1393,(R (R (R Z6382 u24 24) u88 88) u108 108),Z1393,Z1393⟩,⟨(R u49 Z2595 49),Z7757,(R u49 Z2595 49),(R u49 Z2595 49)⟩,Z3581⟩,⟨⟨(R u1 Z414 1),Z5349,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R Z1630 u24 24),(R (R Z6851 u68 68) u108 108),(R Z1630 u24 24),(R Z1630 u24 24)⟩,Z2765,Z3774⟩,⟨⟨(R u15 Z732 15),(R (R Z5544 u90 90) u106 106),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1871,(R (R Z7086 u24 24) u88 88),Z1871,Z1871⟩,Z2989,Z4516⟩,⟨⟨(R Z1071 u81 81),(R Z5759 u102 102),(R Z1071 u81 81),(R Z1071 u81 81)⟩,⟨Z2193,(R (R Z7520 u24 24) u88 88),Z2193,Z2193⟩,(R u63 Z3247 63),Z4849⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R (R Z5064 u78 78) u102 102),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1168,(R (R Z5800 u102 102) u106 106),Z1168,Z1168⟩,⟨(R Z2316 u46 46),(R (R Z7556 u24 24) u88 88),(R Z2316 u46 46),(R Z2316 u46 46)⟩,Z3352⟩,⟨⟨Z250,(R Z5225 u90 90),Z250,Z250⟩,⟨(R u76 Z1439 76),Z6559,(R u76 Z1439 76),(R u76 Z1439 76)⟩,Z2667,Z3645⟩,⟨⟨(R Z485 u12 12),(R Z5397 u106 106),(R Z485 u12 12),(R Z485 u12 12)⟩,⟨Z1736,(R (R Z6948 u24 24) u88 88),Z1736,Z1736⟩,(R u63 Z2815 63),Z3863⟩,⟨⟨(R u82 (R Z913 u81 81) 82),(R Z5608 u102 102),(R u82 (R Z913 u81 81) 82),(R u82 (R Z913 u81 81) 82)⟩,⟨(R Z2001 u40 40),(R Z7165 u108 108),(R Z2001 u40 40),(R Z2001 u40 40)⟩,Z3071,(R (R Z4596 u102 102) u106 106)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z5086 u78 78),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R Z1286 u81 81) u90 90),(R Z6019 u68 68),(R (R Z1286 u81 81) u90 90),(R (R Z1286 u81 81) u90 90)⟩,⟨(R u113 Z2526 113),Z7677,(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3417⟩,⟨⟨(R (R Z295 u78 78) u102 102),(R Z5263 u109 109),(R (R Z295 u78 78) u102 102),(R (R Z295 u78 78) u102 102)⟩,⟨Z1499,(R (R (R Z6717 u24 24) u68 68) u88 88),Z1499,Z1499⟩,Z2691,Z3683⟩,⟨⟨(R u76 Z594 76),(R Z5464 u102 102),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨Z1796,Z6989,Z1796,Z1796⟩,(R (R Z2884 u24 24) u40 40),Z4028⟩,⟨⟨(R Z966 u81 81),Z5670,(R Z966 u81 81),(R Z966 u81 81)⟩,⟨(R u112 (R u104 Z2076 104) 112),(R (R Z7401 u24 24) u88 88),(R u112 (R u104 Z2076 104) 112),(R u112 (R u104 Z2076 104) 112)⟩,(R (R Z3122 u108 108) u128 128),Z4688⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z5139 u78 78) u102 102),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1349,Z6147,Z1349,Z1349⟩,⟨(R u49 Z2549 49),(R Z7718 u108 108),(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3515⟩,⟨⟨(R u79 Z344 79),(R Z5304 u109 109),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R (R Z1547 u78 78) u90 90),(R (R (R Z6800 u24 24) u68 68) u88 88),(R (R Z1547 u78 78) u90 90),(R (R Z1547 u78 78) u90 90)⟩,(R u113 Z2731 113),Z3726⟩,⟨⟨Z679,(R (R Z5523 u90 90) u102 102),Z679,Z679⟩,⟨Z1832,Z7025,Z1832,Z1832⟩,(R u113 Z2953 113),Z4284⟩,⟨⟨Z1025,(R Z5722 u102 102),Z1025,Z1025⟩,⟨Z2139,(R (R Z7503 u24 24) u88 88),Z2139,Z2139⟩,(R u126 (R u110 Z3213 110) 126),(R Z4792 u106 106)⟩⟩,⟨⟨⟨(R u1 Z195 1),(R (R Z5165 u78 78) u106 106),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1398,(R (R Z6391 u24 24) u88 88),Z1398,Z1398⟩,⟨(R u49 Z2610 49),(R Z7762 u108 108),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3613⟩,⟨⟨(R u65 Z437 65),(R Z5356 u106 106),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R (R (R Z1657 u80 80) u88 88) u128 128),(R Z6873 u68 68),(R (R (R Z1657 u80 80) u88 88) u128 128),(R (R (R Z1657 u80 80) u88 88) u128 128)⟩,Z2776,Z3810⟩,⟨⟨(R u79 Z748 79),(R Z5549 u90 90),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1894,(R (R Z7092 u24 24) u88 88),Z1894,Z1894⟩,(R u126 Z3002 126),Z4524⟩,⟨⟨Z1076,Z5765,Z1076,Z1076⟩,⟨(R (R Z2236 u108 108) u111 111),(R (R Z7525 u24 24) u88 88),(R (R Z2236 u108 108) u111 111),(R (R Z2236 u108 108) u111 111)⟩,(R u127 Z3257 127),(R Z4861 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z5073 u78 78),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1179 u88 88),(R Z5840 u106 106),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R Z7564 u24 24) u88 88),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,Z3359⟩,⟨⟨Z261,Z5235,Z261,Z261⟩,⟨Z1452,Z6595,Z1452,Z1452⟩,Z2673,Z3654⟩,⟨⟨(R u15 Z525 15),Z5406,(R u15 Z525 15),(R u15 Z525 15)⟩,⟨(R Z1761 u102 102),(R (R Z6953 u24 24) u88 88),(R Z1761 u102 102),(R Z1761 u102 102)⟩,(R u127 Z2840 127),Z3875⟩,⟨⟨Z922,(R Z5617 u102 102),Z922,Z922⟩,⟨(R u104 Z2007 104),(R (R Z7309 u24 24) u88 88),(R u104 Z2007 104),(R u104 Z2007 104)⟩,Z3091,(R Z4611 u102 102)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5104 u78 78) u90 90),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1294,(R (R Z6046 u24 24) u88 88),Z1294,Z1294⟩,⟨(R u113 Z2531 113),Z7689,(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3451⟩,⟨⟨Z300,(R Z5270 u106 106),Z300,Z300⟩,⟨Z1503,(R Z6728 u68 68),Z1503,Z1503⟩,Z2695,Z3697⟩,⟨⟨(R (R (R u76 (R Z616 u68 68) 76) u80 80) u108 108),Z5471,(R (R (R u76 (R Z616 u68 68) 76) u80 80) u108 108),(R (R (R u76 (R Z616 u68 68) 76) u80 80) u108 108)⟩,⟨Z1812,Z6993,Z1812,Z1812⟩,(R u104 Z2891 104),(R (R Z4156 u78 78) u102 102)⟩,⟨⟨Z978,(R Z5691 u106 106),Z978,Z978⟩,⟨Z2086,(R (R Z7410 u24 24) u88 88),Z2086,Z2086⟩,(R u63 Z3138 63),(R (R Z4754 u78 78) u90 90)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z5148 u78 78) u102 102),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1369,(R (R Z6238 u24 24) u88 88),Z1369,Z1369⟩,⟨(R u113 (R u82 Z2571 82) 113),Z7733,(R u113 (R u82 Z2571 82) 113),(R u113 (R u82 Z2571 82) 113)⟩,Z3536⟩,⟨⟨Z354,(R Z5327 u90 90),Z354,Z354⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R (R Z6805 u24 24) u68 68) u88 88),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,(R u113 Z2739 113),Z3735⟩,⟨⟨(R Z693 u46 46),(R (R Z5533 u90 90) u102 102),(R Z693 u46 46),(R Z693 u46 46)⟩,⟨(R Z1839 u40 40),Z7034,(R Z1839 u40 40),(R Z1839 u40 40)⟩,Z2961,(R Z4336 u102 102)⟩,⟨⟨Z1051,(R (R Z5733 u106 106) u109 109),Z1051,Z1051⟩,⟨Z2146,(R (R Z7510 u24 24) u88 88),Z2146,Z2146⟩,(R (R u126 Z3225 126) u128 128),(R Z4815 u90 90)⟩⟩,⟨⟨⟨(R u65 Z221 65),(R (R Z5175 u78 78) u106 106),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1405,(R (R Z6398 u24 24) u88 88),Z1405,Z1405⟩,⟨(R u113 Z2624 113),(R Z7788 u108 108),(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3617⟩,⟨⟨(R u65 Z447 65),Z5370,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z6881 u68 68),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R u126 Z2781 126),Z3828⟩,⟨⟨(R u79 Z754 79),(R (R Z5557 u90 90) u102 102),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R (R Z1919 u102 102) u109 109),(R Z7123 u108 108),(R (R Z1919 u102 102) u109 109),(R (R Z1919 u102 102) u109 109)⟩,(R u63 Z3025 63),Z4544⟩,⟨⟨Z1096,(R Z5771 u106 106),Z1096,Z1096⟩,⟨(R Z2241 u111 111),(R (R Z7530 u24 24) u88 88),(R Z2241 u111 111),(R Z2241 u111 111)⟩,(R u63 Z3269 63),Z4866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z5077 u78 78),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1236,(R Z5959 u68 68),Z1236,Z1236⟩,⟨(R u49 Z2510 49),(R Z7625 u108 108),(R u49 Z2510 49),(R u49 Z2510 49)⟩,Z3380⟩,⟨⟨Z267,Z5244,Z267,Z267⟩,⟨Z1478,Z6623,Z1478,Z1478⟩,Z2681,Z3665⟩,⟨⟨(R u79 (R u76 Z539 76) 79),(R Z5421 u90 90),(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨Z1771,(R (R Z6958 u24 24) u88 88),Z1771,Z1771⟩,(R u127 Z2849 127),Z3884⟩,⟨⟨Z941,(R Z5635 u106 106),Z941,Z941⟩,⟨(R Z2029 u111 111),(R (R Z7314 u24 24) u88 88),(R Z2029 u111 111),(R Z2029 u111 111)⟩,Z3096,Z4628⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5113 u78 78) u90 90),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1301,Z6079,Z1301,Z1301⟩,⟨(R u113 Z2537 113),Z7695,(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3458⟩,⟨⟨(R u15 Z309 15),(R (R Z5278 u102 102) u106 106),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1511,(R Z6777 u68 68),Z1511,Z1511⟩,Z2699,Z3712⟩,⟨⟨(R u15 Z621 15),(R (R Z5489 u106 106) u109 109),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1817,Z7000,Z1817,Z1817⟩,(R u49 Z2920 49),(R (R Z4172 u78 78) u109 109)⟩,⟨⟨(R Z995 u24 24),Z5711,(R Z995 u24 24),(R Z995 u24 24)⟩,⟨Z2104,(R (R Z7493 u24 24) u88 88),Z2104,Z2104⟩,(R u127 (R u126 Z3154 126) 127),(R Z4766 u78 78)⟩⟩,⟨⟨⟨Z153,(R Z5154 u78 78),Z153,Z153⟩,⟨Z1376,(R (R Z6354 u24 24) u88 88),Z1376,Z1376⟩,⟨(R u113 Z2575 113),(R Z7743 u108 108),(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z3553⟩,⟨⟨(R (R Z379 u24 24) u40 40),(R (R Z5333 u90 90) u106 106),(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z6843 u68 68) u108 108),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,Z2750,Z3756⟩,⟨⟨(R Z697 u46 46),(R Z5539 u90 90),(R Z697 u46 46),(R Z697 u46 46)⟩,⟨(R u104 Z1845 104),(R (R Z7082 u24 24) u88 88),(R u104 Z1845 104),(R u104 Z1845 104)⟩,Z2981,(R (R Z4396 u90 90) u106 106)⟩,⟨⟨Z1058,(R (R Z5754 u102 102) u106 106),Z1058,Z1058⟩,⟨Z2156,(R (R Z7514 u24 24) u88 88),Z2156,Z2156⟩,(R u63 Z3237 63),(R Z4824 u90 90)⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z5199 u102 102),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1415 u12 12),Z6495,(R Z1415 u12 12),(R Z1415 u12 12)⟩,⟨(R u113 Z2635 113),(R Z7810 u108 108),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3632⟩,⟨⟨Z459,Z5379,Z459,Z459⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6896 u108 108),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,Z2792,Z3832⟩,⟨⟨(R u15 Z766 15),(R (R Z5569 u90 90) u106 106),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1931,(R Z7132 u108 108),Z1931,Z1931⟩,(R u127 Z3050 127),Z4568⟩,⟨⟨(R u82 Z1109 82),(R Z5781 u109 109),(R u82 Z1109 82),(R u82 Z1109 82)⟩,⟨Z2256,(R (R Z7538 u24 24) u88 88),Z2256,Z2256⟩,Z3318,(R Z4874 u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z5060 u78 78),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1129,(R (R Z5796 u102 102) u106 106),Z1129,Z1129⟩,⟨(R (R Z2267 u12 12) u48 48),(R (R (R Z7552 u24 24) u88 88) u108 108),(R (R Z2267 u12 12) u48 48),(R (R Z2267 u12 12) u48 48)⟩,Z3326⟩,⟨⟨Z244,Z5220,Z244,Z244⟩,⟨(R u76 Z1430 76),Z6539,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2664,Z7852,Z2664,Z2664⟩,Z3641⟩,⟨⟨(R Z482 u12 12),(R Z5387 u102 102),(R Z482 u12 12),(R Z482 u12 12)⟩,⟨Z1733,(R (R Z6932 u24 24) u88 88),Z1733,Z1733⟩,(R u63 Z2808 63),Z3860⟩,⟨⟨(R u82 Z903 82),(R Z5599 u102 102),(R u82 Z903 82),(R u82 Z903 82)⟩,⟨(R (R Z1950 u40 40) u46 46),(R Z7158 u108 108),(R (R Z1950 u40 40) u46 46),(R (R Z1950 u40 40) u46 46)⟩,(R u127 Z3062 127),(R Z4592 u102 102)⟩⟩,⟨⟨⟨Z35,(R Z5082 u78 78),Z35,Z35⟩,⟨(R (R Z1282 u81 81) u90 90),(R Z5999 u68 68),(R (R Z1282 u81 81) u90 90),(R (R Z1282 u81 81) u90 90)⟩,⟨(R u49 Z2518 49),Z7651,(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3397⟩,⟨⟨Z273,(R Z5259 u102 102),Z273,Z273⟩,⟨Z1495,(R Z6683 u108 108),Z1495,Z1495⟩,Z2687,Z3675⟩,⟨⟨(R u79 Z555 79),Z5454,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1788,Z6984,Z1788,Z1788⟩,(R Z2881 u24 24),Z4008⟩,⟨⟨Z961,(R Z5663 u102 102),Z961,Z961⟩,⟨(R u112 (R u104 Z2065 104) 112),Z7368,(R u112 (R u104 Z2065 104) 112),(R u112 (R u104 Z2065 104) 112)⟩,(R (R Z3118 u108 108) u128 128),(R Z4668 u106 106)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z5129 u78 78) u102 102),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1314 u18 18),Z6131,(R Z1314 u18 18),(R Z1314 u18 18)⟩,⟨(R u49 Z2544 49),Z7709,(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3498⟩,⟨⟨(R u79 Z335 79),(R Z5295 u106 106),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R u126 Z1530 126),(R (R (R Z6796 u24 24) u68 68) u88 88),(R u126 Z1530 126),(R u126 Z1530 126)⟩,(R u49 Z2707 49),Z3721⟩,⟨⟨(R (R Z669 u78 78) u109 109),(R (R Z5514 u90 90) u106 106),(R (R Z669 u78 78) u109 109),(R (R Z669 u78 78) u109 109)⟩,⟨Z1826,Z7014,Z1826,Z1826⟩,(R u113 Z2946 113),Z4224⟩,⟨⟨(R u82 Z1011 82),(R (R Z5718 u102 102) u106 106),(R u82 Z1011 82),(R u82 Z1011 82)⟩,⟨(R Z2133 u106 106),(R (R Z7500 u24 24) u88 88),(R Z2133 u106 106),(R Z2133 u106 106)⟩,(R u126 Z3210 126),Z4782⟩⟩,⟨⟨⟨(R Z165 u12 12),(R (R (R Z5160 u78 78) u102 102) u109 109),(R Z165 u12 12),(R Z165 u12 12)⟩,⟨Z1394,(R (R (R Z6383 u24 24) u88 88) u108 108),Z1394,Z1394⟩,⟨(R u49 Z2596 49),Z7758,(R u49 Z2596 49),(R u49 Z2596 49)⟩,Z3589⟩,⟨⟨(R u1 Z415 1),Z5350,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R Z1631 u24 24),(R Z6854 u68 68),(R Z1631 u24 24),(R Z1631 u24 24)⟩,Z2766,Z3793⟩,⟨⟨(R u15 Z735 15),(R Z5545 u90 90),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1873,(R (R Z7087 u24 24) u88 88),Z1873,Z1873⟩,(R Z2990 u62 62),(R Z4517 u102 102)⟩,⟨⟨(R Z1072 u81 81),(R Z5761 u106 106),(R Z1072 u81 81),(R Z1072 u81 81)⟩,⟨Z2212,(R (R Z7521 u24 24) u88 88),Z2212,Z2212⟩,(R u127 Z3253 127),(R Z4850 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z5066 u78 78) u106 106),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1171,(R (R Z5802 u102 102) u109 109),Z1171,Z1171⟩,⟨(R Z2317 u46 46),(R (R (R Z7558 u24 24) u88 88) u108 108),(R Z2317 u46 46),(R Z2317 u46 46)⟩,Z3353⟩,⟨⟨Z251,(R (R Z5226 u90 90) u102 102),Z251,Z251⟩,⟨(R u76 Z1440 76),Z6563,(R u76 Z1440 76),(R u76 Z1440 76)⟩,Z2670,Z3647⟩,⟨⟨(R (R (R Z510 u78 78) u90 90) u106 106),(R Z5400 u106 106),(R (R (R Z510 u78 78) u90 90) u106 106),(R (R (R Z510 u78 78) u90 90) u106 106)⟩,⟨Z1737,(R (R Z6949 u24 24) u88 88),Z1737,Z1737⟩,(R u63 Z2826 63),Z3864⟩,⟨⟨(R (R u82 (R Z914 u81 81) 82) u90 90),(R Z5610 u106 106),(R (R u82 (R Z914 u81 81) 82) u90 90),(R (R u82 (R Z914 u81 81) 82) u90 90)⟩,⟨(R Z2002 u40 40),(R (R Z7293 u24 24) u88 88),(R Z2002 u40 40),(R Z2002 u40 40)⟩,Z3085,(R Z4600 u102 102)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z5093 u78 78) u102 102),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1287 u81 81),(R Z6023 u68 68),(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨(R u113 Z2527 113),(R Z7681 u108 108),(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3418⟩,⟨⟨(R (R Z297 u78 78) u102 102),Z5265,(R (R Z297 u78 78) u102 102),(R (R Z297 u78 78) u102 102)⟩,⟨Z1500,(R Z6719 u68 68),Z1500,Z1500⟩,Z2692,Z3684⟩,⟨⟨(R (R (R u76 (R Z613 u68 68) 76) u80 80) u108 108),Z5465,(R (R (R u76 (R Z613 u68 68) 76) u80 80) u108 108),(R (R (R u76 (R Z613 u68 68) 76) u80 80) u108 108)⟩,⟨Z1799,Z6990,Z1799,Z1799⟩,(R (R Z2885 u24 24) u40 40),Z4044⟩,⟨⟨(R Z967 u81 81),(R (R Z5673 u102 102) u106 106),(R Z967 u81 81),(R Z967 u81 81)⟩,⟨(R u104 (R Z2079 u102 102) 104),(R (R (R Z7406 u24 24) u88 88) u108 108),(R u104 (R Z2079 u102 102) 104),(R u104 (R Z2079 u102 102) 104)⟩,(R (R Z3123 u108 108) u128 128),(R Z4700 u109 109)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z5141 u78 78) u106 106),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1363,(R Z6151 u108 108),Z1363,Z1363⟩,⟨(R u113 Z2568 113),Z7722,(R u113 Z2568 113),(R u113 Z2568 113)⟩,Z3517⟩,⟨⟨(R u79 Z346 79),(R Z5305 u109 109),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R (R (R Z6801 u24 24) u68 68) u88 88) u108 108),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,(R u113 Z2732 113),Z3729⟩,⟨⟨Z685,(R (R Z5525 u90 90) u106 106),Z685,Z685⟩,⟨Z1833,Z7026,Z1833,Z1833⟩,(R u113 Z2955 113),(R Z4288 u106 106)⟩,⟨⟨Z1037,(R Z5723 u102 102),Z1037,Z1037⟩,⟨Z2140,(R (R Z7506 u24 24) u88 88),Z2140,Z2140⟩,(R u126 (R u110 Z3220 110) 126),Z4796⟩⟩,⟨⟨⟨(R u1 Z200 1),(R (R Z5167 u78 78) u109 109),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1399,(R (R Z6393 u24 24) u88 88),Z1399,Z1399⟩,⟨(R u113 Z2621 113),Z7766,(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3614⟩,⟨⟨(R u65 Z440 65),Z5363,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1659,(R (R Z6875 u68 68) u108 108),Z1659,Z1659⟩,(R Z2777 u62 62),Z3813⟩,⟨⟨(R u79 Z749 79),(R (R Z5551 u90 90) u102 102),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1896,(R (R Z7093 u24 24) u88 88),Z1896,Z1896⟩,(R (R Z3015 u90 90) u106 106),(R Z4528 u106 106)⟩,⟨⟨Z1084,Z5766,Z1084,Z1084⟩,⟨(R (R Z2237 u108 108) u111 111),(R (R (R Z7526 u24 24) u88 88) u108 108),(R (R Z2237 u108 108) u111 111),(R (R Z2237 u108 108) u111 111)⟩,(R u127 Z3259 127),Z4862⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5074 u78 78) u90 90),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1180 u88 88),(R (R Z5844 u106 106) u109 109),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R Z7565 u24 24) u88 88),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3372⟩,⟨⟨Z262,Z5236,Z262,Z262⟩,⟨Z1454,Z6607,Z1454,Z1454⟩,Z2678,Z3656⟩,⟨⟨(R u15 Z529 15),(R Z5409 u109 109),(R u15 Z529 15),(R u15 Z529 15)⟩,⟨(R (R Z1763 u102 102) u106 106),(R (R (R Z6954 u24 24) u88 88) u108 108),(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,(R u127 Z2841 127),Z3880⟩,⟨⟨Z934,(R (R Z5618 u102 102) u106 106),Z934,Z934⟩,⟨(R u104 Z2009 104),(R (R Z7310 u24 24) u88 88),(R u104 Z2009 104),(R u104 Z2009 104)⟩,Z3092,(R Z4612 u102 102)⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),(R (R Z5105 u78 78) u90 90),(R u82 (R u65 Z67 65) 82),(R u82 (R u65 Z67 65) 82)⟩,⟨Z1295,(R (R Z6047 u24 24) u88 88),Z1295,Z1295⟩,⟨(R u113 Z2532 113),Z7691,(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3452⟩,⟨⟨(R u15 Z302 15),Z5274,(R u15 Z302 15),(R u15 Z302 15)⟩,⟨Z1505,(R Z6729 u68 68),Z1505,Z1505⟩,Z2696,Z3699⟩,⟨⟨(R (R (R u76 (R Z617 u68 68) 76) u80 80) u108 108),(R (R Z5474 u102 102) u106 106),(R (R (R u76 (R Z617 u68 68) 76) u80 80) u108 108),(R (R (R u76 (R Z617 u68 68) 76) u80 80) u108 108)⟩,⟨Z1813,Z6995,Z1813,Z1813⟩,(R u104 Z2897 104),(R Z4160 u78 78)⟩,⟨⟨Z979,(R Z5708 u102 102),Z979,Z979⟩,⟨Z2087,(R (R Z7489 u24 24) u88 88),Z2087,Z2087⟩,(R u63 Z3140 63),(R Z4758 u78 78)⟩⟩,⟨⟨⟨(R Z139 u68 68),(R (R Z5150 u78 78) u106 106),(R Z139 u68 68),(R Z139 u68 68)⟩,⟨Z1370,Z6283,Z1370,Z1370⟩,⟨(R u113 Z2572 113),(R Z7736 u108 108),(R u113 Z2572 113),(R u113 Z2572 113)⟩,Z3540⟩,⟨⟨(R (R Z376 u24 24) u40 40),(R Z5328 u90 90),(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R Z6824 u68 68) u108 108),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,(R u113 Z2743 113),Z3738⟩,⟨⟨(R Z694 u46 46),(R Z5534 u90 90),(R Z694 u46 46),(R Z694 u46 46)⟩,⟨(R Z1840 u40 40),Z7036,(R Z1840 u40 40),(R Z1840 u40 40)⟩,Z2965,(R Z4380 u90 90)⟩,⟨⟨Z1052,(R Z5735 u106 106),Z1052,Z1052⟩,⟨Z2150,(R (R Z7511 u24 24) u88 88),Z2150,Z2150⟩,(R u63 Z3232 63),(R Z4816 u90 90)⟩⟩,⟨⟨⟨(R u65 Z225 65),(R (R Z5176 u78 78) u106 106),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1407,(R (R Z6399 u24 24) u88 88),Z1407,Z1407⟩,⟨(R u113 Z2632 113),(R Z7789 u108 108),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3618⟩,⟨⟨(R u65 Z449 65),Z5371,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z6887 u24 24) u88 88),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,Z2783,Z3829⟩,⟨⟨(R (R (R u79 Z757 79) u80 80) u111 111),(R (R Z5559 u90 90) u106 106),(R (R (R u79 Z757 79) u80 80) u111 111),(R (R (R u79 Z757 79) u80 80) u111 111)⟩,⟨(R Z1920 u102 102),Z7127,(R Z1920 u102 102),(R Z1920 u102 102)⟩,(R u63 Z3037 63),(R Z4556 u102 102)⟩,⟨⟨(R (R Z1102 u18 18) u24 24),(R Z5772 u106 106),(R (R Z1102 u18 18) u24 24),(R (R Z1102 u18 18) u24 24)⟩,⟨Z2244,(R (R (R Z7534 u24 24) u88 88) u108 108),Z2244,Z2244⟩,(R u63 Z3271 63),(R Z4868 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z5078 u78 78),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1238,(R (R (R Z5974 u24 24) u68 68) u88 88),Z1238,Z1238⟩,⟨(R u49 Z2511 49),Z7643,(R u49 Z2511 49),(R u49 Z2511 49)⟩,Z3392⟩,⟨⟨Z268,Z5245,Z268,Z268⟩,⟨Z1480,(R Z6654 u108 108),Z1480,Z1480⟩,Z2682,Z3666⟩,⟨⟨(R u79 (R u76 Z543 76) 79),(R (R Z5424 u90 90) u106 106),(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨Z1772,Z6969,Z1772,Z1772⟩,(R u127 Z2850 127),Z3930⟩,⟨⟨Z943,(R Z5636 u106 106),Z943,Z943⟩,⟨(R u112 (R u104 Z2061 104) 112),(R (R (R Z7315 u24 24) u88 88) u108 108),(R u112 (R u104 Z2061 104) 112),(R u112 (R u104 Z2061 104) 112)⟩,Z3099,Z4640⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),(R (R Z5118 u78 78) u102 102),(R u82 (R u65 Z71 65) 82),(R u82 (R u65 Z71 65) 82)⟩,⟨Z1304,(R Z6083 u108 108),Z1304,Z1304⟩,⟨(R u113 (R Z2540 u81 81) 113),Z7696,(R u113 (R Z2540 u81 81) 113),(R u113 (R Z2540 u81 81) 113)⟩,Z3460⟩,⟨⟨(R u15 Z320 15),(R Z5282 u102 102),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1512,(R (R (R Z6779 u24 24) u68 68) u88 88),Z1512,Z1512⟩,Z2700,Z3715⟩,⟨⟨(R u15 Z622 15),(R Z5491 u106 106),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1818,Z7001,Z1818,Z1818⟩,(R u49 Z2921 49),(R Z4180 u78 78)⟩,⟨⟨(R (R Z996 u18 18) u24 24),(R Z5712 u109 109),(R (R Z996 u18 18) u24 24),(R (R Z996 u18 18) u24 24)⟩,⟨Z2105,(R (R Z7495 u24 24) u88 88),Z2105,Z2105⟩,(R u127 Z3163 127),Z4768⟩⟩,⟨⟨⟨Z154,(R Z5155 u78 78),Z154,Z154⟩,⟨Z1389,(R (R Z6358 u24 24) u88 88),Z1389,Z1389⟩,⟨(R u113 (R u82 Z2576 82) 113),Z7746,(R u113 (R u82 Z2576 82) 113),(R u113 (R u82 Z2576 82) 113)⟩,Z3560⟩,⟨⟨(R u104 Z383 104),(R Z5337 u90 90),(R u104 Z383 104),(R u104 Z383 104)⟩,⟨Z1606,(R Z6846 u68 68),Z1606,Z1606⟩,Z2753,Z3763⟩,⟨⟨(R u15 Z726 15),(R Z5540 u90 90),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u104 Z1850 104),(R (R Z7083 u24 24) u88 88),(R u104 Z1850 104),(R u104 Z1850 104)⟩,(R Z2986 u62 62),(R Z4400 u90 90)⟩,⟨⟨Z1063,(R Z5755 u102 102),Z1063,Z1063⟩,⟨(R Z2159 u46 46),(R (R Z7516 u24 24) u88 88),(R Z2159 u46 46),(R Z2159 u46 46)⟩,(R u63 Z3238 63),Z4828⟩⟩,⟨⟨⟨(R u65 Z233 65),Z5205,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1425,Z6503,Z1425,Z1425⟩,⟨(R u113 Z2636 113),Z7815,(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3633⟩,⟨⟨Z465,Z5380,Z465,Z465⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6899,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R u126 Z2794 126),Z3842⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R Z5570 u90 90) u106 106),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1934,Z7135,Z1934,Z1934⟩,(R u127 Z3051 127),(R Z4572 u109 109)⟩,⟨⟨(R u82 Z1119 82),Z5786,(R u82 Z1119 82),(R u82 Z1119 82)⟩,⟨(R Z2263 u48 48),(R (R (R Z7541 u24 24) u88 88) u108 108),(R Z2263 u48 48),(R Z2263 u48 48)⟩,Z3319,(R Z4878 u109 109)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z5062 u78 78),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z1153 u24 24),(R (R (R Z5797 u102 102) u106 106) u109 109),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R (R Z2268 u12 12) u48 48),(R (R Z7554 u24 24) u88 88),(R (R Z2268 u12 12) u48 48),(R (R Z2268 u12 12) u48 48)⟩,Z3327⟩,⟨⟨Z247,(R Z5222 u90 90),Z247,Z247⟩,⟨(R u76 Z1437 76),Z6547,(R u76 Z1437 76),(R u76 Z1437 76)⟩,Z2665,Z3642⟩,⟨⟨(R Z483 u12 12),(R Z5388 u102 102),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1734,(R (R Z6946 u24 24) u88 88),Z1734,Z1734⟩,(R u63 Z2811 63),Z3861⟩,⟨⟨(R (R u82 (R Z911 u81 81) 82) u90 90),(R Z5601 u106 106),(R (R u82 (R Z911 u81 81) 82) u90 90),(R (R u82 (R Z911 u81 81) 82) u90 90)⟩,⟨Z1977,Z7161,Z1977,Z1977⟩,(R u127 Z3063 127),(R (R Z4593 u102 102) u106 106)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z5083 u78 78) u109 109),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z1283 u81 81) u90 90),(R Z6007 u68 68),(R (R Z1283 u81 81) u90 90),(R (R Z1283 u81 81) u90 90)⟩,⟨(R u49 Z2524 49),Z7657,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3399⟩,⟨⟨Z276,Z5260,Z276,Z276⟩,⟨Z1496,Z6703,Z1496,Z1496⟩,Z2688,Z3680⟩,⟨⟨(R u79 Z556 79),(R Z5455 u102 102),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1789,Z6986,Z1789,Z1789⟩,(R (R Z2882 u24 24) u40 40),(R Z4016 u102 102)⟩,⟨⟨(R Z964 u81 81),(R Z5665 u106 106),(R Z964 u81 81),(R Z964 u81 81)⟩,⟨(R u112 (R u104 Z2073 104) 112),Z7395,(R u112 (R u104 Z2073 104) 112),(R u112 (R u104 Z2073 104) 112)⟩,(R Z3119 u128 128),(R Z4676 u109 109)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z5131 u78 78) u106 106),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1341,Z6135,Z1341,Z1341⟩,⟨(R u49 Z2546 49),Z7710,(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3505⟩,⟨⟨(R u79 Z340 79),(R Z5296 u106 106),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u126 Z1535 126),(R (R (R Z6797 u24 24) u68 68) u88 88),(R u126 Z1535 126),(R u126 Z1535 126)⟩,(R u49 Z2719 49),Z3722⟩,⟨⟨Z676,(R Z5521 u90 90),Z676,Z676⟩,⟨Z1827,Z7015,Z1827,Z1827⟩,(R u113 Z2947 113),Z4244⟩,⟨⟨(R (R Z1021 u68 68) u88 88),(R Z5719 u102 102),(R (R Z1021 u68 68) u88 88),(R (R Z1021 u68 68) u88 88)⟩,⟨(R (R Z2134 u106 106) u109 109),(R (R Z7501 u24 24) u88 88),(R (R Z2134 u106 106) u109 109),(R (R Z2134 u106 106) u109 109)⟩,(R u126 (R u110 Z3211 110) 126),(R Z4785 u90 90)⟩⟩,⟨⟨⟨(R Z166 u12 12),(R (R Z5162 u78 78) u102 102),(R Z166 u12 12),(R Z166 u12 12)⟩,⟨Z1395,(R (R Z6389 u24 24) u88 88),Z1395,Z1395⟩,⟨(R u49 Z2597 49),(R Z7760 u108 108),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3591⟩,⟨⟨(R u1 Z426 1),Z5352,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R (R Z1655 u80 80) u128 128),(R Z6861 u68 68),(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,Z2769,Z3794⟩,⟨⟨(R u15 Z741 15),(R (R Z5546 u90 90) u109 109),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1892,(R (R Z7089 u24 24) u88 88),Z1892,Z1892⟩,(R Z2991 u62 62),(R Z4519 u102 102)⟩,⟨⟨(R Z1074 u81 81),Z5762,(R Z1074 u81 81),(R Z1074 u81 81)⟩,⟨Z2214,(R (R Z7522 u24 24) u88 88),Z2214,Z2214⟩,(R u127 Z3254 127),(R Z4852 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z5070 u78 78),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1176 u88 88),(R Z5814 u102 102),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R Z2318 u46 46),(R (R (R Z7559 u24 24) u88 88) u108 108),(R Z2318 u46 46),(R Z2318 u46 46)⟩,Z3355⟩,⟨⟨Z256,(R Z5232 u90 90),Z256,Z256⟩,⟨(R Z1442 u90 90),(R Z6583 u108 108),(R Z1442 u90 90),(R Z1442 u90 90)⟩,Z2671,Z3651⟩,⟨⟨Z512,(R Z5401 u106 106),Z512,Z512⟩,⟨(R (R Z1759 u102 102) u106 106),(R (R Z6950 u24 24) u88 88),(R (R Z1759 u102 102) u106 106),(R (R Z1759 u102 102) u106 106)⟩,(R u127 Z2834 127),Z3866⟩,⟨⟨(R (R u82 (R Z915 u81 81) 82) u90 90),Z5614,(R (R u82 (R Z915 u81 81) 82) u90 90),(R (R u82 (R Z915 u81 81) 82) u90 90)⟩,⟨(R u104 Z2004 104),(R (R Z7307 u24 24) u88 88),(R u104 Z2004 104),(R u104 Z2004 104)⟩,Z3086,(R (R Z4604 u102 102) u109 109)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z5095 u78 78) u106 106),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1289,Z6031,Z1289,Z1289⟩,⟨(R u113 Z2528 113),Z7685,(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3420⟩,⟨⟨(R (R Z298 u78 78) u102 102),Z5266,(R (R Z298 u78 78) u102 102),(R (R Z298 u78 78) u102 102)⟩,⟨Z1501,(R Z6721 u68 68),Z1501,Z1501⟩,Z2693,Z3686⟩,⟨⟨(R (R (R u76 Z614 76) u80 80) u108 108),(R Z5466 u106 106),(R (R (R u76 Z614 76) u80 80) u108 108),(R (R (R u76 Z614 76) u80 80) u108 108)⟩,⟨Z1800,Z6991,Z1800,Z1800⟩,Z2886,(R Z4148 u78 78)⟩,⟨⟨(R Z969 u81 81),(R (R Z5675 u102 102) u109 109),(R Z969 u81 81),(R Z969 u81 81)⟩,⟨Z2083,(R (R Z7408 u24 24) u88 88),Z2083,Z2083⟩,Z3124,(R Z4751 u78 78)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z5142 u78 78),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1364,Z6159,Z1364,Z1364⟩,⟨(R u113 Z2569 113),(R Z7726 u108 108),(R u113 Z2569 113),(R u113 Z2569 113)⟩,Z3524⟩,⟨⟨Z349,Z5310,Z349,Z349⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R (R Z6803 u24 24) u68 68) u88 88),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,(R u113 Z2733 113),Z3732⟩,⟨⟨Z688,(R Z5530 u90 90),Z688,Z688⟩,⟨Z1834,(R Z7029 u108 108),Z1834,Z1834⟩,(R u113 Z2956 113),(R Z4296 u109 109)⟩,⟨⟨Z1046,(R Z5725 u106 106),Z1046,Z1046⟩,⟨Z2144,(R (R (R Z7507 u24 24) u88 88) u108 108),Z2144,Z2144⟩,(R u126 (R u110 Z3222 110) 126),Z4797⟩⟩,⟨⟨⟨(R u1 Z201 1),(R (R Z5172 u78 78) u106 106),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1401,(R (R Z6394 u24 24) u88 88),Z1401,Z1401⟩,⟨(R u113 Z2622 113),Z7768,(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3615⟩,⟨⟨(R u65 Z441 65),(R Z5364 u102 102),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z6876 u68 68) u108 108),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R Z2778 u62 62),Z3823⟩,⟨⟨(R u79 Z751 79),(R (R (R Z5552 u90 90) u102 102) u106 106),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1897,(R (R Z7094 u24 24) u88 88),Z1897,Z1897⟩,Z3018,Z4532⟩,⟨⟨Z1085,(R Z5768 u106 106),Z1085,Z1085⟩,⟨(R (R Z2238 u108 108) u111 111),(R (R Z7528 u24 24) u88 88),(R (R Z2238 u108 108) u111 111),(R (R Z2238 u108 108) u111 111)⟩,(R u127 Z3261 127),(R Z4863 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5075 u78 78),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1181,(R Z5850 u106 106),Z1181,Z1181⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R Z7566 u24 24) u88 88),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3375⟩,⟨⟨Z263,Z5237,Z263,Z263⟩,⟨Z1468,(R Z6611 u108 108),Z1468,Z1468⟩,Z2679,Z3660⟩,⟨⟨(R u15 Z531 15),Z5415,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1765,(R (R Z6956 u24 24) u88 88),Z1765,Z1765⟩,(R u127 Z2846 127),Z3881⟩,⟨⟨Z935,(R Z5622 u102 102),Z935,Z935⟩,⟨(R u104 Z2010 104),(R (R Z7311 u24 24) u88 88),(R u104 Z2010 104),(R u104 Z2010 104)⟩,Z3093,(R Z4616 u102 102)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R (R Z5106 u78 78) u90 90) u102 102),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1298,Z6063,Z1298,Z1298⟩,⟨(R u113 Z2534 113),(R Z7692 u108 108),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3455⟩,⟨⟨(R u15 Z305 15),Z5275,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1506,(R (R (R Z6734 u24 24) u68 68) u88 88),Z1506,Z1506⟩,Z2697,Z3703⟩,⟨⟨Z618,(R Z5481 u106 106),Z618,Z618⟩,⟨Z1814,(R Z6996 u108 108),Z1814,Z1814⟩,(R (R Z2907 u88 88) u128 128),(R (R Z4164 u78 78) u106 106)⟩,⟨⟨Z980,Z5709,Z980,Z980⟩,⟨Z2089,(R (R Z7490 u24 24) u88 88),Z2089,Z2089⟩,(R u127 (R u126 Z3151 126) 127),(R (R Z4759 u78 78) u102 102)⟩⟩,⟨⟨⟨Z147,(R Z5151 u78 78),Z147,Z147⟩,⟨Z1371,Z6319,Z1371,Z1371⟩,⟨(R u113 Z2573 113),Z7739,(R u113 Z2573 113),(R u113 Z2573 113)⟩,Z3542⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R Z5329 u90 90),(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z6840 u68 68),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,(R u113 Z2744 113),Z3739⟩,⟨⟨(R Z695 u46 46),(R (R Z5535 u90 90) u106 106),(R Z695 u46 46),(R Z695 u46 46)⟩,⟨(R Z1843 u40 40),(R (R Z7054 u24 24) u88 88),(R Z1843 u40 40),(R Z1843 u40 40)⟩,Z2968,(R Z4384 u90 90)⟩,⟨⟨Z1053,(R Z5736 u106 106),Z1053,Z1053⟩,⟨Z2151,(R (R Z7512 u24 24) u88 88),Z2151,Z2151⟩,(R u63 Z3233 63),(R (R Z4817 u90 90) u102 102)⟩⟩,⟨⟨⟨(R u65 Z226 65),(R (R Z5178 u78 78) u109 109),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1409,Z6455,Z1409,Z1409⟩,⟨(R u113 Z2633 113),Z7806,(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3619⟩,⟨⟨(R u65 Z450 65),(R Z5373 u102 102),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6891,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R u126 Z2788 126),Z3830⟩,⟨⟨(R u15 Z760 15),(R Z5564 u90 90),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R (R Z1922 u102 102) u109 109),Z7129,(R (R Z1922 u102 102) u109 109),(R (R Z1922 u102 102) u109 109)⟩,(R u127 Z3045 127),Z4560⟩,⟨⟨(R u82 Z1107 82),Z5776,(R u82 Z1107 82),(R u82 Z1107 82)⟩,⟨Z2245,(R (R Z7536 u24 24) u88 88),Z2245,Z2245⟩,(R u63 Z3273 63),(R (R Z4869 u102 102) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z5079 u78 78) u102 102),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1259,(R (R (R Z5975 u24 24) u68 68) u88 88),Z1259,Z1259⟩,⟨(R u49 Z2513 49),Z7646,(R u49 Z2513 49),(R u49 Z2513 49)⟩,Z3393⟩,⟨⟨Z270,Z5248,Z270,Z270⟩,⟨Z1481,(R Z6655 u108 108),Z1481,Z1481⟩,Z2684,Z3668⟩,⟨⟨(R u79 (R u76 Z544 76) 79),(R Z5429 u90 90),(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨Z1783,Z6979,Z1783,Z1783⟩,(R u127 Z2852 127),Z3934⟩,⟨⟨Z948,Z5653,Z948,Z948⟩,⟨(R u104 Z2062 104),(R (R Z7317 u24 24) u88 88),(R u104 Z2062 104),(R u104 Z2062 104)⟩,Z3101,(R Z4652 u106 106)⟩⟩,⟨⟨⟨Z88,(R (R Z5120 u78 78) u106 106),Z88,Z88⟩,⟨Z1307,Z6091,Z1307,Z1307⟩,⟨Z2541,Z7697,Z2541,Z2541⟩,Z3464⟩,⟨⟨(R u79 Z328 79),(R Z5283 u102 102),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1514,(R (R (R Z6793 u24 24) u68 68) u88 88),Z1514,Z1514⟩,(R u49 Z2701 49),Z3716⟩,⟨⟨(R u15 Z634 15),(R Z5492 u106 106),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1820,Z7007,Z1820,Z1820⟩,(R u49 Z2932 49),(R Z4184 u78 78)⟩,⟨⟨(R u82 Z998 82),Z5714,(R u82 Z998 82),(R u82 Z998 82)⟩,⟨Z2107,(R (R (R Z7496 u24 24) u88 88) u108 108),Z2107,Z2107⟩,(R u127 Z3165 127),Z4773⟩⟩,⟨⟨⟨Z160,(R (R Z5157 u78 78) u102 102),Z160,Z160⟩,⟨Z1390,(R (R Z6362 u24 24) u88 88),Z1390,Z1390⟩,⟨(R u113 (R u82 Z2577 82) 113),Z7747,(R u113 (R u82 Z2577 82) 113),(R u113 (R u82 Z2577 82) 113)⟩,Z3566⟩,⟨⟨(R (R (R Z400 u68 68) u80 80) u88 88),(R Z5338 u90 90),(R (R (R Z400 u68 68) u80 80) u88 88),(R (R (R Z400 u68 68) u80 80) u88 88)⟩,⟨(R Z1627 u24 24),(R Z6847 u68 68),(R Z1627 u24 24),(R Z1627 u24 24)⟩,Z2756,Z3765⟩,⟨⟨(R u15 Z727 15),(R (R Z5542 u90 90) u102 102),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u104 Z1856 104),(R (R Z7084 u24 24) u88 88),(R u104 Z1856 104),(R u104 Z1856 104)⟩,(R Z2987 u62 62),(R Z4416 u90 90)⟩,⟨⟨Z1064,(R (R Z5756 u102 102) u109 109),Z1064,Z1064⟩,⟨Z2189,(R (R (R Z7517 u24 24) u88 88) u108 108),Z2189,Z2189⟩,(R u63 Z3241 63),(R Z4829 u102 102)⟩⟩,⟨⟨⟨(R u65 Z237 65),Z5206,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u76 Z1426 76),(R Z6515 u108 108),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2647,Z7817,Z2647,Z2647⟩,Z3635⟩,⟨⟨Z476,(R Z5382 u102 102),Z476,Z476⟩,⟨Z1712,(R (R Z6918 u24 24) u88 88),Z1712,Z1712⟩,(R u126 Z2797 126),Z3847⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R Z5579 u90 90) u109 109),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1943,Z7136,Z1943,Z1943⟩,(R u127 Z3056 127),Z4584⟩,⟨⟨(R u82 Z1120 82),(R (R Z5789 u102 102) u106 106),(R u82 Z1120 82),(R u82 Z1120 82)⟩,⟨(R (R Z2264 u12 12) u48 48),(R (R Z7543 u24 24) u88 88),(R (R Z2264 u12 12) u48 48),(R (R Z2264 u12 12) u48 48)⟩,Z3320,(R Z4886 u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z5063 u78 78),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z1154 u24 24),(R (R Z5799 u102 102) u106 106),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2312,(R (R Z7555 u24 24) u88 88),Z2312,Z2312⟩,Z3351⟩,⟨⟨Z249,(R Z5224 u90 90),Z249,Z249⟩,⟨Z1438,(R Z6551 u108 108),Z1438,Z1438⟩,Z2666,Z3644⟩,⟨⟨Z484,Z5394,Z484,Z484⟩,⟨Z1735,(R (R Z6947 u24 24) u88 88),Z1735,Z1735⟩,(R u63 Z2814 63),Z3862⟩,⟨⟨(R (R u82 (R Z912 u81 81) 82) u90 90),Z5606,(R (R u82 (R Z912 u81 81) 82) u90 90),(R (R u82 (R Z912 u81 81) 82) u90 90)⟩,⟨(R Z1999 u40 40),Z7162,(R Z1999 u40 40),(R Z1999 u40 40)⟩,Z3068,(R (R Z4595 u102 102) u106 106)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z5085 u78 78),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R Z1285 u81 81) u90 90),(R (R Z6011 u68 68) u108 108),(R (R Z1285 u81 81) u90 90),(R (R Z1285 u81 81) u90 90)⟩,⟨(R u113 Z2525 113),(R Z7673 u108 108),(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3412⟩,⟨⟨Z285,(R Z5261 u106 106),Z285,Z285⟩,⟨Z1497,(R Z6715 u68 68),Z1497,Z1497⟩,Z2690,Z3682⟩,⟨⟨(R u79 Z557 79),(R Z5457 u106 106),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1791,(R Z6987 u108 108),Z1791,Z1791⟩,(R (R Z2883 u24 24) u40 40),(R Z4024 u106 106)⟩,⟨⟨(R Z965 u81 81),Z5669,(R Z965 u81 81),(R Z965 u81 81)⟩,⟨(R u112 (R u104 Z2074 104) 112),(R (R Z7400 u24 24) u88 88),(R u112 (R u104 Z2074 104) 112),(R u112 (R u104 Z2074 104) 112)⟩,(R (R Z3120 u108 108) u128 128),Z4684⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z5138 u78 78),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1343,Z6139,Z1343,Z1343⟩,⟨(R u49 Z2547 49),Z7711,(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3510⟩,⟨⟨(R u79 Z343 79),Z5300,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u126 Z1541 126),(R (R (R Z6798 u24 24) u68 68) u88 88),(R u126 Z1541 126),(R u126 Z1541 126)⟩,(R u113 Z2727 113),Z3725⟩,⟨⟨Z677,(R Z5522 u90 90),Z677,Z677⟩,⟨Z1828,(R Z7022 u108 108),Z1828,Z1828⟩,(R u113 Z2952 113),(R Z4280 u102 102)⟩,⟨⟨Z1023,(R (R Z5720 u102 102) u109 109),Z1023,Z1023⟩,⟨Z2138,(R (R Z7502 u24 24) u88 88),Z2138,Z2138⟩,(R u126 Z3212 126),Z4789⟩⟩,⟨⟨⟨(R Z167 u12 12),(R (R Z5163 u78 78) u102 102),(R Z167 u12 12),(R Z167 u12 12)⟩,⟨Z1396,(R (R Z6390 u24 24) u88 88),Z1396,Z1396⟩,⟨(R u49 Z2598 49),(R Z7761 u108 108),(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3595⟩,⟨⟨(R u65 Z434 65),Z5353,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R (R (R Z1656 u80 80) u88 88) u128 128),(R (R Z6869 u68 68) u108 108),(R (R (R Z1656 u80 80) u88 88) u128 128),(R (R (R Z1656 u80 80) u88 88) u128 128)⟩,(R Z2775 u62 62),Z3799⟩,⟨⟨(R u79 Z747 79),(R Z5548 u90 90),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1893,(R (R (R Z7090 u24 24) u88 88) u108 108),Z1893,Z1893⟩,(R u126 Z2992 126),(R Z4520 u102 102)⟩,⟨⟨(R Z1075 u81 81),(R Z5763 u109 109),(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨Z2235,(R (R Z7523 u24 24) u88 88),Z2235,Z2235⟩,(R u127 Z3256 127),(R Z4859 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z5071 u78 78),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1177 u88 88),(R Z5820 u106 106),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R Z2319 u46 46),(R (R (R Z7560 u24 24) u88 88) u108 108),(R Z2319 u46 46),(R Z2319 u46 46)⟩,Z3357⟩,⟨⟨Z258,(R Z5233 u90 90),Z258,Z258⟩,⟨Z1447,Z6591,Z1447,Z1447⟩,Z2672,Z3652⟩,⟨⟨(R u15 Z524 15),Z5405,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R (R Z1760 u102 102) u106 106),(R (R Z6951 u24 24) u88 88),(R (R Z1760 u102 102) u106 106),(R (R Z1760 u102 102) u106 106)⟩,(R u127 Z2837 127),Z3868⟩,⟨⟨Z917,Z5615,Z917,Z917⟩,⟨(R u104 Z2006 104),(R (R Z7308 u24 24) u88 88),(R u104 Z2006 104),(R u104 Z2006 104)⟩,Z3087,(R Z4609 u102 102)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z5103 u78 78) u90 90),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1292,Z6043,Z1292,Z1292⟩,⟨(R u113 Z2530 113),Z7688,(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3430⟩,⟨⟨(R (R Z299 u78 78) u102 102),(R Z5268 u102 102),(R (R Z299 u78 78) u102 102),(R (R Z299 u78 78) u102 102)⟩,⟨Z1502,(R Z6723 u68 68),Z1502,Z1502⟩,Z2694,Z3688⟩,⟨⟨(R (R u76 (R Z615 u68 68) 76) u108 108),Z5470,(R (R u76 (R Z615 u68 68) 76) u108 108),(R (R u76 (R Z615 u68 68) 76) u108 108)⟩,⟨Z1809,Z6992,Z1809,Z1809⟩,(R u104 Z2888 104),(R Z4152 u78 78)⟩,⟨⟨Z970,(R Z5690 u106 106),Z970,Z970⟩,⟨Z2084,(R (R Z7409 u24 24) u88 88),Z2084,Z2084⟩,(R u63 Z3136 63),(R Z4752 u78 78)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z5143 u78 78) u109 109),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1366,Z6163,Z1366,Z1366⟩,⟨(R u113 Z2570 113),Z7732,(R u113 Z2570 113),(R u113 Z2570 113)⟩,Z3531⟩,⟨⟨Z353,(R Z5320 u106 106),Z353,Z353⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R (R Z6804 u24 24) u68 68) u88 88),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,(R u113 Z2738 113),Z3733⟩,⟨⟨Z692,(R Z5532 u90 90),Z692,Z692⟩,⟨Z1838,(R Z7030 u108 108),Z1838,Z1838⟩,(R u113 Z2958 113),Z4328⟩,⟨⟨Z1048,(R Z5732 u106 106),Z1048,Z1048⟩,⟨Z2145,(R (R Z7509 u24 24) u88 88),Z2145,Z2145⟩,(R u126 (R u110 Z3223 110) 126),(R Z4806 u106 106)⟩⟩,⟨⟨⟨(R u1 Z213 1),(R (R (R Z5173 u78 78) u106 106) u109 109),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1403,(R (R Z6395 u24 24) u88 88),Z1403,Z1403⟩,⟨(R u113 Z2623 113),Z7774,(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3616⟩,⟨⟨(R u65 Z446 65),(R Z5366 u106 106),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z6877 u68 68) u108 108),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R Z2779 u62 62),Z3826⟩,⟨⟨(R u79 Z752 79),(R (R Z5556 u90 90) u102 102),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R (R Z1918 u102 102) u109 109),Z7118,(R (R Z1918 u102 102) u109 109),(R (R Z1918 u102 102) u109 109)⟩,(R u63 Z3024 63),(R Z4536 u109 109)⟩,⟨⟨Z1086,(R (R Z5769 u106 106) u109 109),Z1086,Z1086⟩,⟨(R (R Z2240 u108 108) u111 111),(R (R Z7529 u24 24) u88 88),(R (R Z2240 u108 108) u111 111),(R (R Z2240 u108 108) u111 111)⟩,(R (R u127 (R Z3263 u111 111) 127) u128 128),Z4865⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z5076 u78 78),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1235,(R Z5955 u68 68),Z1235,Z1235⟩,⟨(R u49 Z2509 49),Z7577,(R u49 Z2509 49),(R u49 Z2509 49)⟩,Z3376⟩,⟨⟨Z265,(R Z5238 u102 102),Z265,Z265⟩,⟨Z1470,Z6619,Z1470,Z1470⟩,Z2680,Z3661⟩,⟨⟨(R Z536 u12 12),(R Z5420 u90 90),(R Z536 u12 12),(R Z536 u12 12)⟩,⟨Z1770,(R (R Z6957 u24 24) u88 88),Z1770,Z1770⟩,(R u127 Z2847 127),Z3882⟩,⟨⟨Z940,(R Z5623 u102 102),Z940,Z940⟩,⟨(R u104 Z2013 104),(R (R Z7312 u24 24) u88 88),(R u104 Z2013 104),(R u104 Z2013 104)⟩,Z3094,(R Z4624 u106 106)⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),(R (R (R Z5108 u78 78) u90 90) u106 106),(R u82 (R u65 Z69 65) 82),(R u82 (R u65 Z69 65) 82)⟩,⟨Z1300,Z6071,Z1300,Z1300⟩,⟨(R u113 Z2535 113),Z7694,(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3456⟩,⟨⟨(R u15 Z308 15),(R Z5277 u102 102),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1508,(R (R (R Z6765 u24 24) u68 68) u88 88),Z1508,Z1508⟩,Z2698,Z3707⟩,⟨⟨(R u15 Z619 15),(R Z5488 u106 106),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨Z1815,Z6999,Z1815,Z1815⟩,Z2912,(R Z4168 u78 78)⟩,⟨⟨Z990,(R Z5710 u106 106),Z990,Z990⟩,⟨Z2090,(R (R Z7491 u24 24) u88 88),Z2090,Z2090⟩,(R u127 (R u126 Z3152 126) 127),(R (R Z4761 u78 78) u106 106)⟩⟩,⟨⟨⟨Z148,(R (R Z5152 u78 78) u109 109),Z148,Z148⟩,⟨Z1375,(R (R Z6350 u24 24) u88 88),Z1375,Z1375⟩,⟨(R u113 (R u82 Z2574 82) 113),Z7742,(R u113 (R u82 Z2574 82) 113),(R u113 (R u82 Z2574 82) 113)⟩,Z3543⟩,⟨⟨(R (R Z378 u24 24) u40 40),(R (R Z5331 u90 90) u102 102),(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z6842 u68 68),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,(R u113 Z2745 113),Z3741⟩,⟨⟨(R Z696 u46 46),(R (R Z5537 u90 90) u109 109),(R Z696 u46 46),(R Z696 u46 46)⟩,⟨(R Z1844 u40 40),(R (R Z7068 u24 24) u88 88),(R Z1844 u40 40),(R Z1844 u40 40)⟩,Z2979,(R (R Z4388 u90 90) u102 102)⟩,⟨⟨Z1057,Z5741,Z1057,Z1057⟩,⟨Z2152,(R (R Z7513 u24 24) u88 88),Z2152,Z2152⟩,(R u63 Z3234 63),(R (R Z4819 u90 90) u106 106)⟩⟩,⟨⟨⟨(R u65 Z227 65),Z5198,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1412,Z6463,Z1412,Z1412⟩,⟨(R u113 Z2634 113),Z7807,(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3620⟩,⟨⟨(R u65 Z452 65),Z5376,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6893,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u126 Z2790 126),Z3831⟩,⟨⟨(R u15 Z761 15),(R (R (R Z5567 u90 90) u106 106) u109 109),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1930,Z7131,Z1930,Z1930⟩,(R u127 Z3049 127),(R Z4564 u106 106)⟩,⟨⟨(R u82 Z1108 82),(R Z5780 u109 109),(R u82 Z1108 82),(R u82 Z1108 82)⟩,⟨Z2250,(R (R Z7537 u24 24) u88 88),Z2250,Z2250⟩,Z3317,(R Z4873 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z5080 u78 78),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1260,(R Z5991 u68 68),Z1260,Z1260⟩,⟨(R u49 Z2514 49),(R Z7647 u108 108),(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3394⟩,⟨⟨Z271,Z5256,Z271,Z271⟩,⟨Z1492,Z6663,Z1492,Z1492⟩,Z2685,Z3671⟩,⟨⟨(R u79 (R u76 Z545 76) 79),(R Z5436 u106 106),(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨Z1786,Z6982,Z1786,Z1786⟩,Z2855,(R Z3980 u78 78)⟩,⟨⟨Z949,(R Z5654 u102 102),Z949,Z949⟩,⟨(R u104 Z2063 104),(R (R Z7318 u24 24) u88 88),(R u104 Z2063 104),(R u104 Z2063 104)⟩,Z3106,(R (R Z4656 u106 106) u109 109)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z5127 u78 78),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z1309 u18 18),(R (R Z6114 u24 24) u88 88),(R Z1309 u18 18),(R Z1309 u18 18)⟩,⟨(R u49 Z2542 49),Z7706,(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3465⟩,⟨⟨(R u79 Z331 79),Z5289,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1517,(R (R (R Z6794 u24 24) u68 68) u88 88),Z1517,Z1517⟩,(R u49 Z2705 49),Z3718⟩,⟨⟨(R u79 Z656 79),(R Z5510 u90 90),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1821,Z7010,Z1821,Z1821⟩,(R u113 Z2940 113),(R Z4200 u90 90)⟩,⟨⟨(R u82 Z1000 82),Z5715,(R u82 Z1000 82),(R u82 Z1000 82)⟩,⟨(R (R Z2130 u106 106) u109 109),(R (R Z7498 u24 24) u88 88),(R (R Z2130 u106 106) u109 109),(R (R Z2130 u106 106) u109 109)⟩,(R u126 Z3208 126),(R Z4775 u102 102)⟩⟩,⟨⟨⟨(R Z163 u12 12),(R (R (R Z5158 u78 78) u102 102) u106 106),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1392,(R (R Z6363 u24 24) u88 88),Z1392,Z1392⟩,⟨Z2594,(R Z7754 u108 108),Z2594,Z2594⟩,Z3575⟩,⟨⟨(R u1 Z408 1),Z5341,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1629,(R Z6848 u68 68),Z1629,Z1629⟩,Z2757,Z3773⟩,⟨⟨(R u15 Z728 15),(R Z5543 u90 90),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R (R Z1868 u68 68) u108 108),(R (R Z7085 u24 24) u88 88),(R (R Z1868 u68 68) u108 108),(R (R Z1868 u68 68) u108 108)⟩,(R Z2988 u62 62),Z4432⟩,⟨⟨(R Z1070 u81 81),(R Z5758 u102 102),(R Z1070 u81 81),(R Z1070 u81 81)⟩,⟨Z2191,(R (R Z7519 u24 24) u88 88),Z2191,Z2191⟩,(R u63 Z3245 63),(R Z4842 u106 106)⟩⟩,⟨⟨⟨(R u65 Z238 65),Z5212,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u76 Z1428 76),Z6527,(R u76 Z1428 76),(R u76 Z1428 76)⟩,⟨Z2652,(R Z7835 u108 108),Z2652,Z2652⟩,Z3637⟩,⟨⟨Z478,(R (R Z5383 u102 102) u106 106),Z478,Z478⟩,⟨Z1723,Z6920,Z1723,Z1723⟩,(R Z2802 u102 102),Z3848⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z5584 u90 90),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R (R Z1945 u40 40) u46 46),Z7146,(R (R Z1945 u40 40) u46 46),(R (R Z1945 u40 40) u46 46)⟩,(R u127 Z3057 127),(R Z4589 u102 102)⟩,⟨⟨(R u82 Z1121 82),(R (R Z5791 u102 102) u109 109),(R u82 Z1121 82),(R u82 Z1121 82)⟩,⟨(R (R Z2265 u12 12) u48 48),(R (R Z7544 u24 24) u88 88),(R (R Z2265 u12 12) u48 48),(R (R Z2265 u12 12) u48 48)⟩,Z3324,(R Z4889 u109 109)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20511 ok20511)
