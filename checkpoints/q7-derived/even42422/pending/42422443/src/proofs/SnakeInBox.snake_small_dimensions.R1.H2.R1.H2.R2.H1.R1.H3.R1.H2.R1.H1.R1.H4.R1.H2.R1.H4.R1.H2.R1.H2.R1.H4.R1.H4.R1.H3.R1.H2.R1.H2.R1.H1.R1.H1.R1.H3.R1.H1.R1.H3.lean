import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s36212 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3490065) (lf 6936642381429482881036) (lf 57349)) (node (lf 8191210140627507527822) (lf 9298140877041540218896) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 129756332327052) (lf 12214255668) (lf 129756332327052) (lf 129756332327052)) (node (lf 15638257831) (lf 1004410478975811604) (lf 15638257831) (lf 15638257831))) (node (node (lf 1138699) (lf 3162443) (lf 7305757411287486660628) (lf 1138699)) (node (lf 91277957943850287122169870) (lf 1008911876090232856) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 8929188018558074372242) (lf 138550948364346) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16040911055) (lf 1099000916034355242) (lf 16040911055) (lf 16040911055))) (node (node (lf 88520417976457) (lf 3539313) (lf 936846584397054000) (lf 88520417976457)) (node (lf 8120606745) (lf 117658213859356) (lf 8120606745) (lf 8120606745)) (node (lf 1777753) (lf 8855419053356566134862) (lf 1777753) (lf 1777753)) (node (lf 136905641205973) (lf 107764958068804) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 5972893705) (lf 702640710196887568) (lf 9003074055346641010738) (lf 5972893705)) (node (lf 12953567392) (lf 1116998268757737516) (lf 12953567392) (lf 12953567392)) (node (lf 1827023) (lf 1004417075240370184) (lf 1827023) (lf 1827023)) (node (lf 114852675792889672658288700) (lf 1062972121699680338) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 1597575) (lf 3408159) (lf 882782497342357516) (lf 1597575)) (node (lf 15100813457) (lf 95660598984728) (lf 15100813457) (lf 15100813457)) (node (lf 131405532684431) (lf 13825065012) (lf 131405532684431) (lf 131405532684431)) (node (lf 16175145191) (lf 1062972117538930708) (lf 16175145191) (lf 16175145191))) (node (node (lf 13624500363) (lf 3195219) (lf 9002920916466635718676) (lf 13624500363)) (node (lf 62125695688721) (lf 981901273039798296) (lf 62125695688721) (lf 62125695688721)) (node (lf 51133264076821) (lf 8855392024062220468288) (lf 51133264076821) (lf 51133264076821)) (node (lf 111225898279995991999184944) (lf 14966030384) (lf 111225898279995991999184944) (lf 111225898279995991999184944))) (node (node (lf 10134659219) (lf 3359103) (lf 891820483057057840) (lf 10134659219)) (node (lf 9224227824150620029098) (lf 8265105201110486532124) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 136903762043093) (lf 9298167936022699835476) (lf 136903762043093) (lf 136903762043093)) (node (lf 16712130791) (lf 1004421477447696454) (lf 16712130791) (lf 16712130791))) (node (node (lf 14698111115) (lf 1134986279256424464) (lf 8560226106682844512324) (lf 14698111115)) (node (lf 14295801989) (lf 1080980466318344236) (lf 14295801989) (lf 14295801989)) (node (lf 876645) (lf 860278797688422412) (lf 876645) (lf 876645)) (node (lf 1007727) (lf 1062977068226936936) (lf 1007727) (lf 1007727)))) (node (node (node (lf 1155205) (lf 3408175) (lf 7674728317161321299980) (lf 1155205)) (node (lf 100617059360903) (lf 837765192095219736) (lf 100617059360903) (lf 100617059360903)) (node (lf 1513271053890756624) (lf 1008926169741606964) (lf 1513271053890756624) (lf 1513271053890756624)) (node (lf 15906726059) (lf 1004418176765280294) (lf 15906726059) (lf 15906726059))) (node (node (lf 10537246853) (lf 3244381) (lf 801731996492890150) (lf 10537246853)) (node (lf 102266796662930) (lf 927827290380140572) (lf 102266796662930) (lf 102266796662930)) (node (lf 134704738771141) (lf 117661971955796) (lf 134704738771141) (lf 134704738771141)) (node (lf 7852679219) (lf 1004418177570586674) (lf 7852679219) (lf 7852679219))) (node (node (lf 83418980840616371656237074) (lf 548908) (lf 972888576092618800) (lf 83418980840616371656237074)) (node (lf 35738221977629) (lf 100059182432300) (lf 35738221977629) (lf 35738221977629)) (node (lf 104576584825608357357961242) (lf 122606687084582) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 136905775554793) (lf 1004421477716131914) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 103914386186381) (lf 1080943082922737680) (lf 9002984000946279481426) (lf 103914386186381)) (node (lf 1035945575395639430) (lf 11677368366) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1990887) (lf 909832137485139980) (lf 1990887) (lf 1990887)) (node (lf 8658067577) (lf 6936642379230459625480) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 11208417415) (lf 3473729) (lf 8560054943508725055508) (lf 11208417415)) (node (lf 128654538793098) (lf 119852807651352) (lf 128654538793098) (lf 128654538793098)) (node (lf 63227757748243) (lf 138550679928886) (lf 63227757748243) (lf 63227757748243)) (node (lf 139104396091621) (lf 1004410480452206634) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 13892968591) (lf 3178857) (lf 972870983906361386) (lf 13892968591)) (node (lf 3691307031) (lf 7084387479601361141788) (lf 3691307031) (lf 3691307031)) (node (lf 47834326425623) (lf 136354475212896) (lf 47834326425623) (lf 47834326425623)) (node (lf 66528306159669) (lf 1044957721713770556) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 5838675991) (lf 1135043453861691459) (lf 1044953867785797680) (lf 5838675991)) (node (lf 138551150198940) (lf 1116992771199516716) (lf 138551150198940) (lf 138551150198940)) (node (lf 53332555767837) (lf 1004396184519131144) (lf 53332555767837) (lf 53332555767837)) (node (lf 16980599003) (lf 122609505894480) (lf 16980599003) (lf 16980599003))) (node (node (lf 778267) (lf 123154966773776) (lf 778267) (lf 778267)) (node (lf 8634058124478159274122) (lf 116559910174766) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 15906676933) (lf 1062926485121916940) (lf 15906676933) (lf 15906676933)) (node (lf 3326211) (lf 9002812823478508863496) (lf 3326211) (lf 3326211))))) (node (node (node (node (lf 548869) (lf 3178773) (lf 7969660049559096819724) (lf 548869)) (node (lf 4362346525) (lf 9298275985030361579536) (lf 4362346525) (lf 4362346525)) (node (lf 61028331806791) (lf 864793387331960884) (lf 61028331806791) (lf 61028331806791)) (node (lf 16577781927) (lf 1004413777510744084) (lf 16577781927) (lf 16577781927))) (node (node (lf 2885804043) (lf 3293515) (lf 7969840197942238478356) (lf 2885804043)) (node (lf 131403384971431) (lf 13825064984) (lf 131403384971431) (lf 131403384971431)) (node (lf 51133264076883) (lf 116561118134336) (lf 51133264076883) (lf 51133264076883)) (node (lf 1974385) (lf 108864469516336) (lf 1974385) (lf 1974385))) (node (node (lf 720655664502898824) (lf 3342709) (lf 1062947375842476080) (lf 720655664502898824)) (node (lf 94902964506261946789871642) (lf 136349911810076) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 66526963769431) (lf 9150666037728258162766) (lf 66526963769431) (lf 66526963769431)) (node (lf 1135043461982863572) (lf 1044942872669577284) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 1946378251) (lf 8264843985735028801552) (lf 7969930291925018607676) (lf 1946378251)) (node (lf 680003) (lf 14630469676) (lf 680003) (lf 680003)) (node (lf 53332555800609) (lf 74773166784520) (lf 53332555800609) (lf 53332555800609)) (node (lf 139105067245805) (lf 122610042765400) (lf 139105067245805) (lf 139105067245805)))) (node (node (node (lf 1089541) (lf 3522847) (lf 972854491231944716) (lf 1089541)) (node (lf 352291) (lf 105557411594264) (lf 352291) (lf 352291)) (node (lf 8781650092566125265038) (lf 16107044916) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16712016101) (lf 1099000914557960212) (lf 16712016101) (lf 16712016101))) (node (node (lf 24740957921293) (lf 3424597) (lf 7969939277134040809492) (lf 24740957921293)) (node (lf 62126769446929) (lf 1008926169741606936) (lf 62126769446929) (lf 62126769446929)) (node (lf 64327672045637) (lf 9298140903429819285568) (lf 64327672045637) (lf 64327672045637)) (node (lf 111225898279994892218925104) (lf 129749620351024) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 12013723795) (lf 3506559) (lf 972885277557686320) (lf 12013723795)) (node (lf 1548349) (lf 8855446047466539712540) (lf 1548349) (lf 1548349)) (node (lf 123159866687700) (lf 8855419057754612645974) (lf 123159866687700) (lf 123159866687700)) (node (lf 16577880247) (lf 1044957722384859206) (lf 16577880247) (lf 16577880247))) (node (node (lf 51129505521685) (lf 95667175669776) (lf 8560235113882099269700) (lf 51129505521685)) (node (lf 47834057990151) (lf 1117010363385823276) (lf 47834057990151) (lf 47834057990151)) (node (lf 942183) (lf 765688908842614796) (lf 942183) (lf 942183)) (node (lf 115457138689183988937637950) (lf 1099005860212703327) (lf 115457138689183988937637950) (lf 115457138689183988937637950)))) (node (node (node (lf 1613957) (lf 3244337) (lf 8707800028486463782924) (lf 1613957)) (node (lf 1908903) (lf 954858784151683096) (lf 1908903) (lf 1908903)) (node (lf 132506252353743) (lf 1135039055815114804) (lf 132506252353743) (lf 132506252353743)) (node (lf 16846250155) (lf 1044940128051331110) (lf 16846250155) (lf 16846250155))) (node (node (lf 5301739535) (lf 3375457) (lf 936839987327270950) (lf 5301739535)) (node (lf 4094074931) (lf 1116978477548273692) (lf 4094074931) (lf 4094074931)) (node (lf 1098997070630109380) (lf 136353669906516) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 16577896691) (lf 1044957721042681906) (lf 16577896691) (lf 16577896691))) (node (node (lf 117108525670547) (lf 12885426211) (lf 945870276460675120) (lf 117108525670547)) (node (lf 68723839311901) (lf 113254932578348) (lf 68723839311901) (lf 68723839311901)) (node (lf 1126021967331868874) (lf 122609640030271) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 1121531563521933528) (lf 1044946171204460618) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 103914386137229) (lf 9150404794865009737744) (lf 1098997064119582808) (lf 103914386137229)) (node (lf 12175328519692063694914) (lf 1080959575597154350) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 1876069) (lf 936825694683004940) (lf 1876069) (lf 1876069)) (node (lf 8658034801) (lf 9002677715489687502856) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 1122313) (lf 3178821) (lf 882786895388868628) (lf 1122313)) (node (lf 26941055131661) (lf 138546787024920) (lf 26941055131661) (lf 26941055131661)) (node (lf 102158438020455122562727954) (lf 8265105215404137693238) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 1135039063399416036) (lf 909820589593149482) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 26939175854089) (lf 3342697) (lf 1098971775351783466) (lf 26939175854089)) (node (lf 1107989974220161190) (lf 8264979100320919928860) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 119311441748167) (lf 138555109113976) (lf 119311441748167) (lf 119311441748167)) (node (lf 66528305913909) (lf 891820491177246788) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 14429642899) (lf 79168327057424) (lf 129749620588592) (lf 14429642899)) (node (lf 516155) (lf 927843783054671916) (lf 516155) (lf 516155)) (node (lf 12839366271999406669852) (lf 860285394489851912) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 16846250203) (lf 1062963874087403600) (lf 16846250203) (lf 16846250203))) (node (node (lf 1319063) (lf 7896134284241535614992) (lf 1319063) (lf 1319063)) (node (lf 15906463941) (lf 131953073193006) (lf 15906463941) (lf 15906463941)) (node (lf 1876165) (lf 860278798225293332) (lf 1876165) (lf 1876165)) (node (lf 3227913) (lf 7674728314962298044424) (lf 3227913) (lf 3227913))))) (node (node (node (node (lf 286739) (lf 3326229) (lf 9002677717688710758412) (lf 286739)) (node (lf 6509830169) (lf 864776894657298456) (lf 6509830169) (lf 6509830169)) (node (lf 100949364644900102929432590) (lf 1135009369000722484) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 66528037642343) (lf 1004418175557320724) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 9597722763) (lf 3490127) (lf 9002857866071852417044) (lf 9597722763)) (node (lf 1071961176664260750) (lf 15033171992) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 51132995625029) (lf 131954281152576) (lf 51132995625029) (lf 51132995625029)) (node (lf 70926084186217) (lf 114362027737136) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 936836693155233928) (lf 3506553) (lf 909830483788398640) (lf 936836693155233928)) (node (lf 103916399648939) (lf 8265069172313467502620) (lf 103916399648939) (lf 103916399648939)) (node (lf 53332287332377) (lf 8265105231896812109908) (lf 53332287332377) (lf 53332287332377)) (node (lf 8121147507) (lf 1062972120760156228) (lf 8121147507) (lf 8121147507))) (node (node (lf 6107389979) (lf 819734300642869264) (lf 945859282015502396) (lf 6107389979)) (node (lf 1728707) (lf 16912449580) (lf 1728707) (lf 1728707)) (node (lf 106390194929471084095471648) (lf 1044957718224109576) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 139105000128748) (lf 1098997064119607384) (lf 139105000128748) (lf 139105000128748)))) (node (node (node (lf 1409392645) (lf 3309863) (lf 1098955282677366796) (lf 1409392645)) (node (lf 1368103) (lf 117653515894808) (lf 1368103) (lf 1368103)) (node (lf 53331750412305) (lf 963883575726948404) (lf 53331750412305) (lf 53331750412305)) (node (lf 7449976939) (lf 860285396503117862) (lf 7449976939) (lf 7449976939))) (node (node (lf 9887652997285959254020) (lf 3539287) (lf 8707836061681529323540) (lf 9887652997285959254020)) (node (lf 32439284441139) (lf 1117015860944044056) (lf 32439284441139) (lf 32439284441139)) (node (lf 102762974726248130400632852) (lf 9298276011418640646208) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 132507057856721) (lf 134153237332016) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 14161436819) (lf 1080943082922598416) (lf 1098986069003108400) (lf 14161436819)) (node (lf 68723839311931) (lf 95661001654316) (lf 68723839311931) (lf 68723839311931)) (node (lf 136354476007636) (lf 9298167937122211463254) (lf 136354476007636) (lf 136354476007636)) (node (lf 2039929) (lf 1098987168514957382) (lf 2039929) (lf 2039929))) (node (node (lf 51131384569869) (lf 9297942718657935556624) (lf 1044942872669552708) (lf 51131384569869)) (node (lf 12027736546106338197510) (lf 1135026961187029036) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 942147) (lf 1004400582834143244) (lf 942147) (lf 942147)) (node (lf 2056383) (lf 5460866824533992112136) (lf 2056383) (lf 2056383)))) (node (node (node (lf 4764803079) (lf 3326259) (lf 8707908114877520871436) (lf 4764803079)) (node (lf 32438747504683) (lf 1116988373152940056) (lf 32438747504683) (lf 32438747504683)) (node (lf 15101206673) (lf 8265006136212335362102) (lf 15101206673) (lf 15101206673)) (node (lf 13429788193594314408036) (lf 1062972118746890278) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 9731956875) (lf 3490145) (lf 1098969576328527910) (lf 9731956875)) (node (lf 64325524299827) (lf 95667980976156) (lf 64325524299827) (lf 64325524299827)) (node (lf 1098995421161226388) (lf 131955757547606) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 16577880275) (lf 1004410481660166204) (lf 16577880275) (lf 16577880275))) (node (node (lf 116558702747794) (lf 16643981379) (lf 1062963868517138480) (lf 116558702747794)) (node (lf 68723570745373) (lf 131948911951916) (lf 68723570745373) (lf 68723570745373)) (node (lf 9224371956382669815962) (lf 630578720997998600) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 136905574121688) (lf 1062972121162809418) (lf 136905574121688) (lf 136905574121688))) (node (node (lf 846764701413228684) (lf 8265006115321614434320) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 99740291233317385788735498) (lf 9150404811357684154414) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7852630117) (lf 972854491702034444) (lf 7852630117) (lf 7852630117)) (node (lf 8657838145) (lf 846751500763267080) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 9739988966106397196292) (lf 3293509) (lf 972858889278455828) (lf 9739988966106397196292)) (node (lf 59926403964941) (lf 954863182198259736) (lf 59926403964941) (lf 59926403964941)) (node (lf 118211795902611) (lf 7822284280641524072506) (lf 118211795902611) (lf 118211795902611)) (node (lf 7449927727) (lf 1004421475568648234) (lf 7449927727) (lf 7449927727))) (node (node (lf 44533509398541) (lf 3260781) (lf 8560136020396645777450) (lf 44533509398541)) (node (lf 4362526773) (lf 7822284264148849655836) (lf 4362526773) (lf 4362526773)) (node (lf 119311441649815) (lf 8855392031758801862734) (lf 119311441649815) (lf 119311441649815)) (node (lf 112434528969722038816768052) (lf 909834883244310596) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 963870385950048390) (lf 9663873040) (lf 1099008059235991600) (lf 963870385950048390)) (node (lf 1564859) (lf 1116994970222805036) (lf 1564859) (lf 1564859)) (node (lf 1826911) (lf 1004410478170505224) (lf 1826911) (lf 1826911)) (node (lf 2072701) (lf 1099000918584492112) (lf 2072701) (lf 2072701))) (node (node (lf 1269911) (lf 8265096187314162008080) (lf 1269911) (lf 1269911)) (node (lf 14027366541) (lf 8043735274921919152174) (lf 14027366541) (lf 14027366541)) (node (lf 7047274567) (lf 81370236190740) (lf 7047274567) (lf 7047274567)) (node (lf 3178765) (lf 7969930263337716285448) (lf 3178765) (lf 3178765))))) (node (node (node (node (lf 1204357) (lf 3473693) (lf 6936741460621285212172) (lf 1204357)) (node (lf 10805813393) (lf 1008892084880637976) (lf 10805813393) (lf 10805813393)) (node (lf 131405666967751) (lf 1008911876090232884) (lf 131405666967751) (lf 131405666967751)) (node (lf 1621361843598311524) (lf 122605479362580) (lf 1621361843598311524) (lf 1621361843598311524))) (node (node (lf 11476787339) (lf 3260753) (lf 882786896999645204) (lf 11476787339)) (node (lf 26941189365777) (lf 954876376337989656) (lf 26941189365777) (lf 26941189365777)) (node (lf 46734814781461) (lf 8043708263219759530048) (lf 46734814781461) (lf 46734814781461)) (node (lf 70926084186161) (lf 122609640030256) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 5570207763) (lf 3391869) (lf 103360267518000) (lf 5570207763)) (node (lf 138001394393259) (lf 8855392004271011168284) (lf 138001394393259) (lf 138001394393259)) (node (lf 12691792317210438565912) (lf 9150566961834990714964) (lf 12691792317210438565912) (lf 12691792317210438565912)) (node (lf 7986896951) (lf 909835989198389318) (lf 7986896951) (lf 7986896951))) (node (node (lf 14698127515) (lf 981863889644126224) (lf 8707908141265799938108) (lf 14698127515)) (node (lf 1459221259480481796) (lf 1117005965339246636) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 123709958062240) (lf 1098953083654496264) (lf 123709958062240) (lf 123709958062240)) (node (lf 139104597409980) (lf 129749620613212) (lf 139104597409980) (lf 139104597409980)))) (node (node (node (lf 10000343173) (lf 3309867) (lf 7674692288364302270476) (lf 10000343173)) (node (lf 11745419399) (lf 136347495268376) (lf 11745419399) (lf 11745419399)) (node (lf 1513262256791076880) (lf 1008922871206674484) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 7181262891) (lf 1004410480183771174) (lf 7181262891) (lf 7181262891))) (node (node (lf 10537246859) (lf 3277145) (lf 1098959680724238356) (lf 10537246859)) (node (lf 102816619585683) (lf 1135043453861691416) (lf 102816619585683) (lf 102816619585683)) (node (lf 119311307530389) (lf 123159127523406) (lf 119311307530389) (lf 119311307530389)) (node (lf 132507124957392) (lf 882810542271004722) (lf 132507124957392) (lf 132507124957392))) (node (node (lf 46731190542357) (lf 107214061027352) (lf 1044943972181000240) (lf 46731190542357)) (node (lf 33539064438813) (lf 1008901980485435436) (lf 33539064438813) (lf 33539064438813)) (node (lf 51133398278171) (lf 9298239996915272777818) (lf 51133398278171) (lf 51133398278171)) (node (lf 8121131113) (lf 1004417079669555274) (lf 8121131113) (lf 8121131113))) (node (node (lf 85837127663780156267462668) (lf 9664102416) (lf 8560262142076933308496) (lf 85837127663780156267462668)) (node (lf 118211393151111) (lf 1135039055815114796) (lf 118211393151111) (lf 118211393151111)) (node (lf 1925349) (lf 1004410478438940684) (lf 1925349) (lf 1925349)) (node (lf 1958111) (lf 7231754255613330292744) (lf 1958111) (lf 1958111)))) (node (node (node (lf 11208302727) (lf 3350935) (lf 9002758786880050085908) (lf 11208302727)) (node (lf 102816082649227) (lf 105557411659800) (lf 102816082649227) (lf 102816082649227)) (node (lf 1728595) (lf 116560447045686) (lf 1728595) (lf 1728595)) (node (lf 13429788193594314358828) (lf 105014769352746) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 11745222795) (lf 3195235) (lf 7674728331454972461094) (lf 11745222795)) (node (lf 7852171285) (lf 10469408796) (lf 7852171285) (lf 7852171285)) (node (lf 48934106587159) (lf 131956025983066) (lf 48934106587159) (lf 48934106587159)) (node (lf 16309182643) (lf 1004418178241675324) (lf 16309182643) (lf 16309182643))) (node (node (lf 1237015) (lf 1008922877850550356) (lf 1044950569250865200) (lf 1237015)) (node (lf 139101174472861) (lf 954863182198259756) (lf 139101174472861) (lf 139101174472861)) (node (lf 68725718605909) (lf 1004384089891045384) (lf 68725718605909) (lf 68725718605909)) (node (lf 8255332411) (lf 1004418179583852624) (lf 8255332411) (lf 8255332411))) (node (node (lf 270351) (lf 113259361976336) (lf 270351) (lf 270351)) (node (lf 15772377291) (lf 8855301942174068244526) (lf 15772377291) (lf 15772377291)) (node (lf 16443580645) (lf 1044940126306500620) (lf 16443580645) (lf 16443580645)) (node (lf 3219847) (lf 972852292208689160) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1188963496839159812) (lf 3227975) (lf 1098959680723877908) (lf 1188963496839159812)) (node (lf 59927477723149) (lf 12482723864) (lf 59927477723149) (lf 59927477723149)) (node (lf 133605361377491) (lf 116560715481146) (lf 133605361377491) (lf 133605361377491)) (node (lf 16175194319) (lf 1044957720505810986) (lf 16175194319) (lf 16175194319))) (node (node (lf 82209907429036952849072136) (lf 3375473) (lf 8707908131370195288106) (lf 82209907429036952849072136)) (node (lf 8120705079) (lf 9150449837458353291292) (lf 8120705079) (lf 8120705079)) (node (lf 8191327264458147414166) (lf 8265105228598277226574) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 136905641320661) (lf 945863680263340100) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 1677893641) (lf 1080943082922508304) (lf 9002893911361545863218) (lf 1677893641)) (node (lf 4362575921) (lf 954868679756480556) (lf 4362575921) (lf 4362575921)) (node (lf 778319) (lf 909801897895477256) (lf 778319) (lf 778319)) (node (lf 68727329366077) (lf 122609640112210) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 1237135) (lf 8265105194513416765456) (lf 1237135) (lf 1237135)) (node (lf 114362766885004) (lf 9150666020136072118318) (lf 114362766885004) (lf 114362766885004)) (node (lf 6912794663) (lf 846758100181942292) (lf 6912794663) (lf 6912794663)) (node (lf 3326221) (lf 8707836055084459556872) (lf 3326221) (lf 3326221)))))) (node (node (node (node (node (lf 90117) (lf 3522833) (lf 7231790286609372577804) (lf 90117)) (node (lf 1318945) (lf 9150593946049359642640) (lf 1318945) (lf 1318945)) (node (lf 1695823) (lf 954863182198259764) (lf 1695823) (lf 1695823)) (node (lf 16040911047) (lf 891794096455729172) (lf 16040911047) (lf 16040911047))) (node (node (lf 1812045835) (lf 3195211) (lf 7453331363877431509012) (lf 1812045835)) (node (lf 91277957943850287122137102) (lf 1080969471201902616) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 8929206032956583854226) (lf 8043735281518988918842) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 16040911023) (lf 107764957872176) (lf 16040911023) (lf 16040911023))) (node (node (lf 114908697043081) (lf 3178869) (lf 972875381952888880) (lf 114908697043081)) (node (lf 8120705049) (lf 119857237147676) (lf 8120705049) (lf 8120705049)) (node (lf 53332287348821) (lf 9298140911126400680014) (lf 53332287348821) (lf 53332287348821)) (node (lf 139104664461525) (lf 107758515617860) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 84628054144109948558278664) (lf 7084252365015470014480) (lf 882808887232200764) (lf 84628054144109948558278664)) (node (lf 565315) (lf 1135012667535654956) (lf 565315) (lf 565315)) (node (lf 1843297) (lf 1004418174752014344) (lf 1843297) (lf 1843297)) (node (lf 114852675792889672121417788) (lf 1098993765584724050) (lf 114852675792889672121417788) (lf 114852675792889672121417788)))) (node (node (node (lf 1204363) (lf 3440927) (lf 891789696731316236) (lf 1204363)) (node (lf 15101075617) (lf 3490021400) (lf 15101075617) (lf 15101075617)) (node (lf 8781650092566125297862) (lf 14227767348) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16712016103) (lf 1098959680724000788) (lf 16712016103) (lf 16712016103))) (node (node (lf 7453250302387237781643) (lf 3227987) (lf 7969930269934786052116) (lf 7453250302387237781643)) (node (lf 35737416605713) (lf 1008922871206674456) (lf 35737416605713) (lf 35737416605713)) (node (lf 64327403610181) (lf 9150539929242110165056) (lf 64327403610181) (lf 64327403610181)) (node (lf 111225344864161882050265136) (lf 127550328660016) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 10403094675) (lf 3383707) (lf 909834881834975280) (lf 10403094675)) (node (lf 9224227824150620029082) (lf 8265123215508996046876) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 136904298930391) (lf 9150666041026793046100) (lf 136904298930391) (lf 136904298930391)) (node (lf 16712130775) (lf 108858027245638) (lf 16712130775) (lf 16712130775))) (node (node (lf 14698373275) (lf 783705503489703952) (lf 8707800059272789360708) (lf 14698373275)) (node (lf 1026937276495052932) (lf 1117009263874179116) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 942181) (lf 747674510333100044) (lf 942181) (lf 942181)) (node (lf 1007711) (lf 1062977062656868447) (lf 1007711) (lf 1007711)))) (node (node (node (lf 13221601413) (lf 3506479) (lf 882782498953134092) (lf 13221601413)) (node (lf 127005875364007) (lf 864786790262095896) (lf 127005875364007) (lf 127005875364007)) (node (lf 15101206735) (lf 1135026961187029044) (lf 15101206735) (lf 15101206735)) (node (lf 16040943819) (lf 1004421475300212774) (lf 16040943819) (lf 16040943819))) (node (node (lf 702640716170477700) (lf 3277149) (lf 846767993437683750) (lf 702640716170477700)) (node (lf 133053390700723) (lf 954848888547016732) (lf 133053390700723) (lf 133053390700723)) (node (lf 119311307415701) (lf 119860995244116) (lf 119311307415701) (lf 119311307415701)) (node (lf 7986896979) (lf 1004421476105519154) (lf 7986896979) (lf 7986896979))) (node (node (lf 83418980840614172431630340) (lf 1597484) (lf 111056849027120) (lf 83418980840614172431630340)) (node (lf 68723839311925) (lf 102258474123308) (lf 68723839311925) (lf 68723839311925)) (node (lf 104576584825608357357895706) (lf 12818571312) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 136905775554777) (lf 111057050501194) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 88521223348365) (lf 7084369458605781860368) (lf 1044950569250947154) (lf 88521223348365)) (node (lf 8486466157489704943750) (lf 927837185984856110) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1990891) (lf 909804096918732812) (lf 1990891) (lf 1990891)) (node (lf 8658067569) (lf 7305577260705321746440) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 13355901063) (lf 3506497) (lf 9002776801278559600660) (lf 13355901063)) (node (lf 128655344099466) (lf 123151745187864) (lf 128655344099466) (lf 128655344099466)) (node (lf 102158438020456222141603906) (lf 8043708257722201391158) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16175177957) (lf 891817740988891178) (lf 16175177957) (lf 16175177957))) (node (node (lf 7600842263877932630150) (lf 3211625) (lf 93464662769706) (lf 7600842263877932630150)) (node (lf 100617327796375) (lf 102265050841116) (lf 100617327796375) (lf 100617327796375)) (node (lf 103366625961301253300994070) (lf 138553498501216) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 68727329415221) (lf 1062952873400983612) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 3691175955) (lf 702640708586242064) (lf 1062968266563715120) (lf 3691175955)) (node (lf 138551351550108) (lf 1135007169977434156) (lf 138551351550108) (lf 138551351550108)) (node (lf 68725987057693) (lf 105012487651336) (lf 68725987057693) (lf 68725987057693)) (node (lf 16980598971) (lf 1044949475577888848) (lf 16980598971) (lf 16980598971))) (node (node (lf 188431) (lf 131951059927056) (lf 188431) (lf 188431)) (node (lf 14027415749) (lf 117659421818926) (lf 14027415749) (lf 14027415749)) (node (lf 1941733) (lf 1062972117002059788) (lf 1941733) (lf 1941733)) (node (lf 3350935) (lf 7674692286165279014920) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 90119) (lf 3195157) (lf 666609716838957068) (lf 90119)) (node (lf 6509830173) (lf 85764859985944) (lf 6509830173) (lf 6509830173)) (node (lf 61028197556295) (lf 12482723892) (lf 61028197556295) (lf 61028197556295)) (node (lf 15503777959) (lf 936830092729516052) (lf 15503777959) (lf 15503777959))) (node (node (lf 2885902347) (lf 3342667) (lf 846758099980615700) (lf 2885902347)) (node (lf 131403384971407) (lf 14227767320) (lf 131403384971407) (lf 131403384971407)) (node (lf 48933972369477) (lf 117660629778496) (lf 48933972369477) (lf 48933972369477)) (node (lf 62129856946281) (lf 108858027065392) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 7674566190327676371080) (lf 3252619) (lf 1098976173398310960) (lf 7674566190327676371080)) (node (lf 94905178124558541550665770) (lf 138548935098396) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 53332287348761) (lf 9298239990318203011150) (lf 53332287348761) (lf 53332287348761)) (node (lf 1117027414004498644) (lf 1044957722250641476) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 3959660571) (lf 9150287701274697891856) (lf 936852082760745020) (lf 3959660571)) (node (lf 1614019) (lf 15033172012) (lf 1614019) (lf 1614019)) (node (lf 70925010313297) (lf 122604674056200) (lf 70925010313297) (lf 70925010313297)) (node (lf 139105067245757) (lf 1044957723592818776) (lf 139105067245757) (lf 139105067245757)))) (node (node (node (lf 872488965) (lf 3162407) (lf 76971988353036) (lf 872488965)) (node (lf 417827) (lf 360472) (lf 417827) (lf 417827)) (node (lf 8781650092016033906830) (lf 16643981364) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16712081641) (lf 860280998456541222) (lf 16712081641) (lf 16712081641))) (node (node (lf 9887580933094851559428) (lf 3424599) (lf 945837291782946836) (lf 9887580933094851559428)) (node (lf 11216124826914795126800) (lf 1117012562409111576) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 51132995510293) (lf 9150593972437638709312) (lf 51132995510293) (lf 51132995510293)) (node (lf 132507192107241) (lf 129755190755376) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 14161207443) (lf 3539327) (lf 107758314094640) (lf 14161207443)) (node (lf 35738222026805) (lf 9150593952646429409308) (lf 35738222026805) (lf 35738222026805)) (node (lf 1117015867454570708) (lf 9150566962934502342742) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 16577781975) (lf 1062958376529264710) (lf 16577781975) (lf 16577781975))) (node (node (lf 33537050976269) (lf 8264925050528321617936) (lf 9002956971651933814852) (lf 33537050976269)) (node (lf 56630687883271) (lf 1135024762163740716) (lf 56630687883271) (lf 56630687883271)) (node (lf 843843) (lf 105012756086796) (lf 843843) (lf 843843)) (node (lf 2056439) (lf 1099005867393450088) (lf 2056439) (lf 2056439)))) (node (node (node (lf 1105927) (lf 3326257) (lf 9002947933666353479692) (lf 1105927)) (node (lf 15637733513) (lf 981880382318559256) (lf 15637733513) (lf 15637733513)) (node (lf 123709085573265) (lf 7822257256844736544822) (lf 123709085573265) (lf 123709085573265)) (node (lf 15772246187) (lf 1044957720237375526) (lf 15772246187) (lf 15772246187))) (node (node (lf 5301723147) (lf 3408225) (lf 972868784883105830) (lf 5301723147)) (node (lf 3557187605) (lf 1134992876326191132) (lf 3557187605) (lf 3557187605)) (node (lf 972894631594852500) (lf 138552693194836) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 16846332147) (lf 1098976173398679602) (lf 16846332147) (lf 16846332147))) (node (node (lf 117108525670533) (lf 12885450816) (lf 972891874627551280) (lf 117108525670533)) (node (lf 33538661785629) (lf 116553870114860) (lf 33538661785629) (lf 33538661785629)) (node (lf 999919527894007962) (lf 14966030399) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 136905708437736) (lf 1044957722653294666) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 6936696433977169445004) (lf 9150422809263519252496) (lf 1099005860212703324) (lf 6936696433977169445004)) (node (lf 12175256455500754599946) (lf 7084369475098456277038) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 7315726437) (lf 1004417075508805644) (lf 7315726437) (lf 7315726437)) (node (lf 8658034785) (lf 747672308155727880) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 13745036271623) (lf 3195205) (lf 891794094777827348) (lf 13745036271623)) (node (lf 59926672416811) (lf 864791188308672536) (lf 59926672416811) (lf 59926672416811)) (node (lf 102158438020456222074355730) (lf 9150666024534118629430) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 1957999) (lf 936853737262678058) (lf 1957999) (lf 1957999))) (node (node (lf 18143082815497) (lf 3178861) (lf 9002812842170206535722) (lf 18143082815497)) (node (lf 1107989974220161174) (lf 8855274910680699322396) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 135804250415315) (lf 7896161339924160348238) (lf 135804250415315) (lf 135804250415315)) (node (lf 68727329169461) (lf 891820484734795844) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 12282159239) (lf 819734300642705424) (lf 134148203970608) (lf 12282159239)) (node (lf 516151) (lf 954865381221548076) (lf 516151) (lf 516151)) (node (lf 12839492374438441861148) (lf 1004400582565707784) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 16846250171) (lf 1062963868517261392) (lf 16846250171) (lf 16846250171))) (node (node (lf 1319055) (lf 8855364976076177129488) (lf 1319055) (lf 1319055)) (node (lf 13624713357) (lf 136351119769646) (lf 13624713357) (lf 13624713357)) (node (lf 1892455) (lf 1004393986301149204) (lf 1892455) (lf 1892455)) (node (lf 3260681) (lf 7748515291257270468616) (lf 3260681) (lf 3260681))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3424537) (lf 747674507178983436) (lf 77978150488493595035746308)) (node (lf 4362346513) (lf 10469212184) (lf 4362346513) (lf 4362346513)) (node (lf 114912858300615) (lf 12885426228) (lf 114912858300615) (lf 114912858300615)) (node (lf 13282196226605860044900) (lf 972858889748545556) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 10403029131) (lf 3178833) (lf 7674728321559367811092) (lf 10403029131)) (node (lf 1071961176664227982) (lf 16107044888) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 64327672045651) (lf 136352327729216) (lf 64327672045651) (lf 64327672045651)) (node (lf 62129722695761) (lf 114355585286192) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 936836693155217544) (lf 3187075) (lf 936852081955274800) (lf 936836693155217544)) (node (lf 103916399648923) (lf 8855364982673246896156) (lf 103916399648923) (lf 103916399648923)) (node (lf 66526426865689) (lf 9150548947436481200212) (lf 66526426865689) (lf 66526426865689)) (node (lf 8121147479) (lf 1098986074036666436) (lf 8121147479) (lf 8121147479))) (node (node (lf 10537361555) (lf 864770297587662864) (lf 972880879779774524) (lf 10537361555)) (node (lf 1613893) (lf 954876376337989676) (lf 1613893) (lf 1613893)) (node (lf 106390194929471083827036192) (lf 1062954524547579912) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (node (lf 1139548161054703804) (lf 1099000919121363032) (lf 1139548161054703804) (lf 1139548161054703804)))) (node (node (node (lf 4630618117) (lf 3326247) (lf 9002812825677532119052) (lf 4630618117)) (node (lf 10847144907794593103878) (lf 119852807585816) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 62127843434513) (lf 1008919572671742004) (lf 62127843434513) (lf 62127843434513)) (node (lf 8255283307) (lf 1004400584578973734) (lf 8255283307) (lf 8255283307))) (node (node (lf 9887652997286160605188) (lf 3178841) (lf 9002983966861419020308) (lf 9887652997286160605188)) (node (lf 63225878437907) (lf 1135030259721961496) (lf 63225878437907) (lf 63225878437907)) (node (lf 102762974726248130400518164) (lf 116562057658446) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 1085498367919587536) (lf 134148203995184) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 1220629) (lf 1080943082922860560) (lf 936857579513495600) (lf 1220629)) (node (lf 33539064504365) (lf 864786790262095916) (lf 33539064504365) (lf 33539064504365)) (node (lf 1794139) (lf 8855446081551400173658) (lf 1794139) (lf 1794139)) (node (lf 8121147509) (lf 1099000917913403462) (lf 8121147509) (lf 8121147509))) (node (node (lf 85835946946058649289785356) (lf 819734300642934800) (lf 1098986069003305028) (lf 85835946946058649289785356)) (node (lf 12027736550504384708614) (lf 1117015860944044076) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 942115) (lf 846753702135431180) (lf 942115) (lf 942115)) (node (lf 2023663) (lf 6272523563778688778248) (lf 2023663) (lf 2023663)))) (node (node (node (lf 4765048839) (lf 3359035) (lf 747678905225494548) (lf 4765048839)) (node (lf 90068884478223274941366282) (lf 1135002771930857496) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 16174948497) (lf 8855301946572114755638) (lf 16174948497) (lf 16174948497)) (node (lf 13429734148749317144620) (lf 1098983323579875366) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 9731956871) (lf 3514795) (lf 9002812839971183280166) (lf 9731956871)) (node (lf 64324987412501) (lf 9150368772665060474908) (lf 64324987412501) (lf 64324987412501)) (node (lf 1098997070629994644) (lf 136353804124246) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 16577880243) (lf 909830485197799484) (lf 16577880243) (lf 16577880243))) (node (node (lf 116558232961156) (lf 16912449571) (lf 1098992666072973360) (lf 116558232961156)) (node (lf 106115557187741) (lf 138546787024940) (lf 106115557187741) (lf 106115557187741)) (node (lf 53332555817045) (lf 1004379691844468744) (lf 53332555817045) (lf 53332555817045)) (node (lf 2056315) (lf 1098989367538212938) (lf 2056315) (lf 2056315))) (node (node (lf 846763051944411276) (lf 8855301925681393827856) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 14698537163) (lf 9150422825756193669166) (lf 14698537163) (lf 14698537163)) (node (lf 7315693637) (lf 1004421473555382284) (lf 7315693637) (lf 7315693637)) (node (lf 3162371) (lf 882780298319101960) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1188959098322862084) (lf 3342661) (lf 81370034864148) (lf 1188959098322862084)) (node (lf 33538393350157) (lf 1080963973643681816) (lf 33538393350157) (lf 33538393350157)) (node (lf 133605361361107) (lf 8043645209526441345082) (lf 133605361361107) (lf 133605361361107)) (node (lf 7449731119) (lf 93464864456746) (lf 7449731119) (lf 7449731119))) (node (node (lf 26940249612297) (lf 3309933) (lf 8707709972986590625834) (lf 26940249612297)) (node (lf 3691421721) (lf 8043645193033766928412) (lf 3691421721) (lf 3691421721)) (node (lf 135804250415255) (lf 9150539936938691559502) (lf 135804250415255) (lf 135804250415255)) (node (lf 112434676543674628493180980) (lf 1004413780731969604) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 13745439023113) (lf 927820693310210064) (lf 7231970451485188653106) (lf 13745439023113)) (node (lf 1564855) (lf 1135009369000722476) (lf 1564855) (lf 1564855)) (node (lf 794719) (lf 891817738707189768) (lf 794719) (lf 794719)) (node (lf 68727732019293) (lf 972892974609006674) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 1269903) (lf 8855391997673941401616) (lf 1269903) (lf 1269903)) (node (lf 15906513037) (lf 8265105211006091182126) (lf 15906513037) (lf 15906513037)) (node (lf 7047274535) (lf 122605479002132) (lf 7047274535) (lf 7047274535)) (node (lf 3195149) (lf 9002947931467330224136) (lf 3195149) (lf 3195149))))) (node (node (node (node (lf 1597573) (lf 3490077) (lf 8707628891700623392780) (lf 1597573)) (node (lf 12953329821) (lf 1080949679992307736) (lf 12953329821) (lf 12953329821)) (node (lf 114912858267791) (lf 1080969471201902644) (lf 114912858267791) (lf 114912858267791)) (node (lf 1621361844068098150) (lf 1044916484390510612) (lf 1621361844068098150) (lf 1621361844068098150))) (node (node (lf 13624270987) (lf 3293521) (lf 9002893894868871446548) (lf 13624270987)) (node (lf 62125695688749) (lf 963883575726948376) (lf 62125695688749) (lf 62125695688749)) (node (lf 64327135158293) (lf 8265069192104676802624) (lf 64327135158293) (lf 64327135158293)) (node (lf 62129722499121) (lf 118760074313776) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 5570256915) (lf 3416479) (lf 1044938474622779440) (lf 5570256915)) (node (lf 138001260109995) (lf 9150539909450900865052) (lf 138001260109995) (lf 138001260109995)) (node (lf 103972048137830297584173080) (lf 9298140914424935563348) (lf 103972048137830297584173080) (lf 103972048137830297584173080)) (node (lf 7986798647) (lf 909835982755938374) (lf 7986798647) (lf 7986798647))) (node (node (lf 12550627475) (lf 1008885487811002384) (lf 9003056046445689634876) (lf 12550627475)) (node (lf 11953940565910645915652) (lf 963886874261880876) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 123709957996704) (lf 1099000913752653832) (lf 123709957996704) (lf 123709957996704)) (node (lf 1056891) (lf 129757338239068) (lf 1056891) (lf 1056891)))) (node (node (node (lf 1122437) (lf 3326251) (lf 7969840193544191967244) (lf 1122437)) (node (lf 15503581351) (lf 138546786959384) (lf 15503581351) (lf 15503581351)) (node (lf 1513271052884099088) (lf 1080980466318344244) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 16040960235) (lf 1004411579695415334) (lf 16040960235) (lf 16040960235))) (node (node (lf 86321394720901) (lf 3391835) (lf 9003056024455457079316) (lf 86321394720901)) (node (lf 133603213631667) (lf 85765396987932) (lf 133603213631667) (lf 133603213631667)) (node (lf 134704470319301) (lf 131955220676686) (lf 134704470319301) (lf 134704470319301)) (node (lf 132506990739664) (lf 1004410480989077554) (lf 132506990739664) (lf 132506990739664))) (node (node (lf 46732801155093) (lf 286744) (lf 1062958370958917680) (lf 46732801155093)) (node (lf 68723570860077) (lf 1080959575597105196) (lf 68723570860077) (lf 68723570860077)) (node (lf 67626206978123) (lf 9150666047623862812768) (lf 67626206978123) (lf 67626206978123)) (node (lf 8121131097) (lf 945866978798223434) (lf 8121131097) (lf 8121131097))) (node (node (lf 85837127663781805736230924) (lf 927820693310439440) (lf 9002983999846767853648) (lf 85837127663781805736230924)) (node (lf 1035945575865442498) (lf 1135043453861691436) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 1990885) (lf 891817738975625228) (lf 1990885) (lf 1990885)) (node (lf 1958079) (lf 7305541231908302716936) (lf 1958079) (lf 1958079)))) (node (node (node (lf 13355786375) (lf 3375425) (lf 765693303735009300) (lf 13355786375)) (node (lf 129205167055019) (lf 426008) (lf 129205167055019) (lf 129205167055019)) (node (lf 50033618231379) (lf 123157516910646) (lf 50033618231379) (lf 50033618231379)) (node (lf 139104396091627) (lf 93464864096298) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 13892706443) (lf 3228003) (lf 801734195516145706) (lf 13892706443)) (node (lf 64325524299797) (lf 954848888547082268) (lf 64325524299797) (lf 64325524299797)) (node (lf 65426915254343) (lf 136354072559706) (lf 65426915254343) (lf 65426915254343)) (node (lf 9224480056519836713138) (lf 103360469106748) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1677910035) (lf 1117009263874179107) (lf 1062964968028782640) (lf 1677910035)) (node (lf 105565801365660) (lf 981884780365135916) (lf 105565801365660) (lf 105565801365660)) (node (lf 51133398294557) (lf 860278797419986952) (lf 51133398294557) (lf 51133398294557)) (node (lf 8255135803) (lf 972891875097378896) (lf 8255135803) (lf 8255135803))) (node (node (lf 778273) (lf 116557896908816) (lf 778273) (lf 778273)) (node (lf 14698504331) (lf 9150449847353957941294) (lf 14698504331) (lf 14698504331)) (node (lf 15638241477) (lf 1044912086343999500) (lf 15638241477) (lf 15638241477)) (node (lf 3285391) (lf 74772965097480) (lf 3285391) (lf 3285391)))) (node (node (node (lf 9731907719) (lf 3260743) (lf 6936777493816350752788) (lf 9731907719)) (node (lf 11068532865974057410572) (lf 954865381221548056) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 133605092909203) (lf 123157785346106) (lf 133605092909203) (lf 133605092909203)) (node (lf 16175194287) (lf 1062954526829281322) (lf 16175194287) (lf 16175194287))) (node (node (lf 79724190736521) (lf 3457393) (lf 9003074050948594499626) (lf 79724190736521)) (node (lf 8120623129) (lf 9298023790048298139676) (lf 8120623129) (lf 8120623129)) (node (lf 9076798002144061571222) (lf 8855401038958056620110) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 139104664576213) (lf 1004418178778546244) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 48929945329673) (lf 1116971880478343184) (lf 9002920932959310135346) (lf 48929945329673)) (node (lf 96718788228421268288176160) (lf 981890277923356716) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 1843423) (lf 1004413776705437704) (lf 1843423) (lf 1843423)) (node (lf 68727329235005) (lf 1044950569250971730) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 1826967) (lf 8855401004873196158992) (lf 1826967) (lf 1826967)) (node (lf 1062963874826322060) (lf 9298239972726016966702) (lf 1062963874826322060) (lf 1062963874826322060)) (node (lf 16040927463) (lf 1004406080929234964) (lf 16040927463) (lf 16040927463)) (node (lf 3408145) (lf 1098953083654471688) (lf 3408145) (lf 3408145)))))) (node (node (node (node (node (lf 155653) (lf 3391763) (lf 7305577262904345001996) (lf 155653)) (node (lf 2214830105) (lf 9150666003643397701648) (lf 2214830105) (lf 2214830105)) (node (lf 44535523139655) (lf 1080963973643681844) (lf 44535523139655) (lf 44535523139655)) (node (lf 16040911015) (lf 1004411578487455764) (lf 16040911015) (lf 16040911015))) (node (node (lf 2885787659) (lf 3244363) (lf 7674692292762348781588) (lf 2885787659)) (node (lf 91277957943849737030778894) (lf 1116998268757737496) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 8929206034056095482002) (lf 8265105217603160948794) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16040714415) (lf 107758515421232) (lf 16040714415) (lf 16040714415))) (node (node (lf 114909770817677) (lf 3277173) (lf 97862709297200) (lf 114909770817677)) (node (lf 1531963) (lf 123155772080156) (lf 1531963) (lf 1531963)) (node (lf 66526426882133) (lf 9150593980134220103758) (lf 66526426882133) (lf 66526426882133)) (node (lf 9298276040563618513108) (lf 122608700588100) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 1269787) (lf 85771570872336) (lf 9002893916859104002108) (lf 1269787)) (node (lf 581699) (lf 13825065004) (lf 581699) (lf 581699)) (node (lf 53332555800657) (lf 972852292678778888) (lf 53332555800657) (lf 53332555800657)) (node (lf 114852565098911132447113276) (lf 1099000918718709842) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 1597587) (lf 3473695) (lf 936825693676109836) (lf 1597587)) (node (lf 1008911880453062800) (lf 100059182366744) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 8191291231262545068174) (lf 14630469684) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 136905372803301) (lf 1098983322371915796) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 1155085) (lf 3277139) (lf 936830092528189460) (lf 1155085)) (node (lf 62126769446957) (lf 1008923970718318616) (lf 62126769446957) (lf 62126769446957)) (node (lf 48933972254741) (lf 9298113881832055013440) (lf 48933972254741) (lf 48933972254741)) (node (lf 111225898279995991998988336) (lf 127556167467056) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 12013707411) (lf 3408255) (lf 936856480001851440) (lf 12013707411)) (node (lf 9224227824150619963546) (lf 9150566931048665137180) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 136904298930389) (lf 9298239993616737894484) (lf 136904298930389) (lf 136904298930389)) (node (lf 16712130743) (lf 122608834805830) (lf 16712130743) (lf 16712130743))) (node (node (lf 1286173) (lf 6715398548333900709904) (lf 7969939303522319876164) (lf 1286173)) (node (lf 1630279) (lf 1135023662652096556) (lf 1630279) (lf 1630279)) (node (lf 827427) (lf 1004393985764278284) (lf 827427) (lf 827427)) (node (lf 974959) (lf 1062977070374420584) (lf 974959) (lf 974959)))) (node (node (node (lf 1220741) (lf 3522863) (lf 7969930265536739541004) (lf 1220741)) (node (lf 1035927981531652230) (lf 11677319192) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 16174948559) (lf 1080987063388209204) (lf 16174948559) (lf 16174948559)) (node (lf 16040943787) (lf 91265841201190) (lf 16040943787) (lf 16040943787))) (node (node (lf 1171471) (lf 3293533) (lf 882796790993518630) (lf 1171471)) (node (lf 133053122240658) (lf 981870486713892892) (lf 133053122240658) (lf 133053122240658)) (node (lf 134704738771093) (lf 123159530176596) (lf 134704738771093) (lf 134704738771093)) (node (lf 8255332435) (lf 122607492628530) (lf 8255332435) (lf 8255332435))) (node (node (lf 83418980840616371454885892) (lf 136352529055788) (lf 1062960569982206000) (lf 83418980840616371454885892)) (node (lf 35738221912093) (lf 105557411659820) (lf 35738221912093) (lf 35738221912093)) (node (lf 138003407855819) (lf 107764958093380) (lf 138003407855819) (lf 138003407855819)) (node (lf 136905775456473) (lf 122609103241290) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 103914654638229) (lf 100065222246416) (lf 1098993765584699474) (lf 103914654638229)) (node (lf 1663051) (lf 981880382318608430) (lf 1663051) (lf 1663051)) (node (lf 1990851) (lf 1004413776973873164) (lf 1990851) (lf 1990851)) (node (lf 8658067553) (lf 666607517815701512) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 13356032135) (lf 3522881) (lf 801722100888240148) (lf 13356032135)) (node (lf 1053944579064422538) (lf 131948911951896) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 102157552558725185994768402) (lf 7896161326730020814902) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16980517101) (lf 1004411579963850794) (lf 16980517101) (lf 16980517101))) (node (node (lf 1187857) (lf 3228009) (lf 1044928579018031146) (lf 1187857)) (node (lf 135801968418983) (lf 7600896313666168111132) (lf 135801968418983) (lf 135801968418983)) (node (lf 103367511432038939215151126) (lf 136355548954736) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 68727597867093) (lf 1062972120223285308) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 5838921751) (lf 79167790186512) (lf 1098997064119550000) (lf 5838921751)) (node (lf 1564735) (lf 864793387331960876) (lf 1564735) (lf 1564735)) (node (lf 68725718556701) (lf 74773166424072) (lf 68725718556701) (lf 68725718556701)) (node (lf 16846315739) (lf 1044949469739343952) (lf 16846315739) (lf 16846315739))) (node (node (lf 86441664369572614215221262) (lf 136349106503696) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 15906513099) (lf 119858445107246) (lf 15906513099) (lf 15906513099)) (node (lf 16443547845) (lf 1098955282677751820) (lf 16443547845) (lf 16443547845)) (node (lf 3178761) (lf 7969840191345168711688) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 155655) (lf 3277077) (lf 8559955859918876213260) (lf 155655)) (node (lf 2214797329) (lf 783712100156669976) (lf 2214797329) (lf 2214797329)) (node (lf 43435743043599) (lf 954865381221548084) (lf 43435743043599) (lf 43435743043599)) (node (lf 9076870068535266164902) (lf 1004417076045676564) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 5033385995) (lf 3359055) (lf 8560136008302017871892) (lf 5033385995)) (node (lf 855780147877691534) (lf 14362001432) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 64327403610195) (lf 119859653066816) (lf 64327403610195) (lf 64327403610195)) (node (lf 62129856946257) (lf 111063492804656) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 936828446616682632) (lf 3424633) (lf 882808885621522480) (lf 936828446616682632)) (node (lf 94905178124558541550665754) (lf 7822347314543632957468) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 66526426882073) (lf 9298276019115222040654) (lf 66526426882073) (lf 66526426882073)) (node (lf 1135041812513980628) (lf 1062957277017636932) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 6107144219) (lf 783705503087034384) (lf 8560226102284798001212) (lf 6107144219)) (node (lf 1630403) (lf 16107044908) (lf 1630403) (lf 1630403)) (node (lf 106389051217826615441096736) (lf 1044940126038065160) (lf 106389051217826615441096736) (lf 106389051217826615441096736)) (node (lf 139105067180221) (lf 1062968266563772504) (lf 139105067180221) (lf 139105067180221)))) (node (node (node (lf 1409359877) (lf 3211559) (lf 1044912086343614476) (lf 1409359877)) (node (lf 1876101) (lf 113254932512792) (lf 1876101) (lf 1876101)) (node (lf 1712209) (lf 16912449588) (lf 1712209) (lf 1712209)) (node (lf 1117024664621465828) (lf 1004396186532397094) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 9887652990688889487364) (lf 3473751) (lf 9002956945263654748180) (lf 9887652990688889487364)) (node (lf 11216124835161333661712) (lf 1135026961187029016) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 64327672045589) (lf 9150666030031676768320) (lf 64327672045589) (lf 64327672045589)) (node (lf 132507192107217) (lf 129749620613168) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 12013756563) (lf 107212047581200) (lf 1044942872669356080) (lf 12013756563)) (node (lf 35738222026797) (lf 9298167905236374257692) (lf 35738222026797) (lf 35738222026797)) (node (lf 136354006221012) (lf 8855446079352376918102) (lf 136354006221012) (lf 136354006221012)) (node (lf 16577781943) (lf 1062958370959122502) (lf 16577781943) (lf 16577781943))) (node (node (lf 51129237020685) (lf 8855220860888101011472) (lf 972885277826285636) (lf 51129237020685)) (node (lf 12027736550504854511682) (lf 1008926169741606956) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 843811) (lf 76972189679628) (lf 843811) (lf 843811)) (node (lf 2056431) (lf 1099008059235991647) (lf 2056431) (lf 2056431)))) (node (node (node (lf 1543577607) (lf 3162419) (lf 972854491500707852) (lf 1543577607)) (node (lf 1908873) (lf 1008901980485435416) (lf 1908873) (lf 1908873)) (node (lf 132505178595473) (lf 105565330604086) (lf 132505178595473) (lf 132505178595473)) (node (lf 1941613) (lf 1062954526560845862) (lf 1941613) (lf 1941613))) (node (node (lf 5301723143) (lf 3440993) (lf 1044926379994775590) (lf 5301723143)) (node (lf 7852171315) (lf 783712100559470620) (lf 7852171315) (lf 7852171315)) (node (lf 1098997070630109332) (lf 119861129461846) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 16443662547) (lf 1099000916571226162) (lf 16443662547) (lf 16443662547))) (node (node (lf 85771907383428) (lf 16107044899) (lf 114355383959600) (lf 85771907383428)) (node (lf 68723570810925) (lf 119852807651372) (lf 68723570810925) (lf 68723570810925)) (node (lf 1126021967331868826) (lf 127558314950719) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 136905708437720) (lf 1062960575552520266) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 720662262378037388) (lf 105562780467216) (lf 9003074085033454960744) (lf 720662262378037388)) (node (lf 12175328513094792527882) (lf 100067235512366) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 7852597349) (lf 945832893937762316) (lf 7852597349) (lf 7852597349)) (node (lf 8657969249) (lf 765686706665242632) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 13745036271621) (lf 3227973) (lf 936830091722620948) (lf 13745036271621)) (node (lf 33538124898317) (lf 12214255640) (lf 33538124898317) (lf 33538124898317)) (node (lf 120410953392339) (lf 105565599039546) (lf 120410953392339) (lf 120410953392339)) (node (lf 7584211023) (lf 936842187357421610) (lf 7584211023) (lf 7584211023))) (node (node (lf 26939175837705) (lf 3195245) (lf 7231970447087142141994) (lf 26939175837705)) (node (lf 1107989974220062870) (lf 105563585773596) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 119311441748119) (lf 8043735292514105196622) (lf 119311441748119) (lf 119311441748119)) (node (lf 112434676557187077582389332) (lf 1004411581708681284) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 14429642887) (lf 837748699420622864) (lf 1062977062656868400) (lf 14429642887)) (node (lf 516143) (lf 981886979388424236) (lf 516143) (lf 516143)) (node (lf 12839492372788973043740) (lf 882810539452432392) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 16846119099) (lf 1062972121565462608) (lf 16846119099) (lf 16846119099))) (node (node (lf 1564833) (lf 9150512881256066826256) (lf 1564833) (lf 1564833)) (node (lf 15906463885) (lf 138550143057966) (lf 15906463885) (lf 15906463885)) (node (lf 7449944167) (lf 1004396185324437524) (lf 7449944167) (lf 7449944167)) (node (lf 3293449) (lf 882780299929878536) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 1106053) (lf 3375389) (lf 6936723446222775697420) (lf 1106053)) (node (lf 6509830161) (lf 954848888546885656) (lf 6509830161) (lf 6509830161)) (node (lf 131405666967755) (lf 954868679756480564) (lf 131405666967755) (lf 131405666967755)) (node (lf 13282196226605860044900) (lf 1004421474092253204) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 11476770955) (lf 3211601) (lf 7748515297854340235284) (lf 11476770955)) (node (lf 8781505959233624260750) (lf 16643981336) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 51132995624981) (lf 138551351017536) (lf 51132995624981) (lf 51132995624981)) (node (lf 62129722695729) (lf 122609505796144) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 1204243) (lf 3219847) (lf 945859281344233520) (lf 1204243)) (node (lf 138001394393267) (lf 8043735265026314502172) (lf 138001394393267) (lf 138001394393267)) (node (lf 66526963769369) (lf 8265123246295321624660) (lf 66526963769369) (lf 66526963769369)) (node (lf 8121147447) (lf 1098986069003329604) (lf 8121147447) (lf 8121147447))) (node (node (lf 10537361547) (lf 9664036880) (lf 1044938474623041596) (lf 10537361547)) (node (lf 1459221260487139394) (lf 981897974504865836) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 123709622460577) (lf 1062924286098661384) (lf 123709622460577) (lf 123709622460577)) (node (lf 139105000128700) (lf 127550328922204) (lf 139105000128700) (lf 139105000128700)))) (node (node (node (lf 4630683653) (lf 3162411) (lf 7231970430594467725324) (lf 4630683653)) (node (lf 10847144912192639614982) (lf 123151745122328) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 62128917192721) (lf 963886874261880884) (lf 62128917192721) (lf 62128917192721)) (node (lf 7315742795) (lf 860290894061338662) (lf 7315742795) (lf 7315742795))) (node (node (lf 86321394720907) (lf 3211609) (lf 1044916484390486036) (lf 86321394720907)) (node (lf 92487031301390908245950482) (lf 1117024657037197336) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 119311307530437) (lf 117661569302606) (lf 119311307530437) (lf 119311307530437)) (node (lf 132507124990184) (lf 134155384815664) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 29139004465171) (lf 1116999919636250640) (lf 972886377069330480) (lf 29139004465171)) (node (lf 33539064504349) (lf 11677319212) (lf 33539064504349) (lf 33539064504349)) (node (lf 51133398278219) (lf 9150593986731289870426) (lf 51133398278219) (lf 51133398278219)) (node (lf 8658034805) (lf 936859785985917002) (lf 8658034805) (lf 8658034805))) (node (node (lf 85837127663781805736280084) (lf 837748699420852240) (lf 9003056050843736145988) (lf 85837127663781805736280084)) (node (lf 98531217821735768159698950) (lf 1135030259721961516) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 106994141370981130044981282) (lf 882810539720867852) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 2023647) (lf 630578717843881992) (lf 2023647) (lf 2023647)))) (node (node (node (lf 9597689991) (lf 3391803) (lf 6936723450620822208532) (lf 9597689991)) (node (lf 90068884532266470469812234) (lf 100059182432280) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 132506252353681) (lf 9150449851752004452406) (lf 132506252353681) (lf 132506252353681)) (node (lf 13429788193594314407980) (lf 1098969576328912934) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 11745239183) (lf 3539297) (lf 8707709970787567370278) (lf 11745239183)) (node (lf 4094074901) (lf 837755296490618908) (lf 4094074901) (lf 4094074901)) (node (lf 1761367) (lf 138552827412566) (lf 1761367) (lf 1761367)) (node (lf 16846315731) (lf 1004413780195098684) (lf 16846315731) (lf 16846315731))) (node (node (lf 954848892909928580) (lf 16912449603) (lf 972892974139195440) (lf 954848892909928580)) (node (lf 139101174472891) (lf 864791188308672556) (lf 139101174472891) (lf 139101174472891)) (node (lf 68725987057755) (lf 860268901815189512) (lf 68725987057755) (lf 68725987057755)) (node (lf 8389615707) (lf 1099000918181838922) (lf 8389615707) (lf 8389615707))) (node (node (lf 846764701413179532) (lf 9150449830861283524624) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 15772278987) (lf 105564793733166) (lf 15772278987) (lf 15772278987)) (node (lf 7852564549) (lf 76972190040076) (lf 7852564549) (lf 7852564549)) (node (lf 3187075) (lf 891787497708060680) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1188963496369373188) (lf 3162439) (lf 1044916484390125588) (lf 1188963496369373188)) (node (lf 59927477755949) (lf 1116992771199516696) (lf 59927477755949) (lf 59927477755949)) (node (lf 120410819158163) (lf 8265006138411358617658) (lf 120410819158163) (lf 120410819158163)) (node (lf 16175194347) (lf 122606955757610) (lf 16175194347) (lf 16175194347))) (node (node (lf 44533509398537) (lf 3342701) (lf 9002857878166480322602) (lf 44533509398537)) (node (lf 8120623157) (lf 8265006121918684200988) (lf 8120623157) (lf 8120623157)) (node (lf 135804116164807) (lf 9298113889528636407886) (lf 135804116164807) (lf 135804116164807)) (node (lf 112434676557187076642734132) (lf 936856487451033668) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 1677910025) (lf 954842291477086224) (lf 8707709977384637136946) (lf 1677910025)) (node (lf 1564847) (lf 12885426220) (lf 1564847) (lf 1564847)) (node (lf 778331) (lf 1004411577682149384) (lf 778331) (lf 778331)) (node (lf 70926889492573) (lf 1004421478253002834) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 1564827) (lf 9150539902853831098384) (lf 1564827) (lf 1564827)) (node (lf 15906414733) (lf 9150548926545760272430) (lf 15906414733) (lf 15906414733)) (node (lf 7449927751) (lf 1004400583371014164) (lf 7449927751) (lf 7449927751)) (node (lf 3244301) (lf 945830694713180168) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 1138823) (lf 3522845) (lf 801717702841729036) (lf 1138823)) (node (lf 15100813469) (lf 1116978477548142616) (lf 15100813469) (lf 15100813469)) (node (lf 131405532717255) (lf 1116998268757737524) (lf 131405532717255) (lf 131405532717255)) (node (lf 1621361844068098148) (lf 1044957719029415956) (lf 1621361844068098148) (lf 1621361844068098148))) (node (node (lf 11476885643) (lf 3342673) (lf 891794096254402580) (lf 11476885643)) (node (lf 35737416622097) (lf 981897974504865816) (lf 35737416622097) (lf 35737416622097)) (node (lf 51133264076869) (lf 8043735284817523802176) (lf 51133264076869) (lf 51133264076869)) (node (lf 62129454063665) (lf 118753631862832) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 5570453523) (lf 3473789) (lf 1062952873400696880) (lf 5570453523)) (node (lf 138001260109979) (lf 9298113862040845713436) (lf 138001260109979) (lf 138001260109979)) (node (lf 12691900407449987481624) (lf 8855446078252865290324) (lf 12691900407449987481624) (lf 12691900407449987481624)) (node (lf 7986667575) (lf 936857586962661446) (lf 7986667575) (lf 7986667575))) (node (node (lf 14698111123) (lf 1080943082922672144) (lf 9003074060844199149628) (lf 14698111123)) (node (lf 11953940565910645915652) (lf 981901273039798316) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1013431976446263456) (lf 666609717040283660) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 1056879) (lf 134148203995228) (lf 1056879) (lf 1056879)))) (node (node (node (lf 13221568645) (lf 3457325) (lf 8560136003903971360780) (lf 13221568645)) (node (lf 12282290311) (lf 95661001654296) (lf 12282290311) (lf 12282290311)) (node (lf 12396716473473078771728) (lf 1135023662652096564) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 16846266603) (lf 1004413778718703654) (lf 16846266603) (lf 16846266603))) (node (node (lf 9731940485) (lf 3178845) (lf 9003074038853966594068) (lf 9731940485)) (node (lf 133602945163411) (lf 864776894657429532) (lf 133602945163411) (lf 133602945163411)) (node (lf 117112149942421) (lf 136353267253326) (lf 117112149942421) (lf 117112149942421)) (node (lf 1990771) (lf 1004411580500721714) (lf 1990771) (lf 1990771))) (node (node (lf 46732801187861) (lf 13086654508) (lf 1098987168514752560) (lf 46732801187861)) (node (lf 68723570860061) (lf 1116988373152940076) (lf 68723570860061) (lf 68723570860061)) (node (lf 51133398212635) (lf 9298240000213807661152) (lf 51133398212635) (lf 51133398212635)) (node (lf 8121032793) (lf 1004418179181199434) (lf 8121032793) (lf 8121032793))) (node (node (lf 86322065875085) (lf 954842291477315600) (lf 9003056057440805912656) (lf 86322065875085)) (node (lf 963883583311200390) (lf 819750793317351470) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 1876163) (lf 891789698409218060) (lf 1876163) (lf 1876163)) (node (lf 1827007) (lf 7969624018563054534664) (lf 1827007) (lf 1827007)))) (node (node (node (lf 11208351879) (lf 3408193) (lf 6936741465019331723284) (lf 11208351879)) (node (lf 102266259726474) (lf 113254932578328) (lf 102266259726474) (lf 102266259726474)) (node (lf 63228026216531) (lf 131953610063926) (lf 63228026216531) (lf 63228026216531)) (node (lf 16175177963) (lf 882810541734133802) (lf 16175177963) (lf 16175177963))) (node (node (lf 11745222791) (lf 3309923) (lf 846770192460939306) (lf 11745222791)) (node (lf 1499191) (lf 1080949679992504348) (lf 1499191) (lf 1499191)) (node (lf 48934106488855) (lf 138553095848026) (lf 48934106488855) (lf 48934106488855)) (node (lf 2007157) (lf 122608163717180) (lf 2007157) (lf 2007157))) (node (node (lf 1677910023) (lf 1135023662652096547) (lf 1098993765584617520) (lf 1677910023)) (node (lf 138551351550138) (lf 1008906378532012076) (lf 138551351550138) (lf 138551351550138)) (node (lf 68725718605853) (lf 1004393985495842824) (lf 68725718605853) (lf 68725718605853)) (node (lf 16980599027) (lf 1004421478118785104) (lf 16980599027) (lf 16980599027))) (node (node (lf 221207) (lf 117657408552976) (lf 221207) (lf 221207)) (node (lf 129207314800843) (lf 9298023799943902789678) (lf 129207314800843) (lf 129207314800843)) (node (lf 1908965) (lf 1044957718492545036) (lf 1908965) (lf 1908965)) (node (lf 3293443) (lf 1062924286098276360) (lf 3293443) (lf 3293443)))) (node (node (node (lf 9731907717) (lf 3293511) (lf 9002812830075578630164) (lf 9731907717)) (node (lf 1433647) (lf 12885426200) (lf 1433647) (lf 1433647)) (node (lf 8929206034056162730178) (lf 131953878499386) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 16040943823) (lf 1062942977796333610) (lf 16040943823) (lf 16040943823))) (node (node (lf 114908697059469) (lf 3482023) (lf 846774590507466800) (lf 114908697059469)) (node (lf 4362510361) (lf 113260167282716) (lf 4362510361) (lf 4362510361)) (node (lf 9076798002144061472918) (lf 9298122896727891165262) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 139104933028069) (lf 972885278027612228) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 5972893717) (lf 1134986279256260624) (lf 9002983983354093436978) (lf 5972893717)) (node (lf 12953567420) (lf 1008911876090232876) (lf 12953567420) (lf 12953567420)) (node (lf 1827035) (lf 936853734980976648) (lf 1827035) (lf 1827035)) (node (lf 68726792364093) (lf 1044957723190165586) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 1564815) (lf 8855419019271705673744) (lf 1564815) (lf 1564815)) (node (lf 129756332376204) (lf 9298276001523035996206) (lf 129756332376204) (lf 129756332376204)) (node (lf 16577798375) (lf 882810540257738772) (lf 16577798375) (lf 16577798375)) (node (lf 3440913) (lf 6272559594774731063308) (lf 3440913) (lf 3440913)))))) (node (node (node (node (node (lf 286725) (lf 3490067) (lf 7674512144379207122956) (lf 286725)) (node (lf 2214830097) (lf 9298239956233342550032) (lf 2214830097) (lf 2214830097)) (node (lf 61028331806795) (lf 1116992771199516724) (lf 61028331806795) (lf 61028331806795)) (node (lf 16577781959) (lf 909808494965243924) (lf 16577781959) (lf 16577781959))) (node (node (lf 5033271307) (lf 3260747) (lf 7748479269057321205780) (lf 5033271307)) (node (lf 96218744414351) (lf 1135012667535654936) (lf 96218744414351) (lf 96218744414351)) (node (lf 1744981) (lf 113262583201856) (lf 1744981) (lf 1744981)) (node (lf 8855513644349823500462) (lf 122608700391472) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 114909770817673) (lf 3309941) (lf 1044932977064558640) (lf 114909770817673)) (node (lf 33539064487979) (lf 131951865233436) (lf 33539064487979) (lf 33539064487979)) (node (lf 48934106603545) (lf 9298167932724164952142) (lf 48934106603545) (lf 48934106603545)) (node (lf 1135043461982863588) (lf 1044942878508122180) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 1946378259) (lf 7822122127965194256400) (lf 8707755018878469062716) (lf 1946378259)) (node (lf 614467) (lf 14227767340) (lf 614467) (lf 614467)) (node (lf 70925010313305) (lf 1004421473286946824) (lf 70925010313305) (lf 70925010313305)) (node (lf 114852675792886373586534460) (lf 118753631895640) (lf 114852675792886373586534460) (lf 114852675792886373586534460)))) (node (node (node (lf 873778601320824964) (lf 3490079) (lf 945832893065068556) (lf 873778601320824964)) (node (lf 319523) (lf 102258474057752) (lf 319523) (lf 319523)) (node (lf 8781650092566125297806) (lf 15033172020) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16175145189) (lf 1098959680724262932) (lf 16175145189) (lf 16175145189))) (node (node (lf 15944059559941) (lf 3342675) (lf 9002947938064399990804) (lf 15944059559941)) (node (lf 62125695672337) (lf 1117010363385823256) (lf 62125695672337) (lf 62125695672337)) (node (lf 64327403610133) (lf 8265123235300205346880) (lf 64327403610133) (lf 64327403610133)) (node (lf 111225898279995991730552880) (lf 127550328922160) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 14161191059) (lf 3473791) (lf 945863679390810160) (lf 14161191059)) (node (lf 9224227823600260169882) (lf 9298140883638609985564) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1117015867454570708) (lf 8265123247394833252438) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 16577880279) (lf 1044943978019749958) (lf 16577880279) (lf 16577880279))) (node (node (lf 51129237069845) (lf 7084333429808762830864) (lf 945863680062013508) (lf 51129237069845)) (node (lf 56630687948871) (lf 1008923970718318636) (lf 56630687948871) (lf 56630687948871)) (node (lf 876647) (lf 860280996711710732) (lf 876647) (lf 876647)) (node (lf 909407) (lf 1099005865245966440) (lf 909407) (lf 909407)))) (node (node (node (lf 13221666949) (lf 3211569) (lf 936825694481678348) (lf 13221666949)) (node (lf 1368201) (lf 927837185984806936) (lf 1368201) (lf 1368201)) (node (lf 14027448465) (lf 1135030259721961524) (lf 14027448465) (lf 14027448465)) (node (lf 16846250187) (lf 122606687322150) (lf 16846250187) (lf 16846250187))) (node (node (lf 3154255887) (lf 3318163) (lf 891803990382477350) (lf 3154255887)) (node (lf 133053390676114) (lf 1008892084880769052) (lf 133053390676114) (lf 133053390676114)) (node (lf 134704470204565) (lf 131955623329876) (lf 134704470204565) (lf 134704470204565)) (node (lf 7718199347) (lf 1044940128856637490) (lf 7718199347) (lf 7718199347))) (node (node (lf 83418980840616371656237060) (lf 107214061076526) (lf 1098989367538040880) (lf 83418980840616371656237060)) (node (lf 68723839311917) (lf 426028) (lf 68723839311917) (lf 68723839311917)) (node (lf 120410684874907) (lf 122608834625599) (lf 120410684874907) (lf 120410684874907)) (node (lf 136905641238745) (lf 1044946177043005514) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 103914654638221) (lf 8855256889685120040976) (lf 9003056058540317540434) (lf 103914654638221)) (node (lf 50033081278475) (lf 1008901980485484590) (lf 50033081278475) (lf 50033081278475)) (node (lf 1089999768121016514) (lf 936853735249412108) (lf 1089999768121016514) (lf 1089999768121016514)) (node (lf 8658067521) (lf 8707529810309797806088) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 7305658333200028598407) (lf 3547567) (lf 846758097833033748) (lf 7305658333200028598407)) (node (lf 33538393350187) (lf 136347495333912) (lf 33538393350187) (lf 33538393350187)) (node (lf 102158438002440724053245970) (lf 9150539923744552026166) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16980484325) (lf 909832139498405930) (lf 16980484325) (lf 16980484325))) (node (node (lf 9346855575561) (lf 3309929) (lf 1062942977795948586) (lf 9346855575561)) (node (lf 855784546461073558) (lf 7822257242551085383708) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 103367511432038939215052822) (lf 138554572243056) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 68727597867061) (lf 1099000917242314812) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 12282159251) (lf 783705503086870544) (lf 127550328897584) (lf 12282159251)) (node (lf 532543) (lf 12482723884) (lf 532543) (lf 532543)) (node (lf 12839492374438441861204) (lf 122604673695752) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 16846315707) (lf 1044957723055947856) (lf 16846315707) (lf 16846315707))) (node (node (lf 1319067) (lf 138548129792016) (lf 1319067) (lf 1319067)) (node (lf 14027415693) (lf 123156980039726) (lf 14027415693) (lf 14027415693)) (node (lf 2007269) (lf 1099000914021089292) (lf 2007269) (lf 2007269)) (node (lf 3211529) (lf 8707709954294892953608) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 155659) (lf 3293461) (lf 8707529812508821061644) (lf 155659)) (node (lf 4362346521) (lf 85765396856856) (lf 4362346521) (lf 4362346521)) (node (lf 100949364644900102929465358) (lf 1080966172666970164) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1908841) (lf 945837291984273428) (lf 1908841) (lf 1908841))) (node (node (lf 5033517067) (lf 3457359) (lf 8707709960891962720276) (lf 5033517067)) (node (lf 1071961176664260774) (lf 14630469656) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 48933972369429) (lf 123158187999296) (lf 48933972369429) (lf 48933972369429)) (node (lf 62129856946225) (lf 111057050353712) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 936836693155233932) (lf 3449251) (lf 891816085010481200) (lf 936836693155233932)) (node (lf 94905178124558541550600218) (lf 8043708243428550230044) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 66526963769429) (lf 8043744303011894837332) (lf 66526963769429) (lf 66526963769429)) (node (lf 1135043461982748884) (lf 1062957271447494724) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 3959644179) (lf 79168327221264) (lf 8707800054874742849596) (lf 3959644179)) (node (lf 1663171) (lf 16643981356) (lf 1663171) (lf 1663171)) (node (lf 106390194929471084095537184) (lf 1044909887320743944) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 139104664527037) (lf 1062972122102333528) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 4630585349) (lf 3227943) (lf 1062926485121531916) (lf 4630585349)) (node (lf 1867908) (lf 116553870049304) (lf 1867908) (lf 1867908)) (node (lf 62128917192783) (lf 954876376337989684) (lf 62128917192783) (lf 62128917192783)) (node (lf 1925227) (lf 105014500917286) (lf 1925227) (lf 1925227))) (node (node (lf 9887652997286160605194) (lf 3490135) (lf 972858889547218964) (lf 9887652997286160605194)) (node (lf 1466419) (lf 1080987063388209176) (lf 1466419) (lf 1466419)) (node (lf 64327135043605) (lf 9298239982621621616704) (lf 64327135043605) (lf 64327135043605)) (node (lf 132507192074449) (lf 129757338239024) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 14161240211) (lf 107212047810576) (lf 1062957271447273520) (lf 14161240211)) (node (lf 35738222026781) (lf 9298239962830412316700) (lf 35738222026781) (lf 35738222026781)) (node (lf 136354476007638) (lf 9150593984532266614870) (lf 136354476007638) (lf 136354476007638)) (node (lf 16577650871) (lf 1062972120894373958) (lf 16577650871) (lf 16577650871))) (node (node (lf 51131384569877) (lf 9150368766067990708240) (lf 9002983993249698086980) (lf 51131384569877)) (node (lf 12027664488512300269574) (lf 1117012562409111596) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 942187) (lf 801717705861644300) (lf 942187) (lf 942187)) (node (lf 2056415) (lf 1099008066416705644) (lf 2056415) (lf 2056415)))) (node (node (node (lf 2617319431) (lf 3195187) (lf 1098955282677727244) (lf 2617319431)) (node (lf 15570616456) (lf 1080959575597105176) (lf 15570616456) (lf 15570616456)) (node (lf 16175079633) (lf 7822284278442500816950) (lf 16175079633) (lf 16175079633)) (node (lf 68727060930605) (lf 1062940778773078054) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 5301985295) (lf 3473761) (lf 1062940778772693030) (lf 5301985295)) (node (lf 33538661834773) (lf 7084333436405832597532) (lf 33538661834773) (lf 33538661834773)) (node (lf 9002984002601856041108) (lf 123159664394326) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 16443662515) (lf 882808887433527356) (lf 16443662515) (lf 16443662515))) (node (node (lf 954848892909928580) (lf 16107044931) (lf 1044949469739221040) (lf 954848892909928580)) (node (lf 68723570810909) (lf 123151745187884) (lf 68723570810909) (lf 68723570810909)) (node (lf 1126021967331803290) (lf 860264503768612872) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 136905708339416) (lf 1062960569982378058) (lf 136905708339416) (lf 136905708339416))) (node (node (lf 846764701413228692) (lf 7822284257551779889168) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 12175328519691862294538) (lf 8855256906177794457646) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 7047258181) (lf 1004418175020449804) (lf 7047258181) (lf 7047258181)) (node (lf 8657969217) (lf 6936741458422261956616) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 9739988966106397196292) (lf 3260741) (lf 945837291111579668) (lf 9739988966106397196292)) (node (lf 59927477723179) (lf 927841584031383576) (lf 59927477723179) (lf 59927477723179)) (node (lf 133605092925651) (lf 7600923351756606799930) (lf 133605092925651) (lf 133605092925651)) (node (lf 7584210991) (lf 972870984376451114) (lf 7584210991) (lf 7584210991))) (node (node (lf 44531361882121) (lf 3244397) (lf 7305757423382114566186) (lf 44531361882121)) (node (lf 9076653868811560468630) (lf 7600923335263932383260) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 135804250415303) (lf 8265096221399022469198) (lf 135804250415303) (lf 135804250415303)) (node (lf 112434676557187077582258228) (lf 909834889686761540) (lf 112434676557187077582258228) (lf 112434676557187077582258228))) (node (node (lf 14429905047) (lf 864770297587499024) (lf 1099005860212703280) (lf 14429905047)) (node (lf 1581247) (lf 1008908577555300396) (lf 1581247) (lf 1581247)) (node (lf 12839492374438441811996) (lf 882780300131205128) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 9298289549712696230074) (lf 1098992666073096272) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 1826977) (lf 8043735258429244735504) (lf 1826977) (lf 1826977)) (node (lf 15906513093) (lf 9150512897748741242926) (lf 15906513093) (lf 15906513093)) (node (lf 7986815079) (lf 105013292957716) (lf 7986815079) (lf 7986815079)) (node (lf 3326217) (lf 9002893888271801679880) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 1138821) (lf 3391773) (lf 765688905688498188) (lf 1138821)) (node (lf 6510092321) (lf 981870486713761816) (lf 6510092321) (lf 6510092321)) (node (lf 114912858300559) (lf 981890277923356724) (lf 114912858300559) (lf 114912858300559)) (node (lf 1621357445551800420) (lf 81370236551188) (lf 1621357445551800420) (lf 1621357445551800420))) (node (node (lf 13624254603) (lf 3244369) (lf 7969876226739257507860) (lf 13624254603)) (node (lf 35737416622125) (lf 16912449560) (lf 35737416622125) (lf 35737416622125)) (node (lf 64327135158341) (lf 7896134310629814681664) (lf 64327135158341) (lf 64327135158341)) (node (lf 70926084186193) (lf 115455096930352) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 3422724115) (lf 3375485) (lf 972880879511109680) (lf 3422724115)) (node (lf 103916399583387) (lf 8265096193911231774748) (lf 103916399583387) (lf 103916399583387)) (node (lf 12691900407449987498068) (lf 8855419056655101018196) (lf 12691900407449987498068) (lf 12691900407449987498068)) (node (lf 7986896983) (lf 1099000917779185732) (lf 7986896983) (lf 7986896983))) (node (node (lf 12550643867) (lf 954842291477250064) (lf 1098981670956793916) (lf 12550643867)) (node (lf 1459212463387459588) (lf 1008919572671741996) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 123709958062288) (lf 1062972116733624328) (lf 123709958062288) (lf 123709958062288)) (node (lf 139105000063164) (lf 127558314950748) (lf 139105000063164) (lf 139105000063164)))) (node (node (node (lf 9463472261) (lf 3195179) (lf 7305757406889440149516) (lf 9463472261)) (node (lf 12282355879) (lf 131948911886360) (lf 12282355879) (lf 12282355879)) (node (lf 1513271053890756686) (lf 981901273039798324) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 7315742763) (lf 882796792805621798) (lf 7315742763) (lf 7315742763))) (node (node (lf 9731940491) (lf 3227993) (lf 1062930883168403476) (lf 9731940491)) (node (lf 92487031319405306755432466) (lf 1135039055815114776) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 134704738771155) (lf 119860592590926) (lf 134704738771155) (lf 134704738771155)) (node (lf 132507124990160) (lf 1004406082942500914) (lf 132507124990160) (lf 132507124990160))) (node (node (lf 29139004497941) (lf 13086588952) (lf 108857825738800) (lf 29139004497941)) (node (lf 68723570860085) (lf 954858784151683116) (lf 68723570860085) (lf 68723570860085)) (node (lf 67626206978131) (lf 9298167939321234718810) (lf 67626206978131) (lf 67626206978131)) (node (lf 66528306077785) (lf 936859779543466058) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 85837127663781805736280076) (lf 864770297587728400) (lf 972891874896052304) (lf 85837127663781805736280076)) (node (lf 127008023109831) (lf 1117024657037197356) (lf 127008023109831) (lf 127008023109831)) (node (lf 1892581) (lf 882782499154460684) (lf 1892581) (lf 1892581)) (node (lf 2023615) (lf 6936606350433440595976) (lf 2023615) (lf 2023615)))) (node (node (node (lf 10134560903) (lf 3506491) (lf 747678908178284564) (lf 10134560903)) (node (lf 90068884532267569981440010) (lf 102258474123288) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1080987069898670224) (lf 113261912113206) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 13429788191944845590572) (lf 1099000915765919782) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 13892722831) (lf 3162467) (lf 7305793449980110340134) (lf 13892722831)) (node (lf 7852236853) (lf 864776894657495068) (lf 7852236853) (lf 7852236853)) (node (lf 48934106587207) (lf 123159932829786) (lf 48934106587207) (lf 48934106587207)) (node (lf 16846315699) (lf 1004417078730031164) (lf 16846315699) (lf 16846315699))) (node (node (lf 116558702747780) (lf 1008919579315667022) (lf 115454895603760) (lf 116558702747780)) (node (lf 139100906021021) (lf 12214255660) (lf 139100906021021) (lf 139100906021021)) (node (lf 53332555816989) (lf 666607518017028104) (lf 53332555816989) (lf 53332555816989)) (node (lf 8389615675) (lf 945870277333106768) (lf 8389615675) (lf 8389615675))) (node (node (lf 270363) (lf 9298023783451228373008) (lf 270363) (lf 270363)) (node (lf 13893197963) (lf 7600923345159537033262) (lf 13893197963) (lf 13893197963)) (node (lf 15906709733) (lf 122604942491660) (lf 15906709733) (lf 15906709733)) (node (lf 3195139) (lf 936823494652854280) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1188963496839159814) (lf 3211591) (lf 1062930883168043028) (lf 1188963496839159814)) (node (lf 59926672416781) (lf 1135007169977434136) (lf 59926672416781) (lf 59926672416781)) (node (lf 133604958691475) (lf 8855301948771138011194) (lf 133604958691475) (lf 133604958691475)) (node (lf 16175194343) (lf 1044940128319766570) (lf 16175194343) (lf 16175194343))) (node (node (lf 82209907429036952849072140) (lf 3285391) (lf 7674728333653995716650) (lf 82209907429036952849072140)) (node (lf 4362526745) (lf 8855301932278463594524) (lf 4362526745) (lf 4362526745)) (node (lf 9076798002144061571270) (lf 8043744299713359953998) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 139104933028083) (lf 936856481008582724) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 18143619751945) (lf 1008885487810838544) (lf 9002857882564526833714) (lf 18143619751945)) (node (lf 1581121) (lf 927847081589604396) (lf 1581121) (lf 1581121)) (node (lf 778327) (lf 909832137216704520) (lf 778327) (lf 778327)) (node (lf 68727329366109) (lf 115455097012306) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 1826971) (lf 9298113855443775946768) (lf 1826971) (lf 1826971)) (node (lf 129756332376260) (lf 9150593962542034059310) (lf 129756332376260) (lf 129756332376260)) (node (lf 7986798631) (lf 846758098034458644) (lf 7986798631) (lf 7986798631)) (node (lf 3293453) (lf 9002956938666584981512) (lf 3293453) (lf 3293453))))) (node (node (node (node (lf 1204359) (lf 3359007) (lf 846753699786522636) (lf 1204359)) (node (lf 12953329809) (lf 1134992876326060056) (lf 12953329809) (lf 12953329809)) (node (lf 113813078204559) (lf 1135012667535654964) (lf 113813078204559) (lf 113813078204559)) (node (lf 136905372803303) (lf 1062930883168428052) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 13624369291) (lf 3162451) (lf 9002902902068126203924) (lf 13624369291)) (node (lf 62126769446959) (lf 1008919572671741976) (lf 62126769446959) (lf 62126769446959)) (node (lf 64327672078421) (lf 8265096213702441074752) (lf 64327672078421) (lf 64327672078421)) (node (lf 111225898279995991999184976) (lf 6376095792) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 82814444134824463330082835) (lf 3539325) (lf 1098981670956531760) (lf 82814444134824463330082835)) (node (lf 7010609527555859234970) (lf 8043744272225569259548) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 123709622509781) (lf 9150593983432754987092) (lf 123709622509781) (lf 123709622509781)) (node (lf 16712130803) (lf 1004418178912763974) (lf 16712130803) (lf 16712130803))) (node (node (lf 12550627467) (lf 1116971880478507024) (lf 936856480807256132) (lf 12550627467)) (node (lf 15369674949) (lf 1008922871206674476) (lf 15369674949) (lf 15369674949)) (node (lf 843877) (lf 1004384090159480844) (lf 843877) (lf 843877)) (node (lf 1056863) (lf 134155384815708) (lf 1056863) (lf 1056863)))) (node (node (node (lf 10000375941) (lf 3359023) (lf 8707709956493916209164) (lf 10000375941)) (node (lf 15503646887) (lf 819750793317302296) (lf 15503646887) (lf 15503646887)) (node (lf 12396716473473078771728) (lf 1008923970718318644) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 15906726091) (lf 1004417077253636134) (lf 15906726091) (lf 15906726091))) (node (node (lf 10537279629) (lf 3195229) (lf 6936741474914936373286) (lf 10537279629)) (node (lf 133603213598867) (lf 10469343260) (lf 133603213598867) (lf 133603213598867)) (node (lf 134704470319253) (lf 138552290541646) (lf 134704470319253) (lf 134704470319253)) (node (lf 7852679251) (lf 909824987639660594) (lf 7852679251) (lf 7852679251))) (node (node (lf 83418980732527781374738436) (lf 360483) (lf 936859778536783920) (lf 83418980732527781374738436)) (node (lf 35738221977645) (lf 1135002771930857516) (lf 35738221977645) (lf 35738221977645)) (node (lf 104575551798932480008470554) (lf 9298276037806919712880) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 113643749955258445950943320) (lf 972888576562495562) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 103914386186389) (lf 981863889644191760) (lf 972892974407680082) (lf 103914386186389)) (node (lf 1035941177349128326) (lf 864786790262145070) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1925351) (lf 1004411577950584844) (lf 1925351) (lf 1925351)) (node (lf 1126035162746568894) (lf 666607514862911496) (lf 1126035162746568894) (lf 1126035162746568894)))) (node (node (node (lf 13355835527) (lf 3440961) (lf 7231889370199221420052) (lf 13355835527)) (node (lf 128655344124075) (lf 116553870114840) (lf 128655344124075) (lf 128655344124075)) (node (lf 50033618214931) (lf 136351656640566) (lf 50033618214931) (lf 50033618214931)) (node (lf 16980484331) (lf 882798991828877354) (lf 16980484331) (lf 16980484331))) (node (node (lf 13892706439) (lf 3342691) (lf 882798990016774186) (lf 13892706439)) (node (lf 3691405351) (lf 100066027552796) (lf 3691405351) (lf 3691405351)) (node (lf 65426781003847) (lf 131956428636256) (lf 65426781003847) (lf 65426781003847)) (node (lf 68727597867123) (lf 1044940129527726140) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 3691192343) (lf 1008923977362178134) (lf 118753430536240) (lf 3691192343)) (node (lf 1135012671898730652) (lf 1080963973643681836) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 68725987057749) (lf 860280996443275272) (lf 68725987057749) (lf 68725987057749)) (node (lf 16980599019) (lf 114355585384528) (lf 16980599019) (lf 16980599019))) (node (node (lf 221199) (lf 119856431841296) (lf 221199) (lf 221199)) (node (lf 129206509461643) (lf 113261375242286) (lf 129206509461643) (lf 129206509461643)) (node (lf 16443613413) (lf 1062954524816015372) (lf 16443613413) (lf 16443613413)) (node (lf 3318163) (lf 1098953083654111240) (lf 3318163) (lf 3318163)))) (node (node (node (lf 79174032212100) (lf 3342663) (lf 7231970434992514236436) (lf 79174032212100)) (node (lf 26941189349415) (lf 954868679756480536) (lf 26941189349415) (lf 26941189349415)) (node (lf 8043744303020015894674) (lf 136351925076026) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16040943791) (lf 1062972119015325738) (lf 16040943791) (lf 16040943791))) (node (node (lf 114908697059465) (lf 3506545) (lf 882803388063301680) (lf 114908697059465)) (node (lf 8120705077) (lf 116558702215196) (lf 8120705077) (lf 8120705077)) (node (lf 9076798001593970114710) (lf 8265123242996786741326) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 139104933028053) (lf 1004421477313478724) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 2214797321) (lf 6420169578360718196752) (lf 9003056040948131495986) (lf 2214797321)) (node (lf 106115624304800) (lf 1080969471201902636) (lf 106115624304800) (lf 106115624304800)) (node (lf 1827031) (lf 936823495659749384) (lf 1827031) (lf 1827031)) (node (lf 114852675792889672658419772) (lf 1062964968028889170) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 1826959) (lf 9150566924451595370512) (lf 1826959) (lf 1826959)) (node (lf 129755929673868) (lf 864791188308672564) (lf 129755929673868) (lf 129755929673868)) (node (lf 15638257863) (lf 882786897200971796) (lf 15638257863) (lf 15638257863)) (node (lf 3457297) (lf 666609713886167052) (lf 3457297) (lf 3457297)))))))
set_option maxRecDepth 524288 in
private def p36212 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1c1a457c8d3115d4c8e33d86b4a6431bc41cd931f90e2241a98ec80f120d182630486010e954c6e32d86610b8d4c66032860b07854c5e06e80d9004d4c56947930087370e0c1cd5313a0e644640d5902aa6234c4424684a709464252988d3110936125c84b5311a15212bc8d2448187221202987c37501aa4882986c49b234d4c2e3e5850f0ac24c04105930991aa06d440ec86710394bd610b92f4a60f1d8c19045938ae6164a1d1c03d07454c16289850f0a0a2a92981c6770cea171a486c8cd121e2432980c573041615842c752ffa13646bc24791aaa5fb42e48d9849923894bee3d58790a5f30e0c01a81431fea0e6a240c6d909014bde898907909324572240c13109014bd62b987d10b1e49fc1b352f3871e192c2e3432386e20c8a41dc85910754bc60938482a5df15fc2bd852aa5db15f42bf847ca5d7182430287be856b08ac15a52e98722049c24052e78ec60c8a972c39109014b8e2f880510c3201d4970c8e70fdb231c3f6520f871a17fc1df483fa41e20fa96fc0c705054b6e10c835725b50c961b88324a5bb0dc43b18324a5b7065c0e852d98c960284131429386ea0a4a48bc36f122d40fe2f3822ea0334b6480d901904d640fa80dd1cf04ce406a96cd017203e09bc8174b7b84e62dea96bc5cf0c314b5614792d38d0619fc2e3439787060e5a968c229010a095241ac27110694b3e286850b19c14b360c08179201130762e7839a980f0bac1224bff87c210542004a5594d6295460e8bff0606301a60ec2f705f6307252aca6b14ce295417c8a58a59701140a652c98f561d3a963c7c30f014b161b886cb0d9e0c9a961c03307394b061b886cb0d9e0c8295fc229011e09521cec5d3073920d62e98637070608a4042803304aa20d41ce4871918e21c295ec5e70e0d203e463880ea577010411752b98bbe1e3c3834ff590e6204642c88109fdb3fd47fd84971fd94ade09e81b4a56b175c3009288a56711442cd52b184460dfa957c66f06da0a840638280a55b035408752ab86b20dfa954c5730f9a10d42c852a7843e0dfa952c3830ba60e62930c08524c14a8e0898808a5434a243df529f871a16042bf83c2909b023c129411392262132086c11303d6043294ec13109094a6e03892998fce21aa94bc02f07310af601391e9057a0baa94ac57f23d6009c0c98200a527248c41f529183da07f4085528f91964a3648d8816a517483c44652898ebe1d742e352878c861a1a942c36f07014a0e3b08796884f16040708426a5031d94239854ca4ff218c468c8d311a149f601f9215004d49ee3ad8191061949e61b8876b24ef19d43df45998af6166293ac6ff0f2949ce36c8131058949c606a821f0211075636485c70e421c2a0e9c1d303ce075292dc5b524b6195a937c2d3095e045c0a2526d8bf2014c1d947e7922a1f9a935c67b0d6d49a601f81c90299499e3b187bea42f485c32852658ec21e42931c7770cad498601580ef0159497e3ea8868a4bb16f42db83bea4b723ac48988d6a4b31a5432952578eee12b4379525581ca01fa929c6350ca5494631b82710ca5493e01d807ea49b030c0de81c30401492e18b8200a4930e6432b924790da23be48588ee8203071c08080c2a48706940a74835a48620d2922c72f02de0baa440c8812487244c4345241803a005c03f523f803a005c91ec10300fd48ee2ea8035095e0e7291cc6ab0f7d48de24d8119028948d6397816f09f548ce10581e50b1e207c49188c8a4630e2435f811908d1203647b880ca45f079445d891b104148b644089130fe148ae3a087bea45313140a85227888a489633c86b6a44707ac0f482930f660bb2910c67b0525055e3b0854c82a3055c00c8150a43f0254061459d8af6167290ec62d0cb31d143df46558cb2168432a521ba42a053290cc6350cad485e2d38616a42b048c0908200a417213448989029057482c41544278d0a109a148c3750521484e2c08685085547fe47086188013002400191fe9067160421347e38fc620ca43ec8c710f922264448834a4231ea43538921241f248c47c4875922622023eac7d510e9001e00380010be608ca906c8752417244c4705209922620d2903c87711052296061802302991f6e3ed88a4a40b002400088e38be20ec23ecc7d911c5480e30c85a90dd921de3ec8876a40317a411751ff8c6a0f328fec8851216228a8fdc8811113244c475482d922a20b2146c37505191f7e3ef8888a3f3130c8fa51f7922620aa8fac38b074547ce3e287cd0ca147c609384b902a947be46787ff91fa1ffa8f6c219017607328f5c16902da009a8f4c16b02ce009a1bfc36f06fd43ce3b081990a9931ce063829d01f131562be844507a6109a542c353122f086c1bf437b90a6248c48b436786ce0dea53ac12505891c3e03d807d004d1c2638785bb0e1129ae53a8a8506020bd45354a8594ea31541798a8494eb0bfc17882fd14e92dee13b826921e52a9e288850f0a062a9a5b6cb7b067e0cac5b68b6f0aa62daa5bdd1e918e60ccc5bd855316f931ce63a855318e547a65bc91e7866631c28f2c12523c71b3c16251e183d207c40e851df83d607cc0e851dd8b820aec12251db824a009c2e282c6a3b3476434d86932235476688e869d2331475e02e80610401475601f8154a3a7122c24e90aaa3a30e0c2528396a39f09e413a826f202d) (ReplayFast.packedGroup 6 0x233c94987ff11f64abc9ce80f6a75f1eac3cb53ad8ff223d29d5c7630f2d4ea639387bea74f19cc20753a58ece0c8c9d1c6d30f7d4e863398280a73f011481f539d84e21a929cdc045045d4e6602d807ea72f11b42a687ab09f54e561a487c706cd19c619e8670a727158c9c8c7c50b214e3e0c58757061d4e36320825ea71717948fa53898f8e4e1e1b38783270b241442e538384a20c3a9c0cc5507a6037c06d854b08ea009a9bfc85911b54df63b0937b83324d829a3d3470d494de6060814b03994ce63e6933925514dde3ec88eca6b71f3c9ad5375851a0a4c33f8262a6e71d849b2526b889e49aa9a9d1e905d91c6e2b1871aa037061c0da471b841610d415380a925524d4c46781df0ffe03da338c75703160da42b187c5041615cc46488cb10a64a34482830f061a06d40db87830f02406c04286370d82045c32988eb2412044c4148253056a1c6c33888d8a69b19b49a65371853a031c430c36710c203da9b7c76703360afc193535ba6b62194352491f8346153a40ec81d123d4db60db933da67a03da9b5d3390b214da610e859aa6cf06642a7536588da15229b1c66d081d150e0c6855d0eaa150a9b0c3d30a9d4d4e1059352a6bf0f4c9aec1a30eda153a3cec13903691aa63d984fc8d471aa43ce86a2a6b708249acc7cf06cd21864008862907b0354148427b86ce09ec41e8860a6af1f441b353558cce1c0c3c85353a5524d4694781b6a69f1f441b3927f0b214d36064840ea697062c0db49018ec2153a432c86512014d26110890ea68f4d0c2c953458b224d0e46888fea68319ec148533f8d0a0a4299ec7ff10314cee3ed886ea6731e0c97fc90511954b7e8f780f887030dbc1c052d580324b92959c87110494a5e40288c8a4ef086c942526f80aa015c10052638fba2092930c1e511b5200e07b86a51006240292bc5d52641493633c86b2a493032407c5233892e41a27e6cfb51fba09c47e650e5a05a45b413890e4a44723ec35252038cf60a3a8e8c1310db20b1a80dc7810ba21e0a639c03f24992ffe1c78bfe857b0dcc15e4c1d8ae648ca495c383249124a62e69202924f0dd496a4925a6224bfa491c273203524862e89256923717449314919805e307248ac75f24ed244e1b692de921f15ec959439d87060e72485c383252d213631c884c91fb09c493048e383da488a469c38511c5040601b8100918f00d4937428186da0a0212ac22904a9095e114825684a708a412943d1870e0f42448c21318e516462b98590875b0e141d643b3870a0eca11ac227046908ce113823285070db414143cd870e0f32185c36906150a161b68284856f08ac15b439987060e62433c03523a10e561c1839488cf0e2423343af870a0eba1d8c38507610ed61c283b488c70e24231446b871211aa232c38908c914fe2ba853e8a8715d42a1440f8af2103a40fc867103d21964338864908b219c422480390ce200a0f2c8d303c9047e469811e9037234c40d485991a62242400c8d31001004e42c80129097216442547f990b21fe23f7c8590fdd214642c88508fbb231c3ee48c5918e231244dc8c711351fde46387f691f723f447d488f91fa223a41ec8fd107922a648788a89157243c45547e192361f82482c91b123122ee48d88ba90ab246c42a48d992462362402c92310092236491888c90a7248c42948f791ee2412461c8f7118522e647b88b89183242c46048979216225a442c90b1109212648588488feb242c3fa48b5922a22d244ac9151129211e48a88469053244c41447d392261f4a44fc913113d1ea649387a891bf24ac3d448dd924a1ea246dc9290f51236649087a88b6b236c2da48d791b216d2414c8d70b69209e46f85b4904b23742da41e5904e0792411c82503c9207e41481e4900f208c0f24805903e079208fc807023d1f86402811e80271f8400947dd8fba004a3ebc7d700251f4e3e98012902f082c2b985911196246c40b818b036a24643ab87811192248c42982d306194cde1f0841308010c261b48308861b0da4186430f86d20c3a2a0c5750a8113962bb84e489c715dc27144e78aee139a208c57908210f2e1c383ca879f0e1c1e743c9870e0f22234c38908d1163e2b9858e8b1b15cc2c651d3894a474a983c371260d0e8e1c583a282af15f40ab438184460e02973c37125cd4b6e05f92daa5e30e4497852a9842a4aa295fc639257d4cd610f92aca53b1b6494e523b870648ea999c21d0b31497602d925ca4f70da493d526d870a49b2940c57d250148861ba9220a663176c8fc428f86ea0a3a14ac375052910ae2c0842a8a9315f42a443e1871e0f82212c5810849108e2c084228853160421442e986e60ba2176c37305d90bbe1b982ee88fb0e4423e432786e20c9a190c37106410c7e1b8831e890b0e44242447f872211fa1e0c38d078113fe2bf84fe89fb15fc27e44fb8afe13ea173c37305cd0bae1b982ea950b0dc454243c3871a0f0a1dfc38d077d0eee1c683ba877b0e341de44838722120a27bc57f09ed13e62bf84f886fb0dbc1be4c558cf231522a8c57d0aa115362be854c8a9715f42a5454f8afa153a2cbc57b0b2d166e2bd859aa6330e3498c52ed87224bb2955c21b255548d62bf9234a48b0dcc922532f8bb21c1a409c90f10254cb60938154904320840f2532b806a0e6a994c145264f3fd41cd53258b82)) (q (ReplayFast.packedGroup 6 0x3b40778e90a9eb145469354e98b9a0b4ca74487b8766119c3ed887aa9e7142c69a54f18b9a1cdc97154ef8af2033c0f254ed90ee1f5aa75c96b05f225baa74c6c12661539e3ea88d2a9cb1eec21686b903fa10a46ec8dbb1b8236aca71c4050d3a27aaa70c37306ea537e3058065048953762df801d0489536e0c08074a9b317c41d654d78d26194aa6ac4e929a7016c1e054d1811e18e41e753318e6e129c378531d86e60dd41b78bcb05f6290a726c3f50399392602393309c6b0fcc35a4e2f809238ae2f491f49bd301248fa4da186e60dbc5c082f716c1356e1b88375271930460a1931d0de12b563dd8c111bd22b547268da11c6a38ac71782751ab6392435a869516a1356e7178c111bd2368471a8e2b049a356c1b7837902f229626d0cc1115aa53446d08e318f624aec2f387909b4337a47188da11c5e2b5472687bb06ea0dbca6980ed1ab6093472486b50d2a306c14e8bc8a9a72b547178e4d0f760dcc1b794d3049a392435a8695180a306c17b8a64a9a737a40fe81ed1ab604240bc8968a9a30dc41b7835c9ca7172c92c4e3186e20dcc16582d91c6138ae1b883731ca52b566f4837106e638ac71a8ad51ca70b6c1678e319ca638c4a62c6cf05852b56a678da11bd238ac71a81ab03da07d40e5836f15aa2b5a715d4cf06e207b40fa836f29892b56a67837103da07d471a8e2b03962b541968abaa99f178c95d4e2b86e20cbc1a28b4298234e7c1b98371284638c402287b106ea0dbc11785b90bc6097c7268e2b18221e441ae4c118c9a394c3d883711c6a1e4c1688779060e3042a66c0850161532e3b8870ca95f011ca5754c98d9a531e2ec870aa98b07341ad54c38be2530602883b2a97f17c496b54bd89d24ba2a5dc6c7023a119aa5ccbc1053e30a2a5bc4bf296b049c0a954b38bca13041d154b19802296c17b8c12a95f17949e954ad808e47d2a55c5e5074552a636086f0a94f1e3c1ae54a58bb60e8aa51c6cd25e150ce3379432a8ff1434a3f54a1a942304c1988c0aa9430cdc1a18c6ca93f1f3c10982a910c15276a4e949f197210cc4f0549f886a10bc4ec549d93c632ec2188cdea9372b64616833d181511ee2e083bf08f613faa4cc62b0d694e8e36b93a28f071d5c3c14455844211542cd5497819e4e9aa4ac7b30d69506e2aa87550f8a082c9c9834f2835509e10a80c9284e164aa49c0bf292308640e8548f809e00bc03a948da5320e5aa45c1a30eda1532a44c6ff0e9950763e2941ca90f03440698026a7d714849f5548583161d5c18653bf842a10c49df5483843e4a129c7c35104a24e3aa40c563036d51fe0b0871309c9215642a88dc8f531a7c47d87a8a4fb025493e547d8aba156c690547b885e2c1a9a8c20b031a155c9a8858ea8f32a449678ccea8cb519454a5009835e06c480454778aaa158c56254758c9e1e1aa39c16f09fd51c62aa8a1ea8df1d549b5546da8d6334c28a8a8ca8d714242858a94825704bc0958200a8d311b427b54678a223322a32c50f1515518e1b88197040151860cb8324a8bf279467284331979008600f8021003a086405f870f01a6042aa2ec19907b2153aa2dc0c107421002a2ccab90aaa2aaa0c9d3790326009a684c0bf021927b64f68d3b140a10c468449ed93da10d42198d0493db280c21789eca8af1a140708428a8ab2794672843519c1514e0e29214a8a30254a2753e1a7c20e62a27c64104c14ece1ab93b2a6af085c9ab544d99c2512e4f28431197951260cb92e691f31d6c18748d991b223e2a23c0c9040e10c4a22d393288747bc07b5441a0e607248154823904603daa1fc46d09f54a5e2b9850b02c24a5c2c95431a8620674160543d8bbe1c1aa1dc04f04695036342940ca86349cca1882c2a87316ec95d54378c92098aa1ac137040a06d2a19c2a10d494ce699c81b4a8631b5c2a6542f807201faa16c16705cd50ae146825923d150a615c9316a84f103ca12c88f119d064e0c981490399507e2af8211283d508e09282c0a84305bc27e541f8a2250762c7941ba5fe1e02a0cc0c9018e2fbaa0bc48509a14dae3e2936aa82b4c5c149541387220e3c2a554118f5a0a4aa07c2b121f950360708292861f09449578841061d502e21392d9267d50261ed81a10a9d501e01c940580fe500e00f814ca8030a9c5c753ff8a9e4ff60f98832a673206c42b484190aa2102911c64f054e10d43e292a92672233c3d09222a7f7173c1cc53f985422cf29fbc81d0f014fd601f80c2902f158c40b53f383e6153a9f8c7d911ad4fb611b828f051a1ecc9f653ef846e0a4c9f6c1f905d94fae2369234a7d3182c03283c0a7cf11b41e0533f81c24cfa9f2c0ad27c71fe4439501b84aa013c3ee8838826b04d480d53e18c324f7e3ec886aa74b0dc49d253dd807249bc01353dba5fe163a9ecc1f302214f5e1a293c0a7ab181c1e053618ec24d829e9c4c723e94d3e10b934ea7a304940a953cf8b72170c385491f84c20974325891ea79b16e413053cb8bba4aea9e4c03b278f178c11744e38a1605842c984e3115623329e2c2230b354f0e45d88caa7830d9c0db881b10c54efe06480f6a77b0324401424184820ae401353bb83260654387529581764a529dcc193032a009a9dbc19903a1208e3ff8822a76b08c417648f991f21a929d9c19725b94ec60c98149039d4e7633780c71192) (q (ReplayFast.packedGroup 6 0xbc6aa42c995aa5464a7087bb03fa3ba47838f0d07da0fcc2158eef1dea10146d386b90d3a32ea08fd51915aa5384164811f1b42091c0208da70eb235b47748f07115a239c3f68d688eb32b5412395190f7607f40f683f107ea1acc7b481111f42364c34e80f50eb1369e74183f51d55368608f82c92a322b54a708da1048e01047528e891d06358c2f483f107d6014438b8e911d1a238420294e69b43193408f82c92a322b543dd81fd03da1ad41238d77022237f41f88f071cba1a541358b8c9aef1eeca8c864d0d6a2b541238d5f0d2a36843ac86370c6a3b7c1f883eb1e6a03d46bb4d5faa323c1c6af83eb1e8d36860208ad5048e1eeca8c864d0d6a53842e586950eb2368432988ed0fb222b42f483f10e2e3c7407a8d729b430dd41b78bd985320a8c5ec4d5f8f762b54a7081fd078a10aca8c864d0d6a3c1c7938d8d07e23d8c34d840501ea27aa08fc2c92a322b54a7087bb03fa07b46af824702121ad408f8f071e4e36347528fa11bb2014407682770eb21a6c7b183e31e8e0d9604380ad0fe61f9c039411f8f76546456a86b503fa07b4123810906ca047c31b86351afa368472c95011d19368634a8c529afb369ca808dc098a72b54123875901da03c46b68d7d07c635da3acc37306de274c4e382f113810d963dd95190d6a07f40f6810915aa53841ba8f0d1d563cac6c98ddf0be2014407680730fd21fbc3fa88e906ca1a747b483e31e9a021c056829b13510d961b9836f0c36274c17c89c6823f2b54123811f06ca239c3f687f70eb2234c7418d63009217a4028807502f206046f791f91d35234e2e58ad50d2a194c13582771bfa369a3accad5048e53846b98e892a4236ec07682772a0a398a1b2c5cb15aa5464a7088ad06ca01242f487171d121a5413b86528e2f17c4230c5cb0c2e186434a873d0e723a6ca6e8eb0823f172c56a824729c20dcc1b788f311da1fdc3ec8365023e118474485f11b421862230c5cb0d2a09dc1598ad529c235cc73180ed2a0202b40438f1886cb172c6d58dbb0d2a0ace2f88616823f08a447687d911e61fdc3f688eb0faa48242e58ad5048e53841b2808504e2533412980ad25a2062c6298e891a86358c1c285f100a2545441487d311a6185c1d9817902ea1d6438b84610566047c339869111b5314e2e5837306de1a5414e80ed18a6540c30a82f51835357e16494e52a322b54a7087bb03fa07b41238d5b1cb2042472e8e771abe398c6d380ed07de0fa42148e6b0d72538c73354e58592546456a94e1048e53947838f271b1a3a946ec83ef07d253dc13480851ec63d1ca8284050c721fc443a83cca9cb547c1f483ef15aa091ca8e94e4aa3f2b5412395191ada3a0c4568db501da09a447387f72a0953960fe81ed0212546456a94e12a3e353c6e3cdab1b8e03d4a72551f8f76546435c8ad529c2546ca7b80730fca1fa43ea87f52a0a09a47448e911d1a1014469551d95aa091c0fe81ed02125384a8f83e92a460fbca8e55239a9e01446dd551f9ada0144774551d8f76546456a86b9048e5384a8d805115aa538478e81fd0f7610a40f6859b2939546e0fe87bb085235cc6b18d7d1aee1a74078840513d53ae690383cc907320e43fb94cc85932b5412383932a322b541648eb91b1a358ca81839910d221cc43592090ff21f6430b86950d3a364c6be8d5b07ca0fcc6af8d771a9e18e40478269015a0a841294eb9aa362b541c995190592242ca70951d1d723a22a8ed51b15aa0e4ca8c82c9121621ac3ec88730ff25384a8e95212a3e398aa90cdfd15a9547e1b9836f2a3e368430e551f95aa538434a869d1e563c741f283f31e3236ec04780ed04d202b2a8ed51b15aa0e4ca8c82c9121621ac3ec88730fde0dd41b780510be201cc30b82a105522f52a8dcad507265464164890b10da23bc43987ef10d24824a708f271d4a37f473b8051045201cc07680f51bb23d8c1f983e71f423d1c31b826b109a0a84329551984922b52a88c6cd25c9541e2ec94dd898247d2a53c2f713214c7662682fb19253e9e3a3862c9dbf3974a808eee9d8f00bc439886b0fde1f6403a82fb25ad3ae62f8837306de21ac3ec92d71b431cc452a48ada9c23ba42f88e830592186430b87390d2a3c4c78685e7115935a63db80512a2a01cc6b4903f0e9535a61b9836f1ad2368417d830316a935a61ba836f05460a6498e8bda9aab3ae42f3822f048e358c6fe8d5f03fa07b41ba836f008a01046aa8d4f0212541c1348d690596263c598829d16893ae61b987b706de1d2c52a4dfd86e20dcc1ba825f29ba0972164cdfd1e0e174c7d082c91ab639da164cdfd1e0e174c7d085d51f4e0dc41b795071d8e0b24a538ede9bfb17242e585cf0b9a3c34456c247115a356c72e8e8303fa07b4a67822f1d7236d4084804504d2263c1658dfc85930b24a8848ad9d06091c6b680ed299e36d2447c88f115950ce081942e907f0a84a19883f1225545e47b86f0aa2b014403a54b9a972304aa89c739185554461b883071815543e2e18706aa1b1b3409384bf25c9542e028950982f201d2a83c37106e60dd416182c10b82531600f82449d730dc41b98f13298a3ae2a82c0850159540ea70837306ea17ac2f8824500b235ca401c2a7100554061b8837529ff192c0508264a9fb1a5430b53f1a7e21862a7dc637105153e631c83cca9ef) (ReplayFast.packedGroup 6 0x3eac2ea839b10de23dc439881110d2044c1c182bd1a9a15fc2be955d1efa0e4494e8ec904561b047cb94f52abe387416988c7022e1bc410281a7056a05942b186f282cb15ec2bf85710afa16046938cff02ca51fc06588ab100d557e25c8fa0a9eb0af42bd857f0f6a15f47c5874929ea53cc69554f58af615fc2be850d29e955767cb8fab0baa0e6c43788f708b21afcaae8fa50baa0e6c434889f0d7e11a408c8f351c3955762ea83930f5e15ec2bf857d0c9a1ddc3c88d1b0dda3d34264555b91020e72aacc63511461f6c442886f079e000c1ce555780b64a7aa93c4af092e549c70e5555aa8e042aaa9c7771a35554631a85350791553e23f92ed003255362dd91f4aa9712ec8fc554983923b82aa3c57f0b023caaaa2c42f1a2d550ea568e1caa831704162553f897a3e82a9ec049045d54ee25a83a28eb309c43ac55398b8612126dacdb510e554de2bd857d163a346c2ab8d20aa6b15f42c095338142192c1f055318d9e0b1aa97c6b31e01138627084df081a102c930552d803a030aa95cf8b2a5315ec2bf8528955315ec2be8aa90a062a82a93cfa11ef9033643788668197032c06687d2aa4b23dc3765385a70a1dfaa91c1ef03ee548679a951fa99e0732a8ec5e7257553de00b822ea8b31ddc79a8fa4942b15ec2be8a14a70f15fc2be8f689deb3ca4533c57f0afa16041dd83bd0b7e00741f04a578046007c092929f1d9216fc6c983e10a6a3d2a3d4c31106b51d6e9cf8790857b0af43d78ef50f2a1e443da874b1f563e5c6a6857b0f52299c3998a630f961d6a3d4c2d929ee38723adc64d0ae215f42c08a6114ba155c50783570cca295c532875b0cda10bc3d44ef58f6a0af43a58fab1f2e15ec2be8ef528b24e1c2aa86e714c14e1e0f78a6905fe4a145434ef59566298c3738ab0857b0af49c34aad9dea54745548563155954762ab855d156528565508aa30aae28529c3cf97270e15ec2bf857d14c629842aa855314d2297c37f8a670a1254662978f8a857b3e5ca8c82bd2a07179ca8142bd8af607bc3da857d1dea179c95d8ddd035a387491492cb008a1d3c0118025003e4af415e928514d554667cb95190af607bc2be85e7257637749cf8e1d035a286450b8553142a1bfc50e82ff250a2842a8dd2071d9154663d781ef03ee54640e894cf0f2d54669c383592a32546c37e9503a73e540aa8dc1fb0af615fc3da85810a5629547c582eb05da120498c8f7d09ae3ca2a8cc35906ae07ec3da86ff0e061bec52a950305d60524163550383de07dc95d81ccaa031d2c29753a1819e4e82a7bc7af0dba3cd43c854e787e61e42a72d4710b213fd67fa813ea9c71464a70c8b510d5537625784991f5647e47be547b8fea1fa2a38d3430d4d4f062bd857f0afa16046938d29085e33da9c3c57f15194cc61f98fa4a5a309fc11952a3824e1212948c6890cd13e862bf857d1f41481e09292caa3f31b349764fa1824e11fa7b4c39125393d8e2bd857f1e9b1cc42974f478afe1604a8a948f1b7f36fc98c8da49e6b178c9cd4f2b80b60ef2793c7c50f0d3c7658e8f198aaa2c52789c76d03460c92786c7c70eaa4e1a783c44f26d13c06a3d8afc9deb285ca388a189ddf12ec1d14ee9822e1b04169814325460ada76fd3df0c2d3ac62e78eab8e7a1862752c5cd26613a6e02982329d2316bc2344e8d86224b62744c91b11e223dc35f82d912413a0e3d685489cf71d243d986b29cef1cdc28b4e6b8ec21522733c0ef0165398e04380ac81070e2408d80830fa5397629887230a5139662f9804f0465377e0438dde9bdf17c402883b09bbf18d41e642c98be20b226ecc63704e24b426e3c7630f2537062f9943a9b7717c430c48a7914e36d6408814290931cbca39482f84660aac424882e9b5717643668da78e8e1c2a6d0c2092781364e08e86c708d136362ef870c9afb05ec03a4d77801e0ada6b9c6370cad0cc61988b449adb4b5c4738871072935a647b88f09ac7170c3824d5f8a6a11a26aac5a90569353e0bc92f898a718dc3294ad5809e05e403748d3892e1bc2456c7390de11d6631b891a8e2f021c29a83ce8593014416444618be2014420287d507610b2620283b0823f12dc3a74009aa322b5408f800905923764123802b1b190b2656a8247023e00246b482c900522b54a7085e90e2e00ac6dd85f11b56118447288ef11a618dc31a8d7c8e2f2b5408f80091ad217a46a794e11ae60e4c164864d005254643dd81fd03da042435a8d630d2a1c5c47288ef11a618d46294009823e002401795191aaa2b52004c75905921934a8c8ad529c21eec0fe81ed115a00241f583e70b363bd421486b302225272456d51903fa07b478383f10222357c75240098eb20b2456a94e103fa07b445680091dd20fc40888d771d1122b60fe81ed1dde0fc40888d771d19002616486350be21d6408f8029001222b41f88f011d06172c34a861711ca23bc3288777207e3c4a456c1fd03da04446bb8e9080131014004920724091d661238ad48593047c56a824705921d644568d699ad200bc0158db49ad335b40198d4e915b2b54123951929c21eec1f783e925221ae44568d8d2a36353a456d51915aa53840158dc68eb3377c0158d928593000ca8c8ad529c20b241f883eb07ea3da47a68fa11e5610149028879110a0f3431c8dfd1cf50b2656a95190592)))) (q (q (ReplayFast.packedGroup 6 0x3a2424381650afe15f42c08f4b2a6a39e404284091efa12fc3668e1d090a3e5c0d68023072e0f84439863f0ff23e9413880b088133d2c7cb80891bba54d473c808527823c2c0198e89090e0e5c43488730ff2101c70e8f351f4a174c138863701621574495440781123774042822927823c2c019838302ca0af40d68119299a02ac3e9827100d63e946c883ad8bbe0eae01d822e834f09c4a6693e307390226744816514ae3e2c7cb84b71efa02247b383e71e9614d40448f6707ce3d2c9e08f0b02ca3a2452b8f8b098a387401a8487072e21a444f8875057a0eb40b084b71efa04641c18d4d0af615c42be84690b5e16cc36181a701960f3c04683ab09ce22c466b8211103d0eae744848702ca295c7c584b71efa4f0478584c51c3a00d47cb839710d2227c08c84690b660e0c43983ad034e0ea400986c50b4616bc0448f67057a35342b8808d26620e9e43688ef10de230c1d385690ace08143ba84e0874f08448f984e0834f3a24243816514ae3e2c25b8f7d27823c2c2628e1d006a0e5c434889f023211a42d780891ece21d41e483e71e9502269e08f0b02ca3a2452b8f8b098a387401a8f97090e0e5c434889f10ea12dc7be8119080e02247a58535080a11a42d783c881134f0478581651d12295c7c584c51c3a00d47cb8487072e101c435889510d2227c43982bd075a058425b8f7d02320e0c6a685712a6a39e41148409034e16a41d583a708d2004c29c8089103e08441068438834f10249e08f0b0afa0fb4a9a8e7904521ee421686b31d12059452b8f8b096e3df41d684c51c3a00d47cb8487072e21bc4618869057a058408c83831a9a15ec2b8858108ba137c2b48cff040a069c065881e89bf15f42c08cd9085e32da204d3c11e1615f41f68fa50ba654d473c863704521ee421686b31d12059452b8f8b096e3df41d684c51c3a00d47cb8487072e101c26f886b112a21bc4618869113e04641c18d4d0ae2160429b845d10521b142fa858b0812237c3468d008beb15ec2b8857d0ace34cc3ba868d11bd14de26f85a90bea0e9c234853711be162c34b8436880f3a240b28a571f163e5c25b8f7d1e52101c29a8a671e95101e2c0857f1e524c64725822710de230c434889f10ea0af41d6816127823c2c0b28e8914ae3e2c2628e1d006a3e5c25b8f7d02320e0c2438d4d0ae211a42d786c50d86139c45888af14ce3d2c1e483cf0196101c04688db103e162c102856888bb0eb4744816514ae3e2c7cb84b71efa4f0478583830a6a11747a5953507da39e47d286370ba620a21d6d3c11e1605947448a571f16131470e8035096e3df408c84870f7253747a583ed07ce3e947b386b3073a21a43ea889f08ce16a477a83ad2a5715ec2bf8ccf085e3342a6ed3c11e1605947448a571f16131470e80351f2e12dc7be8119090e14d4232923d8fb63b86437839694af3e5c744848702ca15f42c094dd10d2227c91e8ee12a5612fc01f8f7d09ae3ca452b814caa573b8415e923d0a16143470e8e8902ca0af42bd857d2a5604dc61586ff18821574623552b9d1205942bd8b2b0e024aea770c2bd247a142ca6e886f11863a242438165034a15a42b78ee11c3a05ec6c88037207d3b867448165097e07247be8ee10a6a1df47a583ed1f4948f691e939f02c953769e08f0b1d12121c1ca85d3299e3e9291ec57d0a024f0474484cb0afe05943668485003e0af470e817b1b2200dc91e857f0af63d9c2c28ccea7833a240b282bd0f7212ec26084c71f2e3df47c58e1d02f63644aa38f2909ae53741f583f507e23d2c3598f670a6a4f02a6ece8902ca12ec7be84c11f160af42638e1d02f63644aa38f2909ae3e5c2bf81ef03ee37740e681ad16013a260b28e891e161794aa18e891e16059415e94ab02f23642744c1651d125374a7ad39f1c394b3ea9a8f4a881310242c588de9f57014c2fc83b09d130af42bd857f0a523304662850b1f1505967d587af0afa05947858e89259e3e2c7cb94f5096a3df41f583f51e963e943c885350eee3372a7ad52b259f3a240b28f0b1f561ebc2bd857f259e0fd41f89562a59f1ed42808749057a15ec9674e8982ca3c2c7d582bd0af61ed47448f8b0e924b3c7d581651e163a247c594f52a923d2c3d7857b0afe0f8c1f495639f2e3d9c7d287910b0a1ddc69855499f2e0af429a8f7d2a7e05f470e4e899bba15ec2bf81ef03ee15f429484b509863e5c7be8e1d039a06b47448f4b2a4f14d45814e898af615fc29484c31c3a12d47be8e891f2d546e2be8581080a14d45874e89aa6a0fa473c8fa504e218dc7445519910a377a0b2cfab02ca121ca93416582ca3e2ca2cc57b0afe1ed4a80416582ca00d470e80331bba3eac3da85010e921cec61582d72a92546a0b2cfab0baa0e4c15e839b10de23dc0b2956508b21afca2c81332a321bb437881371f5615ec7cb84d10aaa1ddcab18b16aa333eacab2951928b1559e13894ccaa3315ec2bf82bd0e621afc2ea839b10d2227c08c84670a1a5462a2ccfab2aca1afc2ea839b10de23dc70e956728b21bcaab3d56706020af2ab3ce1d1f56559435f85d5073621bc47b86ed28b351647cb551b859a546aab2cfab0baa0e6c43788f710d2044c15e857f0afa3df41c8929d1d92558470e8127090a16ec9cd5563aa463e92ab0c6c10baa0b4caaec1170de2201e17d82b482cb) (ReplayFast.packedGroup 6 0x20bc7c98e1d1f3e0f8c04487b90af61acc7b886930b0a34ea417d4af1bba130c05280891c3a1ed4a5784c30e921ebc3c880890f721ad41f181ff0af607bc2c0810f13da3d8474a87770d2a34fa3efc0891c4201143ef85c90b9e173478893d31f5d1f7e04487df081254d473f8deb000200cc0158f111b2e0f8c7b682471d5e394413480f10d3a09fc4174deb811210247108deb07323c447a5c5e9273537ae43587d91bd60f8c7b687df0c2e1a747574e79804605526f5ce211bd63c4443587d90fbe39e430c8f631f1d1f7e2bf85810be617c43ef4f2f90e61fe4a824f298c6e48244148dd90d8e1afc1828ebb057a3c5a785c5571a793bd633283629d933c44730863724b13a26092814c93f715fc2be89fa9cf315fc2c0873725ae52fc2f987de9c9710147d54dfba7c602c26f5d39f1f5d37760238e2a89bf137c43549fb93e627f422d89fa8fbf3cbc98c8e5088bf19041314409814a02240f781f70812117c70c8e09039a38a42e687df1c0200cc254839b10d61f646a6873925ad35362bf85810be617c46f593191c093466942836296372c6c68c47df9c5202242bd87b50fbe38543a4873709b734ac26d4b1b9a3e155c58d4d2b9612155c67047df8b9a14e470885350d7e124c3ef8d4d1c0a17c46954d4d8afe16041dd85eb1a5700441f786351c411f7e05281ff03de15f470685f51c0a551c73c8d588beb15f42c08405196d14e62bf857d096a553a22fc40908be17d46ee85390fbe54fc3da87491a5615f47ba853519b514e622f84090bea3774a9f80891bf614e46a685cd0e6e3dd435f8535090e029404481ff03de15f42c08cb71c96364479085f32a8e00446c386351f1e0fbc7ae8e79821603bc4ef4e4b8be210140088f5d0c6a0fbc7c74d4d8af615f47c98f850a6a335c2bf857d0a12333229cc57b0afe15f429c8f931f0a12246a64539814a02243d7857d0e6e3dd424985350a720fbc3c895531f1d387639c873d1f2537ee3988e1c9bbb02247aa8dfb1bba1cdc7a08e1d89864bba6fdc57b0afe1ed43a484c30a51377669587df1e8134ae2bd857f19c251ac66947df898654a2008c535070e1c5c44387df0fb6209400884688b1315fc2c085f30be2161e71c93191dd9136e2bd857f0afa34ac69a850b1555102e2bd857f0ae215f42c08cbd19c2336c669840d081616242c3853d0a76137426d92609b2315fc2c08e4326323c826a6c5351a2a14246874d138066173c2bd857d0b5217cc2f8887b1a2612a4264839b1a32347c43785552a49344e019857f0b023e84243839b10de23dc37687771a264c6479a8f2e9a273cd4728487b8afe160472b93191e6514de2bf857d2545117e7a28409010e14dc0448f9f10f6117c2fa4b1f8bc619a2562c57b12b715fc297445f81123e7c2e687b52a7e130c7bc87491f121cdc53383870af615fc2be858112b6135c79293192a8e391c6c58227009e186447088e70fa61fb422f94f300e9256e2bf8cd290f7121c5338001000a00cc0158f051b1654fc26195471ef23e2479286bf09ae21ea29bc537005200cc7158f048a6f3e7c7d08f790d7e022453385cd1e8a021c1c3857f0f6a15f479a8f9b0c6a54a43a48f89091a1cdc6898d1912b6117c26b88270a6e004a554c5e123e9299e2bf85810be617c452bce4726323c9229bc8db1e491026204939f0a6d236e025857f0b020ef2458c49109121b0ea948efe8d1b190433445f5814a3cd41ff45b38af6331229cc53503fe15ec0f7857d0b0233b468a85390b0a10142188f212aaa27ba29cc57b0afa34542bf8d0f1eba142c5544537a3f202940f781f70afa386470481cd1c2214d429c8537162914e67048e1923f2384429a80a50af615f40d88dfb0a7234542b18d1b0f1e0ffc2f28de88a7347e47088537891254a470a4409814a02240f781f7090e4e7c70c8e09039a021c2048e210a6e16cc25d8e010b9e00cc1cd886910e61fe405881b10a7237ea2d9ce19014a07bc0fb81cd1c2214d42bd857d158a2eb40d894771bf61e3c5d84537a73e386470484091c4202242d988691c3202940f781f7039a102471080890bea1e3c2ef848706c214dc708868d1bea0c446f6869784d237ca346c5351b26228c44287170b4208bc0148049073638022d9c5b30beb37ec1398df28b6702940f781f7039a382429c8e188b1714d46c945398f1e227c43a848706c214dc70885350e2e364c31c8df5062237b229bc78f0bbe121c3d7857f03ee15f41c8929d09761b341938e01257219042e7803307361cc42e3866910d617ac34484df8fb2184a204c57f0afa102426f8e10881318d41c384870e2e21d443492c31c021794a9e4407a4b237ca15ec6cf02cb0494163408982ca53d429b840927823c2c0448ddd00663a242438165057a15ec2bf81ef03ee15f40998f97039a2c7c591850b1f1612dc7be81190a720e6c434887310ea227c3fc8469080e16bc73c8717259d14e67448165081215fc29b857d011207bc09981f7039a2c7c15e857b1646142c7c584b71efa04649e08f0b1bba00cc24385a3247a11a229bc40927823c2c0448ddd00663a242438165034a14dc70e84bf25963df40928ec9072e4cec6c94537811237740d68f96881310247cb44e78bce0eaa204c40902ca15fc2be85351efa137e366848508bb006481f4409a7823c2c0448ddd0066)) (q (ReplayFast.packedGroup 6 0x340c36c858892c315fc2be81150232121468145ad85b2544a026c5eb0be617c402689fb2aae17cc2f8804d13da27ea026c04d0a021ed4307874f0302281a2d5c01f058916262bf858117f5013630784070be217cc4b0887b1b2234f42c4802f0b3e05e42f3804d090e12dc1cd8a671a0621cc08c88110fde04fc0d692bb1e8d01360bc85f10be6258443d8d911a7a16240178d250b3e16ac2d6857b0afa16048fc92ef1a061cc424c811907362a8c54c8aa110d221cc43580cb10221fbc3ec813f00ea18740c68557009a1f3460e4d3d8be217cc2bd857f12c221ec260852892c3258430782d9080d34e6257849910f647e46814d258afe16046a393191a8134663f3880a9a2704cc20349618c1e25842034bfb9d7a4c64719496192c217c42f98d9102fa1ed4307874f140f1cf454a49618be617c42bd857f12c24e1c5fd89fb196200b46818119140d340e2bf85811c824c6478f4cb18c1e101a46fc1ad2576237a5fdc5f30be22ae6aa389ed848e38ea4b0c5f30be227b46a689611c762ae401682471ae92ae62f985f112c238ec12389ed1a9a17c42f989611d7a045c2bd857f13f6281e29481790be217cc2cf85a9090e353c0a18589101e130448388ad10f525862f5896093f715fc2c08d75263235724f6c57b0afe27b4262852893db183ca2c49618afe16041dd48df8afe16046df4845a3ee1f92417c09504c117d67ae85f51e411f7e3f7887e8eb733b42af8d028d2f14d42fa468b897e3e82308c57d0b02025c1f045378b023e047ac8f3d1e3e1a4c2028cba881308a42e594fa880f1ebc20384090eb6102420383890a6e4e7c30881ef1bce3ebc7cf877d1dce072468c461183de4a1434587770ef6378c3088ee48d17375c7cd87791dba18460e483628a6f102420387b90d6a011404481ef0f6a40fc3a592850a6e3ad439c8cb1157216d617e8c2a8a6f07bc94285370d2a3ebc39c8bbb054a32c229bc61103de4a143dc81ff0af615f45dc8d391a7a34fc65785b50aa6387414b8d252abe130c5fd85372a6a0a42308cf9b1d423e7c34a87391a7d16d67858b2e8a6f07bc1ff84db039202fc34a837f1772281c1518cae89b73d4429a8f80881338642038e21081238a43bb87af0f220e246cf84db0a6e155c2da80bf1c4202243dc81ef1be61ad434a8bb9140e0a8c9428cae8b6b388404487b91be61ad434a8b2e8a6f388404487b90afa37cc35a86951a71136e71080890f7215ec6f986b50d2a34f2204c3892a3a367a203c3891e6a533c6cf438981121024a9a838907ca0fa479a8ded1c1a38042e78033073221cc3fc86972a0a03c46f943898a6e136c70a84092a6a37b43ef80891c320e242038e291a761d6470088f30bd20f8c1d187f71c1a23f46ac440781121f7c29b84092a6a37b426d8e150712386405287b903fe07bc8fc8e11080e38041f194ab0d6638346ac810b0d2603bc4fd44078bce18dc1388d4d0b9616d21c4ce190c6e09c46a685cb090e184471484b7098238447008389258621b447784068c2318dc13882291a761ddc70084b51c220e2434544db8a6e0294044857b03de07dc3da85010c2238a43a487371c32073426d46118a6e1f7c20495351bda02246a685cb078a38644178e1123f212ec70080330c224f82417c7df0a6e3864280840901121ee42bd8459105e132c1f186b31c1a1a4c2c28cde905f12243ef85370bce1024a9a8ded0c6e09c40448d4d0b9620bc1f18e010b6b00cc2da892b0d7a532a417c0890f7215ec3598e0d0d26161468e45378fbe14dc20447bd8302523a388d3df25ad14de41780892a6a27b429b8e610066172c2bf8581073221ac3ec93e1297e17cc73293191c5916c63bb86ec8a6f27b441780890b9608a438885b10b521af429b87bd1df63ca48ff47bd8b52172c01993e08e231c444f6882f0112172c3d787b50f7a1e443a4884511be344c53348df870618dc11485b510523e7c7c4886909464b0a422c63704e208a42e585891e0a3c5c3bb896124b51ef631b82290b961ef429b8ddd0c6e09c404285cb0ae200cc73885ed0bde17cc2f88a671b2212741cc892b106a21a4439886d0eea1dcc1b492090ff223bc46f82532a0a496442289128f7b18dc11485cb2a6a1ef43dc81ff03f61ed42be85810b82170c36686cf07c2007494f8ddd1ce217cc2f88dea9ce30e0c31b82290b96235c3ec92d69bbb3bec2c4838927e11c461388229105e02242e595352abe1c447388ddd1df60e2479488eb1d923a1a6eec089105e557c3888e710b9637742da86bd273e3e1424886c7106a3b3418281649ce302242f985f1273e21ea6f5ce3b0522301a2dac033070618dc13882290b6a20a492d87f510d253342b292c29bbb4e7c7cf47118c6e08a42e58711070634ec5338f79092e1afc95992c28e2318dc13882290b963bec2c487111e0927b64178f6313d91c461c487770d171afc92d46118c6e09c404280330b9615ec2b8857d0b0224ac30883990eea1dcc388886910e621b490487f911de376412994cd2a0a535c32983690aba158c063868b19fe4dfc9d349edaa6a02244f687371ce23bfc7c48d3b870612a43ac9247258527b60449535273e27b2308c6370452172c1c1839910d221b441488ef0c22194a4f6c5cb1e2e3a04019839904e218dc43688ef24b23ad2417c0890f6a52bc6ee84c30e92) (q (ReplayFast.packedGroup 6 0x3d847bc8f451f361a4c20284d719f514de34887b90c1e1acc1d2857f0b0214dc26b8535196a54ac79c46918afe15f434884d719991a463dc860f0d6615ec2be8f811eb21a4c2c28d328c2715fc2be84d70912343a2fac14500e23e241f58f412a963dd429a8587074a0fac7a083f10be916be08c8d5e80e3183c03884068a7f072404a93f489bb15fc2be80cb8d9a1212038c4e1028a032c03843a99982142c66240cb82fa05e46c34071828a161c30785af0d86173c01a839b10e61fbc40888690af615fc3da857d0b022a345458a8f15122a4449d83a90c2601c406581191eea1d3ca3540cb87520e1409f80cb0fa6082c0c683c709ba54546c344dd8ae2137426b8d49245e14fa038c57b15221604544857d151e2a2c2bf8a8d006a0e6c43987ef10221b7436684851f12362c08a946b00e24be409f86ff0862506c54b4613826615fc2be8557099604fc3668115090916be0a2857b0afe15f477f8cb10d8613846b8817b151a2a2c5478a9128d61bfc54b85551e091386123801088171b3c38341458352183c20386c30bce05144f680110b0e3bec08c82471ae200b40bc950b0fd6203409f92bb1b7206b478243b39e3a2c5a0d4c4c12a5105161d981a90b0e173c008804d0c1e101c12386c3006a04641cd887310d620443f787d92a1618646a989fb035a04fc1808144876706a44f68dcf0c1e0e2401885870b9e1b0c1cd88730fde0044018950b048e360a0d4c1a90b0e173c008860f080e1b0c01a839b10e61fbc12394cf2a16365a1d3c7cb26a106a62c385cf0022013430784070d8600d41cd887310d61fbc3ec86170d2a542c1238d668023183c2038e47002206a472b4011881639040088e390b9e1afc361860f1a060e6c434889f17f611a41d38e3d0a6a391a1d3c6c30b0e004471c860f1a06173c1cd8869070a01342be85812a6a38b411484091052394431785e3183906a63618587002238e43078d030b9e0e6c43688ef10e61fe44088869113e21d42058e4117f635042b883b30c2638f429a846508d216bc36283cf079202342028e3f07e639441d3813f0352138434887750ca1184e361840b1c8200443078e391a06173c1cd886910ea227c43987f9076621b4477886b0fb201341f383ed0c2238fc728862f0b72170c34986510c261dc4398870687672fec2be85811b4a06b41d985df0d2e38f431f8c1da9ee0f8234bc5351d221c5a1d9cda51ca20ffca9a95671c5900462058e410d860ecc721804d183a130472b8e470b9a1afc34b83f11b4a0f8c1f78e3d1ca218d400846978816390472381330b0e07bc0fb860f1c7e1a5c71e83eb1b4a07340d68d258f7215ec2c083e92a5e2c1260ec3b32a52390a205c6c30766390c30785391c72173c68185391c7215fc2be8391253a38cc2bd840b096e395c16986c11839102e29c8e390afe15f41c8929d1c6615ec29391f925da1cc472b86bd05a64c821d9c5870af615fc3da860f0a020ecc71c84070d86102c6ae817b15222a2c54684d728d6390425d87488767183c20383b31c8d2fee2bf857d0232045c7208f691c650ece3078d030b0e173c361839b10d21f54099804d0af615fc0f781f70afa2fec6668ccf0766155c0258051160235740e680c1017e01fa5fdc60f1a06161c2e786c3073621bc47b8873102204cc1c985010afe15f426b8e4107224a745fd8e3309a6045ca8e81330af607bc0fb8da5039a06b4582850b027d340e01a840697f715fc2be860f07224a748fc8e33080e53a472b440b8a021b0c099857b0afe07bc0fb87b50afa183c723840b1c7a0fac6d281cd035a2bfc5808b05160614242aa8d2b1616237e37f87488817161c6a081330afe07bc0fb8e470816395c2f288df1dde36940e68e41035a135c580440b8a021ed430786dd0e6e1d2420548df87d638f42bf857d0bca391c7778e4109ae14d466646c38b12183c361848717f63c5c25388df1dfd2fee24384af094a237c7c946c38d861624243858723f23bec72085cf006a12947ba824717f6360a361c589090e126424786c297f74bbc0bc873125c52ae625684a11f252a662438de894cf128424a8f7493f7362c4b0c02d2a15237e2bd857f0f6a1d2c2954589890e38ba2c3c5890b9e161c2e4953c8b13162443dc049240116265338487157227ec3078407005a15fc2c0858707062464439881110f64c6446f8d030b12179c25b8d911c8e05ec54c45898b0e0e0c5338487157227ec48c886f11ee21a43078589080d237e2bf85870706299c2438ab913f6246443587d910e62044307840712c200b42bd8d2511be04fc0bd8d9117f614ba46fcab913f6183c2038a670b0e0e0c243891910e620442c0857f10f64c6446f85e7005a04dc54c8e4691bf179c2438961005a051446f8e469a4b1164533860f080e04cc2684c1d9e9a4c8243dc5870706299c2438ab913f6246443788f710d2183c2038c1d0b1321ec0898587090e2584099857f0afa13441c8929d0b120b4cab092f8983b161c1c18a67090e2ae44fd891910e620443078407005a179c79281791533258446f813e94cf183c2038a671c5e34e42c34a679c5e183c2038ab913f6161c5338383157227ec48c886b0fb201342bd857f153214aa5fdc04d15331cc496b4a679b2205ec5454a0786ae1e522c3c57f0b02161a4f6c4b723f1258608c811712c2) (ReplayFast.packedGroup 6 0x54a96440988122382a5ec167058d51aea358b6105e22e02a51cb47290b2dd417e8a2aa9032164488547d8382030a452c03f114921f6418887d24d951de20c8065077d34f669e8994a6eb0c5c04e9374a8df0c5c1314caf971a17742f387b30e9651bc942948303d232bca3b830112ca0a8451082f5276e2892a3bc7b316624edca104caf985632bc51c82f3276e2d82a37d46f28eb51cc51182ff145151ce1808b46a8df17742f387b30e962e3aa35c2f505fe2d528bad1751329519e51482a912c951661aa82c6a84f2edc5a88301146d50866158a2305f62d02a0fc1f90211506e9708072a7e3149422b53e1968e2e3c17f8b74a7af08dc52a53d3a3362d5c17d8a2aa33730ac8cd8a38a78317cc94b519b85e62d828bac2a1166932be9fc899e96632cc4150898e914b07244524bdd8046030a599cb35053e2dd2597cb2f05420a7c4c94b2f96660aa44c649d7a2ea2cbc5ee826b04ea09dc1be85b90f5a1ecc2f385dd0f261d2c8cd903d21e20254130828913ae4dc465749d784ea09dc81e837d0d360a94153864f231a275c0818e3c97bb45d45ee8b2ea76f08dc1764bdd8f5a179c3c985e70f6617743a58bdd06fa0de45c08b45060228a25eec37d17ba2e0c5dd82ff16a52f762f385dd17b94e9e09d8ac2816703b44ca40af8166000c0575321805e4c829cec05b241d4c860399195a532242a486c90d0b25414610c80bf0211302608a814c97bb466c3bb9194965f45d499085e706fa1eb43c985bd0f761ee42ee91cd05ae0de45a28b2f183e09cc13382a705360cec1a8905121f226dc5ee8c0915ae025414482190516065c71e8201064604a4387539581aa0a329c9c0ed131d4dfe46788fb0d3d4c862ee9198a2eb179c8ba860f0f661d2c34a837d26424dc69b882ff05fa2ad29b8cc2b06062992990ccad18360c045414caf995e32b43738c1a96770a7459d51758bce4c843d6879306fa45d459782a518264d461a68c9497bb2efc1a68bdca1f743ec16b9512a2eb183c3d9874b06fa16f42dd87ad233a1ce41168c2b059a0b648ba908f024a0594162816b004e067c1928259266232b414b8bf8a6630a9414d8bdaa643183c3d985e70e961eb43c9837d26424cae5a38b7506862e425b9c2890d0d2d965b2834306562dca5b2cb65066e2e0a990d19d0e722e0461582fd14714c160f381f302112116017804f1cb221140394c498d3a2e3215bc6c1022e0ada597cb2f069a0d1c1a88add122e306a597cc4906960cfc5978917195d4bbe01992ed9dbe0e62967c4191b214b0e10c8108a547045c0a2529f803a098294ec09d04c14a5e2e793e09a9f173c6a752678a4a166292dc211252d4966153939c90c3084c4304bff8c862ffa495c5d3125522b62e688ac8adb12442b645b18ba216c291ec0330731399e0158e66a45f172ca7e52018aaa51ba8ffc431284d20fe337883ea3e71f0ca3a50f3841652027f8c7c5283d3ebe1099370902f0cdc40b4fa5894639426d2c5fb1b492a9e9828aa68eeb08543ba45f58aae17d22d7c4950b5d3e5e2e7932a9f1f0dc49334eb18be63ac27c5c03307353df61b694ee9ecf155ca3e4e718a2a519a38dc3510e3535761388e7082d705ac6ae4d118e5e3442777c5e51ddd3d8e19e94849ea312e4a5e4f4784124e52794c21d276d3c7e10593929e3b0e0c961491987062462487c21f121d2136114884c93db110c4f64f0b897e528a773c52526653b762be90f29d93079c0f9810e9d5f0d74748c363032e0c9a743c01b26053a062e7890a9cff17a495d4e71810a18dc1294e65894a0e6a728c5d507350f5e1eb80db0849390e01c81529c831cbca104e3f8bf617f43df4e3d8bba093a71dc09501220a42719c46d1c3938b666b89df086232da70ec1990a9937ce10e859c9bd700f403f4de380c60ef26eec1f103d2073223dc01f02d211ea6dfc64307c1369631d85d70b8d364630183be9acf1eec3d9857f02da13f46afc05f0401357611e82ec9a9b332c2888a969a8f351c6a4cd4901de03d48144d499f7a03c47ec4d47a29635067f880ed208934fe10c80d3040134f615382a916e934e62f982329a5f263c5a48431169d34961c6860b25113446a39816f096e13f267dc2090426083c4b1458b8e6251e22b6c5350b1615b4658c8c1114529fe2b985771a5d29666588a59182a04dc53f4a59827a04e452c4cb194222b5c09d8af0983b08341088a02954f2a9c5588aa70a0e34ba5fdd4cf0d7527ee33e85c693db0f4c49dc59b03ce07ac2a7880d8f5a20ca3bac2a1018e10d4a2192a88d8b082c3e893d68d87193c3e186a48d2f088c2cc4691812a098a309c7ad0f2117d60c683888a6f082c0da4389841606da0a2c6c1056901c62bd857d19ae2c0c2b18cdc8023161c0f781f70c1e0514038954b0a6e00446e98f75071204cc0e6860f07123e240d6857d0bea0f8ca938f408beb183c7ae951b1a4a3d02008c0712a9617d47bc858709ae183c20385f50022091c2bf8d8b02f62a322fac5870a6e01c430785f50912135c2bd857f03de07dc3488b01039a04cc26383890c26344429a85851b8a0f8c6e5469189ae15ec2bf857d199a155c66745f58a6e01c4aa5860f1b9e0e240be853703de07dc30780712a96373c1c48133039a06b4509453780e2552c2c385f507d61ee42bf85810c1e0fd41f886b30a6e))))) (q (q (q (ReplayFast.packedGroup 6 0x2d246978b4323fe56341e288c90aa2214c93d8b4c927b0aec49e493786fa0ca494281e903ce080c3e58b33134e1eb433587b3060228dc4b289370cea19e433b9303145a10c451891ff0b260f1446482f510a6289417582af2b6a0aec2a88a2724f628ca518c5010a1228c42c6c46f09f512c60cc928083bb19943c841b9a4ee5524599928506fa080c19481dd176e267c51c8ba317662b2433c856102722e64218858d2612232c1aa928d18562eec0dc80ed2afd07760ee8a3506022d3a0eec37d06524a140f395490962288c55d87cb06fa0ca494282031696158409c93012616233446581dd10264a340c19393037112c63e5954916661eb43358301146e25945178a0b0cf204f42b086e926024c2c51688cd031a47fc4548a33078a564c2585549ab3e28e4aa48bb2ab3f567cad48b9eab930efc42452b783160cd495b55c78f5a1bec3c8547f88b251faae2c47307a61522ae1c03f0299570631d8668a673191441751758f5a1e5219ecf63067a062c99c4b33a2ea56cc59955bf8bf618b28bad48322e927ee34089faa2eb56cc8ba4abd869e2af249ec93d0b8d56f629095bcab6756cc51555bd88de56e627d84f702da0efaad9d5b32b712d065a08b74ab770e441c684f6ab732dd417e8b46ab6f4aec08655b587221b642e355b3945656bcad8cb5705e62d1aad7d28511c708dc47155ad802a08baad5cb8b085e2e12ad4d59f2a9228baad3c42d278956963668748ab4711bc29853a7a74e288c517813d141556868f584fcab3f144c2878a34ab3b567414b830aab3b2f5414c89cc853b267c14e8b3cab372cd414e8994ab33005412255978cc61e02071c0e304010c2e4d482a317a90ac6158830a87130e242c6559388b215429a5c4fd269613da40ec09904c11e0622986ba836b1d540c68781103a06d2ac1c6eb1855269eac189a70cc6177435d558b8a5e562c2985583ab06114c4d3558b88da2122ac1d58b2b06269c4ca867b2b2556564b3829712dd564e4e682971351564609c81b8ab17560c4d3867b2b162dd414e8b34ab170a8c14c8bd496730a7459c5583ab0626e4ac189712b06269c313830113ca179cabc5583934e189cac59582ab0b04dc9ed5583ab0a0a644d3867b148a269c31395892b0a0a6433d8be724ee269c31395850cf6083414c8bc115a202a409b93db17da560cac7c30117d5563628a87cb0b2556164d386272b0a562e21686630d7556263319587889e1aea984cba316e215840c593090b1956165158b472b0a49dc55f5585934e189c33186bb089e2e2cac28b910602560c5c75585826e08343d9834f195a03b4180957f171e14043a755838dfa55e2ac0c44f278955fe09b834f1e3e158c46688cb10264a340c181dd0a6d4f6e1a78cac9e4f4f6c7934c3b987655fc56e4c3b826e04e461d557f82762c629d3d57f274e2aeaabfc13702722d2aabeca05176d4a3e14d82a713450e269478388aaf7016c21255798f661d2aabbc29b054e26ba4d2c29b054e26928bad1752aeb0a6c15389a8aae755cc15382a1167155ce4d5829b13355006a0089e490ab079c2a6430b90aa0c2a9a5c16909052cee105833926952cbe2a78549033a4b924ebc7cd0b25269e2f189d6933b269c597899d16762dfaab8cbd92adf2ccc5c6556d9452288414f8a36aad705b41225569aace2a4a541ca8305360a945214a8395060a5c5275567854a29f29bad375040155960289563a8360acaab0cc5d19220be46725557a42a05c2aaac0bd23d1553e28a8c92a6ff1f349bf8592aa93144428a8ba296830bf417b8b40aa8714c4236852eaa7b17e41da552f91c247dc69e550b82de0bb2a15c0f5132950a61be928504360d8274dc7ad06ae1e5a45dd4f5117534f62fc8e9a917734f45c641d7825a50aa0ddc8bb10b906e60dc81d703754bfe6df83fea3e704f49854caf8ac63c7c97f91f2995b158c78f928f0375205e3e28816956b0efc06e828c93af32bc55a89d7250a07a4a4187b30bce1774123874b05da26b660282a71359275e55a8caf13ae1ecc2f385dd0076091c3a58a55195a4dd4a1454bd99260a9467254298b7a16ec3d988e305da50a4a5e82e8a663324462e82f7152531ae15282a7139d2fe60cd870e956b32bc55a94830bba38f43d985e70e9631ac4d6823729fa27041808a0597f20a645024c6b854e0a6c6028237135e268c1808966980b3014635896905ea25aa635c2fb060226ca602c9c918560bcc4bd4ab58bba38f43d985e70e964f5c6564a7392fe259c09b89a2935b26b46158c0505f629924d6c9ad06020bd453949ad98d60bcc55a49a7935a0a94153829b134d32b69988cad13a54cc6152829b266132b6656829705fe2fe2656ca83060232b2998d33114860c045df54f5aa1653d2a3ec09328f954b602b84fe97b32f64152829b17a954ae3b886f2aa53334466f850b1525549e549850b19a154960d183269cb34a6403c482b8be639644158616aa27013c990550b854e0a944e6537583e64dd414654fd92f20a6452749c193820a645e454fb93c60a645f4542b86260b1aa14d42903f250aaa14c7bb0f721ecc100942905dd5196738946497b3324414b8be893a7306c14b8bc8935b2f644e98297135953d64f182a3192153ce23684c8a9df1f94039458b8b16347aa6ecad9184a14541d354d78f96084428a8592a997) (ReplayFast.packedGroup 6 0x16dc4bc49cb803a005411e91e900cd25163d984ff128a0e444fd49bba8da51e24dad5bb2b4126be540820515e9162e55394650b1526b618182ff14b5263e663829f17c1262e1058cac92fb175cadf49798b721a1a4b9c5d3264117163d687b30b8a1b6c23b802692db25b456e832f181d25b61a0832b15d5215e3dd87ad0f72215a4a3c6cf257924f60498091040124e63dd87b905120a2c9ba49358f761ee494f881d249524be02f83be925b19141304857a5d6091240dc20b27b51e0e2fd8605049d17d6ad682448563079c9ec4185856206e44d68bd929060612208c4cb09a61b343834025804a4dbc981438b9ce23382158c18508a60ac2185d0610e72418a158c185134e08bc95d807d0219008610c80bf00423b2408780d103260e3c1c583f8852f07a44c742858eae0cec7f84185935a06e44d38285052e061414c829b12f624b44bc9303056225a42fa92ab12c60d2c332830b12da062c8f9893d12e90ac60c2828503720a6414d8979134e24b4981897b135a0a5c4be82b112c610442fad58112ed0ac64be87c10cf225cc2bc836d0cd62a1448b896d065225a45e2875704a225ac38a82b088230a140dc8185053225ec3e0829b12f2269c4969303135a0a5c208894712d910462b1938f0f06215c13b881b167506164d6828503720a5c5288967054e293c0c29581149906164d389390372259c1538a4f26060a5c0c292ab147a28341a58665061629040c591f3127a2922185c7ad06aa1e4c1bf86cf03ce4b9a0c2ca53030a49dc5064185842a19e45238431019224e498187ad0cd60d440548f1f195a2324465888d251a103c2fa90f3078a292c0c2855108e628f409e8a48852f565414c82a314850a164d6929d052e0a14abe9581135a0a5c14281b906160a6420892771315104620889ad052e0a140dc830b0532282450187c5134e4a74abe8935260624bc4fa851126022324429938f1396251e5e18c04925f06e414c8a030cf2512c497478386a24e3c1bd8782925f06e41a889a70532280c60e893526063c7c4648853271e272c6978c2b13fe561413b9200861726b494e8411052e0a14abe89af2b0226b45fe81b917ee0c2c93b8ad2861719e45f78431041a02a4ac28c2a852f06e41858299052e2732185c30b0371104649781b9135a1044185492f837226b4208884103720a5c14c8301136d210642089af05462f6a420c299052e2752208d29d135a06e433587b325560a14abe867910823074615892f15a626bc5f78bf701520d2c09b94190af210c4942837d03d20d545e98369031606cc40a888d100a10440b0815f074a2fd45e8924523a213fa497c28503720a644f24841935a4a7414295812af90a161c0948305090c2637d86da850b2aec49781b9128e0a641808c050cf24aac0dc82990cd61ecc5e3928506fa07a419482eb05da26ec4c089b5055e08c4067825103160a144208308978f0d541be4abba53a26b455d4bc5978650a2497c92f128e520c0dc942905322a1418089809577520c55d81b8925f251ca4181a503720a6494e89ad134e2aec1808c0506fa24bc1b0930317871ecc15d8acda50a07a41754abb860227024a3c9ad128e0c045e34947928e4aac4d68abb06022b3255dd29d135a2aec1808bbd85f62ef255dd4830a2a1f2c0dc89a70f5a19ac3d98abb0cea19e433b8301250a0df44d18bc303ce07a419480a923fe0bac1d383c52b6a15445e24abb86022f224a3d483253a26b418082fb06fa4a1410d81e90372269c4e08bbd0f660bac4a38abb06c13a1e743822ea53f191412f529d8d1226b40dc8bd9290655d40dc519b86aa31f2697c47329152dee15389c4935b26b433d8a9316f626b4ab381b8977710bc54449ad935a19ec67289ad03720a945dd8c92928b251427f4bbba90650044d6cd2f135a19ec17d8c5c935b19ec4d689a72b7e2eea697c9a7037226b45bd82a50cf656fc17d8c4d177708dc1278ba980fa08ba5bdd483135b19ec0dc89ad29e92cce020921e935b19ec0dc95af1359250e5bd90188373269c0dc8b33128618ac33b86750f662eec3a54943934e06e4599862b0f662ea4697874f12861154294862b0cee19e45c587b30a465694adc4ba9934e56cc0dc8b33145619d433c86770b0618ac3d9874f0a52466c5d48b40a3371ecc0b5924502de3644ada84fe9efb144451549438cee19d44a14d2f934e56cc0dc8b3316922ea631586770cf219d4abc8ba917771be44a14ba986fa1ecc3a79285043607a40f39579070214a44a187b30dee1b341b084ff258a4a7c1df49439286171a5ccc78f0e192e06301947696e308542188592837306e45c74b49ab362dd259ec5c10b861a1a0dcd475070206e45c74b3396662e32564c6cf25cd06e60dc947495770aec9814a3386424a741914a31833e0982516c7ad03b906e6a4181b8931f07e40874945ab4613f214ec453021906e6ad981b928ea0a745c0493d8cca571a49bc34116e906e659995b3134e1ecc0dc8b3d176e25144cf8a391766031c33a86790cee4c0c10a8b9908624a141be81e904360ca4564919b17320db40b582eb055e56d415d8b71031657245d4816124b63df43cd8857061906e65c581b9126e288c0dc8937131e06e449b837d250a07a40f382031666269ca108b510cee19e433a83290f660bac15795b5127a14543e587ad0cd6)) (q (ReplayFast.packedGroup 6 0x165c66b44558aea15cc0778cd719b211544ef55fbabce3362765c0051e2a12f47c18487240a3eb42bc857307d6379476595f92bee10f2afcc69b1d6557de0788eb29d97224c44f8ecaa7f701441d75205800a0fa478a4ecb8aea15dc23284631b26045435e82c71d9511ae44b88e4800b15e42ba85770ae601149fd8de52bf23ea42e795f71b323acc34e8437112622543ea8875113e21ac1cc8003000a48141e58f311ea60e3402d8097004e049c0928f831d961b1c23555f9849a57dc6cc53fbabee366401985790ae63acc0788439112a093443593fb1f5157de01785790ae6063cafb8073009e395421c889510d63a041248fa8abef15e42b987e9112e10e20c7c0f51d65022e904808b04aa063c3e955f58d8e0ad2af9c635079d57c601580729d8f17cc02788691d8e47dca1d55ef8f9a1642af6c6f70dfa27eaaf5c3730e4a1efaae7c2a32b9d579603295e48c4b189430f85c6abd31c8c3a555e78cf2166c0f58428a3af475c12255e58c160efaaf1cb91168e1b9c5c755e18e5613f2a1bc319286d560e3729582abbf1b5436887beabbb1c9c3df86d509fd576e90785ff125e019491055d9912e21b2aebc44f0d71575636586c90f7d06de1038351015206daae9c5e70e1957163b295c4aba31d8c19355cf842657361a38366ab97084c151832d06cd57262eb862cab8f1c8438f85c6ab874c6c38f86f70e9548b6731922d1bbd56d633c86b8ab671f3410a84350b2502be32a93ad015d56ae37b874880f31c8c27e407780f2000403b55a9a2ca45ac24e9130ab4b18fc1f055a387762824ad0c6070f7d567e71f862cab372aa41f085b90c7e47d42005581a9425602554c3fd15520fe2acacedd0ec254343c85593a7d20a4c3428a08a38f124425491c6ab1b110ca2b5585985226e42198c208197134c06584caab0332541958c80aaff1704385557d8bb218b42e094c69ac7177c6b18668aacf2d0c21151e78d9a11f2635d125229a12ac83649f38b8218b24e7c9cf18d60aa41518ba0939f27cc4e74ca19942479c5a5832b16d5479e19f832d181932865bc91e7182927ce4f982a5132d31ae5bc8c6b19414cae9959351a6a2304c1a38c2ca6a30cfc9a855638b8224baa10d421225645ac257907296cb12ac8934b538b6e16fc3344b438782017c419433196ca2d0c1988b52aaab44ac8ab849920e5552631e8668aa7b1eb435a552d8f5a051c35a5513a3b2444aa85c7ad0d6d53e6312861f2511051e31086272511004600880888283051c0028140a9db014434a85cb2ac553ae94281eb244153962fd8fa6a90306b40d8906695e715842a98af29ccb00b473254798b9e48f256ac02d15a951de2e9923c96e719145b94983841a260a2c6c7270b1911ee393847a9f4b00bc7d254758ec24d9aa2ec72f2a1551263b4945ca8270d5ca245381a8264e02a36c05b2a594dbe9b789d6a8cb337c66c8557160d512e27f852e9e5f00cc7978398a53b4a7439d873d22dd50a62fd8686993f249498884a5091642b264ecc9f15e2155c64e542587364f6e2b392f7918221b2919d3db24664bdaa10d42120f212a48345421895a12ac898535981aa04229a2c7cd268a1a925b9c60516e531d6ad58b8c958f2b1c63a52bda57a4d6259dcb3b15254af643292bca83f023ca7c4ff7895212447fb54198952495a931c05324c5500608c849925f14f6e97b849b095e449a1c4c20b0711141e667850715214f663e694e4a7270a24496538f9fb2458c8658abb2251396620e928697df242c0178e588db31b645f75375a9da49b263acc7515e931b69858aed16ea0ce463651cf89d214a286ed0dd04e244726a4c26d239e439a4d7cd49135d4dbe3e69470a68f5094a4b4c7598ea0ce45be530ba6160d141978b66a6172afc1968ae2935f29344d74a4b825611fa282c505149633242838cd2a613085c1078a90a15742ac24b90988a6f06342ab8536a497323c9258c90871751941c58a90a60313f44dd52bd8f9e1a92919d23320dd4a7e9a186a2a53b458439c9164a49710bc64351f38f9a4d1a5b7c515191d2ba610b87d10b2649fc9ab4ac796de2ba41968ac6a3770f4c21251b98f9e1a848c7c86526b12dbe1a2832f16dd463605b955494634c1c51892e6a1e707a40fc810a9fe32c1428a8a129ce32e2c28a8a2a9a93293410782091431350629884710a5d306e2808c1a9a5f10c46434cad889e1002653d1d1109131de02982348f3b15943ce4c1d83d2166260dc9b51375260e10782051305303e22193c497fb46ec39c91b897f310d45494bf785f630025fac1252b852fbe098848293ab304c1808a7c92f72fbc4bd89d5060225ba4bdc2fd05fe25ea5f7cc2b136e0c0c4b44bdb925e13fa5e9d4810e7d2726029953c938700dc03f497d92fa53ac18182fb138525f64ea897b05ee2722289c6ab12f90e2ea32838b0a2633125e4c12709910cde19b8ae2978b4a140f482ec978735246a04bbb88a60fea59dcbbb1521067e0cf8bf895d7088406b844b021d2b7612382ec95a7463c34a918c92db035c212447792da306c63b833515ed0c263d687b308ee0c2255dc5d32a252a9e0308856949f11c427d4a4d842e082c1088a109497144c2868cc08a0b2a2c5468505152929262ab85611985291e2ad8ca6948739044dd4a4180460b1a504c6030775280e0f4941e92f3) (q (ReplayFast.packedGroup 6 0x52946e68f771e76383c7659625835a221cb0fc8c30ad134062bc85750aee15cc4428d011b860f2c1e880811b52513c22f842726ba33fc28f8cf69a03230444285750ae63b2c7a18c091c0d010eb0380050aea15cc7c6961f008637847cc9625098612d470f8f7f035a3404a52562580863784b0f96071f1a363c00285790aee15cc1d18d9501de10e444987d5113e530ca528f2d1efe33062748cc08087587cb038f8d1b1e00140219625110e1f6ca528f7f096a47d2b12c3eb1e9e0f4473e85790aea0f24317842d2c4715e42ba8691105e4d742138cb6ac43010c8fa561f9b1e121c00291f51f32011c2568e1eac0f0014b0f9607093e3e62b03d61f000a15e42b98e77116e225cb038436ac3f00142bc85750ae60fd41f4961f090e39dc45988b710ea227c44b88c1294a10dc34e8dad1d963d0c79d8569097a06b4703561f9b1e00142bc85732c3e127c6ea8f431d96220c44a843901de0e8c6c4561f9b1e00142bc85731cee22cc45b8875112e10e421b869d1b5a3b2c07783a31af1587644b88b6831f3e1c7bb8e77031e5292b0dc49f095a384ab0cc63f0b8d585e0778438ac2b225421b560d80663b2c4408398abb33734aec8dbd1aa21704b0656139cf221e421fc8971d0a15e42b9869d01e210fa1e8c5790aea023c31c83d0867715dc2b98c85174e0cec69856119e6a37fab07c2d911595836a6a8dd0ac1718d47c191fb0ca1048e7c181231a5158262bc85731f0610dc44a8882a49b15e42bb8573249a33e2a6cc5750ae6536273bc5770ae639dab03c69d1d59536624f85689b1f17a46c794d90bba3c22a6ccd8f29b20012b02c493095a3be47a88dfe97eb07245fa5603912a10dc34e8e84aa9b21dc73c8eeaa9b316ec78194d90bc63c3aa6cc5790ae61a4c65884371df2224c44c87d5118639e46948eeb095a127c6ff8f511df9363e00285c91b1e178ca6c80352a9a12a4afb839510d2580c44f94a4aa9b16ec2e48f991c2e33c4afb8893112a3e1c3ea886b1cf20e5479184971ea23ddaa6cc5e30b925534a6c83992c0710b4434886b0faa225473c8cf11efe3cb47c6960189d257fc1fb83d32bf533c62bc857319e153662bb857309461cdca6c839aabff15d42bb8cccabf715e42bb8cb4abf321bc1ca400390f21f5444288690796000c1cc55f78aee15cc2518737072a5366a7085169d9715e42ba8eca9b1f0014a6c85dd1b1d57666e68d9d1b7a3d446e84d8f8b92363c7ca84a9265a03d475354d9800a1724a6c85dd0076576424384af092e386ca5a8f7aabb315e42b9839510d6225421b869b1d4d566e2ba8cc29a5315d42b98d28aa9b125c99d54d98bba178c7d1533b87364ceca52c5750aee1afc231532d8af215cc21c95d9072948160788e84996315d42bb86bf092648146588462a40b15d42b987770926159a7c8c22100fd2bae2ba8577092e1afc575839c9a531ddc2b34b1389523c8a575d33b08c522762bb857302f6123c28c8465031f227c4594005800a22747d4400595d63c540c78d99007a001471385790aee15cc2ed94a51a52121c5898f911f5a05f428c88b7112e57e421b489d95d63c540c78d99007a001471385790ae62c4c7d686930b9610dc44d88e70c3a1cf42f48d291f21063e2bc8573031e00147138179113a1fbc75980f500ed47f6048809710653e0e2bc85750c6a0f220c7c18f087139e62bc857729b12bae0028e27006a15e42b98f831f2239e42e4839910d6225421b8aeb1f52175cafc8fac95d715cc2bc80051c4e00d47c18f911cf217241cc886b112a2baa7c1c0051c4e15dc2b984a510ce21bc45c817d0a3139e60028e271cf23e0c01a85790aea15cc7ce84ab072e21a4437886b0faa21d446188950ad2159c21b81ad0ee21a246f291fd1f521a4c7d683ed0cd23d4c31783c8a3fb15dc2b991fd1e6217fc274862d199e149466051fd8af215dc1d7926d00a239541258d989d97021c1e54e79806a12641cb933b08c934a62ba857323ea39e424384b51a52379273ccb131f5a15e42ba91f507d6121c25a8f531f0618d41e491fd08c934a67ce8f831a1706b42328d01996215a2604c1ad0ad111962ba857702321192589c5790aea15cc2f083f523ea37941f484871f3a3d4c0d680870ad20ee61e5812390ea22f2002cb131f5a001478a81231ea60ee444985790ae610e41fa95f71bc92c4e0028f1516263ea42ed81231ea6011c8fa85790aea18d41e488870fb60ee445e80470aee15cc24384bd1f3a3e0c2b48465034a3022678c693086d2c4e0028f1502463d4c1dc88930af215cc575c4370d3a3aca1dcc5790aea21d41e483cb0c6a021c7d683f51bc9048e76592050af215cc1dc83d3024632e222ac579029f15cc65c41239f5a3e740028f15008e10b42cb8e491f521a4c2bc9369265a053c091854d02ae1eb43598b1319e2159468543b9885a55342cb954d000a3c541f58ecb240a3eb402385790aea10b47248fa90d260ee46808f071cf2566a1dcd2051f5a001478a8e491f521a4caa683eb0aea15dc21683b9249a34a21dcd2051f5a001478a8e491f521a4c6f2804708aa3664afd83b915d601faafdc575085a57eaaa6cecb240a3eb47ce80051e2a15d42b9842d1a2a55347248fa90d261aec699554d808e3e442448f832a9a4bc2765c0051e2a12f4765948b098657f62ba8573085a) (ReplayFast.packedGroup 6 0x20cc27483b703e61d942a84aab955632f23b2c7650ed2171a678c51f0a4610b49e28b1399922a2c1818c888dd315dc2bc88b307a632d445983d31b1e00142bc8571085a1ba45898cf10a3e148c5308cf32b063432678c5790ae622cc1e98cb896271ba445983d30006363c0028f95162633042bc8523113633ca374c8b307a6000c6c780050af21ba47ca8b13113632ca589c003090e11b45898f7a998315e42b9889b19dd1ba66c7838f11660f642b9857907a633040218731000a15c46788d071a0233bc3748c329a031d84236815703e207d427f85ff0c5a28b43df4cf18ae60f4c2bc8ceb8dce30ca660c8b307a615e428f8cb3085a15c46c7873114c200142bc8aab8dca32fa530c59b0ec207b40ee959e916700142ba95ff1166224c6608ceb15561ba45304ceb885a4f142ba8cdb06063232660c51f2b352c4e0018005196252947d187db07d20fb44378f091bb617547c54a998dce31024f4c0d7085122ceaff88a18aea15cc2918cd691373e5425484ad1e1252b470d4899ab7e18b42ff8428912715d42b98cd6886f19e4adf418f9a0e1bac61940438bfa1c9c2e34003831e010c0018693000a15e42b984371126121c25a8f77294a585445048938086363c6f4443780061a4c0028d8f0af215cc21b889911862a646944043800a000c0218f03000a000c3bb86930b9a15e42b98437112a226c47688e7242d063e00280030d2615e42bb85731126063c6588f730e6e127c21b961d0a2d063e7c38f77091a063a449c00500061a4c2e685790ae6224c39b84371136239c30e4893912637447c380050006010c77e86930b9a1ddcb0583eb1e7d224e44980050006010c77e86931b1e15e42b988b31b0a0e8c2438f871a5222fc44a8cc1087922ce00280032c2e22644618f872c3634a2449c0050006010c77e8d8f0787011c25e91f480871a4c2e68cf12c1257dc44988950faa21ac73c923b072a4a9448584a9092e00a401995d91e860e5424b84a916263ddc04b838f072a12a4485923b1c2e3624093805b004d000e002804300063c3c1e1843f89523e621e1c5cd1e1e57dc7c6842d072a21a43ea889f1cf2529479696011efd000e1e18043087e000c78183ed1de200142bc8575116627a431785c307925814aa6888293d3010c21f83c30006001478188b309263be42568dff024e121c1f68ef11b1e15e42b9842d2c46397c1e8888310ee225473c8439086e3bac07286892c0a13a433486d508fe51d4a0493f49167010c1e1843f00060fb46c788b31e063bc42bc85750ae610b4b118e5f07a2221c44188c3112a159c21b8771252122ce1f68ef10af215d42b9862f0792580c441400387da00142e68d8f0af215d42b98003072a4cb4434886f10d603943ea889f1186225473c94a5086e1a244598f431e363cec2b4856709d206943b895492bfe502445bc041018522ce2bc8573000a1734001839510d6225421b868910de230c43488751b1e15d421683c907a218bcb1186691ce61dc42b340038b9a10b425484af092e3d0c70b8f77000639e47918f510b82170ca6a96231b1239cc485888107a1000e2bc857500050f0e021842d07f210fc02180050b9a15e42b983c3116e0e54434886b0faa225473c84370d3a3a2c2bc8573000a17341ca886b112a10dc34e8dad0af215cc2e6839510d6225421b869d265a03bc6b285cd072a21a444f94a51d2e350c45948b7800a010c21f83c30af215d42bb85731b6e3c0cb098eeb116e35bcb0b88931132227c46194a50ad23be40d684e91bfe12e4acd83d319d522de7818d450aea15cc4598ef9294a228c4608569035a5842459c05b0aea15c42bb857309d2535479585c107a6107c6938485025600647c843c391663c0c2498ef9095a37fc0938db7090e15e42bb8573085a481421c88930faa39e477584e91ea211fc2e083d329aa27a467c82210216017c1e148b38b9a15e42b984a9095e375470b8033073221a443587d5112a39e468084391e4600e402d9254887f010c00288b7116610fc6ab8efd1cdf12a47c34d578b9a57dc24f8f02916717341f68d572bee3c0c24f80411165355e2e685790aea3bf479f8f870952566c1ca935d10d221d41e583d10102117c73748b7808600142e685790aea15cc2438d5707da134c01f88b31dfa3cfc7c38395265a21a443780e510ea230c1e585690102069406148b38b9a15e42b995f71cee3bc478188b3116e21d444b88c107a210e4a6c8e5f01ca069490f4d57890e10fe02180050b9a10fc77e8dd1265a33060788e9c887f010c00285cd2bee39dc6db843f116d010e6c780050aea15ccb03804307ea0fa46608dd11f0e3cfc765888711061f6c46188952c2e36141d184870ad252940d68f73097a384a660cd8f000a33042438d57112621d4b148ecb1baa12b4b135629890e3d0c25694ad1c0d355e6c78cc1090e0e8c0028d01095a589cb0b8d56ac4f52b46ce4d019baa585c6c44cc19b1e00142168d0107463304a5288a11146225444296272c2e3b2c6bc56278af215ccb148d5099830e8c2bc85770ae6589c6e68d51198236f473c8879112e58a621c80f51b59589e1d185772c4e3b2c79d8d792c2e224c3ea94c319823c6ab13c3a3110e220c46188952c2e36241d185750ae615a40d68d57a95a355ab0bc5790ae6585a680c5750ae6130c25a8d011146)))) (q (q (ReplayFast.packedGroup 6 0x173c2038035073221a453f838314ae02347a2953507ce39d46eb8229010a1f4a046ca571ec2004c7828ceb0112173c2038035073221ac3ec886923ee29fc02683831a9615c43788011044e523c11987d32642185c0b98177018e021c04682a110451bc6439881100263c146758407006a29fc689857b0afe3e7c37888c7027e3b140bd93871f12134429446f199d6101c52b88730fde004c78280350de204dc03a46f19f3e2a6443788f719d6101c04480131e0a173c2bd857f0de23a94398852f1f113436a9a83e707ca39d46eb82711f3533ce7cf8a992c1d33ae0098f05049a362c0178cf319d60e5a679c0131e0a33cc2ea8f9f0af615fc24391f91ef2122c7c48d058e8e149a679c24d1b1633c6017890b19d721cc3f7824d1b1617749cd8e1914ae5422634c5dd2735235e8fc8f788faf050c68c807480270fc41f183ef1bae3d147cd8387010e18d400980890fae00ac41347d7809238ac61f8f2511ae3e7caa59507098e3de47c48e1914fe1f5c1248e4691af30fc79285d11532092472382270bf231a446b8a7f10ee3864724953f1f123de4660c4d724d9209e1268d8a80270fbc7cd83e31e8a18d41f88dd7010e0e1c307804d0b96101c53f80310026362caa38f25104e3e7c54c8c69192f091c7234c69844e498a413d5471e4a183c2038a7f2a9652cc0088f791f121f5e113805309ae4dd2009c3f11bae183c203803114fe0fbc7cd85cb009a0f8c7a28635010e0e1c2bf857d0b02295c6348f250b0e089c1dd83bd0fae004c2e0801f105a209c2428dc11ef20b7436382c51d8931a61f88dd70c1e101c01883ef1f363a8407694ec987f15fc2c088a0986303d47504b2f81e23a82590c4a3095e125c7c48e192abe3de2555d3e512152a9678283e91f35295e2bf8581009e014452b4a9b89ae530a53fc119022e29fa54cc6c10d7e29fe76293871ef129863e28f2692bf07a494249578e4613da49dc7010df2171a44dc3750d061efa0edd3030d71000e2bc8003085a076c9e28c8703b6226c49d8523000615e44d68cbc927710b40ed93c5000615e42bb8c9715360bf461848a18bfe0eea44dc42d0b2e076a406c1a110191ba676d8ecf095637e2210c765071e153a0edc00308a9001637484288007076c449842103b6000c2b9842d07a600142368cc48b3b0f4c9ff442183b629821eec7650b8e0f742a7438d83d64a120edc42d03b6165c28f80030aea27b466141db93da57fa001c1db085a0e340018731090e14b42cb43918d961b3470e400383b61cc424380030e120e34001842d0aea15cc2bb8d270ec2121c1e98b2f0d9a00120d1c1a30eda0c8a0edc391071a15dc2b98aa5071a0e4453f85730aee000c61f81db084234c20edc7710aee0e442b9838d000629fc61f813b03b62c842ba8d27090e167438686cb26f5167600185770ae610b42f285df0bb24934696859d1e1e387ca868f7f09223e622cec69b0d263a9a0edc5770ae630fc2bb85730dba1e8c0f081db0f3e1084698834f0f3910862bb857312be15d469385710ec257b4af582f318d10e464f695ff071b15d4216839103d60e3421088930b3a148c66d442191360e36210839103e64d840fe857100065754243838d0bce1c121c6c421085a0f4c21183b7071a0e440fe85710006575439187bf0ed2255c1fb85df0b8d10861c881f903e6000c36e87a303c2076c3cf85730f661eb421084fd1142148c548937b26c22c14671879d069e309a450c7b3072207e421084ff09fa27b4aa14391914210b44ac88a107222a64274841d12752a6621691ba8f3b15949fb879c92af17942e3489b8aea226a450c3910aea228466d889b951e0c0461245518d020edc2144391872257f21c7c38f0bbe58621c8c42d12b21544001842d07221b343d995bb13f515462f3800287231ecc4ab84fb083a1542001c42d0006165c1c8480d833a009a1c8c5790ae60e4465c43d987b215221c8c89b0006363c216880d0722298423c89fb15320edc3b285c707ba4ffa54cc9fb084610a41ee81f92bc2171a530c5770ae6333a406c89b07a610b4002889a8aa307c40fc880d0aa125661e9883292af13e427b81f90f6610a244dc893000610b42cb4003913615d42b9800319ad22ce21184250f661ba60fc84fe8007000c374842d031e226c4ab88b3090e473a4abc0030dd224ee2168004831f108c21287ad27e500162a4854b0f5a4ff2001c5790ae6226c00288b3031e226c45986e90006363c00287610a92153c0fa84870aee15cc2bc8cf908f213ac3b089570ae233043c88da50f7d22ce44d86e90af215dc2b98a61116624ec67c8cef26e6341a49dc93b1166298444d86e91b1e15cc4ac85211531256621689591a4233cc3b089fb08f2152254cc42d1b1e1ba44598aab1166226caa186e91d05298644d80050aea15cc49d8a611a2a148454c8d3494c3226c49d80050af215cc5308cef0a4233ac6824a61885a363c374893b14c22aae211838d19e52986374893b0f5a4d9444d8573198924ee2bb8573199e226e44d95ff0dd210b449d95fb113700142918cf1085a363c00186e90a3e298444d8d0d0af22aaa686c8331a0307ac2cd489b800a363c00186e90a3e148c678889b2b7e144c34481851d1e3ab42e8960b0eee3a7a530c5710b36226c0f58a611a0210dc4194d018af215d465b4cf38846) (ReplayFast.packedGroup 6 0x5de10b817688931124af353ff8e3e56aa1efc67d07bd382e0018e0a9d27000c7494ef780063bda6bfc0031afd3d960018f649ebf000c7af4e6d800639b26e4c0031b913dae0018f6a9e6f000c79b4f5780063d5a7b7c0031edd3d6e0018f5aa62f006c98b41b58aba06d249ac645126932be2e095bc995b0d4465748f98cca32b2328c5d30ca106460c888f8a7fb4454248910ca7ef035c4194591a88616429f9d5d106b54f96292859699e7084c67953e38ec21e523c3c95f05cd1e163c3879b0f094f0e15c8326a75313a49f4539d94ca193c53453758e861efa91fd433020648fc02b805518e54c4635695d4a40b338c582855d19ad327e01a8c9ea34f41c461890729feb1c843064c9f9fea0e6a492d311124a327c902448d894612348d35373893e127424491aaa627156c2b285611a6d05ce0b99312a6cb40e48c581ad21094d8e1058209040e2742996c17902fa3f62994c42b08ad4ade2b092b6a02f18ac3a54add8e4a2b72128c0a904a2405a428c2cd10a14c9e39282eca32b1f142c75191805e46528c1d183092e464298fc7ab0f294c0e15193bea5bf37bc9068dbaa57f10d415386a48a6f04dc29b52b38b9e3e5c2f892b2a553061435a49fd842a27f21d3c0a9074d4a7e10a92dea4ff03544444b718f8a573c93f8b70891f123c8d34cf38cda33ca948c489212924263e7829f0d4d216642c936291a71c943a648518baa1b0408e88511212234a931c72505d149663a88c2aa4ab065c18f48278e4a209a926c5d31215485e2e982710ca6491c4855195a32a01d2909c7ab0e9931de2fc8c76a40b42cc24c91c0993f140464f51cf87e60442827c5291cba13fa338c66d23e516f678f88170ce1006e2de801b045d3fee8278ffb01da45aa8e6c1f103d2073a8dfd1bf235a125c8e4508781c2484a7cfd4cf03a53e6e841908b0a6a421a7c8c7251599187e2db85c10c3e1bc27c4c6d508f93deeaa78a7c91bf1d8446f84829ef350346c882929ee71efc2a28f728a2b309c28a8a5a9ee7577c2414f618ac6082c9b54f458e961d3c37f85289e4f181c39194d29e4b1514268493d8c7618f43df40e3927a038a78dc5df1e0b1b343864edfa5a6171c32082909d9f30ec50d813d14c93b1631d864110793aae2dc950e949f1c8c5274ea78f661d3a1efc0db07bd3a9637b86fd0b8d3a861ea883297a30bcc5e84ad3a3b22b4a74fd09b093e426269cc3950be63b7a129c26b04fe18dc69c800b04a53a7613f82529d2f4e7c3a84e8f85264884745c9a72b8139d63208e749d0700d41cc4e778b9e17cc9764d778f661ae2183c3071aee095273ac45f04be026414943df87be20ca739c03509564ca2723d1d1248938ae8a9914b0946449270cc0d5052515060c68540911f1904348450d8cca4c8a207c7130a1a0584219866d0192103c44784e49a934c9c0a04923865240644918d488e231c447404839907237626f4d171206209c48744dd78be63aaa6d0c1812a29363e02794da855720dc42382aa9b17104caf247df8fbe54526c2c5c10b7618b2410c7e11041355e3ea8dee911308dc149465784de195c44492be994f329c92245418416155caf793c30a81352e2548f8a9a8b15fc9d44d4390f60ffa686c48702a25082679c2a908664af2608c817185511d635f8119182106760ce84750a9533c690a815299d7092c2898292992f177c117436b86d6057c40f4c318942127c83c4b2f8f8e06342ae8da0964319e422286b8954b1e34a964a99886a4a7c9544a7f8e4a1d3a52bc2a10cde1f34ad9843528e127f63e695b3086a49624f5c6d91091047608e95f4926718ac35d49318c4618a42e348e9aaae0802055d3e30155236e1fc95a50801235e2e985cf0baa4732463c5bf0b7218b2413c62b0e9d1ef639282ea8de34c0c35a468b88264e722b8c0ed01590f1e01180170299083e1b881ed03ea0dbc79a951f06b505de107821312ed05cea408fff035e407a046c395263e22b2009c1731b1602340448013085a1ee40ff81ef1d421ae434e824705264a145ec8b8c82e70234203802d14ae01a453f8089009a004c21687b903fe07bc2be85811d421ae4088869d01ea27ac498893300e627f43f287ef0fa621cc47483c71d0248bc5528f44811b3a840ff8013085a05cc0f7810f1bae03c40468f0502ee3e240fd87b50492093417692851b16295c99085d51f3e1d1c4be417382e6533c7cd4177904e0234782801314ae05dc70c8c310ae105de0468f0502ee17547cf868b04923de4723848b0f7915c6017886702f64a6a0bbc08d19e23c120b9c5dd02e64aec6eb417380260234326842d014a1002046c013085a1ee40ff857b03de16040b983eb07d2043c04641739e8a05cc7cd8c3f1e4a004c202842d0f72160475086b70d3632ea0b9c3f5187e3c94009840503de07fc009842d021e375c2c08b2f13b1023635b949c80273d840468ceb080e004c78284871642126446b8f9e811b3d840098f0519d602242e78407006a0e6443788f7011a362c0b98dd7080e0224a8e8cf282e7004c7828ceb0112173c2038035073221a443987f910da23bc0b98f45010e325c0098f0519d6101c01a8a7f0706089c3e988db00a63c920b9d20900263c146758407006a02242e7953507ce0f946868e751bae3e6c6ae950518a60a84750408d9ec2004c7828ceb0112)) (q (ReplayFast.packedGroup 6 0x23fc46885930a162a822c3c57d0b0233b433687cd0f721a7c35292bf0b0e0a6c4f782311c322fc2370c2170af615f43708f19162d1b862bd857d0ac6157468a4615842e533c6e2857b0c2a2c5c0d681511c1118562be8a49042e2bfa308c66d085e1f349a6928b257d14e610b857b0afa30e461b855715b5085e3d7857b03de07dc2be85812bfe073405f82172a0614e43088615187230dc61789bd0aaa10c461e94e71e71185610b95030c223d5416c8a008c2307dc0f795ff039a030430885c98b7208ba10bc1f703de57fc0e6951d03ee07bcaff81cd018215fc2be8b5916d62ae40fb81ef2bfe073405f80a5042e1ee43d7857d0b02548c95d87910bba1d6c2e4853519da27bc68d82150f8a200c35a8d168b9307dc0f795ff039a4aec2ee8089009a17243d795230f2239fc55c8387140202fc10b8f851f023bec3bb86352476257461e89f710d621c44128e990fb21b84153861496d72ae41e281f703de57fc0e687af0af615f468a85352a062dac7c2952309b61e443bb8d2096d715fc2be943908f92ae60fb81ef2bfe0734a8e8539940214e455c4803819219b43278802940307dc0f795ff039a5474aff8b6b1c2228040fb81ef039a02fc3d7857b0afa16047148b7d1c1214d468a8ced13de10c470683f31c421e44aa94b7dabfe38a450081f703de073405f87af0af60fb41f38e210f2238343bb875b1a412dae0fb81ef2bfe0734060857f0afa2d6623e8b378b7608ba500c1f703de57fc0e680c10afe15f459b8e1123ce38a422dca0108b52cde2038493091212447148e152a0e380229cd5ff140212b424a84ab1f0a14e478b4a019c52124c2548e110a72380222dc49f1c290af62548efa842f0af422d857b042e0d645a78b7d05fa28d210bc2171402156415e857b17692ace17e8ab294030af42bd857d17590af610b85530afa2e2210bc2170afa330a10bca01174a15ec22d8b9f065207fc0f781f70b020d645a58b9316f21f441788b59042e073405280bf132e10c4064949f1f5e2e84a198b36842f116c194835916f22d2c2bd8b9f0fa20d5c5b5821705e22d643dc87af03f61ed417582af057a49ec3c888530cca216c5d08367053e4fbc59b4a018aaa16ca22dc57d2c0a116c5008bb1174a15545ce4bb18abe154c5d84a0183ee07bc0e881cf01825814698845b140231042af855303de15f4621833f06fe32a2620c1f703de07440e780c12c0a34c422d8a011882155461e833f06fe3292620c57d1a360d3461b4a019f423b6476b83f107ce0fcc7688ed51dca124429a95591b264f4475b445b9a6207dc0f781d10af615f4b03845b14023b5c1f883e71da2580c76a445b8af615fc2be8ba7175a116c5cf4a01ac0a581c500857b069a31042ac8c38988315ec2be8c40ac0f34c4b0281ef03ee073c7d081d10af63b647ac961307e20f9c1f98efb09b61df469084a9273e3e12698d60503de07dc0e78fa1292615ec3ad8d311db2584cb048b9f2c0e3482b09c57b0afa2eb469b834d188158262bd855919c534c6b0281f729261d6c2bd8d311989581e1a68c389a631d6c500857b0afa16042ac8e2c940315ec2bf857d1a6234dc22d8d208eb716043ad85530aaa33d421889f68eb715f42c08a0108621d6a500c9ef0abe2802b02c1ef03ee073c3d7939f0f2955162be85812a8a33b2b01c53509223452b00c29f257957fe9cd85dd1a2557f67a085351ee957ee10b9582a7031bfc97d4edf83324e041d08edeabef197433185c6abeb197c33394d49a3b10c42198d1c8ef30dbcaef46f3806a0e5a183c6c10ba21de431b86f312064824089830688eb0b640bc847488cf046424c8466aa3f547c0b484f8a88b02a4a2255ed8fe25332af3c7230e99573e10380a926d9571e85791d32131570e10a80f6ab7b1f3435355bba51a06da5ccc5df173156ae2ec870cab43175c334559b81720f6c1fc4d5f80c6357aac1c2a5257955de054955f85462182aabc219017e553e9dc81ccaa9b02843258260aa7f037c013552d868a4d3aa64c4bf2991547e27b8e410e4e0b126aec001001a050a155c26905563572a87c6010bfe019c013550daaf21ad2a84cca72bca5172a7cc51f0b3207a4a1f54ed808e049c25e815290fb21f463b461d8c02176491595d50c92171a30dc61d0b3e186a6bec02d1af9539630195a09dbf06649c083d301820fe200dc01b1dbd3a9600d8ea48c3f006c30f541580365052552c01b154924c600d89309277006c49d4421803610821eec01b07b91d9600d87648087006c02146f180361bc2406c01b1019076e00d81daa52b006c94a53b980364ee20a3c01b028d536e00d94f8a9b3006cae154d58036571a9a9c01b26a5530e00d95ec8c4b006c312518d803646320cfc01b033d4eee00d93ba9397006c4e549fb803627ea6d2c01b1b49521e00d94868327006c0c9527d803649f2969c01b25a5090600d8240a7bb006c9ee531b80364c6a493c01b124d4ad600d92b4a543006c95041d580360752944c01b251147a600d91e8a3d7006c8f5470f80361c3a013c01b004d171e00d85c6940b55dc50254818eee19526b4c7591ad216c2a38c7ad0d714ade10592b6891b127c24649098cde2422a21c033072d2cbe1a48b2e92731764a724935927224d2657c71f195d4f0e0cd93c2949f148452754338cf622226a5c5d51a95) (q (ReplayFast.packedGroup 6 0x45400884da822b042c68981a9072615ec2bf87b50462045426dc74b0a5e134a266c1a9090e045c1658142822b1ed40fd82ed0216101c04485cf0352121c1cd8873102204540d684db099a54746d844db8f6a07ec176869e822b04fc08a8117023213748f18ec0899b042c20380890b9e06a4243811705964be208fc10b080e042c0d487b50266133426d8587023e1d2a2c3c133099a136c9c3802d021602240d484870af615fc29789bb1d86045c16581431a9e203c77f89072a963e4c36088ac89b7042c0d4857b0afe1ed40a285871df613043a789bb1ee91336034813308b2051408580110462093a0a2c10b035215ec2bf87b50e9614bc266410b835207fc2bd81ef03ee15f42c085b3028a1304261824d1542136c1fa83e907de073408588090fee05e455681dd293a3ce46e5853511611fde40481f70b6606a40a284c303de136c1fa81cd07de0fa4550824d187e35d46bd8d530fee3602404c5b30352051426184db07de0fa45508e09105a38323fbc1ad2a35136e12685b30352051426184db0fee20246cb47f7954216cc0d481450982130c12684db14ce1afc4fb857b0afe14bc3988487109e16c448387f7157205e4704953507d60f8c6f68d9f11fa383255ccaa10d7e16cc2bd81a9028a15fc126852f0e62121c6bd953507d635846b48d5294cf299c71449f789b609342d981a9028a130c26089f710121ddc0bc8e28901305e471044db8b6606a40a284c10f5e1e4455081ef098612d42bd81f70afa160455681cd017e0fc41f58a9710121ddc26d8e2d1ed92a862d981a9028a130c12684b509821ebc7088d8302f22a8455c8791152d2ae62d981a9028a130c25a8e11049a360c0bc81ef03fe07dc1fa83ef039a373c0858f59035a03bc4b14aa18b6606a40a284c3096a38441268d8302f213047c281ef0af607dc2be87710eee2ab47268f80909f16cc0d4814509821ebc32687910afa14d466e482d8a6a05140f783f507de07fc2bd857d0b02043c7164809828a0fac1f885b30352130461f857b0afa16047998f711eaa14d42028e2d19fe02fc2b1951a828b31a41268144845748ec4348113022e08aa0a2c14503522a8426893870b6615ec2bf8ab9101238a46fa86c1059a3d34a0c4809a70e202416c82cb1d9920269c381a9090e15ec2bf857d1012045408b84851ad63b3435e81790baa48ec6a4886f034a23dca958aac9013213c41681a9090e202443481432476299e0bc8d9a909f06a42438d6b1d9a05e415e482d822606a4243882d04571b0411592a2905b06a42438d9b02f236d4379422b8baa48ec15e886f05f6545a0a2c1a9154213449c38a67070a121c2be85811c023c5c75d82d90456045c3608ac5028a35c402881791dd2050c1828809101e1f4c483808112423c44ad28ef3010e023c6dc888f1cc1051608b82d914ce092c71c85f900a60b7c0a2884f105a08d2562c24d15732ae401a802f1ab12ae6700802d1ae12a8655085b294cf16cc5338aa18e8e2b142d94a67987e3bb40d484871e66175463484d11c0a4e1c91d82d91d7a21a443781170d82044c47b955d0579047616f811c8b6707ec0f785b3250a1ed412482ed142f18ac52a45b3849207fc3dc829303de4a143da81fb05da093452a874d142e26742d94a1783fe07bca8e81088b6715ec2c084570b65285605f899c829b00e40a64a018f2201c20eec7af03b927de6cd87771b2d27c66718539152d27be2c289e092bb54e41f048b1835a285a412cd2b19b5200e320878f0cd101c62bd857d240a01c42ab855516151d6e2bd857f0eb610147a08f3d0b0a135c667475b8af615f42c08cb9196e1614afe46e188ae100234fc5e70d9e18561628019045d16cea4e8e948a73142c66a42bda47600d46da42179b0e05e470a41a9835214e42be857b042e07bc9428c9d05fa06a410b8a1483530af42bd857f0352125424485b30c2a34142f294ad1c2918560d48495080d16ce45881a9857a47e410b81a91df612ac0a88e108b0f0224008845b9d8e3a020d4c2bd23f217940d494ad1c2106a615e91f90352299a15ec5870f5e15fc2be85810f22116cad283e9004611fc2d982bd1f0a124478b42bd89260af22d9c7af0b0e1e4422d83e50b020fb41e2864d0cca07fc2bd81ef0afa16cc68a8b9d19da345c308810f13dd16ce10b87af0b0e1e44332845b078a16041f683e50b6607fc2bd81ef0aae33bc5cf869f1a3a185234fc1ff0af607bc6e580a90c2b043c4f845b38c9a07fc2bd81ef0b022c5c5868b191586184408789868b0f085c2c386e12a6d161e2bd857d2626161c2a985591659161e2be857b26262c9c2af8b2288b7085c2bd857d0b0e116c2d98615262615843328d328c2b15f458145b38aa615642ad8b2d0cca2ca222dc5870af615f422d855b0ac2335a22dc58708b6085c2bd85b3085e2c122d9c57b0afa16045888553161d116e34f85b31f421854256845a8c2b38a47b884ab0c291a7e24984911ee218561f78f168b673e147ac84a907de3bea2c3c64d042e1ebc2bd81ef0afa160437095370f2a199419486150b0e2c5c5868b19158610bc33695fb250a32722c3c7af042e1b84a9b879506521994326857b0afe15f42c085b30aae082c5ce8d0f19da551468b87cd0cda560c64e835519060da40c58587081a496c55045878f9a15f42bf8d0f0b0e) (ReplayFast.packedGroup 6 0x161e2c3829b105537b680a827721a9024e04980c29af742fc13490148d071a0c6bd4de79f9e09a47db4dd381e203b47f14dcf8bc61a326e5c6b5134e061474386f72af1371613b80ed1fcd36e66a986689b6b06040bc90b09b633f040be8fe49b3f05e48444d9b846200243df82e5127a171a0ffc1ff02f240026cbc9a72575364e16a8c129b0f14849f44cdb83e607ac0e747b58f561d2a120cd87068e0d1458e40bb81aa0dd405d819728261ed4120805d23d6336a6c3cca506a22bc26c1c4a502f6399464f8873001a1fbc6be4061812a01849fa4d8182f6219c94c80769af71ecc4d381850c765704752874a9aeb3a3c14987ad030a1a0c75287949ae3016caf28f789ad71fdc2704d598f5a24e43ca4845a63a29f23d7c5d70c8235622c3c82b054e2112030c0950b0e070c03087ae9ad305c41004d61922e22ea695c66114961e246954d599ab219a26afccc7054a32226acc375051218043168d53a9aa15f26a4c5f11a6134fe13f804f005e01cc3f287ef23ee21cc119859f121534d645885c69a63173c976482b809e17cc01785cf105534be2e792ee905720ac30b82992835347659e8da499271aac68e49d593aa324a413c62b2592209c2bf82449a5715fc2e34d218e9e1d442ef94d49a3b18842eb86c10b8d345e09280269a271ddc3be911e937b0154abd49878bca12ec7824981930e26044b4813d12c5260609c813b1301261e4ba89bd026e261a687c219032e07325ded5310586059c5c24a3d98562ef451e47e38fc6265228ac5151855341604f82009a0720342a64cf18c4257da676c7650a91336e0948170970b4c9c17685fd0c591f8e3f18b848f631ec42a748dd8a4213fc3d587b30f6e1adc4ad47e388622e2a3f0c7e111b907763f181dd151132a620289d8993b1c8cadc4c8b990e10cc6484c83a5020f82639c7bf0589310e32383e08caf18dc32b4c41938a10c462b4c3f9a5e273261ec9e7197e10c46714c398eca153a61bd1d126ba3da2617c3db0a95307e6148c21085e309a60bc5630aaa2c0a2b8c02b0ae12fc69a38f1e976318ac99143219d220c825c9c2190f692df631590172af21c8438f95f729310fee979864107f50f6623683d896d70c448e8411d859a047202ec06100ba08025acc031035a48da595c4c11c5d2ca60de8200964b00e426e4b1996322c9485684a921292c96248849321352c6685590b8962f1d8c1aa8794961f19e42228833084e207256dc09d04012b16392874a957308049dc84dc955b175c95a954893e712fc78d46c98e0a1de436486cb0d5e13323bcc9f30e0900460088778954300446af461d80221872546c01129c9299e008923e949700449884a1580224dd2071c01101c524f6008893c940300447b948e9802223a24fbc01119e1196600886589137004444d498d8022292a4b5c0112bb9256e008959e922b0044aef48b180225752427c0112b4520b600891d690230044af54809802234fa3fbc0111c7d1f5e0088f8e8f7f00449d147b98022514a3dac01128c51ebe008927c82570044095475b80224f72360c011274916ce008926e8b0f00446394581802224522bfc01125d515f600892a08af700449154507802248e2281c01124f11386008921c89bb004490d44db80224852266c0110f7d08060088200880f53543a642b5802206f490d421780221e2432f92eb0b8d07fe80a82471f6d07eeaa6935c83ef169c1e641ef8e76495a0eec2fb18ed06a672584052a3221e20a2c5070a061444546413f9916142c53e411f8d820b7c951920b2c1d045608c87d6821720bc2dc92ba8113177c401407181da2632009c015280500460088012809b25ac178896e8023042c6898071021602240d48487080e05f40088145270e01347c982171d860b6408b86c12c1e240c08982b505be1382026c57b02161ed4008874b12b50046038801105e60bdc08a857b0afe14bc0d4857b03de15f437f9285182e30642aa8c1e802306a408a84c102160224038840702f2121c2f380111f2e0eac6b8401182160044044804d0afe160443491f718ee08d402584e7077a35d208ac10b00e21ed43a781fb002208c4176811505e60c0462f411598561ed40fd810b002208c41768bf700e3047c08581a90af615fc3da811500e235c409f84c12a0104fe085857b0afe1ed43a789bb1b0d01c60858d13080e01c40d681f703de02940e68a1280e301c4085857b0afe1ed409f95472a9652cc3a789bb1ba63c841f883eb0eb63d7209fc071022a54746dc40718216101c08a80890f6a1d2c03885ad1e2d01c608587b50e96101c04481a9090e15ec2be813f03ba01c40d281ff0b9a1ce416c86f50aba158c69a41ff8f5e379c1fa8a0080e3077408587b50e961ee40ff81ef099a379c12383f107ea01c435992851d6a0a4c50a44cd8216136a0eec13f0352042c3da874b080e344c04484870af607bc0fb857d014a06b40e681dd00e2173439c82d9164a2cac2aa86f480e301c47b841dd83ee042c68981ef014a07343d7857b0afa0fbc3c88aac80e315ec2c08b0500e20774780413f89ba241c40789030faa042c20381a9090e15fc2be85871bce06b4018813f099a04647668f691f09161eaa38f33048e0fc41f58e571ee2392c7aa44dd82161ed43a584db880e16b404441158216340c08581a9072615ec2bf87b51a26)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x93c11e823f06de487c45b8ed700460fcc95d85bb05ca0d8416392fb12be301a172c36f250a07a418a84cd05ca0c9a76bced1116e533c04b8e7f07ed3b560088ed11d864aec2db9277116e0074122824e9da3520c7614ecf97820a6c61445ab8b5608bc00a80192a820efa2d5c5b70b7616ac1df4ecd802a00749e6822e9d8f08640e64ec380222f62760c2e5049d2f2e99882f305fa2f2a75ed4c505893aee9e1802693a7041407e820084d7274c152826a9d6f196c330878d1d6b1cb426643158f560c54175432186ba0aec1904a4389d228223dfc5011485099e939951e8023099c3df8011071a4d023dfc26726461efc13381ff0cca0d7274cc4ab16313a5658c84af25f93a460f581f32a411efe1338011240608ec9a081f30cf60dd474895d126461efc98d4e919d224c8c1334e918022099c9a081eb03e607fca9083629d1f18f472bc7670b8d26de4db8ce89c9b351439585c698c330b454b82f318c126de6168301152d004600882670cf600ec1239415261e26ce00f924e92d326dc4b482f71365149e2e182628a1b395c298401184ce143433d86b90d6a3cd42f183812b5e0dd41f78445250a53ac0f481eb0476579400d8011149625ac2688b7d0a4e24946648c5905f62a2a286c2670a1a099c0ff8e4d0cf60dd4a4c85e30c825354266831906b939369eb824e9c730bd46704e29842225ba422c5950a3e2112279c52d0b2a13cc1004d97922a1342133c2671c7238a493b82671c7238a4a7a8e3901aa20f46cb92c29c7300ec123828f134e08ba714c26703fe3934127823b1c524a140f381eb0522269cabc92d31c72399696283609c5306147144e4d84ce07fc1b1824f047638e441e94f49c73061433f8db59d4a55e22c3c76b0b8d099e13395af2906161c6e982f312f901de07680769af736d47e3817d1ff11a0e9668fb102fa3ef2133d4f503fe03541338e390d060d5c9618d7b25751a0e71c80d504ce0dd40ff835b04b61a0c116824f047608dc1448d5314a91a0e71c8683045e179c7264e57abd214a2726c1ff06b60c643c84e3981aa38e4133c03b048e099c1174e3981aa07fc716d05106c523a609592e48d0707fc4748e210d0638a61c682909c43178ca7b8dcf06aa117a185c30b04d34184134900c9c1b400c134905e86170c2c39c8269202137d625784ad235937b625284a7094246ca474c8e90d0620f445d48e98bc64f24127823b046e23a452a4de7951a0efa396c72d0e52171a6e9c971054e2a4a6e2c6470999364e37b83629af716e43484c938f921f2c66f4c4d989a317417b8c90989b0a9417d8c4c98770c4436d4bbf9cea0a3a5ddc6410b8d2dee64782a519bd25f65bd8c5c928717c46974171804605c2474c3750c820a246dc4845840214b447481710256134218bc317013a117a420c13f054a54a209fc13f191d161e61482a71371113661d8ecf151509ce3c684cc84cf269c149423993ce278490089de83ff099c0ff82391286553443d827306fa2eecace426b85362efa133c2670bc608bc01d81ff047209ac358837d021a5672133c1ff0bc608bc00b944f007608e443d82671c5a379c71485871af609cc344837d2b3a0394086844d1c1a38e2139c1ff04d70df45ec426783fe178c1178017289e00ec79a823904ce09cc7d98ffd05aa05e452d41ff847209f413581ff108217741268249045e4e6c6e9940d1bda0054014920f009e393469e88310fda25840398dc5200121060ff9323108200ec123822f06fa3992420c239049e08dc360837d11751b069388df5054a4cc20ffc5e3045e005c0ff8249192621040ff4275888a0efa0ffc2390bc608bc00b803b049e08ec13a86c106fa1a2411b823100523cd4135887b108a4cfc7168e291bce57942e78e2112fa559439880ed03fe4b8a422c2390bc608bc00b803b049e08ec13a86c10cf60df411b83750c82117c2e38767099a53544be42758d060df42f1822f0076093c11b823b06ea22ec7628db9108909ae11c827504e609ac1bc8e570bba4e6c1be8d93201d395e1358e5706fa372c9a84e579cae093c1be803b045e39964d38e191175395e1bc823706fa37d66098d75989a0bcc53e426b8bc608bc00b826b049235d4649d2032442190422f81f3192535d6135884184920df445d80d51d8a35d2360c67b107a0354982845f0d82006a135c26b06fa19949a8426b86fa1a0c2f1822f0076093c11b823b06ea22ec9a88ec51aa6211211cd2bb299e54742dc85dd134e08e44178e571cca3a3c6fa837d10821ce48ce826b21e93a3e133827521f643e2732d49906fa267272bd2bb04721774953959717b108e695d89a70bba533c35a82392576269c71d80411ac2030a11cd2bb134e38ec2ee80411c3208dc11c80271cae565c95d85b9134e20f4348819b254e03541ba85dd2a3a533c4228e65020a080409487b5064539965698e619852324417e8a929caf4aec2dc89a7107a1a44953951d299e371c9a84db186a22a1a5e5c29b1795367e6d881811b3d39368c38277206d38fe3879487014538e6af28e209c5b40d413490ec9c5340f413490f09c4340dc13490ee9c2b1eec35a4e11a3d6378a706c02f0b9e5592704c181152535066a0944a908b5584152884492fb25f415188449c0b53543a54e0181522bb26fad0f104d646626e9cfe704ee3eda415cdd32071) (ReplayFast.packedGroup 6 0x1eb43594a83a232153c539d205182e2c2c2ab8cdc83a307440e9803927712036406854a8f6307d43d840ab806602aca214a518046027c50b47058bbe1c12502c56315fd20264048a04948b35dc0ed85df0e95285e2d98d68938f463487949c192d657842e349b18e561832393d1eb136a578439395f6931b14c4297846f09fd023e89a914b21964384047914093130dc410049238aa62c9a3c3c74b29661d3a23ac02d08e9023e31c808f080a3ae4725476f80ce2032323c6470edd1e0690783bb002a14848fa472f9246004486e901888bb491452a42a5847e0a921a6d4cf02190c2e19f834b069a2bea152c65b0cc24a2475a429d86161174152829c86170a74081824d17f50a7614e93c906151b8698e82f70606317a185c30b0539189e2e785cb225d17ae0088fcc861709343c0429b8bd617cc2f883bf218d0a660088de883ff2a045b78caa83db4fc422b85230dc106161068988802307fc0088249030a0a340f592850c4d06160c2801104920a642eb81ed0536267494281e9170a0c2a0ffc1ff03da061414c8e2111751b861f2859512022632313c2990c4d0c8631f883285cf25f41b0429980220924008818505ce4a140f482990f0e0bb43698cf0853300441738321250a07ac9a0862b0531114e39682ea86430b9c2299285002206140f592210c0207a42eb86410b8e0044910860105ce0e041b789c1030a1aac35881ed0c5656bc675832112d614bc4dd8bc31809114e0c2944f030a004400b85d7045d0c861ba86ab0d62175caed80e12816114cac942e7802218ac4d881850d5607fc1248bbf2442480c18881f905ce295213bd54d07f1027604e946e830b0614397838110f600441908249281a07b413b86e0935712d471740d986ea0a4c147865901b250da0c2c011135606124d1c25b06221cb41774185830a0c840088249052607ac942872f84ee189e0f688ba864309dc0f6899d06420a6c94281e900220924993830b86160bcc4d143219daa09de008824d04ed0a8e25782bc84ef271c93589c704ee004412494ea84ef09dc4e380110c56061429782a30e5e4fba151ca17002109de19080110c4e0a8c9cd8276947f22c46cb42a383da29f41518970938f00441268011049218ac4d88381138e14bca2e8298947b13bc4be84cd154a0d8214cc1ed180a0a643b6ca3d0eda0c045e849c780220c84313939b04ee271a3b6c76d14a1271e0f68971053229124d8c1ed2b39269e126810c8d07175c4b342778d0609dc6bd41eda90607b23b3c5d90f16256a2c3c3270ece161a420cded2171200e71e92ba86430044152c627257507b6008824d03d909ae3208803080d07b64d8801104d6175c19081ff021a280c0f6842d138e035476281090cd2080c110878d088e1fdc4ad801b1b7219ac42080110bae256c3268249264e55a4008860f26620a949bf8c5105e63062420d569134e32bc42049a796f614446af44738bae57245a9878d12b509ae008824d134e2704135801103fe04342238451138e03549618629049238649ca87b30f5a4b4c1ad82590622364c3a686db0a5212d423992fe940b03440c949c786422f62360c7b30e9909ae008824d00220c844d8824928ba09ac19086c08ed71d9c3b5893093834f2c00849b1934e00444d5c6292575269e0c28321297a55a45ec8e19046e31324d2c5ff2bc125f61b884cd0a07140c72b44539d1e3512190c321017e07fc77a8453002218ac0c286b68e931d9c1934321853a09340084025a9aa1d22008c321004a004401d903f2a1a4aa2135ca83179609aa4b3c93d0cd11826304874b0e4a09122fac0b52529004676880112aea17d23b6c2f5147d17d600894fa8b931db4a924321a7920092172c31510210a9e2ef8eab0cd109a6333865f0e59066e0cd820102520c9a05bc0b71d75009615380251b960a9c012801103fe09a435a89a71d0e19d43d695790d9e08bc1278015002e215c1308f91064109a61538025255105c600e8170847349149f44025854e172432680250d1200440ff83290cc619944b3842d07e61ab41f783e5089e4a141278f35045e080c0f3821b002e00a41b0944f26ba0b9411c85f5053217ac5228bc115a204dc13449678cc6076c35c85c1030a2df42fa86cf1f21172600880252b3907f662d8e39184d02f67608c72804b0a9c14e80bf054e1e04153829d054e199415381fd002251440ff8361043e114cacb80b7017a1ae4088802501a6009a0fec1ff1dea0a9a0f6c1ed03fa042222ec4532b2e56da12ec25d04be005c2e4430b934a26aa153cec324ee00447688ec303fe0c2c1aa897d13460a6c1808a051f222b1422e9530853753f4153829b12cd268e94789c092ff391c91a495f90f61002134ce0d1a6209a2185ced112be3b0c0ff836112fa0c2c127887b12fe4a1453f8f91158a079c18882bb0bce1c3417289fb27e210024bfced100222814761838112fe257c768897d10f60c2c200497f885a25fc4e3497d80223b444be8ecf05e6374a4bfc2a7053625fc4d886e713450c2e4af8e8b0bc63cd46e786692a9220440088a051d560c2c53989c793820c04a7e49ab938e0a645e7497f854e0a6c4bf89b1195a26aa539c2a7053629ca2fac24f0bc617d276acecf1daa33941808a929dab0a6cac78a4492bf3b0c93b8ec31daa07fc0088ed12a3a2b140c2804128fa)) (q (ReplayFast.packedGroup 6 0xb9e355852f0cc2175c27782e692fb351c7bd897091bb175c95d46b78c8225f473a43a78c42200c35b86af17a238f4021829d00222374298852f28ba29541b7837d250a49dc194939b03d23a5451e896b074e171a1eccc4d20ed0e9e26a848700220f6461f8971152a2a4454783a7142528f61b78a3c989b416c1388ffe987f30fc3ea8869072e3f4c0bc9068987f30fc0bc8fcb24da3f5261fd05324da41aa46ec0112052458c8948fd9219600cc2e9804f12164e6c61f88728d6f200c71e8043053a3134298852f28ba08bc52a8015250a1adc91281e91d0e364446e4c4d9a8e31340088994989b351c9c74c3f8fde3db403a4c19861631323b7c1f103e61dba303cc3f191d017ea2e8607078247f400a805f1bf9258e92383988edb258c60c876d1501306618082fd19552ac63b1835a934b074c4bbd39f0f31258e6158c190606298a3b6c2ff15611b860a481bd1542009a328c20712ed094610a820b12c507fe92386508087010c315824e808709444dd945d049e18842eb86ab0d6226ec280829d164e00440ff836f250a49dc330939b03d207ac7b68043064226920ffc6e103fd0946127862b04a226eca2e8a5484a3093c3158b270a02093c31589bb29d649dc1be945d1c7a0a74008939b1eda200c3b68c05053a489c4d283ff06aa55340088a1304a229e24d2c01114263dcc05489708dc31b8453682f9152913ee37d87030b8d0ea62278596808726942e3804309f505160a283a89d43176ca56405f8782228402f8ea096872d0c4504f6d9eda3dea7c7c0a9203d3e16af286069f03131c1ff4f7d899a1fdc3434f7ba65a41c26f1c7f70b8d1cb639682ec8c0f51741dd8de30c0e0bb27bac6851ee925f6396897c9ef31c8c1e04275853a532c13a4f7581c20a527b9c97114262a445449447152d3dc639682e89edb06040be8fbe9ebb197c2e34d198c8a19242bd46f59526193c54b46ef8c9e338a2d1c6f50b461bba0a0cd1902813d6600895cc9e7b1c8479e4f558e8215f445895aa9e9b0a744dc4f418cde47ca79ec71f2bed3ce606a881c9e6704a416341ff9ef607fa795c9fb0845248e989855f12453296652856315e1123e8e9848f09424a42247d1d3091e571a792d09721521244857435fa9160d7a420c8411bd93c8678888da9d57170c7554f1b992a323c2aa8c8c9e33333c66a855519992de6a50958118592b0e2a9855f19b921f626b887c82bf057c6324671885e19c2120c241174a2de41a48ac29af71e2475a41cb83e2072a675c69322d131462db9324825304a46754b1998a22c642568d7a9e2f1edc3a54f1183323b1a782c5df127a1e243344f01a0d212448374989a0ea45bc1699106825b04b4094898905850d7e70e835e9dff1e3c1be4efb9516308c09b8afe9deb492c60f82fd167537162f38750967b2cf445846438c8637121d4c3a915153a5674a8ef3806a00cc7ff4eed826e41ca774c93b2af12e7e79594d30d024fda2dac3030b6927069ff92d30049265e5cf89968d531aa44e04ee595de525c5674edf8f424e2275ac3731d693b668c590470356429276bd04d035642ba115c4af04553b5699f92d9210d0fee2df85b907f51df60088b8c815f1df40d880ae9da315842af8b0a9d9f41b425691529743016c9674b9f973e10d45d04ec5a5e60ffa761d25f1f553b0624891c09d773c045824eb9ab523ae489484a922bd3ae6251849f225530c661891a7094e45aa755c5bb0cd13a7e4fd84289d334b4c1494e95a04200c48344e8b8afe171a738c44727ed37f6396935289bf173c26f839a839707a40e540619bfa018272bc62b2a19085e3338216823f0b6408f422b85a608aa729c3452aed11d624d8474860f111476f42d185a20c1a46fc75d11bd1b1600886c4957b0044872430b86162af26fac4a71be934763558d1c8de712ac37941a78066069a361c0110d8530be0088e52855b004415643d98ed20f620d0c1a1185d293e219934c82d305a45274a41862216ec2dc8a4104c515fe118857e8f3b08143ce408d8baa0232555c02f1555237e3d588de9c9b18dc90b408b8452022a41cc271107106e600881b89c8f0afc1914841893a21026f6ce471bda3a7a723d1ad235e12b484b4e399e263da2420c4a310813886895904301e2467a1fdc5c307f538360c594349bd347a41754dd390d20e6a6cbca7d026e2bb26c9c04523b535ee24a8e992355245617e8a9491bb11bc46e44fb922a13ea6b4c5012601357ea5882f105fa29b26a2cc5b15220bdc6474d2b8cea19dc6da4d0f9d4a1d32675c12d040132be73193ad24a5317e56c8c5f16110aae13f82aa995b24546764c8388da152a62fc2f515bd30466748b09182231fa628d2fd1d2a4c3458c4c4d95b2304c1a48c2c982f1c8c3a746618cc24c6c9448d4497b318ac5ec8c4d182e2e0a626ce1518992f6635c8bd90d753136a4a861f2a1a16047524c1784620024330865b1a5638125ecc67729b12e0e9e4824e854b08c400482a4959739342664abd95962af45c14bd1945651cc5c74025a9aa00943c484cc979f320c2e34a0b941628a25c9c36317260d722fac16d0be92f2e5c38f7d17152f0e45894c6970b1eb43cb4a0b94760d245054acb86860d045654b7ba70a0d9a5b7d3f306c52c9e7388b8e8aff00242bf4afb9a1e0d72323c4cd140224547928646954b) (q (ReplayFast.packedGroup 6 0x40ec0d6919298df1a746754b2f8b6e16ec75e4af38f1a3f92523caf3148d180e3018e5895cb32445838cd9165e339a19cc51f0db107ee0fd85c8865f00449e9432d865e0ce4572832d15dd0ce619c834518dd30e64808b53187123a627688e8a007004414e956c9ffb00445e842358be608d27fcd26518861e427fbd41b0c313fce3a3957c95a72b4ca89485185be21424f5c9eb24892cde00c8b369e0b308c7828b86914f229c9184b778d0e15f25b4cce315d23252560c79115621e62197cb7715820cbc5b44fef8b6e55fa57acb0515d22bb2523ca4715e93fb63db84fe9fd74f3c1f049379e0a24dc55f4f758dfe1e62782c33f06962bb26abc02f25360e6a362c5570d89302e518868c95c30f6c1ff4a09a702522214acd57123104be9f482951eea282204fc12f013d25763d58f048a8f2b84605409f813e151c4ae4e29a9060d6a3b4d48b25b2098c3b4854895030d8c1ad87630f2105de0bb8e2893a305dc540820d13a11946102865084df44648b59169220a09bc8714a8182ee38a454045938f8a164a7e7ceab1b192ce68928fcf2295266e59c899a84cf39041334bb78172052a4cfcbb7133d3f9e2e783949fcb197c5654e8f837226741ba84cc976f00449fc8bb69c5308547144c739d1e31ca7f1d0d120a60b4c8604fd9895212448ae4fd58cbe13ea7e8cfd301de408267dccfb14213f3e252906c99f315cc2bb857919f13f367f9904b01da454a7accea529aa226a71fc03f02a50b3e16791169bf715fc12242cfa0e20b3c8814ad795ae30aa61fd157092e45aa56dcdfb247912362468c3e856b07d415a4a2580222b6a420c5011081123e3a38a2485a31404247426f84de0b42132c64b04c9371e3e38f588c8b0d546e3428b8c8a0a2a422c525108913ce2798e5c977b1b3c5de40bb816a02ea698c07d1c7d2c8e103936c8f0317fc3c04a45948a1aea364c5d90d910ad60f382b484f7004413d4385870a4aca210c5df0841248e0178d3087670ecc4918b22977323dc2d14b3fa6ba1d84a04845e9343004459f89a105422ee27e5d1752b813f1e1498bbf03e64b9a7bccb531d56006a570c34b26160ccc570414b829605240134ed98c7e56825a8cf791db12cc60088b3116a128c63208a3127193ef6983864114610946108825085170a2c40e4fb9a5a60a426abcd5710d137ee0198dfa97fb2ff439d873d23792f765ee8fec9f6f3edc83c82d5223d3ede16b82d920cd2b5e56b8303141d340609482c0995b340421240a3832a028a3d8c5c10f6232b2678ccf118513ece2bf959896032c14580850b142530c661891a722ca12b48af4ecf9d9e45327d8c0db13f620ca7d7c1d703993de67bc93649f43455c839849b22d53e4e8a9914d092645227c4c927051a07cc3a4498f931e32226b6c5cf1ad93a3e1b882c09a8f2d249ea4ab5956a537a5e4c4c91792121255ad33f15690376ac980dd01c20ef255acd472bca16dc55a476f8ede1532500c0f501e23ee2370c1c30dc120ae4158a0085df3a3c17782bb064d3dee2eb8c510c593de60d781b1200d3dce3c4895a97932f242694141828201d2799d317051939d673a907297ef296c5fb8c2a9d8347442684e759f8a03b48054e0189a6132409392ca9bfb449c8988493225536c634e89e296cb555424a8b649b23123caaa9155092244a2555c00b155535d611d82891aa52dee5bd8cca9abf30a460982a91371302e6058c13065e2b62638d3e9246a537a60acc1518e20cd45784d47a67e579449395630519320602293d08627122489342ef83e20c4c1774337a936320419b8b0a99030d3c19a8c80995732ac26640db81b654fa031c0630b1933c64dc8435184d32ae2bf868699474a243ca46d7a84629d436b9460863b080418e8f3298cf1d847c44c4f93ce339c2198cbe989b079c2cc448da38e313218dc31b091931368d48493236930fe8e591b1092e470a601d183232d2f767fb8feb09263fba18dd37317ba12a418d4bdda6e63b048d74b7b8aaa330a246d1bf091a46cc24591c4965b06642a54b23965a15645914b6187ca4ca25a4c7ab0f662b2a3dbc7ab0f661edc565412d825a0b124b1c43519890c6e24991a484cb028418d82648ca7258c329408f811e0bcc1808b60947b2d2451e82ff05e2319a5a4ca3d189e0bd46514b41960a10c457e4adb842a5112486c7cb121a1f2c39f4a3d9856305417c8c02947328e416c82cd20f528e684882cb22ed289626294c69447431463b9120905720ac07880f51f6d287e0088b489403407c88980ef1fa1026604c8ada92d300645ee466192d219845084969868a36c223ac7390b9a11d2026c04d12d1010e127862b008607fa0a3c1470f2127562758a0080870e04021824e935b1c847bc4993a962357c6ba496b8f16285248ace01139923764198f2b01be0f02310c62112c91ade3e38b7a8cc30d1c50f4621a94e264a277cb4114550f66417954d07fd010e3158042874f00441ec42e78a4228fca0b41ff93aa26b448a8c2a811f289451c82f51445017e0ff839c8087093c021829d074e1ac435585d70c420b9c52a93e112f6517435b80110a5e351c02f83ed011d0b9e1d386b100860a7446e82e7132a28ac5c78d4705f614bca2e8b5685cf010c1d388dd250a07a42eb837d273649dc1b786210d561ac414e801112fa14bc173896b19e1) (ReplayFast.packedGroup 6 0x2edc5894a67970a02e4a678c6916fe298453386bb007e0b0c5c281bd038616cc12381c910f64e7c3ad814b1a2e50b492a8a55266255e4569828f194226741ca4b7fa73e2e140e48c6910f600fc5bf8751296a0c6c48b8b1296ff2e1405c939f299e07243cc81c3037a2dfc9cd85bb10f6298401f93b102962e7c02e8f3306fe2de450f911696ff2dfc5c2c96925952dfe2808c69273e1d4499980b9007e2e145bf4b9f8392298401f92551e260c7c9e88bc90dc239025c2d1eb13752dfe05c81c3039206f4280939b0b7231a4a67887b273e298401f820107164ec40a580db1376359ca7983e107ee1ad422b431396fe0c4c8944b7f892212748aa46578ba6195a5a4c5d32321248e0178922968b4ebc5c2857c95e745cc166918494c34e7c1b9836f27963c5c52a4a33898638ba4bbc1af1ce524962ef8de31ee51eee4d989c30a62475402b8055043a2ca2355c5d716a6249431646838f761ecc35586828e93099c24046d98db212ac252915e8db341c424e907285a743fc83482d322611b5e97886d90e910c7e0cb86d7063d037606e945692d7108c1458424924b1d1434140998c82026413140259d4e009246bc12905c6341401345098416158c2848a60915f144498a92b6885f19b421795fa899f24942678cc88c2f05c404c458d90f62c3a272cb4909ed11ae2c689ba8877366c1754379a4760b645dc886e86b317fc151c5d91f4d094e16c82a281b31e3c15340ad88d610ea041c03923e101de45781e501061392003c87b22f201dc81994cf2796460446b917f015a3f84123910b21a6004434a85f31cee185c47088e5241247dc477800704a6494c13e8358815b21ec8bc80772066533c8c093cb12ee45fa03bc87b22f20de40198077049a177463482491fc208bc83e90d3002e442c00881b901da2b546c087e922fa1fd40569505010e43ac8bd864b04c23dc406c8e19180901de43d9179006645fc5198fe112d63a0483e887302f21fbc03b910a946745fc43d917900664f24123910b2302434c34a8e7692d721ec8bc8f3512d646021bcc37d22ee28cc885801103720de45a282d520fa31a479a917f23021a545bf949529324fbca354a33a21645dc0088379168a0b5483e8c691e6a4e6c8bf91810b721a545bf953d1b9628cc19849d381de23f4a3d95f092ef00bc4b5c9232215194e2e9865292471a542e580111246169c3294687802231221acd17b2a9a43aa14ac05b0a422e7c03f428d8b96185c9bb9250841f0a745c641f5a2ce3f6c14a91368383011416141a78dee1bc20cacfaf03a504be7f785e71a69038e0979086816b25dc43d80b481831a446fe40b5816a083c3cc81a72a3a074a05ac1a726d24ccc2ca80b5039a06640ca81f506b2083c1ff8dbf1ff225ac0ff40b586b2069c9b493330b2a070414680b5018202e44c981ff23d2038a05ac9d323da02d48f48992862f1e446a1875f0eba24c2146c20f1c61038e1b98725276e05ac071420f987e069c9b493330b2a533c0e683170bc6083c7488c431e0e0d644bb8d1d0b82170c5798687051a09246da81fe95e7170c2e08db915e628fc2964d1d987e069c9b493330b2a533c0e68317041e3a449e48f070f1a25dc2f18d1d0afe3d7268ec28d049e34746b54dfd813a0732621c3ef26d130fe0d3936907e6074a4bbc44326d1069e9b4897707ca069a474c8e90401069e9b4897707c611444bb81a726d22754941835725b127562219532834f069c4ea8edd255640dc4bb93330372310c1ba933f052230fc266809b0f221d0c7f54c439e0e267261fd33f0522026c62149d5a06e275478592f10eba1e424eac1b9024e4aac81b897726661d84aca87910a4613ac4ea94c91c2a3a3a0d3d39f034d15be97b839a834f40dc09985830ee21e643c881c90ec21d7497881a7072b37f47ec8c3e834f06940d3856f118621bc4788395207244c4897875921bd40e678e8d4b22e10e5681890210baa0e5281bc97726663b9c262903706b207fa0d3c1a5225645a487181a7288140de9b483e50f31350e3da87908beb17d48f0497792ee3cd46a1456da1fa444488691150ada44624bbd36903920fcc4bb4cc38a6a330a81ad26708ad40660d88abea02f0d8493b835c9bc717643c4865b0d5622c46f15015a4e6522ca18500fa81a576a0f6c1ed2b9130c68af929d18622c6a645cc8b139940360628c549efb1c949f74ef58e963cf43594527853a3bd2161c4b929690ad607e82b513a50b0616082c30046149a687c2e90d9e171a484c6431ef90a7e14f918f1211219614f890910ca4d5a622d5f50cbe343a557cc4505fa2aba23bc4770a51402e0dc8db88ef317643bc4901920240269ae8360a00f1abc2bd8bc29a8f175c6a995c890ab11b4a7c85990f562152587c249049a010a030c28700c124b64968d5b161e2bcc13990070c82513c40e801d1a8e10aa803c0dd210d24b634294f712592c3e3208b0f0d191b263a386c8856f0b4c15b4ff1971a265421a8b8a9fcb32cc21989da9f7b0edc27e4141805a0502679cb07130a2bf46798aec9daf331c6448cb319e6276a422c59500ba2112067ccb9019e2f9a563cff11611171603992e11b7511de06a8e190b8a3a62196c477158e19c4196480994064c1410c880925853af660c8fbd18d9396626183fe8c9319241304ceb99d6402476b4ceba112)))) (q (q (ReplayFast.packedGroup 6 0x426c03790bd063e3f240b190bb0bba013c2e9932120f203b495d901082c7013c2e98e810be621a48c8871123ee0bec6e040b3a0f2248c12490ba815f4a24270406fa0f206e4a67901100de0c7c00880af1c4a092405990630c82373c6a385fd04e642440e99019217102ce82c90791f924044076800f1a7e426a037d0bb063e3f2483c8011001e426c037901101da173c198406f801e426c18f8fc92176173c83c8e8110e621ac42587d907e6429c34e80f5055a186c1818bee801f003c1f790bd07c6428431a838701660fc48088087049a3f2401590b91c4e388c0ee909f00a2058c12485a520b241e400880ed245a398c20687f10fe647dc43a87d30fce31dcaf9871700de0b7c170853d02fe20820eec0b3049a3f2400783f1202200ac1f190a107de42f42ed80af0bfe18b4124905920f2013c00880ed245a398c20187f30f021f9c859818100dd058e00783ef217a0f8c8508635070e02cc1f89011010e09347e4802b2172389c71180510492416483c82270bf200440768caf1cc61a6434787f123ee21d43e9882918ee57cc38b81630e320b7c29d853d0fc1003e00790b3214e02cc1268fc903ba42f40c082e283bb09347e4831d041d003e85380b3049a3f242ed8e2503ba1d14132909f0f02003c1f5841d07d2404432c90bd01de09243b5905920f2503434d94ff0751003e00780b3015e176c85381dd0e8a099484f85ff1c4a0ff483c893d2015003e85381dd21420d9482c80b30bb61d14132909f0f02109c20185ff07ea588485e90b9090e12d42908635215a2d0c29a955113f619f444588870d7a20ec3ed8469001e20bc83c906300223a721b2c24901650996059824d1f92176c028826521420d94202901107ea588485e90b9096a42b4aa8888310ee392c1bb4265816609347e483eb202203bc1f490bd00a202bc71295f113a61f9483187d523ee09941bbc24920b109967d58c771a7a100c16f827d000e099448441dda14e02cc1268fc90bb602bc31695bf118e17fc300909f20b201441bb90bd03ba0fac80880ef2be2274c3f290630faa47dc0508fab18ee34f420182df04fa0f840038265009226ac3b741dda13e429c85084231c96101443f81dd19790dde059824d1f9202bc2ed862d0bfe427c02883f507d240441b290a0816702cc18f8fc886cb021c01580ef029253ba1afc73d03024b8a059c0b320f1083e85980af1c1102ce0599011041e03d41af420fa17602cc80883f5217a1a54008820f015e278a1afc3f1214d02ce85d80a501da02cc85e83ef00d202bc8538323821a36c2059c6950b9603b401580a5002201a40578caf21420f8c08689e2815f1a2418f8fc9016642f483c80110646404401580ed015e42ec35d85cb1246426c1f18caf214102be05990bd20f200441919011063e3f2407680af2136174c198caab264102be85c8365214e0cc418f8fc90646404405990bd07fa02bc47e90632a9a092480740af863e3f2483c80b3217a0cc4191901101da1a2400880af21220d94a85879107fa429c14e87f3108e0ab41bb83cf087a161485989ab06be26fc49982ff13fd10f61b290a706460c7c7e49079202203b434487f3112a11021e7c0b3217a1a2483c80110ff223d432a87f3112a0c7c7e48323202203b42998555087a100caf2953320b20ea6155906286cb0cc418f8fc920f20c8c80880ed0056004405990bd053a1a241f18445089e42e485095db010e18d473187f10fe61fe443a884711ea0f3c15686550aaa266a198c31f1f92427c028907906464044076802b00220cc485383e306ca4282198c31f1f92427c028907906464044076802b002202cc85e8689217201cc3f488970fea23bc2208e670ac61952191d079063e3f2419883f1214e03d414e90b9064626ac85983a913dd0c8e059833107e2542c85c9079063e3f2485380f506464284008829d215a152429a8998866302cc85e8323214218d483c8011063e3f24344909b005e194a191c0b306460f9c35d432387d62c3a059d07900220c7c7e4829d016650ac85340b381660fcc80840b3863e3f2414e80b2863f41e40dc8011049a0c7c5c693c90d690c7e83c824d21761a549e490bc863b1a6c83c42e3a14e01a4124907920b200440dc80f512ca043470c9451144209fc83140b3a0f200440594009846200243c68a3f1d1509be0e987e316a22afa0fbc1f303d607320b6d2451b3651720b2c7a51219052643a87d500a210140fb83b0812b18ac3118ca30d55024639c882480c302449cd85b9105e018459981c3039206f434880950b7631a443d939f14c200fc0b281490eb64c5c71f80270402132437089cb02da121453a81a282931d440928127029250b418d8917147905969cd85b901222ccc4178061039206f43488c69273e29840b2812502920c8c3da87bb1c7905960488b33012a4e6c2dc882f00c2070c0de8c6914c21d6c1274091970a072404881c306fd02469cf887b299e31a49cd85bb170a07245338e3d0122059453081bd038601745bf8799034a16e42db803f05862b4c72b87b51c3a0b8c0a5802702421ef4122933f07c209bc0088d5f139e0cc45798bdd091a300c2548923233909be1ca826f19424474689856c85c702e45c2409194c206f40e1805d039200fc92a831f28c2345c171809106392b4e53081bd038601749f08011072a) (ReplayFast.packedGroup 6 0x16dc4bc882d03fe1ed4408447781f6200a1b9c3e308550826104898319f50dbe1b9836f132510f6027802f0b9e17cc7fb44238fee1d3a206c2cd295109ee0bc827a87fb40bc077915081eb03b407a9048879f3f3407780f520610ea608c88a6874b10041ff84452a65057e0b0815e872b37b46fa8841095647221bac5cf1a710dc602885c486cb0a744ca434da596481c09087bc8673163469043318ba6494a159c5cf05650cbe0178d8e81c70384071419b86e2066a196c5db0f010c7e324891e8113157c044431d8e563ef2184c51f10a905de4e8858302ed0c1e105865080df0a7403741c38386298459442e785ce134a177c5bb05dd0b8e4fd88dc85a317647aa42bd817e3c8205ec7b301790ab62ec8bbc850f0b4479242838cc2282a13dc2d9057909660cc937d26f60f4c4f6830719ce1eb4596819d19be09ec3e2825908b211b412f89e319a210ac10a83a509c62a4a13dc199085a0084a4e937b07a61eb40ce895904bf07ac9bc80da804310b4010425987a639c20acc8c9252623541b6881f050605649da42438dfe1e42065cf851c8102ee50f829d2ae102762c686b88133309c6108c1f08623d32044c2110a224652033cfdf206243a48988e4d22e100260338667016a02ec037864d0a46147c0448009085a0fbc2218595013219ac0dc8fcb126a13b41ca89db198e32cc57f8cc9170e081c05487c92779026605d80cb0cce356c3208acb055a02643b1823b04bd02266ad86410cce1edc3c484cd0176147c29180cb0e1602243678a310512093a033c6670176190404e87ad06ee4b4c0338f590df614b2033c09d06ee0a243d68667016a19043ca806704b21ea4145409d8cce02ec6ad8641013a5144130938d2a9a1d8c2668eb529aa185c2968595001213041fc409d8cce02ec6ad827b001216541718287013a1d8c944845f0486185a04ec00907de199c05d8d5b0c821e542668eb500ce027442284f285c7032c127427b81960c7204cc6671ab6190456582ad13621d8c13d84f10b2a026215fc3391ed10a2e7b88a5484130814103820912dd09663ca83550662117a033c6410196199c70240098196199c3208e050176032c13d859b03d6199c05a806f0c82019c3d987b70012553412c40098a5a1e54333887b27360024268425996660b8a004c52d0c8212d425c80090525019e05d80cb04f61e542cd81eb03d2199c6ad806f099a096415f831105164b4c34282890db6290c03380b285171904a2882612a9a0a2a12cd3c50176032c13d87950b3607ac0f481e7016a147c1ad825928a25534171c87b07f109663ca83111ab61334333864104b2226c969868505122f3c36d8309109e019c25a802700820fe213dc6670c821eac3d687632512097c96c845f057e109c00e851f077a08ec30641ed815209ea065c1ed0b3607a49e286670176356c32080cb08e6149415f831108a6264a15fc88f25b2117c145c0171551032e2cd81eb0cce356c3208d591a8e17042ff86010fee3a7c3b18bbf019507b66ad80bb088602d40378641057e1ecc3d68939051635646d285fb070202741ad81ed18750afe6ad844301961ebc3208d470fee1d8c5df40bb9ab616640f58dcf0b2e110c05d80cb0f5e5044158c66712b61fdc62240cb9ab619049c694290ec61fdc6a340bb9b9e165c1f28b3f08860fbc3338599043a07a434b8d5b00de190405d89c1278e011400a80170032117c3b18de70d52032c282847f11760a5e8af91411b22330c8aa40bb9ab601bc320864d04c24e344ce801d00460f1c3b18de70d52032c23f8d911e0a3b5a037d3c90c820d9414b86411e720ac405d81e91726199c10c835b00de222414489a280df01bc3208f39052e0ac405d81e91726199c1358a548563087c05d4297a54e373c33383770c823ce414b8d5b05620afc6ba8a54857f3f2c70c42979b9e199c15886411f9622241b240bba39e0422037d349057e373c05d806f06ee03540dc829305c6280c3338447052d0b8e1f982bf869a02ee6e7806f06ee0ac432080bb01aa06e41498237049a1d2c19740bb8cce0c7a037d3c9017601bc2168dcf06ee035428086410c9a04249388a030406178c223831f276e0a5c70c866b1a8a47cc998429786ea190411d8d752bca006c298852f08de3fb205dc3f300df533c1bb80bb0a02193499a89af00de0964a058265065a0d6c889406f86ee373c1588667021a1c3c22f807b00fa0a5c76480d506ea190418f806f1ae235046ba82e3057e11ec23b406f8ec60dd4342806f04e6391c00d4387984e4bd460942c5a3ba171c11f82c486ef19041b2c2610663005c9e3431f8f6e535429740bb9b9e02ec96d938c8177373c158821901764f249ac40bb8432223c05d835722ea3862158c2b10bbe2ea2158cdcf0f120ac43208d5b0fee3a9449242b18bbe1a340448331063e0fcca28888f05622b2496943318bbe1a346ad88b1042e19046bd80891c32302c130802305890c7e2ef868d021a111c18e8b73049d0c766ad88b1042e093a171c0d51d310b867ac8e04855b199c9448aca84cb0a7460f829d16760bf4a41924a841f2a445fc897083bb323c21a8c9082ff26e40548ad882c71a0441981eb27ee109c0b192851339058e34084230bfe1ae2059d24f049d01bea06860b28ad003e03790bd001e426c18f8fc902c602cc82c4163801e)) (q (ReplayFast.packedGroup 6 0xebc3ea886910f222147b7802b1bbe3d4c95287a48f5315e42bb93fa8f4b0f8c78a478187e23c521a9c3e71edd073e998936f1a89065e0cb8353039d1de6008952c8ee7193c217476f8ede29c41788a5e814701bc1f280a28c9336d4324476f85ee3162084c581007200fc08447678a6241c23adc3351c191cbe008864f26891c5e7d0871720de124c007472b889e28b435c469b8f220e043cc80b51561181675a869b0c0a2dcc96982bb0b0d0c360c5830c8e3349ec186818b16291c5e7d08495095a4572211c00f0e7241d21b7c36f08450ac61b782b08e0f0dbc46b46e186de2942012c36f00491aae1b786aa8db70dbc5a240af86de02ba36ac36f124902561b78094825f0dbc09742b586de0ad2272c36f09c917d61b785f48d930dbc36446d186de2022362c36f200d1af61b78b768d530dbc680469d86de3ada34dc36f19550b9e1b782e68d330dbc5e142d186de0b42348c36f1a3104a61b781288d1f0dbc4b3468786de2572321c36f0c8519861b78b3c84e70dbc139465986de2b2a32ac36f142d191e1b786468ca30dbc3b340bd86de02f2239c36f08e5192e1b78de68c930dbc6a9462b86de36e230ec36f104d01761b7805c8c2f0dbc55c460d86de2c92305c36f154117de1b78a8c8b8b0dbc52545b386de28522d2c36f127916061b789f68afb0dbc32c457b86de256a2b6c36f116114f61b7882c8a770dbc3fb453386de1ee2095c36f0255141e1b7875a8a0b0dbc2d9450386de301a27dc36f0af913ce1b7857a89bb0dbc26e44db86de136a266c36f099908061b7820089e3063436244ed86de23a2271c747096e1de2267c36f0f22160427d428986de0a2430e43b387663d9c9898d1b0ac634520a4c4ab029112d6260938a875b0eb45c6444196ce02a457142218442276a21cc011166a26541508b8c880b07e45ed43ad81522c1a1d1c1730e5e2afa10bc36f042d0e0e7ee817920ed0d963d58502864714844f542ab80320ae46f4429586de1fdc2bf824e84df2d2c5a785610aa62afc76e8b4c84432bfc0548b8682c704dc61140f393ea348c21a8d1e81e31b3c3838e87293103a61b785d70e82188c49e8ea512cd010ea2b954d12d5002e005887b20fd002e0058fc1048e419c0058fc120aa010c84680e9210200ec02d80f100fd03a62f9804b211e1a5400884b5056609f413f88e520ba23bc19890830c9620bc69790008087002c1268fc08017012c84790670016248c846400ba0ce058c025908f0ba6242c43987f9008640040768571001625ca021c04b211e174c48588730fde00bc833816310d221b4477822104924154027807501e603a4034839301e237dc6fc804302ea422c137905d1ac22cca137d1f70ba60e0c31b8d7318a64b4404587c30ee61a3c2fb92608443058c078899482c7004483341498952003a078d06703720044025908f10f641fc2e980f1210a03940a48fc1049a040c123908d2002386482a869500660aac657905d2a9a420a0a4d06710f641fc025908f12464234025908f01ca25cc027824920a903c614e804b211e419c008869b1719012e1d6832306de419c1d683f5200203c4846824d1f82012c2f08011085a04340a4840307d2420c0b180870ae21fc443a83cd079618bc7cd85c70da21b542838ff0829310b413740f180960eb41fa90012116419c00883ef210a03c434e8149211216141b28cde82930eb40a4906704420fa41f7805b007a17841d18011296654ec14a800f101a3e6c39c8bae8443419c1fa90011f8203b4008836504420c8e1f79084844310b41914149a1020fd4800906700220fbc1f49085210603c434e840506ca32ec4b689e280970eb41fa906725620fbc0258221255a02ea025c3ad07d2420c1fa900120ce0fbc84280f100963f046f5805b137a32a4840404b875a0fd480083e92106021c83383ef210a03c42c18011005615c43f887f30fce225421c84410292100c34e9081211a01cc025920e875b0eb4267829d0d12422c8338011171619945c885550abe158c5c48b87157e09640e987e307e64212267d06703720eb42c695d6875b419c1d692b1099e06e445d883d0175133e83383ad256201bc45d43ada0ce004426783ad1fe242121d6c4cf20fe422c833801107e60f9422b900103a6420c2018087157e0eb41e5855717150eb6841808720ce004444588750ff221a42b88d4b1f820eb400744cf86de41fc845906700220394037905d099e0fcc1f2900103a6420c01995050fe21fe4904887510e62134a688d4b04fe14cc7cd800f20aa1b3410b8a72899f419c84284e3049a133a271d08520ce004408683ed037239c463a44cf8d0e423225ad52f05650d1649b8b4718260d1456c4477996610cc66341c98886166a098c36f2a3a11ec0209487039203540f581f3053a4f2c73f92bb08ee16dc4168131250a55ba23dc47701aa0104a43812503f207ac0f9836f257616dc267882c839303540f980110082521c23b824908f6547425a8e7f021604c40e48bf529062dba098c4e303f207ac09884cf8f7a4a140ff41318262212456284ed253a133a276c4d10a59138e06b9319248a0ae405f8e2889c3453c8a985ad20d912d61b781eb03e620b42db92ba891b12bc13d447b83d611dc1bf847a88eb3f748b6917122b611d483b447b86de035c06a81eb03e60a74a8e92bb0492) (q (ReplayFast.packedGroup 6 0x5e422585d5084e094c0068d568897182c0bc80b105b20a7415b8f0f1d0a112c784869514c9112e30580e501620adc78785d11e060d4c74287770022112c77e829d0492177471b8ad50fca1fa43ea88ef087e486477587a51de11ea63d48759a4be48ea346c0b10baa0e6c43788c306a60ebc6948f771e863c8c04f8f868c1704cc1a982b70162178421380350bf2040c6ca83af07ce35e22fcc0b10baa0b6c15b8de11baa15be2b78d28889704cc1a985790ae6140442084d30896111c67745e186a60b6c6db81031add112e2258cb28ae3128c2bb857329c63e921dec4af0aee15cc7d2817b29c50ebeaad8f8286a702c415b8f6b0ba20b6c6e48f5f06a60ebc77b8cb11a523d5c45e88c310ea21bc7c1839b24763cdc0178e0b012e35fc03081270e1d0ebe16d8dc91ebe0d4c15b8f6b01620fac0918f3686a70adc7b580b10eee174416d8dc90952127c2568ef71eb6382c7248f6507d63cdcb0586951d250b6e16d80b1056e3dac7af87770fa621ec77b42db81620d4c2e883af05b600cc575839b10de230c6948f77075e0b6c05883bd06a5146e2bc8573198a110c65943bd806617441cd886f118634a445c88690faa1f247a185770ae60ef43dd8f86877b027c79187af0f5210fc7ca8d890496391216dc3af06a602c42bb8573077a15c42f083e31e861ddc69488bf1186231445a88f1120e1d6473485f913563cfc16d8f49049a35e40bd873b0a350b6e39b94e90b463afc16d8b6b1da517e61de857107c61784a768e068bc30ef41d783530162178479d94a5114623046948f428bc30f8c2b8c0b106a615c41de8ef1075e0d4c15b80b10af215dc78187771a52230c47887591cbe17844ea926507a633f42368cf48bc3224c1e985898af215cc67c846d19dd15c677c8cb11e050ef61d780b106a615e46ef8887118634a443d8f02875f02c424383af077a1fcc7178f02887f15e42bb89c8877b16241d7848701620d4c2e88f03084e00cc5758f77024e1fdc019960d07323d0c434809f0faa1ea479143bb8aea15cc22a83b587a6335a1d7c487016212a424984ad076a0ebc7178ef8876b127c25484871c5e3bf21d7c353016202941d78e2f056e3bac04f83fe875f1ddc2ba85731c5e37fc09383b50ad622f43ea8127075e1ee21dac04524850ebe02885790aee37bc1da8f090bf2092471b4353856e0d4c7878589075d0ee604385790aea0ee418243af856e0d4c78783e31e9e17a404382b706a63c3c05885790aea0f2c44387db118652947bf83c31c3e0c147cc4353856e00cc1a98f8d0162128c2bb85731ca221bc45c87ba86a702c42ea82b706a63cb41d78f7f013e3d3c21f87c8813f13a420983bd19f2027c2ca860a875f0adc0588497294a1f6c4378d4b1f310d4e15b83531f4602c47cc8d4b10d21f543d4824d1b290d4e01980b1056e10fc3d742b78bc21fc405885710fc21a341a98db7056e37fc7818ecb110e220c3ed8877075e3be424994a4875f3bdc1dd8eeb0af215dc73c83af24da3c240288e37049635ba1ddc12709723d4427485c10b760eec23f84190f611fc63f080b10baa58343f847f79c8636223f8c2b706a63cd46ce468d8fc20adc2f0835301621fc42f196110baa1fcc3e48dd11baa1fd46ed86b10d1a3e941268d508feb15dc2b987370a2e53847f347f3894639ba3f8cdc91dee3d6c2ea84a30f911f8615b85711e6a381a15bc5e10ae20d4c05885750ae60adc3f08ef1095e1fca3f0c0b106a615c42f082b70fe217343f088090fe2173415b87e10fe90c162ba857318110ade2bc85750ae636dc6e184af24763754434886f022621d446183d107960f242b48da9010218bc0d782631b660c1418882b71b5d1fc63f8881f0fee36dc6e18ddb0bae1ac491d8dd50d1b21a4437887511860f443c08da90ee21a323fbc81f0aea15cc3fb8ef10fe748ec7a187f310dd207e2578809895a3c0a3fbc7f50baa1f223fac5750ae63b2cb128f028fe706b4b0f47f19b923cdc77b85d50fc312bc3e445e18ae20d4c05883ef0bc2372479b8f5f0aea15cc76588870fb6230c3f08e0b095a30223f0d4ad097a121ca528f568ae30d4c05883e51b9215c41f48ef68ae33d7c2ba85731a9612a443788c30ad206b42b847d38aea15cc6a584a927b51f2676588811f151eee39d85168f73390c6b747af9ca20fd692f8e7886a702c41a983f48f0315d42b9856687eb0fcc1f683f51cda3cdc77b83d110ea21a491d85719e6a382a213c4a9095e385a1a9c3f31d2600441f994510af215d41f68427172a4d744474331834a481a058c3311f5a3dbc1f78f151d6600441988fad1ede0fcc1f28f9d1bca3d4c04380331d96222c3fc80b1035a3cd400743319d661e047b783311ea6104c326857906a636645d0824d1f521a5435a8cba86a73dbc3c083311ea60f8c78a83531bca03b455d8d8b1ca90d4e19883531ea50cc67b786351d6600441988f1507e237947c18087111621d43fc88eb0ae230bc6cc824d1f510cc675980111f060cc443a869510d23ea4926824d1b311e962ff862d0af215cc20983bb0a462e5a198cf8323f60cc23c0cf310f02366412687811b321e943ea88e10f5e39542fc8fa9245e3aca3d7c781048e36623d2c57724da39e472a824b1f511e062bc857700a20ebc3ea8869249a1e946f287811edd1e962bc857700a2) (ReplayFast.packedGroup 6 0xfc18e82b501fa074c3c783290c9a0b6c22286dd00061e9c3d185750f3e15cc6998d370efe247447d86c317590c7616d817d072615d42b983b507fd0b6e2b985790aea33fc0cc82b5039a086c64d8a9f05fa30ca15bc4a51e7d0ad615a803f06a60adc0be839313e60ffa15ac03f06a61b3418e92e905b60ad415b817d072615e42b9876107fe177c32f865913f632e21a9c2b705b60c740be8393007e39ac2a483ff0d96363218ec2db056a0adc07e803f097e13142a4854b0f5607c4a1f8cf9088a1a1c7c042db91260ad607e8443056a0b6c18481c285b700fc15a84c50d2e12fc2bc85750aee2a7467b8c99246a0bdc63142b581fa110c15b817d072600fc2bc85750aee0ffc16d878f056a05443848b2d2666148c67b42db81fa110c2bc8575196e3ca40a842b781fa0eec22182b702a200fc15b83bb0af215dc05a93330e12148c65a42b781fa00fc2ba8573097e131415b82db063a104c27b84f90f5607c42a68cd6863b03f401f84bf098a0adc22a82db8af215d41618413061232da161cc1d09f10ade15b81c381fa15e42bb81c2856f15d42bb857319f20f4c69342b5897e1b345cc40fd856a03f470542b5816205f401985750ae63d7c25581ad0ad2230c770425384a6387a159c5750ae63d0c7038d0b1e75094e7cc83b91e9d06f634395c10b66358a0bec17d0af215dc2b981bd199e070e2218cb4837b03f443d8dff0162070c0de8f02843b2c14662813d184d070e43d817d007e15e42ba85730386087466b8cb90722066420983b708420ffa10ec17d01fa094a0e1c17d01fa15e42ba82b3043a07340cc81c2856703f46ee803f0af215d42b98cd719720e440cc81cd03d6179c1ee89fb0b7e0c742158fed096e14c42a285b284a708740e68199049715e42ba81c3888632da0bec0fd01623bdc705817d1ebe06f60d685790aea15cc57e8b0513da2c0a0bec17d1eb62cac01f417d9ebe069470584a1037a35fc0e188bd02f9070e01f889f08ca3bbc7ab41bd8a0237cc70584a1007e15cc0bd889d1eae12ec551417d807e15d42b985690ad612243b889871ead048e02294b681fb4e7c01f40b1807e02c49cf8d9c8163372401f85790aea02c424380fd1b6e00d40918de107ca370c0be8dd1096e373423288a30fb6221443783c90b420e6a0bec1231bc203f46db80b1090e3754099803f0aee15cc28084cb0d9a1bcc43788b91186145c3c087310ee250f2091c0fd1b6e00d40588487007e15dc2b9839d10d221bc44f88b908ca373425b8dd10a3202c401f848701fa36dc01a839d10d2227c2328dcd096e05f46e841058b9e0e6a07ec0b1090e00fc25d8dcd08ca228c44280fd1b8637247c183ef1bc103f61f18dc88163372401f8dd5020a02c46ed86c90e8e1dc436a8de101fa38bc6db40fd8aea15cc25580350ba65092058cdd501fa36f40918db7095602c2091cdc9007e15e4a558d5107de0f8c6f78de11b8621e44428f8281fb04146ea803f01fa12542558dcd1b6e1b3427492d5096904166e88dd5094203f628d8dc881630fd47cb40838c7a13ca01fc2db0106375416d808301fa367415b8de1007e0d4c05884ad02460f8c6e140fd81060b6c07e8dcd056e37840588cb11ba903f601f84bd1c5e00fa041c03f07e20d4a01fc2db016200fc04180fd1b6e3c0c25680611bfd03f6041803f05b602c4254842700c23752041c0fd010600bc2fc803f020a0d4c15b83e7037a3e641d78f42837b02c42ea839b10de230c4348875056e15d42b984ed0ace3d3c3bd83d11dc614fc73e410581fa020c01785f9007e0d4c15b80b10aea15cc08281bd077a1ea443a889f294a0f9c346923b1e9e3e6443783d1118639f42b481a5166506f607e8083005e02c42ea8dd2820b0adc0588e1709da387a07ec35305b60adc0588db71e1e0414781408386a60b6c15b80b101fa36dc7878f030106041609183e71de1020e07e8d6f1e060b6c6db803f0162127c25684931dfa37fc0418ef881fb00fc05880fd020a12a424b84270fe636247bb8083a85e020c02b80550385041607e803f020a06f40308e16837b0adc7cc8353006a0ebc2b7410581fa0adc0588105006a13b46ca82b7016200d4276803f037a3e8c1258e4f006e094c7968759087d094e01f9398837b00dc058803509da0adc3d793991e59041607e803f056e04140308e1e820b02c42ea8d29118657e207ec0b106a60b6c15b8de11baa35442548cb11a5217e445e80350faa21d47c18dc3048e368c21f95d91b7a1fd43458dda807f02c4129803f0bc203f40de84a905b60adc6f08d511b5a09346ed8695016232c40828d29117e57643ec82b2837b0d4c2bc8573020635940088451088e2e5a082c2db0162354412687f51bb503f61a982db1baa040c6c4403f84a60d4c16d82b7016215dc0de8db71e1e3c0c6ff810501fa1ddc01f8e8509b6004426e9269056a1e642fa8baa837b0b6c05881bd089615c42548497084e37547bb803f058515c60178353016217e41d784ed0adf0f9c7a144ed8baa15ba225c02f06a602c43f985f9075e112c1f38f3e8897112c05841bd856e02c470f81bd1f1a112e0c08570837b0adc1a982db1bc23ab400880b11f3212a401f80fd020a15d42bb844b1efe47c425c81bd09da2e7423c8b9a889702c415b8f99095200bc2ea933a84a7039405881330c16))))) (q (q (q (ReplayFast.packedGroup 6 0x1bf437b92d31021059e17586fd0f161a7c40886cf13f61e3c12181671c5e4e7c0dc83ab1f0a1d240e742eb8d9e179c117801905b751640ff41d7a90607fa0b3c6cf0f1e40fc00c951d10f60ffc34f878b0bce0eac0b382db03ae1d1c2bd41d7aa621b3c0eb878b017a190c302824e844b165411242db961e1bc215bd51d08010ad61ea8f2a8567287450882ff141d0a960d6906c83a32d044c241cf899603447b68a8a82cf27ec1ea8eb482b347bcad940c1968e2f0461389b913fa30a2051c0c101461e3c9cf8f9e81470304a8e81d1039e059c4af80a3016a115c06086ff0e064aac43d89a507fe1e2c1ea8eb514a9000e001815880ef000c03b426f80062362129c0032421092e001836a8473000c41141e5800607920f0c003100907563c584cc83a3059c2c686b4839f059c06081cf29321a6435a41cf82ce030405180b52a3a179c43d89a50f1613340ea83ff08020f5422b41c3a2be445c5b6826e82cf059c05180b50386073c3578456839f257c0b385fb018217643d687b3039e1bfc267857a839f070c0b385fb018217643d687b3014602d405c81cf03a20fdc3218dbf0722171a0e8c5d92c41073e3628456838703040b385d9298610da0b3c0c12a3a03042f3939f0f5a1ecc9558e9b1bba139c81f8295049e005400c953105d6140c33f82e114a9043e28289c28183030495589928183070c06080a32556043c2f1887b039e059c4ce81b9054a196c34e91cd0e59073e9d9835728a2074a0b3c1c32842043c2f180c12556533c9e38ddd002a00640b384d1039e0b1c2e1872d0492182458941cfa8421ef45894167a3a2491417584530e5218fc0f0410f8386030405192ab0f324bec309831710f60d5c087899d2842073c95d85bb0082074492282eb1bd22c4c0b3809709a20786a3a848483a347442688b12839f50846ee8b131d820baa0e1d2ab1e6a0c5c0ff414780b6093a060c1470c2619fc8ba81d103864fb44718f350181070e0a381b90d0a19ec05192ab016a295433581772af21b043078501293a073a0a3c1c3028d07463b18a0683874fbc11b92fb263e0d5c5df4147a55629540a383172bea09ca0a3c799028e170411d8fc7052629d466d4147a63e4aac52a8ca30c521d2a087c1470d69035623f8b3708f9034e332949c814702fc05140d196ca3c04aaa40a38386028c96180d501a603448ef83571d22280c0228c69207e4e6c6c9824f25f616dc28140a380f608640e8807d0386043c07f8533037e09349558507014640fc97d874b03fd070e76393bb2609043e10c80bf1d92073410c80bf021e0344086807d1d92141443d80d7029652d476e88da8357054405a92ab08ba14aa0a4c8411bda0e540a490ae834f0bec4b241a3837202720becc19053a29cc0be8ce313c22c146478b8b01521f1caaf80c50192315465c417d94e6306414e817d0ac62e444f38c9501521f44aaf80c50192315465f417d983229cc55f8aed16161f145268dc710c620040be801115d2053c1b18ac703464fac58041a395b22afc008829d130a405456f81a3281e11020bec29d130a4c0caaf900d15f9053e0a78ce3160a1594662414f9da2281466540fda99e1bf40d340e3868e181a066c5ff193a2282058c239156900fe6ae8d7c8007000ca8e803e813f1b543c484f2810736942ec95c90106171a025c4b71b55000e001804b01fa027c05883090a3502c60e18002813f03f41258002809705f4066809f095612647c38f7700963c8c07180b11f29038e0be809f095603347c384991eee00fc36680e2813f033415a817d1c2e384c2488e0f0096380c058814f1c35012e025809f01f902c60be85cf016200cc1fa8398829f00fc15a817d1c2e124470786cd019a384c071c4870bb2369a066c2b5019a05f2025c2b502fa038c02580cd894a127470b404b8162012c765887510d2510c0be404b81c6140415a817d016215d42b98f431c0e012c0d6856911860332071c2b501fa02c40be803f0aea15cc0718f431c0e3cfc0d684ab056615a4461886f1f2e3c747a48f4f0e8e1ac436a84e281c70ad407e80b102fa00cc01f8ecb110e230c071814f075e094c0d587470d621b547bd41ab82fa02c43e485cf056a3e541828e1a829f02c4765887510d20ad40be8487029e06ac70d85cf2c1906ae07e817d072606ac01f414f890e03f40be8393007e12ac0a78f9503571b243a386d507fd053e0be85cf1d05038e15a817d01623e1c70984ab0609012e15a817d056e381a001c5750ae6335c001857901fa11140a7400381fa05f41c9803f063a000c9af83d3088e0ffc2ef8687187250242a481f308be1b344fd842b0096038c27a868e81c71e8c0f085770ae6321419d89f91a5a038c1878bf28097177c32f85f70b8d000e18e8011000603f405885790ae62c4454f804b07ca0f6c16d827106a616243b48e5a809715e42b9800316222a7c0d5817d072600fc36e87a303c21e7c1ff804b0d0e1e3c2a48d070f3a16221a9c011056a04e46f8431d863a03f42bc8573088e32e218ec00301fa05f41c9803f0aee15cc22b83d307fe177c55f8ba70d0e06ac2a4804b0d9a11b43c787050cd21c8c2d2404b856a05f41c980b11da6012c37483b91db506ae15a80b1035606c470b42db856a02c470f81ad1f31000e07e803f05b6111418e85df07ca000c0cc8c388007) (ReplayFast.packedGroup 6 0x121c24581272291000601c914b049a453c0848247219204748928eb111c247dc0928001046a0b7416f91e52201049601c914b048e4324126914f023a449475888e710e23cd49529150823b52bc084c24d229e454c08482cd220221ec09241098072452c126914f22a61cdc92c4039823a042483680391fae4494635827b229e09248648179291d049e09386cd02a904260e08108823b26ac084c0391fae042408e9153098a41b40bc8487098209ec8a7811fa24a0924213411d8dba04242438039023a09ec8a7837918d241b208ed1490d7e042424380391fae130c836914d005a046416c81790752050c29a880f227e241c1f4892122a1042608f9153229200e40e1906d008a38bc892849704f6453c1db8109204a3c744348113023a4f44880411d823a0fae12490c88213018423d8108876f45440e18f3520d9070e08f81c31c5e0de20e1c11f22a6452424d81c2823f452408f939f084a41b21bad4af2249047e08f906d295e0dd43a3848f0d9e06aa1bac039052f09ec8a7411f823e070c3a394c70d9e0b2c88041c38072453c717827a823f452408c80391fae00b40bc814310161f9c08f914f1a9e0faa08fc03906ea070c7eb409f848e432201cc03920da047c01c809f20d900e6126914f273e454c01c84b9098645248928739048e43244288296807309349cf9153229e38bc39c9125048e432401c8125296a44044289148852f049488041ab83561c2213dcfd7224a09ec83683b7123221ac3ec886f11ee0a5a1dbd39f22a509ee09991251fae246443987ef0b9e00bc0bc8075001a09ec64f91532a3a0eda213d48f21910a5e022873912520a5c8a64125813e41b40928427090e390a213c247219217cc39c8d6d2249109624c83eb9c5e44921dbc2a522990de61269153224a452424c811904f63f5a1bbc5dd059f17fc1db41c3aa2a44ca08fc24d229e091c864910109ce04cc8a98ecf023d027e126803b229a070c81f809e838704cc27089470146059c1be911305aa06bc56b409f849a453c04f81c3224a1cc401d9153229a12bc1bc82978eee4f1c8a841c3807626ac25a8f93229245348a986bf05b222b44818907113e203c2d78b59227e0fac812409f849a139c3a84043813e010c22183ef07ca1e3c051866706fe079c0f481eb26c22d840dc89fb2986251437d86cd071614bc0a88296813f010c1f2908708861e3c05186670cbe26741bb809f0dee1bec36692c10a6239ac27281c2813f199c4fd8217013e2e0a021c78f01461e24333865f0806010ca2b82cf133a10942e382171d3e3cac29d81f307d20fb496e8c6d221a443c80f911b21863b0ca3c4425a8ae0b3c4ce80430f1e028c37b86fb0d9a4b042128cad031e22cc0e1c5310b16070c2a39116884b1b3c36686fb133a1e3c05183e907da3af488c901f27fa0882167c78f0146199c1c0837f03d610a42128e9f0372530c1f686fb0d9e0544298838b02e60b3c56c442196c210a2208c56d042d102e3c484cc820b375c9ef81048813175c1db44058f9a163c9a186a0860b0c1477d43fda776040ca4843f585ae0b540074289897638ba100c98114b20aa422641c58bb20a2437c8fb8837f06fc0e28200854b0a9481243db87fa0fd46ee81d3229637cc83681a5080a0f6c9e4887b0df23f5c89283f91b0618fc2e78931229d1016a2d903e87fb54741fac87b09a50f6e23592b887a316fc2dc83b68793054400543bd95f6074a1ddcae518de459a1dcc13102210ede2c6862c876b47dc0898d5528750e469d3800a86734c8c32e833886eb17fc15143578e8e0a8c2c6865118a10a8e2c682a2832f086c0cb430586ea0e44509416da8ba08fc0b641cba2e21ce48b640f181e249dc0ff40f1a4ee163407894cf03960c142e185bb1c0a1b3c4c98ddd0f790c1618281cb01e2533c6ee8357047e4c9a1abd27713250c16afb80f083971634078939f1e7a1d2a078c58d0d6a4c8ca8680f10bce0eac1178357049d03c630f858d2a1a1ad433a949505a649dc05183b51a1e03c43de939b045e072c00b939306090ed62c685e72a190ebe2c686ba874b1dac964439b8902517493943698cce197c324423986d2062c11c439580de20f21c8c139027a296a1bac13902762b620aac0452ba6028c0aa436b84920dac126880286d70a741b585dd2b7d0dae1268a0329060924993899286cb02fc368410982a208640844357802a215a1a9cb47185a193c61442f592ae1b349a542d3aa3a1634a67950c8537053c88c422d8db241a4250912880cf1c04378406393761efcab58d68803b018c280858d0bc652544dd86bb088a0e2c14e8b27002254f428a887b0bce53cc11684870d124c8c35a935505ea1efc1a989b504ce13f4553801d136e0b4c03083a500ce17ac55e86e70dc60a6c388861b12a244bc20490de85eb178c2c686bb088a4974af28e3c85a70b4c4c483751fc5018e1c589bb0a02163417a83572a7a1aec222864b00c61bc20a3c58d053a051c059435790f60e2c28086651e6a104217ac5010b1a26ec1a987bf0a2a08bc0228b2700223db454a82f514d90d4e14e924100761c9ca4a89b4834f069c4c8433b9ff60b6473a431d889e0e2a187c16708150016002852e860b0d741b28eae81eb03d41fe42eb89fe106c202410f92c212aca46410192d2475201bc037248251f4080810e839f)) (q (ReplayFast.packedGroup 6 0x7e47f6852e83130a8c2c683590e8e14c426284870c0221ec242800107ce40bc8108e952026408c761839c830b061414e8ff2830b12140c2824d0e8e176426084b72a3a08bc982810d07fe005c0ab83d1088e0f820c2c29d0e8e04120b1cfe902f2424a0afd4db09e503e6a6181d4800749dc57f838124ee2a2c0c289db000633140a88163198e10d454580f917c20df4ad7815f061a142cad988cd1196204c946818303120ca400880ed131606cc0c5848f06aa2e920c4c52920e103e621a87cd15161cc41b6866f0542031c07c884311fe244c95782210d4a56f431b85cb0be60c34285925b13fa06240c582550c321f6441b430d98ca0bcc61a40f9818e0a8421a88d1100256cc0c080f884430c34150866f122608c4993926303d20dfc1108038861b14a446942218c5214a453f4003870233141be89db198e10d41c08a8b24ee0614194800306aa0c342458b4b274e2e94110881a8917331c1c0927713b60ca4545818500060d54186871b19950c3658e8abf2446193c24583b280072bfc1948cc70e4612444bf8ca7248a14047c282af2b6623244298c7903160c343a987a1099a1a145f082a1018e000a248cc2318b20bcc545448f981a0bcc625448ba6ba4d7c1e2861116191226360874d24260b4497d443b842a1642203c1df0b7908ee11d940c87d74d749b3835a860f119458f42cf9e6a134a136cc4118b5094663687631831061618382510309068e2ed82ce82ab1d7c3ae89310f6905261b1882a81e721eca6783f880bf0044871902b04da446200ec9fb16c23a7a00dd3c910f64a140f594830bc61a5c00d8407091618ec32e85a516c256b44d6401ba50a07aca41837d0bc61a5c00e85bf0b8618ec32e83d10b4a122400d8b61049e01941e084f518e1007694281e903ce49dca41837d0bc61a5c00e83e500be11cc33484571872093c3c7878d2736134c14a822f125a0e2c2e38015267e0fac12281b90e5210ea02fd39b02aa134c0a48b87151600447b6401da9060df42f1869701e616340d186b900be00749cd897c81e711cc334878f2736134c0a480f2891318fc31d865d07a220cc06c848889174a140f594830bc61a5c20385bf0b8618fc31d865d003620cc21c811c880f0ed4242840689130474a4e801117fa2e3a079c0f30022265c5fe8ba281e7000494e80f2845b1b64116912a890b17642c68485020a1d0434744858b1a03a436a447fa4e64744a2e8e3888fb1f7c660442988520f9c215447b8aca02a4ac841df8ac6077a142c6eb050906ee0dd8f4688d710b404e44658b72170c31f8f2a88bf19b43e691fe88bb1a543be41bf833e066c32a4013837e004a22ac5ff0811114e2fe8408889b19bcb0044138e4614843a743f587ea28e21f8c5e30d1d0ed6a6a874e837706ec2a143859226406c140422986b608a41b143378df21c047434325aaf23bd213ac41307fd08a697d87d6822f045c16f83b48127024c02f858d1c69024e2c68bfa80bf54743d6805f0cf64ce404994610146245c0dc858d053a01841698b790016446c2d6911e8127547402f91750f5a19ec99c8041053a024c19280c3012e06e42c6822f2b120cdc541405fa99e03c433d9339037219dc2c6953d00820a7435d83e728fa153ca8e844b00c21a2413a844f07e200dca108a7322ce41cc8b59169228644ac87191371fb600b431a82290be20e1402f86df09bd112e2c686b52a3a184a220c6ff0f2510de1c08ac087b3115ca0683d886eb4da41ba4143886e050a14bc42d052d0c8e1918e4086df1c841b742ab8dfe4992011c023055510fe23d8060886f0494801442790f623e2212c6610b8d0fae3a88c30812b175c04a42ef8b820bba0f7c4a303dd026e04d86e0874328047e84059a80e028ca17805917061634355439f885a52741e9818f074216dc1cf83f907d61eb49bd854929964f9a1f5c3d312b2559c0f98c8287430f4c0ce95c513f63ec42ce83a10eca2d4c1fb43db90661eb49b343b79dbe4af20efca251e3e077cadd88ca84170d4410585630c9e1cbc3d08f6087530d74051835a86270c4c8ab915f091644aa1bccc5919120bc46114375a7ca05420feca1d05fa2be208ec457293a0002084cc5f03fa2fdc084811c86e7049405d41a786722cc400881a7284d0ce6008899e834f00440d382a106022882197c3d508550b46afa84cc8553484c96482a58c460b4204fc09f08ad0a5e4f4826484f733546678cb516e2277211ac72526a5070e37c89fb09e507062f1868701b21e3cae085b282ab1ac42e28c97002a4ae45c183390c39050e0089467146d049e37f8316824b06e493f9483002213ba08fcb5505522d7a08eca79060231fa084c817136d04166c2932e81b70994a4e409f81b60dca01eca5717d500060008e2f013d00e636781670e19000601c914b007a3f5c000906d02f604248a9914d07b6284ca8e82a4807b027c01e811c813f027c126811e813f047c000906d224a00d401c8b392296453c2e78105013d047e000803916720a5c01c914b000241b47eb817b1672047a08ec109207e454a084c0392296000483686dd02123f5c0bd82d914b500067a5811d22a600047eb8039229644947158fa504f621cc8a787ef065e0faa08ec0011fae3cd48a88039229604748a782492192060402794af1692449208ec375000200e48a5839304f6) (q (ReplayFast.packedGroup 6 0x52c5678ee50cae4e8203dc171020a075c0c98725015e1cc4a41804b10f601ec0728ac10dfe00149148a59216a426485b800b1f8a10f42e9802f02ce075482b8371248a530c98c909c832704948af417183ae02bca41804b0a2204a45604163853a520c6484129a9061bfc6444105a906264a081d48316e902bea418373290611440948163015e323c22381050432520c14e80bf1922520c3278a7d2906114410881030a0204fc06589928207520c03d842d26b2052a057c16302061144a4182fd053a0d4c057410382c6114414e8447020629a49ce8a6314ca29741a3842e8207111c0b1948308a20a74178833f02064cc46a28a770ee629ba081c129017e111c10c804b10f611442168f85033e14043df80cb0e4a05ac0b88103028a2b840cc8192833f11442168ae91521058ea4194a28253520ca519483183211444d78163033e111c0fe81291566311a0fec451053a2aba0cfc1632906067c228842d290630642238ae90a0227c40658c6082c7520c2288c8f29060a746488163290610b40fe4163a9060a741058af68253193c1294105a9063252057c44726a2309c6098c29085e308202fc5d70c461d1435e404b80be1214025887b053a041405786ab1c0102be02f8105053a175c1b58485009621ec70080af0c46075a082c1630095017ea41805e80df459c2d6916a80bf528c03d94cf260a178c127804b00de114414e899303fe08fc1b4836507ca30e41b18a7300bd012e13f8451009614a4082836b0afa520c14e8aad28ba264a082c451009614a472e827f290601bc03d829d04ce0fcc7e78b5307ca280c98287b50a9e04145c9835d02521b5c175410580f64c142289493020a054460c839084cf01ec3a5840b0f060da2025c27f00f60a0c1ca82a90096093c9e388111f65012e13f807b05060aa42f1948300de114414e86230c5618fc22383f305a2280c9828c3900962f2c0828b931d5e24bc1338144820b524c1d9805e80970a74228807b04fe0a0c15483f3260a0b443078395290610b4145949302a204146758a1b00962862145c07b14062e4c748836285070dac753427f88a214c413bc01b03fd08ae8c786a2833f11444d7842d053a111c0cf864f0455094e228842d257a19b465c422b84a608ac55f8347085e2bf2129cb91183210bc65f422b8ac60d241db420b885a2bb45ba81fd841632520dfc6ef1715067e1a3934f0ac62c1a0cdc36b2af100c60188fc300564012018c02d00623eea0b8c4511521058e03d836482973d043388bd6826700ac1b8412d8e460bd2094c3bd06c5041e43d8070820727c49a78555151e142c78c40ed8bfa17ec1398b5281431ccc39a873904a501c60008071048e028407691a3002228ac79a816281ff28843ba896480e301c40768b83234501c600080110b1a09342ee8071279603fc82083fb234619a40518abf233e06b479a909280e33fa42ee90d9000206e487b828f04fe4aec00080112082269c03840ff81da02861268fe90bba4f2c82080a12736424a076c64d0002468435d845c814304cc00080ed00220294034810d02c6259204dc2d9059a419203ec87b1c0101ee0eb84e7049a1d4403e80ff020e026c2c0852100f6185c306814b158a05c204dc12d03ae139c03d807d0206041c04d83ef2a9e0c5c1f1819a813701ec03e955703ae139c126875103fa148409680ff01421ed4a41810701362b143a5931f037e0ea204dc4e7049a1d442909483014201ec03e80ff020e067c094870f0336026c38384d106c611fa0cdc10701fe520c273824d0f6a067c09480a10206066c69886a903e22b720fec1d708a2139c126850d0ea1067e273836307e904b60eb84e7290601f407f810704ee04b435481fd07520ff426e8c6d0016447c43d90fd04564432096c0ff0142139c12687b5020e067c193812d0b760eaa13bc4e7049a2b140eb425598223382092c125290602ea0cdc0a1020603fc083819f033634c211dc2990e722af2050c87b00f601f408180ff020e0282095d075297e41aa050c44700de0ffc09580a12a6615143b4412b888e0ffc0509533004e04ac6814221868a002a0fec29d024a52e20ecd45104ed0626051948312d251620c2cad705660c040fe41658ec25022082c363183205446cf404b8b0626bc141816510ca012c0828a2082cb2a1c514820b142104161058a0c812f530c27d404b956e0a7c529403d812e22da002c58d0e8e041415187470b1a121432893ab000a18041e885d9055a0a2a002c3810c1e14043a381850b1a0d6415185d92b7e17f42988005009600f40b28cdf19722784150823b17cd0596008899500222e3410a86dd14ae10d448687150e26059411d93ef18ad05965f18d11179900f665e8ce513ca338411d803c809700142c683590e8e06141e8887b090a140436e860f0806115c20083f7078a025c1f0958b009633944f2845f19c1012e201949d0022324c0c4804b042a05948ff41899926337c4f0818917a6293a0c4c71516b9012e008818900962e320c4c7151321012e3e5873f121a24440ec8858800b16340c2800508060472002c005014a0d5c242858d030a21ec2008747054614c4262860107a2074c1ec83a2800b062415185fd009616341ac8747030a1764adf842d000a52720c4c189009616341ac8747030a1764adf83d110f612141fb84570856) (ReplayFast.packedGroup 6 0x93405f8f272a3a1d2a05fd3490176012c0008265049a02fc07d80a503ae520c14e842912da46ecabc94c307da29cc1dd41af809605a20d4c04b0bba4aec4d3419f95862dea0ccc985086a2c1a0bec0bb223505ee04c84ce82cb2904117415b853216b41d341478022442480e827121b504be097809301320a742c69495248200ec0698247028e306c03f89b30d1207fc95492770d6a4b2c43d8e95029614bca3683ff2a862ffa0a5d135225235248b0412f81321634273950c82034f3c097403f82f6129c16c873b0b46241c40787ed007d00860a581990a0200849cb8e3308da07a43d581a126f23844a344021a6d251240cc89bb0042028c380810104360734a578401013219a2010c16508020e4c0ad8021020d056e2809369137605940a580bb0962512408e862502b505969b489bb0a02484c9b383e9059d040605d93690296040425d84bf2b36100415e8099023904069b4813f1376028c4f886dd2612052c05d84b12892522c70e8b790ea61adc3268401098e3c4408086251549052e1e98b2d07b60fe425e81f68293052448789e282932e342ae818d034a02ec10381b7075a20643ff95a701ee03246078cba82570c24668926729162a4ca3f8ce4820302ec08e40e3a81a0472069c58d0132561a059c0990d7502769aa82e2804b009432f84850f1e1e240518099013a010c9e3801501a610942bf80b281a70b8429685310cb2166c96981e90d9a3fb204ed2a724520c1411040258b2e197c3c787890146026432682b1004a034c55f8011160e02745828b0915fe2bf475d850f0cda47cc101837f1499034e3c7865f0f1202641588025014602740ff859701324a9ca4e838b236e46240d881af208a0404851409d8f1e197c3c480990562009402192a703fd02662c6817d085a56d404c817d085a165c04c858d02fa10b46bb874f02ca0a7432680d30fc6513461e801b00224a7430380e30dba027472089bb01e21db413d850903a1027614e817d013216342168d770e9e513400d860705f209b204cc09301e21634331817d085a02642cd81e7025651c404e81db0a9a4a0436684792af214b2095c09902fa10b443d83f9078a059422486650702306405d829d11b6052c92081488133067c43d858d0cca198c0be842d02ca06a433d8e8703b202641be928503ce07a44c68e650649026614e817d0b1a06a433c81d10cca30f43f18351017602640958363053506a6235817c813321ec0be842d07f20f142c68665053a06a41e98607289a0bfc04c41a982fa10b40b280bb053a1a24539814b1c4240ac8b38943226d067e2c6817d085a35da0cdc5f10be6435a0bec17d07de05a20c9c7890afd05f60b486b10bc61ab40b286652bae0f9411780bb0d1200a4078817d02e2459a0bec17d14e640241be4171a26e3524895416981760002071c0e3187905962c681652bca2e0a0b2c58d1641058e18a835c81c7038c3f1401f803e05a41e0415d8d820b42099d5491d5d04ae216812b0a4a036c19286f9148904ae099812b02b71acc19b8e7a82671d4496486f902560dbcafb412ba7ca036a088c1110faa21a447092a5227652fc8b6411182224a9443587d902564334a5f90c682573eac9e09138822344ec7d590ce80e304ac835815b20a5014e0388731017644b489085f10222091c8628053026640840ae8627225e1864349828d0352238486f912323ee08cc13e954c82bb4f240884133817644b403881330d26533c8974133817644840888247218a014c0ae912d0be201c4398861b11c21f548fb83b11446100c16e80db07024cc2088c15d0176448489680711fa604cc549817920d2058c21f80610222520c10c834d2661058e08683a113c504ce7e987310d2644bc09985cd2262058c43f87ef12c24e7c83441638d2644bc7e982c91bde448c201843307da0434a4e897102f20dd483441339fa604cc6dd83ed11c211848914133a0423f4c1d0813282bb02ec35c8d770cee19d43a5893b01e20544182906882b748347d5414b930a27344f381bb13bd04960ad815d0fb902ee09280bb029622ea05dc14b00222d1c5ba80bb0b1a3ff45d88b83046e0bc45ab414b82963ff40b180112b6228aa094c1292ba5058e94281e917b20df40dc82e5202d052e0088b47002210e451595af05e62d5a094c6cd209d040e025810c815f365c609407b845a308a025c0af0146040c03d8125290610b402585010251012e05780a3020601ec0929483085a012c094c34515d1012e05784472906012c22881291412052c0a241298a2a26ec0658a6a8207111c057948308a2040c3b681290a5239740b2819b02c505962288103025214a4a41876d088e02bc14e81651a8a3e14a84945d248a0c8c5b981671e2505960818129015e1144a418e5d0a52111c0b1c4cd0ec654246a24129815e1144a41876d02963514392874d02523d120a5cc172bce04a61b582a4820702bca41804b08a2049c3b6407b88a201eca418c8e80f7520c53e9483182602bc05181d7015e012ca41807b15821bdc37e81050e4a1bfc0a88a5902060754969816706b611440a585610251052e5788a4702ca0c7c2e441038f2e0944005407b82c6075c08281030422049405787712906012c21695ef119a23244549293111a05c403d832904a20ccc1a587930882204457886dd2986073c52c84b315de)))) (q (q (ReplayFast.packedGroup 6 0x8e02092770b1a026435a86770cf2525499180390d1202ec7c2816b00460df49428bc500c64b2c0f4887b004e3a54281814b0622251c5e8958b04762af44128170808349dc2c680990d6a19dc33c80b3085a5254991803901760954020816b2a124a145e2852f03d24a744a38502808349dc01c858d016610b4084403d8072163404c80bb014602cca9e94950d6a19dc227817b063a054418287668073019c04c94990cd60ebc216858d01a6010401c8b21007a01745d88b7d1d4e1b7428080f1053a1a2405d814f18322bd4574838716d23d1c9b189e1019e32e466287c710be218c42d885d10c204f44548801252624142599249050239343c2408982a20c14005406781321634a86858d01321be4033404180721634590803d00ba026414e89cd0c0e321c6478c950ce61f14169804115da02242af8f1b1912104c09f91ff078a4d9c1ff8b2d09761ed2044c29d00ba273410a80bb0b1a2c846438c95272200f4464888d292e0f1494993a1018e1f1421d804115da2dd4995827124024dac646875326cd010614e868900ba273410a803d0ce6031c64a894b129202ec0d28bf11e3e511c0ef8563080e021c46488cb119e029c949928d0ffe4e849248639070a304c60c813480731634590805d053a028c0498039008232246468607148e2bb40c6803d053a01744e680c701462bb405d8b750112573a020c05d053a028c04980390b1a2c8405d8041160a074457f8b030aa602249a740418b1a0264020842d1a561aca020c05d053a028c049803d013a031c020409d93b627844ca85610ef1024e04c86ff1eea28b4114404180ba028c05d8039008202240498b8b14924d3a049c18d017602a42788b230ab63312044c0a30689010666b8a490ef22e2201cc099176249943b086fd0f2e00e40fd835a807b1a2402e80991762163414e89a917aa02245f680a315a22c845ef809317ce10c401e804117ca15841558be08127109c07e872a811302642c680b3085a2ec414e89a900ba2f5410987c701762f041a1836710c62344a4a874f0a02164c2278be680bb163404c8bd9250a07a411180b3292a1ad430f812f2af21d3c22286751276093caf28128807b008414e8099176226a410a858d007a2b442ab804117aa0df45ec8b7d06522fb436e94950e9e1d54280941c8083008404c8bb10ef22cd201ec0f1004339841c08a930082337c02e8b07152600f46738bc718fa30a40c58021198e158417988af0eb60cd462e879b102a56bc4298b8d27062fa201eca930042331c02e808911964a346148b0715260084663834f007a520c1d689e280bb2a4c0108cc70146339c7308a8518522e341428c7c804330a40498b071cc202e4010834f178e339a010c09d0042017404994650176446205cc09d004201740499465160e02ec63e83352231027605c809d0042024c583805d1526519405d8c29114a3bb205cc09d13c60084049805d28ca02ec1d6902a812749dc730405d80ba01be1c081fe80bb149434b8e608083010464840218042017467383810ec207fc12185250dfe057202ec06f1cc200841118a9324ce0172037c0211dce2a4c67283011851008605c80e5017604740108ce70172337c049894d129e09649af8b07080e31f2010c0b9012605a40108c91255602e4072845700de2a4a010c0210186339c1a18c2881870084194876124ea4dc2010c0b919be024c05d8ae90042030c67383d31cd611b4a9340c3804202e466f82150fa202ec1b3886311a2024c78f8259160d008605c8cdf042a1f4405d836710c62004468809315d2039465d8457277e02940618ce71e3e008458340c38146337c05d80b9042a1f441b38863100232ec1d693be81270394049949c8173278c04ed4831cc101be5c68cdf160e081405d83ad00de024c0ef95c319ce1fec3ff8761251a233c61494d7069604dc67281b324ea062c8cd409381ca10b4ae283d3073e063c73587610bee11b404e406f818e2fa461495af05e6317202ecb07040a3394111805d198e052466c830919a2243c9e2816113c610b41d6806f0192110c65d406f817603dc3fe88ab025608e463e405d960e2e341a882050f8202ec3728139036a336448789ed13c632ec9e280c9075a11ec216933c80830bf4614403d8aca564201bc0992b1a1082013c0b7006e4aec2db887b279602dc020947d00c2024ca8e88030206030c0138363007a0e041b194211202017400183b300de041202ed42109a613449d48a73023a44ac20181f4804f02e405b8041100651f40e3805d004e49dc05b80410206200ca3e83a9132608dc8f482b90216058c19340c3900600440619277133a357c0a1823705e6047c31040c3837200445c680a506c6030ca658abf070238ecab989a1048a2cc42b18ac506720c0407f4103a57616ec2db94cf016e0104a8e80a30186028ca6588030c264bec71d824502062a02082c423163641ca081c189159902de05b810481f7040c26940b7a906012c05f810d008203ec95d8803075216e411b823d0ec620bc05b40fb817e012c086813101f602fc71640fb817e012c10f83b901f506c602580bf1a11040e27484d081f7040c05fc0bb009600049a48265017e075c126804b053a03ec3d99579298619f43408787127606c207dc4e701f506c67e7840081f74d240eb82971e4e09343a540bf83ae) (q (ReplayFast.packedGroup 6 0xde00d8381008609dc0418099049200dc2eb874d0e3e1c845dd8927297200dc041824d18d23db452d409188a60ba452a40378106175c0218037013231a41fa801b01da0e0420483a904d616640f385868107006c1c080430ea207fa021c04300f30e0400d40438086028c1a28043014603c49cf84e70f1e0264326800b1b3e02bc5098a2b00b600843e781ec8087264c2ef80990d0e0a9cae084f314fd00de00d8079006e1b3c0214037802601e401b85e3278e005400c8599058e07a405e807f8b4a4edc16282ec80f3178c30a83810d9e1b4c3a68a5480871a5c01b8a7f0b2e0fbc1f28443019630dc264831b162500de01b8725090a1d3201bc4090c02114c60e82ec80670f4c406401f886a4a7cad9401d8132177c0de401b8132010c5a98eab00661aacad085d71db2020c048810910f6007400d842d006e0f7c00f8eb900fd007e0f9887b0812007c12f83f9014e134a00dc043013200ccad086410122042499f887b0d56006c7558b530106183c75c80ad01a602646638cc517c201e43379449033e4f62056c04310f602647558b530066020c35582ce80f302643268cc7198a2f841208a4d0cde08ac65293d8803b010c04c80332b4219040488109267e21ec355801b1d562d4c04185d70812183c32682b5003a10b40fc8eb9016201e45e48cc7198a2f8433780d3028a4dfa048c043013200ccad086410d56006cab8933f026901fe010896300fd00ce01980910132010c5a9892f0836107c07940918066010c07095e50122038404c8b810bc63de409f40918bc600de04c86692b820c82019c04301323aac5a98033006e02741f980911e6a07da048c5e3025500de05d804301320c1c084403381320244008810910f600cc1f983d7017100ce04c8091002204240218307013202440088109006e100c1f280e922ce40ac8a191372256021c2e78033073221a43ea88751bde507c1e68fdb21c618bc056826081d3010c04c8091002204247558b5314e6178c058c099003a07cc1ee4091957e026407b8b8d008619345c880bb00ae2e2c08482150ac600dc9a2866f1669010e04c8091021203a4021851308aa042c204860108a607e4176847306fa2952048c04301d2026422a8011012203dc09c40438176010a048c1b9013200dc085838d2ae1010e04c8109016200dc070865f0cce010c3c6857f0122042c75a81f303d614f2048c0b10132042433380e90122006c94281e9128a14ba048c0e903fd010e04c8109016200dc07080430cbe199c07480a31f960df408581f3103a4d8496e8c6d2236447c04891188163026408480e10cbe199c9f48d250f6e133420c841d01e5010e33380990f1e085c20886cf037204243428043181602c2074c0e901c2199c32f836903263812074c09901d2055416881b902121a142448095065219ac280860f014619340108149250a2c5c10181e726c2052c9bf8405023a10d42ab80548297012c5f38cd718f606445c54149829226bc8dc414996ea2f5403389fd191d050e0ee8066827f0384a6f80e102da4fa209cc09d02d104d605d810881c3004c12740378d0a038401b41318d961ed2097d2bb07fe1e0c943403191e623b443887d90c3217c40cd8031073100f601e84268257171c4fd832e82530184200407194b23054005403b807601c208fc03b191500de01d8036823b00ec0cc41118076083a086c03b2b09013601d804c821700ec210401d80760072060c03b0181000e01d800280b300ec02c410980760472082c03b034d040e01d903481ff00ec10040438076010a07ec03b044903de01d8ff081e300ec10440e5807633ca030c03b00c1038e01d817e81af00ec7f240d3807605da067c03b1d1d032601d8cf0818700ec62740bf8076245205cc03b116d02de01d8980816700ec4bd40ad80764902053c03b27e9027e01d945e813b00ec22b4097807625d2049c03b137101fe01d89da80cf00ec4e640638076279a02dc03b12e1015e01d899480ab00ec4ef405380762762025c9e1007702dc0d8805500764a9c9a4804b00a607fc06b872500ae1d2c7a286fd0aa2025a02bc6290c4613ec04b917480ab4a9c4c9403ba54e264c02a803b254e02fc025829d00ae2d4c75581ff138e4c9c031805b0111018e025829d1db21a0c9fb405b8096024c4f493f71b0e0e3c3a8405780aa100c01d92a7035e07fc39881a902fa47640d780e5015a186a02ad2a72692014e29381ae80774a9c60c4013817602fc097803b00fe015402d824d1366490412380570e6208d4031811d0806264c93b801300a6019c18280931fea10ac1ea83d312760b9a049c67d0d023ba2029c053017e04bc01d807f00b609344d9809f0f661e1a031c0bf007649041238057046a0e044c94057817602fc097824d007601fc123806f01c607fc009837d004e4f1c766806317a1004e01d80bf00fe015402b94050026245a038c9c50866315a029c0bf017604bc029806f0002083ca2a830119e1014e05f824d007601fc02d887b017604bc4d99241048e1cc411a805313260e0493b837d023a053401393c708063bcc0884063a07e018a033c07120d1018e0ad8abc80bb008c01040418bca1304385403d8132112a01ccce906062a5a011c039007a07fc2c680b3089e008c020858d013254f49919285025e079c1278dfb002a3b341178b2f064d) (ReplayFast.packedGroup 6 0x3472491630bb600b4817802b0786456c12481a3219e44ec161847d09ae21f417d8cd2807f39241c9810701ea16142cb804a805b0184006c03f22c641dc0098fdd02f200b4024912f016e21a4439886b113e1fbc3ec951500ea44ec006804f091a433c8b880050bce45b4313800522da4ea49f4915b09aa1264a0094bb08ce0b5488485a9223a026496b4049a0ee004c7ee8179005a01248b6800522e209244d582d9219e456c38b804f022901263078049002626ac25a8474807f004c054824f0046004c7ee9077005a02a48678d8f0fde21cc05285e90fd622e401f913b02f2183c0d185ff0042016c0288731024e121c28e8a97086a2a6400085550ac60f8c5478a130eca4d9a054c03f2276004c28090771fba05e4124916d0e7a4fa460b8a9480a341dc54584a122d100fe0098fdd017e45b405480bf22da004c7ee805120ee35f43f287d5007e49b4061403f80263f7402890771afa1fac45c87e5017e45b40bc84d509ae456c0669171094e1cec16c803f0a3a05042b19168819b004c7ee90770976120488482cb022e030e12490ce817f41dc0098fdd02f200b41af951529e2189c3f291710faa2a6c144915a816f44bc83b8035247645c4002916d0c4e0e62052c867225d01de011916d00a244bc0178ea900d202948b885d523224c841cc820d10d21f548fb80a9070605d4030902f01de039c01082490d46433c47f822724da31dc38e8076815344bc01780a522e217541cc88730fde3682052c051005e00148b181811b4246443f287ef0b3e1f5443994c110ce135c83b812322b500ee010811f05ee00ea04cc731061d022e18882c104ba56bc1d44079a48a3e44297406d80621d42035c66f018e0db410a89d7003e27f47a08a5700f2232446a806b00da4a4c95789130c6e0214052808b013257b2052c24b03c2370409288308133031c0c581870709025e2e382bb1ee101c60188ac080bf00c46a187b52af20b42021cb470a02008c064803d0146006c194803101262b6461380430f221d8461240438152017a01ec03102aa1e52018c6ff0dfa00c401e8005008601c43cb86db0ec217fc05d812d18ce38bc189407180e200f404c86f70dfa1d040ea92d301f250a4348878b02ce001405180cf16de31340844071807a1d0407c809901760e04084403d8dfa08bc01886ff01460064024804500e21c8c3a19511007901c637b86fd00e2075496980f90f1e012404c8013025d01c6022804900321bdc37e80710e86025c20589fb0011025e02480450062006437f86f70f2e1d8424180bb01a101c601886ff0146010c3cb88df007b0c1414340318dfe00f401888110ede030a018c6ff017e1bfc038803105fa025a018c6ff01a6028c07881510dfa1bdc4fd8009007a1e5c1948e8725a602dc069898f17c2331c3e7836710b64a4c335891304624abc063886310021cc43b8887b08ee113414f949f1122394c2e580a500d235cc1ff86030061030e37f80bf81a6322205bc6ff01462bfa04cc6f70dfa3a1c0af809880e31bfc611403d8dfe308c3b186ff01a6028c01e80bf182900f637f80a30f160f2437f80d3014600f4066885310b61d8c3c5821d00e202dc06187d12b960bf4517403d819a214c42d87630f161bfc06980a3007a05440788071198e02fc3e7800b01fe0d9a066c7610ec61e2c3a986ff019a034e0118002819b028c0a88071017e0332038c15100e1033600580c305961c62061ca7b026e2b9a05fc32b06822b9a05cc275021102560ea809481330264378409f813e0332058c09901b102be04c8472815b026407640a78b2e006a04fc32d034502561398316812301a41e740898e520bba041c5d9038501e621a81592b85017e0c68557071100a60148008803b002400e80298886006a00ec16900f200dc00e802900be01fc611405f806e017c644807f8a4a07fa02fc03705fe0bf45458525152900a604c80c902860bf4088401d8176002404c864d003a024c61680c91826084c4f68c250ab24cac786401d890e007418583630111007621693690035002604c80290012027c08680db07020bfc08f40098052026406d8009085a00dc292936906ea3f3c08683050042030c00786eb01ad0026014842d0036166c0f481e70cce00749e280b510f60264a6793c70756005400b80190012236c9f1815706b62dbc939826900fd00763c480370bbe00a421693c707560a5400a83bf1faa0072029cf3507e900a602f93c7003200a404c801b00020e0400881b92ae231cc1c08f7d27c100a62f183ab10f6017c01b809907ca00a400d83810b2a4f8408185230106014c3a28623014e1aac2d293ed0d79014e9e380190bc60eac04c80bd17060fc43a586cf042d00a679a94cf00be006c048801b070200449e380290bc60eac79a887b299e017c04a80ad002202643268021068a02fc072935b015219b402940ad9ffe3ed4810902b021e408a04acf850b55024601b8595013202d4755819480bf006c1c0801b02d2017c01b8595013207fc0818013299e178c79a8083012200dc04c8993068a2b140e080888123026405a813303a5020e04c808280bf0e0402f82490121017e01b87450b4a00dc1c080990492001400985e30d5602541d4805f00123e22053c037013200141bc8f350d56025458c8c6707d6035200ec5df004a0072041c0091b9d))) (q (ReplayFast.packedGroup 6 0x309a000c00700860044030887b006a00b4297800101f60f9c843804a804b006405180112052547403e4019800e028c0714017808614c2005c01b0016006405380310daa005a011c0590056008a00cc0070022028c43d8d0d184600a401b8009003614942cd81eb0cce00fc00bc0130045002e2218008800f028c0058019060a001a005c00709ce21eca8e85e7045e005c00581670f161e3c1ff8295004a0b2c0a34025a5e615b4366876917fd002ea8e8031000e028c008837d05aa02cc7c78184800f028c01280070062028c008951d001602c477f81730309002e00385e7045e005ca8e887b09ce013c1d3800b286e0a5402886fb1d8901462f3822f002e00c49e7810104c64e4c1aa809714a9001e00880071f6e21ec04d8027002a022c1d3404f8022003413c951d1ffd00969cf801902a1007e54b801f009e325200fc01f0702338a00fc01f152e018c02e843512aa254c05d802517da0604035402580aa014200fc05100ba018c05d80250a02007c0638bed00ab56bc6304025952e01740318435042a02ec02a89d7003e23340f188130306016c0128cca80b7018c0638bed018a26dc02d872518c1016e3a6874f0df21c040e28e9880ab26dc0288a970a7235343918c612bce1d3c065816f12fe0df418a808280a74cfc0164051992a2a5c027c2fd18590136307823101c100ee06891e72841009609d8c2c804702ec02e824f0002006c1c0804d086600ec2f1801b0a4a148c9f480251c0a008c2328a88804b178c012801c8047381456284650045013600d838100ce016c17e8092807701bc00d4023804600ea025c023018101260118b8c808f008c07b403f8046226201cc023019d00d601180c880673f7c3bb8fda804344f43bb91368033008c01980a3003221ec1c08ac1006e002428f8443039203740f381d92ae22dbc9038014803321ec00d8019099213440308e5925f6184c0198021014600d49428643078e07a499b84ff012a14ba01ac01909a2028c264801b00c2100472c8021273616e41e392cb01fa0f8420b84da803300cc01380230072134c00d8401006600fc238846f09d2148404e80190046006c01a864528b201e476a8104807f00e4269801b024e14ba01cc4b901463802019c0210f32006c01b8053057e21ec79a84d080431d843ca803324ca006c01b8525070212e4010803580224f82019c761291615341d481e72509008643d801524c9006600c80150006001c010879909a2350c019847108de0b6c04d4033803214ba010c023001a10b408483ff082a008c08483d309a2116401081bf000e00cc238852109d6578c32384cd0c9e1d4c01c8cdd192a15040cb8b0a8067001c7b4809a8033008c00a800d000e0064a1085950066147c29284d10042116434d95e307fe072432786f5078a32fc66a8ce9081e018a019c023198e2e1c327869b1995006620080158006001c00d85e300123edc04d838101164f1c1d4933f0756005400c80351705000e126800f055e3edc013808b049200fc019800d003600dc0018525015d000e00180ae80673a54003864d05b241a47df83a71ffe00cc82d40038046000c64482fd151500fe243839b246500cea3b886d11de21cc3fc88692412174469d8f2f1bb253346b980eb0679003e04d80079f6e00cc01f8007001e003400d93c70bc600249e48381002a00645c1933f075200d605e85a50589003e00382af007e0ca443d9131006645bc2e7800f004e43a431b864d226200d48188299008e0214495865315b61d5c0d68f6306f64b1a003c0070596003a023d131006a40c441a813d107100fe007808b0596001a019c24d1fbe21ec898800f04923edc40190d102f20b2c0278007006600fc5a4800c807f451c1268fdf0bba003c00d8009080624b4874941f11161fbc56a8443012100ce1268fdf21a2013c2ee8033001a006c056863f07023a341d485c707ca0224048804c80673f7c5a49130805f008c04e402d80460422015c5d72735003600680131fb90036006803f006600ac398802d22da1cf401781ab22c500fe015802d039500ce0068c81005f00ac016916d001a1cf40e584c522c500ae0068061205e00ac022802d22da3aa443d912f0c4e3a04434886f10d6482447b87d908b64a5ca5f861b219e169c2d485ef0bda44ec032802f22e200fc8848c811a2e00cc243808121ce1bb43e1804701de20fc137875704ad011e6408487066202aa01fc02f22e221ec016916d225e3a0443587d9297e44ec0068061205e00ac94b85a908b6433c43788f70c4e0b3420681ef092e458c9d4915a806700bc8b8800d00c240bc015887b225e00b48b692970b5201146408165090e447416b808c805f4e7c006402d8046183c006802d225e00bc03080450492433c027807722760ddc0198c81090e0e5c43987ef1d1201cc77380b901e900ce016860f0492433c03b913b06ee442493182df18020b348b8800522c60604536402d8046003472491630bb6011c30780691d520084a578ea1078645c4243915b22d21afc016902f007e10b41f186a3228a23fc04385350092027420183cb0066221c66b80550fb60854073846308d2136408d81e4806700cc0ce854b034233b406f81f12a1d01262ed800d0786456c8b48e4922c600b401f83e3228a14d42218049013e166489d82c303ce135c2a58ccc8093) (q (ReplayFast.packedGroup 5 0x1f3493b8abf000e002c00d8501002a56cc01188cb251a002451d8127002e034c95b8a26801300a41be83290002006c179853716c600245ad4005800200a402e8007001628d45da803105e62d7401288d300460a840024007800200a40058007001a0046011808e801b01740008007001a1f0c5938014801b00045c540078052017400080070f861dc493b837d250a2afc1b081eb074a006421a8f1f11a2004400681b9003a133400f871f126237141da400d800e004c006800114550066014800b0032008c019401980ba000451a80070542003e009800d9eda31a474b400780022f4401480010016001c01580230066004c3b8927706fa4a1455f8361004e07ac2b1800d0372007418c85b306750036014837d0ee20d84014837d000e00b4006801901160c642d9800e8067000451a82f316b900ae280805d00020a84015402f86022eca012cbb5004a2d72015c049008e2e2c49f894100d628aa002c007000900a60058001290900160028002804b00c4562400d80a60032011d5af00190086149800c803f096c006401d8522003200cc6850019005621a95b311a20042006c0011669000e43d8002800f02ec003806f000e0e04022852502a6320409087bd1325001e51980610026001c634801b005a00541ff86270802100c20a80190e62017c00f800d098a574c09885b2801b003401992df004100660008bd0800f004c0038c69003a28cc8968061085a00342e9801910de21b447b88ef004a32040119106804b31a48b38ea30002121c25c84c522b245bc48d86bf0b62520431986310141008e00582cd273e45ba00ec023146604a200cd47712163ed2003c0070035005600d80150801001e003801c802f0d5401e401584ea00ba008c2a10cde210c47f8913009a1a9a005c001168d00260189264800f0004003803107024f82003c0070886002434d4007816a0e040038ac110f60adc003c0070b2e21ec1c080b500121e343c789ed001605440ff95f50a4600e4000803b002a2d2a005c597070201fa003c03d00dd000600380010039001e008800d0002007c327805c8003002c00380a30002140400c80170d2e304c03885b480330004003851500160004280803124261e42000c0070002296a00bc00714b50006003800b0002028c1c08437182600c42da4001800e028c008800102a2005c43d807a802f000400380168003001c05180250086000437d9229000a010425b951d000e30ac24380190022002c006902b1ffe3a548169021204e0e742e5811910d225dc089901f02ce40743638806800321ec00c8011004a000400580070f320ca40218c2b01460ffc01683d329ba) (ReplayFast.packedGroup 2 0x41c080288003000402b800100062c9c02e80290002000c00580050f9a00540084005800200bc51a400380ba0004014800700164a140f58005000606e41508021004600340048a3a801b00041798b6300130924036400380020014003800b001228ec018806d18d2000a004c00f000b01740148001000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36212 : (runProg 6 (evenMask 217) (s36212,get4 s36212 0) p36212).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1.H3 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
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
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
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
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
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
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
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
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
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
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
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
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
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
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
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
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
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
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2468 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2513 := (m.upC 48 0 [49, 16] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
  have Z2517 := (m.upC 48 0 [50, 16] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [56, 16] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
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
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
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
  have Z2753 := (m.sepC 53 (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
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
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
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
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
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
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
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
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4037 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4039 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4081 := (m.poolC true [11, 35] [16] 0 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4273 := (m.poolC true [21, 35] [16] 0 0 (by decide))
  have Z4275 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4577 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4585 := (m.poolC true [35, 61] [16] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4665 := (m.poolC true [41, 59] [16] 0 0 (by decide))
  have Z4669 := (m.poolC true [41, 61] [16] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4731 := (m.poolC true [59, 61] [32] 0 0 (by decide))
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
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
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
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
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
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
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
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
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
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5899 := (m.poolC false [23] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5930 := (m.poolC false [40] [30, 46] 0 1 (by decide))
  have Z5938 := (m.poolC false [45] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6125 := (m.poolC false [9, 29] [30] 0 0 (by decide))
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
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6165 := (m.poolC false [9, 57] [30] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6279 := (m.poolC false [18, 45] [46] 0 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6295 := (m.poolC false [20, 23] [46] 0 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6319 := (m.poolC false [20, 36] [46] 0 0 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6331 := (m.poolC false [20, 43] [46] 0 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6367 := (m.poolC false [23, 34] [46] 0 0 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6376 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6382 := (m.poolC false [23, 43] [30] 1 0 (by decide))
  have Z6383 := (m.poolC false [23, 43] [46] 0 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6389 := (m.poolC false [23, 51] [30] 0 0 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6393 := (m.poolC false [23, 53] [30] 0 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6419 := (m.poolC false [24, 36] [46] 0 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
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
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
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
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [23, 40, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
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
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h28 h36 h76 h82 h84 h86 h88 h90 h100 h102 h110 h128
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u20 := (R u84 Z970 84)
  have u92 := (R u28 Z1394 28)
  have u38 := (R u102 Z1924 102)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have good : Claims4 f s36212 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3397,Z6890,(R u1 Z3 1)⟩,⟨(R u79 Z757 79),Z4897,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R (R u102 Z1976 102) u110 110),(R (R (R Z5511 u36 36) u90 90) u100 100),(R (R u102 Z1976 102) u110 110),(R (R u102 Z1976 102) u110 110)⟩,⟨(R u113 Z2624 113),Z6132,(R u113 Z2624 113),(R u113 Z2624 113)⟩⟩,⟨⟨Z194,Z3661,Z7119,Z194⟩,⟨Z1153,(R Z5008 u76 76),Z1153,Z1153⟩,⟨Z2133,(R (R Z5671 u36 36) u100 100),Z2133,Z2133⟩,⟨(R u127 Z2849 127),Z6348,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨Z390,Z3832,(R Z7494 u88 88),Z390⟩,⟨(R u28 Z1410 28),(R (R Z5151 u36 36) u100 100),(R u28 Z1410 28),(R u28 Z1410 28)⟩,⟨Z2242,Z5829,Z2242,Z2242⟩,⟨Z3005,(R Z6554 u110 110),Z3005,Z3005⟩⟩,⟨⟨(R u28 Z585 28),(R Z4754 u90 90),Z7632,(R u28 Z585 28)⟩,⟨(R (R (R Z1657 u88 88) u92 92) u128 128),(R Z5371 u86 86),(R (R (R Z1657 u88 88) u92 92) u128 128),(R (R (R Z1657 u88 88) u92 92) u128 128)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6004,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3200,Z6668,Z3200,Z3200⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3462,(R Z6949 u88 88),(R u65 Z27 65)⟩,⟨(R u79 Z793 79),(R (R Z4937 u76 76) u86 86),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z2022,(R (R (R Z5543 u36 36) u90 90) u100 100),Z2022,Z2022⟩,⟨(R u84 Z2680 84),Z6164,(R u84 Z2680 84),(R u84 Z2680 84)⟩⟩,⟨⟨(R u65 Z239 65),Z3699,Z7151,(R u65 Z239 65)⟩,⟨Z1192,(R Z5037 u76 76),Z1192,Z1192⟩,⟨Z2149,Z5735,Z2149,Z2149⟩,⟨Z2881,(R (R Z6388 u88 88) u110 110),Z2881,Z2881⟩⟩,⟨⟨(R u65 Z434 65),Z3880,(R Z7522 u88 88),(R u65 Z434 65)⟩,⟨Z1495,Z5179,Z1495,Z1495⟩,⟨Z2271,Z5849,Z2271,Z2271⟩,⟨(R u127 Z3049 127),Z6584,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u79 Z659 79),(R Z4798 u86 86),Z7751,(R u79 Z659 79)⟩,⟨(R u102 Z1756 102),(R Z5400 u86 86),(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨(R u49 Z2510 49),Z6038,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u63 Z3238 63),Z6702,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z3538,Z6994,(R u82 (R u65 Z67 65) 82)⟩,⟨Z960,(R Z4954 u76 76),Z960,Z960⟩,⟨(R (R Z2056 u36 36) u38 38),(R Z5577 u90 90),(R (R Z2056 u36 36) u38 38),(R (R Z2056 u36 36) u38 38)⟩,⟨(R u113 Z2733 113),Z6272,(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R u102 Z291 102),Z3745,(R Z7307 u88 88),(R u102 Z291 102)⟩,⟨(R (R Z1282 u81 81) u90 90),(R Z5080 u86 86),(R (R Z1282 u81 81) u90 90),(R (R Z1282 u81 81) u90 90)⟩,⟨Z2176,(R (R Z5768 u36 36) u100 100),Z2176,Z2176⟩,⟨(R u49 Z2921 49),Z6428,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z482,(R (R (R Z4275 u36 36) u86 86) u100 100),(R Z7541 u88 88),Z482⟩,⟨Z1512,(R (R Z5327 u86 86) u90 90),Z1512,Z1512⟩,⟨Z2318,Z5890,Z2318,Z2318⟩,⟨Z3099,Z6612,Z3099,Z3099⟩⟩,⟨⟨Z705,(R Z4823 u90 90),Z7836,Z705⟩,⟨(R Z1815 u100 100),(R (R (R Z5421 u36 36) u90 90) u100 100),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u113 Z2531 113),Z6070,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u63 Z3265 63),Z6737,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3617,Z7079,(R u65 Z128 65)⟩,⟨(R (R Z1072 u81 81) u86 86),(R (R Z4974 u76 76) u90 90),(R (R Z1072 u81 81) u86 86),(R (R Z1072 u81 81) u86 86)⟩,⟨Z2099,(R (R Z5616 u36 36) u100 100),Z2099,Z2099⟩,⟨Z2790,Z6312,Z2790,Z2790⟩⟩,⟨⟨(R u79 Z346 79),Z3793,(R Z7406 u88 88),(R u79 Z346 79)⟩,⟨(R u28 Z1349 28),Z5127,(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨Z2204,(R (R Z5784 u36 36) u100 100),Z2204,Z2204⟩,⟨Z2969,Z6524,Z2969,Z2969⟩⟩,⟨⟨(R u15 Z519 15),Z4731,(R Z7558 u88 88),(R u15 Z519 15)⟩,⟨(R (R Z1551 u86 86) u90 90),(R Z5350 u86 86),(R (R Z1551 u86 86) u90 90),(R (R Z1551 u86 86) u90 90)⟩,⟨Z2361,Z5972,Z2361,Z2361⟩,⟨(R u127 Z3153 127),(R Z6640 u110 110),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u15 Z734 15),(R (R Z4864 u36 36) u100 100),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1923,(R (R Z5466 u36 36) u100 100),Z1923,Z1923⟩,⟨(R u113 Z2573 113),Z6095,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3327,Z6817,Z3327,Z3327⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3412,Z6896,(R u1 Z7 1)⟩,⟨(R u15 Z761 15),Z4903,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1983,(R Z5521 u90 90),Z1983,Z1983⟩,⟨(R u113 Z2635 113),Z6140,(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3668,Z7123,(R u1 Z206 1)⟩,⟨Z1168,(R (R (R Z5013 u36 36) u76 76) u100 100),Z1168,Z1168⟩,⟨Z2137,(R (R Z5710 u36 36) u100 100),Z2137,Z2137⟩,⟨Z2859,(R Z6366 u88 88),Z2859,Z2859⟩⟩,⟨⟨(R Z400 u88 88),Z3849,(R Z7499 u88 88),(R Z400 u88 88)⟩,⟨Z1468,(R (R Z5155 u36 36) u100 100),Z1468,Z1468⟩,⟨Z2248,Z5835,Z2248,Z2248⟩,⟨(R Z3014 u90 90),Z6559,(R Z3014 u90 90),(R Z3014 u90 90)⟩⟩,⟨⟨(R u15 Z620 15),Z4764,Z7713,(R u15 Z620 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R (R Z5377 u36 36) u86 86) u100 100),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2467,(R Z6015 u110 110),Z2467,Z2467⟩,⟨Z3208,(R Z6676 u110 110),Z3208,Z3208⟩⟩⟩,⟨⟨⟨Z35,Z3467,(R Z6954 u88 88),Z35⟩,⟨(R u49 (R u1 Z830 1) 49),(R (R Z4941 u76 76) u86 86),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2028,(R (R (R Z5548 u36 36) u90 90) u100 100),Z2028,Z2028⟩,⟨(R u84 Z2688 84),Z6168,(R u84 Z2688 84),(R u84 Z2688 84)⟩⟩,⟨⟨Z261,Z3710,Z7158,Z261⟩,⟨Z1202,(R Z5047 u76 76),Z1202,Z1202⟩,⟨Z2153,Z5746,Z2153,Z2153⟩,⟨Z2885,(R Z6393 u88 88),Z2885,Z2885⟩⟩,⟨⟨(R u65 Z446 65),Z3885,(R Z7526 u88 88),(R u65 Z446 65)⟩,⟨Z1500,Z5187,Z1500,Z1500⟩,⟨(R (R Z2290 u76 76) u100 100),Z5854,(R (R Z2290 u76 76) u100 100),(R (R Z2290 u76 76) u100 100)⟩,⟨(R u127 Z3057 127),Z6592,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z684,(R (R Z4803 u36 36) u100 100),Z7756,Z684⟩,⟨Z1783,(R Z5406 u86 86),Z1783,Z1783⟩,⟨(R u49 Z2515 49),Z6043,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u63 Z3247 63),Z6707,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z3547,Z7020,(R u82 (R u65 Z71 65) 82)⟩,⟨(R u84 (R u82 Z1000 82) 84),(R Z4959 u76 76),(R u84 (R u82 Z1000 82) 84),(R u84 (R u82 Z1000 82) 84)⟩,⟨Z2064,(R Z5585 u90 90),Z2064,Z2064⟩,⟨(R u113 Z2744 113),Z6282,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u15 Z309 15),Z3758,(R Z7313 u88 88),(R u15 Z309 15)⟩,⟨(R u28 Z1289 28),(R Z5086 u86 86),(R u28 Z1289 28),(R u28 Z1289 28)⟩,⟨(R Z2183 u110 110),(R (R Z5772 u36 36) u100 100),(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨(R u113 Z2940 113),Z6440,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z492,(R (R Z4513 u36 36) u100 100),(R Z7546 u88 88),Z492⟩,⟨Z1516,(R (R Z5332 u86 86) u90 90),Z1516,Z1516⟩,⟨(R Z2342 u110 110),Z5930,(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨(R Z3118 u128 128),Z6619,(R Z3118 u128 128),(R Z3118 u128 128)⟩⟩,⟨⟨Z714,Z4836,(R Z7845 u110 110),Z714⟩,⟨(R Z1892 u38 38),(R Z5428 u90 90),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨Z2541,Z6075,Z2541,Z2541⟩,⟨(R u63 Z3269 63),Z6747,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨Z141,Z3632,(R Z7085 u88 88),Z141⟩,⟨Z1079,(R (R Z4978 u76 76) u90 90),Z1079,Z1079⟩,⟨Z2108,Z5639,Z2108,Z2108⟩,⟨(R Z2801 u86 86),Z6319,(R Z2801 u86 86),(R Z2801 u86 86)⟩⟩,⟨⟨Z359,Z3800,(R Z7410 u88 88),Z359⟩,⟨(R Z1389 u92 92),Z5134,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2217,(R (R Z5788 u36 36) u100 100),Z2217,Z2217⟩,⟨Z2981,Z6534,Z2981,Z2981⟩⟩,⟨⟨(R u79 Z551 79),(R (R Z4737 u76 76) u90 90),(R (R Z7562 u88 88) u110 110),(R u79 Z551 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5355 u86 86),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R Z2370 u38 38),Z5978,(R Z2370 u38 38),(R Z2370 u38 38)⟩,⟨(R u127 Z3164 127),Z6646,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z743 79),Z4877,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u102 Z1956 102),(R (R Z5470 u36 36) u100 100),(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R u113 (R u82 Z2577 82) 113),Z6106,(R u113 (R u82 Z2577 82) 113),(R u113 (R u82 Z2577 82) 113)⟩,⟨Z3353,Z6841,Z3353,Z3353⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3420,Z6900,(R u1 Z15 1)⟩,⟨(R u15 Z765 15),(R Z4910 u76 76),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z2002,(R Z5531 u90 90),Z2002,Z2002⟩,⟨Z2652,Z6148,Z2652,Z2652⟩⟩,⟨⟨(R u65 Z221 65),Z3686,Z7127,(R u65 Z221 65)⟩,⟨(R Z1179 u88 88),(R (R (R Z5017 u36 36) u76 76) u100 100),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2141,(R (R Z5714 u36 36) u100 100),Z2141,Z2141⟩,⟨Z2870,(R Z6374 u88 88),Z2870,Z2870⟩⟩,⟨⟨(R Z404 u88 88),Z3863,(R Z7514 u88 88),(R Z404 u88 88)⟩,⟨Z1478,Z5168,Z1478,Z1478⟩,⟨Z2255,Z5839,Z2255,Z2255⟩,⟨(R u63 Z3019 63),Z6564,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4786 u86 86),(R Z7719 u110 110),(R u15 Z634 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R (R Z5381 u36 36) u86 86) u100 100),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2478,Z6020,Z2478,Z2478⟩,⟨(R (R Z3224 u110 110) u128 128),Z6687,(R (R Z3224 u110 110) u128 128),(R (R Z3224 u110 110) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3505,(R Z6958 u88 88),(R u1 Z40 1)⟩,⟨Z917,(R (R Z4946 u76 76) u86 86),Z917,Z917⟩,⟨Z2039,(R Z5560 u90 90),Z2039,Z2039⟩,⟨(R u49 Z2701 49),Z6242,(R u49 Z2701 49),(R u49 Z2701 49)⟩⟩,⟨⟨(R Z272 u38 38),Z3724,Z7165,(R Z272 u38 38)⟩,⟨Z1236,(R Z5052 u76 76),Z1236,Z1236⟩,⟨Z2159,Z5752,Z2159,Z2159⟩,⟨Z2897,(R Z6398 u88 88),Z2897,Z2897⟩⟩,⟨⟨(R u65 Z452 65),Z4037,(R Z7530 u88 88),(R u65 Z452 65)⟩,⟨Z1504,(R (R Z5313 u86 86) u90 90),Z1504,Z1504⟩,⟨(R (R Z2294 u76 76) u100 100),Z5859,(R (R Z2294 u76 76) u100 100),(R (R Z2294 u76 76) u100 100)⟩,⟨Z3071,Z6599,Z3071,Z3071⟩⟩,⟨⟨Z691,Z4812,(R Z7763 u110 110),Z691⟩,⟨(R Z1788 u36 36),(R Z5411 u86 86),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u49 Z2521 49),Z6052,(R u49 Z2521 49),(R u49 Z2521 49)⟩,⟨(R u127 Z3256 127),Z6713,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3561,Z7034,(R u1 Z92 1)⟩,⟨Z1025,(R Z4964 u76 76),Z1025,Z1025⟩,⟨(R u102 Z2071 102),Z5604,(R u102 Z2071 102),(R u102 Z2071 102)⟩,⟨(R Z2774 u38 38),Z6288,(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨(R u79 Z328 79),Z3762,(R Z7319 u88 88),(R u79 Z328 79)⟩,⟨Z1295,(R (R Z5092 u36 36) u100 100),Z1295,Z1295⟩,⟨(R Z2187 u110 110),(R (R Z5776 u36 36) u100 100),(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨(R u113 Z2952 113),Z6496,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R (R Z508 u76 76) u90 90),(R (R Z4583 u36 36) u100 100),(R Z7550 u88 88),(R (R Z508 u76 76) u90 90)⟩,⟨Z1520,(R (R Z5337 u86 86) u90 90),Z1520,Z1520⟩,⟨Z2347,Z5955,Z2347,Z2347⟩,⟨(R (R Z3123 u92 92) u128 128),Z6624,(R (R Z3123 u92 92) u128 128),(R (R Z3123 u92 92) u128 128)⟩⟩,⟨⟨(R Z721 u110 110),Z4855,(R Z721 u110 110),(R Z721 u110 110)⟩,⟨Z1897,Z5441,Z1897,Z1897⟩,⟨(R u49 Z2546 49),Z6083,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u63 Z3274 63),(R Z6795 u88 88),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3639,(R Z7090 u88 88),(R Z163 u36 36)⟩,⟨Z1086,(R Z4984 u76 76),Z1086,Z1086⟩,⟨Z2113,Z5656,Z2113,Z2113⟩,⟨(R u63 Z2824 63),Z6332,(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨Z369,Z3814,Z7441,Z369⟩,⟨(R u28 Z1395 28),Z5141,(R u28 Z1395 28),(R u28 Z1395 28)⟩,⟨Z2224,Z5820,Z2224,Z2224⟩,⟨Z2989,Z6539,Z2989,Z2989⟩⟩,⟨⟨(R Z562 u76 76),(R (R (R Z4741 u36 36) u76 76) u100 100),(R Z7566 u88 88),(R Z562 u76 76)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5361 u86 86),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2401,Z5992,Z2401,Z2401⟩,⟨Z3177,Z6652,Z3177,Z3177⟩⟩,⟨⟨(R u79 Z747 79),Z4885,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u102 Z1963 102),Z5489,(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨(R u49 Z2597 49),(R Z6115 u88 88),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3372,Z6864,Z3372,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3455,Z6935,(R u65 Z21 65)⟩,⟨(R u79 Z786 79),(R Z4917 u76 76),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z2009,(R Z5538 u90 90),Z2009,Z2009⟩,⟨(R (R Z2671 u20 20) u36 36),(R Z6156 u110 110),(R (R Z2671 u20 20) u36 36),(R (R Z2671 u20 20) u36 36)⟩⟩,⟨⟨(R u65 Z232 65),Z3692,(R Z7133 u110 110),(R u65 Z232 65)⟩,⟨Z1185,(R Z5029 u76 76),Z1185,Z1185⟩,⟨Z2145,Z5727,Z2145,Z2145⟩,⟨Z2874,(R Z6380 u88 88),Z2874,Z2874⟩⟩,⟨⟨(R u1 Z415 1),Z3874,(R (R Z7518 u88 88) u110 110),(R u1 Z415 1)⟩,⟨Z1482,Z5175,Z1482,Z1482⟩,⟨(R Z2264 u36 36),Z5845,(R Z2264 u36 36),(R Z2264 u36 36)⟩,⟨(R u63 Z3031 63),Z6570,(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u79 Z648 79),(R Z4794 u86 86),Z7730,(R u79 Z648 79)⟩,⟨(R (R Z1735 u36 36) u38 38),(R Z5395 u86 86),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R (R Z2503 u110 110) u128 128),Z6027,(R (R Z2503 u110 110) u128 128),(R (R Z2503 u110 110) u128 128)⟩,⟨(R (R Z3229 u110 110) u128 128),(R Z6695 u110 110),(R (R Z3229 u110 110) u128 128),(R (R Z3229 u110 110) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3524,Z6985,(R u65 Z63 65)⟩,⟨(R u84 Z949 84),(R (R Z4950 u76 76) u86 86),(R u84 Z949 84),(R u84 Z949 84)⟩,⟨(R (R Z2052 u36 36) u38 38),(R Z5568 u90 90),(R (R Z2052 u36 36) u38 38),(R (R Z2052 u36 36) u38 38)⟩,⟨(R u49 Z2719 49),Z6256,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u102 Z282 102),Z3729,(R Z7169 u110 110),(R u102 Z282 102)⟩,⟨Z1273,(R Z5056 u76 76),Z1273,Z1273⟩,⟨Z2166,(R (R Z5764 u36 36) u100 100),Z2166,Z2166⟩,⟨(R (R Z2910 u88 88) u128 128),Z6410,(R (R Z2910 u88 88) u128 128),(R (R Z2910 u88 88) u128 128)⟩⟩,⟨⟨Z472,(R Z4064 u76 76),(R Z7536 u88 88),Z472⟩,⟨Z1508,(R Z5323 u86 86),Z1508,Z1508⟩,⟨Z2302,Z5867,Z2302,Z2302⟩,⟨(R u28 Z3086 28),Z6604,(R u28 Z3086 28),(R u28 Z3086 28)⟩⟩,⟨⟨Z696,(R (R (R Z4816 u36 36) u90 90) u100 100),Z7824,Z696⟩,⟨Z1809,(R Z5416 u86 86),Z1809,Z1809⟩,⟨(R u113 Z2526 113),Z6064,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3260 127),Z6721,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3613,Z7067,(R u65 Z117 65)⟩,⟨Z1063,(R (R Z4968 u76 76) u90 90),Z1063,Z1063⟩,⟨Z2083,(R (R Z5610 u36 36) u100 100),Z2083,Z2083⟩,⟨(R Z2779 u38 38),(R Z6294 u88 88),(R Z2779 u38 38),(R Z2779 u38 38)⟩⟩,⟨⟨(R u79 Z340 79),Z3767,Z7355,(R u79 Z340 79)⟩,⟨(R u28 Z1304 28),(R (R (R Z5105 u36 36) u90 90) u100 100),(R u28 Z1304 28),(R u28 Z1304 28)⟩,⟨Z2193,(R (R Z5780 u36 36) u100 100),Z2193,Z2193⟩,⟨(R u113 Z2958 113),Z6512,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z512,Z4660,(R Z7554 u88 88),Z512⟩,⟨Z1542,(R Z5345 u86 86),Z1542,Z1542⟩,⟨Z2354,Z5960,Z2354,Z2354⟩,⟨(R u63 Z3137 63),Z6632,(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u15 Z728 15),(R (R Z4860 u36 36) u100 100),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u102 Z1905 102),Z5461,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u113 Z2569 113),Z6090,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3320,(R Z6801 u88 88),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R (R Z167 u20 20) u36 36),Z3645,(R Z7094 u88 88),(R (R Z167 u20 20) u36 36)⟩,⟨Z1096,(R (R (R Z4992 u36 36) u76 76) u100 100),Z1096,Z1096⟩,⟨Z2121,(R (R Z5665 u36 36) u100 100),Z2121,Z2121⟩,⟨(R u127 Z2840 127),Z6340,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨Z378,Z3826,Z7486,Z378⟩,⟨(R u28 Z1401 28),Z5146,(R u28 Z1401 28),(R u28 Z1401 28)⟩,⟨Z2237,Z5824,Z2237,Z2237⟩,⟨Z2994,Z6547,Z2994,Z2994⟩⟩,⟨⟨(R u28 Z579 28),(R Z4748 u76 76),Z7596,(R u28 Z579 28)⟩,⟨(R u28 Z1617 28),(R Z5366 u86 86),(R u28 Z1617 28),(R u28 Z1617 28)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z5999,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3195,(R Z6660 u110 110),Z3195,Z3195⟩⟩,⟨⟨(R u79 Z751 79),Z4890,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R (R u102 Z1972 102) u110 110),Z5506,(R (R u102 Z1972 102) u110 110),(R (R u102 Z1972 102) u110 110)⟩,⟨(R u49 Z2610 49),Z6127,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3380,Z6876,Z3380,Z3380⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3399,Z6891,(R u1 Z4 1)⟩,⟨Z758,Z4899,Z758,Z758⟩,⟨Z1977,(R Z5514 u90 90),Z1977,Z1977⟩,⟨(R u113 Z2632 113),Z6135,(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨(R u1 Z199 1),Z3663,Z7120,(R u1 Z199 1)⟩,⟨Z1154,(R Z5009 u76 76),Z1154,Z1154⟩,⟨Z2134,Z5688,Z2134,Z2134⟩,⟨(R u127 Z2850 127),(R Z6362 u88 88),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨Z392,Z3842,(R Z7496 u88 88),Z392⟩,⟨(R u28 Z1413 28),(R (R Z5152 u36 36) u100 100),(R u28 Z1413 28),(R u28 Z1413 28)⟩,⟨Z2243,Z5831,Z2243,Z2243⟩,⟨Z3008,(R Z6555 u110 110),Z3008,Z3008⟩⟩,⟨⟨Z587,Z4757,(R Z7693 u110 110),Z587⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5372 u86 86),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2454,Z6008,Z2454,Z2454⟩,⟨Z3201,Z6671,Z3201,Z3201⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3463,(R Z6950 u88 88),(R u65 Z28 65)⟩,⟨(R u79 Z794 79),(R (R (R Z4938 u76 76) u86 86) u90 90),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z2024,(R (R (R Z5544 u36 36) u90 90) u100 100),Z2024,Z2024⟩,⟨(R u84 Z2682 84),Z6165,(R u84 Z2682 84),(R u84 Z2682 84)⟩⟩,⟨⟨Z244,Z3701,Z7153,Z244⟩,⟨Z1196,(R Z5038 u76 76),Z1196,Z1196⟩,⟨Z2150,Z5736,Z2150,Z2150⟩,⟨Z2882,(R Z6389 u88 88),Z2882,Z2882⟩⟩,⟨⟨(R u65 Z437 65),Z3881,(R Z7523 u88 88),(R u65 Z437 65)⟩,⟨Z1496,Z5183,Z1496,Z1496⟩,⟨Z2274,Z5850,Z2274,Z2274⟩,⟨(R u127 Z3050 127),(R Z6587 u110 110),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u79 Z660 79),(R Z4799 u90 90),Z7752,(R u79 Z660 79)⟩,⟨(R Z1762 u100 100),(R Z5401 u86 86),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u49 Z2511 49),Z6039,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u63 Z3239 63),Z6703,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3542,(R Z6997 u110 110),(R u65 Z68 65)⟩,⟨Z961,(R Z4955 u76 76),Z961,Z961⟩,⟨(R u102 Z2058 102),(R Z5580 u90 90),(R u102 Z2058 102),(R u102 Z2058 102)⟩,⟨(R u113 Z2738 113),Z6276,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R Z294 u86 86),Z3746,(R Z7309 u88 88),(R Z294 u86 86)⟩,⟨(R (R Z1283 u81 81) u90 90),(R Z5081 u86 86),(R (R Z1283 u81 81) u90 90),(R (R Z1283 u81 81) u90 90)⟩,⟨Z2177,(R (R Z5769 u36 36) u100 100),Z2177,Z2177⟩,⟨(R u49 Z2926 49),Z6432,(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨Z483,(R (R (R Z4276 u36 36) u86 86) u100 100),(R (R Z7542 u88 88) u110 110),Z483⟩,⟨Z1513,(R (R Z5328 u86 86) u90 90),Z1513,Z1513⟩,⟨Z2319,(R Z5899 u88 88),Z2319,Z2319⟩,⟨Z3100,(R Z6615 u110 110),Z3100,Z3100⟩⟩,⟨⟨Z708,Z4827,(R Z7837 u110 110),Z708⟩,⟨Z1817,(R Z5423 u90 90),Z1817,Z1817⟩,⟨(R u113 Z2534 113),Z6071,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u63 Z3266 63),Z6739,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3618,Z7081,(R u65 Z129 65)⟩,⟨(R (R Z1074 u81 81) u86 86),(R (R Z4975 u76 76) u90 90),(R (R Z1074 u81 81) u86 86),(R (R Z1074 u81 81) u86 86)⟩,⟨Z2104,Z5627,Z2104,Z2104⟩,⟨(R u102 Z2791 102),Z6314,(R u102 Z2791 102),(R u102 Z2791 102)⟩⟩,⟨⟨Z349,Z3794,(R (R Z7407 u88 88) u110 110),Z349⟩,⟨Z1381,(R (R Z5128 u36 36) u100 100),Z1381,Z1381⟩,⟨Z2211,(R (R Z5785 u36 36) u100 100),Z2211,Z2211⟩,⟨Z2972,Z6527,Z2972,Z2972⟩⟩,⟨⟨(R u15 Z524 15),(R Z4733 u76 76),(R Z7559 u88 88),(R u15 Z524 15)⟩,⟨(R (R Z1552 u86 86) u90 90),(R Z5351 u86 86),(R (R Z1552 u86 86) u90 90),(R (R Z1552 u86 86) u90 90)⟩,⟨Z2364,(R Z5974 u88 88),Z2364,Z2364⟩,⟨(R u127 Z3154 127),Z6642,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u15 Z735 15),(R (R Z4865 u36 36) u100 100),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u102 Z1951 102),(R (R Z5467 u36 36) u100 100),(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨(R u113 (R u82 Z2574 82) 113),Z6096,(R u113 (R u82 Z2574 82) 113),(R u113 (R u82 Z2574 82) 113)⟩,⟨Z3328,Z6832,Z3328,Z3328⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3413,(R Z6897 u110 110),(R u1 Z8 1)⟩,⟨(R u15 Z762 15),(R (R Z4905 u76 76) u86 86),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1989,(R (R (R Z5522 u36 36) u90 90) u100 100),Z1989,Z1989⟩,⟨(R u113 Z2636 113),Z6143,(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R u1 Z211 1),Z3670,(R Z7124 u110 110),(R u1 Z211 1)⟩,⟨Z1171,(R (R (R Z5014 u36 36) u76 76) u100 100),Z1171,Z1171⟩,⟨Z2138,(R (R Z5711 u36 36) u100 100),Z2138,Z2138⟩,⟨Z2860,(R Z6367 u88 88),Z2860,Z2860⟩⟩,⟨⟨Z401,Z3854,(R Z7500 u88 88),Z401⟩,⟨Z1469,(R (R Z5156 u36 36) u100 100),Z1469,Z1469⟩,⟨Z2249,Z5836,Z2249,Z2249⟩,⟨(R Z3015 u90 90),Z6560,(R Z3015 u90 90),(R Z3015 u90 90)⟩⟩,⟨⟨(R u15 Z621 15),Z4766,(R Z7714 u110 110),(R u15 Z621 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R (R Z5378 u36 36) u86 86) u100 100),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2468,(R Z6016 u110 110),Z2468,Z2468⟩,⟨Z3210,Z6680,Z3210,Z3210⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3498,(R (R Z6955 u88 88) u110 110),(R u1 Z36 1)⟩,⟨(R u49 (R u1 Z831 1) 49),(R (R (R (R Z4942 u36 36) u76 76) u86 86) u100 100),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2029,(R (R (R Z5549 u36 36) u90 90) u100 100),Z2029,Z2029⟩,⟨(R u84 Z2691 84),Z6234,(R u84 Z2691 84),(R u84 Z2691 84)⟩⟩,⟨⟨(R Z269 u38 38),Z3719,(R Z7159 u110 110),(R Z269 u38 38)⟩,⟨(R Z1205 u20 20),(R Z5049 u76 76),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2154,Z5748,Z2154,Z2154⟩,⟨Z2886,(R Z6394 u88 88),Z2886,Z2886⟩⟩,⟨⟨(R u65 Z447 65),Z3886,(R (R Z7527 u88 88) u110 110),(R u65 Z447 65)⟩,⟨Z1501,Z5188,Z1501,Z1501⟩,⟨(R Z2291 u76 76),Z5855,(R Z2291 u76 76),(R Z2291 u76 76)⟩,⟨(R u127 Z3061 127),Z6594,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z688,Z4809,Z7758,Z688⟩,⟨Z1785,(R Z5407 u86 86),Z1785,Z1785⟩,⟨(R u49 Z2516 49),(R Z6046 u88 88),(R u49 Z2516 49),(R u49 Z2516 49)⟩,⟨(R u127 Z3253 127),Z6708,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨Z88,Z3551,Z7021,Z88⟩,⟨(R u84 Z1006 84),(R Z4961 u76 76),(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨Z2065,Z5591,Z2065,Z2065⟩,⟨(R u113 Z2745 113),Z6284,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u15 Z315 15),Z3759,(R Z7315 u88 88),(R u15 Z315 15)⟩,⟨(R u28 Z1291 28),(R Z5087 u86 86),(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨(R Z2184 u110 110),(R (R Z5773 u36 36) u100 100),(R Z2184 u110 110),(R Z2184 u110 110)⟩,⟨(R u113 Z2943 113),Z6447,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z503,(R (R Z4515 u36 36) u100 100),(R Z7547 u88 88),Z503⟩,⟨Z1517,(R (R Z5333 u86 86) u90 90),Z1517,Z1517⟩,⟨(R Z2343 u110 110),(R Z5938 u110 110),(R Z2343 u110 110),(R Z2343 u110 110)⟩,⟨(R (R Z3119 u92 92) u128 128),Z6620,(R (R Z3119 u92 92) u128 128),(R (R Z3119 u92 92) u128 128)⟩⟩,⟨⟨Z718,Z4847,(R Z7850 u110 110),Z718⟩,⟨(R Z1893 u38 38),Z5432,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u49 Z2542 49),Z6076,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u63 Z3270 63),(R Z6765 u88 88),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨Z146,Z3633,(R Z7086 u88 88),Z146⟩,⟨Z1080,(R Z4980 u76 76),Z1080,Z1080⟩,⟨Z2109,Z5650,Z2109,Z2109⟩,⟨Z2806,Z6322,Z2806,Z2806⟩⟩,⟨⟨Z364,Z3810,Z7422,Z364⟩,⟨(R Z1390 u92 92),Z5135,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2218,Z5817,Z2218,Z2218⟩,⟨Z2984,Z6535,Z2984,Z2984⟩⟩,⟨⟨(R u79 Z555 79),(R Z4738 u76 76),(R (R Z7563 u88 88) u110 110),(R u79 Z555 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5356 u86 86),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R Z2372 u38 38),Z5980,(R Z2372 u38 38),(R Z2372 u38 38)⟩,⟨(R u127 Z3165 127),Z6647,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z744 79),Z4880,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u102 Z1957 102),(R (R Z5471 u36 36) u100 100),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨Z2594,Z6108,Z2594,Z2594⟩,⟨Z3355,Z6842,Z3355,Z3355⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3434,(R Z6918 u88 88),(R u1 Z18 1)⟩,⟨(R u15 Z766 15),(R (R (R Z4911 u36 36) u76 76) u100 100),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z2004,(R (R (R Z5532 u36 36) u90 90) u100 100),Z2004,Z2004⟩,⟨(R Z2668 u36 36),Z6151,(R Z2668 u36 36),(R Z2668 u36 36)⟩⟩,⟨⟨(R u65 Z225 65),Z3689,Z7130,(R u65 Z225 65)⟩,⟨(R Z1180 u88 88),(R (R (R Z5018 u36 36) u76 76) u100 100),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2142,(R (R Z5715 u36 36) u100 100),Z2142,Z2142⟩,⟨Z2871,(R Z6375 u88 88),Z2871,Z2871⟩⟩,⟨⟨(R Z405 u88 88),Z3866,(R Z7515 u88 88),(R Z405 u88 88)⟩,⟨Z1479,Z5169,Z1479,Z1479⟩,⟨Z2258,Z5841,Z2258,Z2258⟩,⟨(R u63 Z3024 63),Z6566,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u79 Z645 79),(R Z4788 u86 86),(R Z7723 u110 110),(R u79 Z645 79)⟩,⟨Z1712,(R Z5390 u86 86),Z1712,Z1712⟩,⟨Z2479,Z6022,Z2479,Z2479⟩,⟨(R Z3225 u128 128),Z6688,(R Z3225 u128 128),(R Z3225 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3506,Z6970,(R u1 Z42 1)⟩,⟨(R Z940 u20 20),(R (R Z4947 u76 76) u86 86),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z2040,(R Z5562 u90 90),Z2040,Z2040⟩,⟨(R u49 Z2705 49),Z6244,(R u49 Z2705 49),(R u49 Z2705 49)⟩⟩,⟨⟨(R Z273 u38 38),Z3725,Z7166,(R Z273 u38 38)⟩,⟨Z1254,(R Z5053 u76 76),Z1254,Z1254⟩,⟨Z2162,(R (R Z5761 u36 36) u100 100),Z2162,Z2162⟩,⟨(R Z2906 u128 128),(R Z6399 u88 88),(R Z2906 u128 128),(R Z2906 u128 128)⟩⟩,⟨⟨Z459,Z4039,(R Z7532 u88 88),Z459⟩,⟨Z1505,(R Z5316 u86 86),Z1505,Z1505⟩,⟨Z2295,Z5863,Z2295,Z2295⟩,⟨(R u28 Z3075 28),Z6600,(R u28 Z3075 28),(R u28 Z3075 28)⟩⟩,⟨⟨Z692,(R Z4813 u90 90),(R Z7765 u110 110),Z692⟩,⟨(R Z1789 u36 36),(R Z5413 u86 86),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u49 Z2522 49),Z6059,(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨(R u127 Z3257 127),Z6716,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3589,(R Z7054 u88 88),(R u1 Z104 1)⟩,⟨Z1046,(R Z4965 u76 76),Z1046,Z1046⟩,⟨(R u102 Z2072 102),Z5605,(R u102 Z2072 102),(R u102 Z2072 102)⟩,⟨(R Z2776 u38 38),Z6290,(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨(R u79 Z331 79),Z3763,Z7331,(R u79 Z331 79)⟩,⟨Z1298,Z5100,Z1298,Z1298⟩,⟨(R Z2188 u110 110),(R (R Z5777 u36 36) u100 100),(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨(R u113 Z2953 113),Z6503,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),(R (R Z4585 u36 36) u100 100),(R Z7551 u88 88),(R (R Z509 u76 76) u90 90)⟩,⟨Z1529,(R (R Z5339 u86 86) u90 90),Z1529,Z1529⟩,⟨Z2349,Z5956,Z2349,Z2349⟩,⟨Z3124,Z6627,Z3124,Z3124⟩⟩,⟨⟨(R Z722 u110 110),Z4856,(R Z722 u110 110),(R Z722 u110 110)⟩,⟨(R u102 Z1899 102),Z5452,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u49 Z2547 49),Z6084,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3317,(R Z6796 u88 88),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z3641,(R (R Z7091 u88 88) u110 110),(R (R Z164 u20 20) u36 36)⟩,⟨Z1090,(R Z4988 u76 76),Z1090,Z1090⟩,⟨Z2115,Z5658,Z2115,Z2115⟩,⟨(R u63 Z2826 63),(R Z6335 u110 110),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨Z370,Z3816,Z7442,Z370⟩,⟨(R u28 Z1397 28),Z5143,(R u28 Z1397 28),(R u28 Z1397 28)⟩,⟨Z2225,Z5821,Z2225,Z2225⟩,⟨Z2990,Z6540,Z2990,Z2990⟩⟩,⟨⟨Z567,(R Z4743 u76 76),Z7578,Z567⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5362 u86 86),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z5994,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3185,Z6655,Z3185,Z3185⟩⟩,⟨⟨(R u79 Z748 79),Z4886,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u102 Z1966 102),Z5495,(R u102 Z1966 102),(R u102 Z1966 102)⟩,⟨(R u49 Z2598 49),(R Z6116 u88 88),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3373,Z6868,Z3373,Z3373⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3456,Z6944,(R u65 Z23 65)⟩,⟨(R u79 Z787 79),(R Z4918 u76 76),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z2010,(R Z5539 u90 90),Z2010,Z2010⟩,⟨(R (R Z2672 u20 20) u36 36),Z6159,(R (R Z2672 u20 20) u36 36),(R (R Z2672 u20 20) u36 36)⟩⟩,⟨⟨(R u65 Z233 65),Z3694,Z7136,(R u65 Z233 65)⟩,⟨Z1186,(R Z5030 u76 76),Z1186,Z1186⟩,⟨Z2146,Z5728,Z2146,Z2146⟩,⟨Z2875,(R Z6382 u88 88),Z2875,Z2875⟩⟩,⟨⟨(R u1 Z424 1),Z3875,(R Z7519 u88 88),(R u1 Z424 1)⟩,⟨Z1491,Z5176,Z1491,Z1491⟩,⟨Z2265,Z5846,Z2265,Z2265⟩,⟨(R u63 Z3036 63),Z6571,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u79 Z656 79),(R Z4795 u86 86),Z7731,(R u79 Z656 79)⟩,⟨(R Z1736 u36 36),(R Z5397 u86 86),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R (R Z2504 u110 110) u128 128),Z6028,(R (R Z2504 u110 110) u128 128),(R (R Z2504 u110 110) u128 128)⟩,⟨(R u63 Z3232 63),(R Z6696 u110 110),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z3525,Z6987,(R u82 (R u65 Z64 65) 82)⟩,⟨(R u84 Z950 84),(R (R Z4951 u76 76) u86 86),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R (R Z2053 u36 36) u38 38),(R Z5569 u90 90),(R (R Z2053 u36 36) u38 38),(R (R Z2053 u36 36) u38 38)⟩,⟨(R u113 Z2727 113),Z6260,(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨Z284,Z3735,Z7171,Z284⟩,⟨Z1274,(R (R Z5074 u86 86) u90 90),Z1274,Z1274⟩,⟨Z2170,(R (R Z5765 u36 36) u100 100),Z2170,Z2170⟩,⟨(R (R Z2911 u88 88) u128 128),Z6412,(R (R Z2911 u88 88) u128 128),(R (R Z2911 u88 88) u128 128)⟩⟩,⟨⟨Z475,(R (R (R Z4081 u36 36) u76 76) u100 100),(R Z7537 u88 88),Z475⟩,⟨Z1509,(R Z5324 u86 86),Z1509,Z1509⟩,⟨Z2303,Z5869,Z2303,Z2303⟩,⟨(R u28 Z3087 28),Z6607,(R u28 Z3087 28),(R u28 Z3087 28)⟩⟩,⟨⟨Z697,(R Z4818 u90 90),Z7826,Z697⟩,⟨(R Z1812 u100 100),(R Z5417 u86 86),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u113 Z2527 113),Z6066,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3261 127),Z6722,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3614,(R Z7068 u88 88),(R u65 Z118 65)⟩,⟨Z1064,(R (R (R (R Z4969 u36 36) u76 76) u90 90) u100 100),Z1064,Z1064⟩,⟨Z2084,(R (R Z5613 u36 36) u100 100),Z2084,Z2084⟩,⟨Z2781,(R Z6295 u88 88),Z2781,Z2781⟩⟩,⟨⟨(R u79 Z341 79),Z3769,(R Z7398 u88 88),(R u79 Z341 79)⟩,⟨Z1307,(R Z5108 u90 90),Z1307,Z1307⟩,⟨Z2197,(R (R Z5781 u36 36) u100 100),Z2197,Z2197⟩,⟨Z2961,(R Z6519 u110 110),Z2961,Z2961⟩⟩,⟨⟨(R u15 Z513 15),Z4665,(R Z7555 u88 88),(R u15 Z513 15)⟩,⟨(R (R Z1547 u86 86) u90 90),(R Z5347 u86 86),(R (R Z1547 u86 86) u90 90),(R (R Z1547 u86 86) u90 90)⟩,⟨Z2355,Z5966,Z2355,Z2355⟩,⟨(R u63 Z3140 63),Z6635,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u15 Z730 15),(R (R Z4861 u36 36) u100 100),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u102 Z1906 102),Z5462,(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u113 Z2570 113),Z6091,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3324,(R (R Z6802 u88 88) u110 110),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u84 Z173 84),Z3647,Z7096,(R u84 Z173 84)⟩,⟨(R Z1102 u18 18),(R Z4995 u76 76),(R Z1102 u18 18),(R Z1102 u18 18)⟩,⟨Z2125,(R (R Z5668 u36 36) u100 100),Z2125,Z2125⟩,⟨(R u127 Z2841 127),Z6342,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨Z380,Z3829,Z7488,Z380⟩,⟨(R u28 Z1404 28),Z5147,(R u28 Z1404 28),(R u28 Z1404 28)⟩,⟨Z2238,Z5825,Z2238,Z2238⟩,⟨Z2997,Z6548,Z2997,Z2997⟩⟩,⟨⟨Z580,(R Z4749 u76 76),Z7611,Z580⟩,⟨Z1630,(R Z5368 u86 86),Z1630,Z1630⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6000,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3196,Z6663,Z3196,Z3196⟩⟩,⟨⟨(R u79 Z753 79),Z4891,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u102 Z1973 102),Z5507,(R u102 Z1973 102),(R u102 Z1973 102)⟩,⟨(R u113 Z2621 113),Z6128,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3393,(R Z6880 u110 110),Z3393,Z3393⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3403,Z6892,(R u1 Z5 1)⟩,⟨(R u15 Z759 15),Z4901,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1978,(R Z5518 u90 90),Z1978,Z1978⟩,⟨(R u113 Z2633 113),Z6136,(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3665,Z7121,(R u1 Z200 1)⟩,⟨Z1155,(R Z5010 u76 76),Z1155,Z1155⟩,⟨Z2135,Z5694,Z2135,Z2135⟩,⟨(R u127 Z2852 127),(R Z6363 u88 88),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨Z394,Z3847,(R (R Z7497 u88 88) u110 110),Z394⟩,⟨Z1447,(R (R Z5153 u36 36) u100 100),Z1447,Z1447⟩,⟨Z2245,Z5833,Z2245,Z2245⟩,⟨Z3012,(R Z6556 u110 110),Z3012,Z3012⟩⟩,⟨⟨Z618,(R (R Z4758 u36 36) u100 100),Z7696,Z618⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R (R Z5374 u36 36) u86 86) u100 100),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2465,Z6011,Z2465,Z2465⟩,⟨Z3202,Z6672,Z3202,Z3202⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3464,(R Z6952 u88 88),(R u65 Z32 65)⟩,⟨(R Z810 u76 76),(R (R Z4939 u76 76) u86 86),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z2025,(R (R (R Z5546 u36 36) u90 90) u100 100),Z2025,Z2025⟩,⟨Z2684,Z6166,Z2684,Z2684⟩⟩,⟨⟨Z247,Z3703,(R Z7154 u110 110),Z247⟩,⟨Z1197,(R Z5043 u76 76),Z1197,Z1197⟩,⟨Z2151,Z5737,Z2151,Z2151⟩,⟨Z2883,(R Z6390 u88 88),Z2883,Z2883⟩⟩,⟨⟨(R u65 Z440 65),Z3882,(R Z7524 u88 88),(R u65 Z440 65)⟩,⟨Z1497,Z5185,Z1497,Z1497⟩,⟨Z2280,Z5851,Z2280,Z2280⟩,⟨(R u127 Z3051 127),(R Z6588 u110 110),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z671,Z4800,Z7754,Z671⟩,⟨Z1765,(R Z5402 u86 86),Z1765,Z1765⟩,⟨(R u49 Z2513 49),Z6040,(R u49 Z2513 49),(R u49 Z2513 49)⟩,⟨(R u63 Z3241 63),Z6704,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z3543,Z7017,(R u82 (R u65 Z69 65) 82)⟩,⟨(R Z969 u81 81),(R (R (R Z4956 u36 36) u76 76) u100 100),(R Z969 u81 81),(R Z969 u81 81)⟩,⟨(R u102 Z2059 102),(R Z5581 u90 90),(R u102 Z2059 102),(R u102 Z2059 102)⟩,⟨(R u113 Z2739 113),(R Z6279 u110 110),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨Z300,Z3747,(R Z7310 u88 88),Z300⟩,⟨(R (R Z1285 u81 81) u90 90),(R Z5083 u86 86),(R (R Z1285 u81 81) u90 90),(R (R Z1285 u81 81) u90 90)⟩,⟨Z2178,(R (R Z5770 u36 36) u100 100),Z2178,Z2178⟩,⟨(R u49 Z2929 49),(R Z6436 u110 110),(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨Z484,(R Z4308 u86 86),(R Z7544 u88 88),Z484⟩,⟨Z1514,(R (R Z5329 u86 86) u90 90),Z1514,Z1514⟩,⟨Z2338,Z5915,Z2338,Z2338⟩,⟨Z3105,(R Z6616 u110 110),Z3105,Z3105⟩⟩,⟨⟨Z709,(R (R Z4828 u36 36) u100 100),(R Z7839 u110 110),Z709⟩,⟨Z1871,(R Z5426 u90 90),Z1871,Z1871⟩,⟨(R u113 Z2537 113),Z6072,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u63 Z3267 63),(R Z6744 u110 110),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3619,(R Z7082 u88 88),(R u65 Z130 65)⟩,⟨(R Z1075 u81 81),(R (R Z4976 u76 76) u90 90),(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨Z2105,Z5632,Z2105,Z2105⟩,⟨(R u102 Z2793 102),Z6316,(R u102 Z2793 102),(R u102 Z2793 102)⟩⟩,⟨⟨Z353,Z3795,(R Z7408 u88 88),Z353⟩,⟨Z1382,Z5130,Z1382,Z1382⟩,⟨Z2212,(R (R Z5786 u36 36) u100 100),Z2212,Z2212⟩,⟨Z2977,Z6528,Z2977,Z2977⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z4735 u76 76) u86 86),(R Z7560 u88 88),(R u15 Z531 15)⟩,⟨Z1553,(R Z5352 u86 86),Z1553,Z1553⟩,⟨Z2367,(R Z5975 u88 88),Z2367,Z2367⟩,⟨(R u127 Z3162 127),Z6643,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u15 Z741 15),(R (R Z4866 u36 36) u100 100),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u102 Z1953 102),(R (R Z5468 u36 36) u100 100),(R u102 Z1953 102),(R u102 Z1953 102)⟩,⟨(R u113 Z2575 113),Z6099,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3351,Z6834,Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3417,Z6898,(R u1 Z9 1)⟩,⟨(R u15 Z763 15),(R Z4906 u76 76),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1990,(R Z5525 u90 90),Z1990,Z1990⟩,⟨Z2645,Z6144,Z2645,Z2645⟩⟩,⟨⟨(R u1 Z212 1),Z3680,Z7125,(R u1 Z212 1)⟩,⟨(R Z1176 u88 88),(R (R (R Z5015 u36 36) u76 76) u100 100),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2139,(R (R Z5712 u36 36) u100 100),Z2139,Z2139⟩,⟨Z2862,(R Z6370 u88 88),Z2862,Z2862⟩⟩,⟨⟨(R Z402 u88 88),Z3860,(R Z7512 u88 88),(R Z402 u88 88)⟩,⟨Z1470,Z5165,Z1470,Z1470⟩,⟨Z2252,Z5837,Z2252,Z2252⟩,⟨(R Z3016 u90 90),Z6562,(R Z3016 u90 90),(R Z3016 u90 90)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4784 u86 86),Z7715,(R u15 Z622 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R (R Z5379 u36 36) u86 86) u100 100),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2476,Z6018,Z2476,Z2476⟩,⟨Z3212,Z6683,Z3212,Z3212⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3500,(R Z6956 u88 88),(R u1 Z37 1)⟩,⟨(R u84 (R u82 Z906 82) 84),(R (R Z4944 u76 76) u86 86),(R u84 (R u82 Z906 82) 84),(R u84 (R u82 Z906 82) 84)⟩,⟨Z2030,(R (R (R Z5550 u36 36) u90 90) u100 100),Z2030,Z2030⟩,⟨(R Z2694 u100 100),Z6236,(R Z2694 u100 100),(R Z2694 u100 100)⟩⟩,⟨⟨(R Z270 u38 38),Z3721,Z7162,(R Z270 u38 38)⟩,⟨(R Z1208 u20 20),(R Z5050 u76 76),(R Z1208 u20 20),(R Z1208 u20 20)⟩,⟨Z2155,Z5750,Z2155,Z2155⟩,⟨Z2888,(R Z6395 u88 88),Z2888,Z2888⟩⟩,⟨⟨(R u65 Z449 65),(R Z3976 u76 76),(R Z7528 u88 88),(R u65 Z449 65)⟩,⟨Z1502,Z5189,Z1502,Z1502⟩,⟨(R (R Z2292 u76 76) u100 100),Z5857,(R (R Z2292 u76 76) u100 100),(R (R Z2292 u76 76) u100 100)⟩,⟨(R u127 Z3062 127),Z6595,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z689,Z4810,(R Z7759 u110 110),Z689⟩,⟨(R Z1786 u36 36),(R Z5408 u86 86),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u49 Z2517 49),(R Z6047 u88 88),(R u49 Z2517 49),(R u49 Z2517 49)⟩,⟨(R u127 Z3254 127),Z6711,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3553,(R Z7027 u110 110),(R u1 Z90 1)⟩,⟨(R u84 (R u82 Z1012 82) 84),(R Z4962 u76 76),(R u84 (R u82 Z1012 82) 84),(R u84 (R u82 Z1012 82) 84)⟩,⟨Z2066,(R (R Z5598 u36 36) u100 100),Z2066,Z2066⟩,⟨Z2753,Z6286,Z2753,Z2753⟩⟩,⟨⟨(R u15 Z318 15),Z3760,(R Z7317 u88 88),(R u15 Z318 15)⟩,⟨(R u28 Z1292 28),(R Z5088 u90 90),(R u28 Z1292 28),(R u28 Z1292 28)⟩,⟨(R Z2185 u110 110),(R (R Z5774 u36 36) u100 100),(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨(R u113 Z2946 113),Z6448,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),(R (R Z4577 u36 36) u100 100),(R (R Z7548 u88 88) u110 110),(R (R Z506 u76 76) u90 90)⟩,⟨Z1518,(R (R Z5335 u86 86) u90 90),Z1518,Z1518⟩,⟨(R Z2344 u110 110),Z5942,(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨(R (R Z3120 u92 92) u128 128),Z6622,(R (R Z3120 u92 92) u128 128),(R (R Z3120 u92 92) u128 128)⟩⟩,⟨⟨(R Z719 u110 110),(R (R Z4849 u36 36) u100 100),Z7852,(R Z719 u110 110)⟩,⟨(R Z1894 u38 38),(R (R Z5433 u36 36) u100 100),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u49 Z2543 49),Z6079,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u63 Z3272 63),(R Z6779 u88 88),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨Z152,Z3635,(R Z7088 u88 88),Z152⟩,⟨Z1084,(R (R (R Z4981 u36 36) u76 76) u100 100),Z1084,Z1084⟩,⟨Z2110,(R (R Z5653 u36 36) u100 100),Z2110,Z2110⟩,⟨(R u63 Z2814 63),Z6323,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨Z365,Z3811,Z7434,Z365⟩,⟨(R Z1392 u92 92),(R (R Z5138 u36 36) u100 100),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨Z2219,Z5818,Z2219,Z2219⟩,⟨Z2986,Z6536,Z2986,Z2986⟩⟩,⟨⟨(R u79 Z556 79),(R Z4739 u76 76),(R Z7564 u88 88),(R u79 Z556 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5358 u86 86),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R Z2373 u38 38),Z5990,(R Z2373 u38 38),(R Z2373 u38 38)⟩,⟨(R u127 Z3166 127),Z6648,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z745 79),Z4881,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u102 Z1960 102),(R (R Z5472 u36 36) u100 100),(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R u49 Z2595 49),Z6112,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3357,(R Z6844 u110 110),Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3451,Z6921,(R u65 Z19 65)⟩,⟨(R u15 Z767 15),(R Z4914 u76 76),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z2006,(R Z5535 u90 90),Z2006,Z2006⟩,⟨(R Z2669 u20 20),Z6152,(R Z2669 u20 20),(R Z2669 u20 20)⟩⟩,⟨⟨(R u65 Z226 65),Z3690,Z7131,(R u65 Z226 65)⟩,⟨Z1181,(R (R (R Z5019 u36 36) u76 76) u100 100),Z1181,Z1181⟩,⟨Z2143,(R (R Z5716 u36 36) u100 100),Z2143,Z2143⟩,⟨Z2872,(R Z6376 u88 88),Z2872,Z2872⟩⟩,⟨⟨Z406,Z3868,(R Z7516 u88 88),Z406⟩,⟨Z1480,Z5173,Z1480,Z1480⟩,⟨Z2261,Z5843,Z2261,Z2261⟩,⟨(R u63 Z3025 63),Z6567,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u79 Z646 79),(R (R (R Z4789 u36 36) u86 86) u100 100),(R Z7727 u110 110),(R u79 Z646 79)⟩,⟨(R (R Z1733 u36 36) u38 38),(R Z5392 u86 86),(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨Z2498,Z6023,Z2498,Z2498⟩,⟨(R (R Z3226 u110 110) u128 128),(R Z6691 u110 110),(R (R Z3226 u110 110) u128 128),(R (R Z3226 u110 110) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3517,Z6982,(R u1 Z44 1)⟩,⟨(R Z941 u20 20),(R (R Z4948 u76 76) u86 86),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z2050,(R Z5566 u90 90),Z2050,Z2050⟩,⟨(R u49 Z2706 49),Z6250,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨Z275,Z3726,(R Z7167 u110 110),Z275⟩,⟨Z1259,(R Z5054 u76 76),Z1259,Z1259⟩,⟨Z2164,(R (R Z5762 u36 36) u100 100),Z2164,Z2164⟩,⟨(R (R Z2907 u88 88) u128 128),(R Z6400 u88 88),(R (R Z2907 u88 88) u128 128),(R (R Z2907 u88 88) u128 128)⟩⟩,⟨⟨Z465,Z4044,(R Z7534 u88 88),Z465⟩,⟨Z1506,(R (R (R Z5317 u36 36) u86 86) u100 100),Z1506,Z1506⟩,⟨Z2300,Z5864,Z2300,Z2300⟩,⟨(R u28 Z3084 28),Z6602,(R u28 Z3084 28),(R u28 Z3084 28)⟩⟩,⟨⟨Z694,(R Z4814 u90 90),Z7767,Z694⟩,⟨Z1791,(R Z5414 u86 86),Z1791,Z1791⟩,⟨(R u49 Z2524 49),Z6062,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3258 127),(R Z6717 u88 88),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3591,Z7057,(R u65 Z115 65)⟩,⟨Z1048,(R (R Z4966 u76 76) u90 90),Z1048,Z1048⟩,⟨Z2076,Z5606,Z2076,Z2076⟩,⟨(R Z2777 u38 38),Z6291,(R Z2777 u38 38),(R Z2777 u38 38)⟩⟩,⟨⟨(R u79 Z334 79),Z3764,Z7351,(R u79 Z334 79)⟩,⟨(R u28 Z1300 28),(R Z5103 u90 90),(R u28 Z1300 28),(R u28 Z1300 28)⟩,⟨Z2189,(R (R Z5778 u36 36) u100 100),Z2189,Z2189⟩,⟨(R u113 Z2955 113),Z6504,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R Z510 u90 90),(R (R Z4587 u36 36) u100 100),(R Z7552 u88 88),(R Z510 u90 90)⟩,⟨Z1530,(R Z5341 u86 86),Z1530,Z1530⟩,⟨Z2351,Z5958,Z2351,Z2351⟩,⟨(R u63 Z3127 63),Z6628,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R Z723 u110 110),Z4857,(R Z723 u110 110),(R Z723 u110 110)⟩,⟨(R u102 Z1900 102),(R (R Z5454 u36 36) u100 100),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u49 Z2549 49),(R Z6087 u110 110),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3318,(R Z6797 u88 88),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),Z3642,(R Z7092 u88 88),(R (R Z165 u20 20) u36 36)⟩,⟨Z1091,(R Z4989 u76 76),Z1091,Z1091⟩,⟨Z2116,Z5659,Z2116,Z2116⟩,⟨(R u127 Z2834 127),(R Z6336 u110 110),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨Z372,Z3817,Z7443,Z372⟩,⟨(R u28 Z1398 28),Z5144,(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨Z2229,Z5822,Z2229,Z2229⟩,⟨Z2991,Z6542,Z2991,Z2991⟩⟩,⟨⟨(R u28 Z573 28),(R Z4744 u76 76),Z7586,(R u28 Z573 28)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R (R Z5363 u36 36) u86 86) u100 100),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z5996,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3191,Z6656,Z3191,Z3191⟩⟩,⟨⟨(R u79 Z749 79),Z4887,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u102 Z1969 102),Z5497,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u49 Z2606 49),Z6120,(R u49 Z2606 49),(R u49 Z2606 49)⟩,⟨Z3375,(R Z6870 u110 110),Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3458,(R Z6946 u88 88),(R u65 Z24 65)⟩,⟨(R u79 Z788 79),(R Z4919 u76 76),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z2015,(R Z5540 u90 90),Z2015,Z2015⟩,⟨(R (R Z2673 u20 20) u36 36),Z6160,(R (R Z2673 u20 20) u36 36),(R (R Z2673 u20 20) u36 36)⟩⟩,⟨⟨(R u65 Z237 65),Z3696,(R Z7141 u110 110),(R u65 Z237 65)⟩,⟨Z1190,(R Z5031 u76 76),Z1190,Z1190⟩,⟨Z2147,Z5733,Z2147,Z2147⟩,⟨Z2878,(R Z6383 u88 88),Z2878,Z2878⟩⟩,⟨⟨(R u1 Z426 1),Z3877,(R Z7520 u88 88),(R u1 Z426 1)⟩,⟨Z1492,Z5177,Z1492,Z1492⟩,⟨(R Z2268 u36 36),Z5847,(R Z2268 u36 36),(R Z2268 u36 36)⟩,⟨(R u63 Z3037 63),Z6574,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u79 Z657 79),(R Z4796 u86 86),Z7732,(R u79 Z657 79)⟩,⟨(R Z1737 u38 38),(R Z5398 u86 86),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R Z2505 u128 128),Z6031,(R Z2505 u128 128),(R Z2505 u128 128)⟩,⟨(R u63 Z3234 63),(R Z6699 u110 110),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3531,Z6989,(R u65 Z65 65)⟩,⟨(R u84 Z951 84),(R (R Z4952 u76 76) u90 90),(R u84 Z951 84),(R u84 Z951 84)⟩,⟨(R Z2054 u38 38),(R Z5571 u90 90),(R Z2054 u38 38),(R Z2054 u38 38)⟩,⟨(R u113 Z2731 113),Z6264,(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R u102 Z286 102),Z3742,Z7172,(R u102 Z286 102)⟩,⟨Z1277,(R Z5077 u86 86),Z1277,Z1277⟩,⟨Z2171,(R (R Z5766 u36 36) u100 100),Z2171,Z2171⟩,⟨Z2912,Z6416,Z2912,Z2912⟩⟩,⟨⟨Z478,(R (R Z4260 u86 86) u90 90),(R Z7538 u88 88),Z478⟩,⟨Z1510,(R Z5325 u86 86),Z1510,Z1510⟩,⟨Z2304,Z5870,Z2304,Z2304⟩,⟨(R u28 Z3091 28),Z6608,(R u28 Z3091 28),(R u28 Z3091 28)⟩⟩,⟨⟨Z702,(R Z4819 u90 90),Z7831,Z702⟩,⟨(R Z1813 u100 100),(R Z5418 u90 90),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u113 Z2528 113),Z6067,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 Z3262 127),Z6726,(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3615,Z7071,(R u65 Z126 65)⟩,⟨(R (R Z1070 u81 81) u86 86),(R (R Z4971 u76 76) u90 90),(R (R Z1070 u81 81) u86 86),(R (R Z1070 u81 81) u86 86)⟩,⟨Z2095,(R (R Z5614 u36 36) u100 100),Z2095,Z2095⟩,⟨(R u102 Z2782 102),Z6310,(R u102 Z2782 102),(R u102 Z2782 102)⟩⟩,⟨⟨(R u79 Z343 79),Z3773,(R Z7400 u88 88),(R u79 Z343 79)⟩,⟨Z1341,(R Z5112 u90 90),Z1341,Z1341⟩,⟨Z2198,(R (R Z5782 u36 36) u100 100),Z2198,Z2198⟩,⟨Z2965,(R Z6520 u110 110),Z2965,Z2965⟩⟩,⟨⟨(R u15 Z517 15),Z4669,(R Z7556 u88 88),(R u15 Z517 15)⟩,⟨(R (R Z1548 u86 86) u90 90),(R Z5348 u86 86),(R (R Z1548 u86 86) u90 90),(R (R Z1548 u86 86) u90 90)⟩,⟨Z2358,Z5968,Z2358,Z2358⟩,⟨(R u127 Z3151 127),Z6636,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u15 Z731 15),(R (R Z4862 u36 36) u100 100),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1911,Z5463,Z1911,Z1911⟩,⟨(R u113 (R u82 Z2571 82) 113),Z6092,(R u113 (R u82 Z2571 82) 113),(R u113 (R u82 Z2571 82) 113)⟩,⟨Z3325,(R Z6804 u88 88),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u84 Z179 84),Z3649,Z7106,(R u84 Z179 84)⟩,⟨Z1129,(R (R (R Z5002 u36 36) u76 76) u100 100),Z1129,Z1129⟩,⟨Z2130,(R (R Z5669 u36 36) u100 100),Z2130,Z2130⟩,⟨(R u127 Z2846 127),Z6343,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨Z383,Z3830,(R Z7490 u88 88),Z383⟩,⟨(R u28 Z1406 28),(R (R Z5149 u36 36) u100 100),(R u28 Z1406 28),(R u28 Z1406 28)⟩,⟨Z2240,Z5827,Z2240,Z2240⟩,⟨Z3002,Z6551,Z3002,Z3002⟩⟩,⟨⟨(R u28 Z581 28),(R Z4750 u76 76),Z7626,(R u28 Z581 28)⟩,⟨(R (R (R Z1654 u88 88) u92 92) u128 128),(R Z5369 u86 86),(R (R (R Z1654 u88 88) u92 92) u128 128),(R (R (R Z1654 u88 88) u92 92) u128 128)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6002,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3197,Z6664,Z3197,Z3197⟩⟩,⟨⟨(R u79 Z754 79),Z4895,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R (R u102 Z1974 102) u110 110),Z5508,(R (R u102 Z1974 102) u110 110),(R (R u102 Z1974 102) u110 110)⟩,⟨(R u113 Z2622 113),Z6130,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3394,Z6886,Z3394,Z3394⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3408,Z6894,(R u1 Z6 1)⟩,⟨(R u15 Z760 15),Z4902,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1980,(R Z5519 u90 90),Z1980,Z1980⟩,⟨(R u113 Z2634 113),Z6139,(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨(R u1 Z201 1),Z3666,Z7122,(R u1 Z201 1)⟩,⟨Z1167,(R Z5011 u76 76),Z1167,Z1167⟩,⟨Z2136,(R (R Z5709 u36 36) u100 100),Z2136,Z2136⟩,⟨Z2855,(R Z6364 u88 88),Z2855,Z2855⟩⟩,⟨⟨Z397,Z3848,(R Z7498 u88 88),Z397⟩,⟨Z1452,(R (R Z5154 u36 36) u100 100),Z1452,Z1452⟩,⟨Z2246,Z5834,Z2246,Z2246⟩,⟨(R Z3013 u90 90),Z6558,(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨(R u15 Z619 15),Z4761,Z7703,(R u15 Z619 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R (R Z5375 u36 36) u86 86) u100 100),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2466,Z6012,Z2466,Z2466⟩,⟨Z3203,(R Z6675 u110 110),Z3203,Z3203⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u81 81),Z3465,(R Z6953 u88 88),(R (R u65 Z34 65) u81 81)⟩,⟨(R u49 (R u1 Z827 1) 49),(R (R Z4940 u76 76) u86 86),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2027,(R (R (R Z5547 u36 36) u90 90) u100 100),Z2027,Z2027⟩,⟨(R u84 Z2686 84),Z6167,(R u84 Z2686 84),(R u84 Z2686 84)⟩⟩,⟨⟨Z258,Z3706,Z7157,Z258⟩,⟨Z1198,(R Z5045 u76 76),Z1198,Z1198⟩,⟨Z2152,Z5743,Z2152,Z2152⟩,⟨Z2884,(R Z6391 u88 88),Z2884,Z2884⟩⟩,⟨⟨(R u65 Z441 65),Z3884,(R Z7525 u88 88),(R u65 Z441 65)⟩,⟨Z1499,Z5186,Z1499,Z1499⟩,⟨(R Z2289 u100 100),Z5853,(R Z2289 u100 100),(R Z2289 u100 100)⟩,⟨(R u127 Z3056 127),Z6590,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z678,Z4802,(R Z7755 u110 110),Z678⟩,⟨Z1782,(R Z5404 u86 86),Z1782,Z1782⟩,⟨(R u49 Z2514 49),Z6042,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u63 Z3244 63),Z6706,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3546,(R Z7018 u110 110),(R u65 Z70 65)⟩,⟨(R u84 (R u82 Z999 82) 84),(R Z4958 u76 76),(R u84 (R u82 Z999 82) 84),(R u84 (R u82 Z999 82) 84)⟩,⟨(R u102 Z2060 102),(R Z5583 u90 90),(R u102 Z2060 102),(R u102 Z2060 102)⟩,⟨(R u113 Z2743 113),(R Z6280 u110 110),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u15 Z308 15),Z3756,(R Z7311 u88 88),(R u15 Z308 15)⟩,⟨(R (R Z1286 u81 81) u90 90),(R Z5084 u86 86),(R (R Z1286 u81 81) u90 90),(R (R Z1286 u81 81) u90 90)⟩,⟨Z2182,(R (R Z5771 u36 36) u100 100),Z2182,Z2182⟩,⟨(R u49 Z2932 49),Z6438,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z485,(R Z4316 u90 90),(R Z7545 u88 88),Z485⟩,⟨Z1515,(R (R (R (R Z5330 u36 36) u86 86) u90 90) u100 100),Z1515,Z1515⟩,⟨Z2339,Z5918,Z2339,Z2339⟩,⟨Z3111,Z6618,Z3111,Z3111⟩⟩,⟨⟨Z711,Z4835,Z7841,Z711⟩,⟨Z1886,(R Z5427 u90 90),Z1886,Z1886⟩,⟨(R u113 (R Z2540 u81 81) 113),Z6074,(R u113 (R Z2540 u81 81) 113),(R u113 (R Z2540 u81 81) 113)⟩,⟨(R u63 Z3268 63),Z6746,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨Z139,Z3620,(R Z7084 u88 88),Z139⟩,⟨Z1078,(R (R Z4977 u76 76) u90 90),Z1078,Z1078⟩,⟨Z2107,Z5636,Z2107,Z2107⟩,⟨(R u102 Z2796 102),Z6318,(R u102 Z2796 102),(R u102 Z2796 102)⟩⟩,⟨⟨Z354,Z3799,(R Z7409 u88 88),Z354⟩,⟨(R Z1388 u92 92),Z5131,(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2214,(R (R Z5787 u36 36) u100 100),Z2214,Z2214⟩,⟨Z2978,Z6532,Z2978,Z2978⟩⟩,⟨⟨(R u79 Z550 79),(R Z4736 u76 76),(R (R Z7561 u88 88) u110 110),(R u79 Z550 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R (R Z5353 u36 36) u86 86) u100 100),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R Z2369 u38 38),(R Z5976 u88 88),(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨(R u127 Z3163 127),Z6644,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z742 79),(R (R Z4867 u36 36) u100 100),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u102 Z1954 102),(R (R Z5469 u36 36) u100 100),(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨(R u113 (R u82 Z2576 82) 113),Z6100,(R u113 (R u82 Z2576 82) 113),(R u113 (R u82 Z2576 82) 113)⟩,⟨Z3352,Z6837,Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3418,Z6899,(R u1 Z12 1)⟩,⟨(R u15 Z764 15),(R (R Z4907 u76 76) u90 90),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z2001,(R Z5529 u90 90),Z2001,Z2001⟩,⟨Z2647,Z6147,Z2647,Z2647⟩⟩,⟨⟨(R u1 Z213 1),Z3684,Z7126,(R u1 Z213 1)⟩,⟨(R Z1177 u88 88),(R (R (R Z5016 u36 36) u76 76) u100 100),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2140,(R (R Z5713 u36 36) u100 100),Z2140,Z2140⟩,⟨Z2863,(R Z6371 u88 88),Z2863,Z2863⟩⟩,⟨⟨(R Z403 u88 88),Z3861,(R Z7513 u88 88),(R Z403 u88 88)⟩,⟨Z1471,Z5167,Z1471,Z1471⟩,⟨Z2254,Z5838,Z2254,Z2254⟩,⟨(R Z3017 u90 90),Z6563,(R Z3017 u90 90),(R Z3017 u90 90)⟩⟩,⟨⟨(R u15 Z630 15),(R (R Z4785 u86 86) u90 90),Z7716,(R u15 Z630 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R (R Z5380 u36 36) u86 86) u100 100),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2477,Z6019,Z2477,Z2477⟩,⟨Z3221,Z6684,Z3221,Z3221⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3501,(R Z6957 u88 88),(R u1 Z39 1)⟩,⟨(R (R (R u82 (R Z915 u81 81) 82) u86 86) u90 90),(R (R Z4945 u76 76) u86 86),(R (R (R u82 (R Z915 u81 81) 82) u86 86) u90 90),(R (R (R u82 (R Z915 u81 81) 82) u86 86) u90 90)⟩,⟨Z2038,(R Z5559 u90 90),Z2038,Z2038⟩,⟨Z2700,(R Z6238 u88 88),Z2700,Z2700⟩⟩,⟨⟨(R Z271 u38 38),Z3722,(R Z7163 u110 110),(R Z271 u38 38)⟩,⟨Z1235,(R Z5051 u76 76),Z1235,Z1235⟩,⟨Z2156,Z5751,Z2156,Z2156⟩,⟨Z2891,(R Z6396 u88 88),Z2891,Z2891⟩⟩,⟨⟨(R u65 Z450 65),(R Z3996 u90 90),(R Z7529 u88 88),(R u65 Z450 65)⟩,⟨Z1503,Z5191,Z1503,Z1503⟩,⟨(R (R Z2293 u76 76) u100 100),Z5858,(R (R Z2293 u76 76) u100 100),(R (R Z2293 u76 76) u100 100)⟩,⟨(R u127 Z3063 127),Z6596,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z690,Z4811,Z7762,Z690⟩,⟨(R Z1787 u36 36),(R Z5410 u86 86),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u49 Z2518 49),Z6051,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3255 127),Z6712,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3555,(R Z7033 u110 110),(R u1 Z91 1)⟩,⟨(R (R (R u84 Z1021 84) u88 88) u92 92),(R Z4963 u76 76),(R (R (R u84 Z1021 84) u88 88) u92 92),(R (R (R u84 Z1021 84) u88 88) u92 92)⟩,⟨(R u102 Z2070 102),Z5601,(R u102 Z2070 102),(R u102 Z2070 102)⟩,⟨Z2768,Z6287,Z2768,Z2768⟩⟩,⟨⟨(R u15 Z320 15),Z3761,(R Z7318 u88 88),(R u15 Z320 15)⟩,⟨Z1294,Z5091,Z1294,Z1294⟩,⟨Z2186,(R (R Z5775 u36 36) u100 100),Z2186,Z2186⟩,⟨(R u113 Z2947 113),Z6495,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R Z507 u76 76),(R (R Z4579 u36 36) u100 100),(R Z7549 u88 88),(R Z507 u76 76)⟩,⟨Z1519,(R (R Z5336 u86 86) u90 90),Z1519,Z1519⟩,⟨(R Z2345 u110 110),Z5954,(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨(R (R Z3122 u92 92) u128 128),Z6623,(R (R Z3122 u92 92) u128 128),(R (R Z3122 u92 92) u128 128)⟩⟩,⟨⟨(R Z720 u110 110),Z4852,(R Z720 u110 110),(R Z720 u110 110)⟩,⟨(R Z1896 u38 38),Z5440,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u49 Z2544 49),Z6080,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u63 Z3273 63),Z6782,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3637,(R Z7089 u88 88),(R Z162 u20 20)⟩,⟨Z1085,(R Z4983 u76 76),Z1085,Z1085⟩,⟨Z2112,Z5655,Z2112,Z2112⟩,⟨(R u63 Z2815 63),Z6331,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨Z366,Z3813,Z7435,Z366⟩,⟨Z1393,Z5140,Z1393,Z1393⟩,⟨Z2223,Z5819,Z2223,Z2223⟩,⟨Z2988,Z6538,Z2988,Z2988⟩⟩,⟨⟨(R u79 Z557 79),(R Z4740 u76 76),(R Z7565 u88 88),(R u79 Z557 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5359 u86 86),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R Z2374 u38 38),Z5991,(R Z2374 u38 38),(R Z2374 u38 38)⟩,⟨Z3175,Z6651,Z3175,Z3175⟩⟩,⟨⟨(R u79 Z746 79),Z4884,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u102 Z1962 102),Z5486,(R u102 Z1962 102),(R u102 Z1962 102)⟩,⟨(R u49 Z2596 49),(R Z6114 u88 88),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3359,Z6847,Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3452,(R Z6932 u88 88),(R u65 Z20 65)⟩,⟨(R u15 Z768 15),(R Z4916 u76 76),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z2007,(R Z5537 u90 90),Z2007,Z2007⟩,⟨(R (R Z2670 u20 20) u36 36),(R Z6155 u110 110),(R (R Z2670 u20 20) u36 36),(R (R Z2670 u20 20) u36 36)⟩⟩,⟨⟨(R u65 Z227 65),Z3691,Z7132,(R u65 Z227 65)⟩,⟨Z1184,(R (R (R Z5020 u36 36) u76 76) u100 100),Z1184,Z1184⟩,⟨Z2144,Z5726,Z2144,Z2144⟩,⟨Z2873,(R Z6379 u88 88),Z2873,Z2873⟩⟩,⟨⟨(R u1 Z414 1),Z3873,(R Z7517 u88 88),(R u1 Z414 1)⟩,⟨Z1481,Z5174,Z1481,Z1481⟩,⟨(R Z2263 u36 36),Z5844,(R Z2263 u36 36),(R Z2263 u36 36)⟩,⟨(R u63 Z3030 63),Z6568,(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨(R u79 Z647 79),(R Z4792 u86 86),(R Z7729 u110 110),(R u79 Z647 79)⟩,⟨(R (R Z1734 u36 36) u38 38),(R Z5393 u86 86),(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨(R (R Z2501 u110 110) u128 128),Z6024,(R (R Z2501 u110 110) u128 128),(R (R Z2501 u110 110) u128 128)⟩,⟨(R (R Z3227 u110 110) u128 128),(R Z6692 u110 110),(R (R Z3227 u110 110) u128 128),(R (R Z3227 u110 110) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3519,Z6983,(R u65 Z62 65)⟩,⟨(R u84 Z948 84),(R (R Z4949 u76 76) u86 86),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R (R Z2051 u36 36) u38 38),(R Z5567 u90 90),(R (R Z2051 u36 36) u38 38),(R (R Z2051 u36 36) u38 38)⟩,⟨(R u49 Z2707 49),Z6255,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u102 Z277 102),Z3727,(R Z7168 u110 110),(R u102 Z277 102)⟩,⟨Z1260,(R Z5055 u76 76),Z1260,Z1260⟩,⟨Z2165,(R (R Z5763 u36 36) u100 100),Z2165,Z2165⟩,⟨(R (R Z2909 u88 88) u128 128),Z6408,(R (R Z2909 u88 88) u128 128),(R (R Z2909 u88 88) u128 128)⟩⟩,⟨⟨Z471,(R (R Z4060 u76 76) u86 86),(R (R Z7535 u88 88) u110 110),Z471⟩,⟨Z1507,(R Z5320 u86 86),Z1507,Z1507⟩,⟨Z2301,Z5865,Z2301,Z2301⟩,⟨Z3085,Z6603,Z3085,Z3085⟩⟩,⟨⟨Z695,(R Z4815 u90 90),(R Z7823 u110 110),Z695⟩,⟨Z1808,(R Z5415 u86 86),Z1808,Z1808⟩,⟨(R u113 Z2525 113),Z6063,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3259 127),Z6720,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3595,(R Z7064 u110 110),(R u65 Z116 65)⟩,⟨Z1049,(R (R Z4967 u76 76) u90 90),Z1049,Z1049⟩,⟨(R Z2081 u100 100),(R (R Z5609 u36 36) u100 100),(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨(R Z2778 u38 38),Z6292,(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨(R u79 Z335 79),Z3765,Z7353,(R u79 Z335 79)⟩,⟨(R u28 Z1301 28),(R Z5104 u90 90),(R u28 Z1301 28),(R u28 Z1301 28)⟩,⟨Z2191,(R (R Z5779 u36 36) u100 100),Z2191,Z2191⟩,⟨(R u113 Z2956 113),Z6508,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R (R Z511 u76 76) u90 90),Z4636,(R (R Z7553 u88 88) u110 110),(R (R Z511 u76 76) u90 90)⟩,⟨Z1536,(R (R (R Z5342 u36 36) u86 86) u100 100),Z1536,Z1536⟩,⟨Z2352,Z5959,Z2352,Z2352⟩,⟨(R u63 Z3128 63),Z6631,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u15 Z726 15),Z4858,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u102 Z1901 102),Z5456,(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R u113 Z2568 113),(R Z6088 u110 110),(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3319,(R Z6799 u88 88),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),Z3644,(R Z7093 u88 88),(R (R Z166 u20 20) u36 36)⟩,⟨Z1092,(R Z4990 u76 76),Z1092,Z1092⟩,⟨Z2119,Z5660,Z2119,Z2119⟩,⟨(R u127 Z2837 127),Z6338,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨Z377,Z3823,Z7446,Z377⟩,⟨(R u28 Z1400 28),Z5145,(R u28 Z1400 28),(R u28 Z1400 28)⟩,⟨Z2236,Z5823,Z2236,Z2236⟩,⟨Z2992,Z6543,Z2992,Z2992⟩⟩,⟨⟨Z576,(R Z4747 u76 76),Z7587,Z576⟩,⟨Z1606,(R Z5365 u86 86),Z1606,Z1606⟩,⟨(R u63 (R u15 Z2420 15) 63),Z5998,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3194,(R Z6659 u110 110),Z3194,Z3194⟩⟩,⟨⟨(R u79 Z750 79),Z4888,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R (R u102 Z1971 102) u110 110),Z5504,(R (R u102 Z1971 102) u110 110),(R (R u102 Z1971 102) u110 110)⟩,⟨(R u49 Z2609 49),Z6125,(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3378,Z6873,Z3378,Z3378⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3460,(R Z6948 u88 88),(R u65 Z25 65)⟩,⟨(R u79 Z792 79),(R Z4920 u76 76),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z2016,(R Z5541 u90 90),Z2016,Z2016⟩,⟨Z2678,Z6163,Z2678,Z2678⟩⟩,⟨⟨(R u65 Z238 65),Z3697,Z7144,(R u65 Z238 65)⟩,⟨Z1191,(R Z5032 u76 76),Z1191,Z1191⟩,⟨Z2148,Z5734,Z2148,Z2148⟩,⟨Z2880,(R (R Z6387 u88 88) u110 110),Z2880,Z2880⟩⟩,⟨⟨Z429,Z3879,(R Z7521 u88 88),Z429⟩,⟨Z1494,Z5178,Z1494,Z1494⟩,⟨Z2269,Z5848,Z2269,Z2269⟩,⟨(R u127 Z3045 127),Z6580,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u79 Z658 79),(R Z4797 u86 86),(R Z7750 u110 110),(R u79 Z658 79)⟩,⟨(R u102 Z1755 102),(R Z5399 u86 86),(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R u49 Z2509 49),Z6032,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u63 Z3235 63),(R Z6700 u110 110),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3536,Z6990,(R u65 Z66 65)⟩,⟨(R u84 Z952 84),(R Z4953 u76 76),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R Z2055 u36 36),(R Z5573 u90 90),(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨(R u113 Z2732 113),Z6268,(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R u102 Z288 102),Z3743,Z7296,(R u102 Z288 102)⟩,⟨Z1280,(R (R (R Z5078 u36 36) u86 86) u100 100),Z1280,Z1280⟩,⟨Z2172,(R (R Z5767 u36 36) u100 100),Z2172,Z2172⟩,⟨(R u49 Z2920 49),Z6419,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z481,(R (R (R Z4273 u36 36) u86 86) u100 100),(R Z7539 u88 88),Z481⟩,⟨Z1511,(R Z5326 u86 86),Z1511,Z1511⟩,⟨Z2317,Z5872,Z2317,Z2317⟩,⟨Z3092,Z6611,Z3092,Z3092⟩⟩,⟨⟨Z703,(R Z4821 u90 90),(R Z7833 u110 110),Z703⟩,⟨(R Z1814 u100 100),(R Z5420 u90 90),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u113 Z2530 113),Z6068,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R (R u127 Z3263 127) u128 128),(R Z6734 u88 88),(R (R u127 Z3263 127) u128 128),(R (R u127 Z3263 127) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3616,Z7072,(R u65 Z127 65)⟩,⟨(R (R Z1071 u81 81) u86 86),(R (R Z4972 u76 76) u90 90),(R (R Z1071 u81 81) u86 86),(R (R Z1071 u81 81) u86 86)⟩,⟨Z2096,(R (R Z5615 u36 36) u100 100),Z2096,Z2096⟩,⟨(R u102 Z2787 102),Z6311,(R u102 Z2787 102),(R u102 Z2787 102)⟩⟩,⟨⟨(R u79 Z344 79),Z3774,(R Z7401 u88 88),(R u79 Z344 79)⟩,⟨(R u28 Z1343 28),(R (R Z5117 u36 36) u100 100),(R u28 Z1343 28),(R u28 Z1343 28)⟩,⟨Z2203,(R (R Z5783 u36 36) u100 100),Z2203,Z2203⟩,⟨Z2966,Z6522,Z2966,Z2966⟩⟩,⟨⟨(R u15 Z518 15),Z4680,(R (R Z7557 u88 88) u110 110),(R u15 Z518 15)⟩,⟨(R Z1549 u90 90),(R Z5349 u86 86),(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨Z2360,Z5970,Z2360,Z2360⟩,⟨(R u127 Z3152 127),(R Z6639 u110 110),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u15 Z732 15),(R (R Z4863 u36 36) u100 100),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1913,(R (R Z5465 u36 36) u100 100),Z1913,Z1913⟩,⟨(R u113 Z2572 113),Z6094,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3326,(R Z6805 u88 88),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),Z3651,Z7118,(R (R Z189 u76 76) u100 100)⟩,⟨Z1130,(R Z5005 u76 76),Z1130,Z1130⟩,⟨Z2131,(R (R Z5670 u36 36) u100 100),Z2131,Z2131⟩,⟨(R u127 Z2847 127),Z6344,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨Z386,Z3831,(R Z7491 u88 88),Z386⟩,⟨(R u28 Z1407 28),(R (R Z5150 u36 36) u100 100),(R u28 Z1407 28),(R u28 Z1407 28)⟩,⟨Z2241,Z5828,Z2241,Z2241⟩,⟨Z3003,Z6552,Z3003,Z3003⟩⟩,⟨⟨(R u28 Z582 28),Z4753,Z7631,(R u28 Z582 28)⟩,⟨(R (R Z1656 u88 88) u128 128),(R Z5370 u86 86),(R (R Z1656 u88 88) u128 128),(R (R Z1656 u88 88) u128 128)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6003,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3199,Z6667,Z3199,Z3199⟩⟩,⟨⟨(R u79 Z755 79),Z4896,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R (R u102 Z1975 102) u110 110),(R Z5510 u90 90),(R (R u102 Z1975 102) u110 110),(R (R u102 Z1975 102) u110 110)⟩,⟨(R u113 Z2623 113),Z6131,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3395,(R Z6887 u88 88),Z3395,Z3395⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36212 ok36212)
