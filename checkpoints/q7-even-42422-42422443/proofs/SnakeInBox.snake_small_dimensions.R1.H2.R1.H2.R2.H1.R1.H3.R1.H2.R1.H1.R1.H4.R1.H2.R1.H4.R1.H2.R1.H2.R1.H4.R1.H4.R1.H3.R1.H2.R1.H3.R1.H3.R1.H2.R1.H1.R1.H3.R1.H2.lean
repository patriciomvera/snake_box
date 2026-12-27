import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H3_R1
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
private def s37140 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3539313) (lf 311332) (lf 57349)) (node (lf 10773132750418740527108) (lf 138549404860536) (lf 9003002010946742485066) (lf 10773132750418740527108)) (node (lf 135804250415303) (lf 900822184887844922) (lf 135804250415303) (lf 135804250415303)) (node (lf 138554908754148) (lf 1099008066416705644) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 13624369291) (lf 837759151358033948) (lf 103365501861926) (lf 13624369291)) (node (lf 11437512784544503480342) (lf 1080943083460100112) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 8389369933) (lf 8265069198701746569292) (lf 8389369933) (lf 8389369933)) (node (lf 9445872513900345131228) (lf 1098987168514752520) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 10134659219) (lf 1080971124630487086) (lf 134151828045866) (lf 10134659219)) (node (lf 118210990497927) (lf 119852807651372) (lf 118210990497927) (lf 118210990497927)) (node (lf 1876069) (lf 1099000914021089292) (lf 1876069) (lf 1876069)) (node (lf 3408145) (lf 7969795157547918180364) (lf 3408145) (lf 3408145))) (node (node (lf 103914386186381) (lf 123156241842240) (lf 115461338234962) (lf 103914386186381)) (node (lf 121509793800333) (lf 102258876825652) (lf 121509793800333) (lf 121509793800333)) (node (lf 139104396091597) (lf 1564860) (lf 139104396091597) (lf 139104396091597)) (node (lf 3293509) (lf 1062930883167961108) (lf 3293509) (lf 3293509)))) (node (node (node (lf 1335435) (lf 3506557) (lf 11945787428) (lf 1335435)) (node (lf 129205167055019) (lf 1008885487811002384) (lf 16375513192) (lf 129205167055019)) (node (lf 66526426882121) (lf 927853678659469376) (lf 66526426882121) (lf 66526426882121)) (node (lf 13872528070710259515480) (lf 891794094777597960) (lf 13872528070710259515480) (lf 13872528070710259515480))) (node (node (lf 81000834017453136196747268) (lf 1080953531236483100) (lf 13153894438) (lf 81000834017453136196747268)) (node (lf 9224227823600260169882) (lf 981870486713958428) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1008927827197264028) (lf 981902374564741206) (lf 1008927827197264028) (lf 1008927827197264028)) (node (lf 2105591) (lf 134148204068872) (lf 2105591) (lf 2105591))) (node (node (lf 10537312403) (lf 119859854393396) (lf 7969876243231931924530) (lf 10537312403)) (node (lf 57729259986953) (lf 119852807749676) (lf 57729259986953) (lf 57729259986953)) (node (lf 7047274567) (lf 990896931314827284) (lf 7047274567) (lf 7047274567)) (node (lf 3522847) (lf 8117450174931155845132) (lf 3522847) (lf 3522847))) (node (node (lf 8117414155484147122316) (lf 1080973872671359048) (lf 7748542345840383574084) (lf 8117414155484147122316)) (node (lf 1071978770998051014) (lf 981894675969933364) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 16175194343) (lf 945863680263340100) (lf 16175194343) (lf 16175194343)) (node (lf 3440975) (lf 801722104512135188) (lf 3440975) (lf 3440975)))) (node (node (node (lf 10000375941) (lf 89619861700624) (lf 972885277557686308) (lf 10000375941)) (node (lf 61026049810471) (lf 918813493921579024) (lf 1099008059235991656) (lf 61026049810471)) (node (lf 104576584825608357357961242) (lf 119854821228608) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16846315739) (lf 129749620129800) (lf 16846315739) (lf 16846315739))) (node (node (lf 1140973575) (lf 109964249595948) (lf 1098997064119549990) (lf 1140973575)) (node (lf 1441222253865320480) (lf 7600959364060951412764) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 106390194929471084095537184) (lf 105014769303560) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 8658067553) (lf 76968364376076) (lf 8658067553) (lf 8658067553))) (node (node (lf 14563942549) (lf 131954482479158) (lf 11946229810) (lf 14563942549)) (node (lf 99740291233316286277107722) (lf 1008918473160097836) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 7315742795) (lf 12818645028) (lf 7315742795) (lf 7315742795)) (node (lf 3359023) (lf 7969939272735994298380) (lf 3359023) (lf 3359023))) (node (node (lf 1826977) (lf 1135019269370642508) (lf 8707836088069808390212) (lf 1826977)) (node (lf 1089988771729391762) (lf 113257751363636) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 1657395039200706664) (lf 1099000918181838922) (lf 1657395039200706664) (lf 1657395039200706664)) (node (lf 3490139) (lf 882786897804951572) (lf 3490139) (lf 3490139)))) (node (node (node (lf 9740205138888510980100) (lf 981874338628845584) (lf 15838576676) (lf 9740205138888510980100)) (node (lf 92487031301390908245950482) (lf 918813496874467344) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 6510321755) (lf 9298086864632337252424) (lf 6510321755) (lf 6510321755)) (node (lf 139105067245805) (lf 1540104) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 9346855575561) (lf 95668450803758) (lf 1062952877561839658) (lf 9346855575561)) (node (lf 125907571875973) (lf 8265105201110486532124) (lf 125907571875973) (lf 125907571875973)) (node (lf 106994141370981130044981282) (lf 105012755988492) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3285391) (lf 972854491231862796) (lf 3285391) (lf 3285391))) (node (node (lf 14698111123) (lf 1080971125435793466) (lf 107764756840516) (lf 14698111123)) (node (lf 59929625469003) (lf 1135039055815114796) (lf 59929625469003) (lf 59929625469003)) (node (lf 62129722662957) (lf 1062972119015325738) (lf 62129722662957) (lf 62129722662957)) (node (lf 3391803) (lf 882786895388770324) (lf 3391803) (lf 3391803))) (node (node (lf 6510092321) (lf 1008926174237950042) (lf 8117513257211776352326) (lf 6510092321)) (node (lf 7852466245) (lf 138546787582004) (lf 7852466245) (lf 7852466245)) (node (lf 16309182643) (lf 15838576735) (lf 16309182643) (lf 16309182643)) (node (lf 3342691) (lf 8117513229723985657876) (lf 3342691) (lf 3342691))))) (node (node (node (node (lf 548875) (lf 3408249) (lf 103365501861924) (lf 548875)) (node (lf 88255274414894044026257412) (lf 702640711002193936) (lf 120960372670546) (lf 88255274414894044026257412)) (node (lf 135804116066455) (lf 102262634971194) (lf 135804116066455) (lf 135804116066455)) (node (lf 8121147495) (lf 801717702841434120) (lf 8121147495) (lf 8121147495))) (node (node (lf 15944059559947) (lf 85766403784732) (lf 103366038798374) (lf 15944059559947)) (node (lf 11585104751532957909018) (lf 85766202294300) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 105181121531399715726917660) (lf 9298140910026889052236) (lf 105181121531399715726917660) (lf 105181121531399715726917660)) (node (lf 9335178535360133824700) (lf 14764703752) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 12013723795) (lf 102265520603188) (lf 9003001993354556440618) (lf 12013723795)) (node (lf 127008023044231) (lf 138546787024940) (lf 127008023044231) (lf 127008023044231)) (node (lf 7047258149) (lf 860285395295158292) (lf 7047258149) (lf 7047258149)) (node (lf 3277077) (lf 909830488217698316) (lf 3277077) (lf 3277077))) (node (node (lf 121506840682645) (lf 131954482479168) (lf 1062968271932588120) (lf 121506840682645)) (node (lf 990904631520952460) (lf 109955995140148) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 1080994218402152652) (lf 122610043551832) (lf 1080994218402152652) (lf 1080994218402152652)) (node (lf 3227975) (lf 7231889370199221420052) (lf 3227975) (lf 3227975)))) (node (node (node (lf 7158066364012550996100) (lf 3408255) (lf 97863514603556) (lf 7158066364012550996100)) (node (lf 1053937981793255562) (lf 900799095143563280) (lf 9002984000946279481426) (lf 1053937981793255562)) (node (lf 66526963769417) (lf 1080976068271767616) (lf 66526963769417) (lf 66526963769417)) (node (lf 2056315) (lf 81370839941128) (lf 2056315) (lf 2056315))) (node (node (lf 86321394720901) (lf 1135014318951071772) (lf 13288128550) (lf 86321394720901)) (node (lf 138551150198940) (lf 900805692213346332) (lf 138551150198940) (lf 138551150198940)) (node (lf 1135030266232406172) (lf 1080981566367072342) (lf 1135030266232406172) (lf 1135030266232406172)) (node (lf 2056439) (lf 6272559594774731063308) (lf 2056439) (lf 2056439))) (node (node (lf 3691175955) (lf 138549404860468) (lf 7453376416366379712562) (lf 3691175955)) (node (lf 57730333745161) (lf 138546787123244) (lf 57730333745161) (lf 57730333745161)) (node (lf 16577781959) (lf 1099000914557960212) (lf 16577781959) (lf 16577781959)) (node (lf 3260709) (lf 108861046964236) (lf 3260709) (lf 3260709))) (node (node (lf 270351) (lf 109964249989192) (lf 115461874925636) (lf 270351)) (node (lf 8781650092016033906830) (lf 1135017065582231604) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16040943791) (lf 107764958167108) (lf 16040943791) (lf 16040943791)) (node (lf 3162451) (lf 945859285773598740) (lf 3162451) (lf 3162451)))) (node (node (node (lf 1105927) (lf 89619861766160) (lf 1098986069003108388) (lf 1105927)) (node (lf 16040452267) (lf 1080943082922835984) (lf 16040452267) (lf 16040452267)) (node (lf 121510733439131) (lf 1135030259721961536) (lf 121510733439131) (lf 121510733439131)) (node (lf 16846119099) (lf 11408850952) (lf 16846119099) (lf 16846119099))) (node (node (lf 5301985295) (lf 113262784528428) (lf 7748434245155675324458) (lf 5301985295)) (node (lf 581699) (lf 900805695434719260) (lf 581699) (lf 581699)) (node (lf 123709890961569) (lf 111063492804616) (lf 123709890961569) (lf 123709890961569)) (node (lf 8658034753) (lf 882782497342259212) (lf 8658034753) (lf 8658034753))) (node (node (lf 1269787) (lf 107214866481210) (lf 972875383026942002) (lf 1269787)) (node (lf 129207314784459) (lf 113257751363628) (lf 129207314784459) (lf 129207314784459)) (node (lf 16846266603) (lf 1826854) (lf 16846266603) (lf 16846266603)) (node (lf 3522863) (lf 972854492306014220) (lf 3522863) (lf 3522863))) (node (node (lf 1826971) (lf 1008919577168183374) (lf 9003002007648207601732) (lf 1826971)) (node (lf 5973368901) (lf 1080981565829988404) (lf 5973368901) (lf 5973368901)) (node (lf 1990771) (lf 14496235583) (lf 1990771) (lf 1990771)) (node (lf 3342685) (lf 891794097059708948) (lf 3342685) (lf 3342685)))) (node (node (node (lf 1138699) (lf 1080953530431176720) (lf 115455700910116) (lf 1138699)) (node (lf 133052920774802) (lf 8265069165716397735952) (lf 133052920774802) (lf 133052920774802)) (node (lf 6241869901) (lf 963880279473832008) (lf 6241869901) (lf 6241869901)) (node (lf 139105067180221) (lf 129754989428744) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 1224996691971784712) (lf 107214061174830) (lf 8117450191423830261802) (lf 1224996691971784712)) (node (lf 8412634141899923931268) (lf 9298167905236374257692) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1876163) (lf 105015978065932) (lf 1876163) (lf 1876163)) (node (lf 3482023) (lf 846770197829599244) (lf 3482023) (lf 3482023))) (node (node (lf 8043618171440365453450) (lf 109962102112320) (lf 1098987173346967622) (lf 8043618171440365453450)) (node (lf 51132458639373) (lf 1008901980485484590) (lf 51132458639373) (lf 51132458639373)) (node (lf 68726792233005) (lf 882810542271004722) (lf 68726792233005) (lf 68726792233005)) (node (lf 3522875) (lf 972858889278357524) (lf 3522875) (lf 3522875))) (node (node (lf 1319057) (lf 119859854639194) (lf 990900776652734534) (lf 1319057)) (node (lf 6241689621) (lf 113254932676662) (lf 6241689621) (lf 6241689621)) (node (lf 8121131123) (lf 16375513183) (lf 8121131123) (lf 8121131123)) (node (lf 3342697) (lf 972858890352525332) (lf 3342697) (lf 3342697))))) (node (node (node (node (lf 1204357) (lf 3506553) (lf 972870983906312228) (lf 1204357)) (node (lf 10847144912192639614982) (lf 702640714760290320) (lf 120960775323736) (lf 10847144912192639614982)) (node (lf 9076798002144061472918) (lf 918844280247222336) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16577880279) (lf 990868890009567240) (lf 16577880279) (lf 16577880279))) (node (node (lf 24740152582149) (lf 918841536836894748) (lf 97863514603558) (lf 24740152582149)) (node (lf 138001394393267) (lf 1080949679992438812) (lf 138001394393267) (lf 138001394393267)) (node (lf 139103053766861) (lf 8265105228598277226574) (lf 139103053766861) (lf 139103053766861)) (node (lf 1056879) (lf 972892974139195400) (lf 1056879) (lf 1056879))) (node (node (lf 14161436819) (lf 109964249595956) (lf 909830490767835186) (lf 14161436819)) (node (lf 8486466154191170060422) (lf 131948911968300) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7852564549) (lf 882810540257738772) (lf 7852564549) (lf 7852564549)) (node (lf 3473693) (lf 990895281510514700) (lf 3473693) (lf 3473693))) (node (node (lf 103914386137229) (lf 138551552344128) (lf 129754989428840) (lf 103914386137229)) (node (lf 1062970472097415308) (lf 119852807749684) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 1957999) (lf 134153237921908) (lf 1957999) (lf 1957999)) (node (lf 3162443) (lf 765693307493105684) (lf 3162443) (lf 3162443)))) (node (node (node (lf 2483101701) (lf 3539327) (lf 1540132) (lf 2483101701)) (node (lf 59926403964965) (lf 1080943082922737680) (lf 9003074072938827055186) (lf 59926403964965)) (node (lf 14564384969) (lf 1008919572671742016) (lf 14564384969) (lf 14564384969)) (node (lf 8389615675) (lf 97859890610184) (lf 8389615675) (lf 8389615675))) (node (node (lf 702640716170477700) (lf 4496719916) (lf 14093533222) (lf 702640716170477700)) (node (lf 516155) (lf 918820090991345692) (lf 516155) (lf 516155)) (node (lf 778319) (lf 1080983765390327898) (lf 778319) (lf 778319)) (node (lf 2023663) (lf 7453151215494289850380) (lf 2023663) (lf 2023663))) (node (node (lf 1237127) (lf 13086752822) (lf 891810589734125618) (lf 1237127)) (node (lf 118760746303684) (lf 981894675969933356) (lf 118760746303684) (lf 118760746303684)) (node (lf 66528037642341) (lf 107764957872164) (lf 66528037642341) (lf 66528037642341)) (node (lf 3211559) (lf 8707773006888699510796) (lf 3211559) (lf 3211559))) (node (node (lf 188431) (lf 927853684363739212) (lf 129755526299716) (lf 188431)) (node (lf 5839151123) (lf 1008918473160097844) (lf 5839151123) (lf 5839151123)) (node (lf 8855513644349823500462) (lf 13557555274) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3408215) (lf 1062952876085444628) (lf 3408215) (lf 3408215)))) (node (node (node (lf 4765048839) (lf 89619861864464) (lf 1062958370958917668) (lf 4765048839)) (node (lf 1433745) (lf 7896107262643771342864) (lf 1433745) (lf 1433745)) (node (lf 120410684874907) (lf 7896125307828606435400) (lf 120410684874907) (lf 120410684874907)) (node (lf 70926889558125) (lf 882803388063301640) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 13892722831) (lf 123156241842220) (lf 9002812842170206535722) (lf 13892722831)) (node (lf 1630403) (lf 8043699236229295472668) (lf 1630403) (lf 1630403)) (node (lf 1153045214564941984) (lf 120959097602056) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 17249050865) (lf 990868890009763852) (lf 17249050865) (lf 17249050865))) (node (node (lf 6107127827) (lf 927843788759089210) (lf 1062947375842918450) (lf 6107127827)) (node (lf 8043708269824413548682) (lf 1008926169741606956) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 16040943787) (lf 1004410480452206634) (lf 16040943787) (lf 16040943787)) (node (lf 3391797) (lf 8707854071681992327180) (lf 3391797) (lf 3391797))) (node (node (lf 1564815) (lf 113262784872526) (lf 111063962566726) (lf 1564815)) (node (lf 7852499027) (lf 1080983764853276724) (lf 7852499027) (lf 7852499027)) (node (lf 16577896691) (lf 14764703807) (lf 16577896691) (lf 16577896691)) (node (lf 3440993) (lf 8707773011286746021908) (lf 3440993) (lf 3440993)))) (node (node (node (lf 5033517067) (lf 1135014318145765392) (lf 1062968266563715108) (lf 5033517067)) (node (lf 64324987412501) (lf 963849493148254224) (lf 64324987412501) (lf 64324987412501)) (node (lf 51133398229021) (lf 981894677983346760) (lf 51133398229021) (lf 51133398229021)) (node (lf 141304224719037) (lf 945863679390810120) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 87970662170764) (lf 927837191689322542) (lf 8707755008982864412714) (lf 87970662170764)) (node (lf 47834058006599) (lf 95661806960684) (lf 47834058006599) (lf 47834058006599)) (node (lf 1892547) (lf 9396019212) (lf 1892547) (lf 1892547)) (node (lf 3227913) (lf 7969759128750899150860) (lf 3227913) (lf 3227913))) (node (node (lf 85837127537679366701088780) (lf 112155286855744) (lf 14094401618) (lf 85837127537679366701088780)) (node (lf 12249124504285601103884) (lf 7527172397661583638574) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 110016824881924623630434348) (lf 11946156082) (lf 110016824881924623630434348) (lf 110016824881924623630434348)) (node (lf 3440961) (lf 1098959680723779604) (lf 3440961) (lf 3440961))) (node (node (lf 303139) (lf 1080987068958376032) (lf 118760812511306) (lf 303139)) (node (lf 65426915254343) (lf 8053588022) (lf 65426915254343) (lf 65426915254343)) (node (lf 8121131109) (lf 1004423677276291154) (lf 8121131109) (lf 8121131109)) (node (lf 3342701) (lf 8707854076080038838292) (lf 3342701) (lf 3342701))))) (node (node (node (node (lf 1204359) (lf 3375485) (lf 103366038798372) (lf 1204359)) (node (lf 90068884532267570048622626) (lf 900799095143497744) (lf 14764802140) (lf 90068884532267570048622626)) (node (lf 5973401673) (lf 1008916274136809536) (lf 5973401673) (lf 5973401673)) (node (lf 70926621122665) (lf 765693303332175880) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 42333143932933) (lf 981874339434151964) (lf 118759872987174) (lf 42333143932933)) (node (lf 7010609527555859234970) (lf 85766202359836) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 123709890863261) (lf 8855446074954330406990) (lf 123709890863261) (lf 123709890863261)) (node (lf 974959) (lf 1062968266563715080) (lf 974959) (lf 974959))) (node (node (lf 3556941843) (lf 112163272884276) (lf 103366039240754) (lf 3556941843)) (node (lf 57729259987013) (lf 109955995140140) (lf 57729259987013) (lf 57729259987013)) (node (lf 15906676933) (lf 14966489108) (lf 15906676933) (lf 15906676933)) (node (lf 3408159) (lf 7453367388276404027404) (lf 3408159) (lf 3408159))) (node (node (lf 6936696433977169445004) (lf 927851487487967304) (lf 108864805060676) (lf 6936696433977169445004)) (node (lf 12322920488879339913230) (lf 138546787123252) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 7584210991) (lf 13153894463) (lf 7584210991) (lf 7584210991)) (node (lf 3391821) (lf 7231925398996240449556) (lf 3391821) (lf 3391821)))) (node (node (node (lf 4630618117) (lf 117660831105059) (lf 129754989428772) (lf 4630618117)) (node (lf 1351139264859291684) (lf 963849490866290704) (lf 1098997064119681112) (lf 1351139264859291684)) (node (lf 51133398278219) (lf 117655797940288) (lf 51133398278219) (lf 51133398278219)) (node (lf 16980599027) (lf 294920) (lf 16980599027) (lf 16980599027))) (node (node (lf 918820095354028164) (lf 10939269164) (lf 15838576678) (lf 918820095354028164)) (node (lf 1564847) (lf 1008892084880932892) (lf 1564847) (lf 1564847)) (node (lf 1827023) (lf 1135039055815180400) (lf 1827023) (lf 1827023)) (node (lf 9445859000902036996286) (lf 8117234002149041668108) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 1237141) (lf 117660831105078) (lf 909824988243640370) (lf 1237141)) (node (lf 50033081294923) (lf 1135017065582231596) (lf 50033081294923) (lf 50033081294923)) (node (lf 13282196222757368004680) (lf 1826852) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3309867) (lf 120955675049996) (lf 3309867) (lf 3309867))) (node (node (lf 1319067) (lf 1008918477656555596) (lf 945863680867319876) (lf 1319067)) (node (lf 133605092909203) (lf 963883575726948404) (lf 133605092909203) (lf 133605092909203)) (node (lf 13577380161132323242088) (lf 1004418179181199434) (lf 13577380161132323242088) (lf 13577380161132323242088)) (node (lf 3293529) (lf 107762072190996) (lf 3293529) (lf 3293529)))) (node (node (node (lf 40133315338247) (lf 918841536031588368) (lf 14093533220) (lf 40133315338247)) (node (lf 16107552912) (lf 900799098364952592) (lf 16107552912) (lf 16107552912)) (node (lf 9224371956933029675162) (lf 918844283200045128) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 14020102025499227619420) (lf 97863514603528) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 13892706439) (lf 13087211564) (lf 945859287249993770) (lf 13892706439)) (node (lf 5167980613) (lf 7896134290838605381660) (lf 5167980613) (lf 5167980613)) (node (lf 827459) (lf 134153237331976) (lf 827459) (lf 827459)) (node (lf 3162371) (lf 765688905285812236) (lf 3162371) (lf 3162371))) (node (node (lf 10537361547) (lf 981891933633462330) (lf 13154877508) (lf 10537361547)) (node (lf 1679437) (lf 1080987063388209196) (lf 1679437) (lf 1679437)) (node (lf 1941613) (lf 990896932791222314) (lf 1941613) (lf 1941613)) (node (lf 3424567) (lf 9003074034455920082956) (lf 3424567) (lf 3424567))) (node (node (lf 4362346525) (lf 1008923977362178134) (lf 13288407110) (lf 4362346525)) (node (lf 7852417045) (lf 123153356161076) (lf 7852417045) (lf 7852417045)) (node (lf 16577880275) (lf 852031) (lf 16577880275) (lf 16577880275)) (node (lf 3539297) (lf 9932963860) (lf 3539297) (lf 3539297)))) (node (node (node (lf 13624254603) (lf 878297595318222876) (lf 1098999263142838308) (lf 13624254603)) (node (lf 30239992635415) (lf 9298140877041540218896) (lf 30239992635415) (lf 30239992635415)) (node (lf 6510321693) (lf 9298167929425630068808) (lf 6510321693) (lf 6510321693)) (node (lf 139104664527069) (lf 1098986069003108360) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 3422724115) (lf 981891932828155950) (lf 118758665027626) (lf 3422724115)) (node (lf 98531217821732469624815622) (lf 109955995041836) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1925283) (lf 990896930777956364) (lf 1925283) (lf 1925283)) (node (lf 3244301) (lf 846774595876175884) (lf 3244301) (lf 3244301))) (node (node (lf 10478164982626875768844) (lf 117660831105088) (lf 15839232108) (lf 10478164982626875768844)) (node (lf 130306960629963) (lf 113254932594740) (lf 130306960629963) (lf 130306960629963)) (node (lf 132507057873101) (lf 1098983324385181746) (lf 132507057873101) (lf 132507057873101)) (node (lf 3547567) (lf 9932423188) (lf 3547567) (lf 3547567))) (node (node (lf 1400995) (lf 131952335061104) (lf 134153975529546) (lf 1400995)) (node (lf 103367511432038389123694614) (lf 1008919572671742006) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 138554908754148) (lf 120959097700444) (lf 138554908754148) (lf 138554908754148)) (node (lf 3441009) (lf 9003074038853966594068) (lf 3441009) (lf 3441009)))))) (node (node (node (node (node (lf 90117) (lf 3277173) (lf 129749620146212) (lf 90117)) (node (lf 10773348927599370608674) (lf 138551552344184) (lf 1098989367538286666) (lf 10773348927599370608674)) (node (lf 119311441649815) (lf 927843783054721082) (lf 119311441649815) (lf 119311441649815)) (node (lf 16913440996) (lf 666609712007053320) (lf 16913440996) (lf 16913440996))) (node (node (lf 13624500363) (lf 878304192388087836) (lf 11408850982) (lf 13624500363)) (node (lf 1531963) (lf 9298239956233342550032) (lf 1531963) (lf 1531963)) (node (lf 6241755165) (lf 8265105227498765598796) (lf 6241755165) (lf 6241755165)) (node (lf 9445872513900345131196) (lf 13556596744) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 10403094675) (lf 107214061633582) (lf 8707809052178392956970) (lf 10403094675)) (node (lf 127007083520135) (lf 123151745187884) (lf 127007083520135) (lf 127007083520135)) (node (lf 7315726437) (lf 105013292859412) (lf 7315726437) (lf 7315726437)) (node (lf 3457297) (lf 8117369110137863028748) (lf 3457297) (lf 3457297))) (node (node (lf 121506572230797) (lf 123151745310784) (lf 1098993770416734290) (lf 121506572230797)) (node (lf 130305886822541) (lf 900822184887795764) (lf 130305886822541) (lf 130305886822541)) (node (lf 139104127590605) (lf 1540191) (lf 139104127590605) (lf 139104127590605)) (node (lf 3342661) (lf 1098959680723795988) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1597579) (lf 3539325) (lf 945853783786012708) (lf 1597579)) (node (lf 129204361715851) (lf 1080943082922672144) (lf 134156257230956) (lf 129204361715851)) (node (lf 6510288969) (lf 963882476215304256) (lf 6510288969) (lf 6510288969)) (node (lf 13872496543863466164312) (lf 9932275720) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 86321394720907) (lf 1080971123422527516) (lf 945863679390810150) (lf 86321394720907)) (node (lf 139100906021021) (lf 1008892084880834588) (lf 139100906021021) (lf 139100906021021)) (node (lf 1135030266232520860) (lf 8855446079352376918102) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 2105583) (lf 1099008059235991560) (lf 2105583) (lf 2105583))) (node (node (lf 10537312389) (lf 123156241842228) (lf 882803390479368242) (lf 10537312389)) (node (lf 57730333745221) (lf 123151745286188) (lf 57730333745221) (lf 57730333745221)) (node (lf 7047274535) (lf 105013293416468) (lf 7047274535) (lf 7047274535)) (node (lf 3178789) (lf 882782499758440460) (lf 3178789) (lf 3178789))) (node (node (lf 8117414157133615890572) (lf 1080973874818842696) (lf 8117477227315245695044) (lf 8117414157133615890572)) (node (lf 999912930287337614) (lf 1008916274136809524) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 16175194319) (lf 1004418178778546244) (lf 16175194319) (lf 16175194319)) (node (lf 3457359) (lf 8707664924895688933396) (lf 3457359) (lf 3457359)))) (node (node (node (lf 13221601413) (lf 107212047745040) (lf 990899676335603748) (lf 13221601413)) (node (lf 11142328850567594852366) (lf 927820693310537744) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 104576584825608357357895706) (lf 1135026961187029056) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16846315707) (lf 134148203511816) (lf 16846315707) (lf 16846315707))) (node (node (lf 3154255887) (lf 112161125400620) (lf 1062970465587003430) (lf 3154255887)) (node (lf 1441222253865320480) (lf 8043681221830785957916) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 12987084341976450695200) (lf 105015306240008) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 8658067521) (lf 765688905285795852) (lf 8658067521) (lf 8658067521))) (node (node (lf 1777813) (lf 138549404860470) (lf 129754318340146) (lf 1777813)) (node (lf 99740291233317385788735498) (lf 1080976068271767596) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7315742763) (lf 134155384815652) (lf 7315742763) (lf 7315742763)) (node (lf 3408175) (lf 8117513225325939146764) (lf 3408175) (lf 3408175))) (node (node (lf 1269911) (lf 963883583041880142) (lf 9002983993249698086980) (lf 1269911)) (node (lf 1089990970752647314) (lf 1135020364117164084) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 16175194349) (lf 14094426194) (lf 16175194349) (lf 16175194349)) (node (lf 3539291) (lf 8707745989688981749780) (lf 3539291) (lf 3539291)))) (node (node (node (lf 1188989884648439812) (lf 981891930814890000) (lf 16375513124) (lf 1188989884648439812)) (node (lf 92487031319405306755432466) (lf 9298077826646756917264) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 53332555817037) (lf 8043744296414825070664) (lf 53332555817037) (lf 53332555817037)) (node (lf 139105067245789) (lf 115461338054664) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 18143082815497) (lf 107214061092910) (lf 1098981674580869162) (lf 18143082815497)) (node (lf 125907840311429) (lf 8265123215508996046876) (lf 125907840311429) (lf 125907840311429)) (node (lf 1892581) (lf 860280996711710732) (lf 1892581) (lf 1892581)) (node (lf 3293443) (lf 990868890009780236) (lf 3293443) (lf 3293443))) (node (node (lf 12550627467) (lf 107214866939962) (lf 1062957276816310340) (lf 12550627467)) (node (lf 51132458688525) (lf 138546787581996) (lf 51132458688525) (lf 51132458688525)) (node (lf 68727060930637) (lf 1098983323848310826) (lf 68727060930637) (lf 68727060930637)) (node (lf 3440955) (lf 891794094777729044) (lf 3440955) (lf 3440955))) (node (node (lf 1319069) (lf 1008926176385433690) (lf 945864780378947654) (lf 1319069)) (node (lf 5973254165) (lf 102258876825654) (lf 5973254165) (lf 5973254165)) (node (lf 9224480056519836713138) (lf 15839518828) (lf 9224480056519836713138) (lf 9224480056519836713138)) (node (lf 3178857) (lf 945837292588253204) (lf 3178857) (lf 3178857))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3424633) (lf 882798990016725028) (lf 77978150488493595035746308)) (node (lf 30239724199943) (lf 7379400270195359711248) (lf 14093713490) (lf 30239724199943)) (node (lf 9076798002144061571270) (lf 7527172404258653405242) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 8121147479) (lf 103363488350216) (lf 8121147479) (lf 8121147479))) (node (node (lf 24740152582155) (lf 107212853215260) (lf 882803388063301670) (lf 24740152582155)) (node (lf 11585104751532957843482) (lf 900805692213264412) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 123709890977997) (lf 1008918474770874444) (lf 123709890977997) (lf 123709890977997)) (node (lf 9445872510601273245884) (lf 851976) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 14161207443) (lf 10939269172) (lf 1062942977796407338) (lf 14161207443)) (node (lf 8486466157489772093634) (lf 4295409708) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 7852630117) (lf 1004400583371014164) (lf 7852630117) (lf 7852630117)) (node (lf 3293461) (lf 12617613324) (lf 3293461) (lf 3293461))) (node (node (lf 103914654638221) (lf 10939727936) (lf 1098997068951617624) (lf 103914654638221)) (node (lf 1062962225558880396) (lf 112155286831156) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 1135039063399416012) (lf 120959098388572) (lf 1135039063399416012) (lf 1135039063399416012)) (node (lf 3260743) (lf 93468420816916) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1089541) (lf 3441023) (lf 1062947375842476068) (lf 1089541)) (node (lf 1053944578863022218) (lf 918813493921480720) (lf 8707854110164899299410) (lf 1053944578863022218)) (node (lf 12691900407449987498056) (lf 112158239719488) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 8389615731) (lf 1062930883167813640) (lf 8389615731) (lf 8389615731))) (node (node (lf 112709673787525) (lf 95668450738220) (lf 990900775847247910) (lf 112709673787525)) (node (lf 138551150198940) (lf 918820090991263772) (lf 138551150198940) (lf 138551150198940)) (node (lf 794719) (lf 8855446081551400173658) (lf 794719) (lf 794719)) (node (lf 2056431) (lf 6567707499954620760076) (lf 2056431) (lf 2056431))) (node (node (lf 5838659603) (lf 138551552344116) (lf 108863597101106) (lf 5838659603)) (node (lf 119310502125765) (lf 918844280247222316) (lf 119310502125765) (lf 119310502125765)) (node (lf 135255904018630) (lf 122607492284452) (lf 135255904018630) (lf 135255904018630)) (node (lf 3309861) (lf 8707754992490189996044) (lf 3309861) (lf 3309861))) (node (node (lf 778273) (lf 1135017065582231587) (lf 118760409858116) (lf 778273)) (node (lf 1728595) (lf 927853678659469364) (lf 1728595) (lf 1728595)) (node (lf 16040911055) (lf 1062972120760156228) (lf 16040911055) (lf 16040911055)) (node (lf 3227987) (lf 972880883537870868) (lf 3227987) (lf 3227987)))) (node (node (node (lf 1543577607) (lf 89619861782544) (lf 13288128548) (lf 1543577607)) (node (lf 16040452239) (lf 79172890787856) (lf 16040452239) (lf 16040452239)) (node (lf 138003542139083) (lf 131949449314368) (lf 138003542139083) (lf 138003542139083)) (node (lf 9298289549712696230074) (lf 945849385739436040) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 9731956875) (lf 117658683621420) (lf 7969795174040592597034) (lf 9731956875)) (node (lf 614467) (lf 9298059818845317169180) (lf 614467) (lf 614467)) (node (lf 1153045214564942040) (lf 1564680) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 8657969249) (lf 891789696731217932) (lf 8657969249) (lf 8657969249))) (node (node (lf 3959660571) (lf 900827140340645946) (lf 8707836078174203740210) (lf 3959660571)) (node (lf 120410282221707) (lf 1008923970718318636) (lf 120410282221707) (lf 120410282221707)) (node (lf 15906726091) (lf 860285396771553322) (lf 15906726091) (lf 15906726091)) (node (lf 3162419) (lf 8707836057283482812428) (lf 3162419) (lf 3162419))) (node (node (lf 1237135) (lf 1008919579315667022) (lf 1062957271447568452) (lf 1237135)) (node (lf 7852466259) (lf 117655797940276) (lf 7852466259) (lf 7852466259)) (node (lf 7852679251) (lf 14497079384) (lf 7852679251) (lf 7852679251)) (node (lf 3318163) (lf 9002902902068126203924) (lf 3318163) (lf 3318163)))) (node (node (node (lf 2885787659) (lf 1080971122617221136) (lf 1098993765584617508) (lf 2885787659)) (node (lf 1089973376418857106) (lf 8855364976076177129488) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 8389369947) (lf 9298122893429356281928) (lf 8389369947) (lf 8389369947)) (node (lf 139105067049149) (lf 134153036005384) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 1224996691971768328) (lf 900827139535339566) (lf 8707746001783609655338) (lf 1224996691971768328)) (node (lf 1026930679425286276) (lf 1080949680529866780) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1876131) (lf 122608164110348) (lf 1876131) (lf 1876131)) (node (lf 3383707) (lf 7231889365801174908940) (lf 3383707) (lf 3383707))) (node (node (lf 1286173) (lf 109964249595968) (lf 13557530698) (lf 1286173)) (node (lf 59928551661581) (lf 95665565106222) (lf 59928551661581) (lf 59928551661581)) (node (lf 110016824881924623630630988) (lf 882803389875388466) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (node (lf 3350935) (lf 990873288056274964) (lf 3350935) (lf 3350935))) (node (node (lf 1843361) (lf 1135026963804553306) (lf 1098987168515031110) (lf 1843361)) (node (lf 7852498965) (lf 117653516058678) (lf 7852498965) (lf 7852498965)) (node (lf 8389566579) (lf 16376389748) (lf 8389566579) (lf 8389566579)) (node (lf 3178861) (lf 8707836061681529323540) (lf 3178861) (lf 3178861))))) (node (node (node (node (lf 1335429) (lf 3539321) (lf 990885382684229668) (lf 1335429)) (node (lf 1400875) (lf 79168327221264) (lf 14496366680) (lf 1400875)) (node (lf 9076798001593970114710) (lf 927851479636181056) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16577781975) (lf 1062926485121237000) (lf 16577781975) (lf 16577781975))) (node (node (lf 24740957921293) (lf 927831143905607708) (lf 1062947375842476070) (lf 24740957921293)) (node (lf 103916399583387) (lf 85769960390684) (lf 103916399583387) (lf 103916399583387)) (node (lf 121510733389981) (lf 8855401038958056620110) (lf 121510733389981) (lf 121510733389981)) (node (lf 1056863) (lf 115455700910088) (lf 1056863) (lf 1056863))) (node (node (lf 7748434236364146507923) (lf 112155286732835) (lf 12617924658) (lf 7748434236364146507923)) (node (lf 8486466157489704943750) (lf 8053506092) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7852564517) (lf 909832138022010900) (lf 7852564517) (lf 7852564517)) (node (lf 3490077) (lf 103363489103884) (lf 3490077) (lf 3490077))) (node (node (lf 121506572181645) (lf 918844286085726280) (lf 134153036005480) (lf 121506572181645)) (node (lf 1695823) (lf 123151745286196) (lf 1695823) (lf 1695823)) (node (lf 7584211051) (lf 134155385405556) (lf 7584211051) (lf 7584211051)) (node (lf 3244363) (lf 8707628896098669903892) (lf 3244363) (lf 3244363)))) (node (node (node (lf 4630585349) (lf 89620667195420) (lf 118759872987172) (lf 4630585349)) (node (lf 59926403964941) (lf 79172890689552) (lf 8707854113463434182744) (lf 59926403964941)) (node (lf 15101272265) (lf 113257751363648) (lf 15101272265) (lf 15101272265)) (node (lf 8255332411) (lf 12616761352) (lf 8255332411) (lf 8255332411))) (node (node (lf 7526974222789667537028) (lf 10939187244) (lf 14496235558) (lf 7526974222789667537028)) (node (lf 516151) (lf 927827290380304412) (lf 516151) (lf 516151)) (node (lf 1843423) (lf 1080987063925211232) (lf 1843423) (lf 1843423)) (node (lf 2023615) (lf 81373255860236) (lf 2023615) (lf 2023615))) (node (node (lf 1761431) (lf 109964249595958) (lf 9002902918560800620594) (lf 1761431)) (node (lf 14497161414) (lf 1008916274136809516) (lf 14497161414) (lf 14497161414)) (node (lf 66528037642313) (lf 122608700391460) (lf 66528037642313) (lf 66528037642313)) (node (lf 3309863) (lf 9002920912068589207564) (lf 3309863) (lf 3309863))) (node (node (lf 516111) (lf 927853686511222860) (lf 134153572876356) (lf 516111)) (node (lf 7718264915) (lf 1080976068271767604) (lf 7718264915) (lf 7718264915)) (node (lf 1974385) (lf 13556768842) (lf 1974385) (lf 1974385)) (node (lf 3424599) (lf 1098981673104474132) (lf 3424599) (lf 3424599)))) (node (node (node (lf 13355835527) (lf 107212047908880) (lf 1098987168514752548) (lf 13355835527)) (node (lf 1974447) (lf 8043681215233716191248) (lf 1974447) (lf 1974447)) (node (lf 138003407790235) (lf 8043699260418551283784) (lf 138003407790235) (lf 138003407790235)) (node (lf 68727329366109) (lf 891810587452260360) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 11745222795) (lf 123158389325868) (lf 882808892466692138) (lf 11745222795)) (node (lf 1663171) (lf 8265060165114212745244) (lf 1663171) (lf 1663171)) (node (lf 1153045214564909216) (lf 12818645000) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 17249050849) (lf 76972793561100) (lf 17249050849) (lf 17249050849))) (node (node (lf 3959644171) (lf 927848738104918074) (lf 1098976173398753330) (lf 3959644171)) (node (lf 8634004080183119200394) (lf 1080983764853276716) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16846250187) (lf 12819185706) (lf 16846250187) (lf 16846250187)) (node (lf 3424565) (lf 9003001976861882023948) (lf 3424565) (lf 3424565))) (node (node (lf 8191210140627507527822) (lf 1135020366734786638) (lf 115462009143366) (lf 8191210140627507527822)) (node (lf 6241804309) (lf 119854821228596) (lf 6241804309) (lf 6241804309)) (node (lf 16846332147) (lf 14765514844) (lf 16846332147) (lf 16846332147)) (node (lf 3473761) (lf 115458653700116) (lf 3473761) (lf 3473761)))) (node (node (node (lf 9597722763) (lf 89620667007004) (lf 1098997064119549988) (lf 9597722763)) (node (lf 64324987297813) (lf 8265123208911926280208) (lf 64324987297813) (lf 64324987297813)) (node (lf 68725718605853) (lf 9298140907827865796680) (lf 68725718605853) (lf 68725718605853)) (node (lf 141304224653533) (lf 972885277557686280) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 1204243) (lf 927848737299611694) (lf 111062083518506) (lf 1204243)) (node (lf 98531217821735768226848834) (lf 3624304684) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 1892515) (lf 14966423564) (lf 1892515) (lf 1892515)) (node (lf 3293449) (lf 8117333081340843999244) (lf 3293449) (lf 3293449))) (node (node (lf 10478164982626875818004) (lf 112163272884288) (lf 14497054808) (lf 10478164982626875818004)) (node (lf 121509793849541) (lf 9298059828740921819182) (lf 121509793849541) (lf 121509793849541)) (node (lf 110016824868412175078228012) (lf 1004418177570586674) (lf 110016824868412175078228012) (lf 110016824868412175078228012)) (node (lf 3473729) (lf 765693303332323348) (lf 3473729) (lf 3473729))) (node (node (lf 319523) (lf 123158389522528) (lf 120959835799626) (lf 319523)) (node (lf 103367511432038939215151174) (lf 138546787123254) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 8121131061) (lf 1062972121699680338) (lf 8121131061) (lf 8121131061)) (node (lf 3285391) (lf 9003001981259928535060) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 1335431) (lf 3391869) (lf 882803388063301668) (lf 1335431)) (node (lf 90068884478223274941366282) (lf 918813493921415184) (lf 129757136912476) (lf 90068884478223274941366282)) (node (lf 8120901719) (lf 1080973869248479296) (lf 8120901719) (lf 8120901719)) (node (lf 66528306077785) (lf 801722100888010760) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 42334217674757) (lf 981891931620196380) (lf 120958896275494) (lf 42334217674757)) (node (lf 9224227824150620029098) (lf 900805692213329948) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 139103322218653) (lf 1080977168320561230) (lf 139103322218653) (lf 139103322218653)) (node (lf 909407) (lf 1098997064119549960) (lf 909407) (lf 909407))) (node (node (lf 3557007381) (lf 113262784528436) (lf 1062952878098710578) (lf 3557007381)) (node (lf 40136939708425) (lf 112155286831148) (lf 40136939708425) (lf 40136939708425)) (node (lf 16443547845) (lf 945860935041040404) (lf 16443547845) (lf 16443547845)) (node (lf 3440927) (lf 107761535320076) (lf 3440927) (lf 3440927))) (node (node (lf 8117288054694580748428) (lf 963880284506996808) (lf 7969885260326791331908) (lf 8117288054694580748428)) (node (lf 131405532717255) (lf 918844280247222324) (lf 131405532717255) (lf 131405532717255)) (node (lf 7449960495) (lf 13154902084) (lf 7449960495) (lf 7449960495)) (node (lf 3490125) (lf 7305712375291212873748) (lf 3490125) (lf 3490125)))) (node (node (node (lf 2483200005) (lf 119859854393379) (lf 134153036005412) (lf 2483200005)) (node (lf 1351139264859291660) (lf 79172890705936) (lf 9003074076237361938520) (lf 1351139264859291660)) (node (lf 67626206978123) (lf 1135024762163740736) (lf 67626206978123) (lf 67626206978123)) (node (lf 16980599019) (lf 118753161674760) (lf 16980599019) (lf 16980599019))) (node (node (lf 918820095555379332) (lf 4496818220) (lf 16375513126) (lf 918820095555379332)) (node (lf 175926223028256) (lf 1080949679992602652) (lf 175926223028256) (lf 175926223028256)) (node (lf 1843297) (lf 105012755791880) (lf 1843297) (lf 1843297)) (node (lf 2105473) (lf 666609717644263436) (lf 2105473) (lf 2105473))) (node (node (lf 14563860629) (lf 119859854393398) (lf 115460666966066) (lf 14563860629)) (node (lf 99740291233317385855918146) (lf 927853678659469356) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 13282196226605860044872) (lf 122609640030244) (lf 13282196226605860044872) (lf 13282196226605860044872)) (node (lf 3375405) (lf 9396092940) (lf 3375405) (lf 3375405))) (node (node (lf 1319063) (lf 1008918479804039244) (lf 9002956971651933814852) (lf 1319063)) (node (lf 133605361344659) (lf 981897974504865844) (lf 133605361344659) (lf 133605361344659)) (node (lf 1657386792662171752) (lf 990902981514461258) (lf 1657386792662171752) (lf 1657386792662171752)) (node (lf 3359067) (lf 7748515297854340235284) (lf 3359067) (lf 3359067)))) (node (node (node (lf 40133315338245) (lf 927831143100301328) (lf 14496235556) (lf 40133315338245)) (node (lf 1466419) (lf 9298059812248247402512) (lf 1466419) (lf 1466419)) (node (lf 9224371956933029609626) (lf 9298077857433082495048) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 14020102025499227553884) (lf 1062947375842476040) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 13892968591) (lf 138549404860460) (lf 972880885014265898) (lf 13892968591)) (node (lf 97926681079912863791333380) (lf 8043708243428550230044) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 876647) (lf 134155384815624) (lf 876647) (lf 876647)) (node (lf 3187075) (lf 801717702841647116) (lf 3187075) (lf 3187075))) (node (node (lf 12550643867) (lf 1008908582051905594) (lf 945863686504464452) (lf 12550643867)) (node (lf 51132458688581) (lf 123153356161068) (lf 51132458688581) (lf 51132458688581)) (node (lf 68727060930667) (lf 1004423674591936554) (lf 68727060930667) (lf 68727060930667)) (node (lf 3506487) (lf 81366410887188) (lf 3506487) (lf 3506487))) (node (node (lf 6509830173) (lf 1080981571400237142) (lf 129755660517446) (lf 6509830173)) (node (lf 6241853509) (lf 1135030259721961524) (lf 6241853509) (lf 6241853509)) (node (lf 16577880243) (lf 1564776) (lf 16577880243) (lf 16577880243)) (node (lf 3162467) (lf 129752305074196) (lf 3162467) (lf 3162467)))) (node (node (node (lf 11476787339) (lf 89620667072540) (lf 129749620686884) (lf 11476787339)) (node (lf 65424633258023) (lf 8855446040869469945872) (lf 65424633258023) (lf 65424633258023)) (node (lf 68725987057741) (lf 1080973869785677896) (lf 68725987057741) (lf 68725987057741)) (node (lf 139104664527037) (lf 13288128520) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 5570207763) (lf 1008901984982138926) (lf 120957688315946) (lf 5570207763)) (node (lf 118211393167559) (lf 112155286732844) (lf 118211393167559) (lf 118211393167559)) (node (lf 1990851) (lf 105012756545548) (lf 1990851) (lf 1990851)) (node (lf 3293453) (lf 7231925394598193938444) (lf 3293453) (lf 3293453))) (node (node (lf 86322065875085) (lf 119857706909760) (lf 16376103028) (lf 86322065875085)) (node (lf 121509793849485) (lf 123151745204276) (lf 121509793849485) (lf 121509793849485)) (node (lf 139104127639757) (lf 1099000916571226162) (lf 139104127639757) (lf 139104127639757)) (node (lf 3178821) (lf 945837291111497748) (lf 3178821) (lf 3178821))) (node (node (lf 1466531) (lf 131954482544752) (lf 8117513259410799607882) (lf 1466531)) (node (lf 119311441748167) (lf 1008923970718318646) (lf 119311441748167) (lf 119311441748167)) (node (lf 138554908754148) (lf 1062970471157170268) (lf 138554908754148) (lf 138554908754148)) (node (lf 3457393) (lf 93461307244580) (lf 3457393) (lf 3457393)))))) (node (node (node (node (node (lf 90119) (lf 3252619) (lf 134148203528228) (lf 90119)) (node (lf 10773348923200854310916) (lf 702640709660016656) (lf 9003074068540780544074) (lf 10773348923200854310916)) (node (lf 135804116164807) (lf 963872580610555962) (lf 135804116164807) (lf 135804116164807)) (node (lf 2023543) (lf 76968229961736) (lf 2023543) (lf 2023543))) (node (node (lf 7453250302387237781643) (lf 85766202220572) (lf 1062942977795899430) (lf 7453250302387237781643)) (node (lf 67623924949035) (lf 85765396987932) (lf 67623924949035) (lf 67623924949035)) (node (lf 8389369885) (lf 963882478497087564) (lf 8389369885) (lf 8389369885)) (node (lf 9445872513900345000124) (lf 14093533192) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 12013707411) (lf 1135002774548742190) (lf 8707836073776157229098) (lf 12013707411)) (node (lf 127008023109831) (lf 131948911951916) (lf 127008023109831) (lf 127008023109831)) (node (lf 7852597349) (lf 122605478903828) (lf 7852597349) (lf 7852597349)) (node (lf 3490065) (lf 801717706465624076) (lf 3490065) (lf 3490065))) (node (node (lf 121508719730843) (lf 123158389325888) (lf 990910677894529112) (lf 121508719730843)) (node (lf 130306960629901) (lf 1008908577555300404) (lf 130306960629901) (lf 130306960629901)) (node (lf 9298240007368016167116) (lf 1827004) (lf 9298240007368016167116) (lf 9298240007368016167116)) (node (lf 3162439) (lf 6567806583544469602324) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1335443) (lf 3359103) (lf 972875381952888868) (lf 1335443)) (node (lf 837765199679471754) (lf 79172890624016) (lf 8117540285406610391122) (lf 837765199679471754)) (node (lf 8120967257) (lf 981896874993221696) (lf 8120967257) (lf 8120967257)) (node (lf 13872528070710259417176) (lf 945837291111350280) (lf 13872528070710259417176) (lf 13872528070710259417176))) (node (node (lf 112709673787531) (lf 107212853674012) (lf 972885277557686310) (lf 112709673787531)) (node (lf 12685099164) (lf 1080949679992504348) (lf 12685099164) (lf 12685099164)) (node (lf 9298167940976811278492) (lf 1008923972329013334) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 2105567) (lf 666609713080860684) (lf 2105567) (lf 2105567))) (node (node (lf 85771907383428) (lf 123158389325876) (lf 8707746006181656166450) (lf 85771907383428)) (node (lf 48933166948361) (lf 131948912050220) (lf 48933166948361) (lf 48933166948361)) (node (lf 6912794663) (lf 1062954525352886292) (lf 6912794663) (lf 6912794663)) (node (lf 3195173) (lf 8707745985290935238668) (lf 3195173) (lf 3195173))) (node (node (lf 270363) (lf 109959216431139) (lf 8707773037675025088580) (lf 270363)) (node (lf 1071978770998050958) (lf 1080973869248479284) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 16175194287) (lf 1004421477313478724) (lf 16175194287) (lf 16175194287)) (node (lf 3490127) (lf 882808890990297108) (lf 3490127) (lf 3490127)))) (node (node (node (lf 13221666949) (lf 783715955024183312) (lf 107759119400996) (lf 13221666949)) (node (lf 11142328850567594819598) (lf 963849490866372624) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 121510733439179) (lf 1080987063388209216) (lf 121510733439179) (lf 121510733439179)) (node (lf 16846250203) (lf 311304) (lf 16846250203) (lf 16846250203))) (node (node (lf 5301739535) (lf 112163272884268) (lf 134148204068902) (lf 5301739535)) (node (lf 1597507) (lf 8265042150715703230492) (lf 1597507) (lf 1597507)) (node (lf 12987084341976450662432) (lf 122607492284424) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 8658034801) (lf 801717702841630732) (lf 8658034801) (lf 8658034801))) (node (node (lf 1777825) (lf 138551552344118) (lf 134152364916786) (lf 1777825)) (node (lf 120410416455883) (lf 112158239719468) (lf 120410416455883) (lf 120410416455883)) (node (lf 7181262891) (lf 14966816806) (lf 7181262891) (lf 7181262891)) (node (lf 3457327) (lf 9002956940865608237068) (lf 3457327) (lf 3457327))) (node (node (lf 1269903) (lf 981897979403911246) (lf 990899677141106756) (lf 1269903)) (node (lf 8929206034056095482002) (lf 981902372551442484) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 17248952557) (lf 14093639762) (lf 17248952557) (lf 17248952557)) (node (lf 3178845) (lf 9002893894868871446548) (lf 3178845) (lf 3178845)))) (node (node (node (lf 1188989885118226438) (lf 1008895936393117712) (lf 972892974139195428) (lf 1188989885118226438)) (node (lf 102266595197074) (lf 7896134284241535614992) (lf 102266595197074) (lf 102266595197074)) (node (lf 68725987057755) (lf 8265105225299742343240) (lf 68725987057755) (lf 68725987057755)) (node (lf 139105067245757) (lf 118759872987144) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 1224988445433233416) (lf 837765199141748782) (lf 107763548586026) (lf 1224988445433233416)) (node (lf 1026932878649893058) (lf 9298140883638609985564) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 1925349) (lf 860285394758287372) (lf 1925349) (lf 1925349)) (node (lf 3318163) (lf 1062926485121449996) (lf 3318163) (lf 3318163))) (node (node (lf 14698111115) (lf 1135009371618508858) (lf 1098986073835339844) (lf 14698111115)) (node (lf 59928551710733) (lf 95661807009838) (lf 59928551710733) (lf 59928551710733)) (node (lf 68727060930605) (lf 105015978377266) (lf 68727060930605) (lf 68727060930605)) (node (lf 3473723) (lf 9932406804) (lf 3473723) (lf 3473723))) (node (node (lf 10805813393) (lf 1080983768276009050) (lf 972886378143219782) (lf 10805813393)) (node (lf 7852466197) (lf 109955995140150) (lf 7852466197) (lf 7852466197)) (node (lf 2007157) (lf 16375513151) (lf 2007157) (lf 2007157)) (node (lf 3211625) (lf 9002956945263654748180) (lf 3211625) (lf 3211625))))) (node (node (node (node (lf 1106053) (lf 3449251) (lf 891806189405683748) (lf 1106053)) (node (lf 56628540137479) (lf 7526974222785304559632) (lf 129756465823826) (lf 56628540137479)) (node (lf 8191327264458147414166) (lf 8265042167208377647162) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 8121147447) (lf 882782497342062600) (lf 8121147447) (lf 8121147447))) (node (node (lf 42332338626571) (lf 900827138327379996) (lf 11945787430) (lf 42332338626571)) (node (lf 103916399648939) (lf 981870486713892892) (lf 103916399648939) (lf 103916399648939)) (node (lf 139103322218715) (lf 9298167931624653324364) (lf 139103322218715) (lf 139103322218715)) (node (lf 1056891) (lf 15838576648) (lf 1056891) (lf 1056891))) (node (node (lf 12013756563) (lf 109955995041827) (lf 1098971775352242218) (lf 12013756563)) (node (lf 7896134315035445444742) (lf 109955995058220) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 7315693637) (lf 105015978131476) (lf 7315693637) (lf 7315693637)) (node (lf 3391773) (lf 945859285236727820) (lf 3391773) (lf 3391773))) (node (node (lf 121506840682637) (lf 13087211584) (lf 120958896373852) (lf 121506840682637)) (node (lf 1062970472097464460) (lf 113254932676660) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 1135037413930598604) (lf 122610311987292) (lf 1135037413930598604) (lf 1135037413930598604)) (node (lf 3293511) (lf 7969759133148945661972) (lf 3293511) (lf 3293511)))) (node (node (node (lf 872488965) (lf 3473791) (lf 107764756545572) (lf 872488965)) (node (lf 8633913991695749628042) (lf 927820693310439440) (lf 9003002015344788996178) (lf 8633913991695749628042)) (node (lf 123709622509769) (lf 1135019264605519936) (lf 123709622509769) (lf 123709622509769)) (node (lf 8389615723) (lf 1098959680723648520) (lf 8389615723) (lf 8389615723))) (node (node (lf 112710479126669) (lf 107214061027372) (lf 1062958370958917670) (lf 112710479126669)) (node (lf 16912982172) (lf 7379535384781250838556) (lf 16912982172) (lf 16912982172)) (node (lf 778331) (lf 1008926171352268890) (lf 778331) (lf 778331)) (node (lf 2056415) (lf 846758103201513484) (lf 2056415) (lf 2056415))) (node (node (lf 5838921751) (lf 107214866432054) (lf 7969885250431186681906) (lf 5838921751)) (node (lf 118760746303684) (lf 927851479636181036) (lf 118760746303684) (lf 118760746303684)) (node (lf 66528037642343) (lf 12819333156) (lf 66528037642343) (lf 66528037642343)) (node (lf 3326245) (lf 111060070252556) (lf 3326245) (lf 3326245))) (node (node (lf 221207) (lf 1135017065582231619) (lf 120959433146436) (lf 221207)) (node (lf 6107619411) (lf 963882476215304244) (lf 6107619411) (lf 6107619411)) (node (lf 16040911023) (lf 13289119814) (lf 16040911023) (lf 16040911023)) (node (lf 3277139) (lf 990895282047385620) (lf 3277139) (lf 3277139)))) (node (node (node (lf 2617319431) (lf 107212047826960) (lf 972886377069330468) (lf 2617319431)) (node (lf 131403384971407) (lf 7527172381168909221904) (lf 131403384971407) (lf 131403384971407)) (node (lf 121510733373595) (lf 1135039055815114816) (lf 121510733373595) (lf 121510733373595)) (node (lf 2072701) (lf 1062942977795899400) (lf 2072701) (lf 2072701))) (node (node (lf 9731956871) (lf 119857706909740) (lf 8117369126630537445418) (lf 9731956871)) (node (lf 680003) (lf 7600977378459460927516) (lf 680003) (lf 680003)) (node (lf 1013431976714764448) (lf 778248) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 8657969217) (lf 9395535884) (lf 8657969217) (lf 8657969217))) (node (node (lf 6107144219) (lf 918836589504331834) (lf 9002983983354093436978) (lf 6107144219)) (node (lf 120410416439435) (lf 1080981565829988396) (lf 120410416439435) (lf 120410416439435)) (node (lf 15906726059) (lf 105015978311722) (lf 15906726059) (lf 15906726059)) (node (lf 3326259) (lf 9002983962463372509196) (lf 3326259) (lf 3326259))) (node (node (lf 1564823) (lf 1080977171206242382) (lf 1098986069003403332) (lf 1564823)) (node (lf 5973368853) (lf 1135024762163740724) (lf 5973368853) (lf 5973368853)) (node (lf 7852679219) (lf 14496292952) (lf 7852679219) (lf 7852679219)) (node (lf 3375457) (lf 111060607123476) (lf 3375457) (lf 3375457)))) (node (node (node (lf 5033271307) (lf 107212048367632) (lf 990910671452045348) (lf 5033271307)) (node (lf 29140480991253) (lf 927820696129224720) (lf 29140480991253) (lf 29140480991253)) (node (lf 6241869853) (lf 8265123239698251857992) (lf 6241869853) (lf 6241869853)) (node (lf 141304224719085) (lf 891820483057057800) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 9731956877) (lf 918829992434565166) (lf 9002893906963499352106) (lf 9731956877)) (node (lf 1026932878448541828) (lf 1134992876326813724) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1925351) (lf 1004410478438940684) (lf 1925351) (lf 1925351)) (node (lf 3178761) (lf 7305676342096147333132) (lf 3178761) (lf 3178761))) (node (node (lf 51129237020685) (lf 112155286831139) (lf 1062960575351193674) (lf 51129237020685)) (node (lf 59929625468941) (lf 918829986595995694) (lf 59929625468941) (lf 59929625468941)) (node (lf 110016824881924623630630956) (lf 909832140035276850) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (node (lf 3375425) (lf 81370840072212) (lf 3375425) (lf 3375425))) (node (node (lf 15100813457) (lf 1135026965952036954) (lf 9003074066341757288518) (lf 15100813457)) (node (lf 7852302357) (lf 123151745286198) (lf 7852302357) (lf 7852302357)) (node (lf 8389599349) (lf 1004421478253002834) (lf 8389599349) (lf 8389599349)) (node (lf 3195245) (lf 9002983966861419020308) (lf 3195245) (lf 3195245))))) (node (node (node (node (lf 1597573) (lf 3187075) (lf 93465468026916) (lf 1597573)) (node (lf 32438747504683) (lf 79168461438992) (lf 129756868477016) (lf 32438747504683)) (node (lf 1777753) (lf 963880277192015936) (lf 1777753) (lf 1777753)) (node (lf 135805928259798) (lf 1098955282677071880) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 42333143965709) (lf 927848736091652124) (lf 107764756545574) (lf 42333143965709)) (node (lf 138001394393259) (lf 1134992876326191132) (lf 138001394393259) (lf 138001394393259)) (node (lf 139103053766813) (lf 8265123242996786741326) (lf 139103053766813) (lf 139103053766813)) (node (lf 1007735) (lf 1098993765584617480) (lf 1007735) (lf 1007735))) (node (node (lf 1220629) (lf 112161125400628) (lf 972880885551136818) (lf 1220629)) (node (lf 1646665) (lf 900822184887795756) (lf 1646665) (lf 1646665)) (node (lf 6778560549) (lf 12819005460) (lf 6778560549) (lf 6778560549)) (node (lf 3522845) (lf 1062952875548573708) (lf 3522845) (lf 3522845))) (node (node (lf 121508719730837) (lf 918844288233209928) (lf 1099008064067895404) (lf 121508719730837)) (node (lf 61028197556295) (lf 131948912050228) (lf 61028197556295) (lf 61028197556295)) (node (lf 7584211047) (lf 909834883244310596) (lf 7584211047) (lf 7584211047)) (node (lf 3293515) (lf 9002776801278559600660) (lf 3293515) (lf 3293515)))) (node (node (node (lf 1409392645) (lf 10939293740) (lf 120958896275492) (lf 1409392645)) (node (lf 59926403915789) (lf 1134986279256490000) (lf 9003002018643323879512) (lf 59926403915789)) (node (lf 123159866687688) (lf 1008923970718318656) (lf 123159866687688) (lf 123159866687688)) (node (lf 8255266875) (lf 107756703219720) (lf 8255266875) (lf 8255266875))) (node (node (lf 918813498284261508) (lf 102265520603180) (lf 14764703782) (lf 918813498284261508)) (node (lf 516143) (lf 963856087936139292) (lf 516143) (lf 516143)) (node (lf 1827035) (lf 9298240000213807661152) (lf 1827035) (lf 1827035)) (node (lf 1958111) (lf 7748299120674179547148) (lf 1958111) (lf 1958111))) (node (node (lf 14429642899) (lf 112163272884278) (lf 111062620389426) (lf 14429642899)) (node (lf 14497161412) (lf 1080973869248479276) (lf 14497161412) (lf 14497161412)) (node (lf 13282196226605860044900) (lf 1564708) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3162411) (lf 115458116829196) (lf 3162411) (lf 3162411))) (node (node (lf 778255) (lf 963882483530252364) (lf 7969939303522319876164) (lf 778255)) (node (lf 63227757748243) (lf 112158239719476) (lf 63227757748243) (lf 63227757748243)) (node (lf 62129856946281) (lf 14966931530) (lf 62129856946281) (lf 62129856946281)) (node (lf 3473751) (lf 7305793440084505690132) (lf 3473751) (lf 3473751)))) (node (node (node (lf 13355901063) (lf 900827137522073616) (lf 13556596772) (lf 13355901063)) (node (lf 16174669969) (lf 8265042144118633463824) (lf 16174669969) (lf 16174669969)) (node (lf 9224371956933029675210) (lf 8265060189303468556360) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 114852675792889672658419804) (lf 11945787400) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 13892706443) (lf 131952334995500) (lf 909830490230964266) (lf 13892706443)) (node (lf 1728707) (lf 8855355975473992138780) (lf 1728707) (lf 1728707)) (node (lf 843877) (lf 6980100104) (lf 843877) (lf 843877)) (node (lf 17248952545) (lf 1062926485121433612) (lf 17248952545) (lf 17248952545))) (node (node (lf 6107389979) (lf 963877535123947578) (lf 9003074055346641010738) (lf 6107389979)) (node (lf 8634058123378647646346) (lf 119854821228588) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 16846250155) (lf 11409285162) (lf 16846250155) (lf 16846250155)) (node (lf 3359031) (lf 1062926485121990668) (lf 3359031) (lf 3359031))) (node (node (lf 1318945) (lf 1135020368882270286) (lf 118760544075846) (lf 1318945)) (node (lf 7852417093) (lf 1135026961187029044) (lf 7852417093) (lf 7852417093)) (node (lf 16443662547) (lf 14764728412) (lf 16443662547) (lf 16443662547)) (node (lf 3490145) (lf 118757188632596) (lf 3490145) (lf 3490145)))) (node (node (node (lf 10403029131) (lf 107212853051420) (lf 120953259130916) (lf 10403029131)) (node (lf 1387172460461703204) (lf 8855419019271705673744) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 6510321741) (lf 8855446071655795523656) (lf 6510321741) (lf 6510321741)) (node (lf 141304224653501) (lf 990899676335603720) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 1543675923) (lf 963877534318641198) (lf 9002920928561263624234) (lf 1543675923)) (node (lf 98530627489893313900199942) (lf 102258474123308) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1990891) (lf 1004418175020449804) (lf 1990891) (lf 1990891)) (node (lf 3326217) (lf 765688909446594572) (lf 3326217) (lf 3326217))) (node (node (lf 10478164982626875817996) (lf 113260637044800) (lf 14765490268) (lf 10478164982626875817996)) (node (lf 130305886871749) (lf 4295409716) (lf 130305886871749) (lf 130305886871749)) (node (lf 110016824881924623227781164) (lf 1004421476105519154) (lf 110016824881924623227781164) (lf 110016824881924623227781164)) (node (lf 3506497) (lf 801722100888158228) (lf 3506497) (lf 3506497))) (node (node (lf 352291) (lf 1135030262339436640) (lf 13556842570) (lf 352291)) (node (lf 103367511432038939215151126) (lf 1008916274136809526) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 8389566517) (lf 1099000918718709842) (lf 8389566517) (lf 8389566517)) (node (lf 3375473) (lf 1062930883168501780) (lf 3375473) (lf 3375473))))) (node (node (node (node (lf 1597575) (lf 3416479) (lf 891810587452260388) (lf 1597575)) (node (lf 90068884532266470469812234) (lf 927820693310373904) (lf 134155183489116) (lf 90068884532266470469812234)) (node (lf 53332287348809) (lf 109959216431168) (lf 53332287348809) (lf 53332287348809)) (node (lf 113643749955258445950943320) (lf 103364025286664) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 42334217805837) (lf 1008895937198424092) (lf 129754989428774) (lf 42334217805837)) (node (lf 9224227824150620029082) (lf 927827290380206108) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 139103053652125) (lf 9298239990318203011150) (lf 139103053652125) (lf 139103053652125)) (node (lf 115457138689183988937637950) (lf 1062970465587003400) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 3556941829) (lf 117658683621428) (lf 1098981675117740082) (lf 3556941829)) (node (lf 57730333745223) (lf 113254932676652) (lf 57730333745223) (lf 57730333745223)) (node (lf 7449944167) (lf 1004418175557320724) (lf 7449944167) (lf 7449944167)) (node (lf 3473695) (lf 7748515293456293724172) (lf 3473695) (lf 3473695))) (node (node (lf 8117414157133615939732) (lf 981894683016511560) (lf 9002902928456405270596) (lf 8117414157133615939732)) (node (lf 113813078204559) (lf 927851479636181044) (lf 113813078204559) (lf 113813078204559)) (node (lf 7449731119) (lf 13154115652) (lf 7449731119) (lf 7449731119)) (node (lf 3359055) (lf 97866467393556) (lf 3359055) (lf 3359055)))) (node (node (node (lf 4630683653) (lf 734172510832263184) (lf 13153894436) (lf 4630683653)) (node (lf 1433647) (lf 7379535378184181071888) (lf 1062970465587101788) (lf 1433647)) (node (lf 51133398212635) (lf 1008926169741606976) (lf 51133398212635) (lf 51133398212635)) (node (lf 16980599003) (lf 120952453365768) (lf 16980599003) (lf 16980599003))) (node (node (lf 1171471) (lf 13086752812) (lf 1098993765584617510) (lf 1171471)) (node (lf 175930450911294) (lf 85769960554524) (lf 175930450911294) (lf 175930450911294)) (node (lf 12987084341976450695256) (lf 105013292728328) (lf 12987084341976450695256) (lf 12987084341976450695256)) (node (lf 8658067577) (lf 8707529812508821061644) (lf 8658067577) (lf 8658067577))) (node (node (lf 1777815) (lf 123156241842230) (lf 118759201898546) (lf 1777815)) (node (lf 99739700883462732043010058) (lf 963882476215304236) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 13282196226605860028488) (lf 122610042732580) (lf 13282196226605860028488) (lf 13282196226605860028488)) (node (lf 3391789) (lf 129751768203276) (lf 3391789) (lf 3391789))) (node (node (lf 1319055) (lf 1080976073842098252) (lf 8117540277710028996676) (lf 1319055)) (node (lf 1089990970954113218) (lf 1008919572671742004) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 1657395039200723052) (lf 1004423676739420234) (lf 1657395039200723052) (lf 1657395039200723052)) (node (lf 3391835) (lf 7969876226739257507860) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1188959098322862084) (lf 927848735286345744) (lf 14764703780) (lf 1188959098322862084)) (node (lf 32439284441139) (lf 8043699229632225706000) (lf 32439284441139) (lf 32439284441139)) (node (lf 9224371956382669815962) (lf 7896134315027861192776) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 14020088513050675347548) (lf 1098976173398310920) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 7600842263877932630150) (lf 138551552344108) (lf 990895283523780650) (lf 7600842263877932630150)) (node (lf 125907840344261) (lf 8265069172313467502620) (lf 125907840344261) (lf 125907840344261)) (node (lf 942183) (lf 860268902083624972) (lf 942183) (lf 942183)) (node (lf 3195139) (lf 103363488563212) (lf 3195139) (lf 3195139))) (node (node (lf 14698127515) (lf 1008913531397734458) (lf 972885284268736580) (lf 14698127515)) (node (lf 59928551710789) (lf 1135030259721961516) (lf 59928551710789) (lf 59928551710789)) (node (lf 62129722712141) (lf 105014769811498) (lf 62129722712141) (lf 62129722712141)) (node (lf 3522871) (lf 765693303332306964) (lf 3522871) (lf 3522871))) (node (node (lf 4362346513) (lf 117660831383638) (lf 134153707094086) (lf 4362346513)) (node (lf 7852499033) (lf 131949449314356) (lf 7852499033) (lf 7852499033)) (node (lf 16846315731) (lf 852063) (lf 16846315731) (lf 16846315731)) (node (lf 3195235) (lf 134150351650836) (lf 3195235) (lf 3195235)))) (node (node (node (lf 13624270987) (lf 107212853116956) (lf 134148204068900) (lf 13624270987)) (node (lf 65424633159703) (lf 1008885489422041104) (lf 65424633159703) (lf 65424633159703)) (node (lf 53332555702301) (lf 9298239987019668127816) (lf 53332555702301) (lf 53332555702301)) (node (lf 139104664395965) (lf 945864778902454280) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 3422773267) (lf 1008913530592428078) (lf 11409358890) (lf 3422773267)) (node (lf 113812943986823) (lf 113254932578348) (lf 113812943986823) (lf 113812943986823)) (node (lf 1990819) (lf 1062954524816015372) (lf 1990819) (lf 1990819)) (node (lf 3326221) (lf 97865930522636) (lf 3326221) (lf 3326221))) (node (node (lf 103914386186389) (lf 119859854393408) (lf 972892980850131026) (lf 103914386186389)) (node (lf 130305886871693) (lf 131948911968308) (lf 130305886871693) (lf 130305886871693)) (node (lf 139104396091621) (lf 122608701374532) (lf 139104396091621) (lf 139104396091621)) (node (lf 3195205) (lf 972858889278373908) (lf 3195205) (lf 3195205))) (node (node (lf 29140078338053) (lf 1135039058432458864) (lf 9002983996548232970314) (lf 29140078338053)) (node (lf 135804250415315) (lf 1080987063388209206) (lf 135804250415315) (lf 135804250415315)) (node (lf 16913441010) (lf 1062972122370768988) (lf 16913441010) (lf 16913441010)) (node (lf 3482023) (lf 12616777764) (lf 3482023) (lf 3482023)))))) (node (node (node (node (node (lf 155659) (lf 3375481) (lf 801734195516096548) (lf 155659)) (node (lf 10773348927598900822020) (lf 702640710196887568) (lf 118761349382226) (lf 10773348927598900822020)) (node (lf 118211661586583) (lf 1008908577555349562) (lf 118211661586583) (lf 118211661586583)) (node (lf 8121147507) (lf 765688905285599240) (lf 8121147507) (lf 8121147507))) (node (node (lf 1155085) (lf 89620667170844) (lf 1098971775351734310) (lf 1155085)) (node (lf 11585104751532957909034) (lf 85765531205660) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 68725718491165) (lf 8265123241897275113548) (lf 68725718491165) (lf 68725718491165)) (node (lf 9445872513899808129212) (lf 14496235528) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 14161191059) (lf 1135014320159031342) (lf 8707854088174666743850) (lf 14161191059)) (node (lf 118211393151111) (lf 8053489708) (lf 118211393151111) (lf 118211393151111)) (node (lf 7047258181) (lf 860280997248581652) (lf 7047258181) (lf 7047258181)) (node (lf 3522833) (lf 882808890453426188) (lf 3522833) (lf 3522833))) (node (node (lf 88521223348365) (lf 131952334995520) (lf 118759873118296) (lf 88521223348365)) (node (lf 1062970472097464516) (lf 102262634922036) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 1135039063399416036) (lf 122609640898642) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3211591) (lf 846770198366470164) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1597587) (lf 3383707) (lf 990889780730806308) (lf 1597587)) (node (lf 1053944579064422562) (lf 79169132593168) (lf 972892975212986450) (lf 1053944579064422562)) (node (lf 8120901705) (lf 1008918473160097856) (lf 8120901705) (lf 8120901705)) (node (lf 13872528070710125199448) (lf 972858889278226440) (lf 13872528070710125199448) (lf 13872528070710125199448))) (node (node (lf 112710479093899) (lf 1134996726765027356) (lf 1098986069003108390) (lf 112710479093899)) (node (lf 16912982202) (lf 85769960456220) (lf 16912982202) (lf 16912982202)) (node (lf 1135028616763637916) (lf 9298167937122211463254) (lf 1135028616763637916) (lf 1135028616763637916)) (node (lf 2105535) (lf 666609713215078412) (lf 2105535) (lf 2105535))) (node (node (lf 1237015) (lf 131954482479156) (lf 9002893911361545863218) (lf 1237015)) (node (lf 57729259970569) (lf 8053588012) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040911047) (lf 1098983322371915796) (lf 16040911047) (lf 16040911047)) (node (lf 3227941) (lf 9002893890470824935436) (lf 3227941) (lf 3227941))) (node (node (lf 270359) (lf 109959216431171) (lf 9002920942854914785348) (lf 270359)) (node (lf 1071978770998018190) (lf 109959216431156) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 16040943823) (lf 1004423676336767044) (lf 16040943823) (lf 16040943823)) (node (lf 3539279) (lf 12617678868) (lf 3539279) (lf 3539279)))) (node (node (node (lf 107762072780933) (lf 878297594512916496) (lf 1062957271447273508) (lf 107762072780933)) (node (lf 11745452175) (lf 1008885487811166224) (lf 11745452175) (lf 11745452175)) (node (lf 138003542139091) (lf 123153356161088) (lf 138003542139091) (lf 138003542139091)) (node (lf 16846250171) (lf 103365501861896) (lf 16846250171) (lf 16846250171))) (node (node (lf 3154239495) (lf 113260637044780) (lf 846774597889441834) (lf 3154239495)) (node (lf 565315) (lf 8855337961075482624028) (lf 565315) (lf 565315)) (node (lf 141302345474265) (lf 14966816776) (lf 141302345474265) (lf 141302345474265)) (node (lf 8658034785) (lf 103363488546828) (lf 8658034785) (lf 8658034785))) (node (node (lf 118757994446996) (lf 102265520652346) (lf 8117540267814424346674) (lf 118757994446996)) (node (lf 113813212455051) (lf 1080977167783411756) (lf 113813212455051) (lf 113813212455051)) (node (lf 16040960235) (lf 1564710) (lf 16040960235) (lf 16040960235)) (node (lf 3506479) (lf 8117540246923703418892) (lf 3506479) (lf 3506479))) (node (node (lf 1564827) (lf 981897981551394894) (lf 8707854102468317904964) (lf 1564827)) (node (lf 6241853523) (lf 1008923970718318644) (lf 6241853523) (lf 6241853523)) (node (lf 140753663541484) (lf 14966997074) (lf 140753663541484) (lf 140753663541484)) (node (lf 3277149) (lf 108861583835156) (lf 3277149) (lf 3277149)))) (node (node (node (lf 1188989885118226436) (lf 1008913528579162128) (lf 990907372917112868) (lf 1188989885118226436)) (node (lf 133053390676130) (lf 8043708236831480463376) (lf 133053390676130) (lf 133053390676130)) (node (lf 53332555816989) (lf 8855401035659521736776) (lf 53332555816989) (lf 53332555816989)) (node (lf 139105067180253) (lf 12617318408) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 1224996691971784716) (lf 95668450885678) (lf 7748515309948968140842) (lf 1224996691971784716)) (node (lf 918844288368394372) (lf 1008892086491807772) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1990885) (lf 1004400582834143244) (lf 1990885) (lf 1990885)) (node (lf 3326211) (lf 6567806579146423091212) (lf 3326211) (lf 3326211))) (node (node (lf 14698373275) (lf 1135014320964337722) (lf 13289095238) (lf 14698373275)) (node (lf 59929625468997) (lf 900815587817979950) (lf 59929625468997) (lf 59929625468997)) (node (lf 62129722466349) (lf 122608164421682) (lf 62129722466349) (lf 62129722466349)) (node (lf 3506491) (lf 945837291111481364) (lf 3506491) (lf 3506491))) (node (node (lf 15100813469) (lf 1080983770423492698) (lf 9002983994349209714758) (lf 15100813469)) (node (lf 7852499013) (lf 112155286831158) (lf 7852499013) (lf 7852499013)) (node (lf 68727597867123) (lf 16376127604) (lf 68727597867123) (lf 68727597867123)) (node (lf 3309929) (lf 8117540251321749930004) (lf 3309929) (lf 3309929))))) (node (node (node (node (lf 1138821) (lf 3473785) (lf 11408850980) (lf 1138821)) (node (lf 10847144907794593103878) (lf 8264843985735028801552) (lf 134154512400466) (lf 10847144907794593103878)) (node (lf 9076798002144061571222) (lf 900822188109135930) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 7986667575) (lf 9395339272) (lf 7986667575) (lf 7986667575))) (node (node (lf 15944059559941) (lf 918823944650850332) (lf 972875381952888870) (lf 15944059559941)) (node (lf 103916399648923) (lf 1008892084880769052) (lf 103916399648923) (lf 103916399648923)) (node (lf 123709890977949) (lf 1135019264605880396) (lf 123709890977949) (lf 123709890977949)) (node (lf 1056887) (lf 16375513096) (lf 1056887) (lf 1056887))) (node (node (lf 14161240211) (lf 109962102112308) (lf 882808893003563058) (lf 14161240211)) (node (lf 8486430125394151096454) (lf 123151745204268) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7315693605) (lf 122608164175892) (lf 7315693605) (lf 7315693605)) (node (lf 3440925) (lf 972880883000999948) (lf 3440925) (lf 3440925))) (node (node (lf 121508719763613) (lf 138549404860480) (lf 1098999267974873180) (lf 121508719763613)) (node (lf 8707854107422429315212) (lf 117653516058676) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1135039063399366860) (lf 129755191410796) (lf 1135039063399366860) (lf 1135039063399366860)) (node (lf 3342663) (lf 8117333085738890510356) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1409359877) (lf 3506559) (lf 111063291478052) (lf 1409359877)) (node (lf 24741897609229) (lf 1008885487811067920) (lf 1098993765584797778) (lf 24741897609229)) (node (lf 15101272279) (lf 963883575726948416) (lf 15101272279) (lf 15101272279)) (node (lf 8389615707) (lf 93461307228168) (lf 8389615707) (lf 8389615707))) (node (node (lf 112710479093893) (lf 10939170860) (lf 13556596774) (lf 112710479093893)) (node (lf 532543) (lf 900805692213428252) (lf 532543) (lf 532543)) (node (lf 778327) (lf 9298167939321234718810) (lf 778327) (lf 778327)) (node (lf 2056383) (lf 7231790286609372577804) (lf 2056383) (lf 2056383))) (node (node (lf 1237139) (lf 10939269174) (lf 8117459203021131530290) (lf 1237139)) (node (lf 13490503876) (lf 963880277192015916) (lf 13490503876) (lf 13490503876)) (node (lf 62129454243913) (lf 14966816804) (lf 62129454243913) (lf 62129454243913)) (node (lf 3162407) (lf 8117477196528920117260) (lf 3162407) (lf 3162407))) (node (node (lf 221199) (lf 1135017070347386952) (lf 13154189380) (lf 221199)) (node (lf 7718232147) (lf 981896874993221684) (lf 7718232147) (lf 7718232147)) (node (lf 16040714415) (lf 13288333382) (lf 16040714415) (lf 16040714415)) (node (lf 3359063) (lf 103364025974804) (lf 3359063) (lf 3359063)))) (node (node (node (lf 4764803079) (lf 837759150552727568) (lf 108858631045156) (lf 4764803079)) (node (lf 1071961176664260750) (lf 7600959357463881646096) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 138003407855819) (lf 138546787582016) (lf 138003407855819) (lf 138003407855819)) (node (lf 68727732084845) (lf 103366038798344) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 11745239183) (lf 119859854393388) (lf 801734199140040746) (lf 11745239183)) (node (lf 1614019) (lf 7896125283639350624284) (lf 1614019) (lf 1614019)) (node (lf 9445746397716005191840) (lf 1826824) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 8657838145) (lf 972854491231846412) (lf 8657838145) (lf 8657838145))) (node (node (lf 3959644179) (lf 918841538850160698) (lf 8707854092572713254962) (lf 3959644179)) (node (lf 8634058124478226456770) (lf 117655797940268) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 16040943819) (lf 882798991828877354) (lf 16040943819) (lf 16040943819)) (node (lf 3375413) (lf 990868890815528972) (lf 3375413) (lf 3375413))) (node (node (lf 1826967) (lf 1080977173353726030) (lf 9003074065242245660740) (lf 1826967)) (node (lf 6241804357) (lf 1008926169741606964) (lf 6241804357) (lf 6241804357)) (node (lf 7718199347) (lf 14967046232) (lf 7718199347) (lf 7718199347)) (node (lf 3408225) (lf 7969903248337021779988) (lf 3408225) (lf 3408225)))) (node (node (node (lf 2885902347) (lf 1134996725959720976) (lf 118754235842596) (lf 2885902347)) (node (lf 64324987412517) (lf 8855401004873196158992) (lf 64324987412517) (lf 64324987412517)) (node (lf 68725718605901) (lf 8855419050058031251528) (lf 68725718605901) (lf 68725718605901)) (node (lf 141304224719069) (lf 13153894408) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 10805715085) (lf 918841538044854318) (lf 108863060230186) (lf 10805715085)) (node (lf 1630279) (lf 95661001654316) (lf 1630279) (lf 1630279)) (node (lf 1990887) (lf 12818939916) (lf 1990887) (lf 1990887)) (node (lf 3211529) (lf 93467883945996) (lf 3211529) (lf 3211529))) (node (node (lf 10477894764999764770828) (lf 112161125400640) (lf 1098989372370223178) (lf 10477894764999764770828)) (node (lf 12249124504285601153036) (lf 95665565204526) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 110016382146554406048989228) (lf 12819251250) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (node (lf 3408193) (lf 1062930883167944724) (lf 3408193) (lf 3408193))) (node (node (lf 1335331) (lf 1080987066810892384) (lf 115462277578826) (lf 1335331)) (node (lf 1761367) (lf 131948912050230) (lf 1761367) (lf 1761367)) (node (lf 68727597867061) (lf 990907379560972370) (lf 68727597867061) (lf 68727597867061)) (node (lf 3244397) (lf 990873288862040084) (lf 3244397) (lf 3244397))))) (node (node (node (node (lf 1138823) (lf 3219847) (lf 1098971775351734308) (lf 1138823)) (node (lf 58827831894059) (lf 79169132527632) (lf 134154915053656) (lf 58827831894059)) (node (lf 6510288983) (lf 981894675969933376) (lf 6510288983) (lf 6510288983)) (node (lf 66528440393817) (lf 81366276538376) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 42334217707533) (lf 963877533110681628) (lf 1540134) (lf 42334217707533)) (node (lf 102816351084699) (lf 85765531271196) (lf 102816351084699) (lf 102816351084699)) (node (lf 139103322218701) (lf 8855419053356566134862) (lf 139103322218701) (lf 139103322218701)) (node (lf 1007727) (lf 118754235842568) (lf 1007727) (lf 1007727))) (node (node (lf 1946329107) (lf 112155286855732) (lf 990895284060651570) (lf 1946329107)) (node (lf 48933166964805) (lf 1080966172666970156) (lf 48933166964805) (lf 48933166964805)) (node (lf 16443613413) (lf 9932890132) (lf 16443613413) (lf 16443613413)) (node (lf 3359007) (lf 1098981672567603212) (lf 3359007) (lf 3359007))) (node (node (lf 121508719730829) (lf 927851485340483656) (lf 7453376426261984362564) (lf 121508719730829)) (node (lf 12322920488879339945998) (lf 8053588020) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 7584211023) (lf 1004413780731969604) (lf 7584211023) (lf 7584211023)) (node (lf 3342667) (lf 846774596413046804) (lf 3342667) (lf 3342667)))) (node (node (node (lf 2483134469) (lf 13086752803) (lf 12617318436) (lf 2483134469)) (node (lf 1351104630041640972) (lf 900799095143579664) (lf 1062968266563846232) (lf 1351104630041640972)) (node (lf 1794139) (lf 1080981565829988416) (lf 1794139) (lf 1794139)) (node (lf 8255135803) (lf 108856349065224) (lf 8255135803) (lf 8255135803))) (node (node (lf 918820095555379338) (lf 107214866432044) (lf 852006) (lf 918820095555379338)) (node (lf 1564859) (lf 981870486714056732) (lf 1564859) (lf 1564859)) (node (lf 1827031) (lf 1135030259722158176) (lf 1827031) (lf 1827031)) (node (lf 1958079) (lf 7969660049559096819724) (lf 1958079) (lf 1958079))) (node (node (lf 14429642887) (lf 113262784528438) (lf 7969903264829696196658) (lf 14429642887)) (node (lf 1663051) (lf 109959216431148) (lf 1663051) (lf 1663051)) (node (lf 13282160193960349040712) (lf 778276) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3195179) (lf 118756651761676) (lf 3195179) (lf 3195179))) (node (node (lf 86441664369572614215221262) (lf 981896882039767116) (lf 8117513256112264724548) (lf 86441664369572614215221262)) (node (lf 102158438020456222074355730) (lf 1135019264605519924) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 70926084186217) (lf 945866985240674378) (lf 70926084186217) (lf 70926084186217)) (node (lf 3490135) (lf 7453367392674450538516) (lf 3490135) (lf 3490135)))) (node (node (node (lf 108861718642823) (lf 918823943845543952) (lf 972888576092618788) (lf 108861718642823)) (node (lf 1974417) (lf 8855337954478412857360) (lf 1974417) (lf 1974417)) (node (lf 8191345281055680184474) (lf 8855355999663247949896) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 14020102025499227619436) (lf 972875381952888840) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 11745222791) (lf 10939727916) (lf 12617859114) (lf 11745222791)) (node (lf 1613893) (lf 918820093944234012) (lf 1613893) (lf 1613893)) (node (lf 876645) (lf 129755190755336) (lf 876645) (lf 876645)) (node (lf 141304157569248) (lf 1098955282677268492) (lf 141304157569248) (lf 141304157569248))) (node (node (lf 10537361555) (lf 981886984287633466) (lf 909834889485434948) (lf 10537361555)) (node (lf 8634058124478159274122) (lf 1135026961187029036) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 15772246187) (lf 14966669354) (lf 15772246187) (lf 15772246187)) (node (lf 3408183) (lf 1098955282677825548) (lf 3408183) (lf 3408183))) (node (node (lf 2214830097) (lf 981902379597906006) (lf 120959567364166) (lf 2214830097)) (node (lf 5570600981) (lf 1080987063388209204) (lf 5570600981) (lf 5570600981)) (node (lf 16443662515) (lf 14967079004) (lf 16443662515) (lf 16443662515)) (node (lf 3514795) (lf 120956211920916) (lf 3514795) (lf 3514795)))) (node (node (node (lf 11476770955) (lf 783715955829489692) (lf 1062970465587003428) (lf 11476770955)) (node (lf 1387172460461703188) (lf 981863891657768976) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 8389402717) (lf 1008916275747618888) (lf 8389402717) (lf 8389402717)) (node (lf 141304224522429) (lf 1062957271447273480) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 1812111379) (lf 981880387217866798) (lf 115460130095146) (lf 1812111379)) (node (lf 98531217785703672605851654) (lf 4295393324) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1925315) (lf 1004421473555382284) (lf 1925315) (lf 1925315)) (node (lf 3178765) (lf 9002776796880513089548) (lf 3178765) (lf 3178765))) (node (node (lf 10478164980977407000588) (lf 113262784528448) (lf 1540200) (lf 10478164980977407000588)) (node (lf 112713566560397) (lf 109955995058228) (lf 112713566560397) (lf 112713566560397)) (node (lf 139104396091627) (lf 990896933328093234) (lf 139104396091627) (lf 139104396091627)) (node (lf 3522881) (lf 882786895388786708) (lf 3522881) (lf 3522881))) (node (node (lf 417827) (lf 1135030264486920288) (lf 129755928952906) (lf 417827)) (node (lf 103367511432038939215052822) (lf 1135017065582231606) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 112434676557187077582389300) (lf 1099000919121363032) (lf 112434676557187077582389300) (lf 112434676557187077582389300)) (node (lf 3408241) (lf 1098959680724336660) (lf 3408241) (lf 3408241))))) (node (node (node (node (lf 1204363) (lf 3441021) (lf 909824986230177828) (lf 1204363)) (node (lf 102816082649227) (lf 963849490866208784) (lf 15838576744) (lf 102816082649227)) (node (lf 66526963769431) (lf 1135017065582231616) (lf 66526963769431) (lf 66526963769431)) (node (lf 13872528070710259515496) (lf 882786895388639240) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 81000834017446539126980612) (lf 1008913529384468508) (lf 134153036005414) (lf 81000834017446539126980612)) (node (lf 9224227824150619963546) (lf 963856087936040988) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1135030266232520908) (lf 8265123247394833252438) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 2105595) (lf 129749620686856) (lf 2105595) (lf 2105595))) (node (node (lf 10182836931262867980292) (lf 119857706909748) (lf 107764085456946) (lf 10182836931262867980292)) (node (lf 48933166964745) (lf 117653516058668) (lf 48933166964745) (lf 48933166964745)) (node (lf 7986815079) (lf 1004421474092253204) (lf 7986815079) (lf 7986815079)) (node (lf 3490079) (lf 7969876222341210996748) (lf 3490079) (lf 3490079))) (node (node (lf 8117414157133615939724) (lf 1008916280780783688) (lf 111063828348996) (lf 8117414157133615939724)) (node (lf 131405532684431) (lf 963880277192015924) (lf 131405532684431) (lf 131405532684431)) (node (lf 16175194347) (lf 14966882372) (lf 16175194347) (lf 16175194347)) (node (lf 3408207) (lf 7969795161945964691476) (lf 3408207) (lf 3408207)))) (node (node (node (lf 4630814725) (lf 878287698908119056) (lf 945863679390810148) (lf 4630814725)) (node (lf 25841409253391) (lf 900799095143661584) (lf 9003074078436385194076) (lf 25841409253391)) (node (lf 67626072694859) (lf 1080983764853276736) (lf 67626072694859) (lf 67626072694859)) (node (lf 16980598971) (lf 6979616776) (lf 16980598971) (lf 16980598971))) (node (node (lf 1140973579) (lf 109962102112300) (lf 1062968266563715110) (lf 1140973579)) (node (lf 1441222253865320480) (lf 7527172387765978988572) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 12986944728738600517664) (lf 12818087944) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 8658067569) (lf 9002677717688710758412) (lf 8658067569) (lf 8658067569))) (node (node (lf 1319061) (lf 123158389325878) (lf 120958225186866) (lf 1319061)) (node (lf 99740291179273090748661770) (lf 981896874993221676) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1925227) (lf 122610311200804) (lf 1925227) (lf 1925227)) (node (lf 3457325) (lf 134149814779916) (lf 3457325) (lf 3457325))) (node (node (lf 1564833) (lf 112163273244748) (lf 972885278631592004) (lf 1564833)) (node (lf 981902380672499858) (lf 1080977167783411764) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 1657395039200723048) (lf 111063493050442) (lf 1657395039200723048) (lf 1657395039200723048)) (node (lf 3473755) (lf 8117450179329202356244) (lf 3473755) (lf 3473755)))) (node (node (node (lf 9740205138888510980100) (lf 963877532305375248) (lf 852004) (lf 9740205138888510980100)) (node (lf 30240126951443) (lf 8265060158517142978576) (lf 30240126951443) (lf 30240126951443)) (node (lf 1810525) (lf 8265069196502723313736) (lf 1810525) (lf 1810525)) (node (lf 14020102025498824900700) (lf 107764756545544) (lf 14020102025498824900700) (lf 14020102025498824900700))) (node (node (lf 1187857) (lf 95668450787374) (lf 103365502369834) (lf 1187857)) (node (lf 112713432342661) (lf 8043744272225569259548) (lf 112713432342661) (lf 112713432342661)) (node (lf 942115) (lf 1004384090159480844) (lf 942115) (lf 942115)) (node (lf 3219847) (lf 9395552268) (lf 3219847) (lf 3219847))) (node (node (lf 12550627475) (lf 1080966176089964602) (lf 990899682778251332) (lf 12550627475)) (node (lf 42336231399437) (lf 131949449314348) (lf 42336231399437) (lf 42336231399437)) (node (lf 68727060930661) (lf 1062954526829281322) (lf 68727060930661) (lf 68727060930661)) (node (lf 3359035) (lf 103364025417748) (lf 3359035) (lf 3359035))) (node (node (lf 6509830161) (lf 1135024766928781398) (lf 7969939304621831503942) (lf 6509830161)) (node (lf 6241853461) (lf 1135039055815114804) (lf 6241853461) (lf 6241853461)) (node (lf 16846315699) (lf 1826920) (lf 16846315699) (lf 16846315699)) (node (lf 3309923) (lf 7969939277134040809492) (lf 3309923) (lf 3309923)))) (node (node (node (lf 11476885643) (lf 107212853133340) (lf 1099008059235991588) (lf 11476885643)) (node (lf 11437512784544503578646) (lf 9298167898639304491024) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 68725987057693) (lf 1135017065582624840) (lf 68725987057693) (lf 68725987057693)) (node (lf 139104127525053) (lf 972886377069330440) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 5570453523) (lf 1080959579020197934) (lf 129753781469226) (lf 5570453523)) (node (lf 127008023060679) (lf 117653515960364) (lf 127008023060679) (lf 127008023060679)) (node (lf 8929278100447367282850) (lf 1098983321835044876) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3375377) (lf 7748434228663000907788) (lf 3375377) (lf 3375377))) (node (node (lf 121506572230805) (lf 123151745286179) (lf 990907379359645778) (lf 121506572230805)) (node (lf 130306960629957) (lf 138546787041332) (lf 130306960629957) (lf 130306960629957)) (node (lf 132507057823949) (lf 1540159) (lf 132507057823949) (lf 132507057823949)) (node (lf 3227973) (lf 81370840088596) (lf 3227973) (lf 3227973))) (node (node (lf 55528894341157) (lf 1135039060579942512) (lf 8707854105766852788298) (lf 55528894341157)) (node (lf 119311441748119) (lf 123153356161078) (lf 119311441748119) (lf 119311441748119)) (node (lf 16443654372) (lf 134153237332072) (lf 16443654372) (lf 16443654372)) (node (lf 3506545) (lf 107756703236132) (lf 3506545) (lf 3506545)))))))
set_option maxRecDepth 524288 in
private def p37140 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x13029bfd37f07960f941f08fbaa6ff4dfc1ec83d51f794dfe7ef83ed2369428e31e84950d090f0616a83c09ef74dfc7bd83ed21454dfe1ec83d51eed4df623c935aa6f707640a58172a6f30f648db537787da0f648dc53758d8e12bc9b983ad0f761ef4413881d0f9a1ec498f81a707e91c563bc8714a6b707849ad537382aa18dc1d68440a6e318fc14d5349a69240fc7b083d320854dbe212841b1869131625584c4a6db12dc25984348b3f16842cf84fea6d7055c014536989561b1c98f861d26cf1f44405c80d10154d9625581db08f2130261bcc37075a30fa799c35d06d63cca9b1cfc523860f348dd53619fe647241eb922ca6bf1a843548680878317841e04f839f0642f41eb90a6a6bb3ecc8c183d722c90f0608883c09e1b3c3475683d71e0d4d6e25586cf09824b54160535980824a4a9abc4b3086607ac36984cea53f010c94f429d856e0a72176c37305d94d560f181c303394d4e08383c2a6a312d425b83bc84c307dc130534f969e0eb45aa534d85aa041c1e0534b8c7e0a729a4d3491ece0f3c7b5534987d20f5c83352cf8da24b3a9a3c2d507814d16290804f268714e49a0c0630fcf1f9c379c7cb0de54cfe0618244853f0adc14f533d856e18fc14f533b82b6067a99cc557010608aa99bc6bd0bde196299ac5070a714cce2d685a909fd4c6e0fa806b0439134e36a84d2a3cb293455f80931655466e8f291bf0642466a8f2c32706364792798ca7d01262b9a797cbdd17a64c6c5f04f199e323cbc790835d1ea13cbe78c8f2f06b63c92797c3611e333cc479783671e311bde93f86f6a6631afc32c532f8266103a996c36306be471a995c1b90386051a994c1f500e208723c0c7cb0f011c2e3e5870aa64f145c33d85faa64b19f42fe532386ce0da4709464b89da13bc3255321823605ca98fc42509811ed6257879d0f46209c3fe86ff0f6a039c0d383f6a63b166415a80c304854c6e35f862f0ac611bc32d85bd2633206c40e87f6a62f16642b285bc857f1b0c15f531589561b2c26153138a1e150c0fa806b255e086c988d27f0e454c3e127807d01b60d4a986c07104351d2e40a874aa61707a4984c0d101e14c1e285850d23654c1608883c484ff0acc13f405f80660b6c02f93038dde1df2161c2af05854c0601982daa5ff0b4402980db06254bf68d5836b1e6d4bee03c8350a5f305740ac8350a5ef1db43a0c8270e814bd60df81d101e14bce25584c302e24bc63e7870d903a1c32942d2850f394bbe31d863909fd02ee2a785b0816f02dc00780baa5db01e41a952eba5d246c496f919ea5d34ba41af835d1e794ba68fb836b1e594b9e7378e8d06ba3a0a972c1af01cd4b8e31e84950d0d4b860a68442a5bf0d941ae8f1a874b12e406d83a4a5bb01e41aa52db9cde3a341b58e0ea5b34b648d883691e794b661b3836d1e354b5e79c921b06d646b296ac7750fab1f5c3ea42c383c20b0a969c041020200a2968c63702aa0a22967c59f0d714b3625a82b70c921ae2965c04505d14b262f0811104d1068e2e885fe834306840dc81a2a56313849588572a58f142410352c58a4a014417c52c3840a4b0603088178e4a1bbe40b86eea57f01040c88124a57b013c03152bb8c7e1ae295cc19701714ade3688680a56b1fbc39352b38ca60db42b9477b8db61dea958c7eb102a1f6a957c1f1006e08d410452ad8a8215ba955c543046615ba954c29303a54a9e16d85730efe1fbe40287ee8abb157429b46e58f021b94952c72b04091e463c888150ef54a8e0b680a0a54313ec273929f87020bb294ec5df0c9209aa94dc51304e60822384c7290fe61c2294cc791102a1bda94bc755104e201a94ac63d08b14a4e03b80b0a50312cc269457585a64a022b8c57509ae15c2948c13f0272074a947c54106c215ca940c55701060d4a397c4db0a6d0406081810103a51a2e940872e874b16bc1d242e7859e0b9a344c6890d3e1a2a946c055005149660fd9258a51712e41d25289a4ca074a93ac7330f1b1f2c3c64735a4ea1cd2943c69d0b7e2094942c8270fe94a0e40a87908f0b0b3c17646db8db61e12940c8150fc549ce1679272a4ff205439a527d803e04923d6c13303a51b8637087ac8fcb0dfc17646df8dbe1f923c3c6df0f0d1eae3c988050f550bae16782eaa4f71e5439c52798ae649de3c89275902a1faa398c8170e6149ce28d82eca4e3041409247958dca1e5239bc731102e1cda937c8150e5d49b62918538a4d7041c092526981d6499e3e987038ffa1c0a2c7c135026e00a22c5c58f09ca162a932c131025e00a2931c63d02ba1162930c0c301d1497e2b4809706dd497625a8345074906ce0d981af0c620a2c32d86eb8ebe209c40c42c1855e0b02374c5990d9612b406181df09861f343e986eb0dd21eec38187fb0886039c1b285bc8c07041413445fd8c06139c2fe525b964211845915259820a175c13452578376070c0cf525582b205741aa515786d6455a929c6a70d4a05fc0c481d2a4a306f40e2819e9cff0c6419383231cfd08160f88204a49f3be4763826f1e2d49364db924b875a26d2650cca1084a106c64f4ca1995a105c65052438086490a924c0410249491e1e483db1fc149169199245005a00c47525245a466385c01b8e02a46700bc01a803b1c093d1e7a38f4b06d248ca7a3c36b06ce3d1a921c37705d9) (ReplayFast.packedGroup 6 0x72c0a35375a6ea130a972d2e502e9502e28c82e4a813079c24d84d0a80f079c24c84d0a80b117c2458bd3029a18bc220817307b21962a01c15d08b550062cb8396a7ff071407853fd829a11cc9fdc62f08854fe6160876f0ee6200c3fd85bd0d2e120432d43f987960fe29fbc479278d4fd61a2845aa7e7143c11a92af27e34ad42b953ef83da13429e7c1db279d4fb623b93c6a7772f8435f8b07054e159432485bd08b6165c9dd53eb868a0e929f4c1df018a165c2de87ff0faa1e942628399082a0bbc19653a58c6220bc2cc82150fea1d043af93a5048506ce318865b036620643a08242a7cf0d149f2c1670c92116a2e0c6b1082116ee2e086910b754f8e0ec93dca7c307849e953df83b611f49e38b96a7bb1b3416053db817a033c5b5859927b3085412153d78e0a1dd29eac1e10d9e0b043b7873d046e08e41b693c6a7a711d49e353d18d9e0b029e7d393279b4bc40ba53cb8faa1d1a9e4c14d02e94f1e36793c585824b5426153c3818a0e5a9e0c0d124b94efe3fd85bea77b052c0ba53bb868a2f029dcc07901714ede0ba92f109854ed631e845aa767165c9d8c2f107314ebe3bb8800a75b07ac2199280a7574e7c26253a985e216fc9428398a74f065c26853a5835e0a2a9d1c14d0c5e0eb422053a189864e7e3ea87fea73b1e7437f539b8b3a0912388c7030e214e663178440a6eb196c9b9c8030f9d4da693380e8a6c702b40cd5345818a2f0299fc7dd0f994cb603d808325154c7e371871ea4d349a49c95317836e1f82989c0e70b7a1c1c400530f8b460e9a986c5a30b8d4c0617d84108faf18bc3eb52f3818a03a2970c1110bc209aa96cc6590a16196a953c2c7254d1ba623186e8a5af182c9ba52cf884a4da2963c32126894b0e0ed92f280bf0b1c02f52b385a64c3a94dc031258549869bf936290631b1c98f482f8d7e4c5a416c50b256520ae96c92d6904f12b49b9481d86ca4cb240dc63b259d0bb616982ec902b0ad499f42bf855e0afa406c2352625201616393008ffb151498647d7895a4b823e5c03b25351f060f892c6840307c41004243856a090a10cc1f5043108760fa821c843707d410d434385960d0a3bcc1dd24c1130e25584c285e70b2417942f985920be2140c2b3050108460f98210841f07cc1074245856a091219fc2cb067d0a1e1588286840f07c4103420383e2080a104c1f10411098e0fb8262857b0abc15e42bb855e0aea16dc2c705b50bd616482f485ef0b2417b43b7859a0eda221c4ad08850e5e25883968e371de438d47778ef21dda3b4c7790ed11d763bc875c8e931de43a447078ef21c1a0dbc7d7036d1c4e3eb87128f371f5c3cd47a58fae1e923b5c7d70f811c163eb870480171dac005472d8ed61cb237ec76b0df91bd63b586f48e9b1dac3a646e38f961b8a3dcc7cb0f711bee3e586fa8ff71ff43fd47a38ffa1e8a3a2c7fd0e891cfe3fe873e8ea720343a947b3901a1eca401c81d10351ef640e87bc8f3320743cc4761903a1d823a8c81d0ea11cf640e873c8fbb209c3ee46e7904e1b9a3ddc8270f751ebe41387ae8f3b209c3ce475f904e1d7a3aac8270ea91fce3f988028f8f1fcc3e34793900a1e4a37cc8050df11f6e40a87da8db3205436c47a9902a1ea234ec82d0d3920a6418869c904b20a434e47e1905e1a723efc82b0d391f76412869c89c31f7427047db8fb61382390c7e109c11c7e3ef84e0836f1c7c0db471d8e3a06da38dc721036d1c5e38d81b68dcf1c5c0db400b8dce002a371c6e300151b7636e800a8db31b64005539787220d529cac0450f090a26158828885170ac41454441895a11021f9c4af07e50fd625783f487f312bc1fc43f7895e0fda1ccc4b107310cf6165833c86830b2c1a0433b85960cea260c4ab098112f625584bc897f12ac25f524787c6491a9c4c1f927111f9616787e4a70b12d49c2538183c24e029b8c2b726e14a5625a929489a712cc269529f859e4a7a997c4b7265d4d2e15b934aa6a70b549a9539383be4c52161c6cf05854ca62a29328a5f30b4c97c52fb85a64bea982c5e126094b7616992dca55f143c957529d83f64a72968c2b125a14bb616992eca58b0b2496252a180864a82965c2cf2595498e24a9262849f0ae412743a989720ea2112c1f9044908a60fc8228844f07e4113524385a6490a174c2cf05d1115625a845485cb0b3c172435785a60d5a1a8c2d306a10d3e169834e8c0707ec30143a389720e8a1d0c4b907410e9e25c83a6877b0b541de42a1856e0a8214dc2b705350a6615b8298845707e4115426583f60992134c1fb04d10f1616a83c4877f0b541df431185a20c42209c4b70825104625b8410881f12dc207426783f6099a135c1fb04d508b60fc822c86270b44189430f85a20c3a185c2d106150c36168830c86a70b4c1a9435585a60d521e1c2d50785102e25b840a881b12dc20644cf8966133a92ec5a324b9117625a845c88b312d422c4457896a115a22dc4b508b549561699254899b12cc26644cb8966132a268c4b309a14d4616a9350a67307e499c52c983f64b229c8c04524e54e3e1bf858ca71b05345e947198e3206da9c5c41508662f6423b935a8f6f1f5c3db4759901a1d627c1c15b03313dee7bd8f82a713091c03d82288fcb14643f253878aee15f427f538582ca4a529c1c0d701a600a29c0c4ab0d9e)) (q (ReplayFast.packedGroup 6 0x2dac9c58bd903be2e5ca0793d31769503ea2e8b6b27162f645cb86cf281e51640438a3303be4f1ca1280c528b5526611890d6a81f503c5cb5459a8ba078c4178b6b28ba4e2c5ec8b97281e51648ba540fa8ba2dac9c58bd91466077c22f93c696d751745838a33105e2f845cb81dd0d8652640439427284a2dac0628bc1074a503c5ec81e72936134436a8bdd0aca45e41be858aa9372f845cb8a3303ba2c1c3619499010e50940628bc1284e2dac1d2940f17b20cdc16087750f36517422f849924be2ed2a07d3c708f61194a078bb4a9332c1c5f08b9714660774a2e882f27da3c2c5ec809729462ed2a2ecb07146620bc55381d70126526c5f0949917ba1b445cb8f0b016e1604a2e8bd9092e1a1ca58c6ab0b8d52be99c8386a8bb51749e35499a9362f845838a33154e024c0eb882f0b662e5c12c86cd1e16509405b81af293252845ec845f295b1b4ca2654ab892e1342a4dcb0714662a9c049949b172d52a69339462a94f1ef43e754a583ce1264a1b54a383ce20bc24c819f02ba2f4c2359174a9430b040ba949f8e261dd2a4cca3303ae50949e380c508ce52645e0549d818a039aa4dca3303ae0afc3ba87130e0a518c07392e516d60314243847317822ed4a4cd3eb17a5525e2429174a92b165c0629312a92704cc20954918bb61852a47c15702b200a2a46c5670b79522e22083cb0ca952262ea934ca50b165c19c92848e3b1c0c38e52858b7a4a141cb479f8f7a1e7aa43c15b267951660cf815d28b1521628d85fea8e3166406187cd0fa61d0438187fb263a51c407346e982aa18dc37454838d421aa434354818ae651fe37e87f0a8fb1e741cb547b8c221ae2a3cc33928ef16741cb54758bb61ae2a39c59d048551c611985bca8df14e4a36c6df0e4951ae2e687daa8d31dd43ea84c48f2b1e5438f54678c7a123434354658db21c8c10454638186039aa30c47f28bf1b04261545d905e117c23386870c7a2f4aa1fc14b0c620a2aa1bc6d509a150462a68226a8130b648cf4b878a360baa417c82f04ae2e1a3d6c4b70f594d1636193f8970f28cc4179345170e1b540f38b9703ba1344a04845f0932123c5f08bb517a61b0c3178b070ad24fe6160865b27b7200c3b753bb83ba025ca124b8794662e1c5ec4f2f824650425c3cb871e5e2f825c3cb970d9e077c9e887750faa131420a87a5105e1b445838b8717820314a12809708462ed45d385810666171c177859107312e1e583882f03be2e5c9e8876d0ebe4f1c22f86cf170e2ed404b942704a62daa5c3d345160e0a8c5c3882f28ae2f4c129863702aa2dac963c21505153cbe5cb81df27d92f2e3d983f6905f4d14963938b17ba2e5c36693bb14662f2c5da9345258e079c5f0856327f24f6c79785bd02ba1ffc3cd84d10d3e116c4178337010e12041b753db97ba4eec9ed8a32a7f34eec5198bcb176a4d149638bdd091e3cbc9edc59904a22daa9ddcbcb176a2f749a293bb05462e5c5c38b070d9a07742b3809727ba50fca12876f16d602f4062873d178208ec2d78213049d4eee5e58bb517ba2f8435f8563172e07749fc4bcba58e4d145e5938b8da650225e5d345258e12645f093bb146602b45cb882fa68a4b1c0f3825116d613345ee8b07105e1ffc40087a50eee4f740d4938b261610bc5d38bc127662f2a9ddd3bb03ba2e5a9ddcbdd17c21afc9a292c709322c1c2b28b97054e4f740ad876f0ee6200c3fd85bd27761a5c5e9846b0cb54b1e5ec8b9703c24f1c963847517694b1e5ee8bd9268a50dc5cb81e1160e4f743b6874105462e1c96381e5015a4f6c07852c797ba2f64a1b8a33268a2e5c0f08b07278e117c36592c728b72f04a2b945988c22f4aa2bc63d28ab05749fa52c7a7ba1dcc3fd87750f4a1c142cb80c5073216f42df942501d2158404892c6a8a307940569308a86f2f845ec9451176a11eca1b545197c22f645ee9345172e0784a1b845f08ca2f4c0ae93dd275e4eeaa1bcb97275707849e3538da75616f29a2d45117ba095c519825316d6030c5538b9703b20ab45838093268a2f6407387010e1a513c5da80b7271a120c79c538d891a4e34a1b5451855a4d145ec8aa728a228cc1289447160e2dac5cb8bb50ace514e2cc9420a8a32a9c0eb8b9727c61dd4382871328a22ed404a848325c95146156934517b2513e3698497289b07ac2685345954e076c9a28bdd04ae094c5838b9714662dac04986cf284d50762c0930ca68b2a9c0ed82ad27be2ed49a28a3304a20a945b58b970c7e16649f193c70eea117c23387a517a650740b38bc108b60324a25c337072d4d1655386cb055a4f7c5da81db2896117c2338bd30c7a2e5c58380932689512e55393cf160d512602182e6a8431b34a1054478da6125c9f75445835e50929a2c2a5284a50749a254438e5a1e0aa20d267098950fe061821501ce4c74a1ec7410dfd50ee31b8339088550e60648398a86f117c24b8175012a2ed2a1ac565262550ce0ec847f278d50c6324845ca79f076c0499393279e1f4c0d7942f8e06039aa16c60f025a0fda9e1c597278550ae0628399064216faa14c01104d1509e06194258582508e9eb80e6a8434f8ca0fd3af0b7950761a2941b82ce116a38cc70d0e31506632d94178e2a208aa0ac2351ddd504e0aa863705153bc67788235220950460908028a81f0d145e9540d837a) (q (ReplayFast.packedGroup 6 0x145401f8204aae3065cab855ef8a2e0df4af6c54b0b19554628b9550abd713942ff55e98eee204aaf3c143066955e61bd95788e9b098c3a68720abcb1b24af1c621102657863bb82c0abbf1b2416055dd89ca17eaaedd26f041d5766008801f0169575e2a1856eabab005c05a55d38022574600f80b8ab9f0adcaaf55cd87ee0bbc1d355cb856e530aad3c4e72b4d57260268062aad30adca618d151b3655a41eb8dc2ab030df4ac055c7846a0812416c5431059571621c83409ba7374caad52b5a56a15baae1c56f2b3e1fc2ae0c321257956fe03087e70a6d56f6a2187c0ab77143c0188204aa8f1adc3539546ab73148429b4d038076340c65e55b78baa4d1aadac20728860b6aad9c191017108b627a822c9b5300ccaca4d4189da1632698cd410a12141c6984d419b5214546a05335864e4cd2ad8c0ff0db156be28b85f909ea1612ad6c4e309da1622ad5c10504d556a601992bca5db152c97655a789ea1632aa7c5172a9d569622283bc8bf713d42fd540f80720b6ca07955aab47561c10255a180d6027aacfc72d04095676aca82daab37013cac35599856e0ae4acbc557010608b2acac7830dea018aac9c03104de1f02a0ed41d0a715646a368536ab1f150c3ed4d03806200bc681558d80221e126e9cdd302da3452ac5c50928de1f02ac4c26f040d561e40b8062ab0b205c10255838a2637faac0c54b25b955fe28c8784a51f143c10492b5251d55f62b787f10e5a080aa4fd49f02e555ee036872b0df60282179c52105e555e622292dcaaef01c42a28340aaeb01b40505573832e0adcab8c67d055555be28d929eaadb0e0c3c2556b8baa17e2ab4c2b725c1559e0218784aacb1fbc2b65559aab2027a174c38305d1558e15b82b92a99504615b82b9282155860c882a4aabf175c133555da8fe0282aadc06b0141556637c8726aaaf19ec2fe555583264922aa9c6790bf955462ea954f8cf21802aa6c0770449552e28c837f05c90be61908521009e0be2aa4c709040d551e2e3954585720962aa1c3fb2699550633d82a6aa7f17549a9553d8b3216f2a9dc2b10c621f72a9cc6cd2a6f0774a12553589de0c3ca99c3b9082551d62ef9474aa6318c432d552f8daa4fbaa96c1eb0266133c3508410aa57182c210861caa5307b42695477819251daa93c133028d531e0ef80c5298e1312a92c0ad03ca067aa91c0632a43205c103528d83a6042c946551f82ce192422c54bf8d8252faa8ec0cb019a00a2a55c6d32955546e360846509855466231833923e5545e0f69280aa2b1b3ca88551383be5272a88c1df09890a06307812d0501543e10a943eaa1b11fc0ba550b8eb21d8aa0cc487283154263b08824aa0f1cb439052d380ee07e4969550583b6053423393cda79a1302546c46508fe2a32a81c5650cbd54063179374a9ff182c31054fd82ae06628d1cf19103a468c1b591fe8217043c08581d2a9f7067c99d815904553d1e7a391bca9f318bc2359330a9ef0adc0ad81d2a9eb123c26854f382b60a7aa78c43305d52f6611485a717b14f460f0876d27a153be2d780db074d52e609694b8a9db0854a0954eb8516539c16054e983c2085431b815527a20a2ca73c7610edd539603b94e38a9a08a239dc599042a08ec39d873f0e821dcc12181a927b9538697b8242a90f0a8ca4354578922515aa6fc21504761cec39f87410ee6090c34882c0a9bb056c9a554db8bae17faa6cc14d08da4c82a6bc34b02ce506c14f52e583ae1c1438992e4a9ab02540eb94d3a8c2534693380e6a92b1b2c0ef94948e3b1c7407354c9a992058413254cf8a2e17ea108c04d0421532696494c904cd53362aa822aa99718bc32d529d84d64a742f08458a993177c22c54c7872e1e8c3e954c584ba4b42a5ec12d2979530e0828264a98304cc20854bf89824dcc32c54bd895e0ac4307825d04fe1d7441441b3842a06ca9bac6c126e952ee16a82d308ad52e6307827e86970d2c0b2845aa96b0d14a5a54b78d7e075c2b28bcb81264c4a3d0cbcb0f4152d634f86a308b6071494554b3a82e05d2a0cc14b0c6250640ba531f809a148c98f54a3808202c2a4dc1332601525e0a68440a8bb071422d541d8dbe13823cac399072e14843ca8340a81f1bf43c153f78d2e196a9fac6df0ef94fb63578686a7bf079ca1b53d388661332942c0430fc92f868c58fab07da45725eed37309812f662ab928a97a714a41884bb58c7a4fd25d3c6d128392e5e36a944c960f1b549d64aa78b02171a519c251045120be5198aa7174e02b45da8b97105e4e2c9f08bd8905f28cc5538ba7015a2ed4583882f281e2f825d3ca3317ba2e9c5198bd317bb095c5ee4bd397c22f4c5ec8b07154e20bc2d9856522f2528c2c54bd3972e2f060f093ec974f2a9c9c58bd90d962c1c51981e5105e03c498480bd24a22f0424e8495176a2f4c2b39284954f4f4c553882f27ee2ed4a2e93df17b21b4c9d68ba705b251248ac545d960e4fdc5da8aa7013a20bc785545b8da64eb2a2cc4e509ea17fa9fbcaa714664f4ca238bd903b64fdc5cb541b845208942ab941aa7a72f849e98bb517c228cc4178b07281f15a48bc940584ae162a9e9d3d3154e20bca4b53d3954e4f4c0ec8b96a7a72a9c9e9946117b22e5c15f86c30eea1dbc3b58713100650129e9c7d90eee0afc5cb4b6b8f661f42519ca3328ba) (ReplayFast.packedGroup 6 0xd642a196431ac21424acf8573151a375aacfc0370a1237c2546c4b3096a11cc5468b509aaf355c6444df18fe21cb4ae34d57ac86355a6dcc24f04b1369601b959e9ac308d41178d60998f3224b218cc7045e355a663cc892c2a0dd41ac80371bbe142466387831b71331e01b8da71bbd32266448cc71b4a378c6ef85031be236d4036854106ca4db4b088d38a6db12cc25a872b0e4e1bec9b656119bbe378c6f8959f8a06571aa20c32710094db63f780a10ae605acb1d4df1806e34e26d2ccc71b4a378a6f6c195096612d4b1e4da5846a34e26c2c60d0fb9331e68c8c892c92331c01b8dec998f12cc25a8cc70cf2128c0ca8d849a67148c29b4cc79be2377cb248d332c4212cc25a8da5198e58646c94cc79bbe331c6fec1951a8b19fc1564cc78efa1b7c6fe8d450a464cd46634dfd8c36050c6c44df1ac9212cc25a96191af934ce28485071a6537b601c8d329b8315341154db99b3e0b6c1938cce9b4f1424acf4da59b4a36e41ea8dc09b4b377c1af8da705b636946dec31526d9369e1af832305b536966d28df707aa37b26d1c4b30382072425a96109913322468c4d8d9592119c63b4c89ac42371c6448dd71ab70f446f54d3f818a077ca2080e89913021c68c96591b7a32246d383891a7e0d7cb0e8df1096e12d459f83ad167934fe69f8235045e37f46ad8d8d0a2e368a644cdbd2c3a597c64483cf1b8d368e33d95d099130d8cb0e8087096607040e484b51b4610e4643847708f23224568819f0cf636ac59f82351a65597e0438388acbb15342c3565ba73e16f26ded61d1b7236f41e78d96acb3021c9c8838d2aae3612b2bc037040959562eb95aa9a47145469156538c3a202c3ef565180a2149417b556d80861464ab646a580861f943525351a6a2593e2738784ac9b4d9c31246a58d5a1a9425984b50702127c25081970d0535062718d40ac970e0c9c8564986fe591e28c9394ac231284b088198ac8b00441df482d846620b2b21c4b509725906041855706ad58fe2eb826aac6f0dccb1b563d8cfa128ab1dc64d094558e600b80b0ac6f12d425c8351069e003c2728784ac6b4f6c32b5633851a0a9ab18c01706ad58be14682a4a84b0314a125473819251cab16c36302da2b3aa70c0c90b3a5382b15c6cb272658a69cf85beaa1318dca8494c4a77f4efc3b95627a7b61962b12d58500cd588e37a92bcac4312dc25a961aac3f0fb41eb8d0119ea58762ea9350ac37041c1df530585aa4c12b0cc67f032a128ab0bc273040d585625a84b92c27152c1a75611896612d433f849ea88b121c04a81d70d7e5114a50560f8c92059c14f53f98d8618bc9fc560d895611dc2f688312c174d9c31052bb8da24aea9fad3f50a6d58260859346a7ff06e49ff5607850608aab02c051041d571603683632b89580e11a87ca9c9b1d841444e31845e393270dce1b04de09c470b4e1b9c3609cc718560189ea08aa952c6fb254935e60228d791c4557fe35885c6abe718f422a55d18a9a1632ae0c54d0b1149062848204a407152c1a94d7987b23a3a26ec55706a90b8ea36820485c3010c022802b001e003428d851905c60b84ae883d91d1e0034007802b2ba213741ec8f3e89bb0034007802b2ba20f64831800d001e00acae883d924460034007802b2ba20f6426e850109c608d4102872b0de635e4ae0802b046a08143919283001a47e46ff91dd07260c3a6bcc02b0a0208d410287230db60f641e683d309ca138c007800d06aa0d4c1c99549096a48746f3921723ba1134188839d2be5137627384e509c6490483e8f571d4235e426e47a980da0d9404f44dd801a4abc39187a924de07c407d802b001e0b34862804d0db201ac036910d24060d5421b95ff047a083c26e8525076e47ac1f78310abff003c11455d19fb2574471155fd828a57d609e81d2aba3140475995d11fb63f74272850109c63d94afa8fccabf7127c0ae84a8abf3127c25495f782ba1172afac35506a608d410287230db60e4caa483d107963f1c25a8311073a34547eb8fd5089a57ce201814503a557467ed8f6506ca15040368235040a1c8c395872725061bec3f78341014215cc21b846b02d619342538fd6aaf33a9cab9c523009a083aab8c2a304d555a61378f9c9bff01b42a08dfeaa931484190804f05ed4c6e2a18233263555062918210a4f3148419085389bff0d9419f4d79802235e26fcc543040a4c4498d4d7984da09a48a94d69826610326b1c36b05b5349e0408083053d348e01f82089a3701b42a0836524f20cfa689c03700623832688c0412ba20492398c7310e493426222935299bb0adcaa042c79b020b1c66e8d1099f3144c2e6820704c21d2c3914cddaad235a407c8d3504da00ec15b82a502d6047c6989548858f360469a9569058e33e466e4d078dce1db267cc3e907da33e49928cfe858f0adc1638d0907d20fb46bb95711af10b1e68382c71a260fa46914d139a0e0b1c6918df907da55cc6ff42c79a8e148c6b195f31a420b1cab98d26858f145401f82c71a8e07cc2e6826f07aa081c68d87230fb614fc2a295791a2557ce1f383cf1a4e346c2ea8515007e17f4993864d1a4a32f4118854306ce0c9c9534d638a2a00fc13680f9040e1cac3858d6302d6047a6b1c2b7054935660ec94a09a0f558c15b8d0707d20fb46ac95711ac557be33d95eeabe3)))) (q (q (ReplayFast.packedGroup 6 0x9c4810529ba5e259c2721c04f05f2018694d806082f305e472157278cae1a5431057259c1e3cec1938f1a8b7316e4b6b8626ae4709c413990289cb338fc1378e58ae431b0423b84c08f431e841cc571f826a0f0ab8ec2d909063c82ab4d56923651b7637786dca77b076c9de571b88b611540b09346a78b11f49e257198d961312b8bc46918795c5636584bc9f37454c7b64f639f363d8a9b5c07509d613a4054936aae27123422d519b83620e6273fd19b1cfd548671c903d064e417a02ed52100b95816b028e8cae23120432f562580625892b87c16702be0f0ab86c0312d820c8402792c0abb7576c391570b9d1a487c19091da8dcb00fc3725565aaca1c9ab02d1b10636476a292c5252c095c2687290ef06363922847c31f23b13df67be826d211d5c1e7f4826d22915bde08696f6ab4348dc7a4836b237d4a963de876e8dcb1b94b5d4e5d806e4a94ad04e5b9c5609b472d4e1b829a52cca6541799c3638b41368e5c82ef05dc0d28178991312ac644950cae0b1d64b55505387020b9a80ec2711eb93d8e8298f6304e24072b79c0752de55936363964cae07159461657018aca159c62d56ffa0b640f41928e38adfb059c1505303a606019a721ce1b1c855beeb7d82c0addb38e4b76903cadf757a4312560d972a5bbc5eb4e978c1a583273fce971cfe39cab7cc05508060c42b7bc28f04d530fe61f846b18991c3e3a9870ea97b18c4a5e56f58d7a17bc3105639801a58e2b79c18101611cde1ae8804841f1cdc10756f186ca0e5ab77c1e12dbd530621794c0addb0c6c82546f7ad621bdcad056eb805e38d2b74c29304555b9e584856315f55b9617883f6adc7078421496deadc3065c05b56df8d9e51a6a3482c280bf013c02f533f8c6e4cfab6ec01f01615936214964d09895b6e3068624adb34d9c2625429a8520a72b6bc80b0ff15b563c094409e133c241ae8f06ada70d7c78a56d180ee02d25b1c5f50be62d8a902d1cf240a0d7c7ac56cf821209a2b66c033064e5b2e02695732b1e0182b64c1e503315b1e11e957284c7173407c8262a7eb4fd416d56c5800e0282b61c8070c415ab60ab8112ab0b00c4ac2474d859a1d32abec50f2af95826b0e9608a54f143495356958c225ab297bc1dd25ed59d6230967499f309bc67c560d8d7a5832a80c4652a01540e35f9502aa1b076ca8654d78c92535a9d3c1e7274d509e0ee9426a5af107c96b52b385724acab49d6952d255a3e0ed968ead07077cb41567788ce59daae3c0372b8d4aee15b92baac0707c4b015479819251e2a1dc15528754f1e0ef93c6a74711b49d14831895620c2b5dc5152d755ac611996b0ad8300c49204d13807e344aa99c6112a6554b6217952ca9eb079ca7a56bf83b20afaa30c1db28c12ed62488bb4a8ab124ca2a47cb83e21f2ab5ec0d1261d498e25a9262ad7700fc16d56b98a42148c85456b783f607e4b5ac2a7055a3ffe0ad82a09eb740147ad83ed1ffd51062839440ad67010c1bb93b8ad6301ac2a1821aad5f11141aa56ad89fa13ec2c7802906021042080c10102495836212960cad57183413f56a9891e4f7ab53c15d08b15a960f384ccad47015418656a1838606ec0cd5535803204d4a9a569f8a9e0d5ab4ec527061d5a6e35b86b1096e04dc208969980a6074a97bc2bb25ee2052b4bc1e5019a074a7f7c3e707da3fba736ce6d2d2e5a5419091aead2f5a4c7374e6dad2e5a4c7365697ad2a4662ab4d1dd063248827e5cfcb226709b413991449f9755a47ee4f9b9f3609bc1368fca9f373e6c1399132a2a75a5c8a982731f415a5e137826d1fed5a56193831b23b15a4e74583191cf55616ac2805cad2351d413544b9897203440e9568f88ce1302b36c41f2cd95a3612e8276ad17155c041849d092a0d52a15c597018a1dd43b987050f4a1feca1580e8ad133f5c82e827324395a1e2d384fead0b122c1a294b509a206e40de845b0d564a2ab41c0c329a24e4aa50c1db0d9e5282b40c5650d7e16f2b3fc0c50b2e0e62b3ec081089a0d52b3dc077045559e635186ab0d0159de0a69670aceb105c41394a7097d59ce0ef951aace3076c0ba566f83b24ef2b36c6c729fd59ae1df966989ce5632130c5cd04c134ae13982711a554d4625b84b52c8a4d42b33c19126b159963d78806acc7145c993867b09ea161ab30cd6704da34ba352d56f0d494c461bf8da28ffb07c43e593110ff9597e1f58deaacb355243c6c78d0e5558f60e081cf082a051ab0cd591040d585e01d9616ac0f1d2c0fb87db04c614fcb0356158efe58463f7856aab3f00c4ac3558fa4de1bb2345c04d0a721a2c107552380ee08a29b6c1431a314a6e37a878ea4d300c4026952285d3146402182e89be3010c1754da983be49a26d2c1f50a06563a6b0c04d1aaf36a4402474d81fe173c3a64cc784ae161a252c4a51a71322638a8828894b331c2528de2951b013494d44a59aae32246638a8d2c8635846ef84a506da0dac6eb96371b3d12962a180370a1212cc25a8da50e561c9c37d87ef2ab615cc0b5864d094a37c2546cd571912590c6638d61006e377c2848359151a05ac9b64a8d86b2355c6449643198e358401b8ddf0a122a349b6d55b0df61cacae34a8d9912331c5468d569be300dc2848dd71be2150c2428572951b0d642a1806b2c86358401b8ddf0a122a349b695c6951b) (q (ReplayFast.packedGroup 6 0x56d278ec3d91e39606e91783d71fed603ec0d980f1ee1606e1ea83ed1ecd41c603c837d01713bc67789070b033482c8e983211d0943fea0a90feacb71b2cb2d9714a7431b2c9d085bca82b60641189414b0333b34119900ea0231424190804f258138be11990089c0f38bc7034ef19de240441198ecea20b08cc11a900e9c5f08cc11a8e2ea0e344147a5822f20e1605e1b997aeaf730fec0894e679cce5ee2c0ad3dd275e4e7ac09c3cd07be48b2beac3e507ba0f2c7f04739afaa1ce2c08cf0f206608bc86d5385a70a480a83cc5192ed9419e8338f6b07b241e2100c8170401510e288907c9a47348ca2196ba9ce31434283907a9c5b14242878515239538967388e1f1c4a0f547164e719ce20fb41eb8e949ce339e41ec8e70b01f0f5c835503fa07e3d841ec9048a537076c94d4c6588363192c06c5091519602e0269584a927524c21a580998b2109462a5729ae523922885ce6122ee0c9c8ac4e079c0e08c47024e31845e442a709ce131c623902778c2311de14b0601892c1040d601e1cd80baa60720140199302a15b013c02690ac8223178408858058076387ac01c50f040d52062a1823300d6520404f55bd9cd2464481c9163006656f4a2050a9809e013485453bf8d9a4efc9f15801882a0cd2bffc14b1ab15f7e0ec97dea71b1b2c9c657fd8eca1d14a3957fb9e2608d481b4f159e2a43841179038aff3042c1df473b8ace1ceabfbc013004202e29c6c56727195fd610a9472afe75c642999628afe314cc2df57ef8ace2c9abf6cfe107aa3efabb4c50918012fee3058bfaa97b1454372539f8d9a16f29a5d39f0b754696365938c9cbb148cac54c01845e39720b1d37102c64d2a5f5c1bb039603c2196c2d1059e0cb25f1c6bd0bde46942588beb17c6108460094bd17c92f8e30584b10d7a53fc40888070f6e54ec600976917c546966018be9297a30ba602d4b9146d2fae60291a517d55b66afb849ea97f1b1c20f96d92cd9469631891a4a76f070c0e5808524c9393672696aaa34b0ac4306825d10521d743b481adad5606b414451a383be4eda78cc5ed084a11dca5f481d9e32468c40e836d06d246929dbc09508fa4edabf5c3391e5939367268756af235e44a1f57e9891e500abf3c4692ef15f962f786bd03ba0afcaf494feae8b5d14b7a57e3900619529e2c6cf2789526e218949a822304441e157e1891a1a02befc60d2df55f760dc84d0afb71b243628a48860f0c1c02b57d98c4a5b6c51cc60b14715f5e17e8056afab1bec04f57d382964a6a5eec47f17b95f46818911304de45ea2dcc5330d8a16e2be7c5ff0d015f362b1923eaf97149c18957c986be3f0a815cf6f04e240aabe3cb8f1702209c5c857c58bae09a2be1c0d107455f0636386c918893e8e1378fa2adf71b24b7d57bf819a015a8eace8723aa0c8490957bd8ac630aab83d70720dd5eee8e1826f2241399e73383230652397a733d161064a399abdcd18722ba0c9c73257b788da30f2bdace8723560c9c90957b38a4e0c2a2d8c4e30b611a3ebb2868eaf3b52e412e8c06ac4b143cb12579baf36106cbce57b1820a5ec22d8c4e50b612fee3068bfaaf63547427d826897e3307461c8c330f422fc2bd7c54f06a55eb603a807303a55eae02180b0a5531adc35a978b2e824aa2bd4c00d001e0372147c10d051e0992bd3c053061d466e30582f123360fdabd2c55104515e8e12e94b8af430cbc19a843106255e7e03f81d2af3b106460e579b9872109c60a560b884a582abccc17b01715e5e006801701715e562f98a98af2707e40fd897b2dfa251abc8c6eb2a615e3e00b830ea67f12ac99f968eaa1b11ec2328baea2a711fc8a9950caf1b5b5c311578b8aa2089abc4c7b70ee95e1e19c91f68e1f052c2f9811b2d1a1c3c0b757858aca159c5db57838f4a1dd2bc0c01b061d5dfe0829554aefb076415f95e92da55dce35e85ed2ee55dee27784f50b615de6258943b0c6e5dbabbbcafd06722c02b82c49d0b0259e20b1c16304511c5eb82871682e712140b9474d83ee1d32990c14b26415dd62a38586aee754ec31888190cb15dc625793a30c5e5dbe3de8824aedb151c2c456878b565a1ab69c6bd0bda18828b6d16d2da6458abb5c015004602e2bacd759165e106c59b5769825a5b92bb3c40f081604dc187576585aa0b44205576391ae236427f48d391a2234c27f5761830602e2bafc27120495d7631b815508815d6ebad8b5b083a2d3abadc42908422d2abacc419084e2d3a347c58f0821189e2ea85fe8c47189c3478622aeaf05741e157498d825d22b37c09d2cdd5d560ae819aaea718c4ba8c5ed0cb15d3e06e81d2ae9b076c504560b8d8e17cc23a960aae97124422d53c583c24f12ba4c47b09795d1e1469670ae8b1a5499b529ba53612faba1c36d1e3d5c7e208971f08155d0603d8228ae7f4d1c22e573d98fe17cc5d44c8f991e17cc5db573ba8761e7e3cf9478ae7303243d0c12d0f41505e317814d02e71964a0b8172ae6f17d44175735901653fa5eecbdd2a615cce40588032e4f17bcb9347a185e2183c3d0560bac1612f2b88c6bd0bda5c42b98c49528054bc625692f0ae5f1b1c262572d812a2a2ab95c01f00320372b94d0fd064e43927b1cf9b1ec60c840bc5509825a0fd2978c2b32a11454e97884c09f37454c7cd972320f959c67e590631eca) (ReplayFast.packedGroup 6 0x4f446087a10d7628742178415010e1264516815b29ee067412382a30bfa16e46098b8d0a6617cc91045b98bfa165c51b85f3147a14cc2dc910d046241f251ec6c5183e3054b4096d729fd28b6c258415085e10cc35d87a11182287c3628a2d182630bc6018be9171a14cc12e96db252e52e2516c0870b2e28b451bcb8914d62e3a516c6c50be62f8c51685332f1a16fa516c1e72956307a50fd84b086602b409e88c10d761e84362842f082a021c50f8a2d146e0774a124a378d8a0af43b8875910165f642998a51146e28a451e860b025a097413f4a2d89665294056984b086609640f3815b0f421aec15c842f082a021c0e980bd048e54e4a0386c50d3e0a8412d82bd0ee21d6440597d90a66301452848c1918252940568259014e02bc0f384b301b616bc1d2824f03f24ce493294f6943f1aec3d086c5309610cc2178415015a287c5328a4f0c1614cc51685f3309e187250fc7a10d765294c258433015a09642178415027a077436293dd0ee2202c50f8c5d30a22e72460c7a10d765294c258433015a09642178415010e0b4c1d28a6d118221744cc89c303ba14cc30596fa918323042cb86c50a6616fc3fc87ff0f661c143d2919b10be0774a4e4a6d94da25aa460c855018a2302536c97910a625dc535c60b30b528ee16782d11cd91e86c25813d0f421aeca5280ad309610cc12c8143085e021c52c8c1d03ba4f743ba876b147602f4a9c4a3b98d20ae40f384b303a653dc0c0815d02ae303c63883bf1fde209c1d6915b07d23ea23d0c6bb03ce5294c258433096602b412c82b9085e10543d08c391476074ca7b818102ba055c5358c40947702f406d8c330b2e2fc23d0c6bb03ce5294c258433096602b412c82b9085e105450f8a7114de06040e980bd01b629b42cb87a1147529bec25842f015a29c40f38433028612640ce81c502b605740ab8a6b14ed287e15c808703ce12cca9c80bd03a653dc0c08fef22151aee0f394a5015e029cc258433096602b412c842f010e1aec63d89f91952312c54089fb24ca287c0e2818102b605740ab8cb114d70efc1d691811cc60c9c7f7915a943f0ae40e980db2762326a35dca1f294a02b412c984b086610bc20a80a7015e021c24c81e709660bac1bb84e70a3613449c583a50d761a7cc2097e9077a29bc7f08c9314d529be61b8c4d187e17b49164a6b94de29ac53a8a8305e20eb423591e0992707749d882c1192632743b885ed2e692c7e99c824e943f12cca5280a7015a612c2198259085e10540f38a1f163e61049c585fd1fc255a42f997da9fc3306c6338a57174a5f9463e4b1f857212ccb4280db2ff12c7601d82070e131c2408f4a1f943a12cca5280af014e02b4c258259028610bc24c81e7143e067458f8b1d1f7e46dc7f083d924c617f49b04b1d963e079c8748fbb07d62c748dd50e983ce0f441e98b1d1f893f8615c8fbf236e60a41ec93610bfa19ec9a491c7046243a40fc824725112c7e24c81e7163e3f841ea917e9fc32c7c24c81e71fc20fb48bfcb1d26c12c7e0f383e707d20f3c58e8fe4943f06040ae8499294a287c5e48bd1075a45fa50fc1e70be62c749ae4a1d89665294056984b086609640a182b9085e1054043849903ce287450f819d02b605740ab83bf1fde46e458f8a23164a2d3458293a983ba1b2430585f32bc52c7e05686c5163e2be458c8a19165e17cc0ee934fa9fe57a415d51b9a69e45fe7d4917f07d2456a7f7c0a7015e12640f382eb09ca134411586a3049d2c7e2998499163e3f048e283d323712c7e299849903ce3fbcc0d8b1da95617f250fc1812be9287605e80db143a288c5928b4727622cd250ecb1d142e28645128a1f143a1b34299859727512c76a9c8b27163e2c6458e860b3091616e0629848afb717b45ef4a49948628fc5248a451496165c30597db0a66187440887b730b31e948cd45fb8a2e17ec2c3585785a60b3c27b84e90b0e0e1a9d8c0c503ba54dc07386910d921bfc654879d276161562ea83bcb0a714cc31258518be653fac27d5e9057961261789848b09b606c8e6584b89325a92bc0c4f32f0161263da93b2b08f165cc0a56e58c161084b7258458b2e507a460c85512d654e44d148bf917e2304014584389c613b42c35841af660c2cb51830d09da014ca7b822b049d60fe02282e6b07b15242c34e4d834e069472657f38d8a5fcaa75c2150d9a1664c1e8243035206bca75583d8e861d043b0876d051606949ee583ba8e651dc3d28746b0731aac34f85c704b1507e366941f057960de0d78396a3cf48e419091e6b06b0fa41eb8f42b0570b44c1558338d961b046264ab788f2118455b52d788c24b5a738c5151ce15f0636297c0ae2718f4b8954398b3a50e2a9ac6112a6960c601887c0ab8f143cae357318c7a5cc2a99c1352a65537615194dca51b0b449464c6598ca31dc20b8c68b05f5e9ca49582d98ea31bc2338ac6b057149c27f4f15b04e3c529dcc0c9013a537a632c42518c943fea0a90ff1e7a08bc830500b86f64ee2775ceeb046a08cc8054eeb9dd608c4764582993b60eb44f3507b8a9e0d3a718d07b1c623d52c13ce2f1d8e08c47744e2f846a38ba18bc31723320c748d74317862e0c8c8ec5825a0b63cdc87c97692425608e930937f07c60f247f25821a06e3c4c11790deb03f0d6c796581d845e435aadac515007e))) (q (ReplayFast.packedGroup 6 0xeacc58408d811a44f41e6913aa03f62bc72a836506da62d480f913d011b39541ac8035204e0b948a0832b204244ec89581f1046a5b0416680fb009e5c34391808d0db1409e28d914507b244ea80fd347204e0fec80f913f315644e2813d1373156451a80fd01f064244bcc559128a03f140c9a383ef203e62acc599026a03f140c8f0901eb16b62bc1b2836d079a44ec89f98ab226947868f09128b16744bc8f0d1e105f162be72a835906ca0db427a84e70f0a0b9400798af079a62c689f91352d5e44eac57c36506b245048109135227a08d4b60835306561c8c1c9912b0db65522c56c5d5315711141e14f9784de09cc7cb511d9f6609b488e58a9a4ee0d02c53c47927554f5e9eb80e4b0a7182c21098529c3711cc70d58a5816243fac51c31505c955860ce956f0331098615b9560841b1d2c0f985cd01f21f6c36c820d04c151ee27a83c2a8971dd43d28597018a512c06287750ee61c143fd80e71806021c2ac838ca6eb12dca3d47bf88f64dd23d1c3390c6e0554a1d98970f7e06a43d18396b14307940ce40e581ca06a40754b1f8d8a1dc43b9880b0ff62c7c312589f837e07340a3589d8d8605342398d58b1370314a9c589988c60ce4c4bc4c3294e110a34ac695051162560439494a6974d2c9c9589382ba5cc424a92e3033a067cc48c37d28495e7e112807b2f3d623e2cc988d8d9658a45f154718d9651c45f1588b888e0ef2c42d8851e7d323e6588c8eb11325cc4b78028b10f0d64167987725d562168d9836b2445620e8d7836b243d62062a58354b0ff13e4275858c94e30e245388390b0fb5d9420781d3020e5472893cf99224e09b47e254438a0e510ac3dc36b20c161e690a91f106ca3cdac3bc4f709d21612c3ac533243d43ae0fc824e9e4b17bc13b4eeb9dd643ac823822f1e495ce628792b52b8d5cce15b8264ad1b1674b9c45738a8615caaedd47f2ab551b60fa806b0db149e633c867b1e211b9636182bf0ee25ccc3b744d78a2a0c94372420f80d649e426b84d5041e086a93cc2050e9e1c8c26d927f0435393628496c128da49e23a7d5db040906b612e860d0c621af42f781ad0e9e201c40c968d2dea0f7c32c41e783ce134a3aac25d1c9906b63aa875f03594b565f192d527b961ce2358826a92f11b4a4b47b18f7a1ec29e6c1db279961bec38851b099a06e4ab5986eb0e31b4c24684cab0df116434f84cab08310c4997416582ca6102c36c13330d7078c0a35867b0ce171ac34c1e3033552cea598658b0cf1b442fc41ed83da1332c32c65927b6577ac31c32b309d6186246944cb0bf207c40596d2b0bb1e14975585b82ce192414e58598a2e171ac28c4eb09fa17e2c27c51b05c9612e2d58305074d61262ea932e97e31a8c3508bf0b08305840144349869212442bd8386b03707ac26957f18da65f72bf2c0951ab15f760f59280afb70e841d186b10396104abecc63d08b951761d083a30d565172be7c0ad071150c60b39430ae271b4c24697dd2e251916320864509fd5e362d1928aaecf03441d3573d808a0baab9bc3fb088a5abc27a83bcae6b041c24883beae5b00e419e879105b55c7e2e186b8adf712c425680710a8a0d0ab6dc4b1095a12bc2558c9f05f63252afac6d32a2d578e36984caa99b0e74bd354b98e5a571aa34c4ad0956124c24c8c6ca857346c2fa92aea0e30104838478d8f1a0bcaa12c079008202d29d8c37d273701e405a534f84e660c219ec4b1095a0cf2996c019268d0cee25884ad0a820cea980c02f2b910bce25884af05e50cf6036833ca5330e0c05b52978daa132a944c6d5261947a602782f4a0e30644838414f8b9e0eda037d27f00de08740a786d8868315041a04b6b8e462daa8f0c78f0db61cb45b5c7e32d82159cadc43f7ae322dac1fb47178b464cb4a7140f781ee03d407c871689bb020c26e51b983d613328cdc6d50b4613440de83a69fdf004c01080b49f333fbc139826f1f3145fe04b972ca1d33b441378f02a03b050c7b1501b96722be42f78b36a00f184c2084295852a53327f7cf6104e2406a7f0d47504cd3ea6658973c9d8b32c450185f3125532c62f69736995317742ec86b8993b184435c85dd0825326e1b494408dd71bac1454c938ba6174435c4c6983ba1b249a74c5d83ae024c0ba4c3f8c7e0a8261cc62f08d619525e5c1d7179530de064939a985f1c343b782ba981f0784a344c058a9a59ea601c5970b792fc617d930103960e9a5f4c7a9253237fa12fc25f04fd290e12c80db0b5e290a5f1c6cb2a210d361a683a8963f1a642df4a839d4a09c47624a77a03a401a1ddc1e52d9219fc0cd40678336021c163406587761172000c0670002019253ac4e309ce5d9cb8f83c300320c3a538c54b06ad29be18597b314db14a435c4a4589ca13d45224a6ba656066a532c38d0712293e28c82ea9493048c09082b92706074c0ac8f2e948b18ecbe745b98932079c9c5984b0b72050c51e4a43963e0e9251ec1a10336056c1534a3783ba6052516c4e305d5287e029830c943b529412c48c183ba0b023fcc1dd0d9a50ac16047a18d8a5fc235dc5970d8a14cc2df87f90ffe1eccc2c45b9b09610cc2178415015a029c24c94a503ce12cc12c81430d761e844609841143e16e451f8a45148614cc1788a491f920fac8f445b9943e079ca52984b086612cc05682590286) (q (ReplayFast.packedGroup 6 0x1c0c0d9808701cd1fde4c481b38366156416782d307161fda4c4c1b30f3e222c05687f792e615a445e41b38fae26143cf888b0366633c4be84652ee61b0425598d90d7623a415a87f70fc21f743ea876b1032130c25e8655034a0f2c22047f7b1c626320d9c1b30fae2614360879f11161fdcbf5898c8fef117cbb987d7130a1b0425598d90d7623a415a882110321f543ee84bd0c0a105420b976512f106ce3eb898512e61fdc4c4879f111606ccc67897d05a6632ca8c897683671f5c32681b3086e127aa45c1df274b534426141b392fa1aec474879f11160b4c16a95f70d560b441d089770b3a50c44a486bb0fae26144b9847b0d8223a40d988bc8fef1f5c4c2864d0d7623a416882d305aa16ccbe7845f31fe5f0c4bb87f712e661dcbc3897d117a50c49d289488fef1f5c4c297cf08be1aec47485990d821e7c44598d9092625f42de93a12cb61ffc3fb81a50ed6200ca4557cf8b661f5c4c2879f11161934c67897d08ca63fc16782d324365f3cc3b58ff8d7623a42cc885303be4e82c7ec499318d5dc616782d3070d1f5e3cf888b2fe625f42dc89730fae632c4bb8339160e63e23ebc79f111616e44b997f312fa193416882d305aa2624c3b85632f0e25dcbed8979075a48323cfd8d90d7623a415a879f131a638c35e97730fae2614bb898fd104a1d84a8788bcb1fb12b4258897d2d0a25dabb8c7d7130a5dc44bc98f3826663cabb8c98d0d7a5dcc35d88e9056a638c16a82d3129250c4bb8897cb1b30b4c16a863131b11f5ebb9898d0d7a638c35d88e9056a0b4c16a84ab03b611fc3eb84c10f9a1f543f0953b31b15dce35d88e905a20b4c2c8859d074225da3ebc423083e25acc6f89788f3f263432698fd30ee632c4bb879f05aa0b4ca1889490d7623a42ce84b112e6121cc7197728f3f25f44b984870d7623a419c879f0fad63f64b9816b059e0b4cc7dd76b25d5632e16882d3319563e64b982cf05a650244b558f7891a639a35dc2510d75447616782d3015a12741c74f979f2e4472c7ac58925d563ce16882d5085e10324cec2d305aa252ca18899cb1e31c44b3b58ef8ab216f2c76c5652a61217e36384bd0852107c42a98df10bd58a6b1484bcb1d763ac4f986cb13f563ae36286c713e163a61ae91f2a1d343a47a958e785a60b54af958e58b1a171ac71c60d12616386c67897cafd7124c4be85ed18711aee12986baa7d352948c6c023059e005416980b1071105ce08d85f502e546068c0918d079e45826d4c97310a6008c00a82d327165c4c44580b312fa0254bf546bb8d7625cc6d4896b05b24fa26d4d8d51b515fce24798cea7d325cc4c484e909ee0b3c45e85890ace46c26d4c6bb12e6214c1d4897713120b3c4c286cb1b524fa42b388bc9b53214c0ef859712d6263441bc4292fe51aee4c483a912ee214c16782d11b521aec41b8e6d12d520de18a89850d96077c2cb8837058a2634c6f89790c16107c26294c70fa21f343e987b30f3a1c0cb3f9513009e01b401680630dda1b64095c12b07620fd2c6fc2d105aa04cc218840c8d771aecc6ac43306591aee1d489771312165c062896b0b72222c35d8991296e22f235dc1eb05a21b4c24b84cf2a5a10544bc86bb131936a64c48da90d8a26326d4c3a912ee26242cb8853018a36a4c6a89909b53214c4c483a912ee165c06282cf05a636a44c298e1092e03a438287ff318a16f26d4cda912fa0314c6f58d5b1aa2614c7080e90e0a1ffcb4088bcb1c3075c2dc888ab1bf077c07487030fa611849c94da985a60b54b98863d1116115422f8491091a25cc4c280951b51637624998ceb1b7158c2de43a98b5e0ea2c6cc9490c5e635ea18897cb1ab03140ef80e90e061f4c9c9967328c2117c4be98cf11150ea616882d301b60ea2c69d225237a0f5491a58d19fae0f5c90458cf82ba52eac66c48108d227b2c65c5a307416326a89943d28e5631ea529856b18b15641c358c384a608a2c60d1b7281648aac5fc5dd077962f6a24983f033562ee0f194f6aeab078cbaa58b99f6240e41399194b16f1ae42278b6ab16b19cc33386b8b167052c23e809d279962c68d98fdd07ae483a893c08106ad3e667cc91268a8f151c2a486b8ae9f5eb4ba74f9f9fda3da41378f9eb15f0d449755047a08241941eb8f689ce317541e14e2d9c5a39c4823850320892f865f098af1f4a0f847d958af87c60f948b258838572034c04081d2ae5f3f141ee8fbea47748ec7f583e11ff148ee1f183ed24755c362aa829ca5db065409251e1b1063cea8bfc37d25d9027e036809ea2731094613513781a2032c1a943b985a20bfc09a840f077213fa89ac5070a464fd2897c5a32f950b8617382e105c944ae068978ca253077cb975127a24e41223c3c44502210ed602782cd0db61b641da82f889c3013c29082cd005a140c0fa806b0a86138438f87870dc60ec417c408d86d6023488f5027a2fe286280fc55308960d527cec0830aae08a25b5cca90785157614182aa811b02342ae8f9d06b260fa2aed01f059202341b2836d06b20c5489f8f9d226a4e549c8850109ce45148a08d092042148489d81f1046a172c72a96c116d61c943ed86df0ab9407e1ac836d06ca023480f913f1f3a44d4895939527220cac2739145227a0f2c684913aa03f60fc7ce408d86ca0db41ac901f0022007c3c284e5011a) (ReplayFast.packedGroup 6 0x5dca5eed7710fa61fec2ac817113f625244d498eb0b791fde3fb98dd11491fde4d489f329a2280c16a82d32862258c0b898eb065a0b3c5ee4171935227cc19682cf05a60b540b8943129a2258c50186c10fee124c4528bdd83b6052c5ee915326e71564a6047f7935227cc0b894d114061b0416a82d32862258c19682cf319e22940ed98c517b905c60d987f7140605c44d489f313d2118419682cf05a663149b947f78fee05c64f49409093a22940a689a913e6076c230832d105e046c0b896738e1a1f3c25f41718b020b3c16981712983021c1c55409935227a427d84e90bf2280c2519409140626a44f98461065a0b3c16980ad071615640d993738d824e049b994caa8130b5443694091962483aa04c9a913e659cc3e788030c5e1b0423082cf05a650240c9838b0ab232c432a5409859e50241ec83d72365502616789dd9fba0f547dc49a9a81253044df93e9091627a4c7989a913b94fa6a9793e893530eb4a0498cb13a21b5416882d5275a26a4c70c2f123a55306a0494c131c227a4c7b97f331ad6386a0498cb13a20b3c1698339233d615e04a8f1aa9830b6458389a8a81313ec01182cf002a0b4c16a9857281226fca608a0327162294c70886d016602549758f351e36553cc7fc3d51e7d6386a608a0331ee27a43699409137e0b3c16882d305aa5f0ca8b89d10672467c8f782d9075a26a421689dca98350244df89fb09f613a416782d50c9a158c2fc9877244646c41ea920ca81363fc35d8903056a615c24b8a03091627a431784ad31c20d64a04845f13f6252416888d90aca532c41088190ed61f749d1860529822772c7fd857092e280c24589e90c5e0d64a04845f13f6076446c85652689615e16782d331fe0e24c2b9901804600549c59447016163fe0118015137e63ec36998f727164fbc4f488a5016621b423480951e7163ee27d84e90bf226fc4fd82cf05aa280cc3b84810ac6471e91591c707aa48fac7cc25512053e5605e80e691d70cb489487d30e06077c16782d331f223aca319471010e3e544d158f9865a44a43ec97658eee5a3e16186baa2131b1cb474f958b020e3a7c2cf5d1f0a09bc7ca50cda19a09bc884547183be51c2499c9330a662502a9dc2d305aa1f74a9d862f2ec94da60ef9368b1c7183449c5653b06e0abc1968fed0a66594ac1bc60d127d4fee3d2876b067260dc9fd58e18d7e1af44fd49d7895e12b44eb58d9aa5e615ac6bc35909d213dc16782d30b1a63ea0a8c1512731621e363832d0c422516306894490ff183443f57e3afc61f3ac11c3cd236d5fae1e38fbaafb316441d042af855e0ad435d88fcaecb278ca18895c9fdb165c2cc89cb075223f2196c415065a3fb420c841b1351541e16998869fdb10547f69506ab8709544335507882a0cb44cd842713b9527e386876f0585460e8c183c922c9519644f849d137550264528499137d4936a4f88c0a3fb2554a1889d6a0af18bc3618658a08f025438e4fed85a20b546b44fcf8b0e0e2a4c8c0931ab126360e486b8931308d4819498582b60a622c2d8f731e6125c92643b7895e12b41db4343b1961612005c00b0f2e0d0a4bec1f1006e01b4a32497983e2143c2a09507041125de00a8359004602d2107c037041d252e018850f2b8515be2a0835d0add244616782d11cfe0cb448884fb004e0b3c16982d51296415c832893304d2409412e899d087241b48199047004e0054976494b865a13ec0138269227a13ec01382691266244427482d305aa09b412e899d12963e7c7e78fab1fbe10e44bb8fe6929724cc488825d133a09bc013801505a60b544a5918b23fa48a421c92ed2469252e499891104ba252c27d802704d213ec01384e9002a1804a6e812492ef19f430047378a1a1cda4b9c5990b2e23bc1d489b292d718143059765136925262cc859713a20ea448149319fda0f5c91448e98d521a0a445c2d1059e0cba3ebc02309ee08a4a43443f88c65cea0d9c96b0fae06cc4c882cf05a20b4cbe18977087e25cc474888b2e6225f419c940891d310fc4b98989130a25ac16887d705a65f0c4bb86bb11d2032421184ab0366264415a84fb004e0b3c16a81db08fa12fc3e6879d28f225f4a18885304d6052449882d90dce428413c911e887f26244c2896b05a21f5c16997c312ee1aec47480c90b3a108c25581b313220ad416782d529a22524be7897d1116119c0ed84bf0f9a1e743738399072e049c1788979082618144c686c70fba10fc742831b23515f3ea688023059e1274bb9c0ad14e125260d9899129a225f43eb8149029a05544458949093a0a8ca92496b803a25ac3eb8da9059e13c4bd054d18922639a6d4c2d105a65f0a4c4c7d703662644369898912d610cca8b498983662644c7b897d0fae511c4b982d105a60c54be18977067263e23ebc6bb04b206cc4c88027003a008c167801505a61f5cc448581071606cc4c8801d002a009c01187d73112262424e80b0931306cc4c8801d002a009c01187d731121fde2c097708faf1f5c3fb485385a60b54bec47d78fae214c4c248bd882a608a429c85303be1aec47482d305aa22f404b946331921bfc10a879d129251e4c6b47d786b206cc4c898cb1b5225da3cfc1df01cd06ce0d987d7130a1e7c445845f08ca63823fbd8cb12ed06ce3eb89850d821aec47487f710a6030c0ef84c30fa6))))) (q (q (q (ReplayFast.packedGroup 6 0x3cfc2f98920858b0b3c1698581092e0e1a0d4c17103520b144f188cf0d8e0cb416782d309c226dc2c098cb138e1824431838b223a0e1c043889b08be052c9e64609865a54443e687d90e821ddc46086bb2fea23e2270c475275606ca162c2c507670ecc0d9444183be44a404b94a88767118422042c5858a06a44dd83b302e21b2423498cb139650ec3d187c30b3a1ddc47e88c12b850ece4dd84690d7623f4c65973b13950b160d48171058a16041ac8155059e0b4c1c3838b08be519404381b30d923562162c581059e0b4c162849d070d0b1623081710d8e632c31b84ad05620cb4162887f112a4d6c35d88790b3a1f743e684bc858b0cb44a441a982e20b4416982d531d606a416289f113ce4b5c23089db0766110435d89010b3a5f6c4e74441865a4d6a1d9c2d105aa4b5c4ed89410c1a18dc255846105620cb4169933f0fba228c3e6883103be5f6cbe7886a858b06a41ac98eb0c9a0ac40b8832d058a0ecc41d89e3120612ac22089c7075236a447c88630b32077c5f19471311e1f348d2852d0a621f7431986352561110622087410b2e13841968c0e89c31aec47c80c927b2233a220c597065a1f343fa936517c6226c43198ef22390ecec7582b102e212b431b83b3306e3fb434e8745088224fc25698eb1fda05c4c1b87e10f6e0cb425f89d909c2637cc758171059e267c299965307aa46ba270c4ad1fda60dc3f0876b0fba1fd4a4b835928ca272c16782d3070e156460144bf875a5422220c4fb09d213dc27883a91b5223f4433931d042a234a1d9d8eb065a0ecc2208da9097e165c2cc88f308c24d6c35d44bfb1d618dc25682b102e20cb423084bd0f9a1f7430684bf111624ca25fc32d2c51110631b84ad056205c4230884d0c1a11043ee87cd10bd11062cb859910ba0ea442343b382aa18dc15881df2cea05c41968be30f9a1eec0ef84ad06b21934230989708820ecc25f883909c218343ee85970b32270c1d488f489c30cb45f187d30ff61f340ef82c50dd21f742de962b0c12150429892b125aa51c435d88e2897f0cb45f187d90f9a077c16882d5097e1ba43ee86050826049c38d80c3018a1382374c5970b32138649b83a911c512fe1968be30f9a077c30687dd0b2e166425f92d50d7512fe16882d305aa5f6c47941a9b1d60ac40b8886d035226ec4de8973136e216425584610c6e22949c941a982e20b4416982d5097e06a427089f113ce4b5cbed89da89c312fc0d483a931d60ac40b8832d09c212b431b86e9306e3fb434e882508d21fec3de87a1104e267c4ec843112211ba631b84ad075263ac1588171065a0b441698463097a1f5437497d90fc11ba630688e30dd22132270c2b102e20cb416782d105a60b544f188f91206218c23a84ab097a030cc47859903be5a0c3e687d327421d043ee870306ca0dac121863301d2465c27091a0897f63ac19682cf097e1aec46c85970f46278c47c886308ea077ca6396832742021c96f44bfb1d60cb425f87a313c6279c4318475097a0784a6387d327421c0c3fb4949a6fa06ca46cc9f113ce10fc480486d9b5206a446c886d1292165c2ce8900929363ac19687a313c6279c23a97150fa61feca4688ce9207183449d48d9896263ac1588171065a26ec4de8973136e118431b88a52e2921b66d481a9096263ac15881710d7621b44dd89bd12e626dc0f084610c6e20c4452c7cd1b0a24d2436c6bb1b5206a4c75832d097e1e8c4f189e703c24e3446747a390da118c3d1486d856205c4c1b97e6897f1a5c2cb89f113ce07840aa9898835363ac1588171065a272c4e789c70956118431b8937097a18343ea87e10b3223cc9d586ba82e305c425f896282e322940b889a905a60b54a1881a9093e63ea0d4c2d505a650c44f4832d135227cc0b889bf114a27ec23a97150f9a1e744a4886d0fae274419c940103524e3446c47d787521f5a25fc32d135227cc0b889bf114a27ec23a97150f9a1eec43684bf05a6240c501973113d250ec8a94903865a26a44f98171137e22944fd84752e2a1f4c3fd894931d6636a452c86d135227cc0b889bf08ea0cb416982d5114a27a4a18926312c6280c36097490f9e200ca98886d05aa22944f49263140605c44df84fb09d213dc27885692ec522964d489f302e226fc16884bf2d7a274423a832d03664e043e6879d28f263e2436c4bf02e226fc4d489f305a20b4c48184a113d221b4b5e951913a121b6452890313d2053443689a913e605c44df847531d64b0c08d882e92070b4c16a943112c621b44d489f3114a076c0b889bf08ea0cb4be9486d914a05c44df84fb09d213dc278809d2ec512fe4369771135227cc0b889bf08ea0cb40ef84bf0fa61c0c04b946312060ea4a8989d097bb0b4c16a845d2bf611523fbc3652a2505c64d489f3059e0b4c0b889fb31d61fdc4f4846129821f4c3fd8bdd12065414436968326e654f2a82cbdd120653043e987fb0f9a1d043fb89e902e227ec4a489a931d627cc1968da913a216f4a3985592ee215941198a032a0a44744524bdd935253040b898eb13f625243e987fb0b7a05c44fd94c10fb21ddc35d97710aca280c5ee93e311492f7624e8bdcaee313ec27484f709e25d8aa60c9a913e61fdc4f4846102e263aca04c32d0979454e6d489d097bb26a44f987f702e227ec1968023059e2f745f1886d1b52) (ReplayFast.packedGroup 6 0x15741ac84e909ee0b3c16998f48c130d7c8d94585859e0b5434e455d86b2008c00a80b50aba18242c2867903520d6401184f705a20b4cbe1976b2e621ba4169895912a622dc2b397868b0b0d640118015017206a42ae860912ee0b4416997c3004613dcb9881930b0a1ba651994868b0b25642c289528c130d640b884fb09d217e4c3b86090bda158c911460989f613a42fc855d06b206a4011801505a20b4c16a89672862129c4f69507032616144ea97c30169161616982d5067247e47e683d923dd15761ac817109f613a430485f930ee13042ae85850ace2372260c3590dd2120426088a88c130d6427484f70b12182235dc6d309a11826304835909f613a416782d3103a1aec2ff86888d770a8cbb54609b1ce06a44ac84690c121aec16782d305aa47ec8db835d24551aee0d498e712b211a41d689550d76159c45b46bb85a61aec8ff460986b2182235dc2d105a60b5419c97db12a518d635486848c6711d423489e28b0b0b3c16a91c68abb17b4be642c5b0be5c4212ac47b06ba5f8cba441a982e209541628481035206cc31998370ab90d0e9028f33234e0d9479341a982e206a412a82c531ae5fcc27d84e90bf216142f682cf0c1a0d0a2c2c4810abb1af4196985f2ea50d0e48191b305a647e41ac84e909ee0ce41ae89370686488a278c5590b8d0b162ae82550b0a0b14bf989b702e20cb449a860d09e263cc4da455d83521614c7e82c58b0a09540b882c50bda13ec27481a90bf2157419682cf05a2462c8b49165086639ac18d888c8abb06a42ae41a5834a1baa2c2c17104aa16140d986338c62078478c458584aa05c449f81ad124913c625f87b130e5130622f98cf319909560d482c5115213040b8894505620cb412a97f3319e27dc22f84ab0d8e13c44ea84bd0f9a1f643ee87770b3a5a3c48344f183520b1445482d305aa57dc35582d1074109560d482c5115205c44f6858513ee095422f8469318e270212ac9ed04aa1b1436489ff0d765294c65890713825cec4ea425584aa241c2788155095a13044a282b110521da4145821511b909564a282b107521aec4ea86350eda0b040ee887104aa16e44ff8633138118d625684c105621eec3ee943b0b2e2704a5289fe8b0b06a44f684ad058a22a42608171128a0ac436384610b0a1f343ec87dd2eca13c448345858d8e5022260c2d305aa18a431b95f713d90b160d48171065a161438d82c513ee1b1c0ed84c10f9e1c34990892a89e316742cc89d5319627fa162c171035213c42c287a30c6a0b123d1c2d305aa18a431b89ed09161152162c171056206a427885850e36251416882d305aa1e8c4ea83a931965a1448389ff2fb6275c4f68599058a277a3d1c171035213c42c2871b128a052c3d189ff27d2122c4f687bd120e1aec12a8871132223723dec4b1056216743f0876b0f791e8e2588171056206a427885850e3625142cb87e10ed61e8c43898d9091627b43dec82731e6277a3d1c4b102e206a42c289450562165c3f087a5018a63cc4ef93b331aa26ba38dc2d305aa117c236847913da27dca5d845503721a7c268471581623f3a2c2c4fb09d206a42fc81710b0a0b3c2f682d526ba05ac2ae458582d6009c00a812489e306a42c2863109e227022c2c1a90b0a1ba62418485138116160d4817109e2270435e85ed0cb22064411875f0eee5afc35d88ef2a1e2312278c16b31ae06a637485850352639c22f885302925344c7b832d09f613a427b84f104ae63ac0d98d5926b626ec04e88d28dd316140d498e708be0b5493194d131ee095c448889f114636a444a8597065a596c2b388748b0b06a416a926329a263dc0b88585113e1ba444846dd8dba018a374c87f2c1621f22c2c1a929a2639c22f98f702e20cb42c289bb0d8e076c9b287cf0e1a4c8448c458582e2161431ac6c9036516160d981a931ce117c429814931ee0cb42c288673166210a2c2c4fb09d213dc27891a31322234a162d76f104d06a60d486d3289a06a427082c502aa18dc0b8845f0b0a18d44de98cb13661ba447788c5042a5ff414546e9a716138444886bb04aa1b2442c8991118918d62c281a9058a0b4c16a86e9075218d44e798f3067260a48f7463582e21ba435d86c90752117c0d484e127160b1427d8023059e0054169825501664bac33f954f0c6a225441f8875018a4eea31ac1710d761b240ec86350eea0b02374c58508be06a49c582c50dd2240443c98cb11e650ec3e18715036659bc45646e98b0a117c0d4938b058a1ba445198cb2e762252374c58508be06a416281710366076437498cb31e61c6cb9d89c28e371b2441395e10f851ba60d986c902aa0b4416986e92f865cec4e746e983665f94435458582e21b1422f81a909c24e2c1628637095a0ac416882d305aa1614448887f0dd21f84bbc876b112a209cbed88968dd30b4416985910b2e0e8444a45858b6606a4270938b058a05c427484f7059e0b4cbb598f50b091a7678d98ff1e6916162708637095a0ac42c286c512e61f8430689348c6b18dc16782d50c6916163b58585292d18d6389876b26f6525c08a83d926b918ce2cb9778858b06a401182cf002a0b4c9c584e1136e0b1405c92ea858b0b140d484e10c1313a427b858889c30b3c169849732020e22162c1a902e2233c16782d32716226c16289b72ed6120c04e92eb24f2)) (q (ReplayFast.packedGroup 6 0x156427584f90cbe511c482858727f254bc24588f6907f239c161876f10061b3c3f088770f8615640fd81f90d3a11fc12a86e90c520a6a3f0c7e10f8613ac27c8839015a20ee12b8588907322ac0fc87f68fc31f0c4558259108a1f842c088ed1fde209604b8f0a8fc322ac0fc87e10fef40c4c0e8f0a8fc3239c48286c3108a23043ba870504b21f0cc3f94a511f6170c043837d2a2623c494580bd2a6d1f0e3e190308faf095c058469d91ce1b0cc4e88f7059e2394bff869d08fe23ea3e1c8ab0f7a08c48bc47bd83f2435a3b4c0872ffd1cfe9c588fa8e7307ec38dd18f206a09bc88b47198c7a1a1234ac4fd09d617fa13fc25d0d2a09fa37bc6bf31d90b3e0b382ce8dd72414241847911da511c47d46e986b2239443b80df0dd62414b5f87750eda1c4c3af937b006a1ba2375d447275623ea374c1d90c6250fc9a282330ded1a761ac81d905821db43af87750e26052c06f9447120a18c4a1f865f1ab24d149bd82332d6201ac01a87388cbf511c24289048cbb16a41274609802a07a40918f2f2a3a028c07845f98cbe1a3432e45f1802a4ffc054948e8b0b16bcbd7455d82aa18dc145823b0e7e1d9227dc29d05321554a9144f789b65852274cc79158a11cc63644e185460672260c5230a1214e225fd37f24c222f449844a797464eac5c443f38d86589c15e4317862e39fa1d9d8c11e860d948fd43a98a8600cc953439587c20f2c8db432d87ba0f6c1e391ba85ab11b42428479195d0b4e785917502da3e9a168c1db03b2075c52342cf83f607e432482a0855f07640eb885084ab11fc32d41b388ba115c31e84a88353183c25f41718cf21632013ce071c25008e3558684803b030c38c8c5c802b222c00e80151476223401182571345008e19681710752267c0d4899d22121f643bb93e30365007600a82af003a36a4be7401d802a07941d482af04aa06a40b8832d004613dc4a789bb0982265415b948702b61f5c23089b30aba1f443d98229019e1eb421a89b5072a25ac17883f2802b005400e82af03521c6c45b401d87520abc12a81711476267c4ca8855093a23aa00ac015055e0ea444f8255112253441d9889a802b0ea412a81a902e2008c167801505a60b5400e894f1376130442c80b3286211b4363814d0942009c0498f21306a4b0a013c255118900768c684fb00460b3c00a82d105a602c41c5954f1cda009c00e8023002a215445f80930b090ea6c7982af04aa0b4416a84e1136a0e541d489b331aa63844ca43a9855e138412a8395319626f41d498d513290ea60b882d50a66482a1cac25524961302157c2af05aa0b4c0d48967286227b41ca89df075a17c44fb83a905a263843044395855e17c4c7989f6855f0e5415781710bda13ec27485f90dd263cc375439582e20ea425886bd0c5e13ec27485f90bda0abc6f2869d1872206437484a7072a1f74306860b31e624e2157c69d02e217b435e85f1075212c427d84e90bf206a416882d305aa257415798372862278c61c91dd103254ec1ca91f88d3b0b4c167869d08be1564235838709811a7627d84e90bf205c42f6869d1bca129c1d486e9072a1af425898f30dd618bc32c88190fba182cc7146eb875206a437582f10c111bae16982d523f91ba616891dc8d3b05c42f686bd0be206a419682d305aa2574c1b943113c618bcc2f86588be30cb40b885f108ee15743e8880b03521a74319892c8d3b0cb40b885f108ee15743e8880b0c660b541699431065a05c42f884770aba1f3c4018ec50d8e24ec31786588c671834b6945f19d8a06a40b8832d05a60b544b3943113da11842ae87d11016621a260c25503520b4c16a894f286226da1d4c4fb09d217e419682cf05aa0ea48d9920f242e0f5c0a189dc875318cc0d48171065a0b4416982d50bda17c4260896713aa27dca1883a91b52632c1d089ed120e21c44ff859108c251c4b4181df1a364e82319ca3b31e6182627d84e90bf206a40b882d531aa26bc34e899b075a26722aec6c70979095612a84fb09d20b4c26085ff23f1130616782d305aa467c1ea91ee894f0b4c8fc42558aba0d640d4817109f613a401182cf002a0b4c16a8255094e10dca1898f72fe617e44b385ed0c1202cca9491b305b210cc4ce44a784aa1574c65835902e213ec27484c10bf218cc2f6860900460054253952f27be02ca253c2cf05aa129c0c998b08c130b3c30485848c6727b419c89d48983095427d84c109361da431986eb2a9e0ce444d86e9119d1da624d83592ed51bae2ae98cb0936225427d86332a9e2324374c09d0b0918ce16782d325d513065cb855c84ab095422f863331ce130212ac1a905a60b54374943112ba095416a82d3286206a4931888303b6214c0a481710d8e0cb425e87cf0e1a0b541699431110622dc04e817484ab05c40d482d505a61ba4a18895d0d8e0cb41ac84fb09d20b3c2fc8bdd12ce18a42f6825523651ba62ae98cb02e213ec27486e90dd6271c2ff87688f47183431047698ed217cc48d4769859e46cc16a82d91332637c4e183ad241d1bae0b8833912061baa38dc4fb004e09a4a6e46ebac162482374c9e30672272a2aec1a905a60b542ae89612862279c3749829059e0b4416982d52fb6273c19c919f05b2637c4d146e982e2157437584fb09d217fc37446eb8be6249a374c2d5241d1a762f6920e8abb) (q (ReplayFast.packedGroup 6 0x3a415a838509a2445c86e909b130209ec12086c1191121ae14484eb09f207e46638f1490d30a2407481fb03f224a44348965042a431c12e894290d3263c07481fb03f20a640ad88a703b20aec3b682cf13d612b44a1829b0c5221a443782b514021b2430687dd0b32095c4fe4869928603a414481f910d2259410a81fb218e09744944869931e077407480c301be0a2415a81fb004207e400982cf0532056c4f58149128602c445384ad01263b7477c827910c7341c15d427d8c5218bc3189792836f1db43a08775056a030c0ee881504fa06da41ac6c311825afc41e42899172236c41a88732d7e1db43af87750e2607644578289116a0b3ca6c88cc906b236c45c86c310c622d415e876d0ebe22bc144c631106a22cc07481fb03de07e412e90c72032422488c82891c9e085c10596c1006201bc391486383f607e44c2484b84f61f7238ac0392ab51ad68408ffd0462427232fc0e903f208548404173829605ca1cbc8810126213a13fd87f1e2903ae4b78097117103a638a865f01d209440fd885104a621a4075884f059e21849d5846708ca20f4a6e886e81d71cfc42d85971082078401081f900260b0cc0a87710eea1db4a0a85650eb21e943af80b110de212c39f885b01d606bc0d8827f109103ae1cb83372e622124a62886081d303a438a865f0e7e094c4c389750d6a22e44c384eb09f207e42c3898f01d643fa35ac0c50b2e22e40ef80df004207e4009886b0ab2159ca0a98a512de021c24e80e710c61bfc3ce86b490d703142cb86cb03be16f45e593a10ffe221c3d286b5872e0cdcb98846112f503ae2b2989481d31c5432f886d03be1b3c39f80df27560b0cb6f841510d61dcc3fd87750e0a117c15c801b004213cc0fc8013118e03a405e90eb0b221a8c35a86ab302a16fcb408559282a274c343808701620604075818b0652074c4cb83330626101c931887081d3077c36793ab05865b7c20a886b118e1dcc3fd87750e0a16cc27584f903f254e407493bb010e024c4d890ff282a224c2c385bb0652265c19a83752e6221c623089c490db094c0ef96df084a27e2435c7750f4a117cc4d87f9308e512cb3f836d05de0ccc4c947158e2a197c39f89c904a627bc128898110ca23440ee859703f2626c882981490cf0a1413c827b262d218e0fc885fa436417411890fa90bb11dc2614827aa624fe44134859884a5c8242ac2ad187e0a92429c6c3118121363688aa6908f0d841b68f2c8ed3261c36789fd12be235427584f90b0e07e415588a11e2a11fc3b4484583f607e47ff484390862784236889c908711e423088988e2b197c12887148fc31f8445089fd313a27923f0c6cd0fc2229c4f5814d1ab11f862b28873313a23323d8c1dd27b91c563d885b90e2a008400980b08e2b1f8438a865f0da6094cc2884eb09f207e42c38f1511b6235c2f6917a8fc31ec42dc81fb0e2a1a7c0fc865f0d46093c0e282a10da60aaa38ac65f0f624eb40f5873f280e094c275802109f2004ca5584d109160bac1ab84eb004213e400987148f63197c3d882530fc120fe0ee98468fc3094439f87e0907313ac009848d0f0a2072413c861059e213a3f0c4f909d616247f7802106a6004cc2e47b18cbe094432f8fef04a613ac27c81f90b1243fc461473f81b616bc87546eb8f62209a34ec4ad029a075c823465f8dd61cfc34e97f70cbe1f8447d93a70d3e5ada39fc7e111f61b4c34e865f274e5fda375c8ab0d3a1bac27c84eb0b121cfa3f0c8e70d3a4f8447646eb8d3a23b447386eb27c223ea375c8ab0d3a23b412b8845012e1bac32f87e1107219fc9ef8f39090621da41cc8ab0dd61cfa3f0c6eb0d3a22ac0fc87c3b0fe43fa375c69d04ae3fba34ec6eb0d3a160441c469d91ce1f8443b88ff27c61dcc3fd869d0f86156441f88f1261609623f0c6eb0fc2160436886952e0a171a3f0c8ff0dd6239c3f082bb0ee61fec0fd94dd1072156441f88f128a2290a41fc597273d20e634e87c391561cfe0fc90fe8dd7197c37588f7059e0a9a375c90508d6241447386c30fc20b043b7880320ae17d446f469d8fc2197c375869d0f860b3c155469d8026008437580b111ce511c47d949f0026008437580b1288e23ec43b80870d391bae375873f11ce02b442287e10cbe1bac46f82bb0eda1d7c3ba870503f653744728181010e544c4788bb511ee531447046eb91ce02b442286eb010e1f8448287c30d8623043ba8705107223eca8988f13072515241cc7e11156239ca52968511fe23c42b298468fc3239c0f081d911f616e443b47c3920a23dc473808711561f0c2b288ff0fc2627443b47e191ee239c361865f09fa00940c88197015a529442288fb118211943b7935b1006415c1e197d48f87239c36180871c3621dc05693f908ca287447d46eb810e197c47385590dd6241436187c310ee0aac0ec82cf1c3623da3e1c8e70dd613ac27c85870ab202b4a52884511f60774482865f11ce0a9cb5b82cf0c5223dc23293448dd7197c0fd867b0dd621dc0c8967111bd1bae473858111fe197c33a8385010e0084009816b27c602c43ba93ef0e2623ec34ed67711ee0b3c47284792779197e01080130fc221dc41c808701625fdc32f869d0dd51ba60498f0a8cbf07ec27c865f11f620fc482816311ca239c36787e110ee1ba4bff465f91ce1f8443b81d90f86) (ReplayFast.packedGroup 6 0x7ec0fc800b26e2095c4af89470b3225340f098150ace22d210bd125011a3bea105c3590342067c92a881d27221a22068c0d12515054e00586d1003a160497188cc81fb0074a5288d0813300749c5800a803b00740fd887b03f2002c9b888810132054c07e80e882a707ec0fc90c702a6402207ec21510e5026601280130249007607e81fb03f2002c9b880e9047a008400980991082213c0588f15042a096477485810039026607e820b042e22e40ec81fb03f2002c9b888b50296511c46180e909d613e412b858911aa08fc36693dd119a1dd431b84710ed6110c6ac943b01322fa4a2942178416002ca2397f703f213ac27c883b1e2903f606f81fb03f2002c9b88021002602c407e86e9116903f610b827f01fa082c145814d095a03a40eb80c3056a218c1cbc8b3025a232c157c1eb085e134a145c0df0042004c058828a84ff03f406f820b0042004c058800b0da609fc145986111990a2e0eb80e9018607e4049982729bd09fe00586d303f607e49b8986112ad08fe3699466842f03a406f81a481fb037c0fd81f900164dc44a380e90042004c05888b9042a03f2105c27f11a221cc0ed81fb03f2002c9b888b502961ef410581fb03f2002c9b888b520323ff445980e9047e090425582b5055d082e13f88d110e6076c0fd81f900164dc445a814b0f7a085c84b80df095607ec0fc800b26e222d407482b5048208fc459820b11721b3c4338e4f22321424ac2421784fe234443981db03f607e40059371116a052c3de80e9042e00840098841016207bc2d9828b072e3be404a88c30b025ce488d439781d2090442080c309560ad445982af90ce1b3c45c428b8b66004c01080b1108221cc0058edd012a230c2c09739213909fe3de80e90042004c10a9031045e08c413f80b11e1509fe12b81fb03f2002c9b8888101d207ec0fc800b26e2257c2cc827e85130b0c4a3427fa842251a0f7c0e9034b08f412c415384da3e1a07ec1f90ed23ba200ec09d10ad002e07481fb004207bc0fc8013051221a400e81a5055e09fc1cb80b1304e1d1413d86b50e7210dc3618835042a197c318876d0ede431c8048ee90e821d7c401803728e6543c14586571066224c0d780fd02a633e41a28243041643542cd800a8e8b0a241cb801300420abc058827f10d203a40fc8745042a3ba43b388870ed3024c428476781d2085441a876d0e821d7ca3994ed2a1e2264b4288928e8b0abc0d2801d0ece21a21cbc2af034a117c00e8869051203a41cb952f0e8a08543b3c48511011d1627584f90512161c157801d10d207e4870856512be22844c3943f29ce5afa1cbc2af034a0074434828901d21ce410a8257072d1ce6440847f12b51ad6443847f130109fe157828903f25fdc13f4397855e0074434828909d613e40fc858721c215943b489ee855f03a40fc828904aa069400e8869055e12044a642af803a21a40d284eb09f20e5c1578586872f0a24074801d10d2069411e81f91e2a02b412c82afa94a11dc4ad41a5803a21a414481a5055e251c1cb85650ad2257c4a694a52756256a1cbc39730fe45e21cbc01d055e251c0d2886922ea1264249895b12ae07849fc42af851203a414dc1f904ab085486b41a5803a21a414480e9004207e40098255110e220410a863129d622840d287d7304d069631886c32a6206949a2425584aa0074434828901d207e41578947042a052ca8790dd0ece1d943af87130e8a206462e86f710a2261c35a829a855f095400e8869051203a40fc96bf0eea1db43b787130e821d7c39e950f055e0e5c1199827046205dcbfb903509160e044ad902d07c64d6a1cbc28901d221a4b5f876d0ede1d7ca878803003a07ec01080130bf2179439c87e101620e5c92789088e7321a42fc85e5003a1ce448447e1851207ec27584f903f2095c2c38f152072446cbfb826f06b20e04ade46b5851207e400980d122564974805827e855f095400e828901d213ac27c81f921ba51cc4a882af21c208ec2c3987f27820e5a157c01d10d20a2401081f900261594c13895f0162402c8954255851221a400e825501d2221c44c88810c5e0854a76815529d61d9c3b2875f11421dac3a2876d088651cc41a83372256224a12ac01d10d20a2407481f904aa25ec4ab86c3042a5e44bff82352011095600e8869051203a4317814d04aa251c10a950f0ece1d943af87130ed61d1440c8c5d08861bdc4288337130e44ac14dd47312e909560a68869051207e436181d91ab238bc9fc401d84aa07ec0fc829b0d3e0a640ad82cf10d2007422f93ef04f70abc23f827a803b07ec0fc829902b61ad40438255003a21a414d8629059e208c12b87e090471b0c32d88230eee0af235ac86b04ab0a2400e88690d8607ec0fc829903720a6c34f862902b60b3c0108013016220d4c13876f1006196c22f84d104aa0abe44c84651139095632d825504f711cc4f0401d83f607e414c814902b60b3c434828901d20ad4010801312f624bc44384ad08e609ec42880b1055e024c00e8edd04f23be213dc1fb03f20a640ad888710d20b3c4bd8473095a24bc14d8629051221ac13d86b510d20a240fc884b21c2159412b8986909703a44348289056a07ec1208257130e1afc2b2865b2236212c40c427b83f607e414c815b2fee021c4438869059e25ec239892f0372052414d869f0c52)))) (q (q (ReplayFast.packedGroup 6 0x62921cbc1df01d20e5c1f8809328c61c0c3e9877328c20b0c4c789470c7e5e4a1cbc467072e4eac45c417581d223444ad889d01260b3c0eb946313c21c040a6870d108605d221dc70d18b90fc645a82cf11990e5e0ef80e9012663c4a314339856a06dc064883d10ca213c167886108ce4eac42842b5856a06dc06480e9107a216c432884103b6052c10a94730e8e1d0c3ea8761258e1a3423c84c2856b06dc06480e9056a2724468889d042a075c0499473287a518a15ac0e9018606dc15a889312ea231c36788b6856b03a415a88731172052c36796ef05864eaca1391a30eea1db4233808f0e0a1e943a083970ef10ad60748215319251cc049874127a2221a0dbc1d5019203a40db885b10ca214416193ab0eea1e94a3b8337056a11dc43742b5801603a41519731109e2104a748860836f002c07481b706720ad44fa89c90546256c4688215307651cc19b87432e621d84a7689e0856b03a406181f90d9e509c04382b513a6231c9dd89b10b0243fa15ac0e90d9e509c16187750e0a1de4016876d0e821e949d596ef0b3a51dca1c9473186e0d8c15a843b072d0ad618f82c30eee1b3c25580e9056a20a41f892c50f121e4c23095768673002c0748975131e0a8c4a388b9042a60eca3983370e865cc43b094ed12f506de0db893d178224ba0dbc0e9056a0ce44c089c90d8612c42ce942711821dd43b6876f0f4a1d04401947728e61a744ad8845059e234431489e104661f74a65843d036d1a76074821511a10ce65e08338872f51dca1c9473063e55dcb1187968673077c07489750672251c16788b912f6546ca8087cd0fa61d0438194730466544a19cc6c103be217407487cd0e8251cc10a88b883ab03240ea88a1130e27bc4e68339178227f219cc00b01d20a8c4c3895f11aa0b0c10a94e083ab03244f798a7130d03260f787bd0f86513c0fc8021002602c406490ff09f20d4c34e40c98042004c05886d5001603a40fd8025003613e40fc85590cd2160433f835309a25c4c0ea81b905420e5c19c89b110ae223cc44894d0192024ca6f433981d20ce441e885b109e4ee4428433981d207e404b8eef042a25444a3833912ad0e5e07482b5108221cc46188cd01860e5a34ec021002602c407482b5108221cc46180c3107223341cbc3970d391f0e3de87c28e2303a40618887131e25ec0eb8093029a11cc073871118b91f0e156800a8f7b07e44658fef0f7a4e2c3e147bd9196210446188c711721ef49c588da8f7b03a4361942711821dd43b787a5100651e4a3b88cd06ca0d8c16787bd1169232e074823d1439019e0e381bf00cd23264368146915b124c0ae88ac918b0154b4c48bf812a4b9245ec47b262922de0499536916722440cd46918d3e52c2270c15b09c10ce606281dd012e4eec19c80e70d2251f437f48ad83ca4d8a455d0c7203208c488d48a9a07609c480c48a581b200a2451c1df1e3105ce3188172913f028c054886c913702b4b64483b829a4e6495296be8817102c30882688c1301e40218377016a14642a5883a8a7b01d4bcc453b8242182226ac53d09aa14ea44bc02f00c522562938a6c8dd749d429246458dd606a200ac0150c89059600a816491230054a47488d802a2922445c015276d220e00a968690ff0054a8e487d802a3cba43cc01525a521de00a933290eb00549c3459f802a167a438c01525dd21b600a92648b1f00542c74029802a00a227fc01509fd21ae0f593d290d314cca95465588de1952433cbf1275919562cb85630d7e18bc9fd88210ca9218e5418ed690974a5415448358bea11dc32c4833846208d476c48259d8208cc7fd482388ce528240cd085045e3b9200ec01d0715205622c8a709003248c232891e8fc3170c2e287d7838e26321cac3dd07291ef636195308ed31b14c29476786be5cb212fc1e125a904a6094825e888709242214745ad6e002a39cc5dd31151c7631e974a8dd31454a2146b5870a5b82032c16100c9197e36798328caf01dc14a459b802a08f4074938289a71af4b93447188e6505a221c55125510a6e0fd97b084ff0c8472142798baa582212ac3e53025055606c97d682a70764a6c409989fa00949a384be803b0e442498356801703a413f829b003a002c04c938b11a2230c9f088b881fb1b3ca134099813209fc07482b502a603f4256815504aa210406181df0886021c23888c70b3a544c38e86ff0e821d7c40a92d104f222ca238c099174e002a221c00b003a0264368858125c6008427c8443261a0d5a221c0990016160400e828b893a0e3212ac257013309fc00e81ef0516095445c88b301322344161876d0ebe110ca92815d119a5314457444384aa235445c809911a20b0c3ba87d503c2230c23a931484ab07e4074825504fd0a2e00e827f001603a427e802509d613e40fc8013093a12542c4878507860a2c10a8f1521b2434c1eb81931f0d0a2e005801d0936117c144c8b92756234213fc0e9047a09fc12c800b0da20a2400e827f03f207ec9b888b51e2a3fbc24e86870d562132144c1fb03f2002c9b888b504fe213c2c08fef104a253213fc1fb03f2002c9b888b503f607e4005937104fe511c4ad828b12be1b2c0748599003a02b4c1385bd10021ddc144428b803a09fc05681fb03f2002c9b885811e2a22d213fc1fb03f2002c9b8801d04fe4e2c4ad427f81d2) (q (ReplayFast.packedGroup 6 0x373a3e1c7250dbe56e225bc1cf105e073c25984b70e8f109420d8bc68e1b107c41746ad8f8660c2252c4ef0bfd073e0e78143108a34620e7c8271bae073c0e08147022a200441e87470d5a0414aaa870d07c21294680470d894a33b2356c8010e1a20f43568d7b079635ca3a3c747104e375c0ca81150d5a01143528125020a129467348018d5a209c6eb8d75109a347c08295551001211641e8844909b20f46fb82731a7921166f582731a7120f64138dd7264a1d1a40bc23506d652f23e1c8170f7d1d1e3e186ad104e375c3a384a51a32050c6ba977f19ed1d1e3a3870d0d5a361c426851b07ae35f23e1c7472c7a045442747478e8e364a3dfc0312b911d1e3568d671a5e09cc6878105104e375c252955519d51c361d5961d2c421c32380c10525d91ab612d86ad2cc21ab408a825b104e375c99287008d5b096c41e8d19094a209c6eb8ded04b61d1c13787bf0f86209c6eb8ded082a01046ef81950d5a12cc25b81c9054a0a8403b80b9108a0e04194833518c91d1e4138dd71bda588469d8d4307961d1a41ec84f107a34ba427cd0f028636244138dd72c42361c2528ceb2ade0f246be484d904e375c99285ff0bae359a424c2310ae520f641e8d92908b336c1378cc490833634638483d84de359a386c4b5096e1c04982870d1a39209e41383c707a634640a18dce90770bbc1994827904e58746e348279ab6371cb1088268b7b165c36585bc907303142cb9434906b00ecac54827acbe3462400c4a519ed1f0e0a18df68f7f34041378ce68f7b11dc2308b568ef301dc12982248e8f34f40a18d048e8b298c2328a5c8e8730942328c2c8e8311ac646471181d62eda386cdf504e634ea380c7011a5234141378d0a8e0334ac6bd826d1a851b3e23c846115a11aee27a84e70b111a760268d488cb70034aea459d8786175431c868489f30b9c172800d09c60c3a205c48d27dd0e5e8408edd045e3ff219cc60f2a110a262e2971e850f40ac1398fa284fb3af41398ed4847315e42bf84fe842b062c9494135881604d420641ef86f65b820eac1670c92583c14e8f9d036f4b24a1840ebaa1a2ec42378bce819303ac42481b701d60324494890b03aa1b2441741d5915e002c0fd81f911821dd43b687130ebe075443d82a501260b3c61f891f029206e4b3b89911246117c35d41d5915e03a4061800b05462424a76891f28ae4eec48a41b7836e03ac42441b781d607bc11c81b703aa0b3c40041d58016193415341b783de08e40db80eb019203a40fc827d050e0b3c24994b528aa18a40ea88b9128e085487d41d5819207740ea9344850f242c14393ab13c10a1e0ee86c327f203a40fc94272756021ca0a88d084fb08e4064827d110e4eac44e427d8016193415582cf03f607e4143868d0c5209f431782a1119a05244c842878016193415582cf05121c4419c81fb03f21b0c9a289910ab20524150869f261908e62d981b706b203241c994a52d0a08e445c8873119a077436182c1313a11cc31787750ede4d143b5880327fa4b642ce4239ad0a529411c827d110e25ec0eb8093029a11cc4c586bd0bda52ca11cc00b0c9a0aac36a81fb03f2077436182c10ede200c11c8899090a264414381490c520a82143c1d50cb508e60ee86d503aa11ac9fc41d58ab24c320dbc64d019207540db81ef30fe4a220eac0eb122906de0db88b9130209f42b481df0f7d06de07486c3284e03f414341a58126534a0bac3111cd903f623d93aa81d707bc34e80eb01d203f442088b901860774a1182ba81fb07bc34e81b70192168c00584eb09f2069415198e5036e069400582a303de1a7406485a3294a171c2ac80fd13ea17d40ea40fd836e002c15181ef0d3a03242d185c702ea156416780eb03be03a407e8396834b03a40f7869d01d606dc00582a72716069410a884f128e03f44ad41a583de1a7407580c90b461a540d2884d1fdd06960fd81f91dce3bdc1378ec281d707bc064930d034a06dc0f7869500161564075987f0e8a0a9ca528629059e08e44c089f513c207742359344847308e44c788a3131508e62ac81df05761dbc40186cf047220d44f5423983be0aec3b788030eea1f5436784610cb620c450040eb8ab24e2c2c080eb04720a1e4688097137108e600582a301d2030c0fc82c30eda1dbc3a0875f0e7a4f84461894d042a08e41218697050e09bc88041a5836e07bc34a800b01d207ec0fc884110a21a740d2817505464e2c2c0867f109e219442b821527aa11d4866417583de1a74428800b10de61fc15394a5059e219443081e102e91a7634f86d10e89069642881ef019206940f0928910c906964288841019207bc2d1869500160aec3b6875f0d3a21bc15382cf034a21820bac0c903de168c23281748d3b03a411e800b0546213ca7688613072125434041b7801607bc15682a50da213e401080c9059e07e40fd8c3f038a4c342d18581036d16766ff9277255913c635f85632a7910f6119907e87e3567cb604397931e54044bd433983be075c44e42b59fce491c7df427b88e620ea0eac86513ea26043a286c310a618a4b1a41b786aa4a2a0d2c17508be11949ef886482eb214436182c10ede200c2788826819303a406485b303490326074833901860ad40db81d5019200840fc801302ea0e5c439888711021b3c9d593bb059e09ec44788a70b02) (ReplayFast.packedGroup 6 0x29b687e823120bd236e432807f11b511361ab844d0721298e825905b063e38e252ec0ab00512926850835d215d28ee872903d046246c2519ce49046238e250ecbb126b62e2a501c555096d28068308ecd06ca41524fdc9fb1e1127fe11a906e93fb3b4c11990149237001c48d81d293f327e48ca49fb86ca455a4fcd16307da3ec24fbcc55275630424fac1330c2927ce113822509da5e3a2c6c6690a9216324f8cc5316e2315460894e9181527be54d847d174527b660896ef18a927ae0228a4e93d301fcb7449e7851a099c27a967a93cb101425b49e380fe08aa1dcd695077254ca312c6c50c4927862888515260e41fa323c84d0bfd190e15086430c8d277e4c08ff28a7b010429e49dd8c860a824aac95510c9276e08488ec93b31924b7e49d7909a533a4eac0070625274e427934693a305140a1819a868f0d1c94549cf972617bc6234409983e2e242f78c1c873b10241ce81d2939b001c18849cb909a17fc2718614939307940cd481d913220724e3c60d2ef9264e3358992938b5c6c1de49c3886261b24e0c431028d26fe003830c937b3a648e08327246d04d6964813493770fa445749b9915e0fb49b049b78a92190c27f49b5a6ea184c27f48e59f3e2394baf907293670fb47a649b185fe14aa4d7c46b187926a6ac780629347118423b8c42933f0e1425446478c8e13fa4b3c4ed12cd26761fe83bc93370f5c1f68f449333042c9a349959d5e3afc1ea8eb4932719dc25b4991af923f424c7ceaf1d7a0d74758498da9de59024c5c29303020aaa4c3caed08ee2b9a4c2c3ed07d646f24c0c3e307ca0f7c8e4497b91260c3a4bbc9771f8238a418d8fc892ef25dc19383191c4125de70f83211f6925d615282ad0cea23b461f4973847a03a415c821f052621b40e94015802a25be0b2845a8aa7154c25b496ba47647024b3c4f50c2925967948f1b06323cea4b1cf9902f20c9c7cd49618c2a12da4afc26f1df9257625b82a1103618524adc81b0c05256614982a492af0a4c03f8dc092ab0a4c0e94953838a072c2cd97b925fd25463348675096d102602a8408929f078c0cc494daf7e224231cc58d0c7213fa4a4c3fb06192506730894122ed251e04e8097141525160498aae928704ec0a081d292830c848b3493f8fd214da49ec54710e6163249dc32f08060cd249cc61510e524de2ba92ea926b01a4b0344fb80ee13ec112493380ea5d82498c6f5000124be0e281bd033924b60c6818303a524ae41392cd093d24a61c9857482e3145c0b8492783c61eb2478c8f122f524964368878924319b4426491f80860e0c05a491b88060c3248cc50727e924561398f169223013429195be9213214405a49079122074a482c1050051240e07780ed03a5240628d956a91ff23fc76a85031da523fe284850f1ea923f683483d320e923ee4388680878b00641e248f98cea610a22ac01508a923de357845a91eb144cb0b409f806e027a050c0a1105d23ce82d921704de44f2478c2731f4d09f613e8f5891df09cc8c548ed903609a2229c45311d5238647088ed1e5608bc87848ed846208d477648eb8aa60d5a473c01508b5070603681c0814302842148421178d23967cf827304da4532471d05d02da3b32470cecb20a208cc80648dfa0263b44119907691bb5d6c59b8b2f083e2cca232c47f08ca2b0a46dc15f005110262048bd291b302041aa48d59962109423b923491a721fc07848cf83ca1c2a454cf9711523d7a267c6d3091a133a25ac485096923362f684850bf1232e2cd824e918f071497c92550b4e0e9a462c50524d9230e08088b982f6074a45acd9104de3592457c8af116a3f941f38fba916b0f3c1e88fc4915f5fb47f948a78b464a2c1d29740914701fc0e948a191422cd4595856316712286b808c570ad231f244cc35306a2154c22c48958a2e533caee85d10ba60a242c34007800e2312449c00711290a260038288911f001c7f0488d800e620a443c0072e9d151e00385469103001cc5b487b800e2daa43cc007317521ce00398b490df001cafe4865800e5e7a430c00730f9217600397f890b7001c64e4857800e5a42429c0071119214600397ac909f001c654484d800e324a422c00714dd04060038100907b001cb4b4827800e4aea40dc00728e91c2e00394f68d73001c43c410b800e042a352c00710351a760039290896f001c35c41d3800e074a25ac6bd2ea1054e0ec8c2f02a5126e24d935689670e945ec41cf800e231418741c9800e4ce47ce8557010607e4021837725ba5accb688575226e547c0b381e5251a53ba0e0d2af023f00dcaac40a19746107c5cf40079a721a7425b81cf104e375c00380a1028636f440b95b506b2368c6f140a18d3a12dc00381432c3e337a003c4b726da1a7425b8115199e001c3528d9e800f07046798de306b200c40e792af046a1cac38586fb039205ac0508007023d07260e78359104e375c25984b5039258dc251864d27e615046da41c986b2209c6eb84b3096a58ec0e792af0e4e1fbc287884927e635442a096431b2d070608a8415104e375c25981c1039212d42508199264a20f44228ced046a36aa422d351108a08d468083d919e921166f983d91c0120f60e788270966200657b935b16051a9641393111bad1a7666788271bae1a940e78ddf0d3a367c69c803f064e561cc1844b7896e))) (q (ReplayFast.packedGroup 6 0x74a4bec9210cc2224c4be4ffb8c7e0a927fbc3fd2db111361c58d27089a0a7a48cc033226913de16d84f712313fce9a08536816721440594fef8a1e4ad41044fed909e0ef27f2d18b22ba0f548be4fe1801a0c423a3c747105d3f4690a8f3706da48427e7d56504093f260c980b69f8b04241344fbd870a02da2e0c133136a1704358984930553eee02281009f6f19944e5c9cb096d3ed611790cc9f630644005889e9f5f3074b778c768447088c1274fa3832202da7cfd5732d9a1ccc04b96d48e6360c439895729f0f08d478f4f498b5e3d227c2d05b242a08c487c4f5fa066462411890da9eb338ec190904c9e93036c1274f33ae7a0e2a797c4b71126185221eced7087a405a795d70318513c6603b8f1184925e92068c88301a13c262b285ba9df704241354ef591060e82777d3dd05825f0465949c185aa11dc4e04ee99dd23ef2776c26d221d26467c2899104da09cc8684ee9a08209b489042b5a48e0ad41ef97ea856b491cc1182b493bf277c4c049ff9e9227fc91b48ebaff64642225c3910716112c4754dab89ea36aa5cfd14104da417a13dcba117522e245cf8a9b075a09ea4c4d18913123c3a773cf8104da424a772d11304da3e9a76cc3d322b523c64789030857f17b415f4ed5b01e40fa769c5091c37148cb0c4d499a92130670d84c09d970f2c1f28f669d8b3b1491783cd1fed3b161e583e51fc53b0e82f8f3b046a487a75fd0651ed20f648394eb1a2f23c2c11a90309d3346cc137911e9cff44bc2e34e4f84de085a723c3e10796456a721cd97206d38be2d797ca9c4313741d24e1b86d2607a6c8cdc1049d063e0e18d90830b063c0c281d28b4f0e8cbb385a72cf934f60c5818103a526ee1ac94bc8213042469e4871936221c24dcc387074e449a457c9b9115e0fac4dd4a778da617f24c8ca77202d263e4c7899106ca0dac7db4e138a1251bc1024e078a9e0d3a700cba32dde2e226fbd6af09ea62aa6fad7c50bae2dae086810916d6099a6f9c54f06a937966f2905a8aa75dec426454f8a9e154a6f6c445077d37ae39c811289833c6c1b1919e85c7130428482e297832f0490d4de5a97a46aa6f1c6790bf52f068f983651e7117062e08bc09b9f00fc6e74ddf8d2e4d126ebd01f096d08b614b822d04d52ed601c8bb49b9f00dc01d8eae9b8f1ac435585e3110536f64b384b69b6b0f3c9144dab89ce161a6d4c883074d368e35583a69b3f145c33685470b11365e88c826d1f5d364e867826d1f2136460dd81989b1b00c4ac441c9ab3207226c4c41b2751083e117820e90a7078c4294d87af0a5b9a4c2c3e51309276e0e689da9093143c42447a38d921e8a434c6c510d1342e2ef8d0a99d7152c67548678086414a205c6d3081508e66c382388c8310b443340658c8201926c3c25701913616222837309ca0d5400f84e7078525f62be857704ae032427f43b386b20eca26fc1d724990ed6165897c8567137c1da406f83ea01ba07bc2b301ed35f611a973894d7078c53548358a4620d2295c59f0a5535eeb5c85369aeb30ac2f68c2c926f0d6449b4d73a5fa48524efc3db13bd26066b989812e5d35ce8de91c307d63ef26b3cf7704da422a4efc3e113bd359689c8c2a9ab745ec8ac83ed1f4d1136226838a9aa331242408c269a9b002c43e894e9a9347cc79c835f235926ee1e989bb237517862f0970f25c1350e35e9864887f2d945c08b91172610fc5c64d3d821a074a3d4c7a928fe4ab269dcfd707da487269cc00b10fd34be5c98b7b105e5f7c5514aa995362aa45644d2b84ca54d41334d299f5640cc1369114857f1b0cb1a82be9a3f108c2128c1c88ab213c22a4d1d8b1e103a0e0c36503812ab623b8c2c95532ab456581ad155126e69b089b926f222ba43dc58f07f6015a085c10b10f5130e36097e30985346e74491ad064e486243ac57d0da221d44389374936b26d425b46878da21a1a68cc5d50225343e02095b29a170a441334d078522215a467c2ad119e0a9a682c7b7035134066808b33084e2d6a680c423084a2cda67cd6ef16b533de355868699eb079405680f099e745e4785836b22b12d3e36482bc96972d3c5ad841b16952d3e2128417169d33b60218381126533ae1ba913695cb2d04b778b1a949f293c5724ce7a6b64f345444cdfaaca082266dcb192dde2cca667d51f07822762386cb030e1a2bfa5aacb271526054c5aa4cc78302240a662c893139925e6165897899534ffc1c68f9d054101561998055028d32761ba95ec96a311ac5a84c93864238e200ac2ff06020052646c16508ad23de0e388f6991308bc7234c37a82230da2f8c00b0be20672356ce5f0d5a425262ec3c1097d30e686e8f11045e40d261bcd2d19d208bc6a64c2f803e480a607d3ff1391300e13496b493ab4ffc97a930913a92fc6ab682c697d31b3c643846d15a51b3e23a86ce97bb43ec117905c97a70cbc44997a097971c5ca71801706252e5e6288b9718b12f0642d900709fd2ed601e8ea48c27184c2954ba789fe26c630989b0972f107c62a4b6b856e074a576d0370462437a274c04102010176018805c88cb13a4232847915952b9635386b70b8d27062308ae48d73015435c89c10625015602a813306252b9e7fe82312101206640c900295a31a84aff4aa7846208d477a4a8398222e6c55f815318a529be71982311c8d) (q (ReplayFast.packedGroup 6 0x8bc81d42fd85fa48aa962c0232ee93d0e75c8f5307b23d0a961d1592b6a40c2448c891033d4aee0498aa2a56b3d2412c522f9e2212da80ac5f3245d38867108f488ccf19cc333901510e54ac606d8258a19f4a9412c449b893627d6b2395e68937433cc4f849b2b5a1aec2c592b117c214642c495c1256a1b4c92589f50a8d4ad605b92b38fee46f2958d0cf0d76162c454810d22de5702867c49b086623c48de80b7219e1464ae087f6a37b2bdc58198a71509433e35d84312b5a185424d88f1082a10cc8de813d028a02dc18a86bb0b16096415c9045223a2664125824710e6433a88eced5223a3892916c3bd115d04361348267021a4cf238cc6d3091a1c627ffc09315f5250e04b8a06849b0934ba048d98496096245ac8d91ffe620224dc6bb0b16250c9168193008218d49d896d12e62521c24d935330822e04ad58041016a01cc0c38139116a230a916c9432bb21aec2c5849b1386364413494dd268e498c5c0cbaf0e8e2e04b778b85179e2f1c3228b7a9b2309a44544943a45a048409181e30d76162c12c859b0c0653744a18023033e05646c84943a45a0ae4b238943066948b68d1818f10f2078ca7e86bb04d60c54454922ca55f0f648b8513b81f603e489d50d38d42434a954c1df144d4a9e0ef974ca2df146419a49b7936e0a7a888c10904c93d0675b8f4d07b23d02817d11122de09bc817517d87a20f748be52a5a5fe093a948cecb20d60f347b8528d8642475a93cc8f12459261e8ba925d130d115627788f708a949de8af9275a4ba20ba916d0311cc245ec9169096a06722fc3ba48ef9f5623bc819526da5160e8c2d583109c2b381470182731c29499691783eb24c30f447e9525da2e645dc30d917aa49b487430d921891072294441928aa49707ac2198146a48f3d9482c83d920c548de917920907b23f5a3fed1f320ba43ec90e87fd1fad2e065c08b9116ea19145c7522f9fba483c1e9921ca44b3f9c91a83d9244948b62899268a3cf479c74d51218c224cba824d211242e0f449035045a2421ba48248505208948ae45283a69d333a6481e4347805222941a351238a5252424dfcfc104da448a25cc4b9137d481636993ee90c307a4430814692ef09cc4bb51978c1a465a901d665285947fe7dc8fd9064e388a8fece7904de39420dbc1b704cd177e13285df053d479603d805301b9472634b93a0930f261c23c8485196d21c643889b4a3071b1c3104e479c8e460a4f2c84f13c9375e2638dd69c2f00cc01e8e16a38f186c2fb51bd976628ac5c5825f176146ee0f1887d119127be5cd8b89174627bc9d5443f887e2e2a8dbc66d17d3154c2ff46cf8d9e2fa28dad34d2c3613bc47351a787f60f028d1c1c5037a06628d0c07d2405465e29985bb2dae18928c6d7b5231a0c8c1948e6ea31b46bc1928e8aa31340cc30d903a914b03544525169a44246cc1938e8ea2bf23c4ad597d080471a8c01146358d4218d2445c88b028d184e9c296128833109c20c8ca4860b0c143094c2f877a4d1c617971aa2bb366c6e583250646334a696c4a92bf634b28adc189028d34b60a1894e80cb019413248b5916a34b28abc13903a506260c4817f03a5454e7bd90c71c4a603476a49e5a6a6111c4f28db4a29b01341075139a3ea0c9c741512fa35e482c1ea9220a257186c72e511da4d23dea3a7c5230e9d446688e9118a22b177ca794c25a22a11d42308c24a24f099c45451258c7a62fa890c6e90a2614248e650d18b1e05a4014841300a6074a438c6ab10e136d6427934c872b0e54196c32d1b6a0f9c8684db5865a36d48e1510588c211dc5ea4bafa20a2ebc2308bb0a1bb43749ee511da23a0f6c1ee9164a23b462c1f3915ca21304cc20786a122110e56c69839523920f249165119a30a463c1f0915ea22b5c5c6134be997d211a42418ae2a22703ac5ed4aad88ea2ab2887c15d08ad26be4d78c4895d32ba42358ae2a19f433c6a451098d521ac44da510588ea11a45e750f18c0609a40978146a1d7068499d95aaa1c3180c4ed8146a1bf583ca6450dda75e16ea86dc3bd2ef63fb2447c2672ef6223a86cd2c9115143568c5911504de40ca869c6a90d621acc4da48d98a9623625b5cb6b04d111967d485fd08ca128c8c74fb39f6605b478b50d187a246d2867c54b256622342c250cd830e2422443c18d0306221a706d3231cee0db470650c7b09a4ddc7f183d51f813c7636886910d05266e026959c932b26544cd8f1d1e4d250e090812302fe166c4a1509b87fa12da7f9c04d0a463fca849ca21012a2a3a842ca5f01262b4a0d2c1df0349420664584211905216e099885aa0e7001c0e981cf01aa00a2834c00703a601ec014506585b2615a59ecafb168a286c59e8d891635414e6088a4d18b231446c48b9a914701ec451505184623e2a826d0ff15c9411e90a93f320b540feb088726a0730044b6e50379f4e45641eb9170a05702bc053886ca04f04ec80fc851294540664ec8f9d2861405e80991e4a02b10047975013928e409a806d20d07ae3f6a440c3fd1101402eb02970904625bb2804c185095125164a28a3e9fdf2ca4b778b5c94df1ed4a1c413794de39a206cc13701b139d62a18fee9c4f0dac73a49b39c4e0fb474d430793663ada06cc0d9060d1bae37596509407558c501967aa00f285cb778a20a00701f41aa4fff80fa) (ReplayFast.packedGroup 6 0x4c241568fad01e2032c9ff8143082a2ebc964962f10963f125d7c2a5055a18fc42a96710aea506c5d78bc1143932a6156825119524c9424892f527fe07a407882510286095c06f9015259258bc87f8aed237a395c6a887e116aa17ccc059062a02b117c1568143082a2154b389741049a20bc8de8ecf09da13d44c98ec30c2a14cc2188e3099530a94156863f03d203c4065930927fe050c1c68ca91f3a4b24425835709ca536c7e2d0ff237a40545aa4163856e058c2a995ea91b704f446d886e9f6b41144b18ef69deb042477a4fad8ce2154ca424f59adde2ada467c1971a7a233c35386af0d0127c64f88b2a9eab1a9c9f64f4f814a02ac4364eed9dda40b2791cf23105d248e7478e3904de395248ed0451d324c0c1f08e8e9217242c491891d2ddd3c8e58196e315ed3bde7cc930302f13bd67e2977b11d93a0600d83109ca7093c7a497b293f727ec8b649f9914227e225cd3ff25ea12e257ecafd1e463d541b38f4e95fb2bf48e5836924792bf61b6836b23892596b02896529025c22342d5af0d761a12579c1c7038a0424be24aef95fa2bfc579968d15dd112e1c5844b1f3a0a7a425d51f109536367298d8c9cb327f4013832111c12476417891d083e248a13ec22f046209f272bc5090a0a140c83f4e539ca6396418f8e809b1b479c6c68e7d20dd36366c6826f1cae0c84896493192621e3a767cb9527562f5a72cce591d413a0682791eb04de44c2729c31d06523634729826f1d0139f613791489c7f451c91a826f20d938de8748fb511bd38c6b388e009c5314cc58f4d2d905e34b45eb4df3abe60ab2576d22124160f647ec4137826e000437787251be62bb48c84df3b06246222efc5df21e12a9e5828a8515f22bdc577882f0b3214cc9df49fd9c622a9c4fe4da98a3257026c6cf5906520c7471b4aa7954e38c2574cb2715262d149e28b5a89a7134c5744d79a0be487c11890fc8e1b1c344004d519d1e38e41398e229a5f3a8471482731c7d34b62998d2e99cf0c741948d791cf9329e3578682845b074c084822c9877489c91c83d91fd130be90c905d1e725da487d4ae9aeea610c5744bf3a0ee3fc4136914e92cf056492a89671be528e63068a38979708c477b4bc7848e25ca10bc271042d2ede6738b231ab22a3a4d8cff506d63aea490cf8106d63a9a48cc5a113611d0e05b818d1211019e19a8433082a246403385fb0cf6378c28b8559028617fca6d85d52a8a24842c893491dca1d0a53fcee5206125f6617861292330cd448c80672a8a48ac12c832f0cea19a433f88930862051409e814325fe074c4ab8f4917a60034b7988af10ba266422883890d75246619a8067308648ac15382ad056e056c12c832f08624bfc43747e1a17640041398f788e871d0c5ca8b9314be46923a1d6ef283e2f5a342d5ad0c2a367a269d5ad0d765db430a895088834364457417185f63bd2033c33508620cd421984410afa15dc2c0832f0b8a170c18a95e709a617fc0b881a30cf619844be85d500ce1f843678d8a89a716042d9868511e219a433f84d3115d1a163a1912512321a14269cd07056e134a48cc41508be28744008da9012e0b1c427866689a7019c1524441866a10cc19a843108820cbc1778335082a156448c96ef09a62f6c53f8cb71b12329a269c6c3176e0af43b8876f0f66202c40184d317fe50b46524bb7905e2f1c7678a2e96ff2dfca168bcc92330cbc1778335082a24645f68c47189230d4901863292330cbc1778335082a24645cc8c4f18762fcc2f9942d2cca59b248cc359062a17f42d98cb1123124ae15391268e873b5471280311b19110619a84330882569ca6790451a820cbc19a84150b8a170c12995e7086218545e58743125634b45db492b925634b645792c9077a22a466782a692574d6c4178da9178e3b3c5ed474388620c5449582a704ce34b445495d9268e4472220c33508660cd4197843104a61054ad394cf1a8217142e18bcb2bce1854220892b199e48b2220c2a704ce35444548b9308822e2a231c74308f6118a7a6cecd1e7e09cc7594441905e289c2208b649aa323c457b4aad955a3542767c5ed18d136368228d8c923342ec91091b312323a3a476d73311d9393657e8afb15de2c04b9d8af49c7702dc02090cc9c37226422b4da9944e4d6c51740dd80e603726c6ced5218e386c7bd4d07909e3cba621caf70e1a5bbc5814bd59d36395c1378e3a94f33d34780826f1d9d03ae07591128e230cac1d1446f987a11bc61344638e86118c62140eb8e2203ac2318bd494bf4aa45c947458e8a29cc6838a5e8e8b29e43a24d0788de29fa53cc47b08c629e25dbcbb717b612045d84bb788ea11dc5db4cafa722579a3f0c7e108b1277e03e8da893433eb481a826d222d11ae8828bdb08d62f3a41cd1d71d124174726921888d311d42348481195d1ace35f88388aa310544ef42b5882a0ad2116c07f0459114e34f86b2860b144c6c641c1846a0702111c5ab0609034e0698222849b154412640818102114a482c1fb12092576064825713411ae635c830e90f70adc4ae420d84e2083240ec00d10f517c61ac881c8773139c1dc41e583ca17c2461c04111851ace3558d06873b1acc1ce4ae99b5660f436b896093832704574522b862a050c93c43478c224d4a17ec5af05fa0d1a1a5d3e50c7a0d2c6e050e3a1c6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2ac0b28841305a14c42a985b19c3a4c0c7d2455387d23b620a4c435021a006cab6808702860b1c09e8903082a095c6a282ad054a0a3c33d81672b0238c420a89631cda0fec4db40bb96ba1214547401b8176050c00d8431021a03b404381e90aa605241638279206d052600d8553017607a408680ed1bea050c06f832b14fe05222a9c0bb0286205400d4161a3b63a348309011243d0556880823120c502ee09e8143003610c418a810d01da07a415282b710de21440af828f02ce217405d81550aa6058471685b1264a63448d64161ad661c4205dc01b03d20a9415b8431021a03b4437816710ba0a3c0af813d10a20ab41288143062a095c05d855302c238b4bd084a50b6359c488e416199da3eb491b40bb83d20a9415b8431021a03b4437816710ba0a3c156863f04a204f40a1831504ae037cbcb97bf06b20cac1818e2d02c24c9433883870176272a0b0cef72239052681891771cc240448b340818a365cf200dc13d0286043404381e90036003c052885105ce0b1a00dc251086a04f40a1810d01da021c20a81e902c20b1c481801b309603640408af302920c2688585b0829317f421a8087082a095c9928671054a19940b3815f02920c242a9c84314ba1b3a0a4c149082a39b420087d7300e0e1c367885f15d25f045db4081886a006c06c810d027a050c0438161058e240c076841503d20204005910b02c622a408482650052059c05588e108c9058e54d8b8926fa2e8a040c10d027a050c04382c7120610d420a828f1c6239b4b3883fb237a28ec57683271c49006e086813d0286021c0b082c71206094421a80ed082a07a412b801b02c60204252830f1cda154c2d8ca7f1c01154e2fe8415264a19c4152855302ce17fc27285b113721b3c184c85f19b5020620a82570101058e2f08b6b09de176c1879492810338c473683fb13c1006e086813d0286021c0b082c71206094421a80ed03d2095c006801b00325e5cbdf8309103a0d6420088f70bfa2bcc0408387264a19bc248816321a10206579808101761f5c338910b14fe4b0a47bc3591c5a095c06f88f7223a3ed4147927891ef2784147910a82c3043407681e904ae5acc0218df110ce139c275851b16d623dc0a18a8302c200a247bc14310de215447b8f55115211ac6c5416182be058408782a513c21a242324a83886a050c20a881d143b38c44f0d671105e2bb42998b952dc62f5a4dbcdf31a5a3d6491b4965801626da49bc0271dd627849814243842607a407880cf017a4c2497a93ff04ae5cf40e78f33126e39b462a8b71157e315c2cc824308f24f2cb8a496196062a149be8af69263215414c48e189421a22425cc1b0ccf5bbc63a464589ea0d4a252c4e30949112e56296ef155d0be64fe802711c2396449882f8853f17f42a985ff0cc6138c2d88960852f17f412b8517261646da11fc7f705a623c454241b380fe0a5cb008efa821b04f40a181e904a203c49ff92f503660434925842f097208fcba0824d10ca13b427284f50aaa075430a85ff053a0ef425b8269098e0044a7888ae847f10bc0f4930925ea4ffc20a8257053e117c22585fd1bc62f0499e823f1e2a39b458a8b0d165e1914598444b928249e214fd3ff03d21344902869f14ee0a7c4a08fa915523ecc8c7410d83d203c4065930925ea4ffc09e8143082a212c08694e32e82219449b844b09ca13d40ea86cf143a17fc2509688821b002c0f480f1019603340a1884b008e00a498492f527fe04f412b89650cce043445481130bfa19bc33185d517a617fc21a85b1213504369648be9021a13bc2ed97a1305d199e22f841509a62004218832f2f423c54be584ef0cce610a4b2c00b03d203c406580cd0286212c023802926124ffc922813d01be2a0c2fe864d12ca536c68c85fe92cb138c28085172f4220ac1c88f152f4e2594595484b83d203c4065930925ea050c12b884b17822a9ca7188f1202b3ac48de4aa797822a9a5f4c6d7094607544474bc18a3617f43378be8909707a407880cb25ea4ffc09e884b29c65d047ce8865071a139427a855528521e12425c84b154e2ebe28d94da954f050c541c8f12565212e0a18257150617f44254a83a7fe07a407880cb26124bd412b8a830a3646dc2ff84f50ba6175422c8357071a1b3c8ba4a8384ae212e45484d3102b0c5493c44d38fee2a9a0d9c1e901e20334065930925ea050c09e82ad054a18fc0d984d3240a513c92584c7091a19fc4bd83511cda4bac54144d383660a94156863f03d203c4066930925ea4ffc0a1825104ae134c992867f0cee2f4c40a828d2029205697a82a5055a18fc4bd8e6d27fe037c42a92c921fe454a269c1b3054a0ab431f81e901e2032c1288143082a037c26994e32e820a34a0d83911056139427a86cf143a17fc7da44d3854a0ab431f81e901e2032c98493ff01be2154964884b102a22643678d49185d06ce15282ad03d203c4065930925ea4ffc12882571f5a2ebc0d985190cfe538c42a92c91782502c21884d29783050c1ac8bc09f8b5edc55c4ca9972a4d6c5eb4bc181be49946174413886a25ec8698412975f18fc09e814304ae4814a27924b085e131c17284e309ca16c4ba0887a8367095c12892f503d24c241568fad27fe03c46548baf0cee405425080cb259206ccc0b913711da1394ac64baf9952095c12892f503d2) (ReplayFast.packedGroup 6 0x5e840238bd309e6234c6858dea826f1924065800113b20f04afb91372f5e13b443d410d8686263c1f682168003000415b82a51b01029607688c2813f52f48fe40259d324c0c491401b884e271a000c0010036009404f80a5289255b46f883810a3607b43448986814b027c012801b000207a48c6810d281a4cac0a480a4821b00940f480ed09d10296005801b03d2549c0a3932b025e3d3c2ef8be10bfa57d46328d2913dd027e012801b000207a415282ad013e010ca248df1014a139427384eb119243c49248fbb0206033cba08c3e813f009400d8001231a027c4ac810d0272240a086c9e700ee006c15695f5054a18fc0f4952718ca058c788868511c9027e04f9249020a040c42a409f80360ab415281e92a4e051c995812f187e5f1462e4025803600040f4930904a203c45f593ff281a009420586cf013e01144f5973d024a3c542718107039e35a4bac9172813f00940f4801b01e24ffc128840b17d61b3c000918d013e0a5c2fe8f152bea13ea04fc2572fa2134a012c01b03d203c4a0693ff04a2000401280452e7a0a6c086402580360ab4afa81e901e2503406593ff04a24c24000825701be463401297411f3a58bca7184ed09ca13d41c592eb04862e6c2ff891c804b463415682a5126207ec87892c9020a13bc27a84e70bb65dec0e79109132625d4220839110562caa000c01b06660cd418a81e90002010cab680ed02020944a938147004a04bc13282a52a9a002c7a787850a360a9406f88a9105e04dc2969172804b010c00d81e9028e5034995813104a2169c49881fb21e23d3cb27400180360cd4199831503d2037c12880f117d64ffc06580cd281a01144828125004a041c356835905ba1ae418295f52a2e46e415686a106fe0bb436788611e2a45cc31180010de21be404f882f0a5b106c57f409fa49e40bc5b1809f20750c1600d8333066a07a4078940d008a1ab416e86b904a20c1429646b9803607a4078940d024a009406584a50bfe275427a85d1077114b60f480f10196033400d940d066a011448293ff17d61b3c4988125020e14b4b2486b90e9a448493b474d96961d1c61c924f22fa438a35cd8110d7114b60f480f10196033400d940d066a0114482852c8d9f5d04b8688648d7343544b0452dafa24052182c6ad06b2006c0f480f1281a0cd40228125020e032c066890504a24ffc984831504ae0ab415288550c9a3eb414190192e823e74a71853f071a117c00d825701be1ae418291bd105e3b3c761861b0a5a395c8a2874d241d0c1649180010de21bbc37c87250d9e1f5c40a82351e7e0c1477e4815a28609bc91147d7a0b20f2c83146cf96aa17cc8fc8f3f013e418a35ccf3711e6411a356c01b03d203c4a068335008a032c066890527fe0944657939509ca139cba0893110aa49da311ce63079639aa2a9c8fd1ed913ee5998b191a025bba232c8930621110672c8c651de10436086885488175034878810509ea5d042ef429f8cee1b5a149d3670c4909ee7ab910d180241f2116c30d0616003451641c180da0d020b4c16120be3cec0e091f482bf14cc311410d89ca5d0205dccb116c62c22055c0bb08f211dc54a401b8286102c086801b082a02ac0998431085e558c07681e904a2548c11684e509ea17fc718414984a2548c27d84f516d502ae1498433021a03b400d956310de05a44ac813d0292094413d815f2a9a548cbdf8e2d002202ac0b384f5053e1102149c16902920cbc21a4169821a006c07695630292010c0afc13d03f207a412897bf11b50526205810d003603b420a81e90292057c218842f08020fec14980ed2ac607a43d680771e2205a4076956303d21eb40d980771e22058c12888a929ca3e742fe8553070d05a6ab1807713161194ae981688d0b19c44e5415f821a006c076956310de052420589592ac603b40f482512a9a5394a91816702be38b427284f510ba17fc6c8911c8b6317f48bd414986560522149d79704a2169a0b4c29313264ce4af981688b4f558c03b952317b213b435c45538cde198c3eb446592ae0a4c4c994ae88170c540a4810d003603b4ab1886f12b2442a0a4c10d003637c427282512a45006e0a1801b085e0434076814904f755b40f4808704ae0b1c13d95d30d76162c3429205081641146a284419b22110213dd56d010e0b1ca5583851b5617ec4cc88ae829307a4128801b086610bc08680ed010e095c09e81492f2e512471682c712060a7c13d844108160ab488589f8888307a406f885d1c4a3b547bd804d00b90a7e12b8a77094a4fbc18885a7053d09ee086813d010e006c21981e901da10bc0a49449058e240cbcb825104ae59c41478b6b222213bc27a960f06224b74be18ef5098e110213cc28722aa41fc1368ff8829352ac15685fd1ab60ab4b598df110ce138c27384d116d61a7c35188a92e364a2c13d830b1281006e086801b2ada021c0a182c7027a240c0f480ed04ae052418a843108ca1b3c28b86851bc609e4a6d83590aa64d248c095b50d59154e06f89a11c864d242a985090b611b3e076881508cb55b404382c703d2351415682a50cf6059c42e88ae82930944086801b2ada021c0a182c7027a240c20a8257086a052488581630d9e17ec4cf846521be22a2367c00b2ada021c163825701be23c428b8de329b617fc8db89a11c86175435d80d906b2)) (q (ReplayFast.packedGroup 6 0x17fc0d185d51a3921d69eb87b090db1a240c49253194d218636885c69087078c42e484187424a2c195940c907b0484b56481d8d4223a240ac6c90c3d1f8602684408faf143c7e7474d965e286458c8d89166d1cee064801100325764459471585ca0b9c2718fe08df3100466246f189da1394a2c88fa8d9f59ec4f4819a8d7302940e946ada8fe1c52011c6b10d6e008c6cf84b88d2b00dcabd96568d0b2cb458c8a19107e2cd22b9d55b28fe15ca341d09f1ffa09bc844429bb0220a6a311c879054d0a6e0d0829b0a75177e964951f2991169609c818e888f1694bba410b888e042a2d8c5af04b114ee29d8a9515260ab42f685b08bb738a43d8453b8a762a3c3698a89275a000450281dd15162a4c5438a85084e18342d3c5f32bc914ee29d84251525153e7db85fc8a7b60543ba87050f4a5bc4073453badde2a22296c22910a9149e1328267003e580214ac295245d13ee2a1821c89e73aa475e82311d4913ae6e78bb486d30da47a344e9a362467c1b091ac89a70d9cc7444b98d4633da1b4c3692e8647021b4c36906ce3d2a241c3a1074e072c45a442388321054c0d441998ca108c20c44418062568a138c1f910da08ac114859b10f1098e1388262882712740d04223844621d2205ce0b191238ca1ffc3bb16b103f6795856901f90f167359165064e464a1ddd6ef16490d0e2aa82288613495c99d8864860b09bc84542f9809a400216ece5522820c9c88f42cf9d5a2454763429b9f563c3c0b6918484ff1a64b26427b9fb24884139905e84a349349084243861e10b418941e9956e3f120e6c527300d05a67479221064247720b0d265246d05268319223046a3cfa07ec567189903c61908f28819f2c0c57b8afb01fa2c22066c9772ad1032e67c8b26815b120c54840a995f22ce458681ad162902961ff899881332c6c9d58b40803b0f1418940018002360400e4001803a0264000819125e90266000801d038e0264c50845f129e021c44d86af056e1a9c0f4825701be627c05282c728920cacab092a1275a1a0c4958ecf1b0e058204cc01d0002074467a8099010e02a4056801d039a074400080a5119d02b693982c6814b021c5f84099a5ea007202fc235217100960be9156803b0074052800103d20094091812102720524984978111a500960f480a500020094054801d01460b3c04c85fd271603b402f813d1206055c43c963f015a1054a2483088133017c0f480a500020094054801d01460b3c09e80ad2892021c12b825101da21e488888a922162be45b38ba517062e2439d8b9a80bf07a40528001004a02a400e80a300be0b3a012c01d014a00040f48257261203c45f58c0f2f020334bd391a3281a12e427184ed264a10bc1fd829f082600040f480f12346503420a82571a16287200ec001003a028c05680a9004a04847d8853d257e050c41e800b23750096052801d000202b4a2480a3015207a401288c92a4e13ac27e85ff0131017e09e8cc6804b04f4000801d01520094005894d1205009600e8cc70001007600081e901e2032c9ff80cd1a9a4c2405280df003a048c09081430a7624140ca829b09d607b4175918d208a243c4cb895d12d213ec01285673089007600081e901e2032c9ff80cd1a9a2fac98480a504ae303ca06845f082a4c9400e954b00be16e424e8373086a0a7c15383ef0486033c1758011002605a47b192c91a1609a427a841282d3095c06f882f195214cc0b440cf83d203c4a06800101964ffc0668d4d086a0fbc6079325082a117c06780df0a021394ba082f910023d8c96492470fc2602c6a8424381be336c17c828d1c61017e0f4800101e2032c9ff80cd1a9a303caa5940d264a1054067930904ae0b9c17282e10022139427382692e82017c9c5848f085e0efc1218f631cb22bba121cfa9114248c202fc0df086a0fbc121401d800207a407880cb27fe03346a68c0f281a4c9420a80cf2612029412b80df1cda4914822805f06b216e4456849d086a0a7c7d483ef003a538c13d8e312592389413f9303233900761ac838b003a59042a7893707fa454a02fc001181e4ffc12b805f0776162a02fc00103d203c406593ff019a3534067930904ae037c16e82a31f522284c4291ed1d46017c8e742dd854e4e2c24a98af13e10b3e464952709e63a0214dc69510fd0a5e213882e8487105417c8cdb203a3c8a10bc28d2221052646192bf1a71044e35d95ad127102960f482510226050c09c95e7014a0004090812303d2037c07893ff11a607e427584fd00164e542ff819506b216e40a483c3304a30bc0e7c3c707ba483a0a4c00b01be0b3c15393b519d607e4c1290ff11a2109446b4113800207a408980a9015a028c0a4878509d6227c464890306565efc9b54149822603b400080ad138607a419a8433027a21bc663887902ba444409bca7f1701044e00089c3062a07a412b80df261203c45f593ff1392032c06691a324964c9414f8149026e22b424e82df06fe436c1538113051a43fc5768c431cae1f846a88a8d248d044e08980292ce2242a09bc00103d203c48d193ff13924c2412b81cf111e0a341518137093d073e0f480f1019600049ff89c92612073ca6e849f0c9204dc114824d1b79073e00081e901e2468c9ff89c9264a0a9c24a8163ace22e020a4c00103d203c48d180cd27fe27245f593091386) (q (ReplayFast.packedGroup 6 0x372c194861b2685007600e8ccb12220b1c17482610a8a1abc35381bf038e219c35b868108b607cc6928d210ca631cc268846118f107ce6a3804d1a6a2e0c139934f25821c9406f86df1a6607462d99544803b34d45c18545003a372c1948cca803b244416382e904c2351c29181f310ce1adc0e88d211bf633446dd934f06420b2c2a08723003a1f6c2e58dee83a31adc1308d0312220b1c17482b70572074465e8cd7199209cc329928f2a9a2cba0e8c6b70642074235bc911058e0ddc17341d1803a0f446e1401d8d5e071c163891110ce116c35b81d105d636b494584e309ce00722a2cd3516ce0b1c48886b70d4e171c0a082c7008a345435386b70b8e50445c1802b1a8e07cc5c08d6f04da03e4103872d176a148c5db8cd9199233042e682cb0a8a1c825dbcd4703e6379c6a98db10b9a01c25dac2c70086351c67d8cd31b7e3574026822f07692e0e284958297030044b994b71858e010c00782b7057208d4118822519c52d9e163804325ea5512038c54500e12d461ac82b70572565c6e98d52965f335c1188cc092232cbc488956d058d244618a8d47056e06fc0e38ccb25ea2d445b195450b6633ec67080310a1234cc3f4872d0f8233a41528cdd054e244433f95cb03352d8e97a954696ab143c9344b51a5ea55142d992f5062a351caa38ddb2822148c6a98d350a125644284822f2cad13ee1b984fa966f17cc598c60d23051ab628682330d5a575a488cce519c209bc67f42c7858e24446c08d9b197a0fb41f48cd9264a3342163c9111b02366c15b82c719ae0a9466e819519b20f9c66842c7922232fc1638d9b102e050c8ae4b2f8002551a488c2c70002366c6988ddb2a8a351c1938523006616cc49989110a6e025c3f4872d2d8234d2163ccef04c20b1a58acc371b1d2bfe1fd95b695e71514994927b2b891f9e0268aef0c361f9a577c329112d1f9e3f388c4930b0fec4c24071859601c498f49ef86ca4ab24c2cded003e5cda499c327226909564f7825507d60f4c9144903930226142a883e9246911460ab845128f649523a1c93312061d0a4c6d3391f3a616c4c64ae989ba616c99c49919fb641447b24863943e3d940178e3884fb264413e843d10c608cc1434a6d87025b824e5c35913961564c278e8b20be3b0c18a850f0fc242da4e5cf3b06da06341ac922113963f648ec9219272a60fc6c2832b24160f2c90949cb86da06341ac83d907ca476490c921324160cac6c282e489f736143c2800f002237da0c6c9cb23ea0d748d7818d20be47d41ac956f0086376c9108ae92426219c950832b09f63f640c980b289f729b474591d9009e00c40f882cb11ea1c8c93f8aef21fa01c427d86d9050603cc07c826b228129b65368aefa2ee01dc95c4ae9831a55bc910835911ee0f947ec418da3ea0d8490c40a5831a02944964ab7800202da4e5c9cb1e750ee627a83b891870984461495bab96256a4ccc2cd133124760e2891c91a7098446948fb84c223ea2b7c50d0add2aa619584f891fb098471d463d8da618f241ec6b111f913ae097883c869b0b5c27540d581aa0d32229c6af08a522e600096d08b5315349c440d38b52034a058c0410162061c13088b8954f078400092a6952b1aa47fb44f78a0613da549c2c31ddd220644089d295230dac806464783f241a227ec51b0c8d0ee627e83b8869712441a549af8a0a471a4d1c9a3135d2a3e130901e8c7b18f4bf04a8d8c5e350a114c8a30451224600581e311212a2e7f785ef01952a26022926a93bf0d544ef834e950f417c649904a950b3d0c5428fdd07a63d12542c3d107d63ad2541d06715063dc41e9906a95070f441f58f66803b0fec00e440d881e1034294830e9167078c4594a778a32327252ece0f1c9208bc71c4a3b97ba3ce2516c1552445287e018803b1c4528761948e828a0f287482f8507207928762848515235d281613991cc93f31b542e3893d09a124be4978385234527be12a922493d3162c35d95d92ae202da4f0cda70f2d1ea61b287a893bb142419387e0836f000403340658952128c1b992c9036e50c403240f19c1e03c479d49d5a3be3a44190922693970d948fa49c9838a4954936422384ae032411149b9a21a3d5c117907c936f0b4c29d49a9838a06f40cd452b9e92287c72942398afe14ac11c49a18d565a9cb4f499f974a28a45ce9495174526660fb95b0932f0c9c74240a981522cda4c7c3250a1a355a4c5c1930d11261e083955484c309846c04977aada019a3dec7bd16a22d724bad263271630f24b4cbd704ae28ba4aed67b13c606624aacec518752536995894e9283078c49cd32b033924c60ad893087474ab4036955c87434d4c08889dc849b0e8412683a2926f3f1c1ec91dc926337d4150491d8386071c4aa491586b249ca487d09d046a3b72485c26f225523862a588e0920b00dc17148fd8d4223b247dc19311a523de0008fc8910f072c71d940c8c73196c44380b682830dd4a05413b8a9218e2059c001028204ec05948e98a3637c2470c51906ea1622469c14111a51f0e28496c106421f0a46dc5090642013c22048d78002048481c48d38002409a468c04d135255ca467c00104b122b635a83850cfe501244fc67f06fe162a44dc5430a8243d2447c88f1d4239e41918e9a911f223c19283272471223e8e68329238521fe0d184b690f7) (ReplayFast.packedGroup 6 0x71c219842f061a04f40f193df00024ac40e946558286071a208c7e111b642aa206c481196248fc90083651ea50c7e3d897832cfd0a1e01d87090411071e8dc81c70246048414381890b36000418f8b0704b10a1e09c81c6842f166c12c41c7afba0c7c19a831f160e0004a0686a31b72492c2dc81c70d4e063a0e3c31f160e0004a0686a31b72270c12c840d0b724e2c2c5831503c60a9c10b89730056010c535848f16ce13749458287167a2554c3c8e570176071a143c287105e1044c3c8ebf1e822ecc5158bab171608d441f44119d8a106c30d8bb917922eb45e2865517990a1e472841107ca0a1c6178eca88233f748a283cd04da41aa206d38b0bf910268568062868f13d45f5431fad4a123c18f8133081a0d1a18fc5b9063e60fc8c68408863f102420881e3091e2d9c2dc932b231a0b9c172984f05c2138c4e68ce723c60c7c749440988221024247845f271600047d48807083631ac5288c6303ba2a32403cc7114b231fc3d7c1dd097f1b0c16093db20ad10463d7841103c6123c5b3938b0b723ea42fe922905c212fa3d7c411271606547d485fd231510462dc8411307e4632208c1e3091e2d9c2dc932b100e4632204c48f271616e40f18411081261b49958b670c1e1ebc403c2e505c2138c4e689d48f5f4e2c2478411081261b48c6860f982a307c60b8be50352183c3d788072da63072204c48f0812103462e44098b7260fc208938b062e17f4204921698bb078c00080c902720484091817f031222945e9c00706192d9eb0d940d10b910462478b672f3604cc1a3c4111ad20d1cc364b67af36123c206c133000203240f1986b17a60484091817f00a622945b3840d09de4d4a62ac6bf283131362b293a080c3552402780609887243c760498d931a3c5261dc50f27e208122a9c5030aa52fae064825910ee36e2340c6891ff61a0212acbeb04aa5f547ee4c3789e608cc11a8f5c985f08d47538ebb12163aaa607cfeb1d6e08d47b44c0194522e245d2989b173916b62d6824e97c32a0c542822f046a2f825f8c53b03b2075c50b4beb84aa48947ee83d11fbd2fa6c1880312b352f867c9910707a6440a5eed8a90ae11d0e76f836b2171007600e8742814b0074052469d803a1a724fcc01d13f1088e00e8222816700740594639803a18e2451c01d1145221e00e88868a9f00742a7487f803a21fa085c01d0215210e00e88428df3007437c4295803a0a52184c01d0611120e00e848288cb00742324113803a044a012c01d004906ce00e81b297b300747dd4217803a085a5e9c01d22b52f0600e911092cf00744b34bb7803a341a45ac01d11692ed600e8db4970700746eb49e5803a27925c0c01d2011062600e8188910300744404871803a21c242dc01d10b52dc600e8fec925b00744964909803a2422323c01d0c8d2d9e00e907289fb007427e45c1803a17025b1c01d1e5d274e00e89d296a3007477d4109803a04220c2c01d03092cbe00e8d3c962b00747034951803a25424dac01d1369293e00e8cc49237007448d4a41803a2f4a501c01d198d264e00e8992939b00744e649d7803a275a4bdc01d12f5249e00e8926927b007449e4895803a2252003c01d000d224e00e8892851300741444547803a151a439c01d10e521be00e886e90cb0074432485d803a217242bc01d10ad214600e8850909f0074427484d803a2132422c01d1089040600e81008f5b00743d6481b803a206a352c01d0d4912de00e84b683a700740e94823829a208a4e0c329211d1ae600e86b885ab0b544e0454587d2151249fc5f31fb9244659a8093158d241e007927c8a7b07742cb80c50a7a1ec241bc143231909fe41b853304fd1d3e284874e904f075c0ec87218002290235bc01d03c6241a269c3e107c63f720bac31502e90d6e26991f706b6486a126d4ef1f3a0932357c37727351a9e02196d08c3308c4aeb4573904e280a2a2c3e71fb90b1e000901685733c5c81d8235232908a600e8228856f122c43541f3806e143c2b941c79fba0f3485e8e950fc241aa0dfd485065d017633c95ae803b34d40df801d2b9e0b1c48880810a360bac6f8984f19a6340c65e8cc3001e32ec284826d040e1cac37d81c706b232ec1638911010232f415b82b9044a151402e8cc0838f003c15b82b916e208940e341bf858e007428d8911056e0ae41758df1001e06fc5b88225038e33f466e8c36838f08bc58a8cdd1abd06fe48882c7003a613c28d8df12b9e020415b81bf038e15140cd81f3054a34322a2c2c706fe2d8a0f9c2c70a3624446f8984f1bb65b0439586fb0a120d6401882b7057207cc6bb8ce502da556c34a8d4b2b2e35b20f9c911058e146c6f88cef01f209b428482c71222146c1758011309e351c02680810d5e071c1da81f31b76116c73883d31b6d07ceb60872b0df600c45a841d180620ca4171401d9bce376c00e8cca80bb556c0b68cd0803b007469a81f300ba07443534261ae7a139caa141d19a8e148c5c1934f0e4a1b7c29a92f503a1017613083211a6a07cc6a3804d1706151429986190d6e09cc9a7805d0e4649bcaa087211222293c163472184e610545ca96e311822f5c3b8842f0f6650b45e446b79a6a07cc353c1431a29098669a8b8304c1172e04486d884c300c46a3804d0a46000403195450dea16cc49f41f38062351c02685231706)))) (q (q (ReplayFast.packedGroup 6 0x36cc2a583ed1a2e0f9c6ea84451a1226141a79003261e1aea1aec141062a06ac6f4835d065633c46ee8ccd1b5e0bcc3c787890e5a1e4c1c296471a2e4d3c69b438586b20dd419e8db286bb37a46e6835d06fe0f746ea435d9b9a37a41f296471a2d0bd66a796fb1b29050617a8d9d1bd20f9c6ea835d1a2e0e142048de90a220f543b383ff1b8a050423484112a860fecb9a8daa86bf0c646ee41419bd214441c2840907aa37143b3835f07fe050425884ab08d2162c35d867f0ce64d4caa18719214632045a097c3210911a62e285c313ca10466ee83191b5d10260d58cf087ff0bd46f48d9d077f0f846e64385828236ca1aec2f51bd20fb46ce42f59bd2146417a954b1ba90bd6b9e81f387d6345a0a0cde903e605046ce41f383e60f9c6ea867f1b0507ce1f38dd506f2569c1f683d51a2e34246e241b58ef60bca0d5c00105ea021c2ac8de903e606d41ae81ab1f7a08aa1aec58b070a08aa0dac0870ab206d40d5858b070636720dad2991b3906ae34d84ad035606d434984ab27165cc4655931314e507ce17a81f3256a45fa17ad56d05e90d1e12b958106fa5aa405b42f59b3a095c6f48d830d6a08ae1f38dd483e753941298de90ab2021c00081f3045601dc48f854d1b3a4e24259989107da345a115c69b096206ac0da8693095629a49898c9883e7539400080870ab21a6c25884ad035606d434982f504560df41d281f314ce4c4c64b42f584a65392115cab72716162a0f9cc050c9200049f297e91f7906662868d62826f12c4257804f06360bd2098c35d067501ee2588dff29721e5a02acd87160a2ecc2b48bde8057015417284e505ce003c03d802b08be60fc170984f2816139c1aa8011078604c4151822b0c9a05ac923920d23de3cd487b90ff06ca07ca098c1e3234606647c1932b13c6105478a80a903c600045a888a916022bd45818a1315ee5d74a53951480ab00ac22f807b015201540908123272a4e44b24819509ca139c40e9353308204c4ad58347026e166c1138f151c9a050c5a590d4868f00040908123032a032445281378b4a21b2098c60329b9015602a8431068e078c7c180a9026204da1a3c02b00f602a433e82a302c604c6132966904cd0266b3583bc80ab01ec015800113864cacc35894f026219fc335867700aa139c1998e7f16c638bc12c405580f64cac4a7802b0f0a003c15181e3281a61ac5e086770cd619fc33e81311386217400080c9066639fc44980551b8e2104b45834706a900ae0e3802b307e0b94c2784e707860582015c07b0152078c0008315013200ac022819b034229ac4e181c502b610541958843118e0584a2c81bf0cf619c44f1884d0b2243fc8269007019610341df83ff0a6210446128847146d0efe20690ff0b660efc20488470a06104682e84111d1110262048e8c881b063490f43bf8dde1c9437a87e921fe5ae492085370aa641821d9c691256d026604c81c783c60004090873a813301ec93987850a324d7cb3c868909ce138c05481e3000203241e19841038e0cac535817d000e0c4c452928b09ba02620e3c3330286058204cd0ff1696412203dc0a9093e078c03d9647147901ee04c81c70242048c9ca84e504e2056403d869c838f02640e380a9093e078c0cd89c3038a056c4f188432bba058204cc1c70152127c0f180990766066c535832b118d0ece04c81e3272a139480192550272074a04cc0a9093e078c1d9815b2676066c9ca93910742139c0a181210152127c04c8ef11806180c354932f19421d1c71b846108d21d0204cc49f0f7a02642068b5d27562ca21d9c0a9093e078c1d982a7033d0ece054849f03c60ecc9ca939102fa139c78a90eb0f7a1c6c57d840d16110ece0e281c70152127c4e188430bfa05820e3c0a9093e0b5c0f1816b000260fc17382e505c2613ca0598bd0e76003c28084e509ce056c1e1835513c62a0c5428be10f7a0ecc34a91fa815302a42948655038e10bc2dc8001077e123c0ae94f52eaa1a7cbf4845900f2576412c934729de19121dfc0a9038e10bc2dc80010c9618e41df95d9038e10bc05485b9086614a4307938b0c52192c31c83bd09ea0efc00f8355000216aa325d38b0b72162a31cd38b0bfa16e49c581c7085e10cc32a8529015218a430788a11f52211491883d7239d18a630782e705c2502c00883bf11424832307ce6d07e6591417343f39cda0b84c0c40a984a616e40e384330a524f7cb5486d507e64c34217938b00022b442e38b150c1e219c173800f00225ea478883bf027a21e40c280a88c1f10cc21780011cda04f431c85aba5d6414a054c2e11e2a606405443f38b72170c9c58d412b4e071c219940b2d52071c21786d527be117c2948433082a4e2c0008615096e18a47368fa90c1e0fcc4038c6b18d2296a294c1c7086610bc9c585b903c61a9c24784c70c961c244e684e30a5216ac4fc938b038e10cc353842f03c616e424784c70c96388446748459fba47fc7d44709838e1a9c217848f0b72131c4b381e3038e10cc35384c7085e4e2c24785b90c9638840e2978d119d192e5e9830b108a056c32546a7838e10cc21785b903c61a9c55498bd05ce0b940e2815902ba0034272835524d91a9e32a81c7085e4e2c0f186a703365d540e2885d0bfa22ba353c6a70b72196e000865a8d4f071c219842f0b720c3418884ed1392) (q (ReplayFast.packedGroup 6 0x2bea0b8c5f326b905060269594826f048c35b4131820a20f2083c191131503fe2a88981120615147f340f388c611ba06ac25714ee019a059c5c30afa095c064854b12a219a44da867f04a602cc7ce80d5176e03cc4ec96a7054903ce2a5825706aa003c00b878500ce119206ac9510cfe152c06a85d90c260e9c0e292952005035612b80c90a9615f4334867f12a202cc12989b513be25f406a83a7038a06f494a8bb513a61cec29640b3936a206c89183c12dee11644ef40b180022882055c139027e230a029c5d3051100a659782aa802703cc6d7802900a6367400980b3008601861958b868053333401480b31b9a34dc6ee832700c2345c1eb8dc50baa0fec1e08d7104da56d41ac83e91baa2614aa78db302623782030c02902863732029cdcd005300a41f18d9d0052004c059956f07be3752014cd170052004c02980610372061c05881eb1b3a004c03b8079016655bcb258081272237546f08d551a6e5b6c118871d015502c600981bd0376000405840618052014c20a80130002032403080ff02f6001c43e40ff805203fc6ce833b1ba903fe00980b32ade3672030c013016601cc03c80750f5a4964a4480ff2ade05046d080611ad503fe25684af0956115c2668c9e80a703cc6d7402981fe345c0098107005204dc0c392488053004c00080c9020e010407980730052014c6d741378026000409b81c300ea02c209bc0b30baa1eb49a641318e6e1e4409840ff87923712079cccd01e6367409b878f0dea0c6cad440f381e602cc28d8df1002503ce00980430166146c18a8ddd05e655b493992430f1237841ac81f31b6501ee8498b4080c31eac07f40138026018403d8ddc80c301846f08cf100260dac69b8235297901ee1938ccc80c30184aa980b280c301846f08dd5002602cc1e78dc50baa4c9c6c140619baa004c0308d1701660f6c1e78dcd1b8a1754aa18daf02e23772030c01301e6004c03083e31b99018603d8de11bba05c46d780b300c23714678801306d614342ea82d7095e12ac57f83fb021e569439c8db307161d9c6418315098e1324527417199e2004c01c8319033101ee0308dc5002601ec079c3e91ba901eeaa880b280c30f5c009ccf10166004c18a8d9d0102146c0798d171bba0bac666807b00220c846e68daf15fe37141e98dd52a960dcc0308de081e702cc6ce851b3146004a03dcccd06523772030cdb300f634da009c0f319e202cc6ce8d1700c2004c6ea816d02e2613c6788dd502da05c405984b1095a12bc0d581b515b62b64216986e836b33c46ea816d016612b425786412c5a2b3c56f8db306da61bc6f09863233623820d5c16d0166146c25884af09562b4c56e889d15c20d8c1b68db31bc2152c869949a82e302cc28d84b1095a12bc255817105be06ac56e889d15c62b841a2801528b906ae6ea80b30a36513cab583d31b8905c625884ad09562b0456296851585004e009835906e60dfc6d98de1067a1e5c396835e802702cc28d8d1724e60bd4c278011002637341e68dc50baa13ec73895b71b6605c40d59871120106ae05984b1095612a4640867906ca3782030c16b19e2345c01a80b3096206ac6e68ccd06ba37541c298631a6e36bc6ee81b50f1e1e2c030872d0f8e5b0404b822a870b0d6411587c50f924a0c39683851bc20d7eae38d36845702cc25684ab091219341e9822a86bb02cc17a946906e6124c24e832b1202126425884ad095e12ac64a97db193d0bd60598ccd0a36618c69b8ddd1b5e0bcc3c7872d30624c94130d4db14fd06ae68b8cf1016612b425581ab1baa0f346e284fb2aa224046d98de12e6212749c58365190d06ae20a845f14d503ce67880b301e636749c8808106b20cac6668ddd1b9a0bd46ea8d37067605ac13087c50f924a0c39683850356378219dca89078e371217ac0b327220d64022851b2c920bb46f08db306761e5c39681ab1a6d03ce6d780b3095a12ac6ce939106b23774179878b0f121b843e38793067a36cc1b98dd501e605ac244814f8c9a17f2079c045095a12bc5449271024a37146b880f3029d098605984ad095612241e3864d045724046e241b585e606d466a40ff8b9e03fc1db41f38f260cea0dac4b1095e47a20a0c07900ee0bd2059cde9016636741f083ed1b9a050c68b40b39bd2050467881b500860e041738d371bba07cc0598d1683e712c41f28dcd065633346d79659269d02ce0a08cf1036a37a405989871b8902ce1ea83cb07b236746e68d1700860e040c980b2836b37546f4814119e20f741f58dcd1a2e360c0c888d2828305046f48de10456375469b81f307ba37341f38d9d077e37140da8daf065609820dac4b11bba06d4666422b9bd205046f083bf1b8a0ffc6e68d37046a0d746ce836b07da345c083822b1b661e1c6f68d7107f609bc6d7835f1a4508ae258822a86bb0efc6e284fb06ba36ca1ffc3ff07c236721ffc3bf1b8a13ec6d98d3706bb12c46ff87970e5a1bf41b283bf1b8a00dc11a96032aea0d7468b43bf87aa36741ff8db307a237541df83cb1b990efe1b983be87ff12c41158d36877f37741708ccd1a6e0c5419581ab0f1a36ba1aec16b151108ae6ff87970e5a142c11a942a836b59640d5c2352d8106660da8198828337a40d5814106ba3674288831519e21d9c6d983bf06f208aa1dfc3bf062a0f546e285110ece) (ReplayFast.packedGroup 6 0x11428c8a7701920cac0b2801506020bfc04284390b8a1b5a21cc067112a02140228519019210e427a86030a9a1524b5a889105aa30e438d882f1612235458144398b0e13fc2e1884f224105960b289f5087215e412981cf827204fc11441658872170c000806713ea17145da832b010a0f0c53b8165221e04844768895039e1ef45a58e3f0e19073e51d846b039e23ca21cc00100ce1464b2e98432eea433a1e1c00112ed0d1604a80970a7509a619c89430a75079655382d11571072e14490d30869064e00084aa830f181c31585e70d7a07ccb61411f807e385a08bc03d00765baa087c6c90d8632e2077cc3709e63dbc1178f9281db00d408b85ca8173047cae340a59d124a3490c40a3821e5d5a00cc04324e6006202ac265222a09a200cc143156e0154ab384e7003a010c05180a50786007c00c81e50169029600e816081472adcab384e7003a010c0c0818b0606072c35c8160803b0154a24801d0866128200ec043003a010ca24805524e64a14950929f09ca0004b688197032623c496e80a50e22028c9578a2d030e47e2051c991030e3f3202ac0010146010c02a801d8396007202ac4ab01462adc0cb804324e64a84b68960f014a125494295f722be1a4402a9178814702e402182bf2ace55b427284e7014612ac05a93e5280601cc35586910689028e0ae80ed01de028c35c96a71b46386a05cc0432fee02dc05c97972d6603b4077807512de32342ee86b886eb0c847ec43039406062c484407183ea01c215fc32b28160a8615f82a1241a0cac17042bf86560fec38a42a185420cac17082e509c60b9c006831107f64164c31832b28920b8427c839305ca138c173800d06220fec90784012df2003cc1f92451e6a0afc8f794cd073605845c1899317010afe11a8dff0f2e1cb44f096031fc50a8619582e105ca138c173800d06220fec8b8429b846239d211cc993095107b65fc8281192102168b78333066a606c0f68259010a111ca279078810b07b4470825901920a6c11c889f09961334b52956d0d421a7c36981b9037a162cb2e98430556239c04282df254a0a840888d1c853717ec3698679099508e60f6849b06fe46e20f6d5f5066a07b41bf940480bb162c02e867f093505962e185c500ce15e41c1837506fe0b7c28c80c9057e4f94156845509fe12c448c971b0d5208e41958303191a05948da829b13ae24ac3a342bf8b86171403385790a32032417182ad057d0b8e5b8884f174d0afe033838306ea0dfc18a855922ea1fdc8b590d71cc240c484b917122ee3c2c5f8843915e600c41718b57164218c415f44b180ce0dfc43544af9f1e3dac1188ff0895b073c90483cb243912ae02186ae8053190c014449980623a32244c65322e911be81c9293119511263078e6d07e60b9c1728d8508920044273973e88d320cc40c4465abb6575a231c50f046a1a5222cc7490455115e0a188a8888b077474b441d816e405c1568f0f0bfa3c5c1f08f0707ca60fc7d34039807200cc01f8e048823065c0ca8994867b520c19e863487bb198c33784b686732ac456b83dd159e0ce4569841f2ddd0ce656b8ab108221b240008a0d03ba0b043b887b315562b5c1ee8acf160e2afc210942d06720bbc1d583f288232ac456b83dd159e2aac20d83dd159e2b5c3648001141a0774160877110162b543b48abf08661ecc41d942c8813096cc2d43ffad024c64a8143dd95ae2ac43648001141a077416087750faa0f7456984252a210f76217981b15aa000450683dd0c822afc21385da87bb00045068ad50f621dd43d281eb085e04cc566967f0ff20bbc55f83311ad22a240a343cfa5f222621e4c6c92a6d0c8e1e4832506463a7a1e4d1cb065239da1e3c50f11ea194c81f43bf972e420420e842919090ede12e91448717194c3eb4385806260121b1d0a908810d761c68f9d21fd0d6e74786531d190c6687690e707b23e22112c35b09d1042618c8857003e089408442b59f7e3f0c1b68eae83f70e1433e86710cf6175c0fd955f04d2177c151801f056a17fc378851b00020d8c1b4838b06ba0eda15ac5d70bfe19f496492590a360ad21c5d62f1de10e1633d8001070a175cb7b83630cfa09a400f92c9175e0e2c2f8955f051a177c13590ff076f14ec58d8b3f02a62bea1c8c40116c50e2e1c8867d0ce21994268838b037a16c433881b50a9e10041d34391aabe0a3433e8415175e0d8c415904c8717168cc2c887e870b2ebc1b1867d07210d8e13585d7207209a21afc32f15fe0cd2135c5d704d60a8c1334225848e08921a2d67b1b7109ae2eb834504d6055cb2a81e3129e067424e95d886bb4e5c1c74355a31a35cc6f24345a90e536c27281e3271237d202bd26717c5002e330866d067a12dc14485172eda19ec005938b0002078c467805701d2092c1c180a7015e40ac2eb88c300ce29fc4648137882a442c70040578cc219b419e84b70512233c2d7867b0002078cc4986790a2e5db42a3800b2716068492b925129f654fc09b83450102610402b832b0fee2d2c8b9434583c6067c0ac8a70867b174428b85fe867755b4b2381a08637095c064859e81d308f4074887686330924bc542f58272214a009c013250d03de00980f685e7004c3ef427180261b9a115c013105107ce00987dc836b19c433284b6835710e45ee419983c6228c1384187aeee))) (q (ReplayFast.packedGroup 6 0x5ee0bd80970ad21af41ac864d055a02a44e7817f0bf2207c410880b0e0a1e6c072837105ae2fb43068621082a0c9419a8c1882ff193415680a9155905f63db870507ea06c40d380e682f70d64326800115ee2c8c2f780a9068a02dc15681238bfa3c5a055ce0d015503762569048815738447138e9c808f458484a83f11cbd00d601181e3033619fc7d495572a96117c2ac80a9000200d446792b50d0a152411e91b314ba09ec79f8f9f217500d601181e30336552c82280350b66011c9648f7b218e3fcc71240478046078c0cd954b008e19fc15380a9000203244ec849f06f2222c20a8e3080fb078ca93841880cf1c2c5e0402591be12cc11882351de5008e0908123015200040a18139004a008c22f95550312166c06e805500fa554c3f28067208a00e4055840b3042399c12c839702b316cc7f940ab9a024354400407d804a048406e80232aaa050c054807d1e2a0cd405540dd8242048c09c80230312166c0f188a3068605f2055cd0106a901f609081230272008c0c4859b0002096406488a52aaa00940a180a900fa60fcb9e849309ca2b4453a8199078645ca03ec121024604e401181890b36000412c80c902fe5554012814303c605ac348833302fa001c78a887d00fa02ac9ca849d0bfa02ec8bd40ab8a363c742e540238156009409c8121024602a40f1800111fa4cec928819f02b205740bd825300460b9c2fe80dd1e2a0ae40cc9339191e13949ca89fa804737042c58023049d05ee0f18025000202ac09c88fd033e05740ac814302f60cecc4080a9071105ee01281e3000202ac09c88fd0612067c0ae8143024202a44678f1501ba1a1c19e86d10b3a18ec207820b167903762fe8296815702ac06e858102c90376055802501521a4412986870bfa05f406e817b02ba3c5414bc0bb0f7a463a06ec02501561a44343825302fa048402a85fd15a2050c09181e30002032434e819f114a037405380070d1e0ccc14b84231f52462a0bec0250272050c090812303c6066443284f502b643c414e40ab919e05f409c81210246078c00080c90b360bd434e80ab0e16005c0ae838d14865a7cb208db885cf009409c812102461a2425c88cf28b20664465417d804a04e40908123000205942c1857b0016233c96281990b3636e2012c1210246078c00080c9032a06440be80250b360b9c003887d00fa118c1c681650b02233a231c0a9028606540c8800101920484091802502fa078c173800710fa01f41c481390c8e166c9c896470f0a139c878846304b21a44b5a44638766233a1c4c3891a92463419a980913d90b9e0ca8121024600942cd846302ca0b9c03e8001019222942584297a3aa363414b44b1919e3e743488c032d6a13d42ef835688c70004064802505ce01f443e8121024622942cd817d032a050c0f188cf08c616048d0446390c20eccb4d95b713410b9e0908123004a166c0be8191032a050c054846305460ccc9da8a6505ce0c5c6a489f088c7048c0c88195028605ac2fe81650666299417384b108c5172e05d8463a44647e483184631e7d16e62f98f3e8b6307840ef8a4a8ae71b442b945ab81f22c7200ec3810039118e1b284628b4b0dac35645a38a1e1862019c0331265153e000888682171a7c08545018d52153a1dcc61107710d360078500806b0d3401a410f8d9a043a1c2c03f0709167e28d86268b0f06e448e41b3838a06ca1f8c04d07e1044e089858a8aa7206c870442d885a2a522a8c6cf12b9042e355810a8a9f1a8437c430789a60c1a012c13f004906ce0dc81b285fb1cfc17e40538ba2014a2a5c00b10c115265c48a29278e2e8a2a3cfff145514c62988268813b0d14512809d142114c61a2809d142510ee6ef9814834b0694a3081af08761f3a296d39d2a2514a60cb85de8a23163433f867b136a274c0b0423f834208fa1bac3751f8d143603b97aa8a17382c71982351cd1140600f8077119513fe5d882530b6625a45c9809716d2030c1e4882e89f345e4a4c903089e7144c287922289d3504cb988bce89c35e745c944cd8ac63152265d64900290b0616093dd021d131e0ec81dd140d12ce7a8822f220d004e30b801289630c5c7d4444f92d648ec7e183e5239d00e601c8d131c6a00b4764437d8baa27121a3c681055903fe28d85d7063500d66e78ec9006a3d8206ac8ad2bde41c430480ff06fa12c42e280b31a82095c05b80d5068e5334b7c8b2e868f0df42588257016e171405995d9068e03542e19581115a12cc144844f292512ce35488812d4d12c61be858b20e245fc4568001016e062c2708a4289530004b33446b830e1f6a21bc4372aed0b6e19380330a1a1ccc93787810fc60b6c2b38d3288ab2c9412b8a16888f02bc02344398b021e121e1cf1511b90e862eb81fb0c010e5619487e686030ca44624217a9de233a0b2c165002a0ab40a1821682cb05942e285c3028604fc00a89eb112a0c040be8025054e16a44ad89d907420e52180c143002a085e4f58895223105960a191b9002a162c6d585fb06b2085c17f81650a32180cbe892c282cb161c2a5965d1b560004064816517522e9457c8a2917461fdc0ef80870082235c359888317390596b2e85fb308636ac8af8965038a059217fc9eb2319085e09f8001055a048c090821700490596b2e8dab17d5005600a81430665005600080670786) (q (ReplayFast.packedGroup 6 0x2cc8ff8001016e45a4a90827302465c92059c1650b02502c00080b70aee15f436885b30192405c2e181cf12a202cc6a290d31a92414a0b2c5c502ca170c4eb4165827216cc156816510c645dc8bd8e61212e14147f9416582720ab4129910b05d205942bc837f04ea051409e8229047d09d6478927482cb502c885413982860bfc0b285810afa4b2c0a1813f0002008c09c8a8f0002160480b86d1303616cc0e7867f01660e220e7c0391c163b1c7898f071dba14547f94165828604fc000802302722a3c2d981652c920ab420e80390af2094c2e285c3039e275c822917b2036102cc108ff3072d09a647684fd11510976abf81b68417001c1cf831283b302a405b41d380464d620d2c47f0349071e2cb86cb298d06b657b882f16065b8c57c41a7804661aa0b9ce471fc905c6911843d046a2f2a097c30b061a13bc996412d88620f02093c10500460492056c12f169a02b429d80a916b2105c1dd40ad82e205ac0968b43015a0004511812716c22c9481996be824f1b4c9d6812f025a05ac0008a23024e02dc5a18173169a2d4c1d68b351e6a0264832417383d605ac00080b71446049c5a184cf091a10cc59a80d52e3904b60968b61289e05c60b88b58825b04b40b98b58825b04bc5a6812d164a5afc3b887750f661dac9d18b5309165a144358b4716be5b9459a412d825e2d340968b108307121c45f412f83062d645af8b250002288c054853b03ae06245b084852d7e17b43b884bf0ea62d4c0978b05055a046c2048276831310bcbf8417188f205c20c1cb2516be05ee21296ee82e750cc5924171a7562c92097c53b16c22c9436181d9162e05cc5824127868a024c5a1412384d214c42a3411da0c23b34807905d20c65ac439a882c8233075c04a84cc81ab613ca05863c814f01dc14a4055800204fc09c8a8e804b02a4591802500aa084c0548c4703c6008c5f6860d010e00040538b9301aa537460393392a9a0974b988253187a3114be094130aba4bc43b185b510163e84b91861e81ab2e4c03b81b32592279c135819d093a02d40218170814f02a462480550426078c0118bed188e00940438119172618cc053880910060352053cc47189217b45f686330bfa20247ee873d014d046620a952726dd029e5c98237047609b42b49145184e124c2ef40558152311c0118bed0c1a009402a940d082a2e4c053948718925bd4404880301aa583c29489d881ab312461e89a30c5e4cda053c0a9164602a40118055188e078c5f68b93180e06b4624940d082a071405e860d004a00040538c350862306406a819d0217219c88540d5835a312412e8087148e035431b92d10eaa50bc3b240d5987a25d4b9883fb0956035480540a7980e2e4c09684e10eb61d5c3db876107ea53141d5897480ab00040548a47014e309c623810b290e056c43c8c49025e05ec02a8298821702a40f18b93014e2fb46238025180e06b412e8c490216043403c88512e62049c61e96ab2a164b42085c0a903c62fb45c98c0704ba2f040858c19004a010c16e410d800202d2053c0a903c6008c5f68c47004a000406480a7015e40ac5918925165e019c6038b93035a097462488ab001622a2085c0a903c6008c5f68025000203244e18c350216029c057902b119224940e9841509c205743ad8d051879042e0548023138630d46238c270216060c0548b23184e311c01281e300022e4c5f6860d12ee17cc0869487189215a4162410d97262fb460384e1178209743ab914b21961d441188274821702a45918025000204f44bb8b2f09f1028e00c832e804b02a4051802303c62e4c0128c490bea04340cd815b180e17f40858b92821b00942fe80a91726009462485f500463f74086914504da311c591811d02320004523897f130605e476b9005009a022c09189630db9043605180a91726009462485f500462fb462381ad180e2c8c22f8001148e4b2414689b9021a09642d981891ef63b544ca8e25045e025c0198318831302a45c98c490bea048e0548b2301460624613837f029104361298f49188a30c42cb83fe804b02a45c980a30002291c0118b23004a19f424e84950cfe309c01580970822044408684dd04f9009605182a301522e4c01181e303365d540ab81231ce219c433d81fb148a154405480a30546301c591802317da0094077825d07a63bfc811822f2191048e0f18023033602a405182a3180e2e4c62385f302172fb414783b6814702a45c980230152042c0d0849d184e000452380a3012e2c8a085c02303c63e0c0548c071892311c0d68bec8147008c4a7815d0342078c05480a302161274015410b815231242fa812281470574a7e80a3189217d47868e711e2d028e0ae94fd2346068424e8c271e1a028c22885e11ce2042c42e84f509ce184408682890b1106260548b230002291c04b8b9306b206240119755038e02a461285f300563ae47a98f211ce260d20c4c0a916462e4c0008a47012e4c942dc418381522c8c0008a47012e2e4c0118359082a06240c1819f02f6312433e84950be6134c0158f26833f008c4a641838312105405483590306153c493936e831310540548001148e0d640bf817b031231220ccc02314d5062620a817f004629ac1518c07082a00045c981810a9e249c61a8bed08425e8c60c87570ec2531461e973109560cd20bfc0231281) (ReplayFast.packedGroup 6 0x156408988d9026f0b8c0b04113847a093c2c881131476297409b816107d60444b388050826f3d947bc8f8b229a3aca089c0ad0ffa507c92d4085801606dc00085190b165974bba85fb09960dfc1c1823f04b2093c4d482ac8093008c5444039a166484cab98e868017002c024954b01020ba428b80010bf619ec3368259039e1fdc12481c28017002c02496632215002e02480010072141c00583590bf608a433d8863026d002e2c5800b016d00e601c8001009217ec005867b1e16404c28381368093044c0008259047a01240288085040e3d9410783ed2079083e44f83eb20b9081e04280150002096411e804900a2400482f8e392ae649bc3f182971c0227aca9040858002096411e804900a2044c04282071c4637f474483e713d639ba103c001010a096411e804900a2044c10383eb1d11081e44f83ed1cdd02160008259047a01240288513022600c4103872324de02141078fd907d6486444f83ed0261083e0008259047a021485b804d022608a479d820f21fa08be4ab85a90d390216024800104b208f402885130062081c39587810e4649bc0899573045e16a40428f791bfa42d44f582290262326c76f408587ca0214859422f8092000412c823d00a2144c01882070e4649bc00a800104b208f4ab992b5210609d411781ac84eb55cc2ac8edf133e0ba4193813080a342ec83192210e623a3a024c0010226096414482c5256a08f414e82dd04e609d47228e231c9208a40828e0f08a6083c02480511cf60c3c47c897a85bb42ec9108e8f22020134ab9820f0e663cfc3c082dc858b0a341628dc1003e20f216ec2e913d246cc1ac944084eb0a74144800104b2044c2ac827304ea42dc7bc8229020a3b7c41e82c5256a420c11786850652050c8594275853a0a240008259047a044c02682dd2ae609d493787e3052d0b7611e827b0452041479d883d041e0b1487e4275809a0a74139800104b208f4291957324de1f8c2f9933504ea46ac4f58fd484eb09d40a18f4d05d23ee213ac00104b208f4089820f028609d2162c24912a258ca13acf8b12ae09d214ec00104b208f408990632002417c71c957324de1f8c14e85f311890a76a908519113e5cf414cd05d07d63d92097c3fb025d0a5e30d83008513000412c823d022659c41148dfd13d609dc49180391d320a2414c826f05ba0a5a14cd0bb24423e7c4ee4297a282423489f814119350a2683183e720b907de0f881f7204109de79f895f1d99044e08982e90a3200542ac82770fee36a41bf828922e6050c47881a105a620bc7008aa5232e2a5a144c41503325cf447882d3105e2a6c2148aa284fb416c71c8f6520c6417c1ca9000826346bc85095731cdd044e00a8001022615640988087045223c4885899e8453008c02a4131802a0004089904504b200e4114858b04fa1fdc88582490aea04dc6a484c110e6129cbe8813111e109f6056827d22162cb458c853d143109f650d8b2b16361fe459d4229a08a0d641144277835a23c40a18d0122e508a601c910b026f398484b899b22b1044e0008259256a0e9400a811304522ba41ac8137231a4b0a114c001256a044c00a8229036609d62d4886e84534634964832d094d044e2d497d103661a74478408592ae21ba00ac0010226513c2fd808504521464089944f2cba4ad4089822906fe513c28c8dab002a0bac008800d30860c3c0b0952d268d005628c80152e7908a6089944f0451099e0a195e2845306dc089835901520ab48858fa922ca1ba47358d61213d044e11485170b16099c38c80010a324e2c36984e703d65134bee842f0286044c1de827508ae23645b54275816e048c4ca42678b1619fca5642298002162c9c5826704ea06dc1144275a8160216219808484cf162c35d95c10da619fc90284d1037a2faa114c0b72216405c78541d5a43202940ea4223ad8e42d20ead5b923ad073e0d089b6839706dcb2385810029070e42685fe82cb14649c740a381460cca099c133034d056e01189c282730d6c74440b383d610bca9340679eca3f1c7ec88db1c45014e7309177065245ca01ac067039602cc05481390b8a170c0ad81c3086a056c0e585c30166078c0e7848304a61c5c2e2806700a602a40b581390002088ca05885b02ca39b413388ed03aa576401a41cf827202cc0e580670b8a170c0ad81c300a602a40f1816b00020afc2808289086a088cad3816504ce23b414895d91f05070e0f1940d034e61b4bc683a7139a0e7452784e31a8221cc2c6935482b7170c2e28053016602a40f1813902b6154c0d3986d2ce25a8c05091d51c01056e05980a90396170c2e2825300ce014c0f1816b0272000409e886f2f525cac48488ed2346274433f954b02c9019e0e58053016602a40f1813903860714995815b02ba22d403384152f1a094cb388e31087e20bc0d696e309fd072e09c80b303c616040e78053015205ac00080c902ca072c49780672056063a0e5c1e30b02073c223857f0af202a400080c9054e0a44147828d045240ac0e581a6845315fc2bc80a903c60004064819b06f2072c44541cf85d20dfc51e4165908a41140b282dd2a4259c42d541658b6600047d4914502ca20bc5c48a2916ee2ea42228ba282cb045c8228f9b02f209b47f98f5a80a702cc0058053299d02ce0b2857d0166068c3308288816705942c0940b0272))))) (q (q (q (ReplayFast.packedGroup 6 0xc4194829712161fa48a1872d2b8e3bf20b2c1651c1d079e082828d04c907460c381cf0c36074402483cb1d09073e00581870226011483181cf03c3065474741cf829228b40c881cb80024a4a0c3c113244201240c341b7808a1c020cec00114d9061e1e5920a8263140c8304113882a020428d80450002008c09f80c9066604945ec801f020617f425285ff10f619c4105884c81bb001406e8143242642cc82d921701020c54005921504523cdc743823507e10376002814301be07dc024800b0bca484c859913d20b6481c90a88f30a0a148c2e682cd01ba3a1cac98b550e460c543ed82e10a820dcc8f840dd8bca037206fc045024d0346287820880d703e42e689350db1004e87e91010c3643e2002c00b236240f40028f1b2b8e1c8c937806b0026233a002c00521ca40f4068915913ce447c13682291f7103468d7903d1cde60c4391926f0226456409880d10cfa5772068c00521ca40f48d78e6f30621c8c93781130aae4564098819709ea13942768f192366034406f84a91f71037e8d982ad07ca46ac27a834913260f644ce91a881a3065c00290e500ee3c648d781f9207a5b84687979701be03447dc901107ca46648d583130486100411c4131800a439481e91af1cde60c4391926f0226155c8ac8077001646b41c38d0f1f7204c41f591b2826300148728077207a46bc73798310e4649bc089855722b2002c1c38d0f1f7246b42aa8f192bba0f4c1ef81b5235246ac1fe837c8227001487280132a4504465a7877110161e8a035c00b235e0014872903d0b66095c5688e6f02220a0c1298f9d00d63c642b9952322b20a34b33911f1f7209b4c1887230e96098caee91b2822316cc00290e526721de4035c00b2362467c2a0903d1e364bac6be4013847a04c2002c005001646c2002c0051cdd002622c8244800b001400482291e35002681e8031002608c42878df8800b39bc7dc80130a8640f4118850f1b3246bcb6087230e561c9c392927f0de61fbc36f821d04320014004823d15de428412085231b4a01042d988ce808315b40c38534802701ac0098f1b0222010409341119f7204448d9806b05060f6497091a8822301ac141955e80d70a0c81e911f22b201ac7dc826d022240f401d82310a1e082439387ef054e0a94326938b0cfa212458184752359044681e911f00d63ee401d82310a1e09b410487270fde004c78d9159050646cc1f591ad032e0aac326884906b22ada035c0131e3645640c882830549004e0099159236640f411881111f7201ac81e82310ab2571c39586fb264a044a0cac32907e1044e81e8037010e46b441592a2822346bc81e8e6f214220dc1f84013850604447dc80132986447a009c1111f7240f401b82830a8608c4287826f050a1734104880d22b21c9c3f7882d235a065481e850f04121ca43f98d9902860aa48d5864d135e044c2fb85990d8a004a088d03d0a1e08c42a1803700d606743e587270fde20b48d687232506021c2ac81b7223e1e1c088919f25d610da0dbd03d0f961c8c13988b1041a42820cec3d92351059600581639c7208d474640cb8196336c13f8b2327ba38a4065412f865604ba03ac32117d101ce49b91d280533ca48ed836523a10086010807700ea01cc01440b5808602d20abc03104021efa09dc60d026f2054af495de822f07740f08a208227143c66f40e9822e3d82069ce1f04da3942042cb2f125a1a2203fd67d200621ba02ec0af01b616bc17e928b02ae0dec0ce40358d8211ec9d240158d1a1a5c2df400b801600540db8034802b002c02e80d30996021428c82530b86171412b80c9112a00542a685a929c6089cae8816500fe535c171886f04a9005606988950016095c00a9299010a45ec3fb80ba81a702140058257002a4a642bb80d3001e630c3fb800b04ae00542bb80d300221604b2385190192171402e85c310e20214583826916962582069c5190872002a042c00b04ae021428c85c30b8a032406985810aee1e14008851081a70054156408580ba002c6fe81ca80bb00d40054015801600d428c800b0b86171412b80c9002a4e2c2c085770a9621c49ca825d001e0044c6189d3290e498c42b8162802b0054005837f1a8214642e285c3127a569c53b805d066610b430a405d802a002c1bf8d410a32095c064813b0b8a170c49e8a770656079c12e95f9002210144e940158016095c4bb84cb03425a844d486228017002c0db80010a320054ae0858900ba227c12c80d30cba247c042964713510216000800b036e146400a95c10b12017412c865d038a021483c895110aa20f4008825c80bb005400581b7000203a44bb805c81d34e4424d405d8002002c0db8519002a57043fb805d039d0056042800b036e238428c801506fe0e0c07481130826073c16987f722ea0d2c09b826111e104de55184611541044e00581b7026e16a40118112826f03a400581b7070600043fb8259047a40c4730909722ee00c4090c04d0e9d044e09f8bd881d3002c0db82df010a000428c867b0cd209640898049026e048435880e9024e178a090c0850cea002c0db82df049e232c4ad81c50242215209bc22f0227000400581b711c20dfc0428669040e096433a867b0af614640648113049204da103d3e528060a92089c00b036e00044708259010a19d433d857b07060dfc28c80c9002a) (ReplayFast.packedGroup 6 0x3b42c381130fd615ac32681492512229c21a95dd07f6491a0a4c22d025e4794201845d1236061426484a282270afc1ac9283067e0e4c09789f320024164146804d13324082076c06b01ee415401e8063059638e4070832920b6002c54380e3000a0afc1ac903100923d9401681310b6643fc80792ad0f520e8c0fa87eb00b203b207bc03d01c22a1c07180051c720ca482d82bf06b240c40248f6500c600b4129806b001604c42d983731f3a238c87f8465201d038e01e8e3900c6002c2d9987b01ed038601e8063001638e40168148807b00f41148f64807b38e408a80e30226001401e80e10016052609885b31fe64002089c3812ade006413e40f780664002071d05d01c60fa400240e3a0ba038c005851b01ee175418d986681ef41741e9905881c70384035800b0262095c2d9906301ee001425580e320a903de1f3906281c7194c2a083610ad61fb436f8d3320010386005869104ae0c545438e392a420c9c19484ab00a6416c7b2886720ba0f4c82c83fb1be2139c4e2406b801641840a4829d000a142400585b31d1a00c408983152e16014c15f8fdb02b2018c035924121721c8c39587250a46013493786fb0dbe084429a980b01c6038407b816d04da09cc8a18baf244505b61ac828302da486c1da821c82b3002c14e8113062a014c7ed81491d1a142414a90b88227002c14e8e8d0a12095c15090b902b2044c7ed42a18062142400585b324821c9436f8d332171044e02481128293002c90a8e8d001600c428485b3029242e214ec50900160a741938e8c853b002c85c816304523a340ac8fda852b002c0ac83152e160c9c002801d11d2486c91183d1241a04bc1fd928908690566017815880d7002c2d9806304a60374016823500be3b0c0988149242a01ac1ae82a12e163fca0a4c3291fe501ae0058ec30262037403182531d62017c026852321fe3e7411a91f705960b5c0248fdb005a07c4992814904e623d4391806b07b2450c964920c850f0afc85941cf8b66058c002818d01720a1c14a418d80c6571c39286df0e4e1fbc39186db0a1e00dc0e785710ada3a2c1ac89cb031a136c2a1804f05ee24a487e429580c6571c39286df0a1e16cc7ec82899a663de2143c0632b8e1c9436f850f02c600142d98115050e0a2429b8d331af6136c6be835906da0d9415f90b5215e42cc27d83cd21610a267458b55216d0a1e139826d02c6018cae387250dbe143c00285b3050e34cc85d8baf21190a1e1278baf24410a168b391770f8639820b1c2d704a616cc031816306d635f440b85410a8644e47ce972882c7002c90f8e8d064e058c1f890b882c7094c00585b300c643fc7618163046a3e7485c92e900650a0eb62828682631424098404180821f6a122c5410a8609148fa405f80be400213bd4bd201d03c690a823520b5018e005806304ee004416b97251c1e3b3428a90ff1f3a4bac0788d5684ef004416b97251c1e3b3428a87e11dbd018e11e80111d9a145416b8e0f00163cf479d97251dbe1f8416d95728023018c75982771e7e00441f28f3684ef3c2c78d851b00c63acc0088f37079a0f7c79a8f390cfa55aa031c0491e1500460a18ecd1e363acc0318e0f1e76146ca6d8efd04da0044078c04d1dbd018e7668f1b1e7609dc03180df1e99018e79d8f3f01e2018c78d42779e7e03c478d827700c7018c75980530656383c03a8f2881e30c540298eb311ea1c8c78d851307b23cd40f883eb1e7213ecaa58f2d1e7a0b2c2a080f107f63b7c1e0852328d63bf2031cf3f07b23cd4031800b1e79018e78d92330f821c8c28481f107d63ce427d8f2d0596150476f8523106a17a43ed40119e3648cc3e087270fde1cac37980630a36536c77e800b1e7a1424919831501e22e1c172801106b22bfc79a83d30b9e3ce41b993251e5a3ac4956852f12f109d6417960d04fe38a47778b9284d30254a4e426580164a22131c0c10db90986011975484bb075c0ee8aae84b3270473d831d1d15095618a969300a60dd4711424f973e3f62122cf9d21f9090e16b8052847f4a4475f422f845e39e470f83e51ce508e68b483ed23fd08be26989b2843f0d64194821f057e00a4113c4fb07e5087e1ac987909f60b84903421d86e647da10cd20d07a2486a107c5ed29f1083606e83271d85082e8e484c28413087c14a4207af7a313a100d0771da20dac82141f989c60b920fbc81908d220920f9c563087507460248053001640c40e880010225074618a8e6122f245dc28187e1212d073e281872f0fad02e605c8049001645e40a78187891245ea05cc049000a02e4b249178817300140248053028645dcb248045022a140c7308187039e179428d939105da0d647588f0b206245acae386950a8201b43918d7d01724a0c35f80e308e20d020e7d17322ee39840c3883b0a06592422f83151d6235fc92e8f0b206245ec01695c70882589432786511c261cac392804b01c6147428f87b90dbe07cc17984d50f9a1ecc98a83f90855061e1c088f682a3150429082c90a061f6c02782c925061b6415981510681014e00280490286014a089c00b09f2074c75840538102011417584e71cc240c492e909722ee014c0188e5d0c065f4206ec1631c1d012600280dd030e044c85d8049079642c20c3c049039e061c1e59058830f061c0e7800b03a208a487f81e702ca)) (q (ReplayFast.packedGroup 6 0x31f424e8938807b000452b80a918ea077c42c8c7a806f05ac0008a5712222e940b5811b1f4e2cd402a8e0b1d8e07fc0fe8edd1fe645da01ad4dd054609ac3444033a81e09da016c55b08d500a65198e8c80430ca48bb4013a0523c1411a915080133aec11a8ff48007000c0058009002635e478c886104523f64010800500520fb4910402980ee5774c6140218006004c004800b243e417c8bb82291fb235e478c886104ae16cc53684ab243210348fa8541078e488428d956b07a6482a009c0090006002c761400984a6002c001921f20be143c6ec85b300423a2c85b8031009a56ec39187270fde00248fa8f9d21fa150c2d1802900264eac45d845515e201bc0ef80c328be535401a87cd0b4a51b413880b901ea3f62014c00b0006487c12b836d06ce3cec25580048027004c32680218006002c2d98253243e417c7458031048a1f5a009c003001616cc129921f20be48642878e8b006256ec39387ef001247d47ce90fd0a86168c3eb83590016000c90f905f1d1642dcadd872b0de6095c3df80212512004a010cb23022e2d6c58780cf0bde04ea009c31500161a4436a981b085e171cbd984488013002c001921f0b660cdc20692ac8007094c016806b001616cc01e800302c643fc002800900a602e418a818c801300b40018163001600f487f800500d616cc00983590012388c3e18fc7057e00cc7ea40098006018c035801306da0d642d9800b026200f487f802d02c6595c39387ef13de1c9436f872324fe001401b80210fae00fc98d96b1056218c40148e831d1213ec74282cd01f651b406382e1062a34cc29b84d50a3a147c35e8008805301ac0018063005a058c0058131007a43fcb2b872324fe004c01f931b05625ac401083590e4a1b7c39387ef000a07c42d987c300920ca401482bf050e61e47e88523048213ec02082cd240d00a618a800300c601ac1b68359005a058c0058131007a43fcb2b87250dbe00142d98029044e0752024c02d0006002c01e90ff039e01aa01fc359005a000c0b18005001600f487f806b0b6639243e190ef057e43e4019c329039d0086001806300d60db40168163001604c401e90ff2cae1c9436f80050b66136c2a185371c9243ec18a87c3043d004e016800300c6058c0058131007a43fcb2b87250dbe1c9c3f7800500d616cc6be92ab0ae201a426d8e490c9a14dc3e1832921de43e415f837321f6194c2fe91008007004c0018005005a0084af88257009216cc03587270fde15bc01e803306ce00fc1ac95d9016e150c0a787d6816f001487990fb315a0f5c87b4033abe21c9c3f78032809300840018005007a00b403585b32be21c9c3f7804900660014005825706b20d9c11294251fad01260108003000a16cc01695f10e4a1b7c01e800b0262095c02483591f9247fc1444049800a00b4af887270fde01ac2d98033a97a168cb94402184ae002c035802d007a000c01080b706b208c400285b31c9200cc841402189f200140c8819713220fa442f4003802600f4016806b00160b5cab7800309f208c442f80491f16167c1e990f68007095c0058691008612ac009956f003a146c01685b300061b5494b93df286e171c00c88e906565eac0dd85a101fe513c0108284803b03244b794032c71000e16b80132ade095c2558043005a01ac00581310b66000c32680b910c6081439387ef003901a695685a321e5007693987bd06b24ab48f94003aade095c255802d00d616cc00e859f000500760218914800715c43f8872d24825b040018e831d1206ac742401381c200f4009801d00d2034600285451a7501a600e886300160ecc016806b02621a4412b85b3008612ac06882310a8608143eb87230e4a061c09c927f0dbe5bcc4a58d330a6e135422d83590a3a02d400c806904a24a5c10d80f325ee1d12068cf8b220243ec879854106c20f1a00ec1d1005a00fc03582570b6600741188543297a1f5c1ac8fa3030d007688090fb06ce194c27b401381c200f4016806b04ae16cc00e88fb1f920d641c080052d761df43bf86df0fde168c00984d4803b00f40058257003a13e44c88a2d14da0fb4002401d81c200b412b801d14da5b844dd8004803b03846ad806b005a218c47880d10e4a1b7c2d9801d24ba1352070c03d04ae0c5407084ab10ce0c5416b805310c600b403585b301c603dc0aa91f9243a3a3c44d8361129503de13983eb21f63a2414d832906b2006490840e390c600b4035800b0b663f744c88fcd1fae15041c540e1805a03848b48273045247fa070c02d000a00fc03582570b6645a4b9483e70536346c88583592dc100f601e800b15a2548c35295dd007a548c12b81d301c2139407180ed84720012071c3151be1038601e800b00ee553456895230d4a139429f8f9d04ae074c070802d00d6095c2d9886330063b4c39590af1ef239143c08737000a02d41c08359216a0f1c1e990bb2ad642c2070d5dd2e8e23c201ec02d00d6018c11a81cf1f3a00f2036c25923a900f60168163062a16cc005813100d6018c11a96570e4e1fbc4f780050d223a0c03687c323a200f48b5406d943a47c201ec587046a002c12b85b3057e0d641c68d7d0ae214fc32688a7029100b6035800b02621a4412b85b3007a018c1298e39005a40c407180050092038418a8a870652416c15f835901ee41541c6806d0a82) (q (ReplayFast.packedGroup 6 0x42015c085005601740bf81478046078c0a3821b006901760428b9302da117c02e8003092a2e545c8882f272610943e881330f6606c45ba405d8056065c22f808700fa2e2401181e3010a2e4c118800b02da2e64a2f87cf0fa61e643818af728c6544c5b28b8d000601745ca80fd17160dc410582d70bca113a015c085172608c40cf819908be00ac5cc86c128be1f3c40181bb08be17e432c862f1722124c5c5856915ed06ee0cf8199005632c45cc402b804605b40dd8af7093a19f45c5809700560c1c78f8f2707ca3aba042cb9300fa2e24118816d082a10c44178b8f0d8e182c26287d10f9a1f4c40587bb0e0604f4b6994ff1732179404281bb03a611845c84085810e3e5404241d38046078c0dd97c705463e0a0ddc49504c106c60d48b8e835b05ac1778a9904622e4c0b68af7012606c45c682fb171e06b441741b18a5a59fa0d6c41f0c160fdc0d880568343025455b80628337024c0e9418f83d24f3a0c2c003119d05a60eb8268810b002c042404183ba0102087c0231a21041e00581068217008c4a740eb80164b8a000c00b000101be18a806e81670e4425b40a5804602ca050c23104fd01f6029807d000602a4011986d062a0284052407d80a60c540f1802300fa4634995986d00da07e44e6407d80a60c5400180a90046233c0d3986d043610640c78199264a0a7c47289db0b5e5ecc036405380fa042c0298003027a02a408780eb0016078c0118413093a0e3415188cf1352098499c888d03765a7c12240eb882a002c0758005041a2b92087c00b06b203ac8f08005064e4b6a075c315309e0afc0b4407d862a014c00580eb00fa0d6408740eb862a03ac885410f80a604f418a8b2f00fa0a8c029810b062a000c326800b004602bc46781bb10c6035c123859b021e0c344a48d2b09d5043e18a8e6d04aa5c2c543819311d209cc0aa889b1875042e001841501520292075c86711d21a22052c82f2c1a09d4be08e29057a08c2029c3150006042c08785fd014a02a436b813d082a002c01180eb06ee014c467823d074a0614417820100a2194cc3a960c830b0c544789671165e342c06b897b02d309540b48273150d03ae01181e30216066c0d083150bfa105400180a900160a3cb38882f040258342999219243e194c91040a58152006415f816904c22a1c12a80a504e603aa087c4150006008c2fe810e82bf47fc1428004821f0c548b491ff2a4209cc41785ed0401042e0548315000604f420a810f0216057c0c2800b119e091c87f8a8b0359057e011810b2346078c7c18bc10bfa117c00180a9115220bc767853322ed042e18a81970215043e20a800308be043c32f935b097a1f443e7880b1006057c6258c4f0bf24cc4103862f092631020afc15f16622fba087c0a9004a043c22f82bd0ee21dbc405880304462f5c65a97451965088e3b7880308be38a40a48cb70f5e17e42b18cad0926322a008c011289200120f2c00522d244bc1ea899683b72b1404980fa8163076c0eb80b080af015c3cf41d3829a119c94d40e983a62a9c07481e484032ea45ef81870bb62e6207ad36917c5027604e8339168a024c07a41d9854e3e9a029c04300a62e1c90e405385ae014c7eb8e890006417490c88f50e4649bc11188ce823f4bacad2882a811b2fcc08f8201011a0dac13682b4823f3c0c75c826d1da103a60ee80c8816b047c1c280e8814710048c6403580162adc01181970cb6000c03e80350002028c0dd80b50cca19c444989c3062502d60018ab70016065c01a807d119e59e41a680b503b20cd201ac5fd006a076600c8ab7032e008c0684161965e16b449d8312806b01f419a807d0006233c0e7865b156e065c011818b008602d445c83030b360d3435580a31c5e101c01a816080fb51240ec8ab700460a0c20a807c8507000c55b800b032e076414380370046336c4f6856705050a1e0028ab7032e008c8ff828587d2346a141c0051fb60fa490d403592620a9a000c00100690076000801c816b000405a41d98002076213bc0010b6109c600084c6813b000404e426b800214320f2c00103c9048e000812284cf0004237425d800209aa12cc001180101ee000807a816702cc459425780021a12128c0010e9909160008db88483000495a4239800228e2118c00114bd08b6059896e844f00044a3421f800240e210ec0011289086e059902a842b000459e4211816617020ffc0011e6107d6000963883df00040f741d5800208520e9c00105a1073e00095d88377000452141ab80025bca0c6c0b30b1d061e0008a3482db00045134163800228ba0acc0011425054e0008a24829f000450a4149800229f209dc001147d04e60008a5a822f000450c41138002294a07fc001149903ee0008a5481ef000453d40f580022982079c0011461038e0008a5881c3000450340cf80022822064c001141d031e0008a0a817b000454040b98002291a05bc001149502ce00080c880df112439c83f280d7177c16a40698aca01560018036809302f40d895cc8083077c12e80a9183100f60a1981a806f00dc63a8c7b084a212a01bc037007a00fe05482ac807b4e2c5638ba51836054c637848d04ce00f49028a56807b31ec60d8ba51b1202cc6334037806e2b1c01e8415183602a4333403d806e2b1c0548c750046078c60d82c327c21dd462b87d5007a) (ReplayFast.packedGroup 6 0x660168e61005a00640a1801d11d20c5402180612ada2ebc53f803b30061cac37992bd22cd00ee03a921e805b007402181ab0a3617f40c286710386092c437401982863d9400e851b20620e8481080f92ada417c0988e3900320ddc82a804300c223a42fe8671037e068c2e480a7200201c4807401d85ae074400e8fdd2ada488c85d9063007645ec0c28e8f047a0134910874f00a205544f39670803b08a400c83770702010cab6802d0162217c7eb81cb00ee0614123917507b2195c0ea8b2f241200740c6885c816300b400c83770702010cab683eb1322072c03b8185048e3e9c32b81d5165e00740c6885d24c101d603a91da805b00641c0829900320ddc1ac83812ada10540f884f3016202fc05996891ba247cc7eb921904060b2c2a0803b0e4655f461d85b501b2475c41c85210059036609783a5030902ce32983eb01663f3205fcfdb07d6486a058c019070255b410c801907020ddc1ac92370ca602c4059c541143e30ea058c3d123dd01a60348082813b4aec0b14003800620ba041c0a316e631fc60f813900aa1ec43b7873d0ee21d64366808318f202a456589ad13562fdc3068ba900ba2ce40948093313631847a48213046e07f4a9b809d04c5028e11e8184813b022c05f9536810731fc212813918fe44a43ec87770586307a03fce2d000a01fca5e82f91c7101fe00294bd1aae38e203dca492171007e03d9459094a0dec1b9849106b201fc33e86790162007c04183dd01660c44200809d01463ac468040b38cde198c03d849128b202c400f80b306f60dcc1ac807f0cfa19e406c84350832463405140b386ae005c4bd4083873658c4b4e401f830a19f4337807b092202c41b9849d06f601fc3318679066a020c78a801e8107020c78880b2803f1054a2c8961003e16bc059c84d0165007e1ab844d003e241cb1f8a7e816301ec1b98e6d06f612441ac807f0cfa19e422f832f016210540878f1516664d6c58c40b1865e39b40518d01083204d44c640a39312379203dc66f0cfa042c0758ab700f50276051817480f7042ca2c866f0cfa03ac03f86630cf2117c2f2812306a609541ee884d0c0a068c28d82571d62018c12c80ad0a76027403d853301624b3a12cc063058e0bec5b142579cda018c19782c684ab16140c242018672046c5cd4123803e349c483963f00c629fc091410ba8b219f4b3e92dd00fe042c250400380060802056c0030159094e00182c0849b000c12c42458006095a120c003048908c60018240839b000c0e6422d80062a4a115c0030dad088e0018aa48437000c5be421780062efa106c003194507e60018caa83a7000c5fe40f7800603da079c00301e507060018aba837b000c5e441bb8006312a0d8c00317ad02f600180bc82ff000c5ef417d800632ca0b6c00315d5052e0018bb2822b000c5e8407f8cde123424b811528b201fa08ad281037a000c26e824120f60912087c24d2c8103fe1358f5e81fb142c194898881cb024c07340c39db609b4753405d855a398202dc6ab2cf208b416a403d86ca070201bc1432fe200fcc1f8037021e002c6794037807a323c01e8037028660fc2fe888e807b050cbf84037807a050c08a8037015207ac061805b00b9030e19c802527c61dc43a98b9b18b2052c0a68c0b18a6133c62d8f2504b60ab4c2d405d804a0ce401b80ff0d9a137a02dc45f237101662fe82b8804b055c012938b067205b46118c2b0c161c84a2d841b18222c6c049805904a609945b68c2101860bc453740598e4230ac0ab8025185205b4611945b182225c44b6938b0672209c58d80930ed214cc20d860b1022203c382817d0ff6039407383b1075e1e842dd805900b602fc37185930b2a158438f402582da308c615860b02ae1c84012825304ca2db461080c303760ce407e8c1108420bc4a1c805d0f6903f60128b0702ad00960ab84bb01fa009419c40fd985230b407e8c111aea30ac0b68c230a6621a440787fb1e122c6a07ecc2b02da308c20d800b02d6055c390843316362adc07e80931e9505b60ab84bb004a05b461482af02ad05b60bf8157085e05b20bfc33902fe2db42cc8721018606c20bfc15704a630a4615817f182214cc2178c111856109c909417f82ae074c3698c2d04a630a43908641184203142cb81bb02fe0ce20e9c157085e5f720ddc0a902ad06c6616817fa96e2c6a0b6d7f102af000c6158c270e4230a436581df1aca13143e8880b17ce2cdc0154085a85a1bac140405d81262c6a015c02b153202140b68003172a01745c981bb173203142cb81b080bb0174212882e80bb02140b68003172a00ac54c805d172611e4062815702fd017602e81bb173217f46588433242d06eea2d805c836352dc57b41ad8702018a0bfc6cb2915055e0498af6810b2e3402e882f010a055c2128b9282af190420d8b8e810b0174042882e81436234b8c869905250216042875d014200ac54c8003172a06b410b40a1862a000c5ca93ad0c8210cc3698b8f001648547438b7517320a042b2815720b502160b6802b1532075c0018b950d8a1f64409971917264eb432084330da62e3c00592151b922e6430594ff0c4a193c2da822a80bb20bc5c4808500062e54299805d1716513c5cc85fd1962488202ec3590056017454c408580062e540508b92805702a4015405d97122e2c0b6809505b2)))) (q (q (ReplayFast.packedGroup 6 0x307402082530ee61fec78490b90262005200dc00b13fa07dc00ac185047a148c345400198ee002c00f802b08be11d42308479003631646388ac900025cc499c8014805731dc9d58c1c803f31dc07181df134e269402a8069010611dc9a58c4d041616542c985050bd6507200dcfaf07b6001200ac37721fd000e015882f0036000c00f81dd0076004401e801502fe06f4111864119621214b5f8217097e1dd408a870502d20adc0a54015807a000c00f803b002200545e684330c8201c45e14015807a006c001801f007601dc00a83390bda21ac22f848b0f5e2a8200ac0770006007c01d96bf0eea1dbc3b987a510061fec03a8bad1226245c24284b5041e233432092e5006e1a5c315862d002a157c04480c50f2901d6b5f876f100600ec001843310d6122c107801f007600442fe8003178a32c4320921700ea2eea03bc01b0006007c01d944500ee2a7c3208a9c80ef14f400f403d803600ec008803d02fe088c20d89c7043500f600f87b10ee2202c01e860b08365b4a01ec01f0f621dc43d983ef000600ec0088433083620ec5bf4037803e077410b81f31755006e054803a800720bc00f807703ba00ec0018037003624345ce8597018a02a454d96bf288a4efc41f824d0eea023c04487050ed61e94979940107324af4376928302a211cc01e401b806e000c03b803b0152007c3fc8b7900362a7201bc003003e01dc01d801101061fe45e140038076004401b8083084e000a01bc0770d9a007c46087710ee6202c3fd80370a661e8434c8cb1084e187201bc077003e00ec00880a9153651145cd9685006e2e8203bc055007600440bf80a9044620bc00d821a803f00ec0088187003e02a424280e0803f03cc01d8011030e00ac0ac8565003e10ea03ac41500e320ec18f403b80e200ecb77802a80e320bc212803a80df001cb98403b960606c40b1806f005606140ee87b1302a1dbc2cb873d177a3d24109823b0362058c01581dd00de437401d83150016021c830816500be04c4934406f836215945ed8567176200ec0b1802b0f621db43af806f013a08cc24e8001000e13a45c2406f836200ac366818500de159c5d88163035a54dc0628bbd074a3d240e4806280df00ec03781b10aca2f6c2b38bb10016021c04e849d000e0e3a037c163036200ac03785b70ace158401d831510ea54dc0608d57000901be015882f007606c40b187b130022c7a01dcba30362058c5bd882f005601f430686c50a6607743d885db154604dc3ba8713160622dc04e81af07ca05ba01bc4731f521eba00fc0a904e10046a2797f10da6513424693ad006e062401d938b00de007c16b984f05c20afc04c801120b2474c742822711b62bb200fc6d3275a4e2c005803b0312513401b848d156e01c400f92ea80df0b6403782bf000901c641592eb0992018408f885d09ea400a030c9951522001201dc1eb0da61344246938b03124eb401b806105c20afc04c98190075018603080ed04022e6c49f8c5880c319f4c2a910b007708046298c51075a3f4a019c061189e02dc01d8c4700662af40d28b26806706ec01d803302ae02dc0308c4f188e09dc45e87d30ff613c45b787cf0f3211ec0388c33074a0cdc92f8b2680e306ec01d803302ae01846278c4704ee22f43e987fb040e16f2019c061189e02dc0dd803b188e11dc9c987d30ff601c42cb803280e300ec62380b703760184627847727261f3c401849318664f9c60486f7164d018601d8c4704ee02dc0dd8061092201c455e94572e6230cc19b80c5038e4f0c20a87a70e0e039c043819880e306ec01d8c47016e2c9c23c93ce80c300ec62380b70376055c0308abd08fa4f3c59340618076055c62384752e620cdc0ae84950076055c0dd8c4704ee4c543e787990376003c04397ef06dd00ee0388abd00c230ac01d8c09037602dc08c8c4f091a02549ab8c1d01aa2adcb8e407180c2123c9c58c4f185612040dd82070016486a030c1bb2d0a30cc2cb80b701522af40308c4f018a52dc5934061a7162af405b81d703765a1461980c5164e024c07386ff0f3a4f0c19b9712807702dc0dd864902ce00ecb42848b1866116c062833727861e9c383806127162af459381d701c901860dd803b2d0a30cc05b81670c92122c22d833727861e743fa85970066313a01dc03b185602dc9c581a1157900ee61581bb040e02a459381bb189e1afc05b8abd090e060c3ff882127ee5a02019d681164d00b60b680930179005e5028fc0801f008cc344007801e007c003400f80a208c40168033092a0d3c1a884ed09ca003c00b82ed2f4100ce0288231005a4be4a43803300f2073c97d810d253a00ea016c49d005a00ca003c03300a208c400380790326073c1af83ce800f00cc0c980510016193418a8359000e0014a5e9061201e0ea471c4007806602bc005819304ba014411884f90cca19c40c8818b0302061419a832f1126001c4a9816080670c54028823100c200cc03882df0b3e51649318357002e0292038d39125f261a2019c00b02d620ac716800500c643fc0194061830a08f4028831500c20b5c005967903a226a41204061801620ac002811d21fe52f2028d68b00024ce201dc193300202bca6e9339020e4e2c005803b08be07bc45484f9100100ee00580350d1100b61bd81070326034200cc0190286218a00ec49920c1) (q (ReplayFast.packedGroup 6 0x17c18a8017003a002c02c405f80be00cc005801700b30164a5e405f802e000c02f888f07da08bc19383251fd1017e066805f064e09ea02fd1a71c49005e03083150006017c05a801700c601be0c2806d847a2342034c3150006017c00e806307e2005a030c03300c1018e85382731eed01860018017016a017c031827300c2429a031c003002e017c7bb80b500c30134051874e80bf387c1398e7880b320ac975878700c1014e0298fa680af3bb47d3405384da4222013c01d0669006e01381711de227f430d801a80a30ae42858c43131223fc475804f8c360052025c1fb0ce2146c0248c3f03460822024c1b9038a2f64995404189e60812019c001030900860108e60805f488c71582731c8100b61368e54803b10cc0c2823d00160c54020801d045600cc01181e30bfa000c15381d922ee22a4c5c8e61005e23440848ae6803b10cc00e802c808306140a2813d00661c2c06d824701ae10cc00e822b0006050c024800b008259c487f829100322902020c00b09f100ce219802d805a00cc0209795157901062198415008100ce2188433082a00ca024c431086610542f285fd003a00b4019c03300835bbc020403381d22ae455e94bf1569009611e8088803b009400e8184804b012c0248025009e018c04b809b0065013e0258049004a008c0038185047a0c54005801910c64b9c112807b032e23448bb404b882a5bbc011804b030a00040058063062a08f49228ec301ba234402f404b830a000402580490069012e00c8185000202d40438007074a0044025815b1cc21b3415e87710eb206140008315047a002c716917711a207b484e90953136159c981404b830a0004037841502b65bbc07b81f9041a074c0ee81a92f1208b2024c00b000e12741c38019071900ee003828a805b03a40168415007611e4001811b2ce605da01dc0e9005a0614000800b008210c40a18c4700062fb42f9811b0e1e3f747d38c07055a19f401d84af199e07a2020c185000203a4020802d062a08f420a82bb0ee21ecc3ac8049086205f46528bff31360212024c18500021054218800317f6169a020c415017210c40a480030472169a016c02d010e002c0a18003023603bc01d8fa6805b061400080410092012c55c8431005a2b846c48002809706142198000809310cc0644041882a12ec02c8aa7097606140008315082a022c04896ef038222144448be30d9610c43e8802d156a1ecc305812b008234fc07a8ab30b5e0122020c6dd0096013c1fb4033810e06140008315047a002c76181652d96017a016c415005a07fcb778abd016e00cc0c7402991a2427a000c01d00520004036403780ea4092000c02900163b0c000802906520592014c01d00024634000807d04d600a200ec01d0002014c01d8028805700dc2fe401d8002442c015800b00323c52000c001047a002c85c921f1d1a0074468400180d2004402a856700f2015c020808700020b1c4fb845f033100060008b4f0eea1f54043800b01060e34047805121fd023e000801102f6076a041c0110002117c24e80e91062076a020c05700d2004402a856700f2020c020845f093a124407493dd0eea1c4c9d580e918da4f24562408393da018c1df8133156d010602b80690022000402a86c50106023c02087b12896317c212825e811f00040bd80fa8107015c03480111e920e949f58051010603ec0898823018d020e02a80690022014407493dd0eea1c1400086c5010631b4562814d08da3562041c56704be1e7c43a80630182064c4c7800480af01a400880550ace04ec0ab8c1900ae3d241d293eb00a2305c5578467279d015e0088c191a3e015a03cc00100aa002c20a8083012604ec02080a100f2487a041c083082a000402a86c5011e01a42b3801113da015cb778c5f01f6031402087b10792512c24e81da80af004402a800b0276304c60c81c7018a0cdc02b80870516087203cc0791831024e0008055163e5bbc9f187b101f602a406340839e92105404996ef0105024e1d28f49082a000402a813b0082024c25d80a1011e01a42b3805113da112c9f5819b182d024e0418f48811f08f4005801d1d1a234485c4083805600fc00184150002306407d81dd011e01a43728082811f000402a86c518320af43b6875f000600ec15180512e622fd460694c518d900fe008803e8057091c11e886f028606cc0018e43011e01f4015408f8112006405a8e611f4e2344844826d1ff90226005850b248a23444878ffc80f300440344077801647047c3904080eb002c8a582351e0101b600580f100c5016606796ef019100f619189bc8003000401e818500fa000c01582a50c7e00a41248247051a2564110803b0d3a0174338884d00da01648c64071864e0ca4774405980b22d8a02ec1791f360ca447240598ce2146c108403b830a091c4ac886e806f00443388b870a36167c0d184a5001a070ca4985af061d00ae001800b1cc245dc8188327065200ac01b8fa7007609cc136801f05722ebc88d82351df100f6000800b00fa000c02e82ad22ee40c4193832900563e9c139803700b200ee81882730032087c1e297c51dd900de0058e6701fe2622015c00b0452050c07e4029801635e401490ff064e0ca400280191f09007e00590311e0e08d48b140018002004400f80a900b9007e07180010022020c03480550016) (ReplayFast.packedGroup 6 0x4040818855048e0612004c3350002002401790308013000413e4005a06200060078005001239840018001001a08a4721400d800600341148031000601bc00d400d80020c9c733814300ad00260028003045200a400282290012000c000824e801300140c2823d006a0d64007822900060024008800d29790046001800f000a08a40c2823d001200046b383f1001b009c0194009816a000418a8327006604846b34005801e001473091770012050c689800b1cce0034037890e801b00240a18e6700160fc40238edd102e4272004c0030002015c6cb801b004a0c9c01083f0800b003c0068009264a00440028143003d001600580ab001220dca5e8004802300340078009264a050c009801f00162bf40048143106e004426b80048027003c00680090286007c007800d0012050c992800b106e00441f8801307b63b8c40b90c28027003c002401180160da400889ff297a46fa008cd130016004403b94410f06050439690bf2b8e3b82008d4bd07e24292004c00b0006000400480370026004440b80388027000406940098016000c0008015005600b401e8041007e004c13680088083000406182351dcd00fe0c2823d1a26234201ec003005a344c0058e2d0002081439586f3007a01340ca8897137e26c426b403d8002359c26b83e3124100b60008325065226fa015c00300025c1c038802a802b344c0058e2d000600049928011002a0074102872b0f0200b41f88d67018652f464d808c805b00044df8afd29790056689800b1c5a00cc102872b0de6000c00087bf1ace1d0ca5e4011a64a057a007c00f002208a400c8003000234a46cb8e6100360ca4018806e8023003400781850032051c01685fc801f00340058015001e009401e8e650a16004201ec00d002a003c0128081062a002c018803d00220614475806d121d00460228081004617f4a42890700220ee45a5403d8016262484c83f1230d009600180011a52365c730832900360fc4012818480370004029400f8036003a01cce0304da382201bc0011cb500ae0058003000200ac607826d006d003e00a800d26564c94007802f855a0614016c04b054900ae00180012e0e0fc47be4029800200b4711401780220ab200ac015002d008600e8032802f000c0a180011dc9005600685fd002252142e8859f036a005400e800d0b3e52142e885fd002206d400a832b062a000409e81450286000c221806704da44ec72a80030002005c0108f7f04da4242010c50906c5005e922800b0006000402683f10f7e1f846c986ed09b251b447f4015a64a002c015984f292607341c6400d801a0054114800b09e6000c0009133016a3e5c0bc8fdd1f32258c01a826f06b2266c7ba40158006002c00680150286005c00fc3350065005e0068003001600540a18d1300821cac3c0801f231a008400b83e13109005e00580030002393c00b401f801613cc001800117aa29e4bdd801f06d6568401e83f1217d008600584f30006000404f94bd0fc20c1400b401f80022f54bdd8805064e39f44474015800244cc13c8fdd1f32258c13788171d550036001800d0032002c2798001226608a40bc8f9b1fba239402e826f0c3600547ba400d8006002c2798001001a007c0a191771cc21a0c86a832907e2013c15c401f801a006e0c28143008a000409f8023055a0a945e38049187d00360018fcb000300345d7801b001a00040ce803f045206140c980192ada010c0019689028e07d402d82668037000c00680df11e1000600085d7290a0032000c001001a006c06f800b00063e9c16788ef1cc245dcc5c8273004208d41f8909e8037000c0a188f08003002c00681850002011408281b703ce232c3518023068d00060c2823d00be000418a9245001613cc00192c900f2006c02087230e5649fc379801f005e09cc75d8ff52d623e4200fd24500160c54279801b00821c8c937801f00a200a2000d2450016061400080410e4649bc02f823d00064b2403c803904f6007c0284029a18255cc74d401f8e4a1b7c391926f24fe002c00182730052007cb5895791c29017e9228185047a003400584f300064b2402f8315003a0cac020827b0e461c9403996b924de1b7c29285390be642ea02fc00304f60614030924500160004020872324fe01e4118828f082a08f403480631632017c1228111120a5ac484340638002018c0564069830a000420a806900e901e6146852680eb02b458c811704be2ccc008901a80d30004056828f00c714cc056886f164e054c06d87f91691018600080ad082a2c2c586814f0bb62c4a028c1e1217500be7ee8d2f26024312014c273005e3e0414b8fea803f3dcc7c681951c320f34725400d830a08f4006800b00c2000418a801d003e175c92c97c52d9e069c10f808911d5007e00181fd0016007c1148e611f4e45dc1398028803f007c475850b121e3e7c0284061a592000c006806124b217f412e853b02363e9a030cd5b028605ca02ccd010195005e8e191cd1cf20654853400d802e041441e860329864b24277828d030a3d24093800d0286000c997831306620c5c0198250802f005c0fd85fc802f005c02c808713ce08c48c6833500bd016600b803506b2021c4f3823100b2017c034801d2979017e02a8033022e2cb4c4d8b1880b3005c4f3818500060c54066852b07f6079200bc05f066a))) (q (ReplayFast.packedGroup 3 0x260008a630012003c28d8b870ce21994252945904223f82007c00100ba4b2411f40098bfa0174032806b0011003600b80e9000a01540198058801300048368e3d065241d2003c033019602b2002c007000a006400e8003028600240078035001a17f412e8a7e801f0c541ac807e801b050c01a88f0800f0024003803b0bfa001400e80010176418a003c0050012056c0018143003a001c2fe9671025a0032003c001000e280410a400d828600049234005801200340a38004801b00040048023033e0664992827c80130004004801d0006050c29d811b1ec900260028009001a037c19a400d866a0024022813f024a) (q (ReplayFast.packedGroup 1 0xcc66d40038152078c01180332a4e237466d4001800240c400080050006050c00682432dfd000e000800d2a4200340028003002e03a40048415000d) (ReplayFast.packedGroup 0 0x58001015201f40028003082a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37140 : (runProg 6 (evenMask 217) (s37140,get4 s37140 0) p37140).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H3_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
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
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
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
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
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
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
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
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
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
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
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
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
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
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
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
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2512 := (m.upC 48 0 [49, 32] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2522 := (m.upC 48 0 [56, 16] (by decide))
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
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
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
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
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
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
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
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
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
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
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
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3903 := (m.poolC true [13] [16, 32] 1 0 (by decide))
  have Z3911 := (m.poolC true [21] [16, 32] 1 0 (by decide))
  have Z3930 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3950 := (m.poolC true [42] [16, 32] 0 1 (by decide))
  have Z3954 := (m.poolC true [44] [16, 32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4145 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4259 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4271 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4381 := (m.poolC true [25, 35] [16] 0 0 (by decide))
  have Z4382 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4385 := (m.poolC true [25, 37] [16] 0 0 (by decide))
  have Z4386 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4387 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4537 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4581 := (m.poolC true [35, 59] [16] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [35, 61] [16] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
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
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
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
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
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
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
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
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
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
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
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
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6324 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6505 := (m.poolC false [29, 39] [30] 0 0 (by decide))
  have Z6506 := (m.poolC false [29, 39] [30] 1 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 39] [30] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 40] [30] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 45] [30] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6633 := (m.poolC false [39, 43] [30] 0 0 (by decide))
  have Z6634 := (m.poolC false [39, 43] [30] 1 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6637 := (m.poolC false [39, 45] [30] 0 0 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6641 := (m.poolC false [39, 51] [30] 0 0 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6649 := (m.poolC false [39, 57] [30] 0 0 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [18, 24, 43] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [18, 34, 45] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [18, 39, 40] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [20, 24, 43] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [20, 24, 45] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [20, 29, 40] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [20, 39, 40] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [24, 29, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [24, 34, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [24, 36, 39] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [24, 36, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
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
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h30 h40 h42 h76 h84 h86 h88 h92 h104 h106 h116
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u83 := (R u92 (R u88 (R u84 Z1001 84) 88) 92)
  have u82 := (R u92 (R u88 (R u84 Z1007 84) 88) 92)
  have u68 := (R u92 (R u88 (R u84 Z1013 84) 88) 92)
  have u24 := (R u88 Z1182 88)
  have u28 := (R u92 Z1394 92)
  have u91 := (R u92 (R u84 (R u76 Z1428 76) 84) 92)
  have u90 := (R u92 (R u84 (R u76 Z1434 76) 84) 92)
  have u96 := (R u92 (R u84 (R u76 Z1437 76) 84) 92)
  have u124 := (R u92 (R u84 (R u76 Z1440 76) 84) 92)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s37140 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3832,(R (R (R (R Z7181 u40 40) u82 82) u83 83) u104 104),(R u1 Z3 1)⟩,⟨(R Z885 u20 20),(R Z4730 u124 124),Z7814,(R Z885 u20 20)⟩,⟨Z2223,(R Z5653 u96 96),Z2223,Z2223⟩,⟨(R (R Z3016 u90 90) u106 106),Z6712,(R (R Z3016 u90 90) u106 106),(R (R Z3016 u90 90) u106 106)⟩⟩,⟨⟨(R u65 Z238 65),Z4142,(R (R Z7296 u30 30) u83 83),(R u65 Z238 65)⟩,⟨(R Z1366 u28 28),(R Z4901 u124 124),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R u42 Z2365 42),Z5792,(R u42 Z2365 42),(R u42 Z2365 42)⟩,⟨Z3224,(R Z6855 u68 68),Z3224,Z3224⟩⟩,⟨⟨(R u65 Z434 65),Z4360,(R (R Z7473 u40 40) u104 104),(R u65 Z434 65)⟩,⟨Z1800,(R (R Z5335 u86 86) u90 90),Z1800,Z1800⟩,⟨Z2541,Z6100,Z2541,Z2541⟩,⟨Z3393,Z6966,Z3393,Z3393⟩⟩,⟨⟨Z705,(R Z4538 u96 96),(R (R Z7720 u30 30) u116 116),Z705⟩,⟨Z1968,(R (R Z5521 u90 90) u96 96),Z1968,Z1968⟩,⟨Z2793,(R (R (R Z6506 u30 30) u40 40) u104 104),Z2793,Z2793⟩,⟨Z3639,(R Z7066 u83 83),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3878,(R (R (R Z7220 u40 40) u82 82) u104 104),(R u65 Z29 65)⟩,⟨Z1064,(R Z4795 u86 86),(R (R (R Z7831 u40 40) u104 104) u116 116),Z1064⟩,⟨Z2250,(R Z5717 u96 96),Z2250,Z2250⟩,⟨(R Z3094 u28 28),(R Z6739 u68 68),(R Z3094 u28 28),(R Z3094 u28 28)⟩⟩,⟨⟨Z272,Z4178,(R (R (R Z7355 u40 40) u83 83) u104 104),Z272⟩,⟨Z1499,(R Z5110 u90 90),Z1499,Z1499⟩,⟨(R Z2396 u106 106),(R Z5855 u124 124),(R Z2396 u106 106),(R Z2396 u106 106)⟩,⟨(R u127 Z3249 127),(R (R Z6882 u68 68) u116 116),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u76 Z486 76),(R Z4404 u90 90),Z7592,(R u76 Z486 76)⟩,⟨Z1828,(R (R Z5368 u86 86) u96 96),Z1828,Z1828⟩,⟨(R u49 Z2597 49),Z6154,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3467,Z6997,Z3467,Z3467⟩⟩,⟨⟨Z722,Z4578,Z7742,Z722⟩,⟨(R Z2024 u104 104),(R Z5546 u90 90),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u127 Z2837 127),Z6547,(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3683,(R Z7104 u116 116),Z3683,Z3683⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z3986 u86 86),(R Z7252 u82 82),(R u65 Z66 65)⟩,⟨Z1142,(R Z4850 u96 96),(R Z7852 u116 116),Z1142⟩,⟨Z2318,(R (R Z5745 u96 96) u124 124),Z2318,Z2318⟩,⟨(R u127 Z3162 127),(R (R Z6762 u68 68) u82 82),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u15 Z305 15),(R Z4276 u86 86),(R Z7391 u83 83),(R u15 Z305 15)⟩,⟨(R (R Z1630 u24 24) u30 30),Z5149,(R (R Z1630 u24 24) u30 30),(R (R Z1630 u24 24) u30 30)⟩,⟨Z2477,(R Z5970 u68 68),Z2477,Z2477⟩,⟨(R u63 Z3267 63),(R (R Z6901 u82 82) u83 83),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u76 Z604 76),(R Z4460 u91 91),(R (R (R Z7615 u40 40) u104 104) u116 116),(R u76 Z604 76)⟩,⟨Z1896,(R Z5386 u86 86),Z1896,Z1896⟩,⟨(R u49 Z2706 49),(R (R Z6222 u82 82) u116 116),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3536,Z7022,Z3536,Z3536⟩⟩,⟨⟨(R u79 Z746 79),Z4620,Z7761,(R u79 Z746 79)⟩,⟨(R Z2133 u106 106),(R (R Z5564 u90 90) u124 124),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R (R Z2885 u24 24) u40 40),Z6628,(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩,⟨Z3739,(R Z7134 u116 116),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4030,(R (R (R Z7276 u40 40) u82 82) u104 104),(R Z164 u20 20)⟩,⟨Z1259,(R Z4874 u124 124),Z1259,Z1259⟩,⟨(R u42 Z2349 42),Z5767,(R u42 Z2349 42),(R u42 Z2349 42)⟩,⟨Z3208,(R (R (R (R Z6832 u30 30) u40 40) u68 68) u104 104),Z3208,Z3208⟩⟩,⟨⟨Z354,(R Z4318 u91 91),(R Z7442 u30 30),Z354⟩,⟨Z1754,Z5179,Z1754,Z1754⟩,⟨(R u49 Z2524 49),(R Z6034 u82 82),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3324,(R Z6927 u83 83),Z3324,Z3324⟩⟩,⟨⟨(R u79 Z657 79),Z4504,(R (R Z7694 u30 30) u116 116),(R u79 Z657 79)⟩,⟨Z1932,(R Z5416 u86 86),Z1932,Z1932⟩,⟨Z2766,Z6344,Z2766,Z2766⟩,⟨Z3591,(R Z7043 u82 82),Z3591,Z3591⟩⟩,⟨⟨(R u15 Z768 15),Z4694,Z7783,(R u15 Z768 15)⟩,⟨(R u42 Z2150 42),(R (R Z5586 u90 90) u124 124),(R u42 Z2150 42),(R u42 Z2150 42)⟩,⟨(R u113 Z2958 113),(R (R Z6647 u40 40) u104 104),(R u113 Z2958 113),(R u113 Z2958 113)⟩,⟨Z3774,Z7159,Z3774,Z3774⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3859,(R (R Z7191 u30 30) u82 82),(R u1 Z14 1)⟩,⟨Z889,(R Z4757 u96 96),(R (R Z7819 u40 40) u104 104),Z889⟩,⟨Z2235,(R (R Z5661 u96 96) u124 124),Z2235,Z2235⟩,⟨(R u63 Z3023 63),(R Z6718 u68 68),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨Z249,(R Z4147 u96 96),(R (R Z7321 u30 30) u83 83),Z249⟩,⟨(R Z1470 u30 30),(R (R Z5077 u86 86) u96 96),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2372,Z5810,Z2372,Z2372⟩,⟨Z3228,(R (R (R Z6865 u40 40) u68 68) u104 104),Z3228,Z3228⟩⟩,⟨⟨(R u65 Z446 65),(R Z4374 u90 90),Z7485,(R u65 Z446 65)⟩,⟨Z1811,(R (R Z5339 u86 86) u90 90),Z1811,Z1811⟩,⟨(R u49 Z2545 49),Z6118,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3417,(R Z6984 u30 30),Z3417,Z3417⟩⟩,⟨⟨Z710,(R Z4544 u96 96),(R Z7725 u30 30),Z710⟩,⟨(R Z1972 u104 104),(R (R Z5532 u90 90) u96 96),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R Z2802 u86 86),(R Z6516 u30 30),(R Z2802 u86 86),(R Z2802 u86 86)⟩,⟨Z3645,Z7072,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3882,(R (R Z7224 u82 82) u116 116),(R u65 Z34 65)⟩,⟨(R Z1072 u86 86),(R Z4816 u90 90),Z7836,(R Z1072 u86 86)⟩,⟨Z2259,(R Z5722 u96 96),Z2259,Z2259⟩,⟨Z3124,(R (R Z6745 u68 68) u116 116),Z3124,Z3124⟩⟩,⟨⟨Z284,Z4188,(R (R (R Z7363 u40 40) u83 83) u104 104),Z284⟩,⟨(R (R Z1549 u90 90) u96 96),(R Z5117 u91 91),(R (R Z1549 u90 90) u96 96),(R (R Z1549 u90 90) u96 96)⟩,⟨(R Z2400 u106 106),(R Z5860 u124 124),(R Z2400 u106 106),(R Z2400 u106 106)⟩,⟨(R u127 Z3253 127),Z6886,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u15 Z524 15),(R Z4418 u90 90),Z7597,(R u15 Z524 15)⟩,⟨Z1838,(R (R Z5372 u86 86) u96 96),Z1838,Z1838⟩,⟨(R u113 Z2634 113),Z6168,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3493,(R (R Z7002 u40 40) u104 104),Z3493,Z3493⟩⟩,⟨⟨(R u15 Z728 15),(R Z4584 u124 124),(R (R Z7748 u40 40) u104 104),(R u15 Z728 15)⟩,⟨Z2029,(R Z5550 u90 90),Z2029,Z2029⟩,⟨(R u127 Z2847 127),(R Z6558 u116 116),(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3697,(R Z7122 u30 30),Z3697,Z3697⟩⟩⟩,⟨⟨⟨Z88,(R Z3994 u90 90),(R Z7256 u82 82),Z88⟩,⟨(R u88 Z1159 88),(R Z4856 u96 96),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2328,(R Z5749 u96 96),Z2328,Z2328⟩,⟨(R u127 Z3166 127),(R (R (R Z6786 u40 40) u68 68) u104 104),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u15 Z320 15),(R Z4284 u86 86),Z7417,(R u15 Z320 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5155 u124 124),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2493,(R Z5998 u68 68),Z2493,Z2493⟩,⟨(R u63 Z3271 63),(R Z6907 u82 82),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z618,(R Z4472 u96 96),(R Z7624 u116 116),Z618⟩,⟨Z1905,(R (R Z5395 u86 86) u124 124),Z1905,Z1905⟩,⟨(R u113 Z2731 113),(R (R (R Z6268 u40 40) u83 83) u104 104),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3543,(R Z7028 u116 116),Z3543,Z3543⟩⟩,⟨⟨(R u79 Z750 79),Z4634,Z7765,(R u79 Z750 79)⟩,⟨(R u42 Z2138 42),(R Z5574 u90 90),(R u42 Z2138 42),(R u42 Z2138 42)⟩,⟨Z2912,(R (R Z6633 u40 40) u104 104),Z2912,Z2912⟩,⟨Z3749,(R Z7142 u116 116),Z3749,Z3749⟩⟩⟩,⟨⟨⟨Z194,Z4038,(R (R Z7280 u82 82) u116 116),Z194⟩,⟨(R (R Z1285 u90 90) u91 91),Z4879,(R (R Z1285 u90 90) u91 91),(R (R Z1285 u90 90) u91 91)⟩,⟨(R u42 Z2353 42),(R Z5777 u124 124),(R u42 Z2353 42),(R u42 Z2353 42)⟩,⟨Z3212,(R (R Z6837 u30 30) u68 68),Z3212,Z3212⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),(R Z4328 u96 96),Z7449,(R (R Z378 u24 24) u40 40)⟩,⟨Z1761,Z5189,Z1761,Z1761⟩,⟨(R u113 Z2528 113),(R Z6058 u30 30),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3335,(R Z6935 u30 30),Z3335,Z3335⟩⟩,⟨⟨Z669,(R Z4514 u96 96),(R Z7704 u30 30),Z669⟩,⟨Z1942,(R Z5427 u90 90),Z1942,Z1942⟩,⟨Z2773,Z6410,Z2773,Z2773⟩,⟨Z3596,(R Z7048 u82 82),Z3596,Z3596⟩⟩,⟨⟨(R u79 (R u76 Z789 76) 79),(R Z4704 u124 124),(R Z7791 u116 116),(R u79 (R u76 Z789 76) 79)⟩,⟨(R u42 Z2154 42),(R (R Z5600 u91 91) u96 96),(R u42 Z2154 42),(R u42 Z2154 42)⟩,⟨(R u42 Z2968 42),(R (R Z6651 u40 40) u104 104),(R u42 Z2968 42),(R u42 Z2968 42)⟩,⟨Z3800,(R Z7164 u116 116),Z3800,Z3800⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3863,(R Z7197 u82 82),(R u65 Z21 65)⟩,⟨(R Z941 u20 20),(R Z4766 u124 124),(R (R Z7823 u40 40) u104 104),(R Z941 u20 20)⟩,⟨Z2240,(R Z5708 u96 96),Z2240,Z2240⟩,⟨(R u127 Z3056 127),(R Z6727 u68 68),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z259,Z4156,(R (R Z7329 u83 83) u116 116),Z259⟩,⟨Z1480,(R Z5085 u86 86),Z1480,Z1480⟩,⟨Z2382,Z5824,Z2382,Z2382⟩,⟨(R u63 Z3234 63),(R Z6869 u68 68),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4384 u90 90),(R Z7580 u30 30),(R u65 Z452 65)⟩,⟨Z1815,(R (R Z5349 u86 86) u91 91),Z1815,Z1815⟩,⟨(R u49 Z2549 49),Z6130,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3455,(R Z6988 u30 30),Z3455,Z3455⟩⟩,⟨⟨Z714,(R Z4552 u96 96),(R (R Z7730 u30 30) u116 116),Z714⟩,⟨(R Z1976 u104 104),(R (R Z5537 u90 90) u96 96),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨Z2806,(R Z6530 u30 30),Z2806,Z2806⟩,⟨Z3661,(R Z7079 u116 116),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3886,(R (R (R (R Z7241 u30 30) u40 40) u82 82) u104 104),(R u1 Z38 1)⟩,⟨Z1083,(R Z4823 u90 90),Z7842,Z1083⟩,⟨(R u76 Z2277 76),(R Z5728 u96 96),(R u76 Z2277 76),(R u76 Z2277 76)⟩,⟨(R u63 Z3128 63),(R (R Z6751 u68 68) u82 82),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R Z294 u86 86),(R (R Z4259 u86 86) u90 90),(R (R (R Z7377 u40 40) u83 83) u104 104),(R Z294 u86 86)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5139 u96 96),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z5866 u124 124),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3257 127),Z6893,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),(R (R Z4428 u91 91) u96 96),(R Z7602 u116 116),(R u79 (R u76 Z543 76) 79)⟩,⟨(R (R Z1868 u68 68) u116 116),(R Z5377 u86 86),(R (R Z1868 u68 68) u116 116),(R (R Z1868 u68 68) u116 116)⟩,⟨Z2658,(R Z6194 u82 82),Z2658,Z2658⟩,⟨Z3500,Z7014,Z3500,Z3500⟩⟩,⟨⟨(R u15 Z735 15),Z4590,(R (R Z7752 u40 40) u104 104),(R u15 Z735 15)⟩,⟨(R u42 Z2087 42),(R Z5555 u90 90),(R u42 Z2087 42),(R u42 Z2087 42)⟩,⟨Z2855,(R (R Z6602 u40 40) u104 104),Z2855,Z2855⟩,⟨Z3718,(R Z7126 u30 30),Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4006 u96 96),(R Z7263 u82 82),(R u1 Z104 1)⟩,⟨(R u88 (R u84 Z1214 84) 88),Z4862,(R u88 (R u84 Z1214 84) 88),(R u88 (R u84 Z1214 84) 88)⟩,⟨Z2339,Z5755,Z2339,Z2339⟩,⟨Z3188,(R Z6808 u68 68),Z3188,Z3188⟩⟩,⟨⟨(R u79 Z335 79),(R Z4298 u86 86),Z7422,(R u79 Z335 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5160,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R Z2504 u104 104),(R Z6014 u68 68),(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨(R u127 Z3292 127),(R Z6913 u82 82),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u15 Z631 15),Z4482,(R Z7630 u116 116),(R u15 Z631 15)⟩,⟨Z1919,(R Z5408 u86 86),Z1919,Z1919⟩,⟨(R u113 Z2739 113),Z6312,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3564,Z7032,Z3564,Z3564⟩⟩,⟨⟨(R u79 Z754 79),(R Z4644 u124 124),(R (R Z7769 u40 40) u104 104),(R u79 Z754 79)⟩,⟨(R u42 Z2142 42),(R Z5578 u90 90),(R u42 Z2142 42),(R u42 Z2142 42)⟩,⟨(R u113 Z2940 113),(R (R Z6637 u40 40) u104 104),(R u113 Z2940 113),(R u113 Z2940 113)⟩,⟨Z3760,Z7150,Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4048,(R Z7285 u82 82),(R u1 Z213 1)⟩,⟨Z1298,(R Z4892 u124 124),Z1298,Z1298⟩,⟨Z2357,(R Z5781 u124 124),Z2357,Z2357⟩,⟨Z3216,(R Z6842 u68 68),Z3216,Z3216⟩⟩,⟨⟨(R (R Z401 u68 68) u104 104),Z4338,Z7459,(R (R Z401 u68 68) u104 104)⟩,⟨Z1770,(R (R Z5316 u86 86) u96 96),Z1770,Z1770⟩,⟨(R u113 Z2532 113),(R (R Z6075 u40 40) u104 104),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3353,Z6941,Z3353,Z3353⟩⟩,⟨⟨Z693,(R Z4519 u96 96),(R (R (R Z7712 u30 30) u40 40) u104 104),Z693⟩,⟨(R Z1950 u40 40),Z5464,(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨Z2777,(R (R Z6423 u40 40) u104 104),Z2777,Z2777⟩,⟨Z3616,(R Z7052 u82 82),Z3616,Z3616⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z4712,(R (R Z7798 u40 40) u104 104),(R u49 (R u1 Z821 1) 49)⟩,⟨Z2197,(R (R (R Z5606 u91 91) u96 96) u124 124),Z2197,Z2197⟩,⟨(R u42 Z2979 42),Z6660,(R u42 Z2979 42),(R u42 Z2979 42)⟩,⟨Z3817,Z7168,Z3817,Z3817⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3873,(R (R Z7216 u30 30) u82 82),(R u65 Z25 65)⟩,⟨Z1045,(R Z4789 u86 86),(R (R (R Z7827 u40 40) u104 104) u116 116),Z1045⟩,⟨(R u42 Z2244 42),(R Z5713 u96 96),(R u42 Z2244 42),(R u42 Z2244 42)⟩,⟨Z3082,(R Z6733 u68 68),Z3082,Z3082⟩⟩,⟨⟨Z265,Z4170,(R (R Z7348 u30 30) u83 83),Z265⟩,⟨Z1494,(R (R Z5104 u90 90) u96 96),Z1494,Z1494⟩,⟨Z2389,Z5832,Z2389,Z2389⟩,⟨(R u63 Z3241 63),(R Z6876 u68 68),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u42 Z469 42),(R Z4388 u90 90),(R (R Z7585 u30 30) u116 116),(R u42 Z469 42)⟩,⟨Z1821,(R (R Z5363 u86 86) u96 96),Z1821,Z1821⟩,⟨(R u113 Z2573 113),(R (R Z6144 u40 40) u104 104),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3462,Z6993,Z3462,Z3462⟩⟩,⟨⟨Z718,Z4560,(R (R Z7734 u40 40) u104 104),Z718⟩,⟨(R Z2002 u40 40),(R (R Z5541 u90 90) u96 96),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u63 Z2815 63),(R (R Z6541 u40 40) u104 104),(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3672,Z7097,Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3950,(R (R Z7246 u30 30) u82 82),(R u1 Z42 1)⟩,⟨(R (R Z1098 u24 24) u30 30),(R Z4832 u91 91),(R Z7847 u116 116),(R (R Z1098 u24 24) u30 30)⟩,⟨Z2300,(R (R Z5741 u96 96) u124 124),Z2300,Z2300⟩,⟨(R u127 Z3151 127),(R (R (R (R Z6757 u40 40) u68 68) u82 82) u104 104),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R Z298 u86 86),(R (R Z4270 u86 86) u96 96),(R (R (R Z7381 u40 40) u83 83) u104 104),(R Z298 u86 86)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5144 u96 96),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z5872 u124 124),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3263 127),Z6897,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u92 (R u76 Z594 76) 92),(R Z4448 u91 91),(R Z7609 u116 116),(R u92 (R u76 Z594 76) 92)⟩,⟨Z1873,(R Z5381 u86 86),Z1873,Z1873⟩,⟨(R Z2671 u20 20),(R (R (R Z6208 u40 40) u82 82) u104 104),(R Z2671 u20 20),(R Z2671 u20 20)⟩,⟨Z3524,(R (R Z7018 u40 40) u104 104),Z3524,Z3524⟩⟩,⟨⟨(R u79 Z742 79),Z4606,(R Z7756 u116 116),(R u79 Z742 79)⟩,⟨Z2125,(R Z5560 u90 90),Z2125,Z2125⟩,⟨(R Z2880 u40 40),Z6608,(R Z2880 u40 40),(R Z2880 u40 40)⟩,⟨Z3730,(R (R Z7130 u40 40) u104 104),Z3730,Z3730⟩⟩⟩,⟨⟨⟨Z148,Z4016,(R (R (R Z7272 u40 40) u82 82) u104 104),Z148⟩,⟨(R (R u88 (R Z1232 u86 86) 88) u96 96),(R Z4866 u124 124),(R (R u88 (R Z1232 u86 86) 88) u96 96),(R (R u88 (R Z1232 u86 86) 88) u96 96)⟩,⟨Z2344,(R Z5759 u124 124),Z2344,Z2344⟩,⟨(R Z3200 u30 30),(R (R Z6815 u68 68) u116 116),(R Z3200 u30 30),(R Z3200 u30 30)⟩⟩,⟨⟨(R u79 Z344 79),(R (R Z4308 u86 86) u124 124),(R Z7438 u30 30),(R u79 Z344 79)⟩,⟨(R u42 Z1723 42),Z5166,(R u42 Z1723 42),(R u42 Z1723 42)⟩,⟨(R u49 Z2512 49),(R Z6026 u68 68),(R u49 Z2512 49),(R u49 Z2512 49)⟩,⟨Z3317,(R Z6917 u83 83),Z3317,Z3317⟩⟩,⟨⟨(R u79 Z646 79),Z4496,(R (R (R Z7690 u30 30) u40 40) u104 104),(R u79 Z646 79)⟩,⟨Z1924,(R Z5412 u86 86),Z1924,Z1924⟩,⟨Z2753,Z6334,Z2753,Z2753⟩,⟨Z3575,Z7036,Z3575,Z3575⟩⟩,⟨⟨(R u15 Z761 15),Z4680,(R (R (R Z7779 u40 40) u104 104) u116 116),(R u15 Z761 15)⟩,⟨(R u42 Z2146 42),(R (R Z5582 u90 90) u124 124),(R u42 Z2146 42),(R u42 Z2146 42)⟩,⟨(R u113 Z2952 113),(R (R (R Z6641 u40 40) u104 104) u116 116),(R u113 Z2952 113),(R u113 Z2952 113)⟩,⟨Z3764,(R (R (R Z7155 u40 40) u104 104) u116 116),Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4132,(R Z7289 u82 82),(R u65 Z227 65)⟩,⟨Z1355,Z4897,Z1355,Z1355⟩,⟨(R u42 Z2361 42),Z5785,(R u42 Z2361 42),(R u42 Z2361 42)⟩,⟨Z3220,(R Z6847 u68 68),Z3220,Z3220⟩⟩,⟨⟨(R u1 Z414 1),Z4352,(R (R Z7469 u40 40) u104 104),(R u1 Z414 1)⟩,⟨Z1789,(R (R Z5330 u86 86) u90 90),Z1789,Z1789⟩,⟨(R u113 Z2536 113),Z6086,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3375,(R Z6960 u30 30),Z3375,Z3375⟩⟩,⟨⟨(R Z697 u30 30),(R Z4532 u96 96),(R (R (R Z7716 u30 30) u40 40) u104 104),(R Z697 u30 30)⟩,⟨Z1958,(R (R Z5513 u90 90) u91 91),Z1958,Z1958⟩,⟨Z2782,Z6446,Z2782,Z2782⟩,⟨Z3620,(R (R (R Z7061 u40 40) u83 83) u104 104),Z3620,Z3620⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z4722 u124 124),(R (R Z7802 u40 40) u104 104),(R u113 (R u65 Z856 65) 113)⟩,⟨Z2215,(R Z5628 u91 91),Z2215,Z2215⟩,⟨(R (R Z3012 u106 106) u124 124),(R Z6690 u116 116),(R (R Z3012 u106 106) u124 124),(R (R Z3012 u106 106) u124 124)⟩,⟨Z3828,Z7172,Z3828,Z3828⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3847,(R (R Z7186 u82 82) u83 83),(R u1 Z4 1)⟩,⟨(R Z886 u20 20),(R Z4732 u124 124),(R Z7816 u116 116),(R Z886 u20 20)⟩,⟨Z2224,(R Z5655 u96 96),Z2224,Z2224⟩,⟨(R (R (R Z3017 u90 90) u106 106) u124 124),(R Z6713 u68 68),(R (R (R Z3017 u90 90) u106 106) u124 124),(R (R (R Z3017 u90 90) u106 106) u124 124)⟩⟩,⟨⟨(R u65 Z239 65),Z4144,(R (R (R Z7300 u40 40) u83 83) u104 104),(R u65 Z239 65)⟩,⟨Z1447,Z4902,Z1447,Z1447⟩,⟨(R u42 Z2366 42),Z5803,(R u42 Z2366 42),(R u42 Z2366 42)⟩,⟨Z3225,(R (R (R Z6856 u40 40) u68 68) u104 104),Z3225,Z3225⟩⟩,⟨⟨(R u65 Z437 65),(R Z4364 u124 124),Z7477,(R u65 Z437 65)⟩,⟨Z1801,(R (R Z5336 u86 86) u90 90),Z1801,Z1801⟩,⟨(R u49 Z2542 49),(R Z6102 u82 82),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3395,Z6967,Z3395,Z3395⟩⟩,⟨⟨Z706,(R Z4539 u96 96),(R Z7722 u30 30),Z706⟩,⟨Z1969,(R Z5522 u90 90),Z1969,Z1969⟩,⟨Z2796,(R (R (R Z6507 u30 30) u40 40) u104 104),Z2796,Z2796⟩,⟨Z3641,(R Z7067 u83 83),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3879,(R Z7221 u82 82),(R u65 Z30 65)⟩,⟨Z1065,(R Z4796 u86 86),(R (R Z7832 u40 40) u104 104),Z1065⟩,⟨(R u42 Z2253 42),(R Z5719 u96 96),(R u42 Z2253 42),(R u42 Z2253 42)⟩,⟨(R Z3095 u28 28),(R (R (R Z6741 u40 40) u68 68) u104 104),(R Z3095 u28 28),(R Z3095 u28 28)⟩⟩,⟨⟨Z275,Z4180,(R Z7356 u83 83),Z275⟩,⟨Z1536,(R Z5111 u90 90),Z1536,Z1536⟩,⟨(R Z2397 u106 106),Z5857,(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨(R u127 Z3250 127),(R Z6883 u68 68),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u76 Z496 76),(R Z4406 u90 90),(R Z7594 u116 116),(R u76 Z496 76)⟩,⟨Z1832,(R (R Z5369 u86 86) u96 96),Z1832,Z1832⟩,⟨(R u49 Z2598 49),(R Z6158 u116 116),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3488,(R Z6998 u116 116),Z3488,Z3488⟩⟩,⟨⟨Z723,Z4580,Z7744,Z723⟩,⟨(R Z2025 u104 104),(R Z5547 u90 90),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u127 Z2840 127),Z6548,(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3684,Z7105,Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z3988 u86 86),(R Z7253 u82 82),(R u65 Z68 65)⟩,⟨(R Z1153 u24 24),(R Z4851 u96 96),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2319,(R Z5746 u96 96),Z2319,Z2319⟩,⟨(R u127 Z3163 127),(R (R Z6763 u68 68) u82 82),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u15 Z308 15),(R Z4278 u86 86),(R Z7393 u83 83),(R u15 Z308 15)⟩,⟨(R (R Z1631 u24 24) u28 28),Z5152,(R (R Z1631 u24 24) u28 28),(R (R Z1631 u24 24) u28 28)⟩,⟨(R Z2478 u40 40),(R Z5978 u68 68),(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨(R u63 Z3268 63),(R Z6902 u82 82),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u92 (R u76 Z607 76) 92),(R Z4466 u91 91),(R (R Z7616 u40 40) u104 104),(R u92 (R u76 Z607 76) 92)⟩,⟨Z1897,(R Z5387 u86 86),Z1897,Z1897⟩,⟨(R u49 Z2707 49),(R Z6232 u82 82),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3538,Z7023,Z3538,Z3538⟩⟩,⟨⟨(R u79 Z747 79),Z4628,Z7762,(R u79 Z747 79)⟩,⟨(R Z2134 u106 106),(R Z5565 u90 90),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u88 Z2889 88),(R (R Z6630 u40 40) u104 104),(R u88 Z2889 88),(R u88 Z2889 88)⟩,⟨Z3741,Z7135,Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),Z4032,(R (R (R Z7277 u40 40) u82 82) u104 104),(R (R Z165 u12 12) u20 20)⟩,⟨Z1260,Z4875,Z1260,Z1260⟩,⟨Z2350,Z5774,Z2350,Z2350⟩,⟨Z3209,(R (R Z6833 u30 30) u68 68),Z3209,Z3209⟩⟩,⟨⟨Z364,(R Z4320 u91 91),(R Z7443 u30 30),Z364⟩,⟨Z1757,Z5183,Z1757,Z1757⟩,⟨(R u113 Z2525 113),Z6042,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3325,(R Z6928 u83 83),Z3325,Z3325⟩⟩,⟨⟨(R u79 Z658 79),(R Z4508 u124 124),(R Z7695 u30 30),(R u79 Z658 79)⟩,⟨Z1933,(R (R Z5417 u86 86) u124 124),Z1933,Z1933⟩,⟨Z2767,Z6346,Z2767,Z2767⟩,⟨Z3593,(R Z7044 u82 82),Z3593,Z3593⟩⟩,⟨⟨(R u79 (R u76 Z785 76) 79),Z4696,(R Z7784 u116 116),(R u79 (R u76 Z785 76) 79)⟩,⟨(R u42 Z2151 42),(R (R Z5587 u91 91) u96 96),(R u42 Z2151 42),(R u42 Z2151 42)⟩,⟨Z2961,(R (R Z6648 u40 40) u104 104),Z2961,Z2961⟩,⟨Z3793,(R Z7160 u116 116),Z3793,Z3793⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3860,(R Z7192 u82 82),(R u1 Z18 1)⟩,⟨Z934,Z4758,(R (R (R Z7820 u40 40) u104 104) u116 116),Z934⟩,⟨Z2236,Z5663,Z2236,Z2236⟩,⟨(R u63 Z3024 63),(R (R Z6720 u30 30) u68 68),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z250,(R Z4148 u96 96),(R Z7322 u83 83),Z250⟩,⟨(R Z1471 u30 30),(R Z5078 u86 86),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2376,(R Z5812 u124 124),Z2376,Z2376⟩,⟨Z3229,(R (R (R (R Z6866 u40 40) u68 68) u104 104) u116 116),Z3229,Z3229⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4378 u90 90) u96 96),(R Z7486 u116 116),(R u65 Z447 65)⟩,⟨Z1812,(R (R (R Z5341 u86 86) u91 91) u96 96),Z1812,Z1812⟩,⟨(R u49 Z2546 49),Z6120,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3418,(R (R (R Z6985 u30 30) u40 40) u104 104),Z3418,Z3418⟩⟩,⟨⟨Z711,(R (R Z4546 u96 96) u124 124),(R Z7726 u30 30),Z711⟩,⟨(R Z1973 u104 104),(R (R Z5533 u90 90) u96 96),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R Z2803 u86 86),(R Z6518 u30 30),(R Z2803 u86 86),(R Z2803 u86 86)⟩,⟨Z3647,(R (R Z7075 u40 40) u104 104),Z3647,Z3647⟩⟩⟩,⟨⟨⟨Z35,Z3883,(R Z7225 u82 82),Z35⟩,⟨(R Z1074 u86 86),(R Z4817 u90 90),Z7838,(R Z1074 u86 86)⟩,⟨(R Z2267 u12 12),(R (R Z5723 u96 96) u124 124),(R Z2267 u12 12),(R Z2267 u12 12)⟩,⟨(R u63 Z3125 63),(R Z6746 u68 68),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨Z286,(R Z4254 u86 86),(R Z7366 u83 83),Z286⟩,⟨(R (R Z1550 u86 86) u96 96),(R Z5118 u91 91),(R (R Z1550 u86 86) u96 96),(R (R Z1550 u86 86) u96 96)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z5863,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3254 127),Z6888,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u15 Z525 15),(R Z4420 u90 90),(R (R Z7598 u40 40) u104 104),(R u15 Z525 15)⟩,⟨Z1846,(R Z5373 u86 86),Z1846,Z1846⟩,⟨(R (R Z2645 u83 83) u116 116),(R Z6184 u82 82),(R (R Z2645 u83 83) u116 116),(R (R Z2645 u83 83) u116 116)⟩,⟨Z3495,Z7007,Z3495,Z3495⟩⟩,⟨⟨(R u15 Z730 15),Z4585,(R (R Z7749 u40 40) u104 104),(R u15 Z730 15)⟩,⟨Z2083,(R Z5551 u90 90),Z2083,Z2083⟩,⟨(R u127 Z2849 127),Z6564,(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3701,(R Z7123 u30 30),Z3701,Z3701⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z3998 u91 91),(R (R (R Z7258 u40 40) u82 82) u104 104),(R u1 Z90 1)⟩,⟨(R u88 Z1165 88),(R (R Z4857 u96 96) u124 124),(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨Z2329,(R (R Z5750 u96 96) u124 124),Z2329,Z2329⟩,⟨Z3175,(R Z6787 u68 68),Z3175,Z3175⟩⟩,⟨⟨(R u79 Z328 79),(R Z4290 u86 86),Z7418,(R u79 Z328 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5156,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R Z2501 u104 104),(R (R (R Z6002 u40 40) u68 68) u104 104),(R Z2501 u104 104),(R Z2501 u104 104)⟩,⟨(R u63 Z3272 63),(R Z6908 u82 82),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u15 Z621 15),Z4476,Z7625,(R u15 Z621 15)⟩,⟨Z1906,(R Z5404 u86 86),Z1906,Z1906⟩,⟨(R u113 Z2732 113),Z6298,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3553,Z7029,Z3553,Z3553⟩⟩,⟨⟨(R u79 Z751 79),Z4636,(R Z7766 u116 116),(R u79 Z751 79)⟩,⟨(R u42 Z2139 42),(R (R Z5575 u90 90) u124 124),(R u42 Z2139 42),(R u42 Z2139 42)⟩,⟨(R u49 Z2920 49),(R (R Z6634 u40 40) u104 104),(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3756,Z7144,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4040,(R Z7282 u82 82),(R u1 Z200 1)⟩,⟨(R Z1286 u90 90),Z4880,(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R u42 Z2354 42),Z5778,(R u42 Z2354 42),(R u42 Z2354 42)⟩,⟨Z3213,(R (R Z6838 u30 30) u68 68),Z3213,Z3213⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z4332,Z7451,(R (R Z379 u24 24) u40 40)⟩,⟨(R Z1762 u106 106),(R Z5190 u124 124),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u113 Z2529 113),(R Z6060 u30 30),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3341,Z6936,Z3341,Z3341⟩⟩,⟨⟨Z671,(R Z4516 u96 96),(R (R (R Z7705 u30 30) u40 40) u104 104),Z671⟩,⟨Z1943,(R (R Z5429 u90 90) u124 124),Z1943,Z1943⟩,⟨Z2774,Z6411,Z2774,Z2774⟩,⟨Z3613,(R Z7049 u82 82),Z3613,Z3613⟩⟩,⟨⟨(R u79 (R u76 Z791 76) 79),Z4706,(R Z7795 u116 116),(R u79 (R u76 Z791 76) 79)⟩,⟨(R u42 Z2155 42),(R (R Z5602 u91 91) u96 96),(R u42 Z2155 42),(R u42 Z2155 42)⟩,⟨(R u42 Z2971 42),(R (R Z6652 u40 40) u104 104),(R u42 Z2971 42),(R u42 Z2971 42)⟩,⟨Z3810,Z7165,Z3810,Z3810⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3864,(R Z7198 u82 82),(R u65 Z22 65)⟩,⟨Z1023,(R (R Z4785 u86 86) u90 90),(R (R (R Z7824 u40 40) u104 104) u116 116),Z1023⟩,⟨Z2241,(R Z5709 u96 96),Z2241,Z2241⟩,⟨(R u127 Z3061 127),(R Z6729 u68 68),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z261,Z4158,(R Z7330 u83 83),Z261⟩,⟨Z1481,(R (R Z5086 u86 86) u124 124),Z1481,Z1481⟩,⟨Z2383,Z5825,Z2383,Z2383⟩,⟨(R u63 Z3235 63),(R (R Z6871 u68 68) u116 116),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z455,(R Z4385 u90 90),(R (R (R Z7581 u30 30) u40 40) u104 104),Z455⟩,⟨Z1817,(R (R (R Z5350 u86 86) u91 91) u124 124),Z1817,Z1817⟩,⟨(R u49 Z2550 49),Z6138,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3456,(R (R Z6989 u30 30) u116 116),Z3456,Z3456⟩⟩,⟨⟨Z715,Z4554,(R (R Z7731 u30 30) u116 116),Z715⟩,⟨Z1977,(R (R Z5538 u90 90) u96 96),Z1977,Z1977⟩,⟨(R u63 Z2808 63),(R Z6532 u30 30),(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3665,Z7080,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3903,(R (R Z7243 u30 30) u82 82),(R u1 Z39 1)⟩,⟨Z1086,(R (R Z4824 u90 90) u124 124),Z7844,Z1086⟩,⟨(R u76 Z2286 76),(R (R Z5730 u96 96) u124 124),(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨(R u63 Z3137 63),(R (R (R Z6753 u30 30) u68 68) u82 82),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨Z295,(R (R Z4262 u86 86) u91 91),(R (R (R Z7378 u40 40) u83 83) u104 104),Z295⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5140 u96 96),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z5869 u124 124),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3259 127),(R (R Z6894 u40 40) u104 104),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),(R Z4432 u91 91),Z7604,(R u79 (R u76 Z545 76) 79)⟩,⟨(R (R (R Z1869 u68 68) u104 104) u116 116),(R Z5378 u86 86),(R (R (R Z1869 u68 68) u104 104) u116 116),(R (R (R Z1869 u68 68) u104 104) u116 116)⟩,⟨Z2664,(R Z6196 u82 82),Z2664,Z2664⟩,⟨Z3505,Z7015,Z3505,Z3505⟩⟩,⟨⟨(R u15 Z738 15),Z4592,(R (R Z7753 u40 40) u104 104),(R u15 Z738 15)⟩,⟨(R u42 Z2089 42),(R Z5556 u90 90),(R u42 Z2089 42),(R u42 Z2089 42)⟩,⟨Z2859,(R (R Z6603 u40 40) u104 104),Z2859,Z2859⟩,⟨Z3719,(R Z7127 u30 30),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4008 u96 96),(R Z7264 u82 82),(R u65 Z127 65)⟩,⟨(R u88 (R u84 Z1215 84) 88),Z4863,(R u88 (R u84 Z1215 84) 88),(R u88 (R u84 Z1215 84) 88)⟩,⟨Z2341,Z5756,Z2341,Z2341⟩,⟨Z3194,(R Z6809 u68 68),Z3194,Z3194⟩⟩,⟨⟨(R u79 Z340 79),(R Z4300 u86 86),(R Z7434 u30 30),(R u79 Z340 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5161,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R Z2505 u104 104),(R (R Z6018 u68 68) u116 116),(R Z2505 u104 104),(R Z2505 u104 104)⟩,⟨(R u127 Z3293 127),(R (R Z6914 u82 82) u116 116),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u15 Z632 15),Z4484,(R Z7631 u116 116),(R u15 Z632 15)⟩,⟨Z1920,(R Z5409 u86 86),Z1920,Z1920⟩,⟨(R u113 Z2743 113),(R (R Z6322 u40 40) u104 104),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3566,Z7033,Z3566,Z3566⟩⟩,⟨⟨(R u79 Z757 79),Z4646,(R (R Z7776 u40 40) u104 104),(R u79 Z757 79)⟩,⟨(R u42 Z2143 42),(R (R Z5579 u90 90) u124 124),(R u42 Z2143 42),(R u42 Z2143 42)⟩,⟨(R u113 Z2943 113),(R (R Z6638 u40 40) u104 104),(R u113 Z2943 113),(R u113 Z2943 113)⟩,⟨Z3761,(R (R Z7152 u40 40) u104 104),Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z4126 u86 86),(R Z7286 u82 82),(R u65 Z221 65)⟩,⟨Z1308,Z4894,Z1308,Z1308⟩,⟨Z2358,Z5782,Z2358,Z2358⟩,⟨Z3217,(R Z6843 u68 68),Z3217,Z3217⟩⟩,⟨⟨Z406,Z4340,(R (R Z7461 u40 40) u104 104),Z406⟩,⟨Z1786,(R (R (R Z5327 u86 86) u90 90) u91 91),Z1786,Z1786⟩,⟨(R u113 Z2533 113),(R (R Z6076 u40 40) u104 104),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3357,Z6942,Z3357,Z3357⟩⟩,⟨⟨(R Z694 u30 30),(R Z4520 u96 96),(R (R (R Z7713 u30 30) u40 40) u104 104),(R Z694 u30 30)⟩,⟨Z1955,Z5472,Z1955,Z1955⟩,⟨Z2778,Z6428,Z2778,Z2778⟩,⟨Z3617,(R Z7053 u83 83),Z3617,Z3617⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z4716 u124 124),(R (R Z7799 u40 40) u104 104),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2210,(R (R Z5607 u91 91) u96 96),Z2210,Z2210⟩,⟨(R u42 Z2981 42),Z6668,(R u42 Z2981 42),(R u42 Z2981 42)⟩,⟨Z3823,Z7169,Z3823,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3874,(R Z7217 u82 82),(R u65 Z26 65)⟩,⟨Z1046,(R Z4790 u86 86),(R (R Z7828 u40 40) u104 104),Z1046⟩,⟨(R u42 Z2245 42),(R Z5714 u96 96),(R u42 Z2245 42),(R u42 Z2245 42)⟩,⟨Z3085,(R Z6735 u68 68),Z3085,Z3085⟩⟩,⟨⟨Z266,Z4172,(R (R Z7349 u30 30) u83 83),Z266⟩,⟨Z1495,(R Z5105 u90 90),Z1495,Z1495⟩,⟨Z2390,(R Z5835 u124 124),Z2390,Z2390⟩,⟨(R u63 Z3244 63),(R Z6877 u68 68),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u42 Z478 42),(R Z4392 u90 90),(R Z7586 u30 30),(R u42 Z478 42)⟩,⟨Z1822,(R (R Z5364 u86 86) u96 96),Z1822,Z1822⟩,⟨(R u113 Z2575 113),Z6146,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3463,(R (R Z6994 u40 40) u104 104),Z3463,Z3463⟩⟩,⟨⟨Z719,Z4568,Z7736,Z719⟩,⟨Z2015,(R Z5542 u90 90),Z2015,Z2015⟩,⟨(R u63 Z2821 63),(R (R Z6542 u40 40) u104 104),(R u63 Z2821 63),(R u63 Z2821 63)⟩,⟨Z3677,Z7098,Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3954,(R (R Z7247 u30 30) u82 82),(R u1 Z43 1)⟩,⟨(R (R Z1100 u24 24) u30 30),(R (R Z4836 u91 91) u124 124),Z7848,(R (R Z1100 u24 24) u30 30)⟩,⟨Z2303,(R Z5742 u96 96),Z2303,Z2303⟩,⟨(R u127 Z3152 127),(R (R Z6759 u68 68) u82 82),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R Z299 u86 86),(R (R Z4271 u86 86) u96 96),(R (R (R Z7382 u40 40) u83 83) u104 104),(R Z299 u86 86)⟩,⟨(R (R (R Z1627 u24 24) u28 28) u30 30),(R Z5145 u96 96),(R (R (R Z1627 u24 24) u28 28) u30 30),(R (R (R Z1627 u24 24) u28 28) u30 30)⟩,⟨Z2454,(R Z5954 u68 68),Z2454,Z2454⟩,⟨Z3264,(R Z6898 u116 116),Z3264,Z3264⟩⟩,⟨⟨(R u76 Z595 76),(R Z4452 u91 91),(R (R Z7612 u40 40) u104 104),(R u76 Z595 76)⟩,⟨Z1892,(R Z5382 u86 86),Z1892,Z1892⟩,⟨(R Z2672 u20 20),(R Z6212 u82 82),(R Z2672 u20 20),(R Z2672 u20 20)⟩,⟨Z3527,(R (R (R Z7019 u40 40) u104 104) u116 116),Z3527,Z3527⟩⟩,⟨⟨(R u79 Z743 79),Z4608,Z7758,(R u79 Z743 79)⟩,⟨Z2128,(R Z5561 u90 90),Z2128,Z2128⟩,⟨(R (R Z2882 u24 24) u40 40),Z6614,(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩,⟨Z3733,Z7131,Z3733,Z3733⟩⟩⟩,⟨⟨⟨Z154,Z4018,(R (R (R Z7273 u40 40) u82 82) u104 104),Z154⟩,⟨Z1235,Z4867,Z1235,Z1235⟩,⟨Z2345,Z5760,Z2345,Z2345⟩,⟨(R Z3201 u30 30),(R Z6816 u68 68),(R Z3201 u30 30),(R Z3201 u30 30)⟩⟩,⟨⟨(R u79 Z346 79),(R Z4310 u86 86),(R Z7439 u30 30),(R u79 Z346 79)⟩,⟨Z1735,Z5167,Z1735,Z1735⟩,⟨(R u49 Z2514 49),(R Z6028 u68 68),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3318,(R Z6919 u83 83),Z3318,Z3318⟩⟩,⟨⟨(R u79 Z647 79),Z4498,(R Z7691 u30 30),(R u79 Z647 79)⟩,⟨Z1929,(R (R Z5413 u86 86) u124 124),Z1929,Z1929⟩,⟨Z2755,Z6336,Z2755,Z2755⟩,⟨Z3578,(R (R Z7037 u82 82) u83 83),Z3578,Z3578⟩⟩,⟨⟨(R u15 Z762 15),Z4684,(R (R Z7780 u40 40) u104 104),(R u15 Z762 15)⟩,⟨(R u42 Z2147 42),(R Z5583 u90 90),(R u42 Z2147 42),(R u42 Z2147 42)⟩,⟨(R u113 Z2953 113),(R (R (R Z6642 u40 40) u104 104) u116 116),(R u113 Z2953 113),(R u113 Z2953 113)⟩,⟨Z3765,(R (R Z7156 u40 40) u104 104),Z3765,Z3765⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z4134 u90 90),(R (R Z7290 u82 82) u116 116),(R u65 Z232 65)⟩,⟨Z1356,Z4898,Z1356,Z1356⟩,⟨Z2362,(R Z5786 u124 124),Z2362,Z2362⟩,⟨Z3221,(R (R (R Z6849 u40 40) u68 68) u104 104),Z3221,Z3221⟩⟩,⟨⟨(R u1 Z415 1),Z4354,(R (R Z7470 u40 40) u104 104),(R u1 Z415 1)⟩,⟨Z1796,(R (R Z5331 u86 86) u90 90),Z1796,Z1796⟩,⟨(R u113 Z2537 113),(R Z6090 u116 116),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3378,Z6961,Z3378,Z3378⟩⟩,⟨⟨Z702,(R Z4534 u96 96),(R (R (R Z7717 u30 30) u40 40) u104 104),Z702⟩,⟨Z1959,(R (R Z5517 u90 90) u91 91),Z1959,Z1959⟩,⟨Z2787,Z6448,Z2787,Z2787⟩,⟨Z3632,(R Z7062 u83 83),Z3632,Z3632⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z4724 u124 124),Z7804,(R u113 (R u65 Z857 65) 113)⟩,⟨Z2217,(R Z5639 u91 91),Z2217,Z2217⟩,⟨(R (R Z3013 u90 90) u124 124),Z6694,(R (R Z3013 u90 90) u124 124),(R (R Z3013 u90 90) u124 124)⟩,⟨Z3829,(R (R Z7173 u82 82) u83 83),Z3829,Z3829⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3854,(R (R Z7187 u82 82) u83 83),(R u1 Z8 1)⟩,⟨(R Z887 u20 20),(R Z4752 u86 86),Z7817,(R Z887 u20 20)⟩,⟨Z2229,(R Z5657 u96 96),Z2229,Z2229⟩,⟨Z3018,(R (R Z6714 u68 68) u82 82),Z3018,Z3018⟩⟩,⟨⟨Z244,(R Z4145 u96 96),(R Z7305 u83 83),Z244⟩,⟨Z1465,(R (R Z5074 u86 86) u90 90),Z1465,Z1465⟩,⟨(R u42 Z2367 42),(R Z5805 u124 124),(R u42 Z2367 42),(R u42 Z2367 42)⟩,⟨Z3226,(R (R (R Z6863 u40 40) u68 68) u104 104),Z3226,Z3226⟩⟩,⟨⟨(R u65 Z440 65),Z4366,Z7481,(R u65 Z440 65)⟩,⟨Z1808,(R (R Z5337 u86 86) u90 90),Z1808,Z1808⟩,⟨(R u49 Z2543 49),(R Z6104 u82 82),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3397,(R Z6968 u116 116),Z3397,Z3397⟩⟩,⟨⟨Z707,(R Z4540 u96 96),(R Z7723 u30 30),Z707⟩,⟨Z1970,(R Z5528 u90 90),Z1970,Z1970⟩,⟨Z2800,(R (R (R Z6508 u30 30) u40 40) u104 104),Z2800,Z2800⟩,⟨Z3642,Z7069,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3880,(R Z7222 u82 82),(R u65 Z31 65)⟩,⟨(R Z1070 u86 86),(R (R Z4797 u86 86) u124 124),Z7833,(R Z1070 u86 86)⟩,⟨(R u42 Z2254 42),(R Z5720 u96 96),(R u42 Z2254 42),(R u42 Z2254 42)⟩,⟨(R Z3096 u28 28),(R Z6742 u68 68),(R Z3096 u28 28),(R Z3096 u28 28)⟩⟩,⟨⟨Z277,(R Z4184 u124 124),(R Z7357 u83 83),Z277⟩,⟨(R (R (R Z1547 u86 86) u90 90) u96 96),(R Z5112 u90 90),(R (R (R Z1547 u86 86) u90 90) u96 96),(R (R (R Z1547 u86 86) u90 90) u96 96)⟩,⟨Z2398,(R Z5858 u124 124),Z2398,Z2398⟩,⟨(R u127 Z3251 127),(R Z6884 u82 82),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R (R Z510 u90 90) u106 106),(R Z4408 u90 90),Z7595,(R (R Z510 u90 90) u106 106)⟩,⟨Z1833,(R (R Z5370 u86 86) u96 96),Z1833,Z1833⟩,⟨(R u49 Z2610 49),Z6162,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3489,Z6999,Z3489,Z3489⟩⟩,⟨⟨(R u15 Z726 15),(R Z4581 u124 124),Z7746,(R u15 Z726 15)⟩,⟨(R Z2027 u104 104),(R Z5548 u90 90),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u127 Z2841 127),Z6552,(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3686,(R Z7118 u30 30),Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3990,(R (R Z7254 u82 82) u116 116),(R u65 Z70 65)⟩,⟨(R Z1154 u24 24),(R Z4853 u96 96),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2326,(R Z5747 u96 96),Z2326,Z2326⟩,⟨(R u127 Z3164 127),(R (R (R (R Z6772 u40 40) u68 68) u83 83) u104 104),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u15 Z309 15),(R Z4280 u86 86),(R (R Z7396 u83 83) u116 116),(R u15 Z309 15)⟩,⟨Z1659,Z5153,Z1659,Z1659⟩,⟨(R Z2479 u40 40),(R Z5980 u68 68),(R Z2479 u40 40),(R Z2479 u40 40)⟩,⟨(R u63 Z3269 63),(R Z6904 u82 82),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u92 (R u76 Z610 76) 92),(R Z4468 u91 91),(R (R Z7617 u40 40) u104 104),(R u92 (R u76 Z610 76) 92)⟩,⟨Z1899,(R (R Z5388 u86 86) u124 124),Z1899,Z1899⟩,⟨(R u49 Z2719 49),(R (R Z6252 u30 30) u83 83),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3540,Z7026,Z3540,Z3540⟩⟩,⟨⟨(R u79 Z748 79),Z4630,(R Z7763 u116 116),(R u79 Z748 79)⟩,⟨Z2135,(R Z5572 u90 90),Z2135,Z2135⟩,⟨(R u88 Z2900 88),(R (R Z6631 u40 40) u104 104),(R u88 Z2900 88),(R u88 Z2900 88)⟩,⟨Z3742,Z7136,Z3742,Z3742⟩⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u20 20),Z4034,(R Z7278 u82 82),(R (R Z166 u12 12) u20 20)⟩,⟨(R (R Z1282 u90 90) u91 91),Z4877,(R (R Z1282 u90 90) u91 91),(R (R Z1282 u90 90) u91 91)⟩,⟨Z2351,Z5775,Z2351,Z2351⟩,⟨Z3210,(R (R Z6834 u30 30) u68 68),Z3210,Z3210⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z4322,(R (R Z7446 u40 40) u104 104),(R (R Z376 u24 24) u40 40)⟩,⟨(R Z1759 u106 106),Z5186,(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u113 Z2526 113),Z6050,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3326,(R Z6930 u83 83),Z3326,Z3326⟩⟩,⟨⟨(R u79 Z659 79),Z4510,(R Z7696 u30 30),(R u79 Z659 79)⟩,⟨Z1934,(R (R Z5420 u90 90) u96 96),Z1934,Z1934⟩,⟨Z2768,(R Z6406 u30 30),Z2768,Z2768⟩,⟨Z3594,(R (R (R Z7046 u40 40) u82 82) u104 104),Z3594,Z3594⟩⟩,⟨⟨(R u79 Z786 79),Z4698,(R Z7788 u116 116),(R u79 Z786 79)⟩,⟨(R u42 Z2152 42),(R (R Z5598 u91 91) u96 96),(R u42 Z2152 42),(R u42 Z2152 42)⟩,⟨Z2965,(R (R Z6649 u40 40) u104 104),Z2965,Z2965⟩,⟨Z3794,Z7162,Z3794,Z3794⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3861,(R Z7193 u82 82),(R u65 Z19 65)⟩,⟨Z937,Z4759,(R (R Z7821 u40 40) u104 104),Z937⟩,⟨Z2237,Z5668,Z2237,Z2237⟩,⟨(R u63 Z3025 63),(R Z6721 u68 68),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z251,Z4152,(R (R (R Z7325 u40 40) u83 83) u104 104),Z251⟩,⟨Z1478,(R Z5083 u86 86),Z1478,Z1478⟩,⟨Z2377,Z5813,Z2377,Z2377⟩,⟨(R u63 Z3232 63),(R (R (R Z6867 u40 40) u68 68) u104 104),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4381 u90 90),(R Z7487 u116 116),(R u65 Z449 65)⟩,⟨Z1813,(R (R Z5342 u86 86) u91 91),Z1813,Z1813⟩,⟨(R u49 Z2547 49),(R Z6126 u30 30),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3452,(R Z6986 u30 30),Z3452,Z3452⟩⟩,⟨⟨Z712,(R (R Z4548 u96 96) u124 124),(R (R Z7727 u30 30) u116 116),Z712⟩,⟨(R Z1974 u104 104),(R (R Z5534 u90 90) u96 96),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R Z2804 u86 86),(R Z6520 u30 30),(R Z2804 u86 86),(R Z2804 u86 86)⟩,⟨Z3649,Z7077,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3884,(R (R Z7238 u30 30) u82 82),(R u1 Z36 1)⟩,⟨Z1075,(R Z4818 u90 90),Z7839,Z1075⟩,⟨Z2273,(R Z5724 u96 96),Z2273,Z2273⟩,⟨(R u63 Z3126 63),(R Z6747 u68 68),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨Z288,(R Z4256 u86 86),(R Z7368 u83 83),Z288⟩,⟨(R (R (R Z1552 u86 86) u90 90) u96 96),Z5128,(R (R (R Z1552 u86 86) u90 90) u96 96),(R (R (R Z1552 u86 86) u90 90) u96 96)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z5864 u124 124),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3255 127),(R Z6890 u30 30),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4424 u91 91),Z7600,(R u15 Z531 15)⟩,⟨(R (R Z1866 u68 68) u104 104),(R Z5374 u86 86),(R (R Z1866 u68 68) u104 104),(R (R Z1866 u68 68) u104 104)⟩,⟨Z2652,(R (R Z6190 u30 30) u82 82),Z2652,Z2652⟩,⟨Z3496,(R (R Z7009 u40 40) u104 104),Z3496,Z3496⟩⟩,⟨⟨(R u15 Z731 15),Z4587,(R (R Z7750 u40 40) u104 104),(R u15 Z731 15)⟩,⟨(R u42 Z2084 42),(R Z5553 u90 90),(R u42 Z2084 42),(R u42 Z2084 42)⟩,⟨(R u127 Z2850 127),(R (R Z6574 u40 40) u104 104),(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3703,(R Z7124 u30 30),Z3703,Z3703⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4000 u91 91),(R Z7260 u82 82),(R u1 Z91 1)⟩,⟨Z1171,Z4859,Z1171,Z1171⟩,⟨Z2330,(R Z5751 u96 96),Z2330,Z2330⟩,⟨Z3177,(R Z6791 u68 68),Z3177,Z3177⟩⟩,⟨⟨(R u79 Z331 79),(R Z4294 u86 86),Z7419,(R u79 Z331 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5157,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R Z2502 u104 104),(R (R (R Z6003 u40 40) u68 68) u104 104),(R Z2502 u104 104),(R Z2502 u104 104)⟩,⟨(R u63 Z3273 63),(R (R (R Z6910 u40 40) u82 82) u104 104),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u15 Z622 15),Z4478,Z7626,(R u15 Z622 15)⟩,⟨Z1912,(R Z5405 u86 86),Z1912,Z1912⟩,⟨(R u113 Z2733 113),(R Z6306 u30 30),(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3561,Z7030,Z3561,Z3561⟩⟩,⟨⟨(R u79 Z752 79),Z4638,(R Z7767 u116 116),(R u79 Z752 79)⟩,⟨(R u42 Z2140 42),(R Z5576 u90 90),(R u42 Z2140 42),(R u42 Z2140 42)⟩,⟨(R u49 Z2921 49),(R (R Z6635 u40 40) u104 104),(R u49 Z2921 49),(R u49 Z2921 49)⟩,⟨Z3758,(R (R Z7145 u40 40) u104 104),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),(R Z4044 u124 124),(R Z7283 u82 82),(R u1 Z201 1)⟩,⟨Z1296,(R Z4881 u124 124),Z1296,Z1296⟩,⟨(R u42 Z2355 42),Z5779,(R u42 Z2355 42),(R u42 Z2355 42)⟩,⟨Z3214,(R Z6839 u68 68),Z3214,Z3214⟩⟩,⟨⟨(R u88 Z382 88),Z4334,Z7452,(R u88 Z382 88)⟩,⟨(R Z1763 u106 106),(R Z5192 u124 124),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u113 Z2530 113),Z6064,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3351,Z6937,Z3351,Z3351⟩⟩,⟨⟨Z689,(R Z4517 u96 96),(R Z7710 u30 30),Z689⟩,⟨Z1944,(R Z5455 u96 96),Z1944,Z1944⟩,⟨Z2775,Z6418,Z2775,Z2775⟩,⟨Z3614,(R (R Z7050 u82 82) u116 116),Z3614,Z3614⟩⟩,⟨⟨(R u79 Z793 79),Z4708,Z7796,(R u79 Z793 79)⟩,⟨(R u42 Z2156 42),(R (R Z5604 u91 91) u96 96),(R u42 Z2156 42),(R u42 Z2156 42)⟩,⟨(R u42 Z2977 42),Z6656,(R u42 Z2977 42),(R u42 Z2977 42)⟩,⟨Z3811,Z7166,Z3811,Z3811⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3866,(R (R Z7199 u82 82) u116 116),(R u65 Z23 65)⟩,⟨Z1025,(R (R Z4786 u86 86) u91 91),(R (R Z7825 u40 40) u104 104),Z1025⟩,⟨Z2242,(R Z5711 u96 96),Z2242,Z2242⟩,⟨(R (R Z3068 u91 91) u124 124),(R Z6730 u68 68),(R (R Z3068 u91 91) u124 124),(R (R Z3068 u91 91) u124 124)⟩⟩,⟨⟨Z262,Z4160,(R (R Z7343 u30 30) u83 83),Z262⟩,⟨Z1482,(R Z5087 u86 86),Z1482,Z1482⟩,⟨Z2384,Z5828,Z2384,Z2384⟩,⟨(R u63 Z3237 63),(R Z6873 u68 68),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z459,(R Z4386 u90 90),(R Z7583 u30 30),Z459⟩,⟨Z1818,(R Z5353 u86 86),Z1818,Z1818⟩,⟨(R u49 Z2551 49),(R (R Z6142 u40 40) u104 104),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3458,(R Z6990 u30 30),Z3458,Z3458⟩⟩,⟨⟨Z716,Z4556,(R Z7732 u30 30),Z716⟩,⟨Z1989,(R (R Z5539 u90 90) u96 96),Z1989,Z1989⟩,⟨(R u63 Z2811 63),Z6539,(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3668,Z7081,Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z3911 u86 86),(R (R Z7244 u30 30) u82 82),(R u1 Z40 1)⟩,⟨Z1095,(R Z4825 u90 90),Z7845,Z1095⟩,⟨(R (R Z2289 u106 106) u124 124),(R Z5739 u96 96),(R (R Z2289 u106 106) u124 124),(R (R Z2289 u106 106) u124 124)⟩,⟨(R u63 Z3139 63),(R (R Z6754 u68 68) u82 82),(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨(R Z296 u86 86),(R Z4266 u86 86),(R (R (R Z7379 u40 40) u83 83) u104 104),(R Z296 u86 86)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5142 u96 96),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z5870,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3260 127),Z6895,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4436 u91 91),(R (R Z7605 u40 40) u104 104),(R u79 Z551 79)⟩,⟨(R (R (R Z1870 u68 68) u104 104) u116 116),(R Z5379 u86 86),(R (R (R Z1870 u68 68) u104 104) u116 116),(R (R (R Z1870 u68 68) u104 104) u116 116)⟩,⟨(R Z2669 u20 20),(R (R (R Z6206 u40 40) u82 82) u104 104),(R Z2669 u20 20),(R Z2669 u20 20)⟩,⟨Z3517,(R (R Z7016 u40 40) u104 104),Z3517,Z3517⟩⟩,⟨⟨(R u15 Z739 15),Z4600,Z7754,(R u15 Z739 15)⟩,⟨Z2099,(R (R Z5557 u90 90) u124 124),Z2099,Z2099⟩,⟨Z2860,(R (R Z6604 u40 40) u104 104),Z2860,Z2860⟩,⟨Z3721,Z7128,Z3721,Z3721⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4012,(R (R (R Z7265 u40 40) u82 82) u104 104),(R u65 Z129 65)⟩,⟨(R u88 Z1218 88),Z4864,(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨Z2342,Z5757,Z2342,Z2342⟩,⟨Z3198,(R (R (R Z6811 u40 40) u68 68) u104 104),Z3198,Z3198⟩⟩,⟨⟨(R u79 Z341 79),(R Z4302 u86 86),(R Z7436 u30 30),(R u79 Z341 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5162,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2509 49),(R (R Z6019 u68 68) u116 116),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3298 127),(R Z6915 u82 82),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u15 Z634 15),Z4492,Z7632,(R u15 Z634 15)⟩,⟨Z1922,(R (R Z5410 u86 86) u124 124),Z1922,Z1922⟩,⟨(R u113 Z2744 113),(R (R Z6323 u40 40) u104 104),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3572,(R Z7034 u116 116),Z3572,Z3572⟩⟩,⟨⟨Z758,Z4648,(R (R Z7777 u40 40) u104 104),Z758⟩,⟨(R u42 Z2144 42),(R Z5580 u90 90),(R u42 Z2144 42),(R u42 Z2144 42)⟩,⟨(R u113 Z2946 113),(R (R Z6639 u40 40) u104 104),(R u113 Z2946 113),(R u113 Z2946 113)⟩,⟨Z3762,(R (R Z7153 u40 40) u104 104),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z4128 u86 86),(R (R Z7287 u82 82) u116 116),(R u65 Z225 65)⟩,⟨(R (R Z1310 u28 28) u30 30),Z4895,(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R u42 Z2359 42),Z5783,(R u42 Z2359 42),(R u42 Z2359 42)⟩,⟨Z3218,(R Z6844 u68 68),Z3218,Z3218⟩⟩,⟨⟨(R u1 Z408 1),Z4348,Z7467,(R u1 Z408 1)⟩,⟨Z1787,(R (R Z5328 u86 86) u90 90),Z1787,Z1787⟩,⟨(R u113 Z2534 113),Z6080,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3359,(R Z6943 u116 116),Z3359,Z3359⟩⟩,⟨⟨(R Z695 u30 30),(R Z4522 u96 96),(R (R (R Z7714 u30 30) u40 40) u104 104),(R Z695 u30 30)⟩,⟨Z1956,(R (R (R Z5510 u90 90) u91 91) u96 96),Z1956,Z1956⟩,⟨Z2779,Z6432,Z2779,Z2779⟩,⟨Z3618,(R Z7055 u83 83),Z3618,Z3618⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z4718,(R (R (R Z7800 u40 40) u104 104) u116 116),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2212,(R Z5613 u91 91),Z2212,Z2212⟩,⟨(R u42 Z2984 42),Z6672,(R u42 Z2984 42),(R u42 Z2984 42)⟩,⟨Z3826,(R Z7170 u116 116),Z3826,Z3826⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3875,(R Z7218 u82 82),(R u65 Z27 65)⟩,⟨Z1048,(R Z4791 u86 86),(R (R Z7829 u40 40) u104 104),Z1048⟩,⟨Z2247,(R (R Z5715 u96 96) u124 124),Z2247,Z2247⟩,⟨Z3092,(R (R Z6737 u30 30) u68 68),Z3092,Z3092⟩⟩,⟨⟨Z267,Z4174,(R (R Z7351 u30 30) u83 83),Z267⟩,⟨Z1496,(R Z5107 u90 90),Z1496,Z1496⟩,⟨Z2394,Z5836,Z2394,Z2394⟩,⟨(R u63 Z3247 63),(R Z6879 u68 68),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u42 Z479 42),(R Z4398 u90 90),(R Z7587 u30 30),(R u42 Z479 42)⟩,⟨Z1826,(R (R Z5365 u86 86) u96 96),Z1826,Z1826⟩,⟨(R u49 Z2595 49),Z6148,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3464,Z6995,Z3464,Z3464⟩⟩,⟨⟨Z720,Z4572,Z7740,Z720⟩,⟨Z2016,(R Z5543 u90 90),Z2016,Z2016⟩,⟨(R u63 Z2826 63),(R (R Z6543 u40 40) u104 104),(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3680,(R (R Z7100 u40 40) u104 104),Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3978,(R (R (R Z7250 u40 40) u82 82) u104 104),(R u1 Z44 1)⟩,⟨Z1129,Z4839,(R Z7849 u116 116),Z1129⟩,⟨Z2304,(R Z5743 u96 96),Z2304,Z2304⟩,⟨(R u127 Z3153 127),(R (R Z6760 u68 68) u82 82),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z300,(R (R Z4272 u86 86) u96 96),(R Z7387 u83 83),Z300⟩,⟨(R (R (R Z1628 u24 24) u28 28) u30 30),(R (R Z5146 u96 96) u124 124),(R (R (R Z1628 u24 24) u28 28) u30 30),(R (R (R Z1628 u24 24) u28 28) u30 30)⟩,⟨(R Z2475 u40 40),(R Z5958 u68 68),(R Z2475 u40 40),(R Z2475 u40 40)⟩,⟨(R u63 Z3265 63),Z6899,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u92 (R u76 Z601 76) 92),(R Z4454 u91 91),(R (R Z7613 u40 40) u104 104),(R u92 (R u76 Z601 76) 92)⟩,⟨Z1893,(R Z5384 u86 86),Z1893,Z1893⟩,⟨(R Z2673 u20 20),(R Z6216 u82 82),(R Z2673 u20 20),(R Z2673 u20 20)⟩,⟨Z3528,(R (R Z7020 u40 40) u104 104),Z3528,Z3528⟩⟩,⟨⟨(R u79 Z744 79),Z4612,Z7759,(R u79 Z744 79)⟩,⟨(R Z2130 u106 106),(R Z5562 u90 90),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R (R Z2883 u24 24) u40 40),Z6616,(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩,⟨Z3735,Z7132,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),Z4020,(R (R (R Z7274 u40 40) u82 82) u104 104),(R (R Z162 u12 12) u20 20)⟩,⟨Z1236,Z4871,Z1236,Z1236⟩,⟨Z2347,Z5762,Z2347,Z2347⟩,⟨(R Z3202 u30 30),(R Z6817 u68 68),(R Z3202 u30 30),(R Z3202 u30 30)⟩⟩,⟨⟨Z349,(R Z4312 u86 86),(R Z7440 u30 30),Z349⟩,⟨Z1750,Z5168,Z1750,Z1750⟩,⟨(R u49 Z2515 49),Z6030,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3319,(R (R Z6921 u30 30) u83 83),Z3319,Z3319⟩⟩,⟨⟨(R u79 Z648 79),Z4500,(R Z7692 u30 30),(R u79 Z648 79)⟩,⟨Z1930,(R Z5414 u86 86),Z1930,Z1930⟩,⟨Z2756,(R Z6338 u116 116),Z2756,Z2756⟩,⟨Z3579,(R Z7038 u82 82),Z3579,Z3579⟩⟩,⟨⟨(R u15 Z766 15),(R Z4688 u124 124),(R (R Z7781 u40 40) u104 104),(R u15 Z766 15)⟩,⟨(R u42 Z2148 42),(R (R Z5584 u90 90) u124 124),(R u42 Z2148 42),(R u42 Z2148 42)⟩,⟨(R u113 Z2955 113),(R (R (R Z6643 u40 40) u104 104) u116 116),(R u113 Z2955 113),(R u113 Z2955 113)⟩,⟨Z3767,(R (R Z7157 u40 40) u104 104),Z3767,Z3767⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z4136 u90 90),(R (R Z7291 u82 82) u116 116),(R u65 Z233 65)⟩,⟨Z1361,(R Z4899 u124 124),Z1361,Z1361⟩,⟨Z2363,Z5787,Z2363,Z2363⟩,⟨Z3222,(R Z6850 u68 68),Z3222,Z3222⟩⟩,⟨⟨(R u1 Z423 1),Z4356,(R (R (R Z7471 u40 40) u104 104) u116 116),(R u1 Z423 1)⟩,⟨Z1798,(R (R Z5332 u86 86) u90 90),Z1798,Z1798⟩,⟨(R u113 Z2538 113),Z6094,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3380,(R (R Z6964 u40 40) u104 104),Z3380,Z3380⟩⟩,⟨⟨Z703,(R Z4536 u96 96),(R Z7718 u30 30),Z703⟩,⟨Z1960,(R (R Z5518 u90 90) u91 91),Z1960,Z1960⟩,⟨Z2790,(R Z6496 u30 30),Z2790,Z2790⟩,⟨Z3633,(R Z7063 u83 83),Z3633,Z3633⟩⟩,⟨⟨Z881,Z4726,Z7811,Z881⟩,⟨Z2218,(R Z5647 u91 91),Z2218,Z2218⟩,⟨(R (R (R Z3014 u90 90) u106 106) u124 124),Z6696,(R (R (R Z3014 u90 90) u106 106) u124 124),(R (R (R Z3014 u90 90) u106 106) u124 124)⟩,⟨Z3830,(R (R (R Z7177 u30 30) u82 82) u83 83),Z3830,Z3830⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3858,(R Z7189 u82 82),(R u1 Z12 1)⟩,⟨(R Z888 u20 20),(R Z4754 u90 90),(R (R Z7818 u40 40) u104 104),(R Z888 u20 20)⟩,⟨Z2230,(R Z5659 u96 96),Z2230,Z2230⟩,⟨(R u63 Z3019 63),(R Z6716 u68 68),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨Z247,(R Z4146 u96 96),(R Z7306 u83 83),Z247⟩,⟨(R Z1469 u30 30),(R (R Z5075 u86 86) u91 91),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2368,Z5807,Z2368,Z2368⟩,⟨Z3227,(R (R (R Z6864 u40 40) u68 68) u104 104),Z3227,Z3227⟩⟩,⟨⟨(R u65 Z441 65),Z4368,Z7484,(R u65 Z441 65)⟩,⟨Z1809,(R (R (R Z5338 u86 86) u90 90) u124 124),Z1809,Z1809⟩,⟨(R u49 Z2544 49),Z6110,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3399,(R Z6982 u30 30),Z3399,Z3399⟩⟩,⟨⟨Z708,(R Z4542 u96 96),(R (R Z7724 u30 30) u116 116),Z708⟩,⟨(R Z1971 u104 104),(R (R Z5530 u90 90) u124 124),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R Z2801 u86 86),(R Z6512 u30 30),(R Z2801 u86 86),(R Z2801 u86 86)⟩,⟨Z3644,(R Z7071 u30 30),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3881,(R Z7223 u82 82),(R u65 Z32 65)⟩,⟨(R Z1071 u86 86),(R (R Z4815 u90 90) u96 96),(R Z7834 u116 116),(R Z1071 u86 86)⟩,⟨(R u42 Z2256 42),(R Z5721 u96 96),(R u42 Z2256 42),(R u42 Z2256 42)⟩,⟨(R Z3097 u28 28),(R Z6743 u68 68),(R Z3097 u28 28),(R Z3097 u28 28)⟩⟩,⟨⟨Z282,Z4186,(R Z7361 u83 83),Z282⟩,⟨(R (R (R Z1548 u86 86) u90 90) u96 96),(R (R Z5113 u90 90) u124 124),(R (R (R Z1548 u86 86) u90 90) u96 96),(R (R (R Z1548 u86 86) u90 90) u96 96)⟩,⟨(R Z2399 u106 106),Z5859,(R Z2399 u106 106),(R Z2399 u106 106)⟩,⟨(R u127 Z3252 127),(R Z6885 u83 83),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z512,(R Z4412 u90 90),Z7596,Z512⟩,⟨Z1834,(R (R (R Z5371 u86 86) u96 96) u124 124),Z1834,Z1834⟩,⟨(R u113 Z2632 113),Z6166,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3491,Z7000,Z3491,Z3491⟩⟩,⟨⟨(R u15 Z727 15),(R Z4583 u124 124),Z7747,(R u15 Z727 15)⟩,⟨(R Z2028 u104 104),(R (R Z5549 u90 90) u124 124),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u127 Z2846 127),Z6556,(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3688,(R (R (R Z7121 u30 30) u40 40) u104 104),Z3688,Z3688⟩⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u82 82),Z3992,(R Z7255 u82 82),(R (R Z87 u68 68) u82 82)⟩,⟨(R u88 Z1158 88),(R Z4855 u96 96),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2327,(R (R Z5748 u96 96) u124 124),Z2327,Z2327⟩,⟨(R u127 Z3165 127),(R (R Z6782 u30 30) u68 68),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u15 Z317 15),(R Z4282 u86 86),(R Z7412 u30 30),(R u15 Z317 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5154,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2492,(R (R Z5988 u30 30) u68 68),Z2492,Z2492⟩,⟨(R u63 Z3270 63),(R (R Z6906 u30 30) u82 82),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u76 (R Z613 u68 68) 76),(R Z4470 u96 96),Z7623,(R u76 (R Z613 u68 68) 76)⟩,⟨Z1901,(R Z5394 u86 86),Z1901,Z1901⟩,⟨(R u113 Z2727 113),(R (R (R Z6266 u40 40) u83 83) u104 104),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3542,Z7027,Z3542,Z3542⟩⟩,⟨⟨(R u79 Z749 79),Z4632,Z7764,(R u79 Z749 79)⟩,⟨(R u42 Z2137 42),(R Z5573 u90 90),(R u42 Z2137 42),(R u42 Z2137 42)⟩,⟨(R (R Z2906 u104 104) u116 116),(R (R Z6632 u40 40) u104 104),(R (R Z2906 u104 104) u116 116),(R (R Z2906 u104 104) u116 116)⟩,⟨Z3746,(R (R Z7138 u40 40) u104 104),Z3746,Z3746⟩⟩⟩,⟨⟨⟨(R (R Z167 u12 12) u20 20),Z4036,(R Z7279 u82 82),(R (R Z167 u12 12) u20 20)⟩,⟨(R (R Z1283 u90 90) u91 91),Z4878,(R (R Z1283 u90 90) u91 91),(R (R Z1283 u90 90) u91 91)⟩,⟨Z2352,Z5776,Z2352,Z2352⟩,⟨Z3211,(R (R (R Z6836 u30 30) u68 68) u116 116),Z3211,Z3211⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R Z4326 u96 96),Z7447,(R (R Z377 u24 24) u40 40)⟩,⟨(R Z1760 u106 106),(R Z5188 u124 124),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u113 Z2527 113),Z6052,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3327,Z6933,Z3327,Z3327⟩⟩,⟨⟨(R u79 Z660 79),Z4512,(R (R (R Z7698 u30 30) u40 40) u104 104),(R u79 Z660 79)⟩,⟨Z1941,(R Z5421 u90 90),Z1941,Z1941⟩,⟨Z2769,(R Z6408 u30 30),Z2769,Z2769⟩,⟨Z3595,(R Z7047 u82 82),Z3595,Z3595⟩⟩,⟨⟨(R u79 Z788 79),Z4700,Z7790,(R u79 Z788 79)⟩,⟨(R u42 Z2153 42),(R (R Z5599 u91 91) u96 96),(R u42 Z2153 42),(R u42 Z2153 42)⟩,⟨Z2966,(R (R Z6650 u40 40) u104 104),Z2966,Z2966⟩,⟨Z3799,Z7163,Z3799,Z3799⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3862,(R (R (R Z7195 u40 40) u82 82) u104 104),(R u65 Z20 65)⟩,⟨(R Z940 u20 20),Z4764,(R (R Z7822 u40 40) u104 104),(R Z940 u20 20)⟩,⟨Z2238,(R Z5670 u124 124),Z2238,Z2238⟩,⟨(R u63 Z3037 63),(R (R (R Z6724 u40 40) u68 68) u104 104),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z258,Z4154,(R Z7327 u83 83),Z258⟩,⟨Z1479,(R Z5084 u86 86),Z1479,Z1479⟩,⟨Z2378,(R Z5816 u124 124),Z2378,Z2378⟩,⟨(R u63 Z3233 63),(R (R (R Z6868 u40 40) u68 68) u104 104),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4382 u90 90),(R Z7578 u30 30),(R u65 Z450 65)⟩,⟨Z1814,(R (R Z5348 u86 86) u91 91),Z1814,Z1814⟩,⟨(R u49 Z2548 49),(R Z6128 u30 30),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3454,(R Z6987 u30 30),Z3454,Z3454⟩⟩,⟨⟨Z713,(R Z4550 u96 96),(R Z7729 u30 30),Z713⟩,⟨Z1975,(R (R Z5536 u90 90) u96 96),Z1975,Z1975⟩,⟨(R Z2805 u86 86),(R Z6526 u30 30),(R Z2805 u86 86),(R Z2805 u86 86)⟩,⟨Z3651,Z7078,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3885,(R (R Z7240 u30 30) u82 82),(R u1 Z37 1)⟩,⟨Z1082,(R Z4822 u90 90),(R Z7841 u116 116),Z1082⟩,⟨(R u76 Z2275 76),(R Z5726 u96 96),(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨(R u63 Z3127 63),(R (R Z6749 u68 68) u82 82),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z291,(R (R Z4258 u86 86) u90 90),(R (R (R Z7370 u40 40) u83 83) u104 104),Z291⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5138 u96 96),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z5865,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3256 127),Z6891,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),(R (R Z4426 u91 91) u96 96),Z7601,(R u79 (R u76 Z539 76) 79)⟩,⟨(R (R (R Z1867 u68 68) u104 104) u116 116),(R Z5376 u86 86),(R (R (R Z1867 u68 68) u104 104) u116 116),(R (R (R Z1867 u68 68) u104 104) u116 116)⟩,⟨Z2653,(R (R Z6192 u30 30) u82 82),Z2653,Z2653⟩,⟨Z3498,Z7012,Z3498,Z3498⟩⟩,⟨⟨(R u15 Z732 15),Z4588,(R (R (R Z7751 u40 40) u104 104) u116 116),(R u15 Z732 15)⟩,⟨(R u42 Z2086 42),(R Z5554 u90 90),(R u42 Z2086 42),(R u42 Z2086 42)⟩,⟨(R u127 Z2852 127),(R (R Z6575 u40 40) u104 104),(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3716,(R (R Z7125 u30 30) u116 116),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4002,(R (R Z7262 u82 82) u116 116),(R u1 Z92 1)⟩,⟨(R Z1181 u83 83),Z4860,(R Z1181 u83 83),(R Z1181 u83 83)⟩,⟨Z2338,(R (R Z5752 u96 96) u124 124),Z2338,Z2338⟩,⟨Z3182,(R (R Z6807 u30 30) u68 68),Z3182,Z3182⟩⟩,⟨⟨(R u79 Z334 79),(R Z4296 u86 86),(R Z7420 u116 116),(R u79 Z334 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5159,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2503,(R (R (R Z6004 u40 40) u68 68) u104 104),Z2503,Z2503⟩,⟨(R u63 Z3274 63),(R Z6912 u82 82),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u15 Z630 15),Z4480,Z7628,(R u15 Z630 15)⟩,⟨Z1918,(R (R Z5406 u86 86) u124 124),Z1918,Z1918⟩,⟨(R u113 Z2738 113),Z6311,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3563,(R Z7031 u116 116),Z3563,Z3563⟩⟩,⟨⟨(R u79 Z753 79),Z4640,Z7768,(R u79 Z753 79)⟩,⟨(R u42 Z2141 42),(R Z5577 u90 90),(R u42 Z2141 42),(R u42 Z2141 42)⟩,⟨(R u49 Z2932 49),(R (R Z6636 u40 40) u104 104),(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨Z3759,Z7147,Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4046,(R (R Z7284 u82 82) u116 116),(R u1 Z211 1)⟩,⟨Z1297,Z4891,Z1297,Z1297⟩,⟨Z2356,Z5780,Z2356,Z2356⟩,⟨Z3215,(R (R (R Z6841 u40 40) u68 68) u104 104),Z3215,Z3215⟩⟩,⟨⟨(R u88 Z393 88),Z4336,(R (R Z7454 u40 40) u104 104),(R u88 Z393 88)⟩,⟨Z1765,(R (R Z5313 u86 86) u90 90),Z1765,Z1765⟩,⟨(R u113 Z2531 113),(R (R Z6074 u40 40) u104 104),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3352,(R (R Z6939 u40 40) u104 104),Z3352,Z3352⟩⟩,⟨⟨(R Z692 u30 30),(R Z4518 u96 96),(R Z7711 u30 30),(R Z692 u30 30)⟩,⟨(R Z1948 u40 40),(R (R Z5462 u96 96) u124 124),(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨Z2776,(R (R Z6422 u40 40) u104 104),Z2776,Z2776⟩,⟨Z3615,(R Z7051 u82 82),Z3615,Z3615⟩⟩,⟨⟨Z811,Z4710,(R (R Z7797 u40 40) u104 104),Z811⟩,⟨Z2189,(R (R Z5605 u91 91) u96 96),Z2189,Z2189⟩,⟨Z2978,Z6658,Z2978,Z2978⟩,⟨Z3813,(R Z7167 u116 116),Z3813,Z3813⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3868,(R Z7201 u82 82),(R u65 Z24 65)⟩,⟨Z1038,(R (R Z4788 u86 86) u96 96),(R (R Z7826 u40 40) u104 104),Z1038⟩,⟨(R u42 Z2243 42),(R Z5712 u96 96),(R u42 Z2243 42),(R u42 Z2243 42)⟩,⟨Z3074,(R (R Z6731 u68 68) u82 82),Z3074,Z3074⟩⟩,⟨⟨Z263,Z4168,(R (R (R (R Z7346 u30 30) u40 40) u83 83) u104 104),Z263⟩,⟨Z1490,(R (R Z5102 u90 90) u91 91),Z1490,Z1490⟩,⟨Z2388,Z5829,Z2388,Z2388⟩,⟨(R u63 Z3238 63),(R (R Z6875 u68 68) u116 116),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u42 Z466 42),(R Z4387 u90 90),(R Z7584 u30 30),(R u42 Z466 42)⟩,⟨Z1820,(R Z5360 u86 86),Z1820,Z1820⟩,⟨(R u113 Z2572 113),(R (R Z6143 u40 40) u104 104),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3460,(R Z6991 u30 30),Z3460,Z3460⟩⟩,⟨⟨Z717,Z4558,Z7733,Z717⟩,⟨(R Z2001 u40 40),(R (R (R Z5540 u90 90) u96 96) u124 124),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u63 Z2814 63),Z6540,(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3670,(R Z7096 u30 30),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z3930 u96 96),(R (R (R Z7245 u30 30) u82 82) u116 116),(R u1 Z41 1)⟩,⟨(R (R Z1097 u24 24) u30 30),(R Z4828 u91 91),(R Z7846 u116 116),(R (R Z1097 u24 24) u30 30)⟩,⟨Z2295,(R Z5740 u96 96),Z2295,Z2295⟩,⟨(R u63 Z3140 63),(R (R Z6755 u68 68) u82 82),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R Z297 u86 86),(R Z4268 u86 86),(R (R (R (R Z7380 u40 40) u83 83) u104 104) u116 116),(R Z297 u86 86)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5143 u96 96),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z5871 u124 124),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3261 127),Z6896,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4440 u91 91),Z7607,(R u79 Z556 79)⟩,⟨Z1871,(R (R Z5380 u86 86) u124 124),Z1871,Z1871⟩,⟨(R Z2670 u20 20),(R (R (R Z6207 u40 40) u82 82) u104 104),(R Z2670 u20 20),(R Z2670 u20 20)⟩,⟨Z3519,(R (R Z7017 u40 40) u104 104),Z3519,Z3519⟩⟩,⟨⟨(R u15 Z741 15),Z4604,Z7755,(R u15 Z741 15)⟩,⟨Z2109,(R Z5558 u90 90),Z2109,Z2109⟩,⟨Z2870,Z6606,Z2870,Z2870⟩,⟨Z3722,Z7129,Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R (R Z139 u68 68) u83 83),Z4014,(R Z7267 u82 82),(R (R Z139 u68 68) u83 83)⟩,⟨(R u88 (R u84 Z1227 84) 88),Z4865,(R u88 (R u84 Z1227 84) 88),(R u88 (R u84 Z1227 84) 88)⟩,⟨Z2343,Z5758,Z2343,Z2343⟩,⟨(R Z3199 u30 30),(R Z6813 u68 68),(R Z3199 u30 30),(R Z3199 u30 30)⟩⟩,⟨⟨(R u79 Z343 79),(R (R Z4306 u86 86) u124 124),(R (R (R Z7437 u30 30) u40 40) u104 104),(R u79 Z343 79)⟩,⟨Z1712,(R Z5163 u124 124),Z1712,Z1712⟩,⟨(R u49 Z2510 49),(R Z6022 u68 68),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R (R Z3316 u96 96) u124 124),(R Z6916 u82 82),(R (R Z3316 u96 96) u124 124),(R (R Z3316 u96 96) u124 124)⟩⟩,⟨⟨(R u79 Z645 79),Z4494,(R Z7689 u30 30),(R u79 Z645 79)⟩,⟨Z1923,(R Z5411 u86 86),Z1923,Z1923⟩,⟨(R u113 Z2745 113),(R (R Z6324 u40 40) u104 104),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3574,(R Z7035 u116 116),Z3574,Z3574⟩⟩,⟨⟨(R u15 Z760 15),Z4676,(R (R Z7778 u40 40) u104 104),(R u15 Z760 15)⟩,⟨(R u42 Z2145 42),(R Z5581 u90 90),(R u42 Z2145 42),(R u42 Z2145 42)⟩,⟨(R u113 Z2947 113),(R (R Z6640 u40 40) u104 104),(R u113 Z2947 113),(R u113 Z2947 113)⟩,⟨Z3763,(R (R Z7154 u40 40) u104 104),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4130,(R Z7288 u82 82),(R u65 Z226 65)⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z4896 u124 124),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R u42 Z2360 42),(R Z5784 u124 124),(R u42 Z2360 42),(R u42 Z2360 42)⟩,⟨Z3219,(R Z6846 u68 68),Z3219,Z3219⟩⟩,⟨⟨(R u1 Z411 1),Z4350,(R (R Z7468 u40 40) u104 104),(R u1 Z411 1)⟩,⟨Z1788,(R (R (R Z5329 u86 86) u90 90) u96 96),Z1788,Z1788⟩,⟨(R u113 Z2535 113),Z6084,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3372,Z6945,Z3372,Z3372⟩⟩,⟨⟨(R Z696 u30 30),(R Z4524 u96 96),(R (R (R (R Z7715 u30 30) u40 40) u104 104) u116 116),(R Z696 u30 30)⟩,⟨Z1957,(R (R Z5511 u90 90) u91 91),Z1957,Z1957⟩,⟨Z2781,Z6434,Z2781,Z2781⟩,⟨Z3619,(R Z7058 u83 83),Z3619,Z3619⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z4720,(R (R Z7801 u40 40) u104 104),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2214,(R Z5616 u91 91),Z2214,Z2214⟩,⟨Z2987,Z6688,Z2987,Z2987⟩,⟨Z3827,(R Z7171 u116 116),Z3827,Z3827⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3876,(R Z7219 u82 82),(R u65 Z28 65)⟩,⟨Z1063,(R Z4793 u86 86),(R (R (R Z7830 u40 40) u104 104) u116 116),Z1063⟩,⟨Z2248,(R Z5716 u96 96),Z2248,Z2248⟩,⟨(R Z3093 u28 28),(R Z6738 u68 68),(R Z3093 u28 28),(R Z3093 u28 28)⟩⟩,⟨⟨Z270,Z4176,(R (R Z7352 u30 30) u83 83),Z270⟩,⟨Z1497,(R Z5109 u90 90),Z1497,Z1497⟩,⟨(R Z2395 u106 106),Z5853,(R Z2395 u106 106),(R Z2395 u106 106)⟩,⟨(R u127 Z3248 127),(R (R Z6881 u68 68) u116 116),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R Z480 u12 12),(R Z4402 u90 90),(R (R Z7590 u40 40) u104 104),(R Z480 u12 12)⟩,⟨Z1827,(R (R Z5367 u86 86) u96 96),Z1827,Z1827⟩,⟨(R u49 Z2596 49),Z6152,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3465,Z6996,Z3465,Z3465⟩⟩,⟨⟨Z721,Z4576,(R (R Z7741 u40 40) u104 104),Z721⟩,⟨Z2022,(R Z5545 u90 90),Z2022,Z2022⟩,⟨(R u127 Z2834 127),(R (R Z6544 u40 40) u104 104),(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3682,Z7102,Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3980,(R Z7251 u82 82),(R u1 Z45 1)⟩,⟨Z1141,(R Z4849 u96 96),Z7851,Z1141⟩,⟨Z2312,(R Z5744 u96 96),Z2312,Z2312⟩,⟨(R u127 Z3154 127),(R (R (R Z6761 u68 68) u82 82) u116 116),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u15 Z302 15),(R Z4274 u86 86),(R Z7390 u83 83),(R u15 Z302 15)⟩,⟨(R (R Z1629 u28 28) u30 30),Z5148,(R (R Z1629 u28 28) u30 30),(R (R Z1629 u28 28) u30 30)⟩,⟨(R Z2476 u40 40),(R (R Z5962 u68 68) u82 82),(R Z2476 u40 40),(R Z2476 u40 40)⟩,⟨(R u63 Z3266 63),Z6900,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u92 (R u76 Z603 76) 92),(R Z4456 u91 91),(R (R Z7614 u40 40) u104 104),(R u92 (R u76 Z603 76) 92)⟩,⟨Z1894,(R Z5385 u86 86),Z1894,Z1894⟩,⟨Z2700,(R Z6220 u82 82),Z2700,Z2700⟩,⟨Z3531,(R (R Z7021 u40 40) u104 104),Z3531,Z3531⟩⟩,⟨⟨(R u79 Z745 79),(R Z4616 u124 124),(R Z7760 u116 116),(R u79 Z745 79)⟩,⟨(R Z2131 u106 106),(R Z5563 u90 90),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R (R Z2884 u24 24) u40 40),(R Z6618 u116 116),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩,⟨Z3738,Z7133,Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4028,(R (R (R (R Z7275 u40 40) u82 82) u104 104) u116 116),(R Z163 u12 12)⟩,⟨Z1238,Z4872,Z1238,Z1238⟩,⟨Z2348,Z5764,Z2348,Z2348⟩,⟨(R Z3203 u30 30),(R (R Z6829 u30 30) u68 68),(R Z3203 u30 30),(R Z3203 u30 30)⟩⟩,⟨⟨Z353,(R Z4314 u90 90),(R (R Z7441 u30 30) u116 116),Z353⟩,⟨Z1751,Z5178,Z1751,Z1751⟩,⟨(R u49 Z2522 49),Z6032,(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨Z3320,(R (R (R Z6925 u40 40) u83 83) u104 104),Z3320,Z3320⟩⟩,⟨⟨(R u79 Z656 79),Z4502,(R Z7693 u30 30),(R u79 Z656 79)⟩,⟨Z1931,(R (R Z5415 u86 86) u124 124),Z1931,Z1931⟩,⟨Z2764,Z6342,Z2764,Z2764⟩,⟨Z3589,(R (R Z7042 u30 30) u82 82),Z3589,Z3589⟩⟩,⟨⟨(R u15 Z767 15),Z4692,Z7782,(R u15 Z767 15)⟩,⟨(R u42 Z2149 42),(R Z5585 u90 90),(R u42 Z2149 42),(R u42 Z2149 42)⟩,⟨(R u113 Z2956 113),(R (R (R Z6644 u40 40) u104 104) u116 116),(R u113 Z2956 113),(R u113 Z2956 113)⟩,⟨Z3773,Z7158,Z3773,Z3773⟩⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z4140 u91 91),(R Z7292 u82 82),(R u65 Z237 65)⟩,⟨(R Z1364 u28 28),Z4900,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2364,(R Z5788 u124 124),Z2364,Z2364⟩,⟨Z3223,(R Z6851 u68 68),Z3223,Z3223⟩⟩,⟨⟨(R u1 Z426 1),Z4358,(R (R Z7472 u40 40) u104 104),(R u1 Z426 1)⟩,⟨Z1799,(R (R Z5334 u86 86) u90 90),Z1799,Z1799⟩,⟨(R u113 Z2540 113),Z6098,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3392,Z6965,Z3392,Z3392⟩⟩,⟨⟨Z704,(R Z4537 u96 96),(R Z7719 u30 30),Z704⟩,⟨Z1967,(R (R Z5520 u90 90) u91 91),Z1967,Z1967⟩,⟨Z2791,(R (R (R Z6505 u30 30) u40 40) u104 104),Z2791,Z2791⟩,⟨Z3635,(R (R Z7065 u83 83) u116 116),Z3635,Z3635⟩⟩,⟨⟨Z882,Z4728,Z7813,Z882⟩,⟨Z2219,(R (R Z5648 u91 91) u124 124),Z2219,Z2219⟩,⟨(R (R (R Z3015 u90 90) u106 106) u124 124),(R Z6706 u116 116),(R (R (R Z3015 u90 90) u106 106) u124 124),(R (R (R Z3015 u90 90) u106 106) u124 124)⟩,⟨Z3831,(R (R Z7178 u82 82) u83 83),Z3831,Z3831⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37140 ok37140)
