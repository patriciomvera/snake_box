import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1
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
private def s33920 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3522845) (lf 1004421477313478724) (lf 57349)) (node (lf 221199) (lf 138551552704636) (lf 221199) (lf 221199)) (node (lf 1777861) (lf 819738700300075032) (lf 1777861) (lf 1777861)) (node (lf 7181262891) (lf 864791191529979958) (lf 7181262891) (lf 7181262891))) (node (node (lf 92919001325701) (lf 3293515) (lf 7969876220142187741192) (lf 92919001325701)) (node (lf 101166412513416) (lf 100066497790006) (lf 101166412513416) (lf 101166412513416)) (node (lf 8929206032956583854226) (lf 9150359765465805717532) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 16846315699) (lf 117661972037718) (lf 16846315699) (lf 16846315699))) (node (node (lf 10403094675) (lf 3309941) (lf 8707836061681529323540) (lf 10403094675)) (node (lf 134152768077972) (lf 136347495694371) (lf 134152768077972) (lf 134152768077972)) (node (lf 1794139) (lf 102265856458810) (lf 1794139) (lf 1794139)) (node (lf 136905775554777) (lf 9396019212) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 84628054252200188107210772) (lf 774702701744513048) (lf 127555295051826) (lf 84628054252200188107210772)) (node (lf 1581229) (lf 14227718160) (lf 1581229) (lf 1581229)) (node (lf 1925315) (lf 94564443078700) (lf 1925315) (lf 1925315)) (node (lf 2105583) (lf 1004421475300212774) (lf 2105583) (lf 2105583)))) (node (node (node (lf 1204363) (lf 3309863) (lf 1004418179181199434) (lf 1204363)) (node (lf 8191210140627507527822) (lf 116561320181804) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 12175256455500754599946) (lf 9298023787849274884120) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 68727060930605) (lf 864793389479493690) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 13624254603) (lf 3277145) (lf 9395535884) (lf 13624254603)) (node (lf 6862972516324592599178) (lf 107215269249088) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 134704738771093) (lf 864776897878818844) (lf 134704738771093) (lf 134704738771093)) (node (lf 16980549875) (lf 117655261151318) (lf 16980549875) (lf 16980549875))) (node (node (lf 1243008891726479364) (lf 3383707) (lf 16375513124) (lf 1243008891726479364)) (node (lf 9076653869361651826838) (lf 83569326358544) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1810525) (lf 138549740404814) (lf 1810525) (lf 1810525)) (node (lf 9445854496202495295672) (lf 12819005460) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 6789122479188201341064) (lf 89620399128600) (lf 129755526299716) (lf 6789122479188201341064)) (node (lf 1564859) (lf 138546787385360) (lf 1564859) (lf 1564859)) (node (lf 15906709733) (lf 9298140892434703007788) (lf 15906709733) (lf 15906709733)) (node (lf 8658067553) (lf 14966882372) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 4630814725) (lf 3424567) (lf 1099000919121363032) (lf 4630814725)) (node (lf 1335331) (lf 837765199141748782) (lf 1335331) (lf 1335331)) (node (lf 1941725) (lf 9298122867041077215256) (lf 1941725) (lf 1941725)) (node (lf 7584210991) (lf 963886881375436864) (lf 7584210991) (lf 7584210991))) (node (node (lf 10537246853) (lf 3539297) (lf 7305712370893166362636) (lf 10537246853)) (node (lf 61026049777679) (lf 13087014990) (lf 61026049777679) (lf 61026049777679)) (node (lf 65426915254295) (lf 9150566931048665137180) (lf 65426915254295) (lf 65426915254295)) (node (lf 8121147479) (lf 134155384815679) (lf 8121147479) (lf 8121147479))) (node (node (lf 14295408773) (lf 13087604752) (lf 1062968266563715108) (lf 14295408773)) (node (lf 136901614297257) (lf 14228455440) (lf 136901614297257) (lf 136901614297257)) (node (lf 139103053717661) (lf 136350717116512) (lf 139103053717661) (lf 139103053717661)) (node (lf 16846119099) (lf 1099000914557960212) (lf 16846119099) (lf 16846119099))) (node (node (lf 12550627475) (lf 116561320050716) (lf 129757136912476) (lf 12550627475)) (node (lf 1630403) (lf 774711505085366296) (lf 1630403) (lf 1630403)) (node (lf 16040927463) (lf 9150422825756193669166) (lf 16040927463) (lf 16040927463)) (node (lf 3260675) (lf 15570821224) (lf 3260675) (lf 3260675)))) (node (node (node (lf 11208302727) (lf 3178821) (lf 828737101985251336) (lf 11208302727)) (node (lf 10847144912192639614982) (lf 95663954616366) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 63227757748243) (lf 963862689703706652) (lf 63227757748243) (lf 63227757748243)) (node (lf 1657395039200706664) (lf 9298276011418640646208) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 9346855575561) (lf 3244397) (lf 93468420816916) (lf 9346855575561)) (node (lf 12550856883) (lf 138552693776508) (lf 12550856883) (lf 12550856883)) (node (lf 1549304248956297302) (lf 1116987276863143980) (lf 1549304248956297302) (lf 1549304248956297302)) (node (lf 2039929) (lf 891817738707189768) (lf 2039929) (lf 2039929))) (node (node (lf 14429642899) (lf 14228676624) (lf 108863060230186) (lf 14429642899)) (node (lf 11585104751532957909018) (lf 94565516541968) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 942181) (lf 819749696624312364) (lf 942181) (lf 942181)) (node (lf 17249050869) (lf 118753631862820) (lf 17249050869) (lf 17249050869))) (node (node (lf 10478164980977407000588) (lf 105564391104576) (lf 8560262128882793775160) (lf 10478164980977407000588)) (node (lf 12027736550504854511682) (lf 774702704026288152) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 1621361844068098150) (lf 1117009267498352686) (lf 1621361844068098150) (lf 1621361844068098150)) (node (lf 3375377) (lf 891813887665029176) (lf 3375377) (lf 3375377))))) (node (node (node (node (lf 90119) (lf 3473695) (lf 1062972120760156228) (lf 90119)) (node (lf 1319067) (lf 878297596391964716) (lf 1319067) (lf 1319067)) (node (lf 14564237449) (lf 819738702581776408) (lf 14564237449) (lf 14564237449)) (node (lf 15906726091) (lf 116560447143990) (lf 15906726091) (lf 15906726091))) (node (node (lf 756688309476966532) (lf 3490127) (lf 9002893888271801679880) (lf 756688309476966532)) (node (lf 1044936279962468488) (lf 864793393975787578) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 119311307530389) (lf 783712102304301084) (lf 119311307530389) (lf 119311307530389)) (node (lf 68727597867123) (lf 119860995293274) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 14161207443) (lf 3424633) (lf 945849385739436068) (lf 14161207443)) (node (lf 30239992635415) (lf 138551552344160) (lf 30239992635415) (lf 30239992635415)) (node (lf 51133398212635) (lf 116561118822464) (lf 51133398212635) (lf 51133398212635)) (node (lf 141303956283609) (lf 1004410478438940684) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 119307280507029) (lf 783715955561054232) (lf 108863999754296) (lf 119307280507029)) (node (lf 16980123821) (lf 14227865616) (lf 16980123821) (lf 16980123821)) (node (lf 8929278100447367282850) (lf 981901278542774316) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 2056431) (lf 14966669354) (lf 2056431) (lf 2056431)))) (node (node (node (lf 1597587) (lf 3260715) (lf 1044946171204460618) (lf 1597587)) (node (lf 4362346525) (lf 94568939520044) (lf 4362346525) (lf 4362346525)) (node (lf 14698504331) (lf 1116976278525296664) (lf 14698504331) (lf 14698504331)) (node (lf 13429788191944845590572) (lf 116560715710522) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 7453250302387237781643) (lf 3391835) (lf 6789149493632830849036) (lf 7453250302387237781643)) (node (lf 8633913991695749628042) (lf 105564055797824) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 134704470204565) (lf 85768350056476) (lf 134704470204565) (lf 134704470204565)) (node (lf 16980582645) (lf 9298276023513268551766) (lf 16980582645) (lf 16980582645))) (node (node (lf 10537312403) (lf 3506559) (lf 1098976173398310948) (lf 10537312403)) (node (lf 66524816023607) (lf 92369445945360) (lf 66524816023607) (lf 66524816023607)) (node (lf 68725987057693) (lf 14228455536) (lf 68725987057693) (lf 68725987057693)) (node (lf 8389615675) (lf 828743701672427540) (lf 8389615675) (lf 8389615675))) (node (node (lf 7969822190145161576584) (lf 1135014318682636312) (lf 129755660517446) (lf 7969822190145161576584)) (node (lf 1441187619047669792) (lf 6346382606463792283672) (lf 1441187619047669792) (lf 1441187619047669792)) (node (lf 15906676933) (lf 1116987273641852972) (lf 15906676933) (lf 15906676933)) (node (lf 8658034753) (lf 13556768842) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 10000375941) (lf 3391803) (lf 1062977062656868447) (lf 10000375941)) (node (lf 417827) (lf 878307492130979886) (lf 417827) (lf 417827)) (node (lf 14832672909) (lf 83570400690200) (lf 14832672909) (lf 14832672909)) (node (lf 7449731119) (lf 1117009268706312256) (lf 7449731119) (lf 7449731119))) (node (node (lf 1140973579) (lf 3260771) (lf 7305739392490930634764) (lf 1140973579)) (node (lf 96218744414351) (lf 138549404860494) (lf 96218744414351) (lf 96218744414351)) (node (lf 119311441748167) (lf 1134992876326748188) (lf 119311441748167) (lf 119311441748167)) (node (lf 7986798647) (lf 105012487553032) (lf 7986798647) (lf 7986798647))) (node (node (lf 1677910023) (lf 107213926793232) (lf 1098999263142838308) (lf 1677910023)) (node (lf 16711688377) (lf 11275206672) (lf 16711688377) (lf 16711688377)) (node (lf 778331) (lf 1135043456814514296) (lf 778331) (lf 778331)) (node (lf 68727732019293) (lf 1564708) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 14698373275) (lf 107212853477404) (lf 134156257230956) (lf 14698373275)) (node (lf 178127595151426) (lf 92369177919512) (lf 178127595151426) (lf 178127595151426)) (node (lf 16040911047) (lf 864786792409727022) (lf 16040911047) (lf 16040911047)) (node (lf 3326211) (lf 15839518828) (lf 3326211) (lf 3326211)))) (node (node (node (lf 13356032135) (lf 3293509) (lf 1062924286098178056) (lf 13356032135)) (node (lf 127005875314855) (lf 95665028358190) (lf 127005875314855) (lf 127005875314855)) (node (lf 102158438020456222074355730) (lf 1116985077034582044) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 7852679251) (lf 14227996750) (lf 7852679251) (lf 7852679251))) (node (node (lf 1224996691971784712) (lf 3211631) (lf 118757188632596) (lf 1224996691971784712)) (node (lf 133602945163411) (lf 117658683834454) (lf 133602945163411) (lf 133602945163411)) (node (lf 1549304248956297240) (lf 95668786692142) (lf 1549304248956297240) (lf 1549304248956297240)) (node (lf 66528440295481) (lf 1004413776705437704) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 7896026202252887867526) (lf 119859854393360) (lf 120957688315946) (lf 7896026202252887867526)) (node (lf 12550758555) (lf 864786790262095888) (lf 12550758555) (lf 12550758555)) (node (lf 876579) (lf 954865387127128108) (lf 876579) (lf 876579)) (node (lf 16980484317) (lf 127550328922148) (lf 16980484317) (lf 16980484317))) (node (node (lf 10537361549) (lf 117659019796566) (lf 8117540277710028996676) (lf 10537361549)) (node (lf 15503909063) (lf 774702705234247704) (lf 15503909063) (lf 15503909063)) (node (lf 15638257833) (lf 981880382721572910) (lf 15638257833) (lf 15638257833)) (node (lf 3178773) (lf 972878680487878712) (lf 3178773) (lf 3178773))))) (node (node (node (node (lf 1106053) (lf 3195173) (lf 1004418178912763974) (lf 1106053)) (node (lf 1826977) (lf 878304193461829676) (lf 1826977) (lf 1826977)) (node (lf 1908873) (lf 7896044216647034552344) (lf 1908873) (lf 1908873)) (node (lf 16846250187) (lf 963870382258569270) (lf 16846250187) (lf 16846250187))) (node (node (lf 5033271307) (lf 3277139) (lf 666609713080860684) (lf 5033271307)) (node (lf 32438747488267) (lf 981891933633462330) (lf 32438747488267) (lf 32438747488267)) (node (lf 134704470319301) (lf 783712103512260636) (lf 134704470319301) (lf 134704470319301)) (node (lf 1675407239156768882) (lf 14227996768) (lf 1675407239156768882) (lf 1675407239156768882))) (node (node (lf 7748434236364146507923) (lf 3187075) (lf 13153894436) (lf 7748434236364146507923)) (node (lf 93696104730989123407757334) (lf 1135043458626453624) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 104576584825608357357961242) (lf 105564391473216) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 136905641107641) (lf 1004418175020449804) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 101715631349909) (lf 878307490654584856) (lf 129754720993336) (lf 101715631349909)) (node (lf 2072733) (lf 117654187327504) (lf 2072733) (lf 2072733)) (node (lf 7047258181) (lf 1135023665873649708) (lf 7047258181) (lf 7047258181)) (node (lf 2023647) (lf 1099000916034355242) (lf 2023647) (lf 2023647)))) (node (node (node (lf 1409359877) (lf 3506479) (lf 1004423677276291154) (lf 1409359877)) (node (lf 6509830169) (lf 94565516730412) (lf 6509830169) (lf 6509830169)) (node (lf 1941707) (lf 116558433878040) (lf 1941707) (lf 1941707)) (node (lf 16980484325) (lf 9298122885732774887482) (lf 16980484325) (lf 16980484325))) (node (node (lf 24740957921293) (lf 3277149) (lf 101164465455116) (lf 24740957921293)) (node (lf 59926403964941) (lf 1116998271643877440) (lf 59926403964941) (lf 59926403964941)) (node (lf 9003002017000365523092) (lf 981901277469032476) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 139104664461525) (lf 1135026961187209306) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 10537345173) (lf 11275624515) (lf 972885277557686308) (lf 10537345173)) (node (lf 12953526455) (lf 116558701756432) (lf 12953526455) (lf 12953526455)) (node (lf 14832853205) (lf 117659019378774) (lf 14832853205) (lf 14832853205)) (node (lf 8255135803) (lf 1004411578487455764) (lf 8255135803) (lf 8255135803))) (node (node (lf 3959660571) (lf 878296495806578716) (lf 127556905664586) (lf 3959660571)) (node (lf 17248559289) (lf 702645109988229144) (lf 17248559289) (lf 17248559289)) (node (lf 7449944167) (lf 954863188238057518) (lf 7449944167) (lf 7449944167)) (node (lf 17249050873) (lf 14496235583) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 1105927) (lf 3350935) (lf 76974940848136) (lf 1105927)) (node (lf 1315075282931302404) (lf 116559910821934) (lf 1315075282931302404) (lf 1315075282931302404)) (node (lf 43435743043599) (lf 1134990677303492632) (lf 43435743043599) (lf 43435743043599)) (node (lf 131407344877742) (lf 9298122889031309770816) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 3154239499) (lf 3211625) (lf 7969876222341210996748) (lf 3154239499)) (node (lf 1071961176664260774) (lf 14227865635) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 9076798002144061571222) (lf 837764099965665324) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16712130775) (lf 12818907144) (lf 16712130775) (lf 16712130775))) (node (node (lf 5838659603) (lf 107214597963792) (lf 93469628776486) (lf 5838659603)) (node (lf 106115288604825) (lf 819749693805658128) (lf 106115288604825) (lf 106115288604825)) (node (lf 1827031) (lf 7895990184446622285868) (lf 1827031) (lf 1827031)) (node (lf 14020102025499227619436) (lf 122607894986788) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 51129237069845) (lf 1135014318951071772) (lf 7748515314347014651954) (lf 51129237069845)) (node (lf 1459221259480481796) (lf 92369178066968) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 15503777959) (lf 116559910125614) (lf 15503777959) (lf 15503777959)) (node (lf 3260681) (lf 1004410480989077554) (lf 3260681) (lf 3260681)))) (node (node (node (lf 13745036271621) (lf 3227975) (lf 107761266884616) (lf 13745036271621)) (node (lf 8486322024707362447522) (lf 1135002774548742190) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 133605361361107) (lf 6862963500321660567580) (lf 133605361361107) (lf 133605361361107)) (node (lf 8255332403) (lf 1117010363385823310) (lf 8255332403) (lf 8255332403))) (node (node (lf 1812111379) (lf 3441009) (lf 134150351650836) (lf 1812111379)) (node (lf 16443187379) (lf 1135024766928781398) (lf 16443187379) (lf 16443187379)) (node (lf 16711885015) (lf 864791195288076342) (lf 16711885015) (lf 16711885015)) (node (lf 66528306077753) (lf 1044909887320743944) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 48929945346057) (lf 13087146000) (lf 8117396148228301717546) (lf 48929945346057)) (node (lf 12953542829) (lf 864791188308672528) (lf 12953542829) (lf 12953542829)) (node (lf 1990885) (lf 9150422824656682041388) (lf 1990885) (lf 1990885)) (node (lf 1007727) (lf 12819152934) (lf 1007727) (lf 1007727))) (node (node (lf 14832378013) (lf 11275624544) (lf 8560280149878373056580) (lf 14832378013)) (node (lf 14564253893) (lf 6715398552731947221016) (lf 14564253893) (lf 14564253893)) (node (lf 16712016041) (lf 1116988373153480750) (lf 16712016041) (lf 16712016041)) (node (lf 3293461) (lf 1044936275599810616) (lf 3293461) (lf 3293461))))) (node (node (node (node (lf 1597573) (lf 3326245) (lf 1044943972181205062) (lf 1597573)) (node (lf 1237135) (lf 94568939372588) (lf 1237135) (lf 1237135)) (node (lf 58829979639883) (lf 7896071238244798824472) (lf 58829979639883) (lf 58829979639883)) (node (lf 1941613) (lf 1135007169977778230) (lf 1941613) (lf 1941613))) (node (node (lf 5033517067) (lf 3408215) (lf 7453151215494289850380) (lf 5033517067)) (node (lf 96218878664843) (lf 1116999922454822970) (lf 96218878664843) (lf 96218878664843)) (node (lf 134705007239381) (lf 954863187030097948) (lf 134705007239381) (lf 134705007239381)) (node (lf 139104933028083) (lf 138552693194864) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 10182728842672787832836) (lf 3416479) (lf 14496235556) (lf 10182728842672787832836)) (node (lf 135801968418983) (lf 819738698689216528) (lf 135801968418983) (lf 135801968418983)) (node (lf 8191345281055680184474) (lf 117659019165774) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 9445854497302812360888) (lf 1062926485121916940) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 119309428007061) (lf 963877532842246168) (lf 115461874925636) (lf 119309428007061)) (node (lf 516155) (lf 1117012562409111568) (lf 516155) (lf 516155)) (node (lf 7315693605) (lf 9298122878036193493036) (lf 7315693605) (lf 7315693605)) (node (lf 9445859000902036996286) (lf 14966784056) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 2483134469) (lf 3277107) (lf 1004423677678944344) (lf 2483134469)) (node (lf 10805813401) (lf 1135001672419213347) (lf 10805813401) (lf 10805813401)) (node (lf 13624713357) (lf 8043744270026546003992) (lf 13624713357) (lf 13624713357)) (node (lf 1957999) (lf 116561118085184) (lf 1957999) (lf 1957999))) (node (node (lf 95118293049483) (lf 3440993) (lf 120955675049996) (lf 95118293049483)) (node (lf 15906218125) (lf 14228676686) (lf 15906218125) (lf 15906218125)) (node (lf 65426915254355) (lf 1135023664799907868) (lf 65426915254355) (lf 65426915254355)) (node (lf 9298276040563618513108) (lf 1135043453861691488) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 14295441557) (lf 107212584452112) (lf 972888576092618788) (lf 14295441557)) (node (lf 106115288719529) (lf 95668786282512) (lf 106115288719529) (lf 106115288719529)) (node (lf 14832853149) (lf 119858042634330) (lf 14832853149) (lf 14832853149)) (node (lf 16846315739) (lf 1004421474092253204) (lf 16846315739) (lf 16846315739))) (node (node (lf 6107389979) (lf 878304192388087836) (lf 127557845188696) (lf 6107389979)) (node (lf 581699) (lf 702645111196188696) (lf 581699) (lf 581699)) (node (lf 7449927751) (lf 954865387261345838) (lf 7449927751) (lf 7449927751)) (node (lf 3162371) (lf 14764703807) (lf 3162371) (lf 3162371)))) (node (node (node (lf 4764803079) (lf 3473729) (lf 81372987424776) (lf 4764803079)) (node (lf 10773348923200854310916) (lf 981880387217866798) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 12322920488879339913230) (lf 819747501627588636) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 13577380161132323242088) (lf 1116998268757999680) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 5301985295) (lf 3342697) (lf 828743699055018004) (lf 5301985295)) (node (lf 63225878470707) (lf 14228414576) (lf 63225878470707) (lf 63225878470707)) (node (lf 66526963769431) (lf 963864889532268588) (lf 66526963769431) (lf 66526963769431)) (node (lf 16577781975) (lf 1004400582565707784) (lf 16577781975) (lf 16577781975))) (node (node (lf 10268893319) (lf 107215269134352) (lf 134151559610406) (lf 10268893319)) (node (lf 9150449853405433495704) (lf 116559775629328) (lf 9150449853405433495704) (lf 9150449853405433495704)) (node (lf 12987084341976450695200) (lf 9150368781461153497132) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 139105067245805) (lf 122608834625572) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 10477894764999764770828) (lf 107213927809068) (lf 7969876246530466807864) (lf 10477894764999764770828)) (node (lf 1630279) (lf 6420241640352802766872) (lf 1630279) (lf 1630279)) (node (lf 66528037642341) (lf 963886880167477294) (lf 66528037642341) (lf 66528037642341)) (node (lf 3195149) (lf 1062972119552196658) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1188963496839159812) (lf 3162443) (lf 134149546344456) (lf 1188963496839159812)) (node (lf 101716168335497) (lf 116561320263734) (lf 101716168335497) (lf 101716168335497)) (node (lf 133605092909203) (lf 7895981168451274506268) (lf 133605092909203) (lf 133605092909203)) (node (lf 16443662547) (lf 136347495694414) (lf 16443662547) (lf 16443662547))) (node (node (lf 5570224147) (lf 3539313) (lf 7305793440084505690132) (lf 5570224147)) (node (lf 1515669) (lf 1117012567442522202) (lf 1515669) (lf 1515669)) (node (lf 14564368537) (lf 100066833334326) (lf 14564368537) (lf 14564368537)) (node (lf 113643749955258445950943320) (lf 122604942032908) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 48932092846101) (lf 138551552344080) (lf 107764085456946) (lf 48932092846101)) (node (lf 1532061) (lf 1135009369000722448) (lf 1532061) (lf 1532061)) (node (lf 1990887) (lf 864785692898099244) (lf 1990887) (lf 1990887)) (node (lf 909407) (lf 1004410480183771174) (lf 909407) (lf 909407))) (node (node (lf 8117288054694580748428) (lf 11275624560) (lf 9003074065242245660740) (lf 8117288054694580748428)) (node (lf 1908935) (lf 783709904489005080) (lf 1908935) (lf 1908935)) (node (lf 7315742795) (lf 9150422830154240180278) (lf 7315742795) (lf 7315742795)) (node (lf 3490073) (lf 909834883244310596) (lf 3490073) (lf 3490073)))))) (node (node (node (node (node (lf 90117) (lf 3359007) (lf 990899676537126980) (lf 90117)) (node (lf 188431) (lf 783720896249823267) (lf 188431) (lf 188431)) (node (lf 1908933) (lf 954863186761662488) (lf 1908933) (lf 1908933)) (node (lf 109412288176133265261412394) (lf 9298023804341949300790) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 10268778629) (lf 3342667) (lf 8117450172732132589576) (lf 10268778629)) (node (lf 127555698237606) (lf 107214598438966) (lf 127555698237606) (lf 127555698237606)) (node (lf 8929206034056095482002) (lf 9297933718055750565916) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16309182643) (lf 117661972168790) (lf 16309182643) (lf 16309182643))) (node (node (lf 12013707411) (lf 3342709) (lf 8560280123490093989908) (lf 12013707411)) (node (lf 1499191) (lf 136350381572192) (lf 1499191) (lf 1499191)) (node (lf 51133398278219) (lf 102265856589882) (lf 51133398278219) (lf 51133398278219)) (node (lf 136905775554745) (lf 14966423564) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 84628054252200188107210760) (lf 774708756306296856) (lf 129754318340146) (lf 84628054252200188107210760)) (node (lf 1581213) (lf 6443089936) (lf 1581213) (lf 1581213)) (node (lf 1925283) (lf 94565516820524) (lf 1925283) (lf 1925283)) (node (lf 2105567) (lf 1004423674323501094) (lf 2105567) (lf 2105567)))) (node (node (node (lf 1335435) (lf 3326247) (lf 972888576562495562) (lf 1335435)) (node (lf 1318945) (lf 963877534184423468) (lf 1318945) (lf 1318945)) (node (lf 12175328513094792527882) (lf 116558433730584) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 13429788193594314408036) (lf 9150449853951027707962) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 11476787339) (lf 3293529) (lf 801717702841630732) (lf 11476787339)) (node (lf 8633913991695816810658) (lf 116561320345664) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 134705007206597) (lf 9150449837458353291292) (lf 134705007206597) (lf 134705007206597)) (node (lf 16443662549) (lf 1117010363385905238) (lf 16443662549) (lf 16443662549))) (node (node (lf 1243008891927830532) (lf 3408255) (lf 828760191729549348) (lf 1243008891927830532)) (node (lf 9076653868811560468630) (lf 83570400100368) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 68725987057755) (lf 117661972627542) (lf 68725987057755) (lf 68725987057755)) (node (lf 2056315) (lf 14966489108) (lf 2056315) (lf 2056315))) (node (node (lf 7969714099905612644488) (lf 107212585173016) (lf 134153572876356) (lf 7969714099905612644488)) (node (lf 1564855) (lf 136347495825424) (lf 1564855) (lf 1564855)) (node (lf 16443580645) (lf 94565516967980) (lf 16443580645) (lf 16443580645)) (node (lf 8658067521) (lf 13288333382) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 9463472261) (lf 3506487) (lf 1044956066809110620) (lf 9463472261)) (node (lf 303139) (lf 864786790262095907) (lf 303139) (lf 303139)) (node (lf 1810573) (lf 981868288093667352) (lf 1810573) (lf 1810573)) (node (lf 7449960527) (lf 981901279884951616) (lf 7449960527) (lf 7449960527))) (node (node (lf 11611119757) (lf 3162467) (lf 7748434228663000907788) (lf 11611119757)) (node (lf 11142112669538808283150) (lf 10939662414) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 65426781003799) (lf 85769423945756) (lf 65426781003799) (lf 65426781003799)) (node (lf 8121147447) (lf 860264503768612872) (lf 8121147447) (lf 8121147447))) (node (node (lf 7822122132367603810436) (lf 94560953065488) (lf 1098997064119549988) (lf 7822122132367603810436)) (node (lf 136901614297241) (lf 117659019165712) (lf 136901614297241) (lf 136901614297241)) (node (lf 1135028616763703452) (lf 138549740404832) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 9298289549712696230074) (lf 122606686879780) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 14698111123) (lf 963877533110681628) (lf 134155183489116) (lf 14698111123)) (node (lf 1663171) (lf 783718704340123672) (lf 1663171) (lf 1663171)) (node (lf 16577798375) (lf 9297996778346138517550) (lf 16577798375) (lf 16577798375)) (node (lf 3285391) (lf 15570108511) (lf 3285391) (lf 3285391)))) (node (node (node (lf 13355786375) (lf 3195205) (lf 882780298319003656) (lf 13355786375)) (node (lf 100617059377319) (lf 107214061436974) (lf 100617059377319) (lf 100617059377319)) (node (lf 12470512453668972421186) (lf 981877088213221404) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 1990771) (lf 117661971955790) (lf 1990771) (lf 1990771))) (node (node (lf 18143082815497) (lf 3260781) (lf 97866467393556) (lf 18143082815497)) (node (lf 12282388627) (lf 981902379597906006) (lf 12282388627) (lf 12282388627)) (node (lf 1549291054346977304) (lf 1135001675372658732) (lf 1549291054346977304) (lf 1549291054346977304)) (node (lf 66528440393817) (lf 891787499385962504) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 12282159239) (lf 117658683621392) (lf 111062083518506) (lf 12282159239)) (node (lf 11585104751532957843482) (lf 1116987273641295888) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 876647) (lf 819749697698054188) (lf 876647) (lf 876647)) (node (lf 17249050861) (lf 122610042732580) (lf 17249050861) (lf 17249050861))) (node (node (lf 10478164982626875768844) (lf 107215269986368) (lf 8707836081472738623544) (lf 10478164982626875768844)) (node (lf 12027664488512300269574) (lf 954857689203441688) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 1621361844068098148) (lf 1135023666007867438) (lf 1621361844068098148) (lf 1621361844068098148)) (node (lf 3457297) (lf 1004411580903374904) (lf 3457297) (lf 3457297))))) (node (node (node (node (lf 155655) (lf 3490079) (lf 1099000917779185732) (lf 155655)) (node (lf 1319063) (lf 878301994438541356) (lf 1319063) (lf 1319063)) (node (lf 15637979273) (lf 9150404799263056248856) (lf 15637979273) (lf 15637979273)) (node (lf 15906726059) (lf 116560447275062) (lf 15906726059) (lf 15906726059))) (node (node (lf 1138699) (lf 3539279) (lf 8707836055084459556872) (lf 1138699)) (node (lf 127555698237576) (lf 878307492936286266) (lf 127555698237576) (lf 127555698237576)) (node (lf 121510330785989) (lf 954858788983521308) (lf 121510330785989) (lf 121510330785989)) (node (lf 68727597867109) (lf 119860995424346) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 12013756563) (lf 3449251) (lf 972870983906312228) (lf 12013756563)) (node (lf 65424633258023) (lf 136352529055856) (lf 65424633258023) (lf 65424633258023)) (node (lf 67626072694859) (lf 963875884648546368) (lf 67626072694859) (lf 67626072694859)) (node (lf 141303956283577) (lf 1004411577950584844) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 101715094462601) (lf 878301993096364056) (lf 118759604551736) (lf 101715094462601)) (node (lf 16980123805) (lf 14227996688) (lf 16980123805) (lf 16980123805)) (node (lf 1876069) (lf 116559776055340) (lf 1876069) (lf 1876069)) (node (lf 2056415) (lf 1004410480452206634) (lf 2056415) (lf 2056415)))) (node (node (node (lf 7158066364012550996100) (lf 3309867) (lf 1062960569982378058) (lf 7158066364012550996100)) (node (lf 6509830173) (lf 107213927219244) (lf 6509830173) (lf 6509830173)) (node (lf 1053962173196812426) (lf 1134990677303214104) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 13429788193594314358828) (lf 1135023666813173818) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 1155085) (lf 3490139) (lf 8707610877302113878028) (lf 1155085)) (node (lf 1417261) (lf 107215269396544) (lf 1417261) (lf 1417261)) (node (lf 9003002018649834406084) (lf 1116978477548552220) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 136905641205973) (lf 119854284406874) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 117108525670547) (lf 3539327) (lf 972878680487821348) (lf 117108525670547)) (node (lf 66524279136281) (lf 774704900767711248) (lf 66524279136281) (lf 66524279136281)) (node (lf 1567320846489067610) (lf 136353670299768) (lf 1567320846489067610) (lf 1567320846489067610)) (node (lf 8255332443) (lf 882786897200971796) (lf 8255332443) (lf 8255332443))) (node (node (lf 7969822190145161560200) (lf 774704900767768604) (lf 134153707094086) (lf 7969822190145161560200)) (node (lf 1441222253865320504) (lf 6420169582758764707864) (lf 1441222253865320504) (lf 1441222253865320504)) (node (lf 16443547845) (lf 1135001672419770412) (lf 16443547845) (lf 16443547845)) (node (lf 8657969249) (lf 14966931530) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 13221601413) (lf 3440955) (lf 1099008066416705644) (lf 13221601413)) (node (lf 1368227) (lf 95668451000366) (lf 1368227) (lf 1368227)) (node (lf 15906414733) (lf 1116976278525444120) (lf 15906414733) (lf 15906414733)) (node (lf 110620845065368920025317422) (lf 1135023667215827008) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 1140973575) (lf 3309923) (lf 7969822179145682452492) (lf 1140973575)) (node (lf 131403384971431) (lf 138551552344142) (lf 131403384971431) (lf 131403384971431)) (node (lf 118211661586583) (lf 9298275991627431346204) (lf 118211661586583) (lf 118211661586583)) (node (lf 7986667575) (lf 74773166325768) (lf 7986667575) (lf 7986667575))) (node (node (lf 3691192343) (lf 95668450738192) (lf 1062977062656868388) (lf 3691192343)) (node (lf 12416524441) (lf 136350717116432) (lf 12416524441) (lf 12416524441)) (node (lf 778327) (lf 6862972516317008347180) (lf 778327) (lf 778327)) (node (lf 70926889558125) (lf 1826852) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 8043618171440365453450) (lf 89620667564060) (lf 7231952437086679138354) (lf 8043618171440365453450)) (node (lf 178125514752004) (lf 116559508078616) (lf 178125514752004) (lf 178125514752004)) (node (lf 16040911015) (lf 864786793483468846) (lf 16040911015) (lf 16040911015)) (node (lf 3350935) (lf 16376127604) (lf 3350935) (lf 3350935)))) (node (node (node (lf 7305658333200028598407) (lf 3342661) (lf 93467615510536) (lf 7305658333200028598407)) (node (lf 100617059360903) (lf 107214061568046) (lf 100617059360903) (lf 100617059360903)) (node (lf 120410953392339) (lf 1134999475544096796) (lf 120410953392339) (lf 120410953392339)) (node (lf 7852679219) (lf 136353669906510) (lf 7852679219) (lf 7852679219))) (node (node (lf 1224996691971768328) (lf 3285391) (lf 120956211920916) (lf 1224996691971768328)) (node (lf 8929061901273685835922) (lf 117660831318102) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 14564384981) (lf 1116988376374771758) (lf 14564384981) (lf 14564384981)) (node (lf 70926621122665) (lf 945830694914506760) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 1253401) (lf 10939531280) (lf 127554758180906) (lf 1253401)) (node (lf 16845856939) (lf 116559909863440) (lf 16845856939) (lf 16845856939)) (node (lf 106994141370981130044981282) (lf 7896044227642150830124) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 9445872513900345131228) (lf 129749620613156) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 14832345243) (lf 117660831776854) (lf 8560262135479863541828) (lf 14832345243)) (node (lf 14430036103) (lf 774702706307989528) (lf 14430036103) (lf 14430036103)) (node (lf 16712016101) (lf 95665028595758) (lf 16712016101) (lf 16712016101)) (node (lf 3195157) (lf 972882535221231672) (lf 3195157) (lf 3195157))))) (node (node (node (node (lf 1138821) (lf 3227941) (lf 1004421477447696454) (lf 1138821)) (node (lf 1269911) (lf 864785697394393132) (lf 1269911) (lf 1269911)) (node (lf 15638143113) (lf 9150422813661565763608) (lf 15638143113) (lf 15638143113)) (node (lf 16846250155) (lf 9150548930943806783542) (lf 16846250155) (lf 16846250155))) (node (node (lf 2885804043) (lf 3293523) (lf 81373255860236) (lf 2885804043)) (node (lf 58827831894059) (lf 102265520914490) (lf 58827831894059) (lf 58827831894059)) (node (lf 117112149942421) (lf 783712104586002460) (lf 117112149942421) (lf 117112149942421)) (node (lf 1675405039932162148) (lf 136353669906528) (lf 1675405039932162148) (lf 1675405039932162148))) (node (node (lf 1220629) (lf 3219847) (lf 13288128548) (lf 1220629)) (node (lf 101717107859607) (lf 702645106632753168) (lf 101717107859607) (lf 101717107859607)) (node (lf 104576584825608357357895706) (lf 1116998271979421760) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 141303956185273) (lf 1004421473555382284) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 119307817394325) (lf 107212584894488) (lf 134152767569976) (lf 119307817394325)) (node (lf 16979959965) (lf 1117010363385823248) (lf 16979959965) (lf 16979959965)) (node (lf 7047258149) (lf 963864884700430380) (lf 7047258149) (lf 7047258149)) (node (lf 2023615) (lf 12819251250) (lf 2023615) (lf 2023615)))) (node (node (node (lf 2483101701) (lf 3522863) (lf 1062972121699680338) (lf 2483101701)) (node (lf 4362346513) (lf 1116987273641295907) (lf 4362346513) (lf 4362346513)) (node (lf 1663117) (lf 116558434009112) (lf 1663117) (lf 1663117)) (node (lf 15906676909) (lf 981886980865081402) (lf 15906676909) (lf 15906676909))) (node (node (lf 9887580933094851559428) (lf 3318163) (lf 107761535320076) (lf 9887580933094851559428)) (node (lf 59926403915789) (lf 1116999922857476160) (lf 59926403915789) (lf 59926403915789)) (node (lf 9003002018649834291348) (lf 116558702313500) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 16980549861) (lf 9298276025712291807322) (lf 16980549861) (lf 16980549861))) (node (node (lf 117108525703317) (lf 107215269134371) (lf 1044942872669356068) (lf 117108525703317)) (node (lf 12416639145) (lf 85768349646864) (lf 12416639145) (lf 12416639145)) (node (lf 139103053766869) (lf 1117010366607327318) (lf 139103053766869) (lf 139103053766869)) (node (lf 16980599027) (lf 909808494965243924) (lf 16980599027) (lf 16980599027))) (node (node (lf 6107144219) (lf 783715955829489692) (lf 134153975529546) (lf 6107144219)) (node (lf 1153027620231119008) (lf 954848893110288408) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 7986815079) (lf 819750797209681966) (lf 7986815079) (lf 7986815079)) (node (lf 17249050817) (lf 14497079384) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 1006706695) (lf 3375425) (lf 6789032397843495747592) (lf 1006706695)) (node (lf 1315106069726666786) (lf 116559910035502) (lf 1315106069726666786) (lf 1315106069726666786)) (node (lf 61028197523471) (lf 9298275989428408090648) (lf 61028197523471) (lf 61028197523471)) (node (lf 62129856946281) (lf 981890278326222912) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 5301723147) (lf 3228009) (lf 8560172032700990390284) (lf 5301723147)) (node (lf 1071961176664260750) (lf 14227865667) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 9076798002144061472918) (lf 864785697729937452) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16712130743) (lf 9127583752) (lf 16712130743) (lf 16712130743))) (node (node (lf 5838659591) (lf 102265520603152) (lf 107763280150566) (lf 5838659591)) (node (lf 136902151184553) (lf 837764092583575568) (lf 136902151184553) (lf 136902151184553)) (node (lf 12987084341976450695256) (lf 8043564137036567134252) (lf 12987084341976450695256) (lf 12987084341976450695256)) (node (lf 14020102025499227619420) (lf 107758515421220) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 51129237069837) (lf 94569274638371) (lf 9002893911361545863218) (lf 51129237069837)) (node (lf 1745093) (lf 92369178198040) (lf 1745093) (lf 1745093)) (node (lf 9076870068535266164902) (lf 95663954706478) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3293449) (lf 1004411580500721714) (lf 3293449) (lf 3293449)))) (node (node (node (lf 9739988966106397196292) (lf 3260743) (lf 118756383326216) (lf 9739988966106397196292)) (node (lf 8486285992611741450374) (lf 1135014320159031342) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 120410819158163) (lf 7084324429206577840156) (lf 120410819158163) (lf 120410819158163)) (node (lf 7718199347) (lf 119853210615886) (lf 7718199347) (lf 7718199347))) (node (node (lf 3422724115) (lf 3457393) (lf 7969795161945964691476) (lf 3422724115)) (node (lf 1466517) (lf 119859854442586) (lf 1466517) (lf 1466517)) (node (lf 14564384921) (lf 100066833055798) (lf 14564384921) (lf 14564384921)) (node (lf 66528305946681) (lf 1062924286098661384) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 18143619751945) (lf 136350381572112) (lf 8707691958588081111082) (lf 18143619751945)) (node (lf 12953542813) (lf 116560446799888) (lf 12953542813) (lf 12953542813)) (node (lf 1876163) (lf 9297996777246626889772) (lf 1876163) (lf 1876163)) (node (lf 1007711) (lf 14966636582) (lf 1007711) (lf 1007711))) (node (node (lf 10537312397) (lf 11275075651) (lf 9003002007648207601732) (lf 10537312397)) (node (lf 15637995717) (lf 7084333434206809341976) (lf 15637995717) (lf 15637995717)) (node (lf 1117020816129425576) (lf 1135002771931398190) (lf 1117020816129425576) (lf 1117020816129425576)) (node (lf 3326229) (lf 1099000916973879352) (lf 3326229) (lf 3326229))))) (node (node (node (node (lf 1138823) (lf 3162407) (lf 1062958370959122502) (lf 1138823)) (node (lf 1564823) (lf 107213927071788) (lf 1564823) (lf 1564823)) (node (lf 50033081278475) (lf 864774697781821464) (lf 50033081278475) (lf 50033081278475)) (node (lf 68727060930667) (lf 1116992771199991862) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 9597722763) (lf 3424599) (lf 7969660049559096819724) (lf 9597722763)) (node (lf 129204361732267) (lf 1135009371618508858) (lf 129204361732267) (lf 129204361732267)) (node (lf 121510599237781) (lf 9150404801462079504412) (lf 121510599237781) (lf 121510599237781)) (node (lf 136905641320661) (lf 1135043459767304312) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 10182728842672787832836) (lf 3506557) (lf 14764703780) (lf 10182728842672787832836)) (node (lf 7010591510958326464662) (lf 864774695634010128) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9224371956933029675162) (lf 119858042454094) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 9445854497302812229816) (lf 1099000914021089292) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 101715631349897) (lf 981891931351760920) (lf 118760409858116) (lf 101715631349897)) (node (lf 516151) (lf 1135026961187029008) (lf 516151) (lf 516151)) (node (lf 7852564549) (lf 981879283209945132) (lf 7852564549) (lf 7852564549)) (node (lf 2105473) (lf 13153894463) (lf 2105473) (lf 2105473)))) (node (node (node (lf 4630618117) (lf 3309875) (lf 1044953867785855064) (lf 4630618117)) (node (lf 12953329821) (lf 1135001672419401772) (lf 12953329821) (lf 12953329821)) (node (lf 1810629) (lf 963853889584152600) (lf 1810629) (lf 1810629)) (node (lf 7584211051) (lf 963875879145553984) (lf 7584211051) (lf 7584211051))) (node (node (lf 10537246859) (lf 3473761) (lf 127552744914956) (lf 10537246859)) (node (lf 129753983303820) (lf 117660831105102) (lf 129753983303820) (lf 129753983303820)) (node (lf 48934106587159) (lf 963856088607408156) (lf 48934106587159) (lf 48934106587159)) (node (lf 2023543) (lf 1135043453861691504) (lf 2023543) (lf 2023543))) (node (node (lf 10537312389) (lf 89620666875920) (lf 972892974139195428) (lf 10537312389)) (node (lf 106115288719513) (lf 102265856147472) (lf 106115288719513) (lf 106115288719513)) (node (lf 139103053766813) (lf 1117012565630582874) (lf 139103053766813) (lf 139103053766813)) (node (lf 16846315707) (lf 990873288258060308) (lf 16846315707) (lf 16846315707))) (node (node (lf 10537361555) (lf 878307490923020316) (lf 129756868477016) (lf 10537361555)) (node (lf 614467) (lf 702645112269930520) (lf 614467) (lf 614467)) (node (lf 7986798663) (lf 8043618181331607306286) (lf 7986798663) (lf 7986798663)) (node (lf 3187075) (lf 14765514844) (lf 3187075) (lf 3187075)))) (node (node (node (lf 4765048839) (lf 3506497) (lf 7231790284410349322248) (lf 4765048839)) (node (lf 1368103) (lf 981891932828155950) (lf 1368103) (lf 1368103)) (node (lf 1728595) (lf 864783497901375516) (lf 1728595) (lf 1728595)) (node (lf 1657386792662171752) (lf 1135012667535917120) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 11745222795) (lf 3506539) (lf 882786895388770324) (lf 11745222795)) (node (lf 63225878437907) (lf 14227996739) (lf 63225878437907) (lf 63225878437907)) (node (lf 53332287348761) (lf 981879288041783340) (lf 53332287348761) (lf 53332287348761)) (node (lf 16577781943) (lf 882810539452432392) (lf 16577781943) (lf 16577781943))) (node (node (lf 12282175639) (lf 10939383824) (lf 97867943788586) (lf 12282175639)) (node (lf 1531963) (lf 963864884028997648) (lf 1531963) (lf 1531963)) (node (lf 12987084341976450662432) (lf 9297942734051098345516) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 16980599029) (lf 111057050353700) (lf 16980599029) (lf 16980599029))) (node (node (lf 85837127537679366701088780) (lf 95668787241006) (lf 8117450199120411656248) (lf 85837127537679366701088780)) (node (lf 56630687948871) (lf 6715389545532692463640) (lf 56630687948871) (lf 56630687948871)) (node (lf 13282196226605860044900) (lf 981901278676992046) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3244301) (lf 1099000916571226162) (lf 3244301) (lf 3244301)))) (node (node (node (lf 92919001325703) (lf 3195211) (lf 7969822176946659196936) (lf 92919001325703)) (node (lf 128105521160359) (lf 963870386754863158) (lf 128105521160359) (lf 128105521160359)) (node (lf 8929206034056162730178) (lf 8043555121041219354652) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 16577880275) (lf 138546787385422) (lf 16577880275) (lf 16577880275))) (node (node (lf 5570256915) (lf 3178869) (lf 7969876226739257507860) (lf 5570256915)) (node (lf 2007225) (lf 1135026965952036954) (lf 2007225) (lf 2007225)) (node (lf 136903762026649) (lf 1116992774421282870) (lf 136903762026649) (lf 136903762026649)) (node (lf 113643749955258445950812216) (lf 1004393985764278284) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 48932092911641) (lf 878287699444989976) (lf 115460666966066) (lf 48932092911641)) (node (lf 2072763) (lf 116561117970448) (lf 2072763) (lf 2072763)) (node (lf 1892547) (lf 864785693971841068) (lf 1892547) (lf 1892547)) (node (lf 115457138689183988937637950) (lf 1004411579695415334) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 270363) (lf 11275206723) (lf 8707854103567829532742) (lf 270363)) (node (lf 1630345) (lf 9150368770466037219352) (lf 1630345) (lf 1630345)) (node (lf 7315742763) (lf 864791189248278582) (lf 7315742763) (lf 7315742763)) (node (lf 3375389) (lf 1004413780731969604) (lf 3375389) (lf 3375389)))))) (node (node (node (node (node (lf 155653) (lf 3408159) (lf 1044942872669577284) (lf 155653)) (node (lf 778255) (lf 783720904101576748) (lf 778255) (lf 778255)) (node (lf 1613961) (lf 7896026202248525037592) (lf 1613961) (lf 1613961)) (node (lf 16040960235) (lf 1116992771199713334) (lf 16040960235) (lf 16040960235))) (node (node (lf 11342520453) (lf 3359055) (lf 8560172030501967134728) (lf 11342520453)) (node (lf 127554691580040) (lf 1116999922186387510) (lf 127554691580040) (lf 127554691580040)) (node (lf 121510599237843) (lf 6862972507520915324956) (lf 121510599237843) (lf 121510599237843)) (node (lf 9224480056519836713138) (lf 1117010369560117334) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 14161191059) (lf 3252619) (lf 11140382756) (lf 14161191059)) (node (lf 31339772796967) (lf 136352529055840) (lf 31339772796967) (lf 31339772796967)) (node (lf 51133398278171) (lf 1116994973444538426) (lf 51133398278171) (lf 51133398278171)) (node (lf 136905775456441) (lf 1004400582834143244) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 84122774184073) (lf 774702703288090648) (lf 134152364916786) (lf 84122774184073)) (node (lf 2072769) (lf 117661971955728) (lf 2072769) (lf 2072769)) (node (lf 1990851) (lf 1116987273641574444) (lf 1990851) (lf 1990851)) (node (lf 2105535) (lf 1099000915765919782) (lf 2105535) (lf 2105535)))) (node (node (node (lf 1597579) (lf 3162411) (lf 1004421477716131914) (lf 1597579)) (node (lf 2214830105) (lf 981879282807103532) (lf 2214830105) (lf 2214830105)) (node (lf 12175328519691862294538) (lf 963853888912998424) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 13429734148749317144620) (lf 963886880972783674) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 11476885643) (lf 3342681) (lf 828739301008506892) (lf 11476885643)) (node (lf 8633859947400709554314) (lf 963877535526600768) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 121510330671253) (lf 116558702166044) (lf 121510330671253) (lf 121510330671253)) (node (lf 139104933028069) (lf 1135024762163822678) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 10268876947) (lf 3441023) (lf 891810587452260388) (lf 10268876947)) (node (lf 1515577) (lf 1116976278524854288) (lf 1515577) (lf 1515577)) (node (lf 53332555816989) (lf 119860995883098) (lf 53332555816989) (lf 53332555816989)) (node (lf 8389615731) (lf 801722103908155412) (lf 8389615731) (lf 8389615731))) (node (node (lf 7969822190145161576596) (lf 1116982327987077144) (lf 115462009143366) (lf 7969822190145161576596)) (node (lf 1564847) (lf 1135043453861691408) (lf 1564847) (lf 1564847)) (node (lf 15638241477) (lf 1116987273641721900) (lf 15638241477) (lf 15638241477)) (node (lf 8658034801) (lf 14966898758) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 10000343173) (lf 3277113) (lf 1062970465587028060) (lf 10000343173)) (node (lf 319523) (lf 864786796906020910) (lf 319523) (lf 319523)) (node (lf 1941645) (lf 9150566928849641881624) (lf 1941645) (lf 1941645)) (node (lf 7449960495) (lf 116561118232640) (lf 7449960495) (lf 7449960495))) (node (node (lf 774704907278172292) (lf 3195235) (lf 7969795157547918180364) (lf 774704907278172292)) (node (lf 11142328850567594852366) (lf 13087146062) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 103367511432038939215151126) (lf 1116978477548699676) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 7986896983) (lf 666607518017028104) (lf 7986896983) (lf 7986896983))) (node (node (lf 1237015) (lf 94568939094032) (lf 1044956066809085988) (lf 1237015)) (node (lf 12953526441) (lf 119858042454032) (lf 12953526441) (lf 12953526441)) (node (lf 1826911) (lf 136350717116528) (lf 1826911) (lf 1826911)) (node (lf 2072701) (lf 122606955348004) (lf 2072701) (lf 2072701))) (node (node (lf 12550627467) (lf 981891931620196380) (lf 129757942218856) (lf 12550627467)) (node (lf 1728707) (lf 819747501359153176) (lf 1728707) (lf 1728707)) (node (lf 15638257863) (lf 864786791201767470) (lf 15638257863) (lf 15638257863)) (node (lf 3293443) (lf 15571083368) (lf 3293443) (lf 3293443)))) (node (node (node (lf 11208351879) (lf 3227973) (lf 972852292208590856) (lf 11208351879)) (node (lf 96218610196615) (lf 95665028186147) (lf 96218610196615) (lf 96218610196615)) (node (lf 12470512451469747699730) (lf 92369446502428) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 7986913395) (lf 119860995244110) (lf 7986913395) (lf 7986913395))) (node (node (lf 1224988445433233416) (lf 3309933) (lf 101165002326036) (lf 1224988445433233416)) (node (lf 16308953267) (lf 117658683703382) (lf 16308953267) (lf 16308953267)) (node (lf 1549304248486510616) (lf 116559910862894) (lf 1549304248486510616) (lf 1549304248486510616)) (node (lf 66528440393785) (lf 1004411577682149384) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 14429642887) (lf 117660831105040) (lf 115460130095146) (lf 14429642887)) (node (lf 12550824107) (lf 1135001672419213328) (lf 12550824107) (lf 12550824107)) (node (lf 942183) (lf 9150404810258172526636) (lf 942183) (lf 942183)) (node (lf 16980549869) (lf 120952655151140) (lf 16980549869) (lf 16980549869))) (node (node (lf 86322065875085) (lf 13087604814) (lf 8707854095871248138296) (lf 86322065875085)) (node (lf 12027736546106338197510) (lf 7895981166252251250712) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16712016103) (lf 963865984212058158) (lf 16712016103) (lf 16712016103)) (node (lf 3490065) (lf 1004413779926663224) (lf 3490065) (lf 3490065))))) (node (node (node (node (lf 155659) (lf 3522847) (lf 909835982755938374) (lf 155659)) (node (lf 1319055) (lf 837764092583575587) (lf 1319055) (lf 1319055)) (node (lf 1908953) (lf 9297978751853001097240) (lf 1908953) (lf 1908953)) (node (lf 16040943819) (lf 1117009268035223606) (lf 16040943819) (lf 16040943819))) (node (node (lf 1006739467) (lf 3162451) (lf 8707854069482969071624) (lf 1006739467)) (node (lf 1400875) (lf 102265520767034) (lf 1400875) (lf 1400875)) (node (lf 134705007206611) (lf 7895990175650529263644) (lf 134705007206611) (lf 134705007206611)) (node (lf 13724936103172250681444) (lf 1117012568583372890) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 14161240211) (lf 3506553) (lf 11945787428) (lf 14161240211)) (node (lf 65424633159703) (lf 138549404860528) (lf 65424633159703) (lf 65424633159703)) (node (lf 50033349713947) (lf 981890283158061120) (lf 50033349713947) (lf 50033349713947)) (node (lf 136905641238745) (lf 909804096918732812) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 119307280507017) (lf 878304192119652376) (lf 120958627840056) (lf 119307280507017)) (node (lf 1417373) (lf 136353669906448) (lf 1417373) (lf 1417373)) (node (lf 7315726437) (lf 116559776186412) (lf 7315726437) (lf 7315726437)) (node (lf 2056383) (lf 1004421475568648234) (lf 2056383) (lf 2056383)))) (node (node (node (lf 1089541) (lf 3326251) (lf 1099000918181838922) (lf 1089541)) (node (lf 2214797329) (lf 94565516541987) (lf 2214797329) (lf 2214797329)) (node (lf 1663173) (lf 963886878691082264) (lf 1663173) (lf 1663173)) (node (lf 16980484331) (lf 963872581281824826) (lf 16980484331) (lf 16980484331))) (node (node (lf 15944059559947) (lf 3178845) (lf 93467883945996) (lf 15944059559947)) (node (lf 24741897609229) (lf 105564055928896) (lf 24741897609229) (lf 24741897609229)) (node (lf 8117540287063797563540) (lf 1134992876326469660) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 16712114405) (lf 1117012562409160794) (lf 16712114405) (lf 16712114405))) (node (node (lf 14295408787) (lf 107212584542232) (lf 990893079265738788) (lf 14295408787)) (node (lf 66524816023577) (lf 783712100156669968) (lf 66524816023577) (lf 66524816023577)) (node (lf 1567305453124927516) (lf 138552693555324) (lf 1567305453124927516) (lf 1567305453124927516)) (node (lf 8255332411) (lf 1004410478975811604) (lf 8255332411) (lf 8255332411))) (node (node (lf 1269787) (lf 774708756574732316) (lf 118760812511306) (lf 1269787)) (node (lf 11806492703664705568800) (lf 6715317487938654404632) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 1099008067021611204) (lf 9298276000423524368428) (lf 1099008067021611204) (lf 1099008067021611204)) (node (lf 8657969217) (lf 14094426194) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 13221666949) (lf 3506491) (lf 5460866824533992112136) (lf 13221666949)) (node (lf 1400995) (lf 107214061289518) (lf 1400995) (lf 1400995)) (node (lf 1062970471896088716) (lf 1134990677303361560) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 16040943791) (lf 963875879816708160) (lf 16040943791) (lf 16040943791))) (node (node (lf 3154255887) (lf 3342691) (lf 8117396131735627300876) (lf 3154255887)) (node (lf 131403384938639) (lf 117661972848726) (lf 131403384938639) (lf 131403384938639)) (node (lf 9076798002144061571270) (lf 783720904437121068) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16712130803) (lf 122604673597448) (lf 16712130803) (lf 16712130803))) (node (node (lf 5838675991) (lf 107214061027344) (lf 1099005860212703268) (lf 5838675991)) (node (lf 16711622825) (lf 138549740404752) (lf 16711622825) (lf 16711622825)) (node (lf 778319) (lf 7084333445201925619756) (lf 778319) (lf 778319)) (node (lf 68727329366109) (lf 122607492284452) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 1286173) (lf 107212853608476) (lf 7305739413381651562546) (lf 1286173)) (node (lf 1459221259480481796) (lf 963862689435271192) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 16577781959) (lf 9150449847353957941294) (lf 16577781959) (lf 16577781959)) (node (lf 3178761) (lf 16375513183) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1122313) (lf 3162439) (lf 97865662087176) (lf 1122313)) (node (lf 127005875364007) (lf 1116988376039227438) (lf 127005875364007) (lf 127005875364007)) (node (lf 133605092925651) (lf 6420241642551826022428) (lf 133605092925651) (lf 133605092925651)) (node (lf 7986896979) (lf 138552693194830) (lf 7986896979) (lf 7986896979))) (node (node (lf 1204243) (lf 3375473) (lf 127553281785876) (lf 1204243)) (node (lf 1515699) (lf 1117010366271782998) (lf 1515699) (lf 1515699)) (node (lf 136903762043093) (lf 1135002774884286510) (lf 136903762043093) (lf 136903762043093)) (node (lf 70926621122649) (lf 1004418174752014344) (lf 70926621122649) (lf 70926621122649))) (node (node (lf 13745439023113) (lf 13087014928) (lf 129753781469226) (lf 13745439023113)) (node (lf 9224227823600260169882) (lf 95663954444304) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1892581) (lf 837764095133827116) (lf 1892581) (lf 1892581)) (node (lf 1056879) (lf 129757338239012) (lf 1056879) (lf 1056879))) (node (node (lf 88521223348365) (lf 119859855032410) (lf 8707836088069808390212) (lf 88521223348365)) (node (lf 1035945575395639430) (lf 9150359763266782461976) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 136904835899561) (lf 1116988373153349678) (lf 136904835899561) (lf 136904835899561)) (node (lf 3227925) (lf 1004421476508172344) (lf 3227925) (lf 3227925))))) (node (node (node (node (lf 1204357) (lf 3260709) (lf 990900776048754758) (lf 1204357)) (node (lf 1269903) (lf 864785690951942188) (lf 1269903) (lf 1269903)) (node (lf 1044953874094915720) (lf 864774696573861912) (lf 1044953874094915720) (lf 1044953874094915720)) (node (lf 15772246187) (lf 9150566945342316298294) (lf 15772246187) (lf 15772246187))) (node (node (lf 5033287691) (lf 3342675) (lf 6789068428839538032652) (lf 5033287691)) (node (lf 90068884478223274941366282) (lf 107214866743354) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 134704470319253) (lf 9150368772665060474908) (lf 134704470319253) (lf 134704470319253)) (node (lf 1675407238955417700) (lf 138552693194848) (lf 1675407238955417700) (lf 1675407238955417700))) (node (node (lf 15944596496403) (lf 3375485) (lf 13556596772) (lf 15944596496403)) (node (lf 135802102669479) (lf 92369177477136) (lf 135802102669479) (lf 135802102669479)) (node (lf 138003542139091) (lf 1135012670488936512) (lf 138003542139091) (lf 138003542139091)) (node (lf 136904835801273) (lf 990868890211549196) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 101715094446217) (lf 116561320017944) (lf 108864805060676) (lf 101715094446217)) (node (lf 1135012671697289372) (lf 1135024762163740688) (lf 1135012671697289372) (lf 1135012671697289372)) (node (lf 7852630117) (lf 963864885774172204) (lf 7852630117) (lf 7852630117)) (node (lf 1958111) (lf 14966734898) (lf 1958111) (lf 1958111)))) (node (node (node (lf 4630585349) (lf 3162419) (lf 1099000918718709842) (lf 4630585349)) (node (lf 6509830161) (lf 1116987273641484332) (lf 6509830161) (lf 6509830161)) (node (lf 14832722117) (lf 1117009266021957656) (lf 14832722117) (lf 14832722117)) (node (lf 16980484269) (lf 1135009369001033786) (lf 16980484269) (lf 16980484269))) (node (node (lf 9887652990688889487364) (lf 3375457) (lf 108861046964236) (lf 9887652990688889487364)) (node (lf 11611234445) (lf 1135012670153392192) (lf 11611234445) (lf 11611234445)) (node (lf 1761367) (lf 116558702444572) (lf 1761367) (lf 1761367)) (node (lf 16980549845) (lf 136347495825504) (lf 16980549845) (lf 16980549845))) (node (node (lf 10268876933) (lf 119859854393379) (lf 1062957271447273508) (lf 10268876933)) (node (lf 12416639129) (lf 1134992876326060048) (lf 12416639129) (lf 12416639129)) (node (lf 121510733455517) (lf 1135024765116842070) (lf 121510733455517) (lf 121510733455517)) (node (lf 16980599019) (lf 945837291984273428) (lf 16980599019) (lf 16980599019))) (node (node (lf 3959644179) (lf 878297595318222876) (lf 118761349382226) (lf 3959644179)) (node (lf 1597507) (lf 7895909108658213191704) (lf 1597507) (lf 1597507)) (node (lf 7047274567) (lf 9150404811357684154414) (lf 7047274567) (lf 7047274567)) (node (lf 17249018049) (lf 14496292952) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 1543577607) (lf 3408193) (lf 7969624018563054534664) (lf 1543577607)) (node (lf 10773348923200854310916) (lf 116561320198190) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 12322920488879339946054) (lf 774711505353801756) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 70926084186217) (lf 9150566950839874437184) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 3154239495) (lf 3260777) (lf 9932406804) (lf 3154239495)) (node (lf 1071961176664227982) (lf 14228676704) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 9076798001593970114710) (lf 94569274916908) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16577880279) (lf 14966390792) (lf 16577880279) (lf 16577880279))) (node (node (lf 5838921751) (lf 107214866432016) (lf 118758396592166) (lf 5838921751)) (node (lf 136902151184537) (lf 864785690750451728) (lf 136902151184537) (lf 136902151184537)) (node (lf 12986944728738600517664) (lf 783720899605282860) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 14020102025499227553884) (lf 122608700391460) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 51129505521677) (lf 94569275613228) (lf 9002902918560800620594) (lf 51129505521677)) (node (lf 1613957) (lf 1116985076766146584) (lf 1613957) (lf 1613957)) (node (lf 1908841) (lf 1116988373153202222) (lf 1908841) (lf 1908841)) (node (lf 3326217) (lf 1004418177570586674) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1188959098322862084) (lf 3293511) (lf 120955406614536) (lf 1188959098322862084)) (node (lf 8486322021408760414342) (lf 864791194952532022) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 133604958691475) (lf 774704903049543708) (lf 133604958691475) (lf 133604958691475)) (node (lf 16577896691) (lf 1135026961187029070) (lf 16577896691) (lf 16577896691))) (node (node (lf 5570207763) (lf 3482023) (lf 7231952420594004721684) (lf 5570207763)) (node (lf 2007219) (lf 119857707090010) (lf 2007219) (lf 2007219)) (node (lf 136903762043033) (lf 116560447733814) (lf 136903762043033) (lf 136903762043033)) (node (lf 70926621024345) (lf 1062972116733624328) (lf 70926621024345) (lf 70926621024345))) (node (node (lf 31337759285257) (lf 136352529055760) (lf 8560280135584721895466) (lf 31337759285257)) (node (lf 16980123835) (lf 963870381587218448) (lf 16980123835) (lf 16980123835)) (node (lf 1876131) (lf 864785691690139692) (lf 1876131) (lf 1876131)) (node (lf 974959) (lf 1004400584578973734) (lf 974959) (lf 974959))) (node (node (lf 14832345237) (lf 13087604832) (lf 8707908145663846449220) (lf 14832345237)) (node (lf 13356277897) (lf 954858788715085848) (lf 13356277897) (lf 13356277897)) (node (lf 1925227) (lf 9298276001523035996206) (lf 1925227) (lf 1925227)) (node (lf 3375385) (lf 891820484734795844) (lf 3375385) (lf 3375385))))) (node (node (node (node (lf 1204359) (lf 3227943) (lf 1062972120894373958) (lf 1204359)) (node (lf 1826967) (lf 116559775629347) (lf 1826967) (lf 1826967)) (node (lf 58829979607051) (lf 864774698855563288) (lf 58829979607051) (lf 58829979607051)) (node (lf 68727060930661) (lf 9298276005921082507318) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 10403029131) (lf 3178841) (lf 8117234002149041668108) (lf 10403029131)) (node (lf 102816082649227) (lf 1135014320964337722) (lf 102816082649227) (lf 102816082649227)) (node (lf 134704738771141) (lf 954868684588318748) (lf 134704738771141) (lf 134704738771141)) (node (lf 16712114419) (lf 981902372954128470) (lf 16712114419) (lf 16712114419))) (node (node (lf 1243008891927830546) (lf 3539325) (lf 15570108452) (lf 1243008891927830546)) (node (lf 9076653869361651925158) (lf 116558433288208) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 9224371956933029609626) (lf 11275075662) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 9187586568371679461560) (lf 122605478903828) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 119307817394313) (lf 89620398997528) (lf 120959433146436) (lf 119307817394313)) (node (lf 516143) (lf 7516979216) (lf 516143) (lf 516143)) (node (lf 7852564517) (lf 981879284283686956) (lf 7852564517) (lf 7852564517)) (node (lf 8658067577) (lf 13154902084) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 2483200005) (lf 3326259) (lf 1062968266563772504) (lf 2483200005)) (node (lf 12953329817) (lf 1135014320024813612) (lf 12953329817) (lf 12953329817)) (node (lf 1941701) (lf 963853890657894424) (lf 1941701) (lf 1941701)) (node (lf 7584211047) (lf 105559559356480) (lf 7584211047) (lf 7584211047))) (node (node (lf 11610988683) (lf 3490145) (lf 129751768203276) (lf 11610988683)) (node (lf 1433647) (lf 119859854393422) (lf 1433647) (lf 1433647)) (node (lf 65426915254343) (lf 9150548916650155622428) (lf 65426915254343) (lf 65426915254343)) (node (lf 8121147507) (lf 14965792804) (lf 8121147507) (lf 8121147507))) (node (node (lf 117108525670533) (lf 107212852920336) (lf 990910671452045348) (lf 117108525670533)) (node (lf 136902151184567) (lf 105564391079952) (lf 136902151184567) (lf 136902151184567)) (node (lf 16980353237) (lf 1135026964140097626) (lf 16980353237) (lf 16980353237)) (node (lf 16846250203) (lf 1044916484390510612) (lf 16846250203) (lf 16846250203))) (node (node (lf 10537361547) (lf 89620667285532) (lf 134154915053656) (lf 10537361547)) (node (lf 680003) (lf 9150287705672744402968) (lf 680003) (lf 680003)) (node (lf 7986798631) (lf 837765194645454894) (lf 7986798631) (lf 7986798631)) (node (lf 3195139) (lf 14764728412) (lf 3195139) (lf 3195139)))) (node (node (node (lf 9597689991) (lf 3522881) (lf 8707529810309797806088) (lf 9597689991)) (node (lf 56628540137479) (lf 95663954444323) (lf 56628540137479) (lf 56628540137479)) (node (lf 63228026216531) (lf 92369446354972) (lf 63228026216531) (lf 63228026216531)) (node (lf 1657395039200723052) (lf 1116998268758130752) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 11745222791) (lf 3178861) (lf 972858889278357524) (lf 11745222791)) (node (lf 11289920813158002606098) (lf 14228676720) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 66526426882073) (lf 94569275064364) (lf 66526426882073) (lf 66526426882073)) (node (lf 16577650871) (lf 882780300131205128) (lf 16577650871) (lf 16577650871))) (node (node (lf 14429659287) (lf 13086867472) (lf 101166478721066) (lf 14429659287)) (node (lf 67623924949035) (lf 981879282806915088) (lf 67623924949035) (lf 67623924949035)) (node (lf 843877) (lf 7084369473998944649260) (lf 843877) (lf 843877)) (node (lf 16980599021) (lf 122609103093796) (lf 16980599021) (lf 16980599021))) (node (node (lf 10478164982626875818004) (lf 105564391079971) (lf 8707746009480191049784) (lf 10478164982626875818004)) (node (lf 47834057990151) (lf 6862963498122637312024) (lf 47834057990151) (lf 47834057990151)) (node (lf 1621357445551800420) (lf 116559910273070) (lf 1621357445551800420) (lf 1621357445551800420)) (node (lf 3293453) (lf 882806688410271800) (lf 3293453) (lf 3293453)))) (node (node (node (lf 10268778631) (lf 3244363) (lf 8707691939896383438856) (lf 10268778631)) (node (lf 128104447402121) (lf 963877534855512118) (lf 128104447402121) (lf 128104447402121)) (node (lf 8043744303020015894674) (lf 774704904257503260) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16577880243) (lf 1135043453861691470) (lf 16577880243) (lf 16577880243))) (node (node (lf 5570453523) (lf 3195253) (lf 8560172037099036901396) (lf 5570453523)) (node (lf 16443187349) (lf 10939662432) (lf 16443187349) (lf 16443187349)) (node (lf 16711884953) (lf 1135007172930797622) (lf 16711884953) (lf 16711884953)) (node (lf 113643749955258445145505848) (lf 860280996711710732) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 48932092846089) (lf 92369916723224) (lf 118759201898546) (lf 48932092846089)) (node (lf 16980074669) (lf 105559559241744) (lf 16980074669) (lf 16980074669)) (node (lf 1892515) (lf 9150449846254446313516) (lf 1892515) (lf 1892515)) (node (lf 2105595) (lf 1004413778718703654) (lf 2105595) (lf 2105595))) (node (node (lf 270351) (lf 13087604848) (lf 8707908158857985982556) (lf 270351)) (node (lf 14564253833) (lf 9297942723055982067736) (lf 14564253833) (lf 14564253833)) (node (lf 7449960523) (lf 954868686333149238) (lf 7449960523) (lf 7449960523)) (node (lf 3391773) (lf 1004418178778546244) (lf 3391773) (lf 3391773)))))) (node (node (node (node (node (lf 286725) (lf 3440927) (lf 1062957271447494724) (lf 286725)) (node (lf 86441664369572614215221262) (lf 783720897659125804) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 15638143173) (lf 819738701508034584) (lf 15638143173) (lf 15638143173)) (node (lf 16846266603) (lf 981901279213862966) (lf 16846266603) (lf 16846266603))) (node (node (lf 11342651529) (lf 3457359) (lf 8707745983091911983112) (lf 11342651529)) (node (lf 1044936279962468488) (lf 1135014320695902262) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 134704738771155) (lf 7084333436405832597532) (lf 134704738771155) (lf 134704738771155)) (node (lf 2007157) (lf 1135024768069632086) (lf 2007157) (lf 2007157))) (node (node (lf 12013723795) (lf 3375481) (lf 11408850980) (lf 12013723795)) (node (lf 31339772796951) (lf 138549404860512) (lf 31339772796951) (lf 31339772796951)) (node (lf 67626206978123) (lf 105564391194688) (lf 67626206978123) (lf 67626206978123)) (node (lf 141303956283625) (lf 882782499154460684) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 101715094462613) (lf 878296495538143256) (lf 107764488110136) (lf 101715094462613)) (node (lf 12953428125) (lf 119860995244048) (lf 12953428125) (lf 12953428125)) (node (lf 1990819) (lf 963886880033259564) (lf 1990819) (lf 1990819)) (node (lf 2056439) (lf 12819185706) (lf 2056439) (lf 2056439)))) (node (node (node (lf 1335443) (lf 3244331) (lf 990902975072010314) (lf 1335443)) (node (lf 2214830097) (lf 981891932693938220) (lf 2214830097) (lf 2214830097)) (node (lf 15772377291) (lf 83569326800920) (lf 15772377291) (lf 15772377291)) (node (lf 13429788193594314407980) (lf 116560715579450) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 13624500363) (lf 3359067) (lf 972854491231846412) (lf 13624500363)) (node (lf 8633913990596238000266) (lf 981891934036115520) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 134705007206549) (lf 981870486714171420) (lf 134705007206549) (lf 134705007206549)) (node (lf 139104933028053) (lf 1117010363386036310) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 117108257235091) (lf 3473791) (lf 945853783786012708) (lf 117108257235091)) (node (lf 35737953558553) (lf 1134990677302771728) (lf 35737953558553) (lf 35737953558553)) (node (lf 68725718605853) (lf 14228455520) (lf 68725718605853) (lf 68725718605853)) (node (lf 8389615707) (lf 1004400583371014164) (lf 8389615707) (lf 8389615707))) (node (node (lf 7969822186296669536392) (lf 1116999920173121560) (lf 118760544075846) (lf 7969822186296669536392)) (node (lf 1581121) (lf 756690509505986584) (lf 1581121) (lf 1581121)) (node (lf 16443613413) (lf 1135001672419639340) (lf 16443613413) (lf 16443613413)) (node (lf 8658034785) (lf 13557555274) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 13221568645) (lf 3359035) (lf 1062972122370768988) (lf 13221568645)) (node (lf 352291) (lf 864786790463569966) (lf 352291) (lf 352291)) (node (lf 15906611397) (lf 9298140881439586730008) (lf 15906611397) (lf 15906611397)) (node (lf 7449927727) (lf 116561118363712) (lf 7449927727) (lf 7449927727))) (node (node (lf 1171471) (lf 3228003) (lf 8707664920497642422284) (lf 1171471)) (node (lf 11142328850567594819598) (lf 136352529055822) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 103367511432038939215052822) (lf 1116978477548830748) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 7986896951) (lf 1004384089891045384) (lf 7986896951) (lf 7986896951))) (node (node (lf 1677910035) (lf 94562496643088) (lf 1062970465587003428) (lf 1677910035)) (node (lf 12953526425) (lf 11275075600) (lf 12953526425) (lf 12953526425)) (node (lf 794719) (lf 138549740404848) (lf 794719) (lf 794719)) (node (lf 68727732084845) (lf 516132) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 14698111115) (lf 89620667432988) (lf 134155988795496) (lf 14698111115)) (node (lf 1613893) (lf 864783497632940056) (lf 1613893) (lf 1613893)) (node (lf 15638257831) (lf 954868685796278318) (lf 15638257831) (lf 15638257831)) (node (lf 3318163) (lf 15839256684) (lf 3318163) (lf 3318163)))) (node (node (node (lf 11208417415) (lf 3260741) (lf 990866690986508296) (lf 11208417415)) (node (lf 127005338443943) (lf 95668451278894) (lf 127005338443943) (lf 127005338443943)) (node (lf 12470512453668770955282) (lf 92369446633500) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 8255348851) (lf 14227865678) (lf 8255348851) (lf 8255348851))) (node (node (lf 1224996691971784716) (lf 3342701) (lf 107762072190996) (lf 1224996691971784716)) (node (lf 12550824083) (lf 117660831187030) (lf 12550824083) (lf 12550824083)) (node (lf 12691900407449987498008) (lf 981880387553411118) (lf 12691900407449987498008) (lf 12691900407449987498008)) (node (lf 66528440295513) (lf 909801897895477256) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 14429905047) (lf 119857706909712) (lf 118758665027626) (lf 14429905047)) (node (lf 16845856947) (lf 837765192095219728) (lf 16845856947) (lf 16845856947)) (node (lf 942187) (lf 9297978762848117375020) (lf 942187) (lf 942187)) (node (lf 16980549853) (lf 122610311200804) (lf 16980549853) (lf 16980549853))) (node (node (lf 10537361557) (lf 14228676776) (lf 8707755023276515573828) (lf 10537361557)) (node (lf 12027736550504384708614) (lf 8043555118842196099096) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 136904835915945) (lf 9150548926545760272430) (lf 136904835915945) (lf 136904835915945)) (node (lf 3522833) (lf 1004418177973239864) (lf 3522833) (lf 3522833))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3178789) (lf 1004413780866187334) (lf 77978150488493595035746308)) (node (lf 1564833) (lf 837764093187670060) (lf 1564833) (lf 1564833)) (node (lf 1777801) (lf 7084387477402337886232) (lf 1777801) (lf 1777801)) (node (lf 16040943787) (lf 1135023666544738358) (lf 16040943787) (lf 16040943787))) (node (node (lf 2885787659) (lf 3227987) (lf 9003074032256896827400) (lf 2885787659)) (node (lf 32438747504683) (lf 116561320296506) (lf 32438747504683) (lf 32438747504683)) (node (lf 121510330785941) (lf 8043564128240474112028) (lf 121510330785941) (lf 121510330785941)) (node (lf 13724936103172250681444) (lf 1135026967092887642) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 14161436819) (lf 3539321) (lf 12348489764) (lf 14161436819)) (node (lf 93696104730989123407855638) (lf 138551552344176) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 67626072629275) (lf 105564391342144) (lf 67626072629275) (lf 67626072629275)) (node (lf 136905641238713) (lf 1004413776973873164) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 88520954912905) (lf 864780748853870616) (lf 127555697705016) (lf 88520954912905)) (node (lf 2072749) (lf 138552693194768) (lf 2072749) (lf 2072749)) (node (lf 7852597349) (lf 1117009267364134956) (lf 7852597349) (lf 7852597349)) (node (lf 2023663) (lf 1062972119015325738) (lf 2023663) (lf 2023663)))) (node (node (node (lf 872488965) (lf 3359023) (lf 1004421478253002834) (lf 872488965)) (node (lf 4362346521) (lf 94568939651116) (lf 4362346521) (lf 4362346521)) (node (lf 1810635) (lf 981901277200597016) (lf 1810635) (lf 1810635)) (node (lf 15906726061) (lf 9150548933142830039098) (lf 15906726061) (lf 15906726061))) (node (node (lf 15944059559941) (lf 3244381) (lf 97865930522636) (lf 15944059559941)) (node (lf 59926403964965) (lf 107215269527616) (lf 59926403964965) (lf 59926403964965)) (node (lf 9002984002601856041108) (lf 963886878959517724) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 16712114389) (lf 1135026961187078234) (lf 16712114389) (lf 16712114389))) (node (node (lf 86321931657349) (lf 107212852977692) (lf 1062950674377408548) (lf 86321931657349)) (node (lf 1405189058262908952) (lf 864776894657298448) (lf 1405189058262908952) (lf 1405189058262908952)) (node (lf 1567320846287716380) (lf 117659019247702) (lf 1567320846287716380) (lf 1567320846287716380)) (node (lf 8255266907) (lf 891794096455729172) (lf 8255266907) (lf 8255266907))) (node (node (lf 1946378259) (lf 774704902311346204) (lf 120959835799626) (lf 1946378259)) (node (lf 1441222253865320480) (lf 7084252369413516525592) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 1892455) (lf 7084369475098456277038) (lf 1892455) (lf 1892455)) (node (lf 8657838145) (lf 14966997074) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 882786900221427845) (lf 3522875) (lf 630578717038575624) (lf 882786900221427845)) (node (lf 1466531) (lf 116559909863459) (lf 1466531) (lf 1466531)) (node (lf 61028197556295) (lf 1116976278525575192) (lf 61028197556295) (lf 61028197556295)) (node (lf 16040911023) (lf 9150548936441364922432) (lf 16040911023) (lf 16040911023))) (node (node (lf 5301739535) (lf 3178857) (lf 8707691942095406694412) (lf 5301739535)) (node (lf 855780147877691534) (lf 119860996104282) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 8191327264458147414166) (lf 819749701456150572) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16712130791) (lf 1004393985495842824) (lf 16712130791) (lf 16712130791))) (node (node (lf 3691175955) (lf 100066497314832) (lf 1099008059235991588) (lf 3691175955)) (node (lf 16711622809) (lf 783720896249823248) (lf 16711622809) (lf 16711622809)) (node (lf 1827035) (lf 954858790057263148) (lf 1827035) (lf 1827035)) (node (lf 114852675792889672658419804) (lf 101161445556260) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 15944730714125) (lf 1116999920441557020) (lf 7305793456577180106802) (lf 15944730714125)) (node (lf 1459221259480481796) (lf 981877087944785944) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 16577781927) (lf 9298023799943902789678) (lf 16577781927) (lf 16577781927)) (node (lf 3211529) (lf 16376389748) (lf 3211529) (lf 3211529)))) (node (node (node (lf 13745036271623) (lf 3211591) (lf 101164197019656) (lf 13745036271623)) (node (lf 6715398561535624495238) (lf 1116999921649516590) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 118211795902611) (lf 6715389547731715719196) (lf 118211795902611) (lf 118211795902611)) (node (lf 7986896947) (lf 117654187327566) (lf 7986896947) (lf 7986896947))) (node (node (lf 1543675923) (lf 3408241) (lf 129752305074196) (lf 1543675923)) (node (lf 12416606357) (lf 1117010368419266646) (lf 12416606357) (lf 12416606357)) (node (lf 119311441764505) (lf 837769597523804214) (lf 119311441764505) (lf 119311441764505)) (node (lf 66528306077785) (lf 990866691188293640) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 48929945346069) (lf 10939662352) (lf 134151828045866) (lf 48929945346069)) (node (lf 1581243) (lf 1135002771930857488) (lf 1581243) (lf 1581243)) (node (lf 1925349) (lf 837764096207568940) (lf 1925349) (lf 1925349)) (node (lf 1056863) (lf 134155384815652) (lf 1056863) (lf 1056863))) (node (node (lf 10805813389) (lf 11275075619) (lf 9002983993249698086980) (lf 10805813389)) (node (lf 1630405) (lf 9297933715856727310360) (lf 1630405) (lf 1630405)) (node (lf 15638241449) (lf 1135002771931267118) (lf 15638241449) (lf 15638241449)) (node (lf 3277077) (lf 1004423675531460664) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 1335429) (lf 3309861) (lf 1004423676470984774) (lf 1335429)) (node (lf 1826971) (lf 878307491996762156) (lf 1826971) (lf 1826971)) (node (lf 1663051) (lf 954868684319883288) (lf 1663051) (lf 1663051)) (node (lf 9224444023324234301610) (lf 1116992771199860790) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 2885902347) (lf 3359063) (lf 7231790286609372577804) (lf 2885902347)) (node (lf 90068884532266470469812234) (lf 102265521045562) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 121510599237829) (lf 7084369465202851627036) (lf 121510599237829) (lf 121510599237829)) (node (lf 1675407239156768868) (lf 136353669906544) (lf 1675407239156768868) (lf 1675407239156768868))) (node (node (lf 15944596496389) (lf 3391869) (lf 14093533220) (lf 15944596496389)) (node (lf 100617327796375) (lf 774702701744422928) (lf 100617327796375) (lf 100617327796375)) (node (lf 9224371956933029675210) (lf 14228455502) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 9445854497302812360920) (lf 1004423672578670604) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 119307280490633) (lf 963859940656201752) (lf 111063828348996) (lf 119307280490633)) (node (lf 532543) (lf 119853210615824) (lf 532543) (lf 532543)) (node (lf 7315693637) (lf 9150548925446248644652) (lf 7315693637) (lf 7315693637)) (node (lf 1958079) (lf 12819300408) (lf 1958079) (lf 1958079)))) (node (node (node (lf 1409392645) (lf 3195187) (lf 990910671653404760) (lf 1409392645)) (node (lf 6510092321) (lf 1116999921515298860) (lf 6510092321) (lf 6510092321)) (node (lf 15906463941) (lf 1135023664531472408) (lf 15906463941) (lf 15906463941)) (node (lf 1135037413930598572) (lf 9298276008120105762874) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 9887652997285959254020) (lf 3408225) (lf 118756651761676) (lf 9887652997285959254020)) (node (lf 15906218155) (lf 1135014321366990912) (lf 15906218155) (lf 15906218155)) (node (lf 48934106587207) (lf 1117009266290393116) (lf 48934106587207) (lf 48934106587207)) (node (lf 16443547861) (lf 138546787516512) (lf 16443547861) (lf 16443547861))) (node (node (lf 117108257235077) (lf 138551552344099) (lf 1098986069003108388) (lf 117108257235077)) (node (lf 16711622839) (lf 94569274638352) (lf 16711622839) (lf 16711622839)) (node (lf 16980353243) (lf 119858042503258) (lf 16980353243) (lf 16980353243)) (node (lf 16980599003) (lf 1004418175557320724) (lf 16980599003) (lf 16980599003))) (node (node (lf 3959644171) (lf 878301993364799516) (lf 120960775323736) (lf 3959644171)) (node (lf 565315) (lf 8043483061248158040088) (lf 565315) (lf 565315)) (node (lf 7047274535) (lf 7084387489496965791790) (lf 7047274535) (lf 7047274535)) (node (lf 141304157634752) (lf 14967046232) (lf 141304157634752) (lf 141304157634752)))) (node (node (node (lf 2617319431) (lf 3440961) (lf 666607514057605128) (lf 2617319431)) (node (lf 1315106069256880132) (lf 963865988708352046) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 12322920488879339945998) (lf 783718704608559132) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 13577380161132323242088) (lf 105560633245760) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 5301723143) (lf 3309929) (lf 801722100888141844) (lf 5301723143)) (node (lf 1466419) (lf 14227996707) (lf 1466419) (lf 1466419)) (node (lf 1777753) (lf 116559776645164) (lf 1777753) (lf 1777753)) (node (lf 16577880247) (lf 801715506838388744) (lf 16577880247) (lf 16577880247))) (node (node (lf 10268893331) (lf 105564055535632) (lf 129753513033766) (lf 10268893331)) (node (lf 136901614182553) (lf 94563234840592) (lf 136901614182553) (lf 136901614182553)) (node (lf 106390194929471084095537184) (lf 783720900679024684) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 14020102025498824900700) (lf 108858027065380) (lf 14020102025498824900700) (lf 14020102025498824900700))) (node (node (lf 51129237020685) (lf 94569274826796) (lf 7969939293626715226162) (lf 51129237020685)) (node (lf 15369674949) (lf 1134999475275661336) (lf 15369674949) (lf 15369674949)) (node (lf 66528037642343) (lf 1135002771931119662) (lf 66528037642343) (lf 66528037642343)) (node (lf 3178765) (lf 1004421476105519154) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1188963496369373188) (lf 3342663) (lf 129751499767816) (lf 1188963496369373188)) (node (lf 8486322024707295297670) (lf 878307492667850806) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 133605361377491) (lf 954857689471877148) (lf 133605361377491) (lf 133605361377491)) (node (lf 16846332147) (lf 7516979278) (lf 16846332147) (lf 16846332147))) (node (node (lf 3422740499) (lf 3506545) (lf 8707691946493453205524) (lf 3422740499)) (node (lf 16443138197) (lf 119859854573658) (lf 16443138197) (lf 16443138197)) (node (lf 16711885013) (lf 100066833203254) (lf 16711885013) (lf 16711885013)) (node (lf 66527500640313) (lf 1099000913752653832) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 48929945329673) (lf 138549404860432) (lf 101167015591986) (lf 48929945329673)) (node (lf 1532077) (lf 1116992771199516688) (lf 1532077) (lf 1532077)) (node (lf 1925351) (lf 954868685662060588) (lf 1925351) (lf 1925351)) (node (lf 974943) (lf 1004403883113906214) (lf 974943) (lf 974943))) (node (node (lf 14832345229) (lf 11275206691) (lf 9003056050843736145988) (lf 14832345229)) (node (lf 1777863) (lf 7895990173451506008088) (lf 1777863) (lf 1777863)) (node (lf 7449976939) (lf 7084387493895012302902) (lf 7449976939) (lf 7449976939)) (node (lf 3424537) (lf 1004411581708681284) (lf 3424537) (lf 3424537))))) (node (node (node (node (lf 1597575) (lf 3260711) (lf 1099000917913403462) (lf 1597575)) (node (lf 1826959) (lf 116559775817772) (lf 1826959) (lf 1826959)) (node (lf 12175328519692063694914) (lf 9150449835259330035736) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 62129722662957) (lf 954868686601584698) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 11476770955) (lf 3211609) (lf 8559955859918876213260) (lf 11476770955)) (node (lf 129204361715851) (lf 105564055650368) (lf 129204361715851) (lf 129204361715851)) (node (lf 119311307415701) (lf 864776896805077020) (lf 119311307415701) (lf 119311307415701)) (node (lf 139104664576213) (lf 9150566962934502342742) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 1243006692703223812) (lf 3359103) (lf 15838576676) (lf 1243006692703223812)) (node (lf 9076653869361651925142) (lf 963853888912556048) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9224371956382669815962) (lf 136350717116494) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 9445854497302006923448) (lf 1004393986301149204) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 119309428007049) (lf 107212585041944) (lf 127556503011396) (lf 119309428007049)) (node (lf 1581247) (lf 136347495694352) (lf 1581247) (lf 1581247)) (node (lf 6778560549) (lf 9150566939844758159404) (lf 6778560549) (lf 6778560549)) (node (lf 8658067569) (lf 13154115652) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 4630683653) (lf 3359031) (lf 1062972122102333528) (lf 4630683653)) (node (lf 105563922071704) (lf 819750800632234030) (lf 105563922071704) (lf 105563922071704)) (node (lf 1613965) (lf 9150548914451132366872) (lf 1613965) (lf 1613965)) (node (lf 7584211023) (lf 1116998268757852224) (lf 7584211023) (lf 7584211023))) (node (node (lf 95118293049477) (lf 3514795) (lf 134149814779916) (lf 95118293049477)) (node (lf 61026049810447) (lf 10939531342) (lf 61026049810447) (lf 61026049810447)) (node (lf 48934106488855) (lf 981870488190664732) (lf 48934106488855) (lf 48934106488855)) (node (lf 8121147495) (lf 122609103093823) (lf 8121147495) (lf 8121147495))) (node (node (lf 14295474325) (lf 11275624464) (lf 1044953867785797668) (lf 14295474325)) (node (lf 101717107875993) (lf 11274928144) (lf 101717107875993) (lf 101717107875993)) (node (lf 14832803997) (lf 11275206752) (lf 14832803997) (lf 14832803997)) (node (lf 16846250171) (lf 1062972117538930708) (lf 16846250171) (lf 16846250171))) (node (node (lf 14698127515) (lf 107212853329948) (lf 127558113624156) (lf 14698127515)) (node (lf 1614019) (lf 9297861658262689251352) (lf 1614019) (lf 1614019)) (node (lf 6912794663) (lf 837765195719196718) (lf 6912794663) (lf 6912794663)) (node (lf 3219847) (lf 14967079004) (lf 3219847) (lf 3219847)))) (node (node (node (lf 10134560903) (lf 3547567) (lf 9127100424) (lf 10134560903)) (node (lf 10847144907794593103878) (lf 95668451147822) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 50033618214931) (lf 116559508111388) (lf 50033618214931) (lf 50033618214931)) (node (lf 1657395039200723048) (lf 1135012667536048192) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 95667109314694) (lf 3195245) (lf 91269397528596) (lf 95667109314694)) (node (lf 11289920815357025861650) (lf 136353670520952) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 66526963769369) (lf 94569275195436) (lf 66526963769369) (lf 66526963769369)) (node (lf 9150697582724241866934) (lf 1004410478170505224) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 12282159251) (lf 14228414480) (lf 107763548586026) (lf 12282159251)) (node (lf 67623924883483) (lf 94564442800144) (lf 67623924883483) (lf 67623924883483)) (node (lf 876645) (lf 954863188103839788) (lf 876645) (lf 876645)) (node (lf 141304224719085) (lf 122609640030244) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 10478164982626875817996) (lf 105564391891008) (lf 7969885253729721565240) (lf 10478164982626875817996)) (node (lf 56630687883271) (lf 7084324427007554584600) (lf 56630687883271) (lf 56630687883271)) (node (lf 1621361843598311524) (lf 116559910404142) (lf 1621361843598311524) (lf 1621361843598311524)) (node (lf 3326221) (lf 1004410481391730744) (lf 3326221) (lf 3326221)))) (node (node (node (lf 11342520455) (lf 3260747) (lf 7305793433487435923464) (lf 11342520455)) (node (lf 128105521160329) (lf 107214598307894) (lf 128105521160329) (lf 128105521160329)) (node (lf 8929188018558074372242) (lf 774704905331245084) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16846315731) (lf 981902380738756694) (lf 16846315731) (lf 16846315731))) (node (node (lf 10134659219) (lf 3277173) (lf 8560199058696801173524) (lf 10134659219)) (node (lf 2007189) (lf 13087146080) (lf 2007189) (lf 2007189)) (node (lf 1117012018962530456) (lf 864793394311331898) (lf 1117012018962530456) (lf 1117012018962530456)) (node (lf 136905775554793) (lf 12818939916) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 84628054144109948558278664) (lf 107213659242520) (lf 120958225186866) (lf 84628054144109948558278664)) (node (lf 16980074653) (lf 1116998268757737488) (lf 16980074653) (lf 16980074653)) (node (lf 1990891) (lf 116559775907884) (lf 1990891) (lf 1990891)) (node (lf 2105591) (lf 1004418176765280294) (lf 2105591) (lf 2105591))) (node (node (lf 778273) (lf 136350717468792) (lf 778273) (lf 778273)) (node (lf 15637995657) (lf 6863008534118911098904) (lf 15637995657) (lf 15637995657)) (node (lf 8255266891) (lf 864791190456238134) (lf 8255266891) (lf 8255266891)) (node (lf 3490077) (lf 972885278027612228) (lf 3490077) (lf 3490077)))))))
set_option maxRecDepth 524288 in
private def p33920 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xeec212441f8776107a233c3bd08cd155e2a385568aa7151c2a945558a8e155297ac23725e9208e2a78822a597092c96552a98aa24aa296cc24d25b14b4e1e292d2a62708d494a51ff8f5e47fa941c68325050f461db83d084b3166412c525987724962934c54f24d10b461d282d08543093415042a5849a0a92151c24d0545145e2a7851688570f0c215431d87460c72190c3a306410c8e1d1832288f70f1423d436d87420db213ac24b04e909de1258276854f09341534483878a120a23ec3c508f909be125826e89ab154426a44d38aa2134a268c55109a10c6e1d1831a863f0e8c18f42eb849e0baa154c24d05510fb61e083ec89030f1424044cd8aa21332267c551099d147e2a7851e8a37153c28d45198a9e146228ec54f0a394bee1e092faa5ef0d0c97b52f389e64bca964c3c525914aee12692baa46f154491b524187464902033c24b00cd4c4647d8692a61f0604986c8b90fef242c3fb42d384de09d42e582d2900b2014103530b807e0f3a984c121260f4a741e7530581ea4b823f8c8b30fe2047a420c90b10814c0e34983cf260321a448052ff81e64b8297ed2a112011c860308720859b1e641668220a5f701a42e883eca5f3037406d802a879f0edc1e752f787461b4c0ad831ea5eb151c3d78556a5e7057496e52f184524bbe0d881dca5db08ac46081dd1003217c40052db846e4b6a2adc5470ab54bae1d1815b06354ba645c890992162422678ccf1178e0ca45e24cf1865a0cac67852e78b8e17ca972c061008a0222971c77f0f0e1daa970c3b7007e047c94e83ce99f733ec5ea52df878a0efc25752dd8aa21b641f484d2a5b7151c3d7855724ca45b296cc3c30c2a162296bc20904260682416c5fb011e15ac14a88cd10a220b267dcd13064e33ea96ac211043a0682969c1050901007e00c801f01114b4696392caa59f007404452cd8aa213fa965c06104e94b262a7855108f54b1e2e785cb0f310b7612482dca58b08e40d0447f878a041423f52c3878a11fa960c5b500b2177c03b922591ae1f4e45987d284e3092c2e38270905f489441752bf819a0b1a95ec5bd0cde0c2c2b582610f96233295dc615014e0a9a16ac3a505a94ae62c885dea56f0b4495ac64f0c9a1622959c4b709c94ac6123808f052d432e1f684149b3f2e7c0588cc49733367c66080b11731426e5de8b2501622fb284ad09b02fa05dc84a509ba19605d484d52afa1ca41bc0bb918aa55b1e1c3be871ea5571e7c3a952a982ba13421e6c03b07994a9e1048213034521a64598868a54b082410981a8a54748bc08f52a191661fc294fd25d253b21ac3f9c8510fe5482e2e8920aa53719041ce80cd058923be48b891911dd0ebe3d08397046e0eba94cc6410c42197294bc7a307594a562a387ab0ab14a4e1db83cd8b2e0f32948c5990bf6091c0478259052a4a3e412880ea51b20d43f4528ba4da1ec43cc5289878215441f650f582fa05dc87a52878e0a1c4c3cc528582ee047a8fcc099052920d64888834835706ac2ce859923f106ae89a8595226d069e0d3820b03554a0e0878482861f0e6c18752818f9e218a8ffc39723fd49fe01a83cca4fb136c61b527b90a649e6490882ea4ef22dc3fec9190ff949d611e927382ba06a2938c65f24df4894442526d8e6a1ccc2c44273849609ca905c24b24150ece1cf83b2a4d706cc28952698e7211c428d52678a8e08dc8ff855924cb216c45ec8bf1179498e0ad823d067606a2930c54f07421d043cc525f89ee179438b524d8ad64934314525d81e6048292dc59304ad49662df805b07cd495e40887cf92261f3a390c06908291c76390877f0e3949564708812a4a71d3431452518f762182927c56b249b237448888c2a4971d3434a4259848600e412c52498bf21892923c5fb056218920f6c2390349079606281e503da0882922c3cd0c52490e43288e1920a23820f4c1e9018907be0f780c48f871f0c47f869484b30acc12c52418dba059c18f487990f22444430523f90f2244440742558076091c156859f04a948f60c7818504410f462cd803f07a148ee07a8120a473167412c52378dba059c26852358456081c2ab8803124222d2919c3bd0cd203d42335231824248be40a87ef91d61fba916c20711522464402522b816e1c1e43c89110fad1bfe37f87070f31488e106820b05aa1e3c19048238e6e146a315c09f0189019e2e3827b0626019c13a46278c56157c31341018bf218a2003c007000a208a07fc10101fe088240dd223103548a61d282d2904719ac16e47cb8f96208a43ac8b310e9489e3bd865f123e489649088ec90db244443c47bb8f7621b2911c911119d20964888824a44321bc43d52198bf64862448c7c31121487e2da83e491a3177c3dfc7bf11a148762ef85650d1920e63e1883890df1efc437521b8dde42fa90cc8dd0c51485e43c891111b922063cf865e859f0e9416747c78f8e220290ac9111035209e4828826a42703ac908c8bb0fc723d43f1416582c20594015415f82c6057c015520f82b2055c015520d819a03a2905c06904e945b61cb83aea15b42b4159916ca413428488f82b1220d481e15990bea40b2e345c484d91709480e0ad81a8a403090c12a509180ca019c11043cb876e0f2a827d04f240200bc0199090a403413c82b80392099413e0188037007a413a8ffc2370759) (ReplayFast.packedGroup 6 0x177ca09c7bf10c550460d787b8a81f01b4a06c25b0baa0a22a05d31b011150269948556a80f1fdc42b83ac897721440d98727040e12ec28854058ffa077aa01c15b0349500611b9356a7230a94150861527214ffe44d88b8a7fb22a445b53fba6c647fa9fcd16d03be1ffc42d53f7819e039a9fad3b1079d4fce31f93f1819e4b4244bc897116a156a9f7c149028e0b7441c87c0a78f06c49e341bd905e19720ddc1bb037a00aa404c7e310114fb6476865ca7c31904066888b110a1f9c41988ed27c14fae32080cd116a22ec93c87e311e64f8694d93e101cd239e3ef88e6a7d31b543cc53e78c92115a9f2c67d0f314f8e32482c4a7c30ac432e53df8bbe4f763df8810a7b7216c9ecc8bd0ab54f5e3e3880aa7ab11ac28d878709a14f4e3dc880f24014f46066864125a14f3e3d1916ca79b033407353cb8a524f263d08558a78f1ca41b153c58c160a8a9e1d16d0eaa4f0647f8854a77f02dc2ef87d98f7e1f629a2d3450cb94ef630c844ca61b156c9868182827b030409e81f8a6571eac9959312a77702c49d653958f5a4e529dcc2cf05aa193415353b78b3e4ed602093b38792095c9d8c81910d54ebe908855aa75b033414780e725364eae93c87e0a75308640d053a7875a1fe40c153a581b211629d1c52926b94e863a0851ea73f08f41a883b2a6bb08ac058931326ba22ec10087e301cd191e39481b1073214a43d0822b0a8e22d445b88470ffa23fc1b1836103ba077c3aa8753248a023c2fd866b01e6189446e8825106a230c14a82dd0d92191c464539d82b60c7a9aac63f26a94e6e0669399a2da4d8c07353978c824e569b59393a69219729c8c1c90a394e3e400891ca71b06e43988362a7170f4c2555389851a0aea9c3c20d0432068a9c2c15b06414e0e0308272a2a30abc8a85381a65615629bfd36322d94df60a68182a6f706fc28e53798c7e115a9bbc1b30a4e1c9c289537590a2246a9b9c599056609649b8d2550c514d76115935ca6df08e409981f8a6871ca46788641051e23b493c884726860b123b6c8f70cbd19860e487410a39196e330876d0cb54db61158558a6d708a49b4c7ad22d94d9e067916d26cb03a49b1c7e510b54d863d7916ca6bf18c4358876a88ab105c1ec8454a6bb4c4c9add27703bd4d6645e8830a6af1ebc8b692650ab14d560678456a6a74d1432f535191e6197a9a7c1b103bd4d3698083c8a6974c0434b534990ba23e29a3c7b910c14d1699f855a8ff31fe442d534384020d8a9a0c559267f22f447b533d910a1f8299dc649058d4ce60749337a57e197a99ac89110cd4cce3938510a663033c3e448ef91de1d52997c21903514cb62ab932b8eaa4ca647f88b6a64f4c4c992d21101d14c8e1e788691015049e09381a4a643232445a531f8f9222d298ec23b07654c6e02e805f04414c663e2880aa62f16842f95315847a0eca909d21326254b9e10388cca5a3039c32e92bf8fce23e295ec043018a4ade00d8088a533166c98152978b424b9a948c0bb0055244e3938912a50b033c074527fa222166c890526b8f42499e2948556a4bf414483b82b120d5497685d91c5056245aa92dc14d2469494e479865ca497211c1b052458ea616543aa42cd874a0b320f2c04903c920b6123882ca46b151c91a5239876e491290ec58f24390b4e12582d2a447091495e521f874a4ada8fcc24b25a133ee018928499e31e7c94c492b8b2a492a494c59524a5249e1cb9266924b0e7495f492399e233ea490c397252d247e159929092330edc93f49178c0247e2489c54924d52446107922292170ee490f4905807a48e247ac24324b507be02181ee917f00fc92e48b38d9e497a128c24304a10b161ce82c4852f091c14b4295848e0a52455c233241915662a3855887c30ee41f043e787720f9a188c39b06210986122826084bf091412f42c7873a0b1a161c39d0585108e1dd842284af090c12b42538486094a16fc24905bd0eb61cb83ac87570e5c1d543a9872e0ea242fc03f07950f261db83c888cb0ef423243e387720f8a1f2c3b907c9118e1de846288d30ef423445138a92144a22bc54d08ad201e42f880690bb217c42e484f90be213a419c85f10651f9e42f87e6840f22fc10347ff917e1ffa444c8bf1111214645f88aa8fcb22fc3f247f9917e1fe2007c851001d206642888188fbf21443ef47d590a21f5241ec85110791f1645987c4914722cc45147dd91661f72449c8b3112523ce47a88f2910f23d4443489b9216226a47fc919122d22a648c88a89093246442448c9924223223e4c9210f91229e49088a6912f248444b488592422212423c921108d20fe490883e91d723ac47f48b191d622c2450c8eb114121164758844915f2414457487d920a21f23edc9050fb5192e489864a913f244c44f48c39222230a3dcc9110f712236488888c8ef7249c3bd48e992561dea46dc9230ef52336494877a919724943bd48c9923e1dea325c8e90c95180e46d86028ad723242b548c7918e15aa462c8c50ad5230e461856a901b23342b5480b919615aa103c80b040d20264048206900f20341034803900e081a3e4c803040d003e3e4800e8f8b1f1400747c18f82003a3dec7bd001d1ee63dc800e86c30e641b0436387320d8a288c5490a2113162a584c4898f152c26344558a9a115222cc54d08b110861dd8420884b)) (q (ReplayFast.packedGroup 6 0x54a47a482ad1f0d553637b85de9dfb164ca834edb9d863e747a48ec90b260f3c43588191d863d2447a8ec89d873d2402080391d863b8476d8f9c9dc33dc415595291e923bf415795689db73d240208f710f1b112c21c878d2ad13b0e7b88ec91e9200cc77080390082164c761954d04a620443df8eff2ae255bc7ce4ec39e9200cc01c80411db610fc761557582f2047aab9c091084555c67ce844b1f8d55be2c685df1f2e1bdc2008fb2aadb16d42ee48e7816e239c080556b90561f74a854ec99d923f02ab4cf71055654a47ce8fc71f0e112c1568efeaacf19e4961556581ea047aa93c74d2a4d4ece3a692389d93100c7ce8f490b3e0e8c7b883a504e209f49d98041006a3b22ab1c6790b11558601a83cf250201d2aafc03510d6218c3ea87bf00ee0cac95c555d8faa01daaadc32b065a3572a94c3a107460e941519529054155663e99552aaaf2104401482fa9c220bc492555590ce19ac4758692aa970104aa58256aaa7016403b5551807a05d4a64554f8cf2041424a92c2aa9b09e4a72554b902255263df94f8aa8f01640ba8076aa5f023c05a4ee1aa5e0e8c1d285af0b6a09dc0308ee08f1b1e341d0879707460e9415595470aee185c13b801b0541551e1d083a505560abc1518f86aa8b185405382a8a9db00cc47a53d9a9da24aa462c8c50bbd210e9ec8842aa8703cca9992fd19f5550607a866908c954ce2c79532aa7f224443953df8b264f7c47a553d89ba137c5c84b9397262c9426d8b9eaa77495c90055378f0a0e8c3c9839f2a6d54e62a680d9040d2c6658c8329163554de1ac95358d5e1c5aa80c0f32a0154ce335951caa631f1440b552f87460e94a96c5d100d209daa95c03d02ea5402a94c577003609daa93c5992402495408054838122520c05b54d98b3e5362a92c17d00ed546e048951aaa4716d41f0552181321804212551f812202daa8ec6ef0d25546e40b87dd016d1a3e475868e9b5f36bc1958bf2aa3319e435c551787420e8ca8ac10f0d060baa9c4c0ab27113976a8480b49c0339741958e00aa270e841d295029acb35f41938d64aa230e841d293c4aa1f19ac079950f05ba20ec41a92a111f6047c1968692aa1f0ca4193950d823e4bf4349550b811e02daa84c7db1025541e9fa88f4aa0b21a41e75503813e0a82a80c11f245e23d2a7fc5b529fb01641f354fb807a047c9178256a9f316d495c54f7810e06a2a7ac67301fa1192a79c4090e3d53c690094ef8d2653b64758814a9d719ac34954e98cf24b4aa73c34f02720692a72c3a3074a538e030826ea9c3190432e44c589ba1312a6fc3990e52232241fc83f10a553763d694db84664e62a6cc04107924ec490054d7849a092c16853e588f21352340c68127c953563948754a85700ac97c942aa9a700f412854d18d3e1ac495a54cfa4520b5414d82670b1150e62ea943908294f9e06c93e68ad722442b554cd82ba068aa2bc235019e515c2ad54cb80661674a64c077298f495c12b54c580ae00d403b94c3a5020f2aa60c23103021fdc45c855aa97f07243a0851aa97b1ec4353871aa8a31e84a2854bba6c60eb2a5cc1b1296f1ca41b054b58f42148c2ac53f7846a4fdaa59c3d30961529e1a994a6a96314a40ef44c5829a1b0426254af90322032a56c5291a5952ae2cf83cea9530d24a53c7b507650b8e0af802b05c60c7aa52c22b036614949add35b0aad0436195810ca9470cac0a594a18d860c42a4fd0bb05664472a4ed0b10566443aa4dc4dd1d0131ee63d8da10a4a320a63dc5230a5231eaa4cd11923760acc85b549787321ca4a4ac63f1191524e0b384d4a61b08c498654918a462efaa47c727270152361188182a90b1b0437d410d82965212084c10d02120882a45c4d91769522623584cca90f4e740ad82f3034952163d3823109be4c32719c7290e4e38caa41c527084952061a381a0a8ff06fc213851ca8fb314c2918c44a8f708e494884f90266068aa3cc7ab0c421c9c2918754a8ef0ab47a4544782aa511a9b0c28f0e6206e49b0947586c651ce4248854a82b50541e754718c160a92a37d27b058951b611b9360850f065c143546b84664a6c3d6927910a60eb29f6c8c927d951a6067822728cf4f2ca32d21101cd4fce3d5823527e5202640480e6a8c7010c062546188d6134298fc54709b6053498f855aa8bf015c130545d859e0864191545b8c260a9aa2cc7270ea950c6a1881dca8af115c443c887117551560b384d2a8a7057426954518aae513e9948752a89b033c0668dd4a897120c25853818f424e02a24d2f905a95116a22846b0f0e146a239c3c507861462095c1bf0a7e04ac23981f908661462948c53f042605640ab936f027a4a42a23c6cb061d5116235851909a210a40b25443916a1562a20c429026f071c28e4127824e06a40d38137241d049e03d8081241e049c015543f8f3e089c310943d81624b42a1dc807111550e603680e8a86f0ce41d994358efe1e04a125433a71e077aa18c7ff1099494e31087a126264cac45d877124a550be024862aa85b0124062542b853248a2a14c399108e1f241b0814505ae0c7a462c7bf1189509e27c81a6a847098c16882cf0f1e508a9ebc45908ae16d49eb8424a84b098c16a942384320c82a10c46b246d507e131831ca83b06d41b0541b8fbe21aaa0cc29700ae505e3e2882aa82b) (q (ReplayFast.packedGroup 6 0xf92301c643089a18643014f718ace158cad94efd88be0f743dc4c43ac5a3e8401d8fc50b220f3c6218f6f10d6206401d88f498873e8401d8fc51dfa310a760c86b103223d270ac0cf046a32ae9d780e898873efc7d0856700763f142c883cf10c222349818fc50de258947a682ef1ea12e662a885b70b6a1bd67bc92fb1fed0f967df962d1f8a1e0c3c8871707ca3fec80590010dde1bd45cc8f7918863de4800821d0aa21e442a78e8d1d3e3ab457c84ab09b64a0c6228fd10646065470a83051fbd310e2db82450dde163c1dd85031ffa570cb188cab0cc6310a5ccd00b20021bbc2c783bb0aa2153c97d8ff70b6a2e642818ffd078a4a0cae196311fa232ac33182491887230c9884b99843a15443c8854f1d1a3a7c7568af90956136c9419631188a15e40ca8087063e4b2a46ac5090a0e4b9a37acfc50f221e0c38b85511dbe00bc37a8f7925f6105237ad00120161bbc2c785b700ae177c46b88d50fa623ac03b961f1ee212aa1f2c7912c5a1e0c38b8fbf1f8a164401d83cf10d620641f286f50dde23d47b146f59f222e622fec5511f024bec80943e59f8a0f942db85b51ce10f967e29041007616441e7886110da40b4b1788630f7e21ac3ea87bb076e1e443c187170aa2153c5cc86f50dce1bdc7f995eb2c6215e42fe83c525060f647ed824911860f947c285ff882a065413c92e487cb0f642a7925907ca136426e84191886065420a45fd9d8248547e285451ce2407c12288c30c0217f42ff88e910664a241fd80511dee177403a929b04bd57ae82085510a9e12ac80bd0350a063a2426c8e7e9f2316442b285b70b6a39c401d93029ce315447c292fb203d2e6601d8591076e02ac2a882170a9e405c8169041079e2184436962f2c660f1494195c31fb6092446185f90c02412c7c88cab1d3e3ab426d8c4526de0adc5cc4cab8aa2106473c8e710a4a136c65581332bd558ce2a784ab206a140c74656318aa2153cae3562f8aa2153c2b386631d92571c81a5017807616442a783cf10ce23ac80b84ab1d1a3a4c2918696a02f16447b8c5510a9e04147b884829f0715442db85b51f064bec80b562d85fe3c8ab15c60b0c6d180e22b88890c054ef605593bcac53164cb13c03924015896281958e8bb71efc2ed562380760f3c430886d1d923ebab10c60b0b4e1d9415b8636ab7b0f2cade886aabdf2244af7561fac3e154474284db1d25587e2a8949b89be526a1f2c05b0b7e0f92b0ec4df1ce1586e23e92c9003a15e49445619a5d21bf2b0bc6692531585624495c2ac2719ac34a561189364b32b07c879252558362cb83c8ac1703b4970560980ae1ee2915d22b0849581e3f9811a9d1f1d34747560589225702b01c7c310cd5806079811e996302ac10882170a9e044c0eb81f90a0632c2affc4932b8524a61588928abfb165c970559fab3e0f3aafdc54f19723a3c2928e94abf3165c91c55f78a9e57d60538615085557ce3b38542abe31fbcaf7c867079557b617d81a481af006c06240d381a6035c3dc55eb984e136461455e991fe1d42af3d3c10ea157862a795e0abcb15442a793f0abc7047c97ed2fd0d2951f62a78c450a4a0e445de5399863e0c8417282690b11311e2a78bb70422085c291947d185630dc3d3813f03f202ac1c18b27184208d40679398976f2edcaf18c430a52311aaf1c5250a4e3132af0cc2f186214945d955df8b364b82aeec85f2b3f567c43553e381b24f8aaedc22b2b9a1562aecc5231cfd575e271889f10c551be06c864928dd575607a86692631574e3d6863f046657469a883acab9f1eac98995cda67e197aae5c7ad07554d469a88858ab9354ec03c4f0b90d61f547859552ab8f041424155c5aa0a235aae1c5510a9e56faae0c679259156fe082847cab7b1fcc09053f1878a4a0a785c8630f7e21ac3ea88610f7616d4ad380590bba01d431f822d27e13bee78592fb1df51d5e3d08756ab77148c65853c38f461c9c9e14355847a0d541d9549184960a0a5dbcbb729222ee2946c0f30cd6047c94682deab73504c2ee55b78b225532a9ed53d172554762c7951c91274a84449811f09ba1192adac05b04bd56ce232800b07cd56c639b8516ab5f1bbc2ed55ada7ba4802ad5c091016956a60488422ab4f16d402c83e4884717e421155a58bf60ac495855a38b6e517aad0c5b50bbd567e3f9811eab3b4a8c12c54938dba524a99ad335079d5666acc8f9cab371674335825705ba20d44075599a76e3d22acbc7c910a54dc69b88256ab2b08a49fc4edb8b3e3b6aac7c0fd2b1d564e2cf80412401564615794d8ab1f19cc233558daa722332ac5c17700ed56262cf8041079d561e2fd8628ab0b21744875583a572235c43483c8ab0323ac471557f8ac20f3aabec7a90df655ee487885d075955e63d483acaaef15bcab8c57f0d7155be0ba8bc490770b74a82883aaad31a4c97e8120aa53010412b54c980ae5322a83c3cf266a11925f8c329065a2fc2a41c05700ed495637886929f770bac7b8c6630d253b6e0209506925317ec4944ec98122140c2124ec3a4aa18923c6cedb087e3b243c68ec31e92164c900880f102e204c43687dd11c23dc43c68edb1d863d2476485931dfe10b421d8fa71f7604042fc94829ee33f1c21e8eda8f1b1e3476d4ee180ea48942ee478d878e3d247b895290f1a3b82a94cf710556) (ReplayFast.packedGroup 6 0x4ed42509047006a103c76650478b2210e41e7886b10c61f543df85df0dc24b34207816b2aa63b322b5c56b08c924161218905251e245a816c5510e22067c27f50218062551a80bc7830aa21e4496a871909fd404e21e9046a023175420a4fe38aa2153cb0d472f8aa21cba7c1c5511f4a4bec7b94f77887e105237ac5510de93b3e2c9952b00165542623c0f52ae9310e1e984148bfb0f4c25745afa45209da21cc5b50b6e10e42fe85af202d2e6601f83cf10c220d407982dd29464b822d7c55d276a310a21cc5b50b6e3ddc738843917323f8c62144399d9e16d42db8f771ce21bbc26b87910baa1e0c38b84390b5e3c8c623834b1ef704e46954c47986a129462345af9d9e16d42db8f771ce21bbc26b87910baa1e0c38b84390b5e044c8088f7b188e122c61a4c478a9e31146258f8328fa311a7bdc21d0422068c1a5833507ea4b2c7bd50119d9e16d42db8f771ce21bbc2ae85650d2624049509011188603d47f94ecf8b6e16d43c884d70baa1e0c7bb87172c3e39c46218ecf1fc71bbc2ae85651fc5403e3e787ea9fe700f408f4f7785f610e22b1c8650a0b238431144398b6e16d47f990111eee17548078c431e46003c77d85630bfa1bdc3c887830e3e15742b293b5173210e428290131ce2408447d8903111a206412b800508ce140c2248f82a027087410884a92c3e30d4a7b8d2a9fe7403c6218f230b6e16d47bb85630bfa1bdc2ae85651f0257fc7f98e70a01f16dc2da8f770ac617f437b87910baa1e0c38f821d0aa208442a7811302f206944d3900f01ea03cc80892831fa64bec7ba500f843a08442b18113034a16d42db85fd1eee05e43c885d50f061c7c37b8c350aba4b84767c3d31731158e2db85b51eee3b3caf285632026403c80880f52a56310a808c5511efe4bec808501f85ee3c8a807d00f1e45158e8078563203e15742048b9927ea407c2ae8257188540862ae856524a9407e01f840917313b3e80785631d9e00f46214ecf9d9e310a80bc40117313b3e80785630b6e16d47bb855d0b5e154412b88170fa6407c97d83fd1d9e05d480b501f8b6e16d47bb855d04ae205c434900f0ac63f4c079901f2a56404a80fc55d08120f3c5cc5017a512014403b50138aa23b9497d8ecea01f16dc2da85d50226310c0078efb201e01040198b9907e21024772500f8aba095c40b8869201e10fc5cc500f8aba0f3a7f9cb991fc701049814f778aa23f8c97d8f769df7154477d4c438aa2310a7c7c44b1ea93e0624a95c29e6f153c050842a9e4f3cdc9f88f269e8b10ec7844f03846a484a758ceb1199110de00784451e05003e0078431086e3c8a494c48d2b8110de7c08437001e57dc7e28f45085e3d9c494842d1ea924a64948f6f007617ec158808f0b1a153c91c83cf10c221ac44687df05ee02dc7a685270a52563c74484951ebd3e16a0992b88d1b1d343464929876e24a492183cc9f033db421bc00f1f8a10dc7c285932bee3e0401c9201102e21a41e7842d20113e167918f850bf6003cafb84371f0200e47e285931f1e3ebcaff95c31d1e3e8424a8fbf27663f3a7c7c2430b2600e42a883bd1fe63e9497d8f730b6e48044078817085a54147c74ff3877a17ec2da842d085e3e847df9239079e1d344308fcf11860bdc3398f949f93117498c4f8f8bf6230c33986691fa20bdc8054eb19d62149475b4f85801e57dc7c44f8185660ab47c74437801e57dc21b82ad1f1110de01c8fc50b263e0443583cf086d3e067e288192c5110de00784371f41003e0078f231e96110401c8fc50b26090c7d58fc9056609642fc80911d1e3e0425284a71f093f9621d90089f231bbc2c793028bb7176c4314f858776203c40b8869079e3ff48058b990cd2230a7c0c54f102e204c3ee88e1016e18a47bec1cd0e8a150a7b8c5b700ae097a798c59324013c7e0fa854f094e57ca77ec39b0d862322774ccb701622e3275fc60b054d3a3e24795c2988716dc2da872f9e864bec7ac4603846e1ebc1d6926525e915a60cc9610801f003c79145638aa216dc2da8f1f25f63cc20eace8d1d26149465b400fac5a3efc00781d508021e0c3c8871707a61e2c3c1854f1d1a3a4c2918e9b087a1daa0eacfbf2c5a003c0ea95ff08020f4c2a8854f0ac6405c82045639f8a1e2c3c1854f0dde40bc281843d0ed63a3c81f43e587ca1bc43778fec87cb410437b8ff283ab3f1481683e503aa1bc43778fe5204a066424f92cc87cb1e0c3c884010e2d07560ea840120490756aff90210aa20fbc80784b707a63a12007cfbf2c5a3f141f296151f420edc2c8803b001e0754810902d0cd20f3c43085051186090c7ae45058aa216dc2da8f7d25f6403a0eacfc50b225854b1140b390f20f3a007c3e5001e58547d7400f8ace3efcb1683e51f4200ec7e285910a8a0f3c430886b0f7622343ef8c431d7e40b47c08ee9001e119c006800b01f203ec282864301660754070956083ab50ec22b40b38076075407180b28a0b569c77e400f9d7e00ec2c883cf10c61efc43092150f76158c2a885450e5e141400795a7201e4bec7be80572b46097ca6285df2ac21774361864102961bac07080e325cd003e397803b0b220f3c430888d0f7621ac2b483b71ee2117c00780d3011e180a7b8cf711dfb0fdc807400f8aa2117c77e800f201e015c97d8f7c8c0702ac3014f81881e)))) (q (q (ReplayFast.packedGroup 6 0x1d4c9c7d38f03b95a7e4248804ad3b0cb44905409a8125352b1bc32d2c6d5a6e0df85390a3914ee29d937aad33137cb4bc7a70ab54c3e9878554ad2b0b84920569382ce0c8a3abd4090ead5a461a39314ad1f36941958d60ad1b1e043c783490e315a2e0368284a5db4bb42ac5689846208b45a35687a4ee155ab42c4db1a655a0e1b782eb06015a0643a95b49c370cb41938e1aacff14a4301567d82c21202a95c26306660a0a3dec14b2a5501d603a87cf0f7959ee115934eacf3147428b81c3258559de3d39672aceb1b0426356738462210ab38c7ab0ab5210ea5184df108559be2da93deacdb136c74142e786020b9c1ca566b81fe05a2b34c6c306561bf2ae4c4df1b1d1ade01995c887af1adc1eb56678e8e2322190c167064156d62df95b4ac8b59146cb566584522482a84c8a910a9531e29f936ea8675424900523f836650cca2c41fba98e01d20f1d23f084907860f081fb03c5598e420952aacc314a49e5927703c53a9e75a8c4f09b63a9ab2fce971c8e0ca47054cf99a220ca467c45ad8f5216b29d3cbd31a220c9c67c45ad845e4e9a1ebc3d70b5907a604e81e8acbb08c4a47565b8a6e1daab2cd6511d2d595e034827280f34a0403c481b89be2c8a2eec5b71ee2206c2ee483f8f5208bc41f5655875a561437e56539c8e4f6c74856519866137c748564f8a6211ac255564d89be368ab25c6c302964b9ab24c06100be0c8ab23c7a70462137c2ad40d78022035a5f2cbe909b22f92b22c4df09ba364a6cbcbed1b4a136c6cb56438fa620aa43ac82110ea4962afcc0352bf14df626e937ca7b708dc9ed564180b2558241fd4a3107e0eb2b1fcd8f065a35dab1ec32917b5418e0189062907719ac079883aac6f08bcb1b563b8656333ab1cc4eb1b2958de26f93db8f5e4f6c8ff5415807616dca0a53218e624c82b1ac0210189586629e876a903b58642ad47db8fb62072b19ccdd1782136c66c562f8d861bf2b16d2811231195e45d88f30cad588e1658650ac3f00fcb0dc66b25314c360a6930cac2b19ac07982deab7356e41e7560b8242003405b560581e615aa483c9070df550562c89414a857535ca1554cfa56a533a98fc231263d20b6158882ca4ab163c92a468d8b2a1a32a47c523291d540601e9500905f1904417554b8b22552aa72d49f238952c611594b0a90f0cd4a43529184164a429cbc7ad272d4e6e119939aa3f353948fc543b8b8250ea4ccc22b13314a0e11a92828953136425455ff807a095aaf9c591261556de2db95b6abd7165c08054e789f6539aa9cc39d2a71520611e9480827b14fc09e535f8a7a4d7aae1c23327994d5e11a9356aaeb0ac4aba4f3180663cc29f2c6d527c951fe29c947eab6708a49e753cb84564f2a1e6c3b70799245e1238916a9d31254a74559d868a0e52ac7c591123155d604785fb052955462cd83ceaa531644a9454558dba5152aa3c5c10b861e62a82c5352a0954ae361830eaa0f15644438458aa0b11ac0df851aa8fb1ce4a3e54f78426082c0fc547d837e11dc29c851aa87718142d08588a46303cc91853f98b6e097a991c22f030126662928556932f265c4cc8588960708a4119822f162517d626c85f495db2bb426d8b02a5070334a329312a08f08ac3d793f8924f1ebc49350398c421e7c32e5031819e18fc22c501f813e0a9a809c7810f121daa7f7c7b10e2d0d563da83549ecf13dc7aec6af0e393c5e31f95ce9e1f08ac0ee4cb1846a52d244bc329064e312a2fac7a7290915ae33582dc89531e9c1188897098910de82384372c0a15ac2548f13205e10ec2ea83d3001e40e4658842d204912a621b9605095217d421d90308beb12a42b584370baa17d4089800f08763c5a2fac4371e4603d421d8f23086e15ac2548f171ece17d40bc82fb1fdd17d601b959d202512a67c1856b086e17547ae84b70a42154410882172506407c0fc81130952003c2fa8503085a3c3a941c3d3096e15442fa85251d01407e1e98cae9ebb14842b584372c0a411c10882170baa3c44007811303f21014089821d0422068c776817707a657822fac5510a9e12dc73f456b887e10de8238f83077210e42ea8fa10b224a0c0078f23086e3e0480f856b1e263d8c81f902f1fae090c0208673264617d42fc8f37204915ae80f85d525063c8c7c0800f1f4216447c1856b1e0a3c4477c867301fa12dc02095068ad7407c2ea92831e463e047c184371f42164421c8433276a0ee47a68f5f1eda3d7412484b70ce603f42fc856aa82722342325303896e53d295cc1f3013e0ad4a16501fa03e4a0e94193031f42164482392b925fe3f5a95cd3031f42411c2c895e5260a40ba947c0f501e63f52944c33b03494a0e9818fa11f06164401f83cf10c21eec21c928307ce002c9705283a50624a49475283a6064a0c7d085912512021c95c960b27654ae67d0803f208e16441e788630f7e044c25684390aa24ae4988cd2309b2349a944d303208e3e0c089855126224ecc256928918594ece2a8854f275f19e42415311a6063e842c8960aa6073dcc9418fa1208e164401f83cf10c61efc7db817908724ae426f84dd0aa234bc13c8f98a51f3e0c944c4b71f5d4a0e8238f8307b24042918c03d2462095a823d04708023e8291cc40f1dbd484e3d394a4a08f3e0c2c890471e4600fc1e7886b1032095c7a550478b22) (ReplayFast.packedGroup 6 0x595e36a96ae86431b7419045d18ba2595a9f2c16127c951fe39e947e91ab152446a44bb8a9212ea449c0f5112551162399444a7df052c9f750cbae32432abc3c53d0d6a591609c84b29b2f1d941804be59b2e59145f253b18b921622852d191230e42c48878597214a4ec412c50a5879e562401d90a4a4131e9c2ab4e858c46490c1e44aeda31e3b6c8874ae5ae5a1bcc37b91c6934b3a14749499d933a2bb44d2499da412267426e8ae4a413137c26c8996a15b4824bba90ad055a42f2bc2cbe31b16136c6c356e5adca48dabc1c18b04415e066a08d2f09ba2f42b36d66d1d21043e91b82e5021d5dfe7228c9d0a4a390abaec0612eb922be109851a90cb22bc432534b8b3600fc9a5577d99ba2f0426f8ce0aef70ca467a573384525db232cc6592e6959b6b368c32ad0b5ccc72c53418f564d0432e4bcdad0a2f5426c8bccad0b137cb42576daeda5cd2bbcc141009d195e3d586570ab1588e2e59622a6a708dc9a941fb8b2601640fd577799a633841948ccea2e7334c5e0832d19c1433e89790cf055a45cabbad209055e42b232cd3490cb15dcebb69368aee3343c67b83291a815dbe11b822b18b55db69a4972eaed700ec94c5769a14243540eb911aa6974d2c1e7576780b64c628a6c59b229927a64d08ae909b62bf24bec97d13d2136c4f8515b855e456a9a3c099268d5d96a6c9070aec716748e45761803a09d28a5c5970b22452abafc5930b32167c8fa575d8b9609cab0dc0412c355d6e2db93deaeb300d494c527fa4fe16742cf91a2aeaf0abc8705755a2ce0abc8dd5641a2265904888506ba0ee417c157906aaea7467ca6c911c99f333e46a2575186b20bb4b49574f8d523fba600c32918015d362cc858d227d458e2fc9162ae9743740ba912a83f700cc0fd5749a1f605d48ec5747a41e06a203cc919006a01e2ba2c03f25311a0e341810eae8700f482d57418b32095ab9fc76706015cf62cb81aa9d8300d4760958eac331ad4b0c5717a23a45ac15791c4ade7457c1579110a2c3444c1579160acab5c5cb2a4d659aca2f7a9a8c7ad26a24daab1ec1b12b2937ee1958dfa99373594b1e8bec975b2eb464d56e19c925b8460b5655adee5bca70bc10908f92eb61968bac912f225c70b832d180d5026b2a9408ae77469c8dc919b2a964462b9cc1b30a4a3c3ab9bc6b509555cd63d683acae67393426e8c1aae63466cb6ad4d922315956b2a832d2da9566e079959aae5f1eb432e533fa67e196ab96d18b23721bc48de572b8206050ab94c7ab26895c9e01c93deae4b08dcb91c7af0ab64994a3657218ffe076232cc7ad0cb15c7e35487189d0b3a1426d8c34ae3b1aa438d571ba6924da2b74cea70d09526ea4d96e918614e6619996c527315c661e083bf08295c5eb7b822f04522ee2b8ac7270366149c288538fa71e1d5264dcc9b064e2ef270bc8971c2d37e660983271bf15026a0489a69c3b314c1938e1cae271724328571184260864054920eae1f4f1c42688bd27955c3632393caae1706cc98f570980b60982b83c5d52c5d499e3ce84df24cd5c162a586c125cd5c0e3f988d8ae030a2c1898284adff08dc2ad56a7810e5a9a60ec4eb246d20763d386c109b22072087c10f09012dfe09892c496ef044c1804b718d860ca460e4b1996ee2c64196832b16e12dde5bf8b25064e2ddab7ec6050ca154eea9d807696eb1b045ba56fb8a62120c2574de789b6379ab7cc4df09ba3792a9ec16b2a79303e08284aa975b2ebc1948bac97ff303c1948bfeacab5b54194898aa8132acc1938a84a64314a4a044ea7820a050a72bc399264130f67538e57187a312272bc4df09ba3a8261ec4d91879386e3d387a91cad30763d49654981330241948c1c9c03386c70056f7846e08ac1188baeadeb183c15456b1aab65ac2b79cc1b044a327ab78c24d057559861159660addb165cab044758f121e3c2c2868508ea00aa3cac7970f121e543c096ecaddf027404d82208097012c062545389e6514ab76d2c704ed5bae2799272add3136461656e7878a0efc25556e582ce5ae419156e38042050ab70c4df1c895b7e2988516adbb1754b4553218a8e4c844cc5269839249a2b6dc525036648d2b6cc3c5297e2beab43c5292d0e52c2673c52319cd4ee600d80dd277149a62989268adaf136460252e986564ba2b6ac991065629daa2ec24d0496093ca2e56d39112216ab65c0872d955b4609c81a2ad9f04e41a581a6ad6b092c1405699866a5ad2b31c4770d09503e11a855a82c70c7c18e816304e5200eb318802a5d308c4b4c92e909be1e9ca0755c9ab92362ab66c6af0e355b2e1a594278272509a411c21310455b261e984b2ad8f181431b56c58496093c18e56c3a9be1ca448a8752ad8317042f95431a97206c4a1856bf8af215fc32856af89de5abab5ec3c50782288ca498a0aad7701240a156ab86ae1e043c785f12d55556e1e283c109993596aad8d64ad73093c1e286830b1150de19c943704c62442b39c3450765503eb39810d281e58baae4d5c917c5260e4c189870b1128ae5148a2b0b115ade194962ead6b0b949ce56b38e6206e428856ad89d65ab2b58c16509a55abe23692a8ad5b11b491b56ab89fa1c7ab54c1bf03f15a9e1a5828a965f08ac59756a58a6e1472b51c15d09de5182b3ec4d32cfa1332987c23102964c3ab50c7270366)) (q (ReplayFast.packedGroup 6 0x4e845534cb1819e08d407487e311764c4c65893cb0a422a9cc3289bab0cf0a3cc2f5865837e11cac31c63f1571618611b948eb0bf4fdc9d593e2b0bb033c55c585baffa2582c2cc4df09b6616456f86d11599616626b84db2ab62b32c2bca7929262b32c2ac0c314415aa611c96a8b0a70cdcb4a58518a7a12c2c1dc6ad0e390cee19d92eaa55313bc95453818a5208ac9c0436b8c260dac15454458a625112ab1c3c107d2558cc1d46078c0a181c3cc584f89be052c195948cb09b59fc59456e587d21b74b72584b8c6618bc2c45487866a521c11e877f0765612695a85890c1648a2c23c7b10e3d61165e584df1a55610e5e08cdd19a631546708ce309be59fabafc46f0959452e3c787810e3d44d6baf914b226a163489946998d321a942c45841824a069219ec7b506795936b268beaaf0311bc2574bcd979a5e02c1fc591079160f629e84b2b0771b4426858338c1660cac1cc59b25fd5ab61e083e92d5a162240dc81b173960d626f8bd282c30f041f48161306960de33582deb06b134423c8588adf75bec259581f807e03cc0bc95dc982f607c60b58339d7e0a8c05182d4852b00ec04780b50fae1f7c412886b052a157c1e75831a53a0472984c03f2611521e11e948689eb057436884f509a160be11585250ab15ebe34d97aead2f08d4b4b42618cd60982c16d30702395a4e36e96929f0b3e14ac7556baad65692c15d1c9217e0ac48b7554d8b6e5532c14c17d2aa5549602b952488c301641de87bb0f721184a7f5559aab2205ac13c4fd30195e4e3699792a6ff08cc058937eb04b4d8c07255578296555c3de57c7855a53629fac03b0b2e4fd412c425d906a091433580f311861ee412e856aa7d315449f454b18d020baa364c8470a521ca40d893c729be535492294b10d8e1b24416550d8cd203d4a8641fd9c02313a075c0452f8d039607281fd01d5608e1cd814b100d1d3e345861d0e9d60863d181b30a4e56529fec0cf29b9144e2ac93fd0a2551d69b581b128e9607e58e8c3307022f8c1c18bb318624e8c1c28c36b033096cc0c581daf2e4c5ac0dc41122394cfe99f9312b0330cc419058178d521c7219ec33d0da61c7ac0ac64130271eacae697acaf871eac9f597aca777089c9dd46838d06524aa03c22f280d59ae07e97c28bdb164c12945e78bce17b42c44d65acd6088264dcc9b1ac945362c8914c8aef15dc2b785f2b02315f42ba85f2b01f51542e88320b01b021c0d34ec38b323b0c12c580b850210441414c9b874e326ac04c22f04662c82c03c4df0f4e5ee2bf7c6a92fdd49561e4930124a909862db83050bbe233c90a883504c2002c16e5805848e023c3dc5767848a5d9abdac7a30c425ed409147578f421d5ac01c6a71fdd60063348466a1af010401f90d6a7bb164c79893dd2b415ffe294822b28a15ff6bd692652e6922a610583b291331b4426646ab9152226234dc6ab0d361622bfdc3a50c9e1e62af6c2ff2bd94d6e115935aaff30bd492041c78a6e51020e1c1c703855f3e02197ceafef0574bfac2390345043e0879240a7831d4c9e09578a547534c01e80f325455fce2d186b8afb30f0c2d397d88387070c01557f1869e069abf7c7b12fdb0d3c38d56df884e5b7a9d0c1c927415fae29b8516afd32064ba057e78e721cf42c457e589e239e2bf1c81904b15f8600b802702855b8e00996e2afbf170c36a8588afbb15242a585471d39000e2a68549000514b6be581d710fe22c429657db90322292becc6090b1102ce01d80b32f955f5e44f88fcafab15342a485471ce55f26be697c90a555f4e00e8142afa315342a585471cdd000e43887bb10fa21842108003079d5f2e2a685492f9514ae2a485470a555f3e050802a8a571d3429557cd8a9a15242fc841eaa4715342a59522af97024421057c990da22b2be3c10500555f163dd94fe836b01641f14097904a025c14b81b50f715f0e33982dc884b17e4212555f8b6e015c430955f242a517a9ffc4f52f49131eb3893ff098d5f062949356900703c407780f310055efe1d186d30f3142468488276af7b1b64269545b86d6516aa78c59d29e15eee33f867b0f3119de2e382748ceb19dc33a8798a87b089c05881dea677089ca1e4fed81b24cea7f5cfed1fd60882bdcc85b117a503abdbc6cf0d9a1622bdac7710ea15ece2f8834d05154c763da834926395ec631f865ca97708cca5d53398466033c3d6863f26715ebe36884ed0e2d52eea5d80e8ae075c0c0905675829a1374b3a47f98ff25cd2bd5c5e52f555eb63d5940eaf5717ac93657a98f621daa3bac7a5281e22e445d890911e61be43ba865eaf4f0cb48ff57a58da2134a2e6c5cd0f314a9e95381f8af47535c01592f900c20b52bd0c2332ee55e7e1e183bf08994ebe25993af09595e76119916caf3752ec073579982b60682917c03d04ae48bc08c55718b4e55c431b537fa6fe03aabcbc56d0aee18da91fc227016248fabcac6070c6d5e4e1a79384af23044c9785393886e3f12091c7ad27260eaa08ec123000a0472bc7c5a10aee181c94385f2aa6354c412855db8f56576a9d8c3c127615e363d587a11cbd5e2e7558eb70a4e330abc4d0bb22d70ab48b55361846e4d82b11c60f2c45452e2cf914aae7b1864b9e4e1b8f4a386a3dec32b0f794e9632493a4ad5f00d4aa856998dae5a6229dc7370a75) (q (ReplayFast.packedGroup 6 0x278e7649118911f5d5488c483d907a246415585730b02223c31b89e29d93459c15690b693c724642219498911f1d9c41ec8f112320aac012858107860f144f19139227644f407e86730a06119c44a888f107a21f416f952106b60a9c88549e3a36e278c1e291b5156701042cf8ab2956f0efc01f803d22612ace99a9624955f1b4c18e4aab90862952553c0372a1d2a96b0183c8954704e42574a8ba69a1a4a535d87f2f59278e1e191ac88d3152c2a48468938b090c01c809127a5253612185990bf252bc9004919adaa23c61df919a90f35f1443047758c7e2b1a37cc3c1077e10544f185f10baa0f14c4186f915fe25c4585940f046a22e448487752d6e2a0ca498aeb103a0cb44d196cf15b91dd61e083bf082a25c42f89883158a2bfca0788bb0fc622d44429279108629ac9f383bf078a41cc8cd91b527ee4f8c01a86010eea46ec22091b71d9221e41e547758b2e0ac4312924312311be61e083bf082a278c2f898830baa1be43ba8843129a29344e28a628eeb0f044f191a720e601641df919b082a17c4c4185d511e21dd44ae896d2dda18fc11b972891e32b1c582863f26a51dd637c83c113c6469c8398059077e466c20a85d50eea2b0447883292ba51dd611980352ffa1dd4196859b122358b403b48f19582298c53f95d304c60c9419689112406267a37cc3c113c6469c8398059077e466c20a85f131061754320865f11e2242455189752ac22a2c2cd86f895471754320865f11da49e41e191ad078a46d47da8fb10b0a15cc2c0857b302a4a6c5828aa314560a3c54a93a115e6142c91386bb0d82556c5734aa3877e2a868cd82ab2da92a2e35d86c12ab625924f1c3c1077e10542ea89f5128227f44f189e494ef1e1c3be871a94931ec4b8e4a17937e56cc56549e38f562716bd6863f2b9926ee2819520932316fcb844959950e524c57844c1815612ee30c977489732aac25c8ab7098261c455384bb0156210c5578a4912b2033411a928301ce14943f089bb24f2030c94d8a17051e264225dcaab098212ea4c8c37f151512ee4ac823510862924557864109722adc1df83c52f3e1864b9484d709762a8c25586a71565130625c8ab70a7a2a8a25cc4c1155612e44dd85210a46278a260caa3097226ec29f84c10c322aac3d0884314925e7c0558959019a130e11a94650ab113065578aab0986148426044c3955612e44dd9865154e148c260c84314921904513895889732aac26084b915661e7453b884314920e741e183c50a8e08ac29484bb0aae22d445e88cd29be61a2260c8432e32292225dc4d909be2a947e489908973496c4218a49073a2aac2a387a1045614a4551987d154a271455381b30e4e130c25d8aa10c92233425c84c1245a1442261c1b330fa2a941158547108629241ce85572db622d4453851109862324b8cc641155d496e4218a49019a25624e2caa330fa2a9455585290f42210c524839d077e0f0c1e293a10a622a2c23981b10412084c55080d90d5e539c255899109ae496a4c3c9c530e62742421c84330ea261c1c298870a420e0cb8c588d870626dab8cc9bf13a2273431f9719070226c2b8cd03911ee22f498989c8a17b0c5413a4a3d8c7e289e11a9340944708eca534987908661d4c468986943702ac9a74a118be25c624c3c381130d282e2a3854d158127663c782d0930f621c11385850ae616042bd83c1078a42f450d8a3d0a9a033c4ec943714160e6c51593cb116a230450898230f92261c0a28155273e288c3bf84d494230f0c1e281b30362289c9d08a1093b3276485ed887016207340128019018a089c29085730b0218dcc4790bd0c422b2c06780e70fc622ec9898b08b11f02c45628b0f28d22bfac46c3851085622e1e083c50296053453f9889a9262b9ac43c96d12e20e0c49e822b0a421eac2ac88b711fe0e044a4988912aa0f141e193a112d251e4c4358898f561484c42988792f214f44b058858c425352c3ac843070661d2c41d883160a1eac58558838f4a1e9c57f588189d61b7ac3fd21127ed61f62769010b0f70efc1e2813f0959433e31090ceb0e761cc5845875b0ea210ac3cc3bf078a1abc2555875804a0064c3a8381018961de4db9493138561d61c2979f0ae616041c08636b0e7149457d587187860f14ad8586f8c7e5ca24e2c9c50a4e14a457949c59392148c4e2586d938214a456a56e78f721f3403b534582ba133a808c6d12ab529de1e083c50d861b0453b9493154932c609f84b093c761945534843955e2a844ac82bd196201b44f188430be25c6427b8aa290872aac3d582350c7e033c1df83c11566210c7e48aa509b2156c45d87e311e6197cc3694389f930f041e2893382ba13cc267484395662aac3d582350c7e033c1df83c107860f144c8964709be01bc03888b511764d14a2b88850fc623cc30c85f920624fdc32f80ab012216d42c69439089a24cc25a94932d02210c53b493393222acc5558933076a2a9427f84a90a622a9c22f8fc899632abc65887ab155532c65508aaf12b240446588ab6a023256455789e320222a8455580cf046a03a43f188bb2f5a4c4c26b85211546021cb7389910d4e591c5595011954218fc06783bf07822aac11a80e90fc61f9445d88f72f5a197c26b9010b0db13e4551586b8d4e5b9abf5c3c3078a1cdcbf54cb199622aaac34ca8b0e4e) (ReplayFast.packedGroup 6 0x266a587c687161d29f62758a7ca183420ca6c9066937f1a1c39189bf08e6261c4b84fb187820f1436086c330ed26fe39187870f42151c1e083c5035a084c26a8fb10a5225ec4e789b5138626fc118839d202305343608f0e9f631c8c34389709e1f1924ac64b0f87860f144b887230e521c9c28b8af786de2a42562c6870052148496d8521097214c44b8836f01b12af6014888f12312a16343853f30ca2a142918af9133658dc5084a858f4200a45428557046a08c449c4a85b0ca1e8445b88c111fe2174542823114225a74551c30f15f12a16c32899b0e4e1d4a526c32d14230e0c25c499580521264253883d05ea43ca4b8c0292ffe5144118897a80530efc1e284d7005225c48918a4d14222652526c029078a0efc26b89712246267c8858a1189560bfc256497189ae25c45088aa3149a2b52508c971142200a426b83bf078a2a0a526d13b12e200a426b83bf078a13645268a8315bd2936526897109ae2a1455189c0950b2a1401483c5077e135c56284ab0d0e12b40898af70a4a06cc78787fd116e2af41159295161d2bde292822b0f425a82562c97109ae2b1255ec97109ae2af4562c95113cd2af601484d730d52a1654289710052135c1df83c3078a12ac5678517069e29da542c9710052135c5518acf08e6082410995ec950704e42564a4d92e20e44526802915aa61945678ae10a461c9c56e8a8326562582541c3bf078618643109855089928465668a1115a9298e31f9772949b00a426b83bf078a04cc256497192e22b9c01484d714c661e489349718052135c4b88a8330f22932541c02909ae25c42c285730b0215ec4cb84df30f22bba531c99f09ba2c12526c4d909b6269a515d10f29b2461a014c4430051285e10981a4932b61644ca4a1189b22b7a4b8d127159925460438a108a1f104438e42a986ae609a06cc7290e4e2a42014c50f055200a426b83bf07821054036896d15820364584853d15a9036606c8951139214fc56a4951819e089c4a8884326ca56ca4a8c2270f3e033c4ae854b0b0a15cc2c0857b14c650fc0748a2b0fc21f8c4428859274a56cc25e84b929be0dc454a4775872e0e744218a628053036401482d70a42135c1df83c1082a01b43ba8235262622ec46087e310ba03a406780cd30ba293429e853f142e210a287c0d90a9600a416b8aff09b2136c56e8b0b134614f429f853125ee2c3c4e68af7150606cc1cd815504564f2c4b88ac5266222d2154c5d512a22a1447c885d05521eb4bce896c855325442878441097216142b980250b0215ec1548a2b054a42b2154c0250b020aec1b882a8950b25744c584b90cbe1e7c1c28b0893171eb432f450f92a203644b688430f5a0e5c560895d0baa152c26b83c3078a08ccae980cf0cbe4ce4192841111ee23b40be8889133e40c49bc92a5097a12fc91387c90e46143c28f8af292bb18fc56049518baa036401482d70a421dd478b8951137e14fc55c49518a42576c4a88ab90a622af24a8c6410a42135cc31853d1596293486088428eeb136c26c854b127225d44b092f70a7a14fc298895112f224f44b4839b0d961c9c4ae83ab8f5618fc54240d989ae44ec808912301b20eac3ba897b0a7e26523bac4df221614fc4e443ab960a269c7d889ce81b30f0426b955b07860f1426782130f0e147c4c5839b0d76448c80883ab234e620c06c8b0515f22c4458587750a8e1c9c542d12511990366112839b09be0cac5798ac115fe2c242a481b30c7e1c9cb2588c901b2214c5428a62a34f267c4d3899b1326282c4d487a70e4e469a32bc63f0cad469ec1789a3292a22d289dcacd0b0a15cc2c0857b22762bbc57384df132e5b2c4f5513b89ae0efc1e286af095e0be438e85f113d544a629f853d13a1449e56a84db13292a8e1df83c50d5e2a8a892c8bd305d430e45a982ea1831ebc11581b325da156408988b725be23fc343830e9f931f24a2143ab8a7a0eaa7d8c53f30b12a16abc88429317135c1e083c522464044a49898b150a137c53f43ab89ae448c1d54ec9845206cc0ee430f8e4e1e8c3a940299f620c3c17991851f620c3c0fa8fc9218200a42c0857b027215cc2c2899721860bcc1df91790b363b243348693253223ec0029412a187137c57350c1861e3ec40fa802909ae148409c82f905e6044c80890c1139e25ec26f89c8a183135c80883c1078a524c861917728120dbc1c290c10de64edc89450c389ae40441e083c529260efc8e591d328121bcc1b783852183269c5888a99044a50c27e4c2f305f244ec1e08ec9096e44948e691d500821bccb0b402989ae00a400c83c1078a050c4e082f322462b3489d8961218212dc8938fc9218543068928fc9218144ee1df83c1078a474425b91cea2470f041e29344861f3ec426b92df22460c3c1805131a8e652e2187c4d7061e0eae8858994861f0c941e083c5068e0d3c19a84b915be29e43d486c30756215c420830f288e05142678acca247135c96f910b132a448c176858500520f0c1e2913105d64e841bc8542a27302c4aca51318a42135c0ad81a5047a258456a93570971448e290838f070a0e441bd8a210972270454781b112c22b540589046a217616456a4fb185fe3ec286bc17925c13f2605894d89f630bec17a83bf22f23b2486b90e301ea3ec489195f1188d3ec62cf92e102f245da764c3c522f5))))) (q (q (q (ReplayFast.packedGroup 6 0x16041df857b078602ac05889830a7a114a391c7a71331190e4e4877512da06cc06c87c8883b135400c87230fee215c20e86430f520cb41d647238032053432186b500520efc1e2832d264619b608998508c870e1425c45418a6661c226ac01908e715041df83c50d6a32c2229c63508991076112822d12790f7e8ae910f055e46421dac2352f85097e43c958e81e3457488782ad216101d611a9324803301d4b658018804b1e84bdc979c8033280403a813902d600a41df83c5003213e425684af132a2adc08e87ef10ce0f2c4784019803201d409c84f90a5208ac01480250b020efc1e183c5123212bc155868728a21d5c3938619157a0a9c9d089ec803301d409c83bf078a03c412f84af005220f448c82ab1392009400c896d018a02c417a90c484bf13e403a41b789de448a078c0750a7e13e4c3d407580ea03c44e4853f00ea03c44e4813f15fe25745848b050f3a1dd44cf8029077e0f14c3d9865096213ac579868715ce060439386c11196242452686fa8303152c2a48ae281e301d45848075133e2c144b680d901e2257457f417f865a5992078c79d044a622c3ba83c107860f140788af30a6211cc28b81ad04261e1c39184d52e0a2b9a078c79d044a622c3ba83c1078a152439381b3040e592c4668a7f0d82622206cc0cf158101d60bf807501e224340c081b7108612e401485290f4208ac2ab88b5108e07342a383b504be24d452d839d07be045c1b780d9152252e49e381b112e219ac14893ef0f9203344b443df805214a43d0822b0aae22dc3fe92ef15ed097e01485290f4208ac2ab88b70ffa0efc1e28531096211cc08981ad03b906de01485290f4208ac2ab88b70ffa0efc1e183c52cfe0cb457c93a10a622a64bc884b0830300a429487a10456155c460885d030256cc25c4181836600a429487a10456155c45b87fd074e210c1b78381036e50f40c041b7929214a43d080290456155c45b88ff0e4e1d540d99687116a211c15893c712a90606014822b0aae23042a38a09073a033491a9823029a5af20bfc02900ea03c429487a10456155c45b87fd121a269c0c0899b02fe24e20c0c3bf07860f149d08531131a12c40d8811303b905fe01485290f4208ac2ab88b70ffa22d445387270366244ca1e851102fe02bc0569739125a00a429487a10456155c45b88ff039a0ed407a811f12e21d5492287e90fda1a242fc888d11861ee447084650d7e054c1ef84c7249105fe01487a1294903c648683bf078a03c40db897a81e324341df83c501e206dc4e740f181e21fdc45c964681e301d448683bf07820f14078949304be06dc11887a100520ed41df83c5125e3ec44e1814d291a06040898031096214842ab88b9116a226c48488852cea13140bf86fb0dfa16d402c80f50d1648ec3f487bb111a230c3dc890b30021074069864308ad097e118832d108612e41c1893d136a00a41c089b12f862732078c0f106566234a0440f184621e8401483bf078a097c25885210aae22e448480f1309e14fc4db425f8052044c09f8181029626da078c2310f42151c01483b5077e0f1442080f102fe097c0a586c30f7a59a4a5181810df60924079858f0b6e015c0898031247612c43f48521242a20d4461855727f2114c45a864529bd097e1df83c5136e06de09f853f096105fe33686890df503c6420889b005201b437c8231098a03c40c0814b14f903c6014806d0df208c43d08547077e0f140898031096214842ab88b51182097c07881210fd220d40db817f037229f4229c6c30f7a60dc37d41b7876a0f0c1e293a10a6a26e449789b7036e5824a51425f914e1484018802907860f14999817f274214d44dc8fb1136e537c37e87bd3046528c16085b101e6014c12f8121254220820bfc02900da1be42758ae280eb01d489483c3078a05fc0d981b115f64e8454e417f805226a41188b110f4e01d429085571182217445a89a912b22c44118854702fe29ccbd3884282ff0e7458740759352256458887a7046224dc486854700520ed41df83c1078a12c4089813f13a2591c45c88b70fee226c3fe897908a6076c4c3818102fe0cb4195802f10862a1c5399493073a2bc4b6d84c501a2033406a845f00e925661e083c5029a052c4ac498792f20f041e183c515f65b642398517153a084c3c3872307324bc426a884315e22b2c8088a7288a727444bc96471172226c45a87a70a8e0f041e183c50a4a261cb6c84730a2e2a7410987870e460e6426a8af115961b04b3a931f08a623224bcc1ad036611cc57d490d8d0e26fc4d48b11121a591c45c8909149a2a12486c9bf16221e9c4d482310d0e00a42b980250b02274448685210932155c48c88b905562424542832d10860a9431b8abc921b1e9c118854700520f041e28aa3108629cc1ce8ac5121a2a141958a8729262bc40a69647116a43ccb6d80cd12f143ce1ce8afb08e606b4587c979019a1f22562c8bd2c8d2a163d3802907820f145424aa38f4e08c401483c1078a0cb4abd8a858df617d43618958937f1a1c01487a1150a2b144df884315462c3c4bd8fb1065a1bec48688bd2dfd2c3e01483c3078a59fc2948971065a1c8c393851713352a8e1e183c5139e14a44b887230e4e145c57c49bf950a2b14343802907860f144df8517130e2c3c25c96f725ea22dc46088ff10ba2a8c490830f065a) (ReplayFast.packedGroup 6 0x45b442a88ff10ae226c3ab8a0526de04fc4c483d30e021a1c3ba8a668e0312cc25884eb09ee116c52b84c514d91be6538870114e20c7452287090676281437c93c28feb14fc09f96c88fdb0cec502831d148a26cc53887a3072a072452c81b30a4e44e44a547578676005c01180c507220c74522894b015629c43d1979d10b61f9452f93f714951c2618e870914891c062918a5e883b1864b78433b871e29c41c689b306760c7452282291242217420e433b86760c74522824f04960c94180875713120cb4193870114d91d5e09c8a50883b107452f433b86760e344d947098466252a380caaf147d0cee1c78a710d0e0c74522870114b20cec1874701863a2914533838f14e21a1c3d681c914821ca438487530677247442e95b2861f149c187431d863a0e04502431d867626243ab8a6d070a0e0c53889b3044a0c7445b926714bd0c763ab8a6d070a29c43ce836f14821ca41c189b313b60d1418e8a3f067626241958701109223fc9e38751055e443a3abc94b0496299c155831d147e093c2ba80230b06005c3ab8385263a29c431b89b3018a188405890ab060a431a3abc9db14ce0d4c15585750046160c1268017070a4c745388637018a433a18ec331049e092c18e831b0efe22a219dc24f04961d5c19d8a3e8eeb1e7c31087508eaf0d541c08a6d068e299c3d2870106de29041c28a710e5228143108751122a211c2ba85830c6e0e0c8c8836f1482092c4d994b9060a455a380c701070626ca380c701070a29c2380c36f14821c043ba8989044a1fb40898381140a1c2497787ff12361d5c53347ed8d0e0d2412783008eeb0d5438047578f3e62123aac13906011c06343824f14a21c044c48139068e0c02380c7010e1314a452f4701844a29b43ce836f14821ca40d8824f13b60d141808381022628149c786f98c42299a20ec22b0a5223049e441c983921072345c7a72c5d19b62e3827d2595192600c84f70d4e1e1cbd58fee8c8708dc2e9c63f003d16fe38087090f3116162db85930bbd16062cf8591223915ee3c787810e2d15ce36785d28aaf16fcbb344b9845608a41138b7c883b093c126874106d90f166938c5f1a1259fc69643c182ea05e4839402996060ea200fc7ad2ba1006620e8029078a12e411b801f1232006427b83c0878b00a400f8919003213dc1c08a20877f08bc3fc9322803f007c00c84f712c2007c00c84f7078a210c1df8029083a0ed452a441d803e006427b8ad4878b007c00c84fd078a155c4cf43c58032007c27b822f15aa0f061df83c50052616a00fc01f00521be41e2918b04fe107200fc01900521be41e2918b069e007a1dfc9fd003217c42b98029078a006437083bf07820d3489591d923be552c8f04573803213dc56e4557878a00a49ed4553856a516a1e2c55300320f1427e8950878b0f14bd98018878b0f144cf806d078a24e411a80291326268c3d5845e8aa70064014855309fa1be4036894113ea27f411a87ab08be27922a9c3c512fd15063d8971e88bf033c65543c5803205ac1e2801f0be2103c20ec0190dc200a41df83c12e750f16192801900521be41e285f105150f1600c84f713cd076e45593ab124906063d085568033076c1bd818100322a3a1e1c0351221076e00c8ab900322b5401481db15c20f141e18181151e4e84567852303be15243ce88b50e4e117c20e88c90c7e2b7220ec397073a2aaa0efc7a70aa506060c081df003227020c0c01915aa1504c32841d03b600640148acf0a46060453c85731421150629081db083a1e743948399003200a429c818108be2b5453c85470a8115ce19486028a832ae42b9885b119a192452a8541108506060ed841d0f3a1ca41cc801900520f041e294930302117c56a8acf03722ae42b9884d10b623343248a55108647fc1b1832513ce0a34a114573917a154a20ec41d00322b822a0c32923fd077e00c841d15c2073400c986d0032077c1158ad483bf282c00c8ab908be076c3ce854114aa210c0ef863f00322b720efc79d0e5206c41cc88e92d86200442e884f0d16077c9779665154e52e22a0c729073200a432488cd117a155c56a441dafd61072239c32d045e5cd222fc1db00320f041e28472883b006456e8019159e006456a9883083a117a239c6c10d86615a22fc01912c1107639885490732076c00c80292f5a22d422f86c10839117e01497ad116a15240ed801907820f14566949314f21b0c20ed8631191076e00c8ade81b31e8497a932928b1006606c8b0501b2076c4218a6f12ea00a400c8a37076a2c2a00cc01903b60e2425c41db81b22b1c06c8975019e2c141cb83a701b210744d380190a822be401483c1078a1ebc9ed9409292611cc577970b139d06de1ed845f2631036601481db01b206dc27c86f9010e27aa26ac7b3273d114e44694f481b3036400c84eb0a7a0f1400c83bf2e6d036606c81db003216142b985810af6265c57582310f4e591c45d87e311e60efc1e1853d12ca2aec06780e7277a5ec206cc1db00322b9c0db899f07820f14a498a7f0656052c2a08af3005225b411680d90fea060c03684eb0df103664b680d90a921dd43e4864303720dfc54a41db83b6107627c8019077e0f1429e8a8283b7006426a841d133e00a42a0899b12f61c8c45b87fd045614940d986b5077e0f1449c84530cda076a229c5850ae6)) (q (ReplayFast.packedGroup 6 0x25ac4b781c9021a0334320824d1552271cbd094dd0726186405590ad14510c1e086838706e626cc4a241c992d607244b7822711de0c1c05889a8860f0c1c51448ef92de072418388ef044e043406689c301ce1f8493c929b070a284c1478a88938702c451448ef821a03343d6899b14510c1e1c08aa912de043406686412f420c1ca6e41c986ee28a44b781c90976043406680b129ba0dec1b78ab4897707340868023049a005c4bb837d06ea03144a2895709764e5a0e4c1c912de270c1bb88ee938704344b78641019a50fc1bb8a2891df1e7c0868967128a1c9c293862111de33c24e0c6a70ed526e63fe943c8a7704341bf83930a76254c4a2936112cd26de9f393a527c63fb4a90888310f61f54437955309b649624b7c96f136e272c4dc8383155926e657e8ac313722c343d0810d2e4a51b4a00939b10b6148429180ab11122b6457a93e7037e105c28c94c708d627a24dcc10d07160dfc1c98aad152e28bca36828f28dd26de086896f019a2bf456189b7161a26e455687af28da50044cd939b10b6148451780ab111218d456c93e7082e26fe1e9844c937304341c48375145e2a5c0589866936f51a429480b1280228bc1c08aac936b0a144ea49b3a686254a4d8d343152526a608693cd275a1f9454d88f719e1269e33f81a2934b168431b49a3a93626924d0c5eb0bca16224cfc527247d26763d5936c933702c4a6d4999837607e230ac0a70c2a0a92101c2f7063d060e101818290470cd4a01453388d651842998822932b2654a5e499783664ccca849664932b600c353928712ca404a4c9c1b30456144a4c7c235264d15f6000800b023d119e07a846680d715f42e385c500d600aa23fc48f08fd21d612195308bc721d44c845e18bc615742f045cd8062562a2e4c5c90b99263604397b280330064c24469980321a624c5c0193095262600c9448930f0064bd740eb803203aa2f3c0190bcd1a6e00c869a93070064be7497f80325f9a4bdc0192fbd070e00c81c292f30064bd141bb803206ea4bac0192f5525ce00c97b692e30064ba3496d80325c424b4c0192731259600c943a92c30064a68495d803250aa4acc019299d0b8e00c82e292ab0064a3d495180324ad24a7c0192521049e00c81269297006490f494980324a2a4a0c01924d9057e00c815e8cff0064907416580320592015c0190055162600c85888a2b19fc28a8482927f00f433594f0927b0e044ab493989da1c6a465c22b119524de11983ac926b19044c5492f80760f2a496c2372ff924863d796fe92371cdcb5249198b3e453248ac5932bfd244e11b9808922308ccb9a490d8f5e5e322a9c09f0aa523c600c82bd021a4be2474c39b2c95235611592ec91971e8499044758b0e11d2454c5272d4121e612493ee909f0c94572483f874e2eb22d6c32d0b5913061129266883b0c9c41f43618da2600a00fc641003d0d76a36927b058d06f632087ab037a4a6a18ec36106c60a4c911410d821a0c745548023002e10741ae838301891076086824d063a2aa42ba858306ba28a485683850c6d0d76086831d07022aa218ec31d021a2afc126835d29ae25ac31c8afd04664ff4260977286bb043455f8a2912d608cc57e863f27fa5dcc183c0ab08390436086893f046a0c1c1ae972313bd210e2c3824f0aea160c125857d2d26210c19a83371339210e127824b2d26161c2ba85830afa4bac557899c860f0434183835d13bd20f60ae93fe88af1eac31f933727ed0d76086883c8617175432f43078f5e08dc086831d04960934a6b82cf0c72031c18394db015627e412697730c325dd4b7889d4860f0c74a6b878f28ba093412582cf042a031c3c4863909ae256c183896e821b043426b830a821b043412593db064a0a0420894908617043411b830b0f560c74125824d29ae0b3c31c80c706ba536ca3697730156216c42c8619215a1f9447996f114324a14b6e865e86bb0c74a6b8789049a092c16782150f1e51740638639021a0c2c4ad8307929e093c126836d12a608dc1ae8977060e24ec22b8843128a1884bb9484381865bc222bc619088210c4a47851d12cd0d76127824d06da254c1cb87ab28da216c4298859111223cc22b865f082e0d74b528966900321941e4435d8baa151c39888c912be1aec373980312e5043618587ab063a535c3c7945d100229d4086831d29ae1e3ca2e835d14e92006400831c86170c74125824d12de535c1678781041a0c2cb398aac86170c741858ac2860f1ca411b839b0a8e06c49e58529116a249c42387c9060e0d8241ec5750046160c126801707060e041c280c513aa18dc856410d84960a04a48808700da263c08685f115610d76125832506960d344c7835d15612006a6b824d04960b3c10687812ce50d7626f810d2c8e01b445c828512125c1a185c0cf046a092c12694d7059e1e3c31c8789042a0864a2e8a8106160c941938281010e2682185c7af072e47fc49393db10b6148426b888908b2115c1ec841709a614745748af50d96055446a430986ba0c2418592e68ff31e8cbce47ed8156536a3bac52928011d5e11b93408df308cc531433b816242e218ec6f913660cec502831d148a299c4a58a4b01624ff237cc3910df11c2631f972e8df31be4528470182625aa237cca710df229640e48a410e520c7419d87ed0a7206fc52287a30e12) (q (ReplayFast.packedGroup 6 0x19acab4495792a60bb449d81cd0aa2268c8208f391ec63f5c2ce923092a7084449d821d0f0615443c881a512a524ee3c185510f22044c0f982f902620bfc49d840d12a71c6c4a2c9a31f6d24f638d89a292771e0c2a88791001e1c644d192cd1e2523be2a788ef071a3622477c8ef07220e346c8493189b23a6a477c523071a362a473cfd5096e3f4a472d3f11f5d237e10e82110e1a1c3c0d248ad9ec640047eb902f15664092445c14d298121fe11b977290671f4c2e647e780ae01647c1476d8cd219ac395cffd0dcf57947e845ad8a7a1a9c971441d845e10745b8814b04b61754b4585ac8d5b0becbfc46718c5a18c44b946298026006c052808903365e0a2f1c043281516f609c97f08b0f1ab434e85888b072fd426f8de08a776114693452f8ba25152284c50718521364612450789b65872281c53d134512f62cd874d2c064a4a25dc6ef07921186433886311d61efc90e439390b223cc3cf86412f8253841c9865e88bf021c20dc131034d0c760589466861b1cdcb2d43098fae542a183c6d10e350a3e06194c6848308d407341c98f56197a011c10d073a25bc32081c90a8e1eac183828f019a08d40de80232f425374a36835d10b6214c42c87e524f223cc455929b126a00bc02b85fb056216342db862911ba239446f8825242a1f4c3ee87bf2b4a568c03b950b0bbe06c41849556837b08d406687ab0a8e1904445888527c220cc3f388ed25360b1c07480e729c2197c02b802f0bf6163431488dd11ca209490a87d30fba5694ad180772a1606c4c11402392de0c1c14784bb039208d408687ab0a8e19049aa90310046140c0de93412e52141c284852e837b043429d841908360eec0668241037a4c4c4c792831e2e22d401780590b1a16d44538629249a2374395809708c214420dec10d0a7608d429285070a120c349fb81bd0fc622ecb38430d877608d408680cd0f56151c320839d061a6054b38845f0b1a22d4017805924f2211c464956b063a0b1a186c3d90f56151c0868641073a093c12584d70b06197c91388f711da1aec25e953924f2051418682c68b0716342da810111ba239446f87bb0fba1efca8585df000213641f3453b883608d406687ab0c824a6cc2f883124f222f43f288ed305e03a4a70865f005e163447345038a02105c0e4828f046a25bc3d58547021a161c013824d076a4fac2ac85210a0e142428181bd015614bc1598619056244244df84808a5f135c1ec810d0c820e74127824b105e19749f688f70d7612f4a9c8145061b0c3419184d314f506f611a810d019a1eac2a38641073a4fdc40487e1097e49e446482c7061a178a011c28f12de0c1c25d9355039208d408687ab0c8206f441888f72536538432f858d0046548429d887f27d622c4297855880470434066864110620b1c818805b25364d5404c87ab11ee538432f858d0776008c29dd587242e5482011c1cd021a19043d588f70cbe16342fd8831058e151c1ce824f0046090400b82ab05620abc06293d7214619c491188cc897704345648a9f07120e2c1ba8a19137a4eec54641bd846a043406687e501ce06f45648a9f07120e2c50c80b1137906f611a80cd0fca039c07487ab117a1564bd68547073a4d548188091097612fc10381d30a5e22b443684252a4206f225dc0cd0c8212ec476927925360b1ca90922124b112ee32094e10cbe109491094fe851f0c1c4bb828f070a255a147c30712ee256c0e4810d12de1904a00946d046e5dcc42d885310b2222493c88f327ce4f8c49a84170b1a14ec49d84bb0a4a254ca90828f10da4862183c96f03921eac2a3810d0c820e742c1895b060e5004b92946d046e5dcc291874909ae216c429895f12ce232444486bb274a0f6425e948912c50c1e0868957060e24ec9e588bb11e633c449e89448b07072411a896f0f5604342de876d27a20334320865d11ee1f94074802f11da49e444480ab268214a4a4797290e8a15d42c1824d11de18dc85686e7021923be11a87ab021a1db49e880cd0c82197447b87e501d200bc476927911124d04294948f2e520aac373c9b70dcd1db63b686210c3204342949283015603344c7806d0c82573c2ea824b2de226d23b6c621021a190406687ab0dce23bc3b6810d019a190411a88ef10620b1c94d861b0c3a18843d58547049617544d4888b0fce03a4073806d00ae25ac142893093530434066864111de20c4163929b0c36187431087ab0a8e0e74120935520620eec04c805b135225ac9fb92830fc2148c3a488c927ae1b1c36285e293530434418929b26aa02641dd80cd0c820b1c2db861b0c3a1eac2a3839d0482263c29187492a424f5c466887b0d7a23424b5c84d021a0e74120802f2ad6542c39487d7119a025c18e48ef8c36188411a88bd0fca2224a5a80e901ce00bc9aa809124551b9e4de8a9f070e28621c9c61d0c42190411a80cd0f56151c1ce885b10a622f43f292792f5a156407480e725360b1c3a4802f011e16dc1c988c88b7b04344b78641039203343d58547073a5f04bd094dd28025c94a36835d0c4218743a4885b10a6216446487e524f223cc2de88ab253624d4017808f07271b9c9df41c9821a25bc320896b019a0e4c0e48aa9160e5e84a6e86190c4202acb788a2883930e4c0e4896f021a2c1c4e3838706e626c4514439383920e4c1c589c68727) (ReplayFast.packedGroup 6 0x164c00e854f276a402c3788139027e2ef462285251895239e0ba95de915b22b401f80351d8d22b679680311dbd00162068004912b3fcc17a928e91230abcac347cb9ebe559478e400587f200121f6c13f285909560be94c4800b001400e83d31fee4edc7ac42038aa20fb2002c9c9003a0f4c4bb8521043a154410887910a9e0014af2831f040606949d780ed04aa1f2c7968fd102f222441828f790cda3b7c7aa8ff3201e40823e5c2550aa200741e985210a9e080c9d780ed13924edc3e58f1c9123154460389c32dae302a3e5c179079700fcaee4255803a0f4c4de8f6284073edc208825507960014b1886631f02272422282031dee412c0be803525264a04aa9425587960014b1886631f02272412a8411125e00ec43587d530523bdc3799298879700741e98fa084ab3c6c101c6f30b362a2a002c01d07a600147b190012b1221ac40c82032bee3e341e58f3704aa3c4a1e5d5f71f1a1824ac8903e8407007429084ab095a0bdc4564005803a14841e984ad095625dc10e87910406007429083d3095a12ac4e4800507960bdc33687cb1ebe3d547a68ecd260600d4af747cb8f964edc7fe47cb8f963f4476f930302fa0164019955d11291f2e020958910c221ac44687d5260660a476c43cb803a0f4c7bf8f431ef20bdcac48f7510c222349814005803a14841e984ab095a0f6417b800524b20f2c4b588e71ffa0c144c8882110d256247af43cb803a14841e984ad09560bdc8008fd7060a0f2c1e48861242a26421e5c01d07a640042cf8f62800b007429084ab095a1eec4308005200256247b140058f762184439889105ee0f643e588e71fa23f541e483cb0ac2001423247cb90ee1f2c1828990939325dc7cc43ed8b8a0fb24e3c4b712d654fca7a49c392ee00743c187912d9926f69db9000936f10e4ad749b598ca26ce2918c6293630f2401f929e935300fcc16497785f6188a4b7c03f2b7925ae25b925892cf00e4a784623842e188a4b1c59d2769188e93f862292bf1674b09495b825a00aa4abcffb2bee3e2a472c6690cd623947af494587f23d62495c01d0a4252ca477c5510a9e3f649f8903291cb57947a646239e964ed47d0455791ca3e52143c3d32015085e1e9801c83ab03cc7ed401d83aa188c143902d003a085a143c1d50c4600749c9825b1256155c14385571256021c96a45578c4607542ab85510d5213fa0eac1d5003a188c10bd3931256096c14241d591de24ac7db8551010e268a00ec40d0a9e00743c18211128a0eccbbf821703a9087e2f48588842f17c449541d5928a188c10f821d0aa2084410b81d52bda255c4d1832d1fd5075600e854f03a9251649586230e1e15441a584ff1289255e00e95e0925700742a7892a92a7154449dd3111a5524ae62f8d270a4a3492477c6230d52155a3c5cfc52726557cac746238f061e2c29085570c461daa2abc01d0aae57ea311c619003a153c2ab95fb0c4632cc6528cb50c7e21fc1c2977e8c47007430c854f0c4614941158e651d1618fcbb9977f0f56153c2a88e7f11de23dc45e855b09b6136461783551d1923be2a78e650c7e1eac32e4623803a155cafd86018c323a44733863f070a4e547224557803a153c2ab95bb1965155e2a785290a4e3a2223dc0552dcd0556067863f0c424b4200ec01d043a084423d95ed070615442a7855702aa3a2473f8e43185e2e1c26d80248aaf007410e821108f657b41c183910aa23a547258e8724fa5c920aac01d043a084423d95ed05f61e4417a831f06f20e0c2a885450a462e247228e271cce3a047048c31045a0e5c3d1979d0372033c0aa959688f7148410b8211127607e406080230176087400e82f52b82044401582fb0722112c7e28f23272610e423d86e108fa08743c8831f0a9e3d347a883051c1e381c2918e0888fb00f49ef447b843a0844966807d0341112e10e82110e1a4b3420981a0803b24ec791801d089600fc018803d08f6155c76f447b88123b32225c47b003a148410b8211127607e40e6847d0c02112c20484071f8a188c3f792a1102a240480b82ed12be24ac7b694ed1de9188e3c185510f220474090816b12c613fc176871888fb1e0c2a887910a9e0f442cd886b305a1fcc0b58121247613fc076896308fa0bb438c8fe7082605d47764601839a15442a786010fde048491d80ed08fa3ff2300c5571dbe11ec00e83830722148410b8211127607e4055887311c610cc222840d07ee3fec8048fc51fee17e42c6874d2b4e2e3c72593fd0c45155e207801c88f7007423d87ef10ce18042ab83cb2015180601f80312016102477b447b88f60734090803f0aae402a23dc5510a9e03b407a847d206900764a982ed08f6255c1a583350c023f3c4b18521042e084449d81f90046030405d89a706f223bc10e895f003a0444346c07d0055180649d8f2288f724ec79187830f221c5c37081cd12b6258c23d8f6f007a04843f788670aae52ac80545578a42085c108893b087e07e223dc9630a42085c108893b03f207344af847b024233ec01f803d1d9a102c7aa447b8fde4a84433890107a21a4c346859d1f1e3db200ec2ab0aa2153c23d847d1fc615e42bf801d04ea3cdc80f8fa51f563e247a58f730772180404c859d007a155a4b1c5510a9e03b423e928e92bf198c334866b25923f524add0411ec63f5c2ce803d01e6)))) (q (q (ReplayFast.packedGroup 6 0x3f7c0bc8c2c81f31bb402d90010aa2087410895ed134501ce3769001001a154403989a3010e254a039c6ed1f8a10e4370847c80b71bb407c8073001e00dc02d40f98122023c4ab405b800a3efc49486ed1ffa03d400683fd1fee01cc9c9805b1f8a09141de87b9101e24547aa40738826003676a821701f2003403980051f7e4edc12a849b092e3cb480581750231095603993b701f200cc0028fbf0a9e1bb4805859d04ae205c3ee8443088210bc78490091ff60acc2b480911efa02da10bc073000a3efc10b93b70876400210bc791001a0c943c180f90e36087410881a900e615440be89a3276e0a1c08cc0730fce532a07cc07301f21bb44de80051f7e110c00681190dda044c206878b001e3c2208cc0051f7e10ec03993b701f201cc006832520023cb4225817508c903e60028fbf1252003403980330232085c25193b701f1085e08c84d700e600340be8465064a087410881a9000a3efc49480330aa21e442a789a31492150c9db80f908920fcc223838d2f0a085ca9298291df60acc80e4217801a01cc01987d10f9e1fbc40897411e7e311c81940f99ffa03e479687d10fde311a08cc0051e3e3efa07cd52530521bd2039c0051f7e01cc78e8f1f00e63c7407c8ecd1ec60034192821d042206a40028fbf0f0615443c8871b1ede268c47286f3094a5d647aa407381f23b347b180051f7e044c0398119125257944e18f6e82333b3400680f91ec605f40398f550062044c7af87cb01ea4c1412a87e90ac2085ca0940739d9a00c407c8f63001a05f4192821d042206a40028fbf0aa224f47af8c470fd21fac3dd888d0f9e227ca928073042e3dbc2518c2c81f33b34006811901f205d420086e11eaa114c7e2870d1ede0756472974481f304643708ecd1e3a03e47e2870d080e3dbc7aa88e52eb104664b58ecd001a0c940028fbf043a154410880f903423c7427f8175092e114a07ccecd001a10e42ea80051f7e044c0078ef908923d547c2878b0de23dba006cf4b01f23b54006840d03a9003676a803301f23e640028fbf001a04647e28f2308720664245961082331c5420382ef1e59003649780f91f323b544a280051f7e3d140028fbf1fca00cc0028fbf0aa20964159881725421f7424281cd0a7e02dc006811902d613fc37087151f8a10e49ef4485800a3efc21d8259102e1f749508599056600cc0028fbf0a9e15a43a28543090a3ff41de80f50c463fec4e295ab00de047a311c005085e3efa2b4c259102623842cc889126e63e2c2fc95f71ff5122e37093de88a700147df8f550b224c147af89292bca3dbcc1c8f4c85df00142b48fbe83ab3b047e240f99f6e3b547cc82ef01f215444d1834b12a503e67cc872f03aa03e417e8fce81f30bbc4e4855101f230fc0bb845281f300147df80f9115a24ac7b78f1d1eaa24a417881770c4503e60028fbf0916128c81a8f6f1e8203d425b803302ee03e20eacf990e5e00147df81d509ba1b9c4e5848b094640d47b78f4101ea12dc01980f9823e39c43f587cf01f1272e7cc872f03aa137437380051f7e22b44958f6f1e3a3d5449482f10c474a3c7af82170f964b843f485910f76188c7e246e7800a3efc74782fd094a40d425b86e683ab27242a881d5187605dc17c845385f63d020eac4df07a600147df82f9115a07547b7892905e23d7c3e58f4d08a61fa20eac2fb20163d04257859f25c257940ea49c9843a0844b68472f9f320be4397492ba76e3e82397c92b0d0e0bbc10e85510422068c39749c39e9a3c747aa8177307124ae177892b000a3efc7478551043a08440d189a30916270c0bb8f2293873c8cc1c8fa0925757947ca45578ae217ca177c7830f220cdc1a685570d0e24ac38b85610cc6239433586690bca0bbc4e1817712ee27241768fd4939315442a795e509065d847ba49c38aa2153c79342ef800a3efc74782ef1fa9155e37087830f22270c79182fd0aae1c5a4e1c34d069e1b840bb89c30e1e155e7b784030aad270e3c187910e2e1abc5e5492b8dc21e0c3c886870e2e100c34397591eaa155e01985510a9e3f3c495866b0cd2155a49ec0051f7e1e0c2a887911252122c49e497780665322232cfc527261194a76496b881a3f124a2c00508823efa497c00508863efa495cfa125323f3a44ac3b707723fda397c5fd13451bb6002843b1f7d1b9e8058ef7298a39c224cc3d31345119692b80f881f700147df84990946400207cc033290501ce75e8669000a1514397821700b24acc23283e309c601cc37680f901f6033c11a8fc88c4725ac4a2444b800a112c7df449d96422c7c26c8b248897126422542179ebe12dc39740058c460bfc002401d8e4209d2002c005125657944bb8300800b085c0028f23139205d47e28439003a1b9c24e8895065624bc1fe89c308fb11f47aa49c3800a3f142c895f3276a218caa48f58925f00147e28edf1db63b3244ac01d0dce127400289c91f8a085c7918175112a57cc91c4895800a4e4c43092151322103c1fb8ee48dcf2724791821702f23d8c10b80051e4627240bc8fc5003a164c9da83d32001085e3738f23042e00742a786b5027204fc5db46e7800a085c7e28f4b0b2657fca7d881701da4a849d98894842f00147e28f4b0b2600742908217125e044ca8084b1276a1b9a497cf23000a3f147a589c9042e1e444bb87830e32) (ReplayFast.packedGroup 6 0x36d41938bfa82434bf4090471992e61c62495c189032605fa130c6f104c124a647291e29217027406248fd9c060cac61048ef8b9e42f2108c2110c6d23960be817522010a1e12d878d050e0c64229858891bf1e1c3be8718914b00d42c8958f0b6a3c2c7c287a5114922fe275944a915b05a40bf46e3ad5e1bbc3718862842325cc10844618dde1184b5748a58b2256e2451c19b0316111a242d4710146121244fc3332a59225602b85b71dc122460dd817e8207040c01548118c7e4d42215c97f085507b633f81ec8fdf448490391c88fcf1f9c40b47eb8eba0b323f4c97f0a2d1f9e01b92a10fba582a3e8d515060107f67008c0903f91f3e71f83271c091f2e8b091a88f33446c8b482af23811e462ce95fe8f1752748c8476d807250cc3b6478382ca133a3b6c0392b551cbe4bd84cc8e57228427046ff8f261e1438d46f5856617e476143b987720ef48d241e38bf2078a308d52f300a1f5a215c61108551bb64bf851c8dcf17e41dd85950cd2493c92441c58f6a1c6a0e0c1c5038200aa371c7bf0bc11a0610693a88ceb0e8c0ad817e8c53049409a88f08c470cd45bf460788d65b7a2ffc1b30f3e149ca2c9375266509862c782608bc7167c97f45c9917e4a74aa845bf89ee12ca2d7c5d12a5a0d049204569814a05fa2a8c7292ffd153e1ab81a68a8b1b44278871e8a0f0fec20784d28a07140c283817d02ee4362283d06102f2415a281d74b20c913962cc8252896f033c11a87e311e650e40e444a39a36148c6904005800a502a24bc0050bc5122e00285c8890b0014314447d800a2652232c0050b7d114e002860688a300146b2444f800a52c2225c0052ff511260028e16888f0014b774439800a5eea21bc0050ce90ffe002909087cb0014bc743db800a5efa177c00524790b360029546850f00143404109800a042212ac0052635088600282cc83cb00140f2421d800a4b1a10bc00523f1084600289488407001437f40ff800a03fa0eac0050f3105fe002822082df08e4a7b81a482332f2c69384db1a4501ce4b9871a80b7001412587590ebe18b49638588801f0d9417085ae801b506c1e84005800a003408c84111f8a05fc7b14005801a10440028fbf088601cc0b784b7000a3efc02d8f23001e3a3c788405b80b601cc0b784b704223f14af9886711d6080c10b8f6f0dde075210bc05b2be621ac40c82591f9e016c03995f310ce23ac0b784b7000a3efca99844111dd08467e280051f7e24a40bf8f5e840700147df8f111252579478d95331e0901ce039800d07f63f147ac817f9db6016a0b7c17f02de188c7d5417f89ae00143c185510f2239bc0bf8e630d5e1c6c1928349124e38ea0bfc551001a080c0438d1882df00147df85510a8a153c228844f0422085c4d185030a7e05bc14387a105de05fc9e588b51182211c1ed8c3f18721c9c12a821d0aa21e4418f82d705c252e460843db845608742a885450f22153c26f8e9f0366608c709831f05ae0b84a5c8e2e85df32f426f8bb4850f3aa426f8c4082ff0c942a885450a9e1e849e588b511822174b32817f187e30e460c87270662095677e8c0482ff08ac2a885450a9e137c74f8e4f03660cc4c118e1282df001410e85510a8a1e442a78ea318763a747528cbb0e4e1e740d9822511d238440b7831f064a0cc4726839702fe4f0442986e3119105be11285510a9e3a740d980050a8a0b5c1708e2d073250c4a5c816f2d3d085e0b5805b07b2135c1e3800d08223f1421c85910792218443588670f761fcc450925907ce139421b8f730afa0f9437785ff1e81084626b82870422135c00687830aa21e4410b8c2d1d0208c412a85511d02001434386a91d0e52d43d08727289d085e00687830f22085a143c4d7001a1e0c2a887910a9e39fc10bc6af04a908460028fbf043a08443c8854f29ce5fbc1a7854302620692101c551042e39ba02dc6ed00b6400408cc40f001903ee72e962880b7016c805876d001a0464143816b00fa03ec7fb82031f8a163c37786932fae13a207dc28702d6046402d84d720161db43c1879105de13a4452889f0fe623f434897ed02d603ec26b8005043a1544108854f1d463ab409c84b71e5a06941928347023a265c72c42ef80b6402c00686ef08223f12143c11900b6135c3c185510f220a1c7378c2709ba39e438b85f11a390a1e08c805b09ae402c3b6800d000a3efc3c187910a9e10441fd8fc50e2e3fdc2c786ef16020a1c7568419085e3fea143c3b90d2623ec48088c311460f6c270411980b6135c00687830f22046412ac4110e2d046600684110231085e2a885088233016c805876d0aa23f142c786ef0d2623f43df89b70232085c2838c28842f016c8058fc50dde15445c9800d00da001407c411980b6402c2c786ef08721db43498901254223ec3dd80fb09ae00340028fbf043a08442a7816b027212bc79681a508b615f4192834707f61cac44a8ff7085e092449388c312163fec20c8e5481f7016c26b900b0eda003403680050f0615443c880731f8a1c5c2c786ef0d263a4c73588fd0f7e48144db80f9819e263a02dc0051f7e1bb402d84431e11016e006841100b603ec37680051f7e129c7968fc508720bec7ef86f708f9016e02d800f00e71044006405b8dda016c80080051f7e24a47fe800d0aa2044c03983ff1fee12dc07c870f11be)) (q (ReplayFast.packedGroup 6 0x57c18d42e5800a0b941908bcc85cb001417286ad17990b96110830105ca0c5c18c850715e5001620880048443005496741cba8aa48dcb569518800b0014155835905da072c317863304410c4e93f883a8443008c36b96490112011cb9841cb800a0ddc1c782f9071a0bb417d835910860d64319862f0dae59243db8afd047e02241fa801506d2072cba88bcc83971e24319862f0dae0c4c10e975d0442262c0e5868508e211dc4d1436986b21b5c1d181d50a2a059c36b8506800b00141ac830305f60bb417c8368907744648de917d21d2466c01e883a86d344648de917d21d200f4acd4005864a0bec1b480052b921fd4c214a55ac9a36a21b4c2f905f60d6442183a3064a186452a876907222524b6496550c725964bb696e0800b0be417d835907ea2bf41d187b7155258ac242945b06d23afc2b88379047e001400a8af30dba059c110975095530d6458183f587ea2aa2581c2f9055a0bb417d8ab1007e2c0c5c991210cd6443228ac5151345301689f94d923d52aee2b285b71575176e2c885db079d2ed688c9167216e247c8dd4bad960646548cf90b30b6a5c9a581cb0329b12e4e5588b0305f644847c8911c80b718c402d488b89b6222a4c9c5251325006601180188b9300fc2e44989a9ae26224acc02312b1252e011894a94df1e945374b71845649aa303c73d0c0d188e0ad862286d30adc1b44b1f810a01fc588c0230055087612d821c961f558cbd249c5877627121d5c5490755025e123809690070e6c40147578c7e1d5a586d6e528a91d3e3d2874e961708e495343e58c0a0f92171d6c505c51f9e584911121661f9c9004b09a9b225bc079910c960f085410681f915590ab686a90e1055a424a582d5c92e612c0e9db8ab09603278cb984affa33a536488d4afd80264ada57dd11123420acc8594af9a1aa43bc159909295ef19ac4164af5895e12cc29a848295e75bec4d1493fa34645e4888893f21cd2b3e72d8e590f3a2b3a578c31f2d8a057a567d655183639346e48e591c4238f464f8e5b0d8205341ce8ace95df343c6a0832d17a111fe28f847f0dd92bae19683291819251689693b723b5225e44b894495d334acbbd8d0895cf1a6438d410b821605fa53cca79179528865108bd6959f1ca45674ae59c32107475c4795adea006c3ca44d182ca13420b0c02702c1145628a84b295c71b44c234ae197d236941968d789427284c0ea4adf8a5236b256ec22907592b6609897f095ab4f6c6d24acf83623c3a094c129027600aa566d5e722d92b1e6c78ac71b152b2e09a8125005507060dd81c09593334c5e08327199d08763c6821c958f13646c3494d87762532297c52f2d2522562c78894958b070c28c4ac3a95a317a560c2130152057a55ec7a126592aee86f91532e8a456255ccc2f1862148c61b4ab797a2343c1938cf694f334241938cf4915b29e468746b984aa22b21b6cd0f1a82340463287a92c790d9e1ca836706d910de21b86b893d727ac7244aa592322a9255ad0bf22420ab48b74ab380760f3c430886d055a548488a4ab1a1664444156915e955f31a462c832918b503fe07f8109095d2ab61ca836d85c20db2555d151220929461798a509553515424c41c183820e52553c56d0af21ae2538ca7112e12a8e2cb874d1d092a7e30982a2953b184c0ea4a9b9a865c9468a4a999dfe3f1c1598f48952f33f468a83291a912a5627794cc95275bcc8d045158a2a12ba547c2ab2a222a3a548d119276e466a547cf8728ee3bfa546d15f21660ac48d04a8b807e4352544d0af0566460a543c5992ec52a161168b3295070dec80f4a8186de3afa4f3c6d72739276e4f389da892f010c95b849680cf019c0d14a7f87f2515224bc1ef092d29f61fc84d293db10dc4f64a7b87fe0a0250cca1907291fae3f5981c94f32f1c26d8d0a8fd71fac98b4a7597f25be46f64a73827224ea538c049034d29be3d3879d1d6d1cfe2c18ddc8b3f166c2cf973d229d1cee1b6873b0e7d0ffe2e383fe94db0b841ca45ff8c4217fa533ceb10a52148c65f4a638f1e1e0438d4a5f8b8a5ef252dc4530c6d2966a8a84b0892f010c0f4849694af1ed42a24a558c6218b436b496b803625aa528c36d0729293627584b294970d1414443678f0e0d9c18f4a45857a0434a54820d059e48a42e5864d0b0e5a32520c09f28c528fe27997f6946f161c2bd4a2f80c24ee2514c6d3066e15021edc7b107b528861938cfc94330bb41b64a13a7d21b642c440d98a460362508c2ff2dd123f647e8e6094172cc45bd8b892cfe2e3a504cb7b171a0ca45b949459bfe251472c4a05888212ca500c0c1009d27f65c38523171d27e61188b1a93eb59dc70141698d0a0424236816893db10e425849eb996e3a4cb3f8e9a8e7f1cfc2c449e989ee1c72472c8e520ba05e484549e7a12a41340bc90548fa3163c3e849e592fe598a4efc53d0899276e84a905293ab07c411f49d1847207e24e7ce4718660c9c70549cd9d263a6c2948cb68db72c745c684df17111b5e36d86d70b111276a9e849c939725fc4e4c1c30a39270e15e810d0c9e193434d857a937b110c25949b78c6208424cbc6df03a92656c1982d0801f003c180496b804205a23e8c66b24a903ae07587d092af103cb644953822223c21b4c369014a3afa4a4c75d0ec607524a2c32b183524f605180de925f) (q (ReplayFast.packedGroup 6 0x2e1660c871d0d0e1abc35481191a521b4438f87b5170a34b45c98d08970b34a45e88d431a1e08bc5c297349833100c18b4c118232346435787f508ae02c46304b45968a2d1a1e5c3cb181b21ac005955c968b2d2458a823109b62d0c5a086d10d5e1fd41e98a490e36593c5948b4d0f6a2d14294862127862cf24adc14112b530261e98415162a0f648188bc8980f0f4c20a8b4b07b240c468f497db06a35122d6c6d112fa04642d689729767125491b4bad8ee257a25c9d1ff170b215447f97b48b5b18b42d64b078c42196a581c6412e512c06b9a83ad1c363ad2576c0f301ea475a55cc7e5250907ae55c84db03d52aee2bf8aba955747c4a6c914495132e1458e84dd171929b67208e4909ba305a522cc7d036235b251bcd77124e362a50cc1c1143108462d085e5042128be320863f191124fe74a927d1d0d235e3d5879f1d290a86150920083e3306426c8c1e83d75764743417f83e207ac0bf47eb93465cc224bc93f0442536454540898386147a002c4110009018e555915680bf15dc2d087eb0ec618da002c40f080a235c51780050086125c044806300be5e9415597311ece0462517c2f9000a110c24b840511ae0014021808900c6017cbd282ab138e288635784b2892f103c24b4a119a124f6c69349b78d5e1fd224bc00511ae26dc4218496938f0464b9849b7800a010c044805f00c6235cbd289b71f6654dc08c48d7880a235a085d4d921cd041e083810a91af235c1c088d7073e26da46bc8d7138e248c5769186938f235c0028043011201841d18321081e26dc1558966936f125c00248d791ae0aac207800500860224031835928aa259e5e6973091af00141ac83a3092d210e3c987850e3d1f9e2d384530eb218da38cd15322f2271c8cc436586ca42b238bc59129f200ecae242e985d20c8a2c2c843007e00ec84945578b0a164cad642178eb6085a297c3a30da6114a110d27f04410a8602082a088ef1ec438c4471ab260a8412843b1944234520afc29b02bd0cc602087e6800b103c2028004801b2f4c2388d10800b10440068331000a0ec43da871d0e3e1abc368811907e90ec61d8800507e90ec61988005001a42942ab86f707020e146708d411a8a35245a593a3070631a2198c3fb0822003400290a507ea0cc47b383f5214a0464a2a8a7886630fec491945517990c4e5368300854300e401e9096844324fca6c83cf22425554886400d800a003437082fb080a49fc17682f9044224fca6c90a1223e448488695550799088693f8af90fde2bec1e8886711d653ac544910c842f1e1c3be871681f30f4cbc24047887646da006c405081e0bec023836f001a0e0457e82a116120014856833129c65cc420885570dde03e2023c359001a0bb4207852f0625003657e822106620ec41c0836f145e022401680470822103c00283f50aae0be417682fb00da003423b945b042e03e21fad4992e6103e617c82fb24fe0bb446b400d857a42b45818bb5001a29541fa84770a42361407c8da48aaf5394ba9422185da0d641fd8221008e103ca2a831385f20bb417d835906062f34189422184422bf404489790f1e5922287c5790aad03ee5e48cf3064e341a006d753001a42cc8af808f01f50da6a7586930cd245ea006d4d92142448488390d500760034a974005881e0012139d72b1421001621e80050a1e1a74011827312ce26dc00283692296143c357869d004609cc1559731146e262c2b994e3301e046251bc27305560da4002914b04422bf44bc802d008a110417a83f4936f001428786af0d3a008c13982ab2e62262c1f481188a1f0014287836988220da4139483b8cc623ba1b4c43d05560bb417c883b06d1259e2f2898a91df23bc85091212ed64442477d4d92166259c8d146cf996632bc26d8bb284e710441394485951e2522139c43d000a1b8420783fb090a452c38e92ad30761aa4b15979716061104580806125ca09cc9658a45160e48a2242c00507f6103c21e8023090a1aa43d8974f0af623bc3c986cf1726182c4db448584422bf4011800506920cdc19283fb081e10f4bcb92cb1726182ca8884851d7e161c51b898905aa011410c895706f25e9408c83c497271b845818b01975a4284882941522212aee2b8863691df0cdc03088ef042e4b2cba7856d2f29235e5808abb0bbe235c43483c921665c9c8884b01a23a467c8e3961b23012ace8f494d922791a165598c548a2b213cb96918f0dde464a002c005070200143428515081e10f429d8b008d0b2bf43424b09a24245bc85f97c723452ace66e8ce31196334228ac0050a2a0e141e9981d15fa1104207843107f61a145798b0316021bdc6708bad1a82352455890a1220e446c2c0852315652c0e85d911d22d65d4a579c0f11455255e22089569553319c6a38d3f1196340a540c95105a920ee41d8843a16600dc873483ba9b21f9a1b4d75308820da228ac00515fa1a1428a47e780764282342c38115011456220843d081e0bec17c8b012d9214ea23bc6ef23463b6c8904471865a35121fac3692ea503ee85990e7222200dc07d436986d253642c990b321ce46740eb87e686d3428486a91112236075c58443198b924432002c40f082200120afc26d0b11001621e80050632057c8dc919b1db6446218cc923062f461c172d3b7221d057e57e8023000a0b9402292e505e6) (ReplayFast.packedGroup 6 0x69c02f92a5014e0d5401181e503ea08e409781a9086225b20fac02303ca0bfc53b8a63042218b452841e58b42182cb1589730f621c6c3f382cd0d31029e222807981f6007c1aa80a70baa01e48568cdd19be2cdc66a8cd30f5608d431f971b0cbd01e607d802300f208e405d8a7080f303ec00f83550156029c2ea858b00f241ac1ef888f087e0566549803507f21f2ca619828814f100c07d8159047209340d3812f12e2029c23381e503ea11320acc01f0bd603ec0d3846703ca007c11185d506aa162c12685e502b2029c95d92d92bea10ac9348b41085e52fcaa797a91a52335c62f93a31a5905662ea84030b1605642268521027212120acc15913be335a2c5cd3f18ca343c286c8111a3912165a08d2926ba317a111c01f01f60fe441e415999ba334c59b8c552f82338a02fc20f043606a200fc0fb034e056400f9297262e4bcc2e1938502621684b60981d0baa11142428cdd19c2334c6678cd92ede143200fc05f01f6069c2ea801f044642b453f8cdd19c2336466f8b3709b260545da42238baa02ac53f867719ba01e666f8b3708ae335200fc15900be03ec0d385d508ce20b447280ab02ba49cc52f8223041e08e42f980d70b16169416982cf00f233846698ccf19be3334194801e80f305ac83583df152633e4bb880790f5604e4672939b1a11239633b8cdd19c2334c6678cd9065213648c5467794e6223a02fc6772a22017a33bc0fb034e119c0f2882d14fe100c33b8cdd19c2336426c83f4905b056407d81a7105a4bcc2f985a30b4a23946708cd3199e0ca451548e5a9321e2c3f786f31ef520b60ac80fb034e175433b8cdd19c2334c6678cd9166e08cc28641e5849a012404f95130cfe079233bca732931056607d81a702d608f4931927503520ecc0ac87b30cee143c09c893b2fe6455488c91bd20e6015ca65450d86522072233c20d265d03ee07d8ac9170a2c1c07d8b4501f6338407d8bc108ce58ec66f8b3719ba2c1cbd688b5110a1434a2a8cd90d8222dc3fe884706de334411887ab0a8e275c5648383070a31543428ce30a525d349a78551278e537c344863d0c8220b2286c3d920623352233c0fb19ba337c5838b372f5a22d444288b912122f0483d806f159247842ec85d71fd208c43d585472256094c40787bb111a23941f791df07ce569c0a694850952222c06793550f9219a4286846691cb2394583cac901f62c1c5c2c71d0d5e335a323c64716e12d168b9918a967f5d9482f4ac988062b2407d97308783462c1e090e895932b2407d963295932c1c07d86d114920fe4bd294551132082ca548cdd19c6335c6698ac908d6336c58ac523124d2c1e07d977c9603123c22640fb960210f407d8b01087e5262580c0fb15212adec378c5c93e32d2458a8b47167e25f6b44986e92f72f545e88b15174e2f24b4b80b130fd239689593b723b11cbe29f813f09651bfe9db905e8d2f30cc3108c368d2305f40bc905882c7058c13845ffa0ee417c15990508b8b18b42c445ad8b4617ca252c62118a5124e08382ea87e714f435a84b28397219c377872a838b089c590417b8d2e158434840fb81f614ec0bd81cb17aa124c07d81cb02f607144be87ab0a762f5c3108c09110a23b4bd88bc8839705ec0e280fb12fa137c0e5853b179a1ad43d583d3180e1fd4b27888518d2430c69d41cb838a137c0bd80fb12fa1eac29d8d490c42301c44288ed2f62347a0bdc0fb038a14ec5e6817b17aa0fcc37981cb0d6a0f4c29e87f52c9e2e9c5e7852523e64edc8a441cb97aa1bcc4be853b179a60745eb862123922f5cc0885770b4617cc4bd81cb0b8a1334a44892308b62f3c1c185ff174d0fce0bd80fb038a14ec5e684a50d6a0f4c29e87f52c9e2e9c1f98bce894b03ec0bd81c512fa14ecc0e8bd70c420f4c8ee93b7225d05ee07d81c512fa14ec5e684df02f605f40bc84a50d6a0f4c29e87f52c9e31a469d852520ce4edc84144a5b03a3524310905d027e31a42949069211a4edc252908682f7071426f80fb12fa14ec5e6817b0d6a0f4c29e87f52c9e31a469d83f38a4a25120bdd8110aee60746a4862102f507160e280fb1a8214ec1f984938d6a14521f9c1c51a7e03ec6a087a50a76350c31083d3082a2d1c1ec8d1d07635ec49379030838b2f4407d853b179a07141d8838515dd0ec607d8bd10a762f340e286b51a7e0f4c3fa853d2c9e3194b648d37044a044c0d983b106f60e146808d0f0e622c04a3a885b05625c821d8c1c50d6a1fd463282250aee34fc6a087a513e212d40bd93170b8e17145a380b1088a4f448549681219107162bb8d3f13e23504c0e8d430c4205ec379832b02fa239467b8bb3211d05ee83e817721ee44bc9db91dd0b4a0fcc249872e81f72e1407d871d0d5e0464368871f0f6a1abc3568a7881f72e140bd80fb1a522f4c35784db14ee298c37f8d310da229240ea8d470f6a4e9c6889853284249041d78d031c6634e416b88530372492a07dc5eb01f616b452440fb8baa05ec5c283f9168a03ec5eb93a3156d03ee26d817d18221b44a2a80fb1a5a0ec435781c481f708d49d18b0711ee1f949428c5d263a03ea55bcba7136e2f2a0bdcb8502f61c7435781190da21c7c3da86ad156d05ee2ea8b8517a205f40bd8d3f1a3a2d1499c8b931a1e0e146a14b939a7e347494292bf160d267e310879f133d)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x864620400d801a2bbcc3797251a0d0066bcb8abb0031312e21e8a2a92df43c48c280f321e225bc8d14211842214a42928eb297ab2f5468f8d4512fa35022c5c58b063d12ee2c784ba988f2f7c9ed8be89873345c62f8b411a5234ac067863f0f4a4cea4b8c971216530be378934a98575ca4111c2310445306619f9798981f098c1904bfb91e22fde4a8922892d3162c4b4468d81061a325d9c77f17652cbe11a8b2e979f326465b832919392e46054895a96e7103c206828a961b5c4c2664b0987d213324e2c05913892b9661d8b97186d29d653a90b6959f319463484d918c129d60bb905093d719a4335917a936b46f487491192b3645f24b3d21b2175254e21e8220923309944ae4105820a1e0a110c0290822088241dcc39123244dc2c791328e7f266465542218052103c11046598b22560a110c2fb05f2111415582b705da088228fc34d179d11e686a93b721cd070e0e1851e88eb5b8c75384d08873467c87691c730724602110d7310b0a2c2411086ef2ea50b56b2c89eb2dc1042e08590d4859f12ac50584828053111401440dd94ea037421c8bfa81bb29d4b7c8de680530e04014840d01ba1b84014870f0c5e008c155883b1341037617d802901ba110416785d5064a591462342d185aa18a49c342cf81ba00a42bb85a1252e0aac1ac8b0d12cd037617d80290be20adc014827b0b420aac192834b071a0be417680dd0baa0aac30c8a052caa5cc4b2c96e10e7e196206ec04f05a20b3c4a58953136a036c06e847508f21faa505cc0f096527ae489976c80530e0401449b591e20b3a471c4eb284108461088eb88997132c256489f89ae14ec5e684150956132e265846c8fbf35246a0852918d11f765618afe8df72dccb3b8b88896308b45dc443989b2137c5fb43a58f4e1bea191d4d9233d0ba686e94d921f509b601a803f20ad00a615b802884cf262c2c3883a82c3227c2e84029888a00a2091cae5189900a61c7838d02c200a422082f9009e135c30c83252ca6282c1fb88d714220d2c142834d066613fc12d89eb105e048c5fa8ddd2cee36c2091c0230c32099c132898b0c6610c49f289cb02462572135d4d92329022e89094d9234500a617d808b0c5e18cc1c7816109ee13e417c904f06ee0bb41c6802305560884014828506b21b5c218832280530c9412d84f92caa13ac27b84d70c3211042588aff2fa2116c1358acf189600a442b889b098a2e4475086f91cdd09ae47193db0a5230ac2548e50811718cc1c6816109f20e3c27b82f9009e0bb426b808b050a0ba41ac408ba4fe0e9431996550f6e413c0278023055618641928441086212c457f826b04ce09944ec898b139610e431c84751832022c5cb80b70fbe1f74435881707920944888426b874a18ccb2a87b700461864192835904da09ac4c589cb087218e460c8b971369276685094d921651f6e3ed950a88db4b74236898a92a70b3c10a821912a5048e31c812285d327641744161871a05821e2c72104ed048e61b8aab078a39140918e90985730ac5938c210df231421e2d65d07892aae7328b871c861be474543c5982e61846174161997e18d40b0834d1955058665d8cbf0c6a0c940b082850a760f120b0ccbb197e0be431a8cf105f60ccc650826704ca008c4c5862f0c66013c1558619086211044e5841521961b540b0895d0c7232c45558ab323865b84b2c86ef2f422e32678ccbf0c6a32aa65fc2f905f6281265dc34b197618d41c68caa99770bec2209644996330dcbbf8485172e5e8465a4cab9a5a349c5a08d092f82317a651c8f124513286a968414992f53648ce42e992960b3c10c82e911e12e5e29485271d56394c73986f9172d238e9ed8ca1145e5ca2191c8e30645322653787a10f563aea625cc4d18962fe4624879d105e2c82631cb970a4e2cca623cd091a2e2d04ae98d28988b2decb998b8a988302a40b24c3f8dde5d6a166c2cd262d1cfe320873e987732d464e8b310df2329261cc9190b3a164c8fb4c379c963a6473686f9171d306660c8e5b2e52397a60cd3db1831301e603973495872b0c6934c098efe3022616d237134530960df851898335db475b4c1180225f4a604c7870f1e284a603d3490cb52f3e1a78004976b450ca6c91ee97671e1c3c7879314251d5e4e68e491d263a5c3ab8e6a975f0cd400249319d0e24c474a4ba7996602c45c4451f92fe147a18ec23506392e4e7228e0906523a4a5c2d47f28fa16225a2cd791b4a0ca46b048139abe363c1948d768ad319fc96240a3814615a2282c50510252cee00a9634960f17e49b94acd818202ec33f418983122b26223942c95830cac6fb4a9d9c1a0c9c7244a7386560cb46fe4a7197520c9c6374a5f8f462b32528ccdd27b6334a4fec6150899238e10c977915811a3e34788e293771e8447e49b397d22fb45d4921317cd25c69db90a091cb2d1c5948b4d11962cea41fcb3d27b62d1a41ecb3d168e61345a6482daa262a7480f481181621ac641f8c97175e0cac651467790da26ea2c5c2191581158e5aa8b63065a2c5a242c9fd171110aeb1f8be28783334cb928cdc844708d41158b128423149c75641f58a5226ca0f2c5970ac64a4a097c69f0d62162207dd2af0d220f0203cc139034d007e07d8079034e007c053c2ff0e3901e607d81a7003e04e417f85151a55007e03c801f01f6) (ReplayFast.packedGroup 6 0x439c9189178848b4edc133912082334edc88d409987724edc82f911d21aa444c88a9117220e00d4ac7805901ea091c9a340298052147c17c802902321c3c382871301320e84122802312ea1d142f285a10dc2186419283b107ca07542c484450c72198c2c28391187623bc62280b121664a6485f43a185f200a408c870f0e2a2812122c349005102662d086e1001a269455d8a5b2c56182429783a10f1a3e7412283b71f963b447c38fa70b36015cb5780350132218443387b911d603b417594eb1f25046601481190d52003401481190e061c2c236c5a72b32296a08cc029069e04621d8cf9d1f964d2c790411980520ec4236974f0da20cdc1a48005082a482c2bd800d090a0decc1984450232278c1e04485876200a43b48484876300a40028619088211b420a83d9090a34a468b8b4111ae0ec2242c2f90b7d11b601484f709ae0d241ffc32514210cee9db897f224104d60ca800480d72d745af852316c900a61ff8765005204d41ff84412c8a003430c839100d500a61ff8029026a008c002835907460cec2d387590ebe1a8416684150916171219dc02906b20c0c00283ff026a0c9430c82f90ed20bb42598445209e0cea1ffc2fb026a00a4222844107fe008c236819b032a01f404189570e7d11b60148441026a11141ff846d2c8a04c4655446d826a00a4220844507fe5b245858caa87ff0bec1ac8303000a0c9430c82ed05f2413cb64833b85aa26d2014c2fb068e003417c8385026a186422084b30a7600a218cc5a72ae25e5c55d988114b504d62228134852b35dc9ed8d8a8443445476091b0826b135c192813504420a5400684d70c320e44b2a8ab712fa27c415cc0b112e108861c28135826a088426b8325052b13e45084221826a00342208431081e135c192861905f60d6418182f905da413c11081cd12de099c87391792b364442133d3b706324352110c3952caa198455b883d15360f045cb833a826b003426b861900530dbc1a383830d0a23940148bd480d730e466b402992f608b4554400d8c6a10f4035800d0be2008c319862f044200a495684310516021403f84411392186401189730e3e1ed4155838d1ece132a054cc01182901ae13382ff056e0034014826712a611b41c0843d05720aac30c8023071a18cc2188441052a021c9528467024a04d44b6828b015201ac37684ca852b1104319862f04ce0bcc1c682b7001a00a44a9980b08da0e0412d878d087a0ae41558619004608fc2c389a32cb25b849208c0908ea141c022821304320a2c53e85e907fe279415e92290c725e8458c84850529161e014843d154115ce3788c0488db099c0a08139071a0e0400689533016096c21e802905720adc1558619004618bc319843108821b5c2558cbf1542127461e8a2b15fe225c35885290a121be44fa4267855618640118381071a10f413385a708da2a9c220951908621fa4265cae515fd11b613386a3001a00a44a9980d087a602c1c6838105720aac0118441131609a457f810b13b228ac0eb86b084cf099c4a98301001a00a4c06980b087a0e341bb838105720adc1558619004618bc3198431088233cc2368a7d07f219f426687ea88db30dcb2a980b00460a2c390808507f62b1464c8aab15ca268c9e1896884cf10f45028029801a103c5b984010051048e9ed8122801b18d4006841104cd0b4e298944084cf003416985e508060ae437082ab004618bc13342d3801a100c16989530882143c2bb82ab07020ddc1c695990f6e0b34b988a2b15fe1d0c3ef86f301165fcc17f84ad08d6069c5e642d3881a003631a895308da003400284fd010601f415c82b700460fec31784312296210c38e85870ae625b417a95ed0b160834169446d871a0e04655800d000a0adc15c8083004610c44b684410c6618bc1c68381081e10144a982ab0272591425682f508da279cb988a2b15fe2b3cbb88529152d003631a8953001a132c0d38139071a0e0465544cb871a003415584f9080211043ee400d871a227c4a982ab0046312c0068f670d3a10f44c5841507d2271a006cc4b113e0bfc0118441087a1054006853b09962f3244fc95318961c74011800d088210f444f4c4b8702312c4a9838f1ece32aa625c4d7001b0e0430c9655001a254c1558c4a95df01f44d3469995de5e92225c69912e6112a13bc21d04ed162e369858a8223044410481a493eb39844fa8c2099e7545413496b899e32ee4a458bbc8df72e3437d8b1c852b45c48ed82952199070e0e18542927b0b2449e4c9995de133a5d7c7d3001601da584d0d129b2429a552c5f10e391f3e64c87ce82ab1e7c0aa49b789ee26da540c02315012a6636c8b08951f2a3c54c424f86662eba081c24f020505a610c8168836f0ef40db46c98f421b2225bc63f096d25fe3438aa488ff25fc23f4287849e0a1a587c4f1161d265e55d97950f6e265a31dc63b0c7a230a665cd3b0a4a3502660cda71b36149c63e4cbf95de11b265dc445015132c6379821094fb168410f45078a0e29f414542d5acb25b8416a863f1943308c73396371cd525a671c8e4730de3912108c211198a332c2918cc08daf1b5c4b44c99865a37ea497c92f1b992aa655b80b1155229bc64c8d1d02aa350a64cc0b127464fcc6904b57b0de2d5a620c2230ab52ade6328ab718cd25f666f8bc119ba25f466a4aef8426)) (q (ReplayFast.packedGroup 6 0x28f21b0c5a901320d82237d45504890d861c185a90b4e168430c871d0a2a1cbc23743418516007a151c2a32159053e09c8a2081cf40c41ec83d3096d00a662a802917525b2c63b4029805231540738c8106c20d0436984a9284a053a254cc5501ce32041b0834109ae2a943578c7686c3039c6408c7d06c205ac4d68c6f0a8a31cc538892727b6148463d84d709b612a22a2cc5501ce32042f88c7d18fe0d8464187a10462151c3da83530a8a31e426d86cb2ce222d41b78c71292e31d20a7cc7d046231fc5959671117623cc3f188b524f22304073836119061e844d789ab18da19040a7981481cf31f463f8c552c8e230442e847318e60d1407392e918dd039e63e8c5518fe2cacb2388c110ba11cc63988bb0fc622d493c84df04620c0ca1b8c6d0c72190494d8925019a605403895a30fb6039a254cc7718f211ac30383d3153216fa1edc7a109be08c42ad88b9113659d448484a9261a207444585f500e2163cab680f52e050d8662a8c7718fa0f6c26b84df09b6320463c85f106c10f6e1ed838518e50f6e63e83db27b5048633580f302410f6e0b58029135a0cb45388c810c1a0f6a31cd20d18d9183639987350bce28a223ec22f09ba1b04196957c86172a9405bc005003d00a663e802918ea2cac06782350fd202dc0734029990200a45d496ab18a900a663e860d18fe320463b8639135a13dc595830b18f20f4c23e864f0c9a270c34d85d50be2298cb2795cf00521f7223ecc7f190231dc27b8b2b061631e43cb87890f1e26b463696bf0fb24c4c290847d18f6181c2358b0c8fb31eac31c89af135622d445d88c124f21f8c479865f029f053ca70460d98fa31fc26f8b2b2f5a22ec63a87e3016e4fda185c4db0fb102de11a80ab019e02dc26f860d175102de11a87e9250a00bc06787a70a8e18e44d789ab2d2e515c45a809124f2221422c83d900b20c2c5d4963718e602dc3eb92150f72051c3f3832b100653023f3cc550c7231bc4c89437124a31b2185c06d18ee5a5c45d88f30f4e13e431c83d3082a0c2c63f460d8f4e1e243c086390f1e26b426c8c7918ee4aa4a29965708d60f6422c9507110a31ec47683d326be1f9c30693b08fd3033c31c878f0fc21f8c44288bb08b25a5cb2383d909b22ea4a298c788fcf18e44ef86190cba31fa3ecc2310f5618e4bd69729116a22ec44287e311e6197c2c68c751c2a515c81893f700e20244ad087d9016d053e2c682310a8e0e7406689252536090407480570b6e17ec017808f0bbe233c90a87b9012e517c0a788068fbb1e243c0852118f6270463b4769873e0e8c49142978bf60a5a3b1d1312b651d76b8d8934856f0adcb1547438f6219c43168ae68e7f5a3c5f4448ba25a53648ed4451847e11420fac1f518ca350c697846b091507d60fa85290a4a34d42358d3c83eb3184635846b03e91cee20b93548e2b00cca9d40df8806026202ec05d01bd184e21e809882031d340bd958102010a9630982a48cfb19f48fe471395aa35f20fdc2d504ce59049db81fb23291c3e2ca858d238d1c2e2fd91628e0b2b1c6bb86031b151c0e0ab98408dff148451b46fb999631a236bc09108491a0e34192408d3b29ec145459f9c96383c1948e9a8357167c0d54685a2e244b415791e48cfb451415791748ca342348a391fb03f647f231ac2f50e7518ce6c597251aed1826277815d0349181629290468b8b14c4214844c8b7f1a6c255458b8b36580a2c3c7870efa1f9a2c2ca87223e163488e458198f633022bdc6532ccd0ec648983b0890b244c242822d16f914be8d084d1a76e447a265c6c316e9122e29385291a6d071611281c4890b244c1d88c1a87cb1e842ad412399b633742918ce281330bec1f28029013209fc30c8345069a2a4415c82d50dde048c237ce49171a3a5c37c8e6a82470be4091846d888229321f2c40f01310ee62c091110b26467a19dd78922390c66010846f09a10b5688e93b7233d0ae68d193b72241048e014834d024600a404c840f010e268c54841238246026420786b505f21da4259412380520d3404c840f0052021c30c8325068a0b540068abb2f2e00a419986df068a1edc2208099081e11b4091429589b632f2122cbe52e61026604c824500521a843ac875f0b4e008c3168a7d0b120874142424580520d2c1a682f906320bb41998345064a111430c82d5001a135c206883b050a096c122829505721bea18cc02901320be4c1e840d088a1da43ae87630e8a008c142825b043a1e349af862d0862162433189ed06765afc16591a322222ac4873919722be0af4482409985f61104014834d06960d1430c83250132048c16ac2d51521026604c8029001a10c42208619081a13ac41d82f905da0d1418c81cd04890c66ace866115ca0e8204cc0990c0a0034bcb865100462aec4b2844500520be402782ed068a20ec3c48285048a588c13281cd14310266006979700520d34199834b068a02644d184ff1f66265c2d0841525f60a1204cc44101320bec091c2f90965026617c83f7081a0034014834d068a1edc21883330246169c18c84872c5602647ce4123801a00a4220840d09ae0d34bcb833315761b7c30c883b2966116c176834d068a1edc1a58333064a0e8412281cd2b3a49845cb81231cb6398472884a918410ec611a89f8874304648ce42678dfe41c2122c2452222) (q (ReplayFast.packedGroup 6 0x33ec370816b1da209fc1ac420f9e920684790859d007a23d440a848511d63eb4a9995171f25068610781a11f95083e02f881c83433d244218a8f041e06847e08eff0072017c7cb878d04ba30fc7d9425dab321e3412d83a3073e066410dc83d06b1083e3c681a11f82210c77f86e10aad0686201959880bf566419281a11f82083c02f81a11f820c94acc87850f26101c38d405f83423f0419295990f1a0e8c10d870d1f6609742058ed100be05f45e2830505ea3e4a12ec1a11f8217c410dc1a11f820c94acc820f8f1a096c203840b0502017c3b441a183423e4c17a81a11f260bcc79095171f5a3f2c2c786f10e6a240c40c89151e91068610782ff0341083e10d878c83431e341828f21041e068210dc2611f950686790878d0baa0c940d0420f8baa0c94acc821b0f0a083c1d18793081253cc7d981a50dee05e460541a184b6086c10783a305123b440d0956e805701ec040802a82c7171c0b142498f5a2b720b9c17302da4b9a049c5950cd600c42c583d12e8a1d2c3a3886110d6218c3f98092811b00fc1db866b01e622a41e695df26121d2c3a3886110ce08940e7883511d65814b0a94eb02964f1c361884b109a2124420820711b60c4404685f704b9034e01f858a81271724c1c8225106a58540d896050cd603cc124803f076e33ec06983630bf6230c04989050b6223a2049c05301261ee2069c6c30736052c0798249007e0edc425884d10922104484820711b62e64b3480d30b62194c2fb82c10c951a3e0bb80310ad9189e2c786550dd61a3c31341018b2a0402482d823121e59a2321cc331846305c3218c3091cb08a4abc458b8b165542454c5950d2a4c041e648938c820b1a12fd06f230e462412f918e8f2b0d3438e4579807a1e44a7d8baf102d15b6079866b2bc5121640a88eb102e00f433488930e69078e2cc81e28313210c0c44319802a0c62152c2a527210ec6165879484df0ec424241c584560712032c0651279092e13a8579049615b45fb826e87bb08dc5974169843605a20dbc3dd036d1b262a386c888eb5f8423a46ab80462fea126c8431591057e126815e8a23144435584c491471a9cbd4489f8a524f2c2fa970f116e186414687fd14360aea41dc5d505151dee20b937a8d0b0e6c3ce86c30ef5087e2f7821e8cfb18c44a08a128cef00a46c885291b15194611c8998805b00b4062904e8c9f169c006863683c7024412c81e30bf20acc24e852726e512c6aa692252a49127e37b817d258112260be871488a304ccc0643ed8e4e148c55e4287842a08340fc4221a4820a1c19041e187da02ec0f084a1093e103441d84eb10860fb404e809b1256027c00d843309ee103c24d848909ae111411f8451088e5c04110917314a108863cc906b15265c5c1e48ec1044221848838677222d078627580490866126c011848907da006c56297dd07ee1034421809d013624ac04f84f7081e135c05581130176111417c838506de227c25888a30d0a19f40f08cc31d6e3ad475581c514de1bc445441e18446322462088b70ffa07846648cc71c661bc4a2844b18962088cb388c89116e22ec47f87e30c9e5984310947930de329a327c64f0c7e4fdc5d28b9516f22cd45cd86c11cad193e73a8cad242639f2258c4b11742313473d8e351d4a3abc11680cf073206e432744b18c4212c46318650896323940aa822709612396654899f1ce5227e01489b3113e08946d38da51b362d7c6c98d811b4635b45228a6f0e4e033c0a686c10c7e0e6497348a394ce5e2a44fcc892cc252946d0488ba57a007a43fc0bb005521969fe8ca090bf09fc0024843887e3e7417f8f4912c63f2a41ec4090509207617e8f968e5b446c85c82b323810b6e39682db2839200e1a787e882ff1634960407d8472008c041807d031605fc4cc47e9871a1fa427e82a9047206940d38405077207340b587db29ee110429f8cd715f226a457d47e989fa104456c47e7971250045bd469b80461a6a3efc3d5009d1f76bfa87db80462b323ecc1772a191e5e27584148f130e6c1cb8d5c8aaf00e42ab47838c7e21fa3abc96b01451cd63348692899b302426646cb841a08640d2469b8266253cbfa41938b3a00cc12b418983260622327c14d101119362c980590e290f2e01883cb10bd18e64518afc8c1b103400f45f58e524e022dfd5f5089915d6c128910821f135c08789a28ae34d6494d454580ae1c5225bc865079d12a646f876a893b00e4a8d962686c300e40199050852b601cbd3401d8b52026400e40eb808a069200ec63109520d8422084b701d618642d385a90b421c7414a801f0b5216842b680052d22521c1b78781003a265214ac01f000a59143ab40eb8b4203ac043834081d712dc21884410952169c2d08361088a16a42ba857101d61c745488be5093a25c484d8d9f01620a52075c71d181e15141a083fb00fe02141b780eb00420bac18096e3095611ac10883a08a8b0e543308211128a1ac458c81fd19364d7444b40eba8aa03ac3c144b78b4e168428a44a98b4e168438e83610b5215b430c863106820fec254825b27060f1404394550a2a12dc6f88ebb17463ad46d48cc7019a0c7225bc545096e12746158b9e896f1514a2684b70489151631f86411ba912de25b8eb9287e331225bcc8904465ca441780dc89531c7414185151a3e2d2c6a08d450fbe) (ReplayFast.packedGroup 6 0xec3bc852b1e323f3421d842d1e2a5f24786452b887e072a25bd7cd1ff1072e3c9852b039600d425b8fcd0b360f3c4358819032512de3bc8fcd1eca12dc7b5452b8f2600ec3bc852b1f99072e3c9803b0ef23f340e5852b9e0e401c80197c908663fe20e5c8010f261de40e590451eca01043e7881c8397072c2958f61081e3b2a295c7791f9a010425b8ef3081e40f20e5c7791f9a14ac7798f6b0082072c20890488a573f342cd852a90033f342cd879300761de478c8f150a572004295481d8866409a25bc59b096e14aa408c035007e3b123e7d60f2f991e4e01d84431e011e3627793448e5715342a3878d2fa1138631080b1173900ee01d84e108023e7a270c03b0ef23f34270903d200e0fbc201901b0e564122270c03b0a9a152c270877b1f3e100c20290191de201641f1887110fa56a421690288ef70fbc1fc900489c300ec270876987de3e7a270cfcd00763ed4377854d0a96151c3b48ff509c2227443695a9085a40323b4cfb50e571bbc2a585472a461cac43940b385663cc201dc7690f263f3401d877901661dec80d40b38b3602cc01d929310c2219c3dd88b12a464034217852b20291da63c9803b0ef21da4206840f20324124778929324a206d23b4c3c70a9a15242a38e730ed25f423c9cfcd0b3602cc01d877907f20fdcaa8879310ce412481488b10a5610bc82147939f9a166c059803b0ef255440e58867207a408c458852b085e40da3bcc00d0c321de42a68549040a1dbc2a38431088239cc73b97d11706360499d8ca9184a1e362358e668397152c2a381ca8a5b15242a38ee70a5a3bba3c2c59b2aa24a64431856511a11deeaa892512a45072e0e595508ed3593c73341b58a9a152c0da470d8e9a257a2c1c40321491556008801b15dd0ea648896d3206106a610d922e810308ccbcd407b8046020403d845082e305c467285f1035105c63b48dc71bbe1eb40b8858317ea0c9c6d88b6b045a06a45148de30aaa353c3fc862107522154bb98687175915566ee81a90b062fd40b887691b8e0c9c6d88a291bc6377c1bb8db90e521eb45b587f910aa23fc1d486870ea614a41c68c8a875306a40b887691b8e0c9438e84d72e4a37720b8cddd02e2371c5b5858317ea08b438684d70ef6155445b87fd19ca0ea464583811a9e02c4b3d836f1b711dee0d487851916288c672470d9bba05c46e3870d0ef6322c6e88ddf0f0a18fc5b580cf1bba151c0b88dc70b062fd411681a90dc2293c52985591e2e263c9a09507116a22ec46085d50b6a1634038806f110a1f8c19e85df26aa4fdc6d888cf01225044c1147858a520e146f1477b82e2371c98e81a88e1b1eac6ef43a9944606a20e9c45b2e2905c62c18bf51bba05c43c28dd882e3160c5fa8b6b1bba08b41d4885b11121f9445e885303521b442788921280237442908547072e2dac2c18bf5045a06a406793f7250a05c467287c90be21c341a681d31bc64ab464585231bbe376c3bd93548f0b136c9ed45e78bce4ab2075c15d0472114407592728b0706a44c68ce4835337846ef87a50ed2371c3c28d4f0b060c94196832917ea33946d8808702b63774b92879309ae06a22c1cddf0f1a2dac3b485831b8d1e366ef87691b8e1e146a78ddd1bc22dac49684d91bb21e94672878d0f272dac11c8c8b1336033c6e8478d810e0d2cb754785871a1e122c1cddd0b0624b23c2cc8b0ed2371c5b58ddd2f820e3c6f145578a52155a3b4cddd1bbe2dac1c283811bc6353c9d1838319151d5e6af832717c51d4631093408493224c93d82488e8f317c6938d09074634b239ad5c928a62b1a399c59926e11c6e64d8811163108a60148229044e2d52386c34d0a811baea7680332ab119f668b8d291a124ff45a04161850a0584145405f80be19f231cc05f0c71124e02f84928d73017c3ab407d80be01f2051c05f0145133602f84cc8d3b017c34e42cd80be0b3207fc05f01fd041e02f81068d67017c52d458780be161a350c05f129110de02f84368c97017c35c446580be1192229c05f08a5113e02f844e8893017c224444780be111a177c05f05dd042602f810884ab017c12a420380be080a0eac05f03a918160d986048c6b518423588ae8bef1014200801e8b9314a411593cb24ee4d3a2d8c059078516a6a8189fc80b7017c02d431386aa0c4a1a1c4fd034d0c4e97b82f30da60bd41a184fd0fd25fbc18945938b5202641454557916e1ff445a884706b24d3a242c6a10d661622228c05f04722242203c4f908a10ede48c8988874714a4493439f89da1b44a304359a7124f1a182d3290ea10b3e45186a70e6e1ccc16742c185da4432130c6350729097612e8a7318060ca460b425d953a30d210dc5990b264712107c0cd0481068648a881511d61bc43a6817a81eb501c99140a98f9e02a4614405f80be3e5c07a82fb1f9503d67a481a11e4200f42ce825d1f8223d440a88eb01ea3eb4a8b8f930cd61a4c3c68f49041e3ecc2ce805f1f2e086c0b5819f12ee3b4210dc6e1041e3eccacc878d04ba017c7cb825b07460e7c10d40f58f1a3d2412e8fc103423c8401e88f5102a23ac1078fb30b3a017c7cb959904b60e8c1cf80f50e6a53ec370816b043509761078fb3080e5662107cf4903423c842ce805f1f2e0e8c1cf820f1f821e4440b8815090a4a844758fad2a2e3e4c07994eb29f6)))) (q (q (ReplayFast.packedGroup 6 0x1a2446148719ac24f6c6ae486f8f521e946bd421d843a1b7a426c1390c111dce37b966e8b3b05dc3b941938b3a1bcca77819290971bc4b37479d8de21e1235ec3dd0972327a0d1c13103451a2635e87250d121e74232890686bb043491443219d22597c74b8e47065a30cc0ad8d29064a2e2c11987a910963a0cb4a86dd181e0c84714817104b609f40668b7f196a06c4bce835d10a61dc425b484b9d2e1364b928e468dfb1ea437e9585126d09b6020826c807f00fc01e9062826708e40998a949093057427793d4908713f4552483da9ee4b123d1c7a90f463aea3c8d3d90f210256029809510e920ce04392a49003168414547cf90021f3a001c13100050d8e0d88207109a0d8a40ec39b072e0e646fb400f801e0e52408d4fb102e002c419480982625fd2403cd8517c20cb46ba4269864209a41104805846608b45ef480197fe0cb456047cf9bf2388a1f2c7af13750c161f287a106091f26207828a8f8724bc5f88dae894f5014253479389b25eb23bdc209142d1de611a986e8eef08f40ad92888ee7163c2bc476f8dde00f43c893df102a1594475951c8ed30f4cab8475f97c202c45d8475b8f021e3cb66472b9b465c946bd4707913219e4b3e468599c233745e084df14a114162cc87910e9a141220fc41f293100ee5b18b5100762d7a336c177254516468e482af22dd15ee40a85670f85157e2218af88abb00ccba1454db0620f322a5cca30d3915260f0854796765aea23fc47f2b8d107e155841f285e223a296c4d7185901ee03d8b7e8a574844bd644a1894213fa086c2bd021a254228ccacd03490b363ac875f059909de219861680b7016c141406185060a2c030827683e35a140f884db09be393a000c0010d0905ce000817281270004049408d8002023228bc0010af5138e00092e689c30004c1144cf8002537a266c001101112de0009428894f000440242078002081a24ac0010f911246000880688d30004466446580022322231c7610eb60752214d35527fa108620b80ab137d107e0f9949887d70fac545911087d7010401e90e687c7100c202828a8207040c57841a3a9ee08e40d181f9042a01ea1f0c2ef0009019e336806685fb008c43f41fb877207ea102c01f0be20d020ffc44d257642b20dac353051502ce3038bb280772c5c26f803b016622e40da838516c906d65b880fd870600a2059c03b0d860cac0a587a709be1fdc4208909291a0c44b34806d04b617545258b36807758dc5aa4003959a5fd2000c0fd000202cc001803b0002000c80c81b51d823d5a001c769036a000c1fb903b1d823d820dac0031f6a000420783f71dc503f61fc81b4800706d41fc80031f8500262be85cc8007002400180fd02ee3b4a07ec00301fa00fc2a585472bae072a0dac0011f4503f600080b30ed200ea001c0b3000607fc102403b887e3fd2001d7d50e5600040018f2f07f6000c0008f2f00760fe479e403b80063b144088f35036a00ec0be8f28807700ecac78861111a03f41788f248007000c1f083e302fa000417e83f91fc10bf617e803a80070f841f1817d000600ec17e8ff087c7000c00083e307d60fec80c43eb88220f8e00180011de20fe477143e187c2152c2a395d72b1106d62a58547036a138a1f0c00300023da41fc8f56836b15242a5889d11422234433957f08c5000e001800980020fec7d140038076000c7758ecb2b12218444680fd05ee3b5a001c5910a96151c01a83cf10ce2284271817d1d8200ec17e8f4e800300047e1952308ca000421490050922548a000c429000211a443d886f07d5000605984330ef200043dd8861001221c443e854d0a92000c2af841e801358348154001816610cc2a685490a9606d41f183e1001200042ae83cf10c221b421084111dcd1246438887d08d302cc2228433096e401a232c8710f7621f443095890ef23dacbe695891eb610cc0594429887e02ca1f5d5230a564012102c43f1e5502ce2a485470a9a39cc2a68547016614c473340b3afa207fc05983c70a9a151c3958e6709d612b20ffc1ff0a8e153473341ffafaa07fc01d84a7092a128428b85190f0e084ca3097d083ff151c2a68e67086200ec24a84a12fa215342a485471ce62afc303820503fe1332102c03b0b460f5a0ffc5470a9a5f442a48e7308522afc1f5895a81d3161cb6384652ae102ce78080b308d25f442488f2b00761a1c3bb854d0a9207fc102876f0a8e39cc0df8b830a725aa40fc8c27047638f4bce885b0fca03a40bb81751ffe55f4bf244919e5615342a38ca900761a1c3b9876f03ae15342a390030ece39ec3a9891d10ba110480384e12b6636041c08e3c88d302cc234852d0a4253dc01d83ef08025f442d584cf2f4a12441c895188a5b02cc21d852c8ce7133444c95768a5b11a40e68f011e763d9401b843d085a411481382b32f96139e383951e88d33c0421d846909ce075c7de44e78a9a151c654446988d210b479997cb10f621bc0da83ef1e5d11a623484051d8911a621d842d080a14b2059cf0101660fbc1fb83fb0ef63ffc76e803b0a96151c17e8fdd1ea61bdc0be94ed2fb6139a059c4691fea10f480d842d0806101480690191dc65f2c441881901663d5a295c1b508223b72234cf9f085a100c202846910e221f4be58fa888d3548c0da8ef081fb19cc07e8468839716441e7403b8396) (ReplayFast.packedGroup 6 0x16e437341d185c235ec0e882bf05c235ec07e81d31b56368c294918c857f0b846bd81d31b56368c11287a7009a365436080f517d6136c0a6832b1ac6337c1b794371ade355c1cc83830052130429481b1116a48d442384cf057e4f1a170cda3044a03d4b1b8bea844b08946d581d3870a074a112cda9044a00a40e9804d1b2a03d45f58da309b608c43d08b710a5222d445b88470ffa23fc28c872929721544465934f278e491433586932b02491a112d31d03a701346ca80f517d6368c26d872a81eb363407a823d068e074c6d484fb06261ed41b7875b0d5e1c0c227875483a703d46d183851b5601346ca84d90706191c01440f59b4635ec07a812f8a42500207acda301ea04e40268d95025e36a427d97f11442102c7ae412f89b213e41e9973081eb0d2c66f405f89f25b22026cd8d07a6368c6c680f5072203d429e802903a601345f584ef01ea04bc6ce805f2552116c112983d02265ce43fd87fd114e2154b59946d1ade0dd46bd42258d6a03d202fc0f500461dfc3c3878f0db2017cb0c412f809a2fac27780232d4611ac36c95b10956109c09741d3809a2fac27780f500460e4401485251b3a5a8c303964f0db204ba07ac04d17d636ac07a85210a52148c0148d8d0ea2367207acd8d01ea50046bd40f5809a2fac11e884d009a0d1c5f5404d99be368c07a8da92c6e35ec1a28da301ea36a4b1b8d7b16c201340e6816b071636ac0e983db1b19074e6d180f51b5258dc6bd9647116a49e41958d63181e355c6c198191fd903d607a85f119bd03d66c686d109e254d436884f1300636ac6d1804d0efa1ed4a828d7b1b3a148c49383251ecd0136014804d1b5603d46bd81d31ac60c9c1d18da283a701346d5802901ea35ecad9885b10a2059c1128da91b1a13b41cf81d2844b01346d5802901ea35ecad9885b117a13046d141d3a46e074c6ce40f581ea07461a28cde81eb01346d58da30052363407a8da9098222d442388b9121221043fb816b14aa1e840e88d63294659a4c27825b0baa01b41448cde83a30b8492040f58da21abc3da83491271013601480f503a21aa43d88da31b1a01341838d9d064a149449340f59b4636a407a80291b1a08946b1831111822174bd381d08623137c39188e31b390896275832b0a663674292892703a30e146bd40f5805208940b586bb0dba1b446b18da90736052c19583851af621bc472885710b61fdc42089090622368c52a8927309e1a2c1d280f503a200c42c785dd040e033444a42e185ae0b84a5c8d6e8c8f28c451686470a3116ee2f88f668a330dbc6b743db97d659341ed96392315129662784a517d9144e4b9871e89eb04fc27c8002809b13b4026449388d613d220cd5b32a124dda1d5c92528320b120dbc1b70a62335a0dbccd70a7a336c0148cdd19c6150c3d08727132600a46718b3719ba06dca348cd4836f148466e822b0f42156445a88a72e2a22ec4798885166e0eac66c89d3015e02b466f8cd520625ec420c861d036d0eae66e852104561e842ac88b5114e5c5422d88bb11e622140d987270a26274c4eb8cd508322cdc60e8ccf19be0e6c81883ab2f623c5c2dd86c70d86187446241918a52191c058934e830f06440c3824c80f7343c0438d0f026201ec1a5868083530bd452c407b9a1e06a40118acd00f507e60988239004614620d4ce450a7e06a427c8239026207e410a807d161506a6098853f09f205ba082c021020903ae1c883790d9608e42aa802301d61c0c04388230aba06a418084930a1e194628a80b2835315740e6816b05ea559cabb8aa70c9e16b449d911921d22bb40d44003804608e42aa87a30ca22b3400180230f4608e42aa865101560e0c0d28783010e19f2001c0230f4608e42aa80030ca11e8e04187df01061f722aac0230aa91e0e17d87f48ea306fc42446fb9d22399cae98e448d4b0d5c55245bd95f6110c8ce4041806a010482f45918b224482225c7b1089501ee1a5807a8abb04c440145178f5a1e8a283c0410ab90c6627d85bc804f009c18c4169841605a2266cb730a0d017e316805e897f00c43ec41f583ea2b0a254c6550a2d0df63d884a886370b8418d431d85aa1bc415c40b39a8202cc6a240e7863a4f2c10089b9116d02ce0598d490ea231a4073845d19c1039e1c080b30ea21a92059c0b301ce0df467040e7816635143a88c6901ce148437d8661082e347c5a580b126aa4cf49fb40e79a8a1d443c18c68816734ac0598d1301ce2d2a059cd051696347c6a2875118d20e3c67093bb19d602c43d9853d10e61bec39b935f03620e6411589ff019e4fcc9fb84cd0c321f843f1876b110a22ec4b090312f5a118c25f80b31a6521ce3a88c6919c235143c1d35d1695039eb92946d09ae216c42c88891a8a039c68f47519a8a0e0c689838d19c20e446a486210f06347a352cd491a2631a46a097c11695076e32081da88bb08ac29486210ea21dc49c041b788ba06da026c6d10a65012e4b390b6802f027c0254013a24247248d193f5217d00460a08049055601140268017002a004c0088acb05f20bcc17f838114561a9437097b314f24904477808b0cc619a433592c322f51a9651586a524820972352c4ff0fd519c6324853d1145112e352844a860f13b418341d58f6219c40ea4255806e42820f7c7b10ce20c3200dc01b002207bc0f482548d13)) (q (ReplayFast.packedGroup 6 0x3a2c1b98e2929aa4e34158821882772e2c0128c331d2208d416e85210f421564460885d279d0096748838300be05ac1c88e991c8e2e2c161834d027659b401242dd85ba0e0c72342dd9d221ebc0988b8b07220b747458e692d52033c3f642dd9d322e2c11a94b5118221741d742c78d860cac1d242c39d2e30cc1968c33171608cc74b957910b622f4b238e90856f06c41b19389094d059630982ba827714642f882e11c8e04ec35689ce827717c417084f115c63a4415b8e9909e2008c58a8e8b02ca0f5409d808514010ade27882958be260ea111c5f106a6295a0b2c5f10a7251fc5878165069a4ab4a20422187223a6210cd3f71cd1054e0678e6881ef0e3465a83a7064a3a5c190965f065a0ca4619952b02b62e2c0b8838f1d3203dc975831b05ae086207bce992b66214c93c885b0fca03341558233072e2b5c56d825b05860b1c3b8864506ee38a43b181b1052212dc10386dd01ee3a0c0a995c3015e60143e088dd10720b742b585610c4a297a10cc7631c51084e11987290ff212dc42942118556125a106cb29168e14a45a641c5838a088c54242058eb2112a0f3c087052906960988b0a833b04c451f40618c260674208819d00c20ecc3da8385001a5e5c0d282ff03ce0e0c0069797087a1104218801d2c5608120f3c087262e19420cec00d033a007a0d2c06106de0e1400683b315765e5c3c0802303ce60340d38777034a1c0c96580832d0660ccbec844512d9079e1c18385001a01841d98abb2f2e1ed401180b7033a079c2d380df0ed25884bec8441040b003405b8085004601fc4e584450421079e102843d070601841d987b5070a079a102c4412d910186006823d00c2081417f830a840b0e14106823d001a02dc0ce8061042601fc11d8209004610f4220844508620074b158b910409084e17f806180460184006823d016e06741e984412d9212b433c83850b4e037cbcb97d90412083400c962b010a01fc14183c504261dfc65d82e28427008c030800d047a02dc1e984412d92169c06f84ad0cf20e14141820d00325e5c1e2833d2fb20824376962b2d8e08ec11084831676084654883a105aa2bcc37b821080c3003411e80b7041a0e1410980df0b4e55c42c380190f6a0cf40304213801a0e1411e823b061610f40f3c441062e2a4415b82b8833b0e14006843d033a1104222848b05d2079cb6480df0681079e0ce843d070a11042228431001a2004b1597950516037c0f3820904761474109858115fd084e07889e3156a32c41d041e7833a10f41c28441088a10c4006848b05d2200414580df09560fe42ea962b0c6e2aec1d9877f0432084c0f384cd048a03c44f1897104ce05f42994219af2e2004b5a847f09a6515410c83ca8917200411e8467254a498c1e5c0190d390ba60069571100258ac1c18205840a03c44f18ab5056f0e8437989cc840b19dcae48ab2833b2004b5a819d0c5e08120cec2b701be067215bc7b50a2506763da8072823b1fcc08e402b833a028c01540df888a13ec00680df0c32168c206841105fe1d9415b980d05d20e0c1e5804d01f62f7c58b86f917c10f2e55880fb055a0f2c13342e981be003422084fb08220bfc3b285f12ae2193c206980d0b460adc1fc86190baa0ba407889e30a1214cc0be81790a064edc82d42e9b01a013401481c505d22f94a2a86070b024304245817d0a9e1cfa174c2e91566075c584454f8cae2f82299d09b0a6602c43af8cf117722eec78b8607176d14264ed8509164a14ce40d8b271642117458945098a122eec62880e7189114262848bb9189a309c0e281548a134cfc22b8bb70c0e142227dc023001a17a42f887690c5a121214ac1310a9d06462cc817710225d0202fcd29032234fc27d80b300be137c5e983470a6506462998d3f09f602cc02f84df17a608f426c884d1a61017e69f805f1a8e0a545b888b70ffa14cc5a4823513f627dc0c8836f1a0514ce14a805f1a8e14cc688429598ce14fc14a84f517a50a562ab8d1109f602cc69f82951691155e1c18c6689f7155c688838109f5155e27d8557071a319a0b7c13102dd155e02f8d470a671dd469f451982621fa227dc05f009a2d2469f8d4701ce26dc63340e78a52039a02fc02300be026635387b109ee19c445983d301321d0a02fc53d09f62f4c09c86b500bd13ee69f80b316920a541c28d10889f0cb471c425d889e0974409444f871a0e3c227425dacbe09745048ae9064a0aac27d8b930a222f3c098851909ae603228cc2ab09f65c945c945118f5a08cc058936b26fe266c42d972500da08043ff84d703b2044c0d344fb9c92204c5048b931c7218fc28884fb0162167c1c88c9c8a234fdc22b87e30dee22ecbd644fb9026188412e8a09046a4e8c5139729193a148426b84ef8262000a227ca09179e113c409859f17264e8cb2f444f979e282400683772cbe2e4c2278529139a392c1948e0e889f089c98993571c96155c70f43db8c7e1eaca2b43278bda564ca6990fc862718e4a31431190d602c4b0343078e721cf42f342e189e21c7215fd1730d090896320977283a72e245988525170d07469838ff281eb49dc977404d9b1a074c6d58da3044a1e9c0268d950d8203d45f584db046228b41708d7b03a2148429f8531241200a46ce88b9116a1c9c0d985111136229cb3a937706de35bc2a888cb099e) (q (ReplayFast.packedGroup 6 0x55600681550eca55c20aac00d0b0e07ac220861302a605541b1801f0822452c0ea8caa86c7054c2c38025087a184c30c80df2296075461d83a10a522e3c72586f91cd907ae21e800d003a11142208613072205bc21886372c5602dca3f83632ae2037c0e2828b07422a441fd80850b8607aa1b1c61308820034222816f072201841378025003a1864185842b050e00640b882251c8a5b841b1442b801a184c220844502de0c2c1c8801d0c6e51fc030962b157610f49698af30856097429689e2840b184c318820508ed029630a80a488ab1b442b04425a9b243f220ac06d00be45b4a00972510b6216429084d70fca222447984a30c7e1c2421281c90c3208345a685d520722d0459b83d30186113422a84148947135c2518c5d1a2e1a6c5e484df09b602cc1cf8d18884b5004290863f27ee4d5438480ab005e105c30c8425137e34b2212c0910a4640e4273842488d3017c2348b2918ca317462d890d26cd11a63028d15169a3484234936a8c0b181459e8d071a1e033c294898e8c0b4dac3ba885b1a3a2ae45a34491873a0334248410380222574010810283ff0aac0ff45f3847a0d4404392728a0f0b244ac426d84662cca01fc26d0a0e00fa2f6d5412331008e011868c873f008c1cf421f8046087a130c02304c1022601180888387008c0e1402b804600aa04cc023013108160118204860f008c183410580460412242c0230909075601181d480e7008c03945e7804619ca228c02308a115a601185688253008c09445dd80462b2a23bc02308ed170e01186988b83008c5d945b98046256a2d9c0231709070601181c083db008c0f645ad804626822d1c023134d167e01186488b1f008c4c345898046260a0ddc023037515ae01189748ac3008cb584557804625922a7c02312a915260119444824f008c0934543804625022a0c0230cfd14ce01185888217438486a90ef055e042a28ed01f0c1e20b2289cadf1b49113e735844f1845081e1cc82068a1343948c3919122ee03ccafe41d98de21d349a5416383b2058a282c74d1d35140e45a899c89f702ec11f844689c72cdc66a877919b9134e8e291c70e9a46fa256d83d09926142253c58d005e12c2152c61b0d1104de3c885670a09029633082a5153e04da04ec09d014a0aea24bc23527f64a120d4c13f06020de40d440eb826203aa245c05501de1ee2230cb3d28022d1a18dc4610c421b8a10fc00d043e168418d85f2873f06fc1cf9445041604f2241d03126a202bc30e92c084c3169c3b296212f2e098223fc131107911a69b192848897564c12885ed0072434a1e5c6131b2d05261a784fd0292100c27e80a6829310140d34147828e05243e242078362081a1e2c6c308d10ece10185ac874f1a7c55d43a5ae36196a1d1c0f1088a46421bac34d1eb90dce357872e86c72c0cc378dc486b31b44383433d8f5a21bc6be4321851602ca0e1cea71822070a18dc5c30b821a84bcb418983121522187c5b309c50ba604794172ae90b8e9aa888726250b86066898e8113150c217808885bb184c85642cd86020dbca8a42c3881a100c54842b189b20ed20e3c737038d09c61669796846f05dc8724223846608dc5af4219aeae4352109caf90bfe05dca4c41ef819e18fc9389378807f00fc86d41d98da609c20e2c1c5072205520e2ce9502a605547228b89004a0e340e2415583b200945c481531c8a055471381ef042632cc9b58853108e3a549e394b910b61ca442a88ff11121eb4119839715a22b4c10c8687061e297c30e861b1cce18fc9fe80cf26a21194047866f27ad08669b58853108e52e416b830083b3054c0aa81ef072a00346598b8902a6391401281551c4e4dac42d87ff036208cc08981d910a6211c0f783591d29084e1a68d2683df054c722802517120e3c6c58ba727fa399a0e2cd8b0c421be4733415586f232cc01281531c8a1eb45c483771b16266c0678e6682a7054c0aa83811b15055698e8153174e07bc1d38355182e071401283851d2a055473342018822007a0a9c1530702335c0a9931d18be07bc012935d02a64c741c28ac282a707bc01283a706aa305c98e81c507020804111821302e250dc1c2836f02a64e8c49f8e0f1c565eb40d888c109c2033c736421387021eac1d38c17073a03341098d87263e06c41b78d6884270e9c60b93a3076a4eec49f84db06ea38920a9cd6902a63642100c223070200a436797ad117623cc1c28cb9207218fc65241ef83de0e045ac41efa63a2cc45c48385171e117401241538e5206c49e5845d27021724b8788b5116e287450f8d5f0c361874aba88470ffa23fc3648827296e18f416c88c6804b017c109834d004903de10094da804b086474c8025196a2e2c07b804d01623a440a98e470c0a3a2c10980230d5217c40f78540844313f4352415382a608667488025196a2e2c07b80e70099084e07b8213004a32d40268b8b01ce3a42109ce97004a32d45c580f7009a02c474c83851c8e1ea4bce885b0fca08647484153870a3a6207bc0f70702391a07bc2c3044203dc19283a7004a32d45c589cf02a61b4c1bb8e290362084c15842c38442263407b422184420ac61c78e9884431d147488e99004a0e8c65a413b888e028c15d402584422e2c0128c331d2208d416e85210f42156445a88b71176211c47f87e30276391c1c3804d0a72) (ReplayFast.packedGroup 6 0x41dc8e2826d0dd60fc48d4426da1de09a483b817704b109a6202852e84c34edc8d04259880246ea12bd5bf25a61b54a2942418b5610da10bc6a92f52055c10b422782ae605a112d173003e02fe26b8a5081732dfc05c80bf0a81036e06d80c483af1bbc2f0412183ae1d3409041d58d52075203dcc1b00f6327a0f3c35703cd087e0f98188842b553ca748ea70b6614e41f4944108a90816102918680eb1d3403a4205880a41ba0d7d2852ba619341d44097812e06bc184414789c21254ad18147104106be06681ae8407015c0f641af836206bc1d542018c8203343d582352062541c29481bc83db17ec047802f00ee5b9c3e6882511860b6c14b41e78d52210a0eac0012f5215ac10b41c1818626fa0d2c59f114505be03895a72fd221da03ec13102de0a1c03e81a4819714a498988b711fe1ff445a884711821e841cc94d5297206c49a787292e1e02b43a9866b10f212440658494835314949ab40cb81960ba20abc4d7000213dc1c28391035207041a681570a421f9c01281c52e4a4d7464e41c1870a13f427b84d7081a28a453c8a1083530e3c1c284f709ae18ca0abc6a90f621dac2b5837c8223055c088418d89da0e7a015c18d0055065609881ec832713cc2f9418789fa079a082c015020905a60988186812b00cc04a408d8b2a0232074c74b0c4d01f60ca807c81bf4f142d440db826215a203ac59904b215ec9b9400380ce0c9411c8131069e28fc03a800310120e349c387db0a4200043fa853908921c142c2949929ca1fbc57c85ff0dde167425f911680eb13e426b834b07fd019e1a7840d00ce0d2c17d8325082204c42bb850f0806000c29087a3000208e41c68a3f0b46008457a870506f207dc151406786960cd411c8131081a019c03a840b0b4a5b041684075826210340018521072217541928001082214fc221838d147e00943f383f5158e1bec929893080cb1f6c404406187360f1202dc52b0481007625c801c807314949ae401d87ba09b435e401982a635da007d7310de6022a003c0752f59000600780e900020034309801916e6001a00cc61301be0e9c02d400780c2003c3168613088218c400c80e9000212ac50580070bd20a0c2e585cf0d41001e93f87450a8614ccb5c86630cf62a4415c869511f62404481883510d220641e49111230e45e40c9825720e2001c01c807f010e2c7c18190b302d213ea00cc3d30001003e309800f00c22dcc074400f800203a4b65800d2f2e075430986190f6e003cb7e801909d6019400e804d2c5609a40fe83a280cb000400c84eb001a0f4c00e962b0402003c00697972dfa07543db861301d2006400084eb003a09a4b6586190f86225c58c83e5105e096cc054019801e000407496cb07a6075430c801900ca2a4413781f1044a0372032c019000203a4b6583d303aa30f4548401981d2184c5b9400f83aa1edc00080e9001a0f4c55d97970c26003ca1180650b42037c4a580190d66099406d86df0b7211b2032c0e90c26003400081d5001e508c3db83d315765e5c145808500ca15bc22986ab00321b7c096821509d65d7cbc0853f04c101960748613051601fc042800d0002003ca1196cb07a618dc32781a9038208fc03288f10c9613ac00e4065825a0b9a007c3d32f2e184c305962b0c9e26942c982832a5601fc165806503520e54007829d0b7106a629f81a883ab03a400086130b750556850911d22221c5c88940e98002003430980e9074e05547b381d501d2003422084450ed2169cb158001074e05541dc820315620cec17a82ff307e0ab443588192a525da44d8910c8407003407485a72c561da410084410002161c3098619009a080c03084d709c5080ebbb917309f204e427a877b155908063098619074628aa0eac0e90d6a00020aac5870aae0ecc101827081d30034000861301d2080427b850f0aee087a074c613000210f44f480b301b30c7418b400182aa0fdc01281d502aa135c0068619081a103c06c80012f2a164c5a08d270ef2345a06ccb591b161de46bf400183aa0364220843102aa103c2068445004a235c21e84d70c26186411380e91d2a2e9c7338e932d3611fc31f97b11d1213fc47987270d06000470440e98882184cb9280e9046208d41158c1708fe2cc2074c619004a10c4c378e6d08ba3294b4d83ed1cc9036600681d5088210c40aa840d004a03a455d84d70c26186427e84f102a6071446f826f2cf261bc7328e6d01b238e2074c5a701d1075610281d50c01089e30c90b32176414445290b4840b07541c886191666330c1c28c9f0df232a20eac39103aa0e141ee815509ae1864012986f19490756222822b0c2607540aa84d70c320094c37820503d62e042888e38840b0e140aa84d70c3208ac0ea802530de18b43098b8101620ed48588171081a081422741eb8f664c520eac00d03aa055426b804d16be0e44014861904562d5a0eac391001a00a4026815509ae186411381d5001a362a0ead86f1afd05560f5843d001a11143098619004a05540ea8aa506c617541fc84110856018423b8d7704520e9223bc65b11f2217447b88bd174e3ba43d583dd0ab6136423b8c9d195e301ca2a8bce88ef4dac0588b7a885742cc85890b7217e42d4828859b02fa16c21b1c515171a32dc7498d8f01ce02c485990b7217612ec85f41d58c26007c208871d0ca1))))) (q (q (q (ReplayFast.packedGroup 6 0x44320b7c10b04bd050617d949902162bec3f78141006205bc2ff96af10ce23ac17681730566257c857417385da44340858afb00621fbca4c814102de17fcb57886711d6165cb09416f8fde217c25d94e48283042c57d8331293200c431082fb0fde4a4c43187bf0282217c0eb94e48283042c57d803105f61fbc2ff82f915f2024c09bc2ed021f443415990ae8217100406f84050062009c1e982f904261a5a054c2f915f1009e05482fb004e037e1f182ab0bed02a6013810f000210fc3f78403042e0004a7280df15f2009c1c882ab080a100405440df804e0be4020c2ff04b1009e087800101be010435483910556009c2a38b3b01ae02ac087800100621d141f5810b28c629042c48385038e5bcc3cc870b081e2a44bbf81e510ca1b6a085c027004a01041c882ab0a8e02ac17d838502160a2c20680fb163a305c9fe8c228217009c055867c80830ae400083910556043c1bd8041203e15fc971851d1482540c01880270a8e0e1459d80ab0e8a042c17682eb286a19f2085c10b0cd603c2085c03f0b164674888879121cd03c616891788083043c00082ab0722009c2a38b3b008200c41f596f30f32164425e86630cd24b0c06e4041821e0aac1c880270a8e2cec0008031096a01041f596f30f32164494984bd10c2159433186690f7603740a08481038e518a020c10f05560e44013854716760004018874507d65bcc3cc859102164a4c25e88670cc619a4475817b01ba120426481c7111e518c020906a81bb445c157916480831bcc0bb86ef0c85009e087800100621d1415586b501ba12d401383d301e204dcb7987990b22010494984bd10c2219c2b2866b0f7623ac0bd8141095a078417c82f3083e1bcc8bb4141a0d653f43e54137a5722932078c3d30002043c06fc37b03fd02a6130949904261bbc84d402787a60374000810f06f607fc27580dd0002043c1f982f905e6490435a92e31492107c01383a1070a00c41c88745055602ac06b8a410b125bcc2c883df0e1602a455184bb112e115c58c40dd80021ad401883910e8a0aac06f80f101ba29041e9888f2de6104416a84bb0b21037607882ab0722037c59d8001021e0e14b2a86b5202604dc2ea843f07e60b3c0a0841f2572328c61e81f10eba037209bc2ab087e0d0417c83f281e30aac1c880df16760004087837b0d6a4b8c0188745043e0f4c20780f10a3a4aec80f879b07ee15fc20688bf123606b415c80d388f25cf4069919d1f3641c48ca9111233e07ec09b85790f22194c0b786650cce033c0b940d381a64d2c33582d105da0362168d3b7221903c615580df0002103c35a83d3043e00c407882ed0b225bcc085906b01260b2e8ad910c81e30aac06f8001021e103c35a83d3043e00c41fb840d01e21c3c83c9193235643c48d1805902ea0f0a078c2ab043e0f7c20680312de6042c3cc81d92e2d037e000810f06f61ad415580df137e0f4c207840d2576497c92e82dd30562a3401a879d01e1037e08786b52d921ad406f8001021e526497182f91492428424c825e81bf000408786b529320dec1c292e307220aac16582f905e61e2c05b8a49215a1c6c24c941f01bd0b2e08786b52d9108761458285062a0872087c53d021d097e9db8afa821f10ec29b80010722110c1c2852100621d9c165810f081e0fdc20684ff04be0be41768afb0fde17fca72855f01263b04886425f896a1a0c12f81fd112e1ac49ae8b18821f0b2c29b800108860e1416894990f16043c12e42d185961d9c21d83910002110c1c296550e8a0c9417c855f15f61fbca4c934b2ca25b8437785d319410b2e3b3843b0556110c00087450dc2055c18582f90abe2bec9a587ee855b52e497782d716ed0a8e5c780251c96574c73641ed90a6211c42d87e51156570c0f693968407080c44941478f5660bc45d88f30fc622d44239279118206cc2928235073a1904066849111264a6c10782e129c2573c02a85b7011e02bc2c6814703d90a7605593f502a9070629f81c0830708bc1d688570fee060ca5d4297865a13740a6847d098a57541df421b89a6086a143d07520be01d482841d5a0f241641e8907082ff0c9403c838104ba053e02f851902fe0a1c0a781d5302e14842ea846126ae3c5c683414f8a320a5c2908ac307a6053a14bc17f1a2a1464a00828780be343c6328d43302e1754286417f8a32017c3cf874502fe316c632801d082a11a20bfc519003a017c370816b050e1dd459e8d07279622ec47987e30a521e7c31f80cf28d23c5ca8392852f6202bc0bf42878a3200743a286e100be05ac5a38d0f26d60a1c42d863f27fa1be4444848308d10a1e62e82718eea3472136c73329b217e48cb426b84d6444a134d75313b2177c32c88d92fc64442025c261080a42fc02590b32c3e0bb48574261a16e42ec8288a75214216747679501217e42c417890ae84b3100c081421ba23a10fc85d91c70206184c018825900ea086a12ccb072361040e2028102843710d48df410388021c7428a832080d3147c38e403189a24684018840520ed00c688f826104b201b4134826d0516464488f821b0066471401884d709621bdc24f834122ae02cc8d48069241617448a586d3020509b617c803084d3100c29740318a5e00261368269223e100c8e290ef20ee00c447a881725421f4c1388009237509c6134911f0806) (ReplayFast.packedGroup 6 0x9408786212c25006e00a810b03e200c200bc5ff0062005c0ba949d05da00c4087801702ea527400a810b15f60bec04987ee802f00540858afb0062009c34b8017021e0d940ff853f0162084a00bc015004e06b419880f3002e178c850401786220f3200ac01709f2006c00a806680370004012803100c6008400d802c8043009401886210086018c0f58015215a005c155840d2aee0dbc1538d2d004200ac1454063868e010e0128015002e02a40b582ab0086018c0188af90c3e043c032819f05f6413c09b87ee80cb0aac054804300c6005400b80652e7e0dec20081fe80cb0aac054804300c600543c5825d02b60c7c3c7877f06022be4018810f01e6009430f816b04824b8457d40638c260f2cab883008087009400d82f505da05bc016c103002a02a430c8621293e527457c87ef185e2bea00ac01709ae0aac05580010062005401680250c42018c541801709ae02ac0168001006200943108063081e103427e84f3002a154c2bf860f00861d842318385043a19f2031c0251cda3a545358b8e808700b400b84f3002a154c21984430afe59e41fb840f081a000401880250c4210fc05580a907221dac3cd87b307420ae40e9977f01ee034a00ac02d0556005c0218063081e13ccab3801500420bec06d4063800200c421f8a930b2e02a41f583cf10d61fcc10c816b2aca0372021c02d0002006cb8b80a90062086421f8a930b22165c1f5801702d604dc1e8886b088620643cc81d907be067c83594ed058100b627c80168037103400bc04b087e02a4155804b000200c400b8043003600b40328b11013e08641ef888f02d60fac5498597079e21ac3f9960100c61d1406b859105ea0b2a06bc6f32695018e155804b000200c400b8043003600b40328b11013e2a4c2cb80a907d6223c10c83cf10c61efc435881907be1b2c0f480d70236021c01885970556006c12580632bfe56dcc0d411b8eee056c1b340d78096005c02182ab003600b417e80658042065459d402d8152012c00b82ab0086006c0c5819b088e2c44062843f07d607dc000803102d600b488890e70b320bec50591a3026e0bb48bc402d8556005c0cd818b0096010c00d8447162203b406281f7039a000401880a902d60f1c2cb83eb079e21ac43387f311d6046c86a82fb21d643c438682ed21c5005e05481a705f6012c21f80170556012c00080a90062069c03280d7111e41ac2c88a9306365c5c0b5802d298a018c2e3827b04e900b60548335034d005e02580a9034e01941558001006205ac04f8017005a0504b9e82ed0292175415c80f1088619ac2598025026e18844bf90e6829305ac054804b034e0194155801702820524192800100625fc41a3834b0aee407c1bd89bd004a1884151414985da10e20a0c0a905f6069a054c2ab015205a495c813103120124485942d01360bbc1a0800107be41ac20f840302b102a6000804b081a012c0cb81990f1602a4018949f06421bc417f87ee824316540904137804a18842b6411da3361bcc8d1400b8b2e4b8400580f3078641b206fc40f009502c60d680b103ad02a602580a90e221aa4206803101be0a2c02f862109ee34b206fc0310096102457d804b0812103437084fd07fa0a7410940a98dc200c43f780a9069e0be4176810b15f2043cb0f8afa81531fbc05482f301be052408540df80622be4370804b15f64d2c31084f7004902a63f780310096043c180866b00ce042c1098afb066212f4396849b004a1884454406789fa012e00081d1006205043f7859500962bec1988067047a02a41e7886711d6037ca75810f06ca521c3818fba81bf019c1a381408153050403381d10fde526401886f3068e5272033c0df00962bec19881d10fde52640a0816b006202a4155811d0de65274033839505f20bb41ad8af9251a043a08ec04b15f60cc40e887ef006216540a0816b01520aac1e7886b10ce23aca75810f06ca0bcc1ca8af9039a047206fc04b15f60cc40e887ef293200c4a4f86ef0396218c3df81e48097100c0e881030062527c0a0816b03a21fbca4c82f905da2be4087953301e6012c48080370fe102a60e88745000200c4a4c87ef0b2a04dc57d80df03c21bbca72840b0bfe085c087868f0151085e17680de83c3037c0138001006207443f7859502d61d140f08af902f60bb4480810f254203cc2b68ff304a9078617c80df8002037c09bc001006207443f785950e8a0cc41e7886711d605ec000803103a21fbca4c86f3293a0cc42ca83cf10ce23ac3a29613026d074617d82ff042e07840d3800103a210440f083550062069c3c5949f043e1bdc05941d1842e07840008af900620bd408780f3034e05ac0e890a1006e09642058afb0b2e567a0e8c21703c2000457c803105ea043c07981a704b200f4018859903c205ac20581d115f5096610b81e1034e021c10b81e100021e2c018949f0dee096206fc0df15f509660a780b2843f021c0f04217a93258844f142138c32042c4b841fb920221a4b0641f18c320bcc17f87ef15f60cc439684bd0cd60b420f2c5e10c4212ea0f0c4d7000205020ebcbbf0c422eea0b9c0f321ad05be00080308283042c018802715f652640a0878b02de42840b98af902f2153405881ad964e1884591417382de42840858afb006252641e6886711d605043c5859705fe1fbc37994eb05e6)) (q (ReplayFast.packedGroup 6 0x22c15a88ef0cc627ac96c8b00822b0bcc20185f10016103400f801105fe28ac1c78001071a29dc2f285eb056a043c2d692d9053611340b181c32f2605fa087c0110d9a09ccb4c817e8217307c5de8c530ec6304a07bc05f0f5a036c5e48bd117ae4ce4be0841481e305f411b40ef8bba069a075ca6f0a2e322472c40e1a6aa347205fc40f05f202fc00580eb08020fdc13594d9145616d48388f3100664f74326880f10961b840b587bb01160384a7e40eb881a0be482f910f017e10041fb83b92222444cac785b500b221847c283c30f761b84378816b29fa4484070c4b5094102fe206800b223a100419140198eae0062050cda5046a2d8a03ec3250142098c144407380be010c9ed883f20623472001c00b00060afa035c00500160892001c0dd0016000c01380bf0835000e06e800b009a0cf40218223075a216c45e823902620e4400184f90a7e153c2aa807d00da02ac039857502562d7c03585588007037400582fb0006103c37f84ee81bb03bc06e832501c2103c07540dd801604fc07784f90472208c06e40ef80160e348b940df89ae03bc1c683910086002c05b8325124e037c09140ef80861ebc0058131047204cc0ae85550c1201b404181bb064a1144063828f29762cda06bc53901ad0386005862301bb0e34bbb40cb87a65e1a064c1ef08ae105c05589de818b1c9cb8a92ab08b61a1c2fe40438086343a033c0e1092a05b4077847a8087010c0058cd280870ddc02f8b3d00861e944ee89e119fe0e3c1c68d1518b6026439485f50a524f2c0d8861d116a22dc42388ff1a0e52dc3a982e30cd60322021c043016626dc6844043808633fc0338d15018a2f1c4ee89e1167a017c62d8d0f013306c43cf85290195019e05980991a11010e059804300ce34543d886a900020c32033c043018a019c6878741167a017c29c969b297e341c20b83db115a11ac684406780be2cf4687879f0086140462d93cb0a5222d445d88850fc623cc68382e32f623c5c81893f70dae187443d87bf2b41010e6868d091a1e017c683863f167a033c0628bc7045a02cc3d584f700ce316c2928f17131e541c2ea806d0085019e02f8b3d1a0e00041bf8d150a4614fc03340c5816613f41a7814e818315c4bd640a18516248a04dd6e700aa0164263407381820bf2024c3830312012431580c505f201cc2a3809b12160bbc00f823d0cea2cec2a58781273d01ce17f82f900920e0c06280a1031200043158139111603743da875b052a29dc30b807281bb0e0c0c4804905fe0bcc1e982f902720e1448580f1004e002c01480dd0a9214c45f28bb5156610442b9851281bb01b40c481390156091492080dc81e30f4c005838305f2062409c838505fe00040188b3f14565cc4007817d09490376026858100763c0c39f40db81b62c841c78b270702037458987751635037e0df853527aa082c09e854881bb002c1c68b1681b7002c58b406f819e18fc3d68233072e216c42988590fca2224479928508b25ec403785b50c3a186c46285df0e4a233c23287bb0d8a0f9a040c7ab0c820334107808100b61f9437b88f70391032e065811511a90366320883111ee249432f825b0baa0a0a06bc0c30e01034e98988b711fe1ff445a8847046a1eac394934f29aa4bbcb8794b9248a4aac05780f32aea0b644158829254223ac08f869301a659da065d313116e1ff411a80cb022e4bba069c6c307364c4c45b88ff1172242442087f7116a1eac26f832b0f7a613c98782c72cd219ac07985d91ee2207c47588390d2a0b7c25494d48193186c04b87ab101a202c3ea87c701a651a426180c90845034e98988bb0fc622d44428235015e55cc8189553250902c632088b51176230493c87e311e6217449288ab126a197425383ac81530e241c58028813f2dcc1f19730812f175c31e95da811f021cbcc4067819e1eac171842109850196354830c80c7249402b808f005e025a025d14129b247b2021c3d9188500f647e8aeb1c3900b600597530b6a1bdc134402b804e103c000800b109e00c42c281032e6200aca6c91a3233e1dbc873402b87d643547a3911d224244440bc97452aa24d2c4d485650cca219c3a685db114212a428184e8804f01b4012c2e5040900862cb81728037002c02640178262274200ac74d007a1e442b387328017000400b84430016005c00d8031055600540f992b90312223c2c883df0f3210fc379874d152607ec0bd4015802e10fc005801b006200541d0831707d60b5406c82b90f0a44440d090e6802b002c00a801b0062009c0108005082617c42598a9107420ae418b86f30a090086018800b0036103400a8027096603ec34b401b80160be4010803100360ae493f83eb0e9a0bb401280f12222439c3358790804b4a4c43388eb2c260b4200dc017088604642de400b85f6002c208840505fe006c17a8a9105aa00940158179221e3b6c8c3402ba1aa3b6c87340258062005401382ab0d2e14247b386f70949002e15582ff003600c401083eb05f60bd41a080fb0586002c1334021887e005a005c47900160644888401b85f6006c00b843f062d006e20683250f92005426b8031004e017c00d8621169a033c690401b802e02ac0188015004e017c3108b4d00b6350a00bc0df006200540858afb0b2e012c00b8af905fe084c3f783cd10ce23ac00d849b05e6) (q (ReplayFast.packedGroup 6 0x26044c2802f17da02a4032814717cd00be06d801b0e8a2fa40de87ab130a26043d98001005e14841c88029028e2f9c5f181c7061a0f4c5f0820101924d541ec85d5082e56c44ef848728c63dda003c3810072001c06d801b00162fa45f78981130a045400bc01701f900be3208a27018a4a0a00bc7ab019a0e7429493cb002e0b8426188b5036202bc056806711a9001e1aa838100360dbc00340178c82033451382e125064c4c30d802f116a49e444982c500ae4ac4b218076800f00e4320819307020e7407387ab002e01840058d99147236b451d8b650d82136406682350f26016c0608007116a0a44017846501360d7c0a8849480c338dc6b98b79056238c200bc0390702039c3d5864103260e7400b800b141a35ac5078b531ae213643c980cd046a016c36088b5160611943a480c4802f00e400580f5010e064c1a880d5005204c42038b7f25ae018429087db002d018656387290f561904031823501422d4403088bd03bd018e5bf81450f5619040c088b5118249e42678113019a016c06082e1092202ac123829300c606e423f85391449044e2658b6281ab1eac04383510a5206c406a980d0226235206ac1b10a5208ac1ce84d716e24d6c45a88b71182211c3fe94b9278e077408980f3006e52040a28495092203544a3861081eb021c1a8823d02b630649318b7f0226135c27c800b005219dc5b8822b01e9039e00596cb1b15035e02f93130f262b0c0fa8d350f1a34841ec8200818b033432093132b9e0b8445a858d0bae49e442382032535025e15287d6811f462c0bb80248073025c04780d7018a00e409940d7812e04bc047c36f011d031608c80971b920dc404740978236025c06b811f17f1025e06b816b023e002c6aa8097071e049a04bc0d702d6047c1178097072e039c5b68a6114ba0cb4239885710b6214c42a87f70ffe214444488ff025632440b881231bd2149c0d98419304203147648091015e13ac033937d1bc9048e5b68001012e14c4091412b81ae05ac08f800b071a3552073cded026e039a093c0e71bdd047e08f80e681af035c27b817081af035c2f8837502e1048e2148dd2821f01bc07b40c58a4e3b2408980c4812f006c04b838f1be500e600583770071025e3a2800b1bd600e41bb801a807300e40478dcf02e237cc5b7800101f6375a01cc09701ce00e4087812314ca29a4b868c928247023c1ee80390e52035c09181271486291c64380990a524f2c5f988b5116e0d5c42387fd11fe0ab434392aa824f035cbe0972526ae135c290852302e2323c0958bab06ae124c18382d3024e082411082a92a9e146a095c4d701ae136c64686d1291218d430385f107d21df42c74123811e0f7401c889f1659043e1c6809781ce023c06b8d5b169e04ccb9294010246135c2908523005205c46a9818d1aa2136c095835703f2068a047c08f0016025c1aa800b070a0504073c12d0279025e1c08bd8811f023c0058140811f025c06b83530be2089c047800b0702356a047c00b01ce023c1c38d54811f08ec06b94a7011d039e07383810051039e01c80e7021e05061c08d54821f0e045038a0301322d3a073c00b0702013201cc0391b82039c0968dbc81cf00e409b8dbc807300e40738dc2807300043d8806500720e4464240399b7a2d9c08780390712352a073cb671b7a050464297c101ce36dc1c08d4a828326dc0b8410f9b6e043c6de413d811e37d209bc171023e5b2c06b411f823e025c097c38f0265047e097838f023d04beb1b838f025504b604780971b9e58dc5fe811b8236035a04bc381070a023c0058d5a807336fc01c8dba811f023c04b800b169d025e0478097071a2cb204bc08f07021dd45b4408f811e025c1c6811f80163562047c11f011e04cc1c68096811f023c04b9637071a04aa047c11f012e023c097812d2f5a230442e83af071a04ce0058d4c825f0d2c06b408f81ae372c1a581310472035c096812f011e36ca097c3290c06148427a8170825b035c26b845e8257002c5ec411f8706025e04b8c9502e2035c649811f046a1e84b658bab09be591c45a88bb11e604ac2ea812d0de21ba41b78c850e52133c3298304825b0d14013828a8257324c3d08a2f0cbd047e64380d72c6e2eac08dd6cb02e1025e08d80970eea372a04bc11b02465f046e68a470a52025c98988b5108e22dc47f811f06ee36da091c00b2f82353208dc00b0702046c294804d140e4c4c04b88b5116e211c47f811f06de352a08fc5290f421ca42e4970f0bea52e43a9874f15ed046e6f893a31ab104660058d54822b08d411880da821f043c0b840fba8da4d5c9fe885b0a4202ac444873b137d031629380c481af33a406b8ced071e045206bc119008603ec0599637178604543ba8c5701ba035c673892682330e0408a40fb822a03ec0b841158016333207dc115070e04541c480fb19d904560058043199a043c6768775071a315a087c001025e069207dcb3918ae1dd402180e70702333207bc63f1101022e208808b068617c42ea810f07020e3c021838d2caa103407d80f6821f17c4306408b8be2103400f800b0002100c17f8a7714c6022c1c68115057628ac08782770b59022e2f8840d05fe298c00f8011001617942f580010dc2100c2ea838106e60c640968a2b2e622cfc021965502fa0bcc0458ca300be1d745e1408b8016) (ReplayFast.packedGroup 6 0x18ec07181cf0916019a02dc42d05f6016c00580152366078c85f405b801601940f1805a803b100c881842d0039019e398830e80cb003c82790f1213a549c84c402d85ea00b420182ed0205018e00781a7005d017602680631aed016606680d1016900b617982f505da002ca6c802d0016003c0d38025005e2a9402c8bed00160474515405980160b5c1bb8381071e0e34515811d02150096012906f210205e482d402d85da2dcc016802f001613e466b402d96e600bc26b802d0156003c05c837707020e3c021834309f22b0cb92836c808b468c00a919c805b0bb49db8001005a002c007803f2e6241c48738191006100b600581ab0542205c3e9800f007e1034007828b005a00bc0b583f72aa64652016c00f20de4224842884b07ee41fa012d0f52e9100760f190fe801f101400e800f031e04940c2813102d60094126801b0002008c15e8031014625c49db891f22bd009600e800f031e04940c280010276008a007c405001e00740178025068a012403693b7040a000400e80bf08220fec89a800b00625cc40169194804b4edc017807f001e0074036804500b2081401280bf001616e403584fb1936059c122405985f20072022d3b70016003c017801d008a016402e980b04fa0fec03295c9013d019605f800b005e605c1858295255a466c10a85e72f09017605f800b0a3e2c1202cd3b7005e003c005801d017e01b409f841107f6112c8598375101e1eec02e8279040a11bc38d402583e6151a007c01d05f200bc006838d276e01fc00e80bf055601140368025008e104420283fb226a094c40a88eb001e050c08287ea801f003405f82ab0b7202f415d85c505e60bfc2df848f001e0da48d14047817e0bfc552401d80da0164192851f008e0d2c1a3805f0016010c00e8003166e08a4b9a885b0fca4a1466a401d80b2011c1a58347071a01b41c7801c808f016428f8411005e09e40058047081e10141fd8327101e1eec02ec00b276e01941224047880a011a02dd1af00ea46ca023c02f081e01640058411064e203c90a834504f20e349db83fb047e466c02380bd163e016c02e8109020e1c648ca404788220164309802f00164edc1fd8345071a08fc193880f242a1eec13c824f05760e3c17d8377008e1ae4032c4b5232a49648a94047857608fc1fd802f010a01fc2078b1f008e016e15e805a808f01741b59545021203fc023405ba76e4654ada915280b31014207806d004a10449db800b2e620fec1f591950ee6467a00ec01d08d1011e044844c805f016c0178059001603f2017c047005e002c02d8ce2805f0164017838100162cda017c059005e017c005805b19ba274c4eb809906de334202dc38100b300bc021822f008e017c02d80651a862d1c4f989ef18ca56cc42b885b10b2226c3f2888911e6019c0598d2707a609c437c93fd20624a1407b861b0c3a02b405783d90b6a016403685d50f2e0a5c6974067808e00bc02d8065008631940058cdd045e019c67b814b06ee350cad9885b168e340410380cf1a39019e032833700d60712032c043045e017c0338325065a02cc037806524ca4da2037c04326ae2b0c035c08b1ecd019e021822f00be5cd442d88bd00ca24b4989963709ae136c29081f5158602cc357938a80cb010c02f822f0f5a08342ac405b805e0734023805b00ca2a6c41f805f00861eb40c180712e4a27bc4f9822f26d22164479885b11120e5c00580731a3a01ac37c93fd01ee18fca8f861d00de16d404b4065839a016c033806500be010c017822f26d2216c44480010382105c03584db01be2d0c07d8d1880d7017c0708b4680cf011c017853b0dc2017c021822f26d2216447980671a862d1c4f989ef021e3472033c05f045e1eb420a8b41092e345a032c05b0016294466e963301be335a02dc00b005e0c941c683c1016e001405f8690808f0e4400083850016010c023838f0f62019466e802919b606a459b4047870a016c01780b30086002c192805f008e137c496838f166d016e1c2805b071e01aa02dc38f02ae02da023c00b071e3372017c02f00160e045e0402f97a2017c06d804300022f2c07d8bc8802f006c1c6804700b6005c0598043007200bc0338b4d0eea2ca2033c01d00be010c3d6808101625e741c980d718d500be00b801d008e006c00680310166010c02f800b007200bc5a34047802e016c033800b008e13e46934047ae620f4c561804680cf5c94021405b871e006a017c9ef13e6319406687ad0eba5e7437b858d0bae51ac12494bb00ae07b200dc0170016006c000802f00862cdc66e8cd501f6335a017c02f03ce021c017800b00b6135cb65834b301a20cc03383f902c1019e56392f300021cd4499877f04ae0c3448d84270909016eb6580170036002c043802f072200a401c805b0072002c00d833f067a362c0308b5880b72d641a580cd067a01846bc8da5168a358412486c3281a1bf2017c0170036002c01c802f010e016c0e68131030e08e40ce8c192d960d2c5638b5901d6018403d8b4500c5018603097ac80c724b46c54061917a036202dc017001600a401796cb16b236446bb97c11b1500be0058043166e338c02d802f0051016e2ae8002805f5f0466e401780720e04017805f001633744e989d7166e08d41c2801719c500be00384d5000e0e0401c800b0036036c3d9800117d2)))) (q (q (ReplayFast.packedGroup 6 0x24c02840118702004200bd13500e2018c1f5802f0516072c43187bf2b4202a2008c0170022008c0098047005d008e0088027002e008c027802f2f66103c03482f500b6017c029981f00c5009e00980108047004401180bf05f2029a011c0110046005c1f1802e8047147c17d82ed080201f200bc01109fa005c38e82ff002213f4154814f002f0d3c008c03700e200ac05f805f0dee008c00b832500de096c017828b00da00441c680351d4e5cac0168053004e0c0c920966b151229b441b87bf03b61782013c325004d00d601b802b00e20f4c03182ff05e6012c3e88052805700dc0118017064a00bc145806d081e0c94037825b00e2016c02f86f702f2307c62781db1649005e0b580232d4e005a011c037004600ac05f800d055600c40388377071a017c01786f700fe00e458c87cf0d6201b420283fb00c600f414e94f9008a039446788d308661f8441288e1006a211caf58917278d008e01580bf006e0c9400696a701120494038805f0dee0c841f0809d004500ae01b8065005600bc03f825c805700340188037064a0194037807100b60f5c017828b00fe103c0158b1903fa017c351865502f21bdc03a80a1183e031c3f682ba80cb00dcb5380dd00ca0e3c6554065806e5a9c06e8325001a13e4a1386cb010600ac1eb86a30136025404782b500ca024403d82f5155e0444246809680df0a0c0174037809e0be401b807105f6016c031800d00620aac025806f011a5cc42078051003a0292046c04b0dde0bb4108406f80de05941768045051a0234029403785f60034018843f0096011417682f900b6014c01b812108760152054c3fb00790296221805481470bec025407d80e2017c02d80530096550c0284027857a009a003c2bd000d005e15e801680370af400d403980fa00e2004c00902a902862838038813f0af4052409b86ba00e204bc0092ed1025608680388123057c01c408f950200e2044c6290071020615e85ae80ff54ac01c407b92f200e203bd437007101d64ac803880e70a7c01c407180124472037c0091e8d019e132803880cb0a6401c40638012444202fc0092231016e00490d480ab002488d405380124432028c00920bd013e004910e80970024890404580124282020c009220900f60049112806b002488a4033a45200e2016c009222d009e013806d00720e3cb2a8b190d6200f490687e311764f2c44b4025811e439200ec035097a1d342b395f880270d341a7802e801f0d141a3802e801300040048013001e009405f801f00621664016801d017a0024017800b001e5364b988a2b20e2122402880ee803b00b4004802f02d6004c0078025017e00c42cc800b06c2480440b88150fa6211417f90a529b25cc408e832f20e25494181801d2416454a016c01300820096018800b004a5364007803f001200b400584e5102e4a84017816b22f2580487340258012004c20080628027002c009804d00120c940178b3702d60d3c1a38003008608a4488885b0fca06bc66a4013801200bc012801301860be417d838106ee0cd41a781ab0016003c01f9201102e21a40194013804a0024017816b00be0c94005800f071a0be417d838106ee0cd41a784710356010c40b8869002500ce0048043001200bc0b5805f064a002c0078013ab96075442b88531082004a012c325071e0e341c0800907a61d1a009c545072e002405987150d6e014c02a82332942125467781b118b10026004800f0516100c00993b720e1005607c83d507a6170cae440138002005400980330012003c00580bf0516094420188170fa64edc02591dd30520fe48f3401580665d0440b87d3008a0054004800f004a0fe414540258012002c019801d952228acc14826a802b02fc009c0330012002c12888170fa600540098025008a554c00e93b723ce0fe48fa402581e224a2009c009002a004c01280330016094440b87d3254215f403b402581e205d48c54013802a007400980330012003c0058251102e1f4c21293b7004a554c1fc90f88027100c21f843b00250116004800f08060a2a00ec009001e20ea00ac00916e5004e00e909e8013016c17c800f001200fcba0881710d2562400982fb002a0024221800b0089004e9db800f001241c40058013001200b400a866d22f1004e009804f001e002401f9741102e21a42cc930a809f4fd48494013802600248cd4013881a0024009919e802b00248734013801e002401f9741102e21a4009800f007e4a4a009c013001e00248384013801e002401f9741102e21a4ac7800905f6184c0098009001e00fcba0834521ce002c407859906660d2c1a6832504860054032804f009a1e244388713188e194c2eb842f04da107450a82a4809f0d141a58009001e00fcba0800b0baa439c30990b3002a019413789d5050a013c407888d106a1664199802d02ca0ddc1d8881d00ce0edc16480ed021245e421785ed233258548cb9501246205341de92330a16025415b406780160024016800f02c255148bc9195232e03cc4e240658016325a02dc6130061002617c8009087e016c17d800f20f210ec143405b887e016a004c6130011016e309800908760bec309805b0806086a02dc42d05f6016c8758599001600cc128880f10da20d401682432172470c8bf8fb9235e19acb0a80f307761db437a849d01221b5c04a894d01d2) (q (ReplayFast.packedGroup 5 0x2c0008031001a0bec031804b0022000c0098051003a006e04280548027104400240118026003600280090036104400f40058036001400880090016000c014804300d20084be0806501960032002c00900360014009801e800b002400580050a3e04d400180890052021404b40058012002c038801b00be001402786f70066000c03e8037003200a420283fb007e5154bc3807a8067006c004814f0009006e26b8009001601fa008c02f0013002c041801100120d2c0b5805f010e01e42338281011601ec2f7801b02ba019c26680ef0f1e1704039803281070044004834b0106021e0438008807f00fcbe08040801b003466b401b801a006a001c00d0005012600680488077003401d408f801a0c2a046c00d016d02260068312810b00340db404d801a0132041c00d068100a600680288103003439f407f801a0f0203ec00d2eed007e006801e80f700345634075801a5722037c00d17c901b6006894680d700344a14069801a2cda032c00d19c501760068b5880b700345b24057801a2f6a029c00d16bd011e0068da6808b00346b34041801a36b201fc00d1af900f60068bec807300346b84037801a2d8a01ac00d146900b60068a32805700345ee4027801a2d4a011c00d17dd00860068cdc803300346d24017801a2fa200ac00d16b50046206800d001205ac00d807f09fa13e4006800b09ae2d6412e805c80130024008805f002a100c17d827b04fe018c025804100a25abc02b886b0faa173417c805a802b0024051800d001600241a6801100be184c0268071064a1bbc5b18d7d100a5cd442d8889001a002c3778b63009a00c46d2892702024d546c2401180120bec200840f017e184c0114009809e004400b8009001a002c64d85d515c2005453f8be4802f10340044015801a002c2b1804d302618fc403401181160026027800d0506096c005804d00120cf42b18c9b00fe1904492883124f21f94476801115c20034005804d0c82018437b865e802300340058bed0ac62014026833d15c201840be920c801301ac0058011001a1f243ca806b0016002402f9785087610b421f83ef002a027c1ac4009801a1f24000800b0f2a01ac37082830e420064bc286d10516005c04282f708ea020409480bb001100663e4805e802301fc00c800d801a1044008400d80420bfc0108011004e100c00681ab017e013c02880630096017c37996af10ce23aca7582f300a50086013801108060034015840d05ea017c029804f0062018c010805a80570044201803f004e013c02880630096016c0ba88e7181a0f42013c01108220be400882fb08060034011c2ed0062018c025805b00a6) (ReplayFast.packedGroup 3 0xc000834716e50006001800b070a0004003834500c9001e002800b00060e1400080470f56008c004804100ca137c974806100ee0112000c003001e000c005836f070600a4008800d0026023400082ff00be01bc3568007004a137c04040078016000c002838300520e141b780170056015c003852901a50006005800300260dbc1c180290022003400085150806017c03780750032007402485830de6012a00ec003059a12ba00cc08d0dba059c266401396e600ba008c003069200260018009011e1abc0a9400d8016001401680350072006404c803c8013000c206802f081e06d2002c00b0099000e00284030012))) (q (ReplayFast.packedGroup 2 0x1eac035806d07060e141b7802900b6009c26085290e5206c44658551116a22dc232935b0c3a1ff435d86bf0dca4bbc25b82a5022e1f5c02c40018002001c004800b00060d1c0f580648013000c0058007070600a40048529003500260058020800f0004004800700bd0026001800b06aa5b2c0c9807a800f) (q (ReplayFast.packedGroup 1 0x141aa8037047a014c1a3805d0272182400a84d909f2017a002c00b000201a4001800500160004008803b00ee19041ce833901b6014c01b84df022a) (ReplayFast.packedGroup 0 0x1800b0002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33920 : (runProg 6 (evenMask 217) (s33920,get4 s33920 0) p33920).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1.H2 := by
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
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
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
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
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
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
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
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
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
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
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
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
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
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
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2520 := (m.upC 48 0 [52, 16] (by decide))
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
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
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
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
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
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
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
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3083 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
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
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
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
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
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
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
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
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3898 := (m.poolC true [11] [16, 32] 0 1 (by decide))
  have Z3902 := (m.poolC true [13] [16, 32] 0 1 (by decide))
  have Z3907 := (m.poolC true [19] [16, 32] 1 0 (by decide))
  have Z3930 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3954 := (m.poolC true [44] [16, 32] 0 1 (by decide))
  have Z3970 := (m.poolC true [61] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3985 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3987 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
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
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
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
  have Z4057 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4059 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4125 := (m.poolC true [13, 21] [16] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4189 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4209 := (m.poolC true [19, 31] [16] 0 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4237 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4241 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4253 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4255 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4265 := (m.poolC true [21, 28] [16] 0 0 (by decide))
  have Z4267 := (m.poolC true [21, 28] [32] 0 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4271 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4285 := (m.poolC true [21, 41] [16] 0 0 (by decide))
  have Z4287 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4295 := (m.poolC true [21, 44] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4301 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4303 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4305 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4307 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4309 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4311 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4325 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4341 := (m.poolC true [22, 41] [16] 0 0 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4353 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4357 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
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
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4661 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4713 := (m.poolC true [47, 59] [16] 0 0 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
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
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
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
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [30, 46] 0 1 (by decide))
  have Z5950 := (m.poolC false [57] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5979 := (m.poolC false [3, 24] [46] 0 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6177 := (m.poolC false [17, 23] [30] 0 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6187 := (m.poolC false [17, 27] [46] 0 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6296 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6361 := (m.poolC false [23, 33] [30] 0 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6367 := (m.poolC false [23, 34] [46] 0 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6381 := (m.poolC false [23, 43] [30] 0 0 (by decide))
  have Z6382 := (m.poolC false [23, 43] [30] 1 0 (by decide))
  have Z6383 := (m.poolC false [23, 43] [46] 0 0 (by decide))
  have Z6384 := (m.poolC false [23, 43] [46] 0 1 (by decide))
  have Z6385 := (m.poolC false [23, 45] [30] 0 0 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6473 := (m.poolC false [27, 43] [30] 0 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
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
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [20, 23, 40] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [23, 24, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [23, 34, 40] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [23, 40, 43] [] 0 0 (by decide))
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
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  intro h20 h24 h42 h82 h88 h90 h94 h100 h102 h104
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u26 := (R u90 Z1288 90)
  have u30 := (R u94 Z1500 94)
  have u36 := (R u100 Z1818 100)
  have u38 := (R u102 Z1924 102)
  have u40 := (R u104 Z2030 104)
  have u103 := (R u104 (R u102 (R u100 Z2057 100) 102) 104)
  have u112 := (R u104 (R u102 (R u100 Z2067 100) 102) 104)
  have u120 := (R u104 (R u102 (R u100 Z2068 100) 102) 104)
  have u72 := (R u104 (R u102 (R u100 Z2069 100) 102) 104)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s33920 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3458,Z6552,(R u1 Z3 1)⟩,⟨(R u15 Z732 15),(R Z4252 u20 20),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u104 (R u100 Z1855 100) 104),(R Z4983 u103 103),(R u104 (R u100 Z1855 100) 104),(R u104 (R u100 Z1855 100) 104)⟩,⟨(R u49 Z2719 49),(R Z5605 u120 120),(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨Z181,Z3668,Z6843,Z181⟩,⟨(R (R Z1017 u82 82) u88 88),(R Z4458 u120 120),(R (R Z1017 u82 82) u88 88),(R (R Z1017 u82 82) u88 88)⟩,⟨Z2134,Z5086,Z2134,Z2134⟩,⟨(R u113 Z2956 113),(R (R Z5839 u42 42) u112 112),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u65 Z437 65),Z3848,Z7165,(R u65 Z437 65)⟩,⟨(R u90 (R Z1338 u82 82) 90),(R Z4713 u112 112),(R u90 (R Z1338 u82 82) 90),(R u90 (R Z1338 u82 82) 90)⟩,⟨Z2295,(R (R Z5254 u20 20) u112 112),Z2295,Z2295⟩,⟨Z3100,(R (R Z6047 u24 24) u88 88),Z3100,Z3100⟩⟩,⟨⟨Z588,Z4057,(R (R Z7498 u24 24) u88 88),Z588⟩,⟨(R u94 (R u90 Z1537 90) 94),(R (R (R Z4876 u42 42) u72 72) u103 103),(R u94 (R u90 Z1537 90) 94),(R u94 (R u90 Z1537 90) 94)⟩,⟨(R u113 Z2535 113),(R (R Z5393 u103 103) u112 112),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u127 Z3250 127),Z6276,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3505,Z6608,(R u65 Z28 65)⟩,⟨(R u79 Z757 79),(R Z4288 u42 42),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R Z1893 u38 38),Z5011,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨Z2768,(R Z5659 u112 112),Z2768,Z2768⟩⟩,⟨⟨(R u65 Z227 65),Z3729,(R (R (R Z6903 u24 24) u82 82) u88 88),(R u65 Z227 65)⟩,⟨Z1070,(R Z4524 u103 103),Z1070,Z1070⟩,⟨Z2178,(R Z5145 u120 120),Z2178,Z2178⟩,⟨(R u90 Z2998 90),(R (R Z5857 u112 112) u120 120),(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨(R (R Z484 u26 26) u42 42),Z3881,(R (R (R Z7214 u24 24) u82 82) u88 88),(R (R Z484 u26 26) u42 42)⟩,⟨Z1392,(R (R Z4747 u72 72) u112 112),Z1392,Z1392⟩,⟨Z2348,(R (R Z5291 u20 20) u103 103),Z2348,Z2348⟩,⟨Z3123,(R (R Z6114 u24 24) u88 88),Z3123,Z3123⟩⟩,⟨⟨Z612,(R Z4110 u120 120),(R (R Z7529 u24 24) u88 88),Z612⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z4900 u72 72) u112 112),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2568 113),Z5411,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨(R u63 Z3267 63),(R (R Z6364 u24 24) u88 88),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3575,Z6688,(R u1 Z45 1)⟩,⟨Z811,Z4322,Z811,Z811⟩,⟨(R u104 (R u102 Z1964 102) 104),Z5046,(R u104 (R u102 Z1964 102) 104),(R u104 (R u102 Z1964 102) 104)⟩,⟨(R u63 Z2815 63),(R Z5732 u42 42),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u102 Z291 102),Z3764,Z6962,(R u102 Z291 102)⟩,⟨Z1148,(R (R Z4636 u103 103) u112 112),Z1148,Z1148⟩,⟨Z2199,Z5185,Z2199,Z2199⟩,⟨(R u63 Z3024 63),Z5950,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u90 Z505 90),(R (R Z3984 u20 20) u72 72),(R Z7285 u82 82),(R u90 Z505 90)⟩,⟨Z1429,(R (R (R Z4777 u20 20) u42 42) u72 72),Z1429,Z1429⟩,⟨Z2393,(R (R Z5308 u20 20) u112 112),Z2393,Z2393⟩,⟨(R u127 Z3166 127),Z6168,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z656 79),(R Z4164 u42 42),(R (R Z7562 u24 24) u88 88),(R u79 Z656 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z4921 u20 20),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2621 113),Z5452,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3323,(R (R Z6390 u24 24) u88 88),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3632,(R Z6752 u82 82),(R u65 Z117 65)⟩,⟨(R Z941 u20 20),(R Z4355 u112 112),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z2099,(R Z5067 u20 20),Z2099,Z2099⟩,⟨(R (R Z2885 u24 24) u40 40),Z5752,(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨Z354,Z3813,(R (R Z7068 u24 24) u88 88),Z354⟩,⟨(R u90 Z1262 90),(R Z4672 u42 42),(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨(R (R Z2263 u36 36) u42 42),(R Z5206 u20 20),(R (R Z2263 u36 36) u42 42),(R (R Z2263 u36 36) u42 42)⟩,⟨Z3071,Z5994,Z3071,Z3071⟩⟩,⟨⟨(R u79 Z551 79),(R (R Z4024 u42 42) u72 72),(R (R Z7402 u24 24) u88 88),(R u79 Z551 79)⟩,⟨(R Z1470 u30 30),(R (R Z4796 u72 72) u120 120),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u49 Z2511 49),(R Z5348 u112 112),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u94 Z3216 94),(R Z6215 u82 82),(R u94 Z3216 94),(R u94 Z3216 94)⟩⟩,⟨⟨(R Z696 u30 30),(R Z4211 u20 20),Z7679,(R Z696 u30 30)⟩,⟨(R Z1786 u36 36),(R Z4944 u103 103),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R (R Z2672 u20 20) u36 36),(R Z5492 u42 42),(R (R Z2672 u20 20) u36 36),(R (R Z2672 u20 20) u36 36)⟩,⟨Z3392,Z6459,Z3392,Z3392⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3464,Z6564,(R u1 Z8 1)⟩,⟨(R u79 Z742 79),Z4256,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u100 Z1859 100),(R Z4988 u120 120),(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨(R u113 Z2732 113),(R (R Z5634 u42 42) u112 112),(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R Z188 u72 72),Z3686,Z6847,(R Z188 u72 72)⟩,⟨(R Z1021 u88 88),Z4470,(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨Z2166,(R Z5094 u103 103),Z2166,Z2166⟩,⟨Z2966,(R (R Z5843 u42 42) u112 112),Z2966,Z2966⟩⟩,⟨⟨(R u65 Z447 65),Z3860,(R Z7196 u82 82),(R u65 Z447 65)⟩,⟨Z1355,(R Z4720 u112 112),Z1355,Z1355⟩,⟨Z2304,(R (R Z5261 u20 20) u42 42),Z2304,Z2304⟩,⟨Z3109,Z6064,Z3109,Z3109⟩⟩,⟨⟨Z595,Z4062,(R (R Z7503 u24 24) u88 88),Z595⟩,⟨(R u94 Z1541 94),(R (R (R Z4885 u42 42) u72 72) u112 112),(R u94 Z1541 94),(R u94 Z1541 94)⟩,⟨(R u113 Z2540 113),(R Z5398 u42 42),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u127 Z3254 127),(R (R Z6296 u24 24) u88 88),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3522,Z6619,(R u65 Z32 65)⟩,⟨(R u15 Z761 15),(R Z4298 u112 112),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u102 Z1906 102),(R Z5034 u103 103),(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R Z2778 u38 38),(R (R Z5690 u42 42) u120 120),(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨Z244,Z3735,Z6920,Z244⟩,⟨Z1075,(R Z4538 u112 112),Z1075,Z1075⟩,⟨Z2182,(R (R Z5168 u103 103) u112 112),Z2182,Z2182⟩,⟨(R u90 Z3004 90),Z5862,(R u90 Z3004 90),(R u90 Z3004 90)⟩⟩,⟨⟨(R u90 Z491 90),Z3885,(R Z7226 u82 82),(R u90 Z491 90)⟩,⟨Z1401,(R (R Z4751 u20 20) u72 72),Z1401,Z1401⟩,⟨Z2364,(R (R (R Z5295 u20 20) u42 42) u120 120),Z2364,Z2364⟩,⟨(R u63 Z3128 63),Z6123,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z616,Z4120,(R (R Z7537 u24 24) u88 88),Z616⟩,⟨(R (R Z1627 u24 24) u30 30),Z4905,(R (R Z1627 u24 24) u30 30),(R (R Z1627 u24 24) u30 30)⟩,⟨(R u113 Z2573 113),(R Z5415 u120 120),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨(R u63 Z3271 63),(R (R Z6371 u24 24) u88 88),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3591,Z6703,(R u65 Z66 65)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4328,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u102 Z1968 102),(R (R Z5051 u112 112) u120 120),(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R u63 Z2826 63),(R Z5736 u42 42),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u15 Z302 15),Z3771,Z6973,(R u15 Z302 15)⟩,⟨Z1167,(R Z4646 u103 103),Z1167,Z1167⟩,⟨Z2217,(R Z5191 u120 120),Z2217,Z2217⟩,⟨(R u63 Z3036 63),(R Z5962 u82 82),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u15 Z517 15),(R Z3988 u72 72),(R Z7289 u82 82),(R u15 Z517 15)⟩,⟨(R u90 Z1433 90),(R (R (R Z4781 u20 20) u72 72) u120 120),(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z5312 u20 20),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3185,(R (R (R Z6178 u24 24) u82 82) u88 88),Z3185,Z3185⟩⟩,⟨⟨(R u79 Z660 79),(R Z4176 u112 112),(R (R Z7566 u24 24) u88 88),(R u79 Z660 79)⟩,⟨(R (R (R Z1733 u36 36) u38 38) u42 42),(R (R Z4929 u20 20) u103 103),(R (R (R Z1733 u36 36) u38 38) u42 42),(R (R (R Z1733 u36 36) u38 38) u42 42)⟩,⟨(R u113 Z2632 113),(R Z5460 u112 112),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3327,(R (R Z6396 u24 24) u88 88),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3639,(R Z6762 u82 82),(R u65 Z130 65)⟩,⟨Z952,(R Z4359 u120 120),Z952,Z952⟩,⟨Z2109,(R Z5071 u20 20),Z2109,Z2109⟩,⟨(R u49 Z2920 49),(R (R (R Z5820 u42 42) u103 103) u120 120),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z3820,(R (R Z7090 u24 24) u88 88),(R (R Z378 u24 24) u40 40)⟩,⟨Z1277,(R Z4682 u120 120),Z1277,Z1277⟩,⟨(R (R Z2268 u36 36) u42 42),(R (R Z5218 u20 20) u112 112),(R (R Z2268 u36 36) u42 42),(R (R Z2268 u36 36) u42 42)⟩,⟨Z3080,Z6000,Z3080,Z3080⟩⟩,⟨⟨Z562,(R Z4032 u72 72),(R (R Z7407 u24 24) u88 88),Z562⟩,⟨(R u94 Z1481 94),(R Z4802 u72 72),(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨(R u49 Z2520 49),(R Z5356 u42 42),(R u49 Z2520 49),(R u49 Z2520 49)⟩,⟨(R u94 Z3223 94),(R Z6223 u82 82),(R u94 Z3223 94),(R u94 Z3223 94)⟩⟩,⟨⟨(R u94 Z705 94),(R Z4230 u20 20),Z7759,(R u94 Z705 94)⟩,⟨(R u100 Z1799 100),(R Z4948 u112 112),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u100 Z2683 100),(R Z5499 u112 112),(R u100 Z2683 100),(R u100 Z2683 100)⟩,⟨Z3412,Z6473,Z3412,Z3412⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3489,Z6580,(R u65 Z19 65)⟩,⟨(R u79 Z746 79),Z4268,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u104 (R u100 Z1863 100) 104),Z4996,(R u104 (R u100 Z1863 100) 104),(R u104 (R u100 Z1863 100) 104)⟩,⟨(R u113 Z2743 113),(R Z5639 u112 112),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u1 Z201 1),Z3703,(R Z6884 u82 82),(R u1 Z201 1)⟩,⟨Z1037,Z4496,Z1037,Z1037⟩,⟨Z2170,(R Z5098 u112 112),Z2170,Z2170⟩,⟨(R (R Z2988 u26 26) u42 42),(R (R (R Z5847 u42 42) u112 112) u120 120),(R (R Z2988 u26 26) u42 42),(R (R Z2988 u26 26) u42 42)⟩⟩,⟨⟨Z455,Z3866,(R (R (R Z7205 u24 24) u82 82) u88 88),Z455⟩,⟨Z1366,Z4732,Z1366,Z1366⟩,⟨Z2318,(R (R Z5265 u20 20) u120 120),Z2318,Z2318⟩,⟨Z3113,Z6080,Z3113,Z3113⟩⟩,⟨⟨Z603,Z4080,(R (R Z7510 u24 24) u88 88),Z603⟩,⟨(R u94 (R u90 Z1545 90) 94),(R (R Z4890 u72 72) u112 112),(R u94 (R u90 Z1545 90) 94),(R u94 (R u90 Z1545 90) 94)⟩,⟨(R u49 Z2544 49),(R Z5402 u42 42),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u127 Z3258 127),Z6348,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3542,Z6660,(R u1 Z37 1)⟩,⟨(R u15 Z765 15),(R Z4303 u120 120),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u104 (R u102 Z1953 102) 104),(R (R Z5038 u42 42) u112 112),(R u104 (R u102 Z1953 102) 104),(R u104 (R u102 Z1953 102) 104)⟩,⟨(R u102 Z2796 102),Z5697,(R u102 Z2796 102),(R u102 Z2796 102)⟩⟩,⟨⟨Z261,Z3746,(R (R Z6947 u24 24) u88 88),Z261⟩,⟨Z1086,Z4546,Z1086,Z1086⟩,⟨Z2187,(R Z5173 u42 42),Z2187,Z2187⟩,⟨Z3008,(R Z5867 u120 120),Z3008,Z3008⟩⟩,⟨⟨(R u90 Z497 90),(R Z3907 u20 20),(R Z7252 u82 82),(R u90 Z497 90)⟩,⟨(R u90 Z1421 90),(R (R Z4761 u42 42) u72 72),(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨(R u102 Z2379 102),(R (R Z5300 u20 20) u120 120),(R u102 Z2379 102),(R u102 Z2379 102)⟩,⟨(R u63 Z3140 63),Z6136,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u15 Z621 15),Z4128,(R (R Z7543 u24 24) u88 88),(R u15 Z621 15)⟩,⟨(R u94 Z1645 94),(R Z4913 u103 103),(R u94 Z1645 94),(R u94 Z1645 94)⟩,⟨(R u49 Z2595 49),(R Z5436 u42 42),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨(R u127 Z3291 127),(R (R Z6381 u24 24) u88 88),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨Z88,Z3613,(R (R Z6717 u24 24) u88 88),Z88⟩,⟨(R (R Z885 u20 20) u26 26),(R Z4342 u42 42),(R (R Z885 u20 20) u26 26),(R (R Z885 u20 20) u26 26)⟩,⟨Z1990,(R Z5055 u120 120),Z1990,Z1990⟩,⟨(R (R Z2855 u103 103) u120 120),Z5742,(R (R Z2855 u103 103) u120 120),(R (R Z2855 u103 103) u120 120)⟩⟩,⟨⟨(R u15 Z314 15),Z3794,Z6996,(R u15 Z314 15)⟩,⟨(R Z1177 u88 88),(R (R Z4657 u42 42) u112 112),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2238,(R Z5196 u20 20),Z2238,Z2238⟩,⟨(R u127 Z3050 127),(R (R Z5974 u24 24) u88 88),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u15 Z525 15),(R Z4000 u72 72),(R (R Z7293 u24 24) u88 88),(R u15 Z525 15)⟩,⟨Z1437,(R Z4786 u72 72),Z1437,Z1437⟩,⟨(R u127 (R u79 Z2446 79) 127),Z5321,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R Z3199 u30 30),(R Z6188 u82 82),(R Z3199 u30 30),(R Z3199 u30 30)⟩⟩,⟨⟨Z678,Z4188,Z7591,Z678⟩,⟨(R (R Z1737 u38 38) u42 42),(R (R Z4933 u20 20) u112 112),(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨(R u113 Z2636 113),(R (R Z5481 u42 42) u103 103),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3355,Z6412,Z3355,Z3355⟩⟩⟩,⟨⟨⟨Z152,Z3645,(R (R Z6796 u24 24) u88 88),Z152⟩,⟨Z965,Z4366,Z965,Z965⟩,⟨Z2115,Z5076,Z2115,Z2115⟩,⟨(R u49 Z2930 49),(R Z5826 u103 103),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u1 Z411 1),Z3828,(R (R Z7094 u24 24) u88 88),(R u1 Z411 1)⟩,⟨(R u90 Z1318 90),Z4692,(R u90 Z1318 90),(R u90 Z1318 90)⟩,⟨(R u100 Z2276 100),(R Z5236 u20 20),(R u100 Z2276 100),(R u100 Z2276 100)⟩,⟨Z3086,Z6019,Z3086,Z3086⟩⟩,⟨⟨Z574,(R (R Z4040 u72 72) u120 120),Z7430,Z574⟩,⟨(R u94 Z1528 94),(R Z4827 u72 72),(R u94 Z1528 94),(R u94 Z1528 94)⟩,⟨(R u113 Z2527 113),Z5361,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u63 Z3238 63),(R (R Z6238 u24 24) u88 88),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u94 Z713 94),(R (R Z4238 u20 20) u112 112),Z7763,(R u94 Z713 94)⟩,⟨(R u100 Z1846 100),Z4953,(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨(R u100 Z2693 100),(R Z5506 u120 120),(R u100 Z2693 100),(R u100 Z2693 100)⟩,⟨Z3418,Z6483,Z3418,Z3418⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3496,Z6591,(R u65 Z23 65)⟩,⟨(R u79 Z751 79),(R Z4282 u103 103),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1885,Z5006,Z1885,Z1885⟩,⟨Z2753,(R Z5649 u112 112),Z2753,Z2753⟩⟩,⟨⟨(R u1 Z213 1),Z3718,Z6893,(R u1 Z213 1)⟩,⟨Z1052,Z4508,Z1052,Z1052⟩,⟨Z2174,(R Z5120 u42 42),Z2174,Z2174⟩,⟨Z2992,(R (R Z5851 u42 42) u120 120),Z2992,Z2992⟩⟩,⟨⟨(R Z480 u26 26),Z3875,(R (R (R Z7210 u24 24) u82 82) u88 88),(R Z480 u26 26)⟩,⟨Z1382,(R Z4738 u72 72),Z1382,Z1382⟩,⟨Z2343,(R (R Z5286 u20 20) u103 103),Z2343,Z2343⟩,⟨Z3119,Z6095,Z3119,Z3119⟩⟩,⟨⟨Z607,Z4100,(R (R Z7525 u24 24) u88 88),Z607⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z4896 u72 72),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2548 49),Z5407,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨(R u127 Z3263 127),(R (R Z6356 u24 24) u88 88),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3559,Z6676,(R u1 Z41 1)⟩,⟨(R u79 Z785 79),Z4309,(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R u102 Z1957 102),Z5042,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨Z2806,(R (R Z5725 u42 42) u103 103),Z2806,Z2806⟩⟩,⟨⟨Z281,Z3760,(R (R Z6955 u24 24) u88 88),Z281⟩,⟨(R u94 Z1122 94),(R (R Z4624 u42 42) u103 103),(R u94 Z1122 94),(R u94 Z1122 94)⟩,⟨Z2192,(R Z5177 u42 42),Z2192,Z2192⟩,⟨Z3012,(R Z5871 u112 112),Z3012,Z3012⟩⟩,⟨⟨(R u90 Z501 90),(R Z3976 u72 72),(R Z7267 u82 82),(R u90 Z501 90)⟩,⟨Z1425,(R (R Z4769 u20 20) u72 72),Z1425,Z1425⟩,⟨(R u102 Z2383 102),(R (R Z5304 u20 20) u120 120),(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨(R u127 Z3162 127),Z6152,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u15 Z634 15),Z4144,(R (R Z7558 u24 24) u88 88),(R u15 Z634 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z4917 u112 112),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2606 49),(R Z5447 u42 42),(R u49 Z2606 49),(R u49 Z2606 49)⟩,⟨Z3317,(R (R Z6385 u24 24) u88 88),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3617,(R (R Z6734 u24 24) u88 88),(R u1 Z92 1)⟩,⟨(R Z889 u26 26),Z4350,(R Z889 u26 26),(R Z889 u26 26)⟩,⟨(R Z2002 u40 40),(R Z5060 u20 20),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R Z2881 u24 24),(R Z5748 u112 112),(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R u15 Z320 15),Z3800,(R Z7041 u82 82),(R u15 Z320 15)⟩,⟨Z1248,(R (R Z4662 u42 42) u120 120),Z1248,Z1248⟩,⟨Z2248,(R Z5202 u20 20),Z2248,Z2248⟩,⟨(R u127 Z3061 127),Z5980,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u79 Z543 79),(R Z4008 u72 72),(R (R Z7319 u24 24) u88 88),(R u79 Z543 79)⟩,⟨Z1445,(R (R Z4792 u42 42) u72 72),Z1445,Z1445⟩,⟨(R Z2478 u40 40),Z5325,(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨Z3208,(R Z6200 u82 82),Z3208,Z3208⟩⟩,⟨⟨(R Z692 u30 30),(R Z4192 u20 20),Z7647,(R Z692 u30 30)⟩,⟨Z1765,Z4937,Z1765,Z1765⟩,⟨Z2658,(R Z5488 u42 42),Z2658,Z2658⟩,⟨Z3373,Z6444,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R (R Z167 u20 20) u36 36),Z3661,(R (R Z6805 u24 24) u88 88),(R (R Z167 u20 20) u36 36)⟩,⟨Z1004,(R Z4444 u42 42),Z1004,Z1004⟩,⟨Z2125,Z5082,Z2125,Z2125⟩,⟨(R u113 Z2946 113),(R (R Z5833 u103 103) u112 112),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u1 Z421 1),Z3832,Z7128,(R u1 Z421 1)⟩,⟨(R u94 (R u90 Z1326 90) 94),Z4704,(R u94 (R u90 Z1326 90) 94),(R u94 (R u90 Z1326 90) 94)⟩,⟨(R u100 Z2283 100),(R (R Z5244 u20 20) u120 120),(R u100 Z2283 100),(R u100 Z2283 100)⟩,⟨Z3092,(R Z6036 u82 82),Z3092,Z3092⟩⟩,⟨⟨Z581,(R Z4048 u72 72),(R (R Z7491 u24 24) u88 88),Z581⟩,⟨(R u94 (R u90 Z1532 90) 94),(R Z4848 u72 72),(R u94 (R u90 Z1532 90) 94),(R u94 (R u90 Z1532 90) 94)⟩,⟨(R u113 Z2531 113),(R Z5369 u112 112),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u63 Z3244 63),Z6256,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨Z719,(R (R Z4242 u20 20) u120 120),Z7768,Z719⟩,⟨(R u104 (R u100 Z1850 100) 104),(R Z4962 u112 112),(R u104 (R u100 Z1850 100) 104),(R u104 (R u100 Z1850 100) 104)⟩,⟨(R u49 Z2706 49),Z5596,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3437,Z6539,Z3437,Z3437⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3460,Z6555,(R u1 Z4 1)⟩,⟨(R u15 Z735 15),Z4253,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u104 (R u100 Z1856 100) 104),(R Z4984 u42 42),(R u104 (R u100 Z1856 100) 104),(R u104 (R u100 Z1856 100) 104)⟩,⟨Z2724,Z5607,Z2724,Z2724⟩⟩,⟨⟨(R u100 Z182 100),Z3670,Z6844,(R u100 Z182 100)⟩,⟨(R (R Z1018 u82 82) u88 88),(R Z4460 u120 120),(R (R Z1018 u82 82) u88 88),(R (R Z1018 u82 82) u88 88)⟩,⟨Z2135,Z5087,Z2135,Z2135⟩,⟨(R u113 Z2958 113),(R (R Z5840 u42 42) u120 120),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u65 Z440 65),Z3849,Z7167,(R u65 Z440 65)⟩,⟨Z1341,(R Z4714 u112 112),Z1341,Z1341⟩,⟨Z2300,(R (R Z5255 u20 20) u120 120),Z2300,Z2300⟩,⟨Z3101,(R (R Z6048 u24 24) u88 88),Z3101,Z3101⟩⟩,⟨⟨Z590,Z4058,(R (R Z7499 u24 24) u88 88),Z590⟩,⟨(R u94 (R u90 Z1538 90) 94),(R (R (R Z4879 u72 72) u103 103) u112 112),(R u94 (R u90 Z1538 90) 94),(R u94 (R u90 Z1538 90) 94)⟩,⟨(R u113 Z2536 113),(R (R Z5394 u103 103) u120 120),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u127 Z3251 127),Z6280,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3506,Z6611,(R u65 Z29 65)⟩,⟨Z758,Z4292,Z758,Z758⟩,⟨(R Z1894 u38 38),(R (R Z5029 u42 42) u103 103),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R Z2774 u38 38),Z5661,(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨(R u65 Z232 65),Z3730,(R Z6904 u82 82),(R u65 Z232 65)⟩,⟨Z1071,(R Z4528 u42 42),Z1071,Z1071⟩,⟨Z2179,Z5146,Z2179,Z2179⟩,⟨(R u90 Z3001 90),(R Z5858 u112 112),(R u90 Z3001 90),(R u90 Z3001 90)⟩⟩,⟨⟨(R (R Z485 u26 26) u42 42),Z3882,(R Z7215 u82 82),(R (R Z485 u26 26) u42 42)⟩,⟨Z1393,(R (R Z4748 u72 72) u120 120),Z1393,Z1393⟩,⟨Z2351,(R (R Z5292 u20 20) u42 42),Z2351,Z2351⟩,⟨Z3124,(R (R Z6116 u24 24) u88 88),Z3124,Z3124⟩⟩,⟨⟨Z613,(R Z4112 u120 120),(R (R Z7530 u24 24) u88 88),Z613⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z4901 u72 72) u120 120),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2569 113),(R (R Z5412 u112 112) u120 120),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨(R u63 Z3268 63),(R (R Z6367 u24 24) u88 88),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3578,Z6691,(R u65 Z62 65)⟩,⟨(R u49 (R u1 Z821 1) 49),Z4325,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u104 (R u102 Z1965 102) 104),(R Z5047 u112 112),(R u104 (R u102 Z1965 102) 104),(R u104 (R u102 Z1965 102) 104)⟩,⟨(R u63 Z2820 63),(R Z5733 u42 42),(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨(R u102 Z293 102),Z3765,Z6965,(R u102 Z293 102)⟩,⟨(R Z1150 u24 24),(R (R Z4638 u103 103) u120 120),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨Z2205,(R (R Z5187 u112 112) u120 120),Z2205,Z2205⟩,⟨(R u63 Z3025 63),Z5954,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z507,(R Z3985 u72 72),(R Z7286 u82 82),Z507⟩,⟨Z1430,(R (R Z4778 u20 20) u72 72),Z1430,Z1430⟩,⟨(R Z2397 u112 112),(R (R Z5309 u20 20) u112 112),(R Z2397 u112 112),(R Z2397 u112 112)⟩,⟨Z3175,(R Z6172 u82 82),Z3175,Z3175⟩⟩,⟨⟨(R u79 Z657 79),Z4168,(R (R Z7563 u24 24) u88 88),(R u79 Z657 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z4922 u20 20),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2622 113),Z5453,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3324,(R (R Z6391 u24 24) u88 88),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3633,(R Z6754 u82 82),(R u65 Z118 65)⟩,⟨Z948,(R Z4356 u112 112),Z948,Z948⟩,⟨(R Z2104 u42 42),(R Z5068 u20 20),(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨Z2912,(R (R Z5817 u42 42) u103 103),Z2912,Z2912⟩⟩,⟨⟨Z364,Z3814,(R (R Z7082 u24 24) u88 88),Z364⟩,⟨(R u90 Z1264 90),Z4676,(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨(R (R Z2264 u36 36) u42 42),(R Z5207 u20 20),(R (R Z2264 u36 36) u42 42),(R (R Z2264 u36 36) u42 42)⟩,⟨Z3074,Z5995,Z3074,Z3074⟩⟩,⟨⟨(R u79 Z555 79),(R Z4026 u72 72),(R (R Z7403 u24 24) u88 88),(R u79 Z555 79)⟩,⟨(R Z1471 u30 30),(R Z4797 u72 72),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u49 Z2514 49),(R Z5349 u120 120),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u94 Z3218 94),(R Z6216 u82 82),(R u94 Z3218 94),(R u94 Z3218 94)⟩⟩,⟨⟨(R Z697 u30 30),(R Z4212 u20 20),Z7680,(R Z697 u30 30)⟩,⟨(R Z1787 u36 36),(R Z4945 u42 42),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R (R Z2673 u20 20) u36 36),(R Z5493 u42 42),(R (R Z2673 u20 20) u36 36),(R (R Z2673 u20 20) u36 36)⟩,⟨Z3395,Z6460,Z3395,Z3395⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3465,Z6568,(R u1 Z9 1)⟩,⟨(R u79 Z743 79),Z4264,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u100 Z1860 100),Z4989,(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨(R u113 Z2733 113),(R (R Z5635 u42 42) u120 120),(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨Z194,Z3688,Z6876,Z194⟩,⟨(R (R Z1022 u82 82) u88 88),Z4472,(R (R Z1022 u82 82) u88 88),(R (R Z1022 u82 82) u88 88)⟩,⟨Z2167,(R Z5095 u42 42),Z2167,Z2167⟩,⟨Z2976,(R (R Z5844 u42 42) u120 120),Z2976,Z2976⟩⟩,⟨⟨(R u65 Z449 65),Z3861,(R Z7197 u82 82),(R u65 Z449 65)⟩,⟨Z1356,(R Z4724 u120 120),Z1356,Z1356⟩,⟨Z2312,(R Z5262 u20 20),Z2312,Z2312⟩,⟨Z3110,Z6068,Z3110,Z3110⟩⟩,⟨⟨Z599,Z4072,(R (R Z7507 u24 24) u88 88),Z599⟩,⟨(R u94 Z1542 94),(R (R (R Z4886 u42 42) u72 72) u120 120),(R u94 Z1542 94),(R u94 Z1542 94)⟩,⟨Z2541,(R (R Z5399 u42 42) u112 112),Z2541,Z2541⟩,⟨(R u127 Z3255 127),Z6312,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3524,Z6623,(R u65 Z34 65)⟩,⟨(R u15 Z762 15),(R Z4300 u112 112),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R Z1923 u103 103),(R Z5035 u103 103),(R Z1923 u103 103),(R Z1923 u103 103)⟩,⟨(R Z2779 u38 38),(R Z5692 u42 42),(R Z2779 u38 38),(R Z2779 u38 38)⟩⟩,⟨⟨Z247,Z3739,Z6930,Z247⟩,⟨Z1076,(R Z4540 u112 112),Z1076,Z1076⟩,⟨Z2183,(R Z5170 u103 103),Z2183,Z2183⟩,⟨Z3005,(R (R Z5863 u112 112) u120 120),Z3005,Z3005⟩⟩,⟨⟨Z492,Z3886,(R Z7233 u82 82),Z492⟩,⟨Z1404,(R Z4752 u72 72),Z1404,Z1404⟩,⟨(R (R Z2369 u38 38) u42 42),(R (R Z5296 u20 20) u42 42),(R (R Z2369 u38 38) u42 42),(R (R Z2369 u38 38) u42 42)⟩,⟨(R u63 Z3136 63),Z6131,(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨Z617,Z4125,(R (R Z7538 u24 24) u88 88),Z617⟩,⟨(R (R Z1628 u24 24) u30 30),Z4906,(R (R Z1628 u24 24) u30 30),(R (R Z1628 u24 24) u30 30)⟩,⟨(R u113 Z2575 113),(R Z5416 u120 120),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨(R u63 Z3272 63),(R (R Z6372 u24 24) u88 88),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3593,Z6712,(R u65 Z68 65)⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z4338 u103 103),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u102 Z1969 102),(R Z5052 u112 112),(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨Z2829,(R Z5737 u42 42),Z2829,Z2829⟩⟩,⟨⟨(R u15 Z305 15),Z3773,Z6977,(R u15 Z305 15)⟩,⟨Z1168,(R Z4648 u103 103),Z1168,Z1168⟩,⟨Z2230,Z5192,Z2230,Z2230⟩,⟨(R u63 Z3037 63),(R Z5963 u82 82),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u15 Z518 15),(R Z3990 u72 72),(R Z7290 u82 82),(R u15 Z518 15)⟩,⟨(R u90 Z1434 90),(R (R Z4782 u20 20) u72 72),(R u90 Z1434 90),(R u90 Z1434 90)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z5315,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3188,(R (R (R Z6180 u24 24) u82 82) u88 88),Z3188,Z3188⟩⟩,⟨⟨Z669,(R Z4178 u120 120),Z7568,Z669⟩,⟨(R (R (R Z1734 u36 36) u38 38) u42 42),(R (R Z4930 u20 20) u42 42),(R (R (R Z1734 u36 36) u38 38) u42 42),(R (R (R Z1734 u36 36) u38 38) u42 42)⟩,⟨(R u113 Z2633 113),(R Z5461 u120 120),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3328,(R (R Z6398 u24 24) u88 88),Z3328,Z3328⟩⟩⟩,⟨⟨⟨Z139,Z3641,(R (R Z6779 u24 24) u88 88),Z139⟩,⟨Z960,(R Z4360 u120 120),Z960,Z960⟩,⟨Z2110,(R Z5072 u20 20),Z2110,Z2110⟩,⟨(R u49 Z2921 49),(R (R Z5821 u42 42) u103 103),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z3823,(R (R Z7091 u24 24) u88 88),(R (R Z379 u24 24) u40 40)⟩,⟨Z1287,(R Z4684 u120 120),Z1287,Z1287⟩,⟨(R u100 Z2270 100),(R Z5220 u20 20),(R u100 Z2270 100),(R u100 Z2270 100)⟩,⟨Z3082,Z6007,Z3082,Z3082⟩⟩,⟨⟨Z565,(R (R Z4034 u72 72) u112 112),(R (R Z7408 u24 24) u88 88),Z565⟩,⟨(R u94 Z1482 94),(R (R Z4806 u42 42) u72 72),(R u94 Z1482 94),(R u94 Z1482 94)⟩,⟨(R u49 Z2524 49),Z5357,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3224,(R Z6227 u82 82),Z3224,Z3224⟩⟩,⟨⟨(R u94 Z707 94),(R Z4232 u20 20),Z7760,(R u94 Z707 94)⟩,⟨(R u100 Z1800 100),(R Z4949 u120 120),(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u100 Z2687 100),(R (R Z5503 u112 112) u120 120),(R u100 Z2687 100),(R u100 Z2687 100)⟩,⟨Z3413,Z6474,Z3413,Z3413⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3491,Z6584,(R u65 Z20 65)⟩,⟨(R u79 Z747 79),Z4270,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u100 Z1864 100),Z5000,(R u100 Z1864 100),(R u100 Z1864 100)⟩,⟨(R u113 Z2744 113),Z5641,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3704,(R (R Z6887 u24 24) u88 88),(R u1 Z206 1)⟩,⟨Z1038,(R Z4498 u112 112),Z1038,Z1038⟩,⟨Z2171,(R Z5099 u120 120),Z2171,Z2171⟩,⟨(R (R Z2989 u26 26) u42 42),(R (R Z5848 u42 42) u112 112),(R (R Z2989 u26 26) u42 42),(R (R Z2989 u26 26) u42 42)⟩⟩,⟨⟨Z459,Z3868,(R (R (R Z7206 u24 24) u82 82) u88 88),Z459⟩,⟨Z1375,(R Z4733 u72 72),Z1375,Z1375⟩,⟨Z2319,(R Z5266 u20 20),Z2319,Z2319⟩,⟨Z3115,Z6084,Z3115,Z3115⟩⟩,⟨⟨Z604,(R Z4092 u103 103),(R (R Z7511 u24 24) u88 88),Z604⟩,⟨(R u94 Z1546 94),(R Z4892 u72 72),(R u94 Z1546 94),(R u94 Z1546 94)⟩,⟨(R u49 Z2545 49),(R Z5404 u112 112),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨(R u127 Z3259 127),(R (R Z6350 u24 24) u88 88),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3543,Z6668,(R u1 Z38 1)⟩,⟨(R u15 Z766 15),Z4305,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u104 (R u102 Z1954 102) 104),(R (R Z5039 u42 42) u120 120),(R u104 (R u102 Z1954 102) 104),(R u104 (R u102 Z1954 102) 104)⟩,⟨(R u102 Z2798 102),(R Z5699 u120 120),(R u102 Z2798 102),(R u102 Z2798 102)⟩⟩,⟨⟨(R Z269 u38 38),Z3756,(R (R Z6949 u24 24) u88 88),(R Z269 u38 38)⟩,⟨Z1095,Z4548,Z1095,Z1095⟩,⟨Z2188,(R (R Z5174 u42 42) u112 112),Z2188,Z2188⟩,⟨(R u90 Z3009 90),Z5868,(R u90 Z3009 90),(R u90 Z3009 90)⟩⟩,⟨⟨Z498,Z3930,(R Z7254 u82 82),Z498⟩,⟨(R u90 Z1422 90),(R (R Z4764 u72 72) u112 112),(R u90 Z1422 90),(R u90 Z1422 90)⟩,⟨Z2380,(R Z5301 u20 20),Z2380,Z2380⟩,⟨(R u127 Z3151 127),Z6139,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u15 Z622 15),Z4130,(R (R Z7545 u24 24) u88 88),(R u15 Z622 15)⟩,⟨(R Z1657 u88 88),(R Z4914 u42 42),(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u49 Z2596 49),(R Z5440 u120 120),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨(R u127 Z3294 127),(R (R Z6382 u24 24) u88 88),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3614,Z6719,(R u1 Z89 1)⟩,⟨(R (R Z886 u20 20) u26 26),(R Z4343 u42 42),(R (R Z886 u20 20) u26 26),(R (R Z886 u20 20) u26 26)⟩,⟨Z1996,Z5056,Z1996,Z1996⟩,⟨Z2860,(R Z5743 u112 112),Z2860,Z2860⟩⟩,⟨⟨(R u15 Z315 15),Z3795,Z6998,(R u15 Z315 15)⟩,⟨(R Z1179 u88 88),(R (R Z4659 u42 42) u112 112),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2240,(R Z5197 u20 20),Z2240,Z2240⟩,⟨(R u127 Z3051 127),(R (R Z5975 u24 24) u88 88),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u15 Z530 15),(R Z4002 u72 72),(R (R Z7310 u24 24) u88 88),(R u15 Z530 15)⟩,⟨Z1438,(R Z4787 u72 72),Z1438,Z1438⟩,⟨(R Z2475 u40 40),Z5322,(R Z2475 u40 40),(R Z2475 u40 40)⟩,⟨(R Z3200 u30 30),(R Z6195 u82 82),(R Z3200 u30 30),(R Z3200 u30 30)⟩⟩,⟨⟨Z680,(R Z4189 u20 20),Z7596,Z680⟩,⟨(R u102 (R u100 Z1749 100) 102),(R (R Z4934 u20 20) u120 120),(R u102 (R u100 Z1749 100) 102),(R u102 (R u100 Z1749 100) 102)⟩,⟨Z2645,(R (R Z5484 u103 103) u112 112),Z2645,Z2645⟩,⟨Z3357,Z6416,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3647,(R (R Z6801 u24 24) u88 88),(R Z163 u36 36)⟩,⟨Z966,Z4368,Z966,Z966⟩,⟨Z2116,Z5077,Z2116,Z2116⟩,⟨(R u49 Z2932 49),(R (R Z5828 u103 103) u112 112),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u1 Z414 1),Z3829,Z7102,(R u1 Z414 1)⟩,⟨(R u94 (R u90 Z1320 90) 94),(R Z4696 u112 112),(R u94 (R u90 Z1320 90) 94),(R u94 (R u90 Z1320 90) 94)⟩,⟨(R u100 Z2277 100),(R (R Z5239 u20 20) u103 103),(R u100 Z2277 100),(R u100 Z2277 100)⟩,⟨Z3087,Z6023,Z3087,Z3087⟩⟩,⟨⟨Z576,(R Z4042 u72 72),Z7432,Z576⟩,⟨(R u94 Z1529 94),(R (R Z4831 u42 42) u72 72),(R u94 Z1529 94),(R u94 Z1529 94)⟩,⟨(R u113 Z2528 113),Z5362,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u63 Z3239 63),(R (R Z6240 u24 24) u88 88),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u94 Z714 94),(R (R Z4239 u20 20) u112 112),Z7765,(R u94 Z714 94)⟩,⟨(R u100 Z1847 100),Z4955,(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨(R Z2695 u120 120),(R Z5507 u120 120),(R Z2695 u120 120),(R Z2695 u120 120)⟩,⟨Z3420,Z6492,Z3420,Z3420⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3498,Z6595,(R u65 Z24 65)⟩,⟨(R u79 Z752 79),(R Z4284 u103 103),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1886,(R Z5008 u112 112),Z1886,Z1886⟩,⟨Z2755,(R Z5650 u120 120),Z2755,Z2755⟩⟩,⟨⟨(R u65 Z221 65),Z3719,Z6896,(R u65 Z221 65)⟩,⟨Z1053,Z4510,Z1053,Z1053⟩,⟨Z2175,Z5125,Z2175,Z2175⟩,⟨Z2994,(R Z5852 u42 42),Z2994,Z2994⟩⟩,⟨⟨(R Z481 u42 42),Z3878,(R (R (R Z7211 u24 24) u82 82) u88 88),(R Z481 u42 42)⟩,⟨Z1388,(R Z4740 u72 72),Z1388,Z1388⟩,⟨Z2344,(R (R Z5287 u20 20) u103 103),Z2344,Z2344⟩,⟨Z3120,Z6100,Z3120,Z3120⟩⟩,⟨⟨Z608,Z4104,(R (R Z7526 u24 24) u88 88),Z608⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z4897 u72 72),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2549 49),(R Z5408 u112 112),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3264,(R (R Z6361 u24 24) u88 88),Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3560,Z6679,(R u1 Z42 1)⟩,⟨(R u79 Z787 79),Z4311,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u104 (R u102 Z1961 102) 104),(R Z5043 u112 112),(R u104 (R u102 Z1961 102) 104),(R u104 (R u102 Z1961 102) 104)⟩,⟨(R u63 Z2808 63),(R Z5726 u103 103),(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R u102 Z282 102),Z3761,(R (R Z6956 u24 24) u88 88),(R u102 Z282 102)⟩,⟨(R (R Z1125 u82 82) u88 88),(R Z4628 u103 103),(R (R Z1125 u82 82) u88 88),(R (R Z1125 u82 82) u88 88)⟩,⟨Z2193,(R Z5179 u112 112),Z2193,Z2193⟩,⟨Z3018,(R Z5872 u120 120),Z3018,Z3018⟩⟩,⟨⟨(R u90 Z502 90),(R Z3978 u72 72),(R Z7278 u82 82),(R u90 Z502 90)⟩,⟨Z1426,(R (R Z4772 u20 20) u72 72),Z1426,Z1426⟩,⟨Z2384,(R Z5305 u20 20),Z2384,Z2384⟩,⟨(R u127 Z3163 127),Z6155,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z645 79),Z4148,(R (R Z7559 u24 24) u88 88),(R u79 Z645 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z4918 u120 120),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2608 49),Z5449,(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3318,(R (R Z6386 u24 24) u88 88),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3618,Z6738,(R u1 Z104 1)⟩,⟨Z917,Z4352,Z917,Z917⟩,⟨Z2083,(R Z5062 u20 20),Z2083,Z2083⟩,⟨(R (R Z2882 u24 24) u40 40),(R Z5749 u112 112),(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩⟩,⟨⟨(R u79 Z340 79),Z3808,(R Z7043 u82 82),(R u79 Z340 79)⟩,⟨Z1254,(R (R Z4663 u42 42) u120 120),Z1254,Z1254⟩,⟨Z2249,(R Z5203 u20 20),Z2249,Z2249⟩,⟨(R u127 Z3062 127),Z5990,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 Z544 79),(R (R Z4018 u72 72) u103 103),(R (R Z7398 u24 24) u88 88),(R u79 Z544 79)⟩,⟨Z1447,(R Z4793 u72 72),Z1447,Z1447⟩,⟨(R Z2479 u40 40),Z5326,(R Z2479 u40 40),(R Z2479 u40 40)⟩,⟨(R u94 Z3210 94),(R Z6203 u82 82),(R u94 Z3210 94),(R u94 Z3210 94)⟩⟩,⟨⟨Z693,(R Z4194 u20 20),Z7648,Z693⟩,⟨Z1782,Z4939,Z1782,Z1782⟩,⟨(R Z2668 u36 36),(R Z5489 u42 42),(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3375,Z6448,Z3375,Z3375⟩⟩⟩,⟨⟨⟨Z175,Z3663,Z6824,Z175⟩,⟨Z1005,Z4446,Z1005,Z1005⟩,⟨Z2130,Z5083,Z2130,Z2130⟩,⟨(R u113 Z2952 113),(R (R Z5834 u103 103) u112 112),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u1 Z424 1),Z3842,Z7132,(R u1 Z424 1)⟩,⟨(R u94 (R u90 Z1327 90) 94),Z4708,(R u94 (R u90 Z1327 90) 94),(R u94 (R u90 Z1327 90) 94)⟩,⟨Z2284,(R Z5245 u20 20),Z2284,Z2284⟩,⟨Z3094,Z6040,Z3094,Z3094⟩⟩,⟨⟨Z584,Z4052,(R (R Z7495 u24 24) u88 88),Z584⟩,⟨(R u94 (R u90 Z1533 90) 94),(R (R Z4852 u42 42) u72 72),(R u94 (R u90 Z1533 90) 94),(R u94 (R u90 Z1533 90) 94)⟩,⟨(R u113 Z2532 113),(R Z5370 u120 120),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u63 Z3247 63),Z6260,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u15 Z726 15),(R (R Z4243 u20 20) u120 120),Z7792,(R u15 Z726 15)⟩,⟨(R u104 (R u100 Z1851 100) 104),Z4964,(R u104 (R u100 Z1851 100) 104),(R u104 (R u100 Z1851 100) 104)⟩,⟨(R u49 Z2707 49),(R Z5600 u103 103),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3451,Z6540,Z3451,Z3451⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3462,Z6559,(R u1 Z5 1)⟩,⟨(R u15 Z739 15),Z4254,(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R u104 (R u100 Z1857 100) 104),Z4985,(R u104 (R u100 Z1857 100) 104),(R u104 (R u100 Z1857 100) 104)⟩,⟨(R u113 Z2727 113),(R Z5630 u103 103),(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R u100 Z183 100),Z3680,Z6845,(R u100 Z183 100)⟩,⟨(R (R Z1019 u82 82) u88 88),Z4464,(R (R Z1019 u82 82) u88 88),(R (R Z1019 u82 82) u88 88)⟩,⟨Z2163,Z5090,Z2163,Z2163⟩,⟨Z2961,(R Z5841 u42 42),Z2961,Z2961⟩⟩,⟨⟨(R u65 Z441 65),Z3854,(R (R (R Z7174 u24 24) u82 82) u88 88),(R u65 Z441 65)⟩,⟨Z1343,(R Z4716 u112 112),Z1343,Z1343⟩,⟨Z2302,(R Z5256 u20 20),Z2302,Z2302⟩,⟨Z3106,Z6052,Z3106,Z3106⟩⟩,⟨⟨Z593,Z4059,(R (R Z7500 u24 24) u88 88),Z593⟩,⟨(R u94 (R u90 Z1539 90) 94),(R (R Z4883 u42 42) u72 72),(R u94 (R u90 Z1539 90) 94),(R u94 (R u90 Z1539 90) 94)⟩,⟨(R u113 Z2537 113),(R Z5395 u103 103),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u127 Z3252 127),Z6292,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3517,Z6612,(R u65 Z30 65)⟩,⟨(R u15 Z759 15),Z4295,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R Z1896 u38 38),(R Z5030 u103 103),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R Z2776 u38 38),(R Z5687 u42 42),(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨(R u65 Z237 65),Z3732,(R Z6905 u82 82),(R u65 Z237 65)⟩,⟨Z1072,Z4532,Z1072,Z1072⟩,⟨Z2180,(R (R Z5165 u42 42) u103 103),Z2180,Z2180⟩,⟨Z3002,(R Z5859 u112 112),Z3002,Z3002⟩⟩,⟨⟨(R u90 Z488 90),Z3883,(R Z7218 u82 82),(R u90 Z488 90)⟩,⟨Z1394,(R Z4749 u72 72),Z1394,Z1394⟩,⟨Z2352,(R (R Z5293 u20 20) u42 42),Z2352,Z2352⟩,⟨(R u63 Z3125 63),Z6119,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨Z614,Z4114,(R (R Z7533 u24 24) u88 88),Z614⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z4903 u72 72),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2570 113),(R Z5413 u112 112),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨(R u63 Z3269 63),(R (R Z6368 u24 24) u88 88),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3585,Z6695,(R u65 Z63 65)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4326,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u104 (R u102 Z1966 102) 104),Z5049,(R u104 (R u102 Z1966 102) 104),(R u104 (R u102 Z1966 102) 104)⟩,⟨(R u63 Z2821 63),(R (R Z5734 u42 42) u112 112),(R u63 Z2821 63),(R u63 Z2821 63)⟩⟩,⟨⟨(R Z294 u72 72),Z3767,Z6966,(R Z294 u72 72)⟩,⟨(R Z1153 u24 24),(R (R Z4640 u103 103) u120 120),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2212,(R Z5188 u112 112),Z2212,Z2212⟩,⟨(R u63 Z3030 63),Z5959,(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨Z512,(R Z3986 u72 72),(R Z7287 u82 82),Z512⟩,⟨(R u90 Z1431 90),(R (R Z4779 u20 20) u72 72),(R u90 Z1431 90),(R u90 Z1431 90)⟩,⟨Z2401,(R (R Z5310 u20 20) u120 120),Z2401,Z2401⟩,⟨Z3177,(R Z6176 u82 82),Z3177,Z3177⟩⟩,⟨⟨(R u79 Z658 79),Z4172,(R (R Z7564 u24 24) u88 88),(R u79 Z658 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z4924 u20 20),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2623 113),(R Z5456 u103 103),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3325,(R (R Z6392 u24 24) u88 88),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3635,(R Z6759 u82 82),(R u65 Z126 65)⟩,⟨Z949,(R Z4357 u120 120),Z949,Z949⟩,⟨(R Z2107 u42 42),(R (R Z5069 u20 20) u112 112),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u49 Z2914 49),(R (R Z5818 u42 42) u103 103),(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z3816,(R (R Z7083 u24 24) u88 88),(R (R Z376 u24 24) u40 40)⟩,⟨(R u90 Z1265 90),(R Z4678 u112 112),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨(R (R Z2266 u36 36) u42 42),(R (R Z5215 u20 20) u42 42),(R (R Z2266 u36 36) u42 42),(R (R Z2266 u36 36) u42 42)⟩,⟨Z3075,Z5996,Z3075,Z3075⟩⟩,⟨⟨(R u79 Z556 79),(R Z4028 u72 72),(R (R Z7405 u24 24) u88 88),(R u79 Z556 79)⟩,⟨(R u94 Z1478 94),(R Z4798 u72 72),(R u94 Z1478 94),(R u94 Z1478 94)⟩,⟨(R u49 Z2515 49),Z5350,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u94 Z3221 94),(R Z6219 u82 82),(R u94 Z3221 94),(R u94 Z3221 94)⟩⟩,⟨⟨Z702,(R (R Z4224 u20 20) u103 103),Z7683,Z702⟩,⟨(R Z1788 u36 36),Z4946,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u100 Z2681 100),(R Z5495 u112 112),(R u100 Z2681 100),(R u100 Z2681 100)⟩,⟨Z3397,Z6464,Z3397,Z3397⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3467,Z6571,(R u1 Z12 1)⟩,⟨(R u79 Z744 79),Z4265,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u104 (R u100 Z1861 100) 104),Z4990,(R u104 (R u100 Z1861 100) 104),(R u104 (R u100 Z1861 100) 104)⟩,⟨(R u113 Z2738 113),(R Z5636 u42 42),(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3697,Z6879,(R u1 Z195 1)⟩,⟨Z1023,(R Z4482 u103 103),Z1023,Z1023⟩,⟨Z2168,Z5096,Z2168,Z2168⟩,⟨(R Z2986 u42 42),(R Z5845 u42 42),(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨(R u65 Z450 65),Z3863,(R (R (R Z7202 u24 24) u82 82) u88 88),(R u65 Z450 65)⟩,⟨Z1361,(R Z4726 u120 120),Z1361,Z1361⟩,⟨Z2313,(R Z5263 u20 20),Z2313,Z2313⟩,⟨Z3111,Z6071,Z3111,Z3111⟩⟩,⟨⟨Z600,Z4076,(R (R Z7508 u24 24) u88 88),Z600⟩,⟨(R u94 (R u90 Z1543 90) 94),(R (R Z4887 u42 42) u72 72),(R u94 (R u90 Z1543 90) 94),(R u94 (R u90 Z1543 90) 94)⟩,⟨(R u49 Z2542 49),(R (R Z5400 u42 42) u120 120),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u127 Z3256 127),Z6332,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨Z35,Z3525,Z6628,Z35⟩,⟨(R u15 Z763 15),(R Z4301 u120 120),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u104 (R u102 Z1951 102) 104),(R Z5036 u42 42),(R u104 (R u102 Z1951 102) 104),(R u104 (R u102 Z1951 102) 104)⟩,⟨(R u102 Z2787 102),(R Z5694 u112 112),(R u102 Z2787 102),(R u102 Z2787 102)⟩⟩,⟨⟨Z249,Z3742,(R (R Z6932 u24 24) u88 88),Z249⟩,⟨Z1082,(R Z4542 u120 120),Z1082,Z1082⟩,⟨Z2184,(R Z5171 u103 103),Z2184,Z2184⟩,⟨(R u90 Z3006 90),(R Z5864 u112 112),(R u90 Z3006 90),(R u90 Z3006 90)⟩⟩,⟨⟨(R u90 Z495 90),Z3898,(R Z7234 u82 82),(R u90 Z495 90)⟩,⟨Z1413,(R Z4753 u72 72),Z1413,Z1413⟩,⟨(R (R Z2370 u38 38) u42 42),(R (R Z5297 u20 20) u42 42),(R (R Z2370 u38 38) u42 42),(R (R Z2370 u38 38) u42 42)⟩,⟨(R u63 Z3137 63),Z6132,(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨Z618,Z4126,(R (R Z7541 u24 24) u88 88),Z618⟩,⟨(R Z1629 u30 30),Z4908,(R Z1629 u30 30),(R Z1629 u30 30)⟩,⟨(R Z2593 u82 82),Z5417,(R Z2593 u82 82),(R Z2593 u82 82)⟩,⟨(R u63 Z3273 63),(R (R Z6378 u24 24) u88 88),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3595,Z6713,(R u65 Z70 65)⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z4340 u103 103),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u102 Z1975 102),(R Z5053 u112 112),(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R u127 Z2847 127),(R Z5739 u112 112),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u15 Z308 15),Z3774,Z6978,(R u15 Z308 15)⟩,⟨Z1174,(R Z4652 u42 42),Z1174,Z1174⟩,⟨Z2236,(R Z5193 u20 20),Z2236,Z2236⟩,⟨(R u127 Z3045 127),(R Z5964 u82 82),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u15 Z519 15),(R Z3992 u72 72),(R Z7291 u82 82),(R u15 Z519 15)⟩,⟨(R u90 Z1435 90),(R (R Z4783 u20 20) u72 72),(R u90 Z1435 90),(R u90 Z1435 90)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z5316,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3194,(R Z6184 u82 82),Z3194,Z3194⟩⟩,⟨⟨Z671,(R Z4180 u120 120),Z7569,Z671⟩,⟨(R (R Z1735 u36 36) u38 38),(R Z4931 u20 20),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u113 Z2634 113),Z5462,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3351,(R (R Z6399 u24 24) u88 88),Z3351,Z3351⟩⟩⟩,⟨⟨⟨Z141,Z3642,(R (R Z6793 u24 24) u88 88),Z141⟩,⟨Z961,Z4362,Z961,Z961⟩,⟨Z2112,Z5073,Z2112,Z2112⟩,⟨(R u49 Z2926 49),(R (R Z5822 u42 42) u103 103),(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨Z406,Z3826,(R (R Z7092 u24 24) u88 88),Z406⟩,⟨(R u94 (R u90 Z1315 90) 94),Z4686,(R u94 (R u90 Z1315 90) 94),(R u94 (R u90 Z1315 90) 94)⟩,⟨Z2271,(R Z5221 u20 20),Z2271,Z2271⟩,⟨Z3083,Z6008,Z3083,Z3083⟩⟩,⟨⟨Z567,(R (R Z4036 u72 72) u112 112),(R (R Z7409 u24 24) u88 88),Z567⟩,⟨Z1499,(R (R Z4809 u72 72) u112 112),Z1499,Z1499⟩,⟨(R u113 Z2525 113),(R Z5359 u112 112),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u63 Z3234 63),(R Z6228 u82 82),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z708,(R Z4236 u20 20),Z7761,Z708⟩,⟨(R Z1817 u103 103),Z4950,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2688,(R Z5504 u112 112),Z2688,Z2688⟩,⟨Z3415,Z6476,Z3415,Z3415⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3493,Z6587,(R u65 Z21 65)⟩,⟨(R u79 Z748 79),Z4271,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u100 Z1868 100),(R Z5004 u103 103),(R u100 Z1868 100),(R u100 Z1868 100)⟩,⟨(R u113 Z2745 113),Z5645,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u1 Z207 1),Z3706,Z6889,(R u1 Z207 1)⟩,⟨Z1046,(R Z4500 u112 112),Z1046,Z1046⟩,⟨Z2172,Z5100,Z2172,Z2172⟩,⟨(R (R Z2990 u26 26) u42 42),(R (R Z5849 u42 42) u112 112),(R (R Z2990 u26 26) u42 42),(R (R Z2990 u26 26) u42 42)⟩⟩,⟨⟨Z460,Z3873,(R (R (R Z7207 u24 24) u82 82) u88 88),Z460⟩,⟨Z1376,(R (R Z4734 u20 20) u72 72),Z1376,Z1376⟩,⟨Z2327,(R Z5267 u20 20),Z2327,Z2327⟩,⟨Z3117,Z6087,Z3117,Z3117⟩⟩,⟨⟨Z605,(R Z4096 u42 42),(R (R Z7522 u24 24) u88 88),Z605⟩,⟨(R u94 Z1550 94),(R Z4893 u72 72),(R u94 Z1550 94),(R u94 Z1550 94)⟩,⟨(R u49 Z2546 49),(R Z5405 u120 120),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u127 Z3260 127),(R (R Z6352 u24 24) u88 88),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3553,Z6672,(R u1 Z39 1)⟩,⟨(R u15 Z767 15),Z4307,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u102 Z1955 102),(R Z5040 u42 42),(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R u102 Z2799 102),(R Z5704 u112 112),(R u102 Z2799 102),(R u102 Z2799 102)⟩⟩,⟨⟨(R Z270 u38 38),Z3758,(R (R Z6950 u24 24) u88 88),(R Z270 u38 38)⟩,⟨(R u94 Z1110 94),Z4550,(R u94 Z1110 94),(R u94 Z1110 94)⟩,⟨Z2189,(R (R Z5175 u42 42) u120 120),Z2189,Z2189⟩,⟨(R u90 Z3010 90),(R (R Z5869 u112 112) u120 120),(R u90 Z3010 90),(R u90 Z3010 90)⟩⟩,⟨⟨(R u90 Z499 90),Z3954,(R Z7255 u82 82),(R u90 Z499 90)⟩,⟨(R u90 Z1423 90),(R Z4767 u72 72),(R u90 Z1423 90),(R u90 Z1423 90)⟩,⟨Z2381,(R Z5302 u20 20),Z2381,Z2381⟩,⟨(R u127 Z3152 127),Z6147,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u15 Z630 15),Z4132,(R (R Z7552 u24 24) u88 88),(R u15 Z630 15)⟩,⟨Z1659,Z4915,Z1659,Z1659⟩,⟨(R u49 Z2597 49),Z5441,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨(R u127 Z3297 127),(R (R Z6383 u24 24) u88 88),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3615,Z6726,(R u1 Z90 1)⟩,⟨(R Z887 u20 20),(R Z4344 u42 42),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R Z1998 u40 40),(R Z5057 u20 20),(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨Z2870,Z5745,Z2870,Z2870⟩⟩,⟨⟨(R u15 Z317 15),Z3797,(R (R (R Z7039 u24 24) u82 82) u88 88),(R u15 Z317 15)⟩,⟨(R Z1180 u88 88),(R (R Z4660 u42 42) u112 112),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2241,(R (R Z5200 u20 20) u103 103),Z2241,Z2241⟩,⟨(R u127 Z3056 127),(R (R Z5976 u24 24) u88 88),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4004 u72 72),(R (R Z7315 u24 24) u88 88),(R u15 Z531 15)⟩,⟨Z1439,(R Z4788 u72 72),Z1439,Z1439⟩,⟨(R Z2476 u40 40),(R Z5323 u112 112),(R Z2476 u40 40),(R Z2476 u40 40)⟩,⟨(R Z3201 u30 30),(R Z6196 u82 82),(R Z3201 u30 30),(R Z3201 u30 30)⟩⟩,⟨⟨Z686,(R Z4190 u20 20),Z7604,Z686⟩,⟨(R u102 (R u100 Z1751 100) 102),(R Z4935 u20 20),(R u102 (R u100 Z1751 100) 102),(R u102 (R u100 Z1751 100) 102)⟩,⟨Z2647,(R Z5486 u103 103),Z2647,Z2647⟩,⟨Z3359,Z6428,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z3649,(R (R Z6802 u24 24) u88 88),(R (R Z164 u20 20) u36 36)⟩,⟨Z967,Z4426,Z967,Z967⟩,⟨Z2119,(R Z5080 u103 103),Z2119,Z2119⟩,⟨(R u113 Z2940 113),(R Z5831 u103 103),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u1 Z415 1),Z3830,Z7108,(R u1 Z415 1)⟩,⟨(R u94 (R u90 Z1321 90) 94),(R Z4698 u120 120),(R u94 (R u90 Z1321 90) 94),(R u94 (R u90 Z1321 90) 94)⟩,⟨Z2278,(R (R Z5240 u20 20) u42 42),Z2278,Z2278⟩,⟨Z3088,Z6024,Z3088,Z3088⟩⟩,⟨⟨Z579,(R Z4044 u72 72),Z7483,Z579⟩,⟨(R u94 Z1530 94),(R Z4832 u72 72),(R u94 Z1530 94),(R u94 Z1530 94)⟩,⟨(R u113 Z2529 113),(R Z5365 u103 103),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u63 Z3241 63),Z6244,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u94 Z716 94),(R (R Z4240 u20 20) u112 112),Z7766,(R u94 Z716 94)⟩,⟨(R u100 Z1848 100),(R Z4959 u42 42),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨Z2700,Z5508,Z2700,Z2700⟩,⟨Z3432,Z6535,Z3432,Z3432⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3501,Z6596,(R u65 Z25 65)⟩,⟨(R u79 Z753 79),(R Z4285 u42 42),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1891,(R Z5009 u120 120),Z1891,Z1891⟩,⟨Z2764,Z5652,Z2764,Z2764⟩⟩,⟨⟨(R u65 Z225 65),Z3725,Z6897,(R u65 Z225 65)⟩,⟨Z1063,Z4512,Z1063,Z1063⟩,⟨Z2176,(R Z5141 u42 42),Z2176,Z2176⟩,⟨(R u90 Z2995 90),(R Z5853 u112 112),(R u90 Z2995 90),(R u90 Z2995 90)⟩⟩,⟨⟨(R (R Z482 u26 26) u42 42),Z3879,(R (R (R Z7212 u24 24) u82 82) u88 88),(R (R Z482 u26 26) u42 42)⟩,⟨Z1389,(R (R Z4744 u42 42) u72 72),Z1389,Z1389⟩,⟨Z2345,(R (R (R Z5288 u20 20) u103 103) u112 112),Z2345,Z2345⟩,⟨Z3121,(R Z6104 u82 82),Z3121,Z3121⟩⟩,⟨⟨Z609,(R Z4106 u112 112),(R (R Z7527 u24 24) u88 88),Z609⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R (R Z4898 u72 72) u112 112) u120 120),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2550 49),(R Z5409 u120 120),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨(R u63 Z3265 63),(R (R Z6362 u24 24) u88 88),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3561,Z6683,(R u1 Z43 1)⟩,⟨(R u79 Z790 79),Z4312,(R u79 Z790 79),(R u79 Z790 79)⟩,⟨(R u104 (R u102 Z1962 102) 104),(R Z5044 u120 120),(R u104 (R u102 Z1962 102) 104),(R u104 (R u102 Z1962 102) 104)⟩,⟨(R u63 Z2811 63),(R (R Z5728 u103 103) u112 112),(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R u102 Z283 102),Z3762,(R (R Z6957 u24 24) u88 88),(R u102 Z283 102)⟩,⟨Z1129,(R Z4632 u103 103),Z1129,Z1129⟩,⟨Z2197,Z5181,Z2197,Z2197⟩,⟨(R u63 Z3019 63),(R Z5886 u82 82),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨Z503,(R Z3980 u72 72),(R Z7283 u82 82),Z503⟩,⟨Z1427,(R (R Z4773 u20 20) u72 72),Z1427,Z1427⟩,⟨(R u102 Z2391 102),(R Z5306 u20 20),(R u102 Z2391 102),(R u102 Z2391 102)⟩,⟨(R u127 Z3164 127),Z6159,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z646 79),(R Z4158 u103 103),(R (R Z7560 u24 24) u88 88),(R u79 Z646 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z4919,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2609 49),(R Z5450 u112 112),(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3319,(R (R Z6387 u24 24) u88 88),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3619,Z6746,(R u65 Z115 65)⟩,⟨Z937,(R Z4353 u112 112),Z937,Z937⟩,⟨Z2095,(R (R Z5065 u20 20) u103 103),Z2095,Z2095⟩,⟨(R (R Z2883 u24 24) u40 40),(R Z5750 u120 120),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨(R u79 Z343 79),Z3810,(R Z7048 u82 82),(R u79 Z343 79)⟩,⟨(R Z1259 u26 26),(R (R Z4664 u42 42) u120 120),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2252,(R (R Z5204 u20 20) u112 112),Z2252,Z2252⟩,⟨(R u127 Z3063 127),Z5991,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 Z545 79),(R (R Z4020 u72 72) u103 103),(R (R Z7399 u24 24) u88 88),(R u79 Z545 79)⟩,⟨Z1465,(R Z4794 u72 72),Z1465,Z1465⟩,⟨(R u49 Z2509 49),Z5341,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u94 Z3212 94),(R Z6204 u82 82),(R u94 Z3212 94),(R u94 Z3212 94)⟩⟩,⟨⟨(R Z694 u30 30),(R Z4209 u20 20),Z7650,(R Z694 u30 30)⟩,⟨Z1783,Z4940,Z1783,Z1783⟩,⟨(R (R Z2670 u20 20) u36 36),(R (R Z5490 u42 42) u112 112),(R (R Z2670 u20 20) u36 36),(R (R Z2670 u20 20) u36 36)⟩,⟨Z3378,Z6455,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u100 Z176 100),Z3665,Z6827,(R u100 Z176 100)⟩,⟨Z1006,Z4448,Z1006,Z1006⟩,⟨Z2131,(R Z5084 u112 112),Z2131,Z2131⟩,⟨(R u113 Z2953 113),(R Z5837 u103 103),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u1 Z426 1),Z3843,Z7134,(R u1 Z426 1)⟩,⟨(R u90 Z1330 90),(R (R Z4710 u112 112) u120 120),(R u90 Z1330 90),(R u90 Z1330 90)⟩,⟨(R u100 Z2288 100),(R Z5246 u20 20),(R u100 Z2288 100),(R u100 Z2288 100)⟩,⟨Z3096,Z6042,Z3096,Z3096⟩⟩,⟨⟨Z585,(R Z4054 u20 20),(R (R Z7496 u24 24) u88 88),Z585⟩,⟨(R u94 Z1535 94),(R (R Z4855 u72 72) u112 112),(R u94 Z1535 94),(R u94 Z1535 94)⟩,⟨(R u113 Z2533 113),Z5371,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u127 Z3248 127),Z6264,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u15 Z728 15),(R (R Z4244 u20 20) u120 120),Z7849,(R u15 Z728 15)⟩,⟨(R u100 Z1853 100),Z4965,(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨(R u49 Z2712 49),(R Z5601 u42 42),(R u49 Z2712 49),(R u49 Z2712 49)⟩,⟨Z3452,Z6548,Z3452,Z3452⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3463,Z6563,(R u1 Z6 1)⟩,⟨(R u15 Z741 15),Z4255,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u100 Z1858 100),(R Z4987 u112 112),(R u100 Z1858 100),(R u100 Z1858 100)⟩,⟨(R u113 Z2731 113),(R Z5633 u42 42),(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R u100 Z187 100),Z3684,Z6846,(R u100 Z187 100)⟩,⟨(R Z1020 u82 82),Z4468,(R Z1020 u82 82),(R Z1020 u82 82)⟩,⟨Z2165,Z5091,Z2165,Z2165⟩,⟨Z2965,(R Z5842 u42 42),Z2965,Z2965⟩⟩,⟨⟨(R u65 Z446 65),Z3858,(R (R (R Z7188 u24 24) u82 82) u88 88),(R u65 Z446 65)⟩,⟨Z1344,(R Z4718 u112 112),Z1344,Z1344⟩,⟨Z2303,(R (R Z5260 u20 20) u103 103),Z2303,Z2303⟩,⟨Z3108,Z6063,Z3108,Z3108⟩⟩,⟨⟨Z594,Z4060,(R (R Z7502 u24 24) u88 88),Z594⟩,⟨(R u94 Z1540 94),(R (R Z4884 u42 42) u72 72),(R u94 Z1540 94),(R u94 Z1540 94)⟩,⟨(R u113 Z2538 113),(R Z5397 u42 42),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u127 Z3253 127),(R (R Z6294 u24 24) u88 88),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3521,Z6615,(R u65 Z31 65)⟩,⟨(R u15 Z760 15),Z4296,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u102 Z1905 102),(R (R Z5032 u103 103) u112 112),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R Z2777 u38 38),(R (R Z5689 u42 42) u112 112),(R Z2777 u38 38),(R Z2777 u38 38)⟩⟩,⟨⟨(R u65 Z239 65),Z3733,(R Z6912 u82 82),(R u65 Z239 65)⟩,⟨Z1074,Z4536,Z1074,Z1074⟩,⟨Z2181,(R Z5167 u103 103),Z2181,Z2181⟩,⟨Z3003,(R Z5860 u120 120),Z3003,Z3003⟩⟩,⟨⟨Z489,Z3884,(R Z7221 u82 82),Z489⟩,⟨Z1400,(R Z4750 u72 72),Z1400,Z1400⟩,⟨Z2358,(R (R (R Z5294 u20 20) u42 42) u112 112),Z2358,Z2358⟩,⟨(R u63 Z3127 63),Z6120,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z615,Z4116,(R (R Z7534 u24 24) u88 88),Z615⟩,⟨Z1606,(R Z4904 u20 20),Z1606,Z1606⟩,⟨(R u113 Z2572 113),(R Z5414 u112 112),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨(R u63 Z3270 63),(R (R Z6370 u24 24) u88 88),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3589,Z6696,(R u65 Z65 65)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4327,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u102 Z1967 102),Z5050,(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨(R u63 Z2824 63),(R (R Z5735 u42 42) u120 120),(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨Z300,Z3769,Z6969,Z300⟩,⟨(R Z1154 u24 24),(R Z4644 u103 103),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2214,(R Z5190 u120 120),Z2214,Z2214⟩,⟨(R u63 Z3031 63),Z5960,(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u15 Z513 15),(R Z3987 u72 72),(R Z7288 u82 82),(R u15 Z513 15)⟩,⟨(R u90 Z1432 90),(R (R (R Z4780 u20 20) u72 72) u112 112),(R u90 Z1432 90),(R u90 Z1432 90)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R (R Z5311 u20 20) u120 120),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3182,(R (R (R Z6177 u24 24) u82 82) u88 88),Z3182,Z3182⟩⟩,⟨⟨(R u79 Z659 79),(R Z4174 u112 112),(R (R Z7565 u24 24) u88 88),(R u79 Z659 79)⟩,⟨Z1712,(R Z4926 u20 20),Z1712,Z1712⟩,⟨(R u113 Z2624 113),(R Z5457 u42 42),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3326,(R (R Z6394 u24 24) u88 88),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3637,(R Z6760 u82 82),(R u65 Z128 65)⟩,⟨Z950,(R Z4358 u120 120),Z950,Z950⟩,⟨(R Z2108 u42 42),(R (R Z5070 u20 20) u120 120),(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u49 Z2917 49),(R (R (R Z5819 u42 42) u103 103) u112 112),(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z3817,(R (R Z7085 u24 24) u88 88),(R (R Z377 u24 24) u40 40)⟩,⟨(R u90 Z1267 90),(R Z4680 u112 112),(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨(R Z2267 u36 36),(R Z5217 u20 20),(R Z2267 u36 36),(R Z2267 u36 36)⟩,⟨Z3079,Z5999,Z3079,Z3079⟩⟩,⟨⟨(R u79 Z557 79),(R Z4030 u72 72),(R (R Z7406 u24 24) u88 88),(R u79 Z557 79)⟩,⟨(R u94 Z1480 94),(R Z4801 u72 72),(R u94 Z1480 94),(R u94 Z1480 94)⟩,⟨(R u49 Z2518 49),Z5351,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u94 Z3222 94),(R Z6220 u82 82),(R u94 Z3222 94),(R u94 Z3222 94)⟩⟩,⟨⟨(R u94 Z703 94),(R (R Z4228 u20 20) u42 42),Z7739,(R u94 Z703 94)⟩,⟨(R Z1789 u36 36),Z4947,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2682,Z5497,Z2682,Z2682⟩,⟨Z3399,Z6472,Z3399,Z3399⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3488,Z6572,(R u1 Z18 1)⟩,⟨(R u79 Z745 79),Z4267,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u104 (R u100 Z1862 100) 104),Z4991,(R u104 (R u100 Z1862 100) 104),(R u104 (R u100 Z1862 100) 104)⟩,⟨(R u113 Z2739 113),(R Z5637 u42 42),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3701,Z6883,(R u1 Z200 1)⟩,⟨Z1025,(R Z4488 u42 42),Z1025,Z1025⟩,⟨Z2169,Z5097,Z2169,Z2169⟩,⟨(R Z2987 u26 26),(R Z5846 u42 42),(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨(R u65 Z452 65),Z3864,(R (R (R Z7203 u24 24) u82 82) u88 88),(R u65 Z452 65)⟩,⟨Z1364,(R Z4728 u120 120),Z1364,Z1364⟩,⟨Z2315,(R (R Z5264 u20 20) u112 112),Z2315,Z2315⟩,⟨Z3112,Z6072,Z3112,Z3112⟩⟩,⟨⟨Z602,Z4078,(R (R Z7509 u24 24) u88 88),Z602⟩,⟨(R u94 (R u90 Z1544 90) 94),(R (R Z4888 u42 42) u72 72),(R u94 (R u90 Z1544 90) 94),(R u94 (R u90 Z1544 90) 94)⟩,⟨(R u49 Z2543 49),(R Z5401 u42 42),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u127 Z3257 127),Z6344,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3536,Z6656,(R u1 Z36 1)⟩,⟨(R u15 Z764 15),(R Z4302 u120 120),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u104 (R u102 Z1952 102) 104),(R Z5037 u42 42),(R u104 (R u102 Z1952 102) 104),(R u104 (R u102 Z1952 102) 104)⟩,⟨(R u102 Z2789 102),Z5696,(R u102 Z2789 102),(R u102 Z2789 102)⟩⟩,⟨⟨Z258,Z3745,(R (R Z6946 u24 24) u88 88),Z258⟩,⟨Z1083,(R Z4544 u120 120),Z1083,Z1083⟩,⟨Z2186,(R Z5172 u42 42),Z2186,Z2186⟩,⟨(R u90 Z3007 90),(R Z5865 u112 112),(R u90 Z3007 90),(R u90 Z3007 90)⟩⟩,⟨⟨Z496,Z3902,(R Z7236 u82 82),Z496⟩,⟨(R (R Z1418 u20 20) u26 26),(R Z4757 u72 72),(R (R Z1418 u20 20) u26 26),(R (R Z1418 u20 20) u26 26)⟩,⟨(R (R Z2373 u38 38) u42 42),(R (R Z5299 u20 20) u112 112),(R (R Z2373 u38 38) u42 42),(R (R Z2373 u38 38) u42 42)⟩,⟨(R u63 Z3138 63),Z6135,(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨(R u15 Z619 15),Z4127,(R (R Z7542 u24 24) u88 88),(R u15 Z619 15)⟩,⟨(R (R Z1630 u24 24) u30 30),Z4910,(R (R Z1630 u24 24) u30 30),(R (R Z1630 u24 24) u30 30)⟩,⟨Z2594,Z5432,Z2594,Z2594⟩,⟨(R u63 Z3274 63),(R (R Z6380 u24 24) u88 88),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3596,(R Z6714 u82 82),(R Z87 u82 82)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z4341 u42 42),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1989,(R Z5054 u120 120),Z1989,Z1989⟩,⟨(R u127 Z2850 127),Z5741,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u15 Z309 15),Z3793,Z6980,(R u15 Z309 15)⟩,⟨(R Z1176 u88 88),(R Z4656 u42 42),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2237,(R Z5195 u20 20),Z2237,Z2237⟩,⟨(R u127 Z3049 127),Z5968,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u15 Z524 15),(R Z3998 u72 72),(R Z7292 u82 82),(R u15 Z524 15)⟩,⟨(R u90 Z1436 90),(R Z4784 u72 72),(R u90 Z1436 90),(R u90 Z1436 90)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z5320 u42 42),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3198,(R Z6187 u82 82),Z3198,Z3198⟩⟩,⟨⟨Z676,Z4184,Z7588,Z676⟩,⟨(R (R Z1736 u36 36) u42 42),(R Z4932 u20 20),(R (R Z1736 u36 36) u42 42),(R (R Z1736 u36 36) u42 42)⟩,⟨(R u113 Z2635 113),Z5463,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3352,(R (R Z6400 u24 24) u88 88),Z3352,Z3352⟩⟩⟩,⟨⟨⟨Z146,Z3644,(R (R Z6794 u24 24) u88 88),Z146⟩,⟨Z964,Z4364,Z964,Z964⟩,⟨Z2113,Z5075,Z2113,Z2113⟩,⟨(R u49 Z2927 49),(R (R Z5824 u103 103) u112 112),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u1 Z408 1),Z3827,(R (R Z7093 u24 24) u88 88),(R u1 Z408 1)⟩,⟨(R u90 Z1317 90),Z4688,(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨Z2272,(R Z5235 u20 20),Z2272,Z2272⟩,⟨Z3085,Z6015,Z3085,Z3085⟩⟩,⟨⟨Z569,(R (R Z4038 u72 72) u120 120),(R (R Z7410 u24 24) u88 88),Z569⟩,⟨(R u94 (R u90 Z1527 90) 94),(R Z4812 u72 72),(R u94 (R u90 Z1527 90) 94),(R u94 (R u90 Z1527 90) 94)⟩,⟨(R u113 Z2526 113),(R Z5360 u120 120),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u63 Z3235 63),(R Z6232 u82 82),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u94 Z711 94),(R (R Z4237 u20 20) u112 112),Z7762,(R u94 Z711 94)⟩,⟨(R u104 (R u100 Z1845 100) 104),Z4951,(R u104 (R u100 Z1845 100) 104),(R u104 (R u100 Z1845 100) 104)⟩,⟨(R u100 Z2689 100),(R Z5505 u112 112),(R u100 Z2689 100),(R u100 Z2689 100)⟩,⟨Z3417,Z6480,Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3495,Z6588,(R u65 Z22 65)⟩,⟨(R u79 Z750 79),Z4272,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1871,(R Z5005 u42 42),Z1871,Z1871⟩,⟨Z2750,(R Z5648 u112 112),Z2750,Z2750⟩⟩,⟨⟨(R u1 Z211 1),Z3716,Z6891,(R u1 Z211 1)⟩,⟨Z1048,(R Z4502 u120 120),Z1048,Z1048⟩,⟨Z2173,Z5116,Z2173,Z2173⟩,⟨(R (R Z2991 u26 26) u42 42),(R (R Z5850 u42 42) u120 120),(R (R Z2991 u26 26) u42 42),(R (R Z2991 u26 26) u42 42)⟩⟩,⟨⟨Z470,Z3874,(R (R (R Z7209 u24 24) u82 82) u88 88),Z470⟩,⟨Z1381,(R Z4735 u72 72),Z1381,Z1381⟩,⟨Z2342,(R (R (R Z5285 u20 20) u42 42) u103 103),Z2342,Z2342⟩,⟨Z3118,Z6088,Z3118,Z3118⟩⟩,⟨⟨Z606,Z4098,(R (R Z7523 u24 24) u88 88),Z606⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z4894 u72 72) u112 112),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2547 49),Z5406,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨(R u127 Z3261 127),(R (R Z6354 u24 24) u88 88),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3555,Z6675,(R u1 Z40 1)⟩,⟨(R u15 Z768 15),Z4308,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u102 Z1956 102),(R Z5041 u42 42),(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R Z2801 u120 120),Z5707,(R Z2801 u120 120),(R Z2801 u120 120)⟩⟩,⟨⟨(R Z272 u38 38),Z3759,(R (R Z6954 u24 24) u88 88),(R Z272 u38 38)⟩,⟨(R u94 Z1111 94),Z4552,(R u94 Z1111 94),(R u94 Z1111 94)⟩,⟨Z2191,(R Z5176 u42 42),Z2191,Z2191⟩,⟨(R u90 Z3011 90),(R (R Z5870 u112 112) u120 120),(R u90 Z3011 90),(R u90 Z3011 90)⟩⟩,⟨⟨Z500,Z3970,(R Z7256 u82 82),Z500⟩,⟨(R u90 Z1424 90),(R (R Z4768 u20 20) u72 72),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R u102 Z2382 102),(R (R Z5303 u20 20) u112 112),(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨(R u127 Z3153 127),Z6148,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u15 Z632 15),Z4140,(R (R Z7557 u24 24) u88 88),(R u15 Z632 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z4916,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2598 49),Z5443,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨(R (R Z3316 u112 112) u120 120),(R (R Z6384 u24 24) u88 88),(R (R Z3316 u112 112) u120 120),(R (R Z3316 u112 112) u120 120)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3616,(R Z6731 u82 82),(R u1 Z91 1)⟩,⟨(R (R Z888 u20 20) u26 26),Z4346,(R (R Z888 u20 20) u26 26),(R (R Z888 u20 20) u26 26)⟩,⟨(R Z2001 u40 40),(R Z5058 u20 20),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R Z2880 u40 40),(R (R Z5747 u112 112) u120 120),(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨(R u15 Z318 15),Z3799,(R Z7040 u82 82),(R u15 Z318 15)⟩,⟨Z1235,(R (R Z4661 u42 42) u120 120),Z1235,Z1235⟩,⟨Z2242,(R (R Z5201 u20 20) u42 42),Z2242,Z2242⟩,⟨(R u127 Z3057 127),Z5979,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u79 Z539 79),(R Z4006 u72 72),(R (R Z7318 u24 24) u88 88),(R u79 Z539 79)⟩,⟨Z1440,(R (R Z4791 u72 72) u103 103),Z1440,Z1440⟩,⟨Z2477,(R Z5324 u120 120),Z2477,Z2477⟩,⟨(R Z3203 u30 30),(R Z6199 u82 82),(R Z3203 u30 30),(R Z3203 u30 30)⟩⟩,⟨⟨Z689,(R Z4191 u20 20),Z7618,Z689⟩,⟨(R u102 Z1755 102),(R Z4936 u20 20),(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨Z2652,(R Z5487 u103 103),Z2652,Z2652⟩,⟨Z3372,Z6432,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),Z3651,(R (R Z6804 u24 24) u88 88),(R (R Z165 u20 20) u36 36)⟩,⟨Z969,Z4428,Z969,Z969⟩,⟨Z2121,(R Z5081 u42 42),Z2121,Z2121⟩,⟨(R u113 Z2943 113),(R (R (R Z5832 u103 103) u112 112) u120 120),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u1 Z420 1),Z3831,Z7116,(R u1 Z420 1)⟩,⟨(R u90 Z1324 90),(R Z4700 u120 120),(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨(R u100 Z2282 100),(R (R Z5243 u20 20) u112 112),(R u100 Z2282 100),(R u100 Z2282 100)⟩,⟨Z3091,Z6028,Z3091,Z3091⟩⟩,⟨⟨Z580,(R Z4046 u72 72),(R (R Z7489 u24 24) u88 88),Z580⟩,⟨(R u94 (R u90 Z1531 90) 94),(R Z4836 u72 72),(R u94 (R u90 Z1531 90) 94),(R u94 (R u90 Z1531 90) 94)⟩,⟨(R u113 Z2530 113),(R Z5366 u42 42),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u63 Z3242 63),Z6248,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u94 Z717 94),(R (R Z4241 u20 20) u120 120),Z7767,(R u94 Z717 94)⟩,⟨(R u104 (R u100 Z1849 100) 104),Z4960,(R u104 (R u100 Z1849 100) 104),(R u104 (R u100 Z1849 100) 104)⟩,⟨(R u49 Z2701 49),Z5587,(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3434,Z6536,Z3434,Z3434⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3503,Z6600,(R u65 Z27 65)⟩,⟨(R u79 Z755 79),(R Z4287 u42 42),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R Z1892 u38 38),Z5010,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨Z2766,(R Z5656 u42 42),Z2766,Z2766⟩⟩,⟨⟨(R u65 Z226 65),Z3726,Z6898,(R u65 Z226 65)⟩,⟨Z1065,(R Z4522 u103 103),Z1065,Z1065⟩,⟨Z2177,(R Z5144 u112 112),Z2177,Z2177⟩,⟨Z2997,Z5855,Z2997,Z2997⟩⟩,⟨⟨(R (R Z483 u26 26) u42 42),Z3880,(R (R (R Z7213 u24 24) u82 82) u88 88),(R (R Z483 u26 26) u42 42)⟩,⟨Z1390,(R Z4745 u72 72),Z1390,Z1390⟩,⟨Z2347,(R (R Z5290 u20 20) u103 103),Z2347,Z2347⟩,⟨Z3122,Z6108,Z3122,Z3122⟩⟩,⟨⟨Z611,(R Z4108 u112 112),(R (R Z7528 u24 24) u88 88),Z611⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R Z4899 u72 72) u112 112),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2551 49),Z5410,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨(R u63 Z3266 63),(R (R Z6363 u24 24) u88 88),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3572,Z6684,(R u1 Z44 1)⟩,⟨(R (R Z810 u72 72) u112 112),Z4318,(R (R Z810 u72 72) u112 112),(R (R Z810 u72 72) u112 112)⟩,⟨(R u104 (R u102 Z1963 102) 104),Z5045,(R u104 (R u102 Z1963 102) 104),(R u104 (R u102 Z1963 102) 104)⟩,⟨(R u63 Z2814 63),(R Z5730 u103 103),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨Z290,Z3763,(R (R Z6958 u24 24) u88 88),Z290⟩,⟨Z1145,(R (R Z4634 u103 103) u112 112),Z1145,Z1145⟩,⟨Z2198,(R Z5184 u120 120),Z2198,Z2198⟩,⟨(R u63 Z3023 63),Z5922,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u90 Z504 90),(R (R Z3982 u20 20) u72 72),(R Z7284 u82 82),(R u90 Z504 90)⟩,⟨Z1428,(R (R (R Z4776 u20 20) u72 72) u103 103),Z1428,Z1428⟩,⟨(R u102 Z2392 102),(R (R (R Z5307 u20 20) u112 112) u120 120),(R u102 Z2392 102),(R u102 Z2392 102)⟩,⟨(R u127 Z3165 127),Z6164,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z648 79),(R Z4160 u103 103),(R (R Z7561 u24 24) u88 88),(R u79 Z648 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z4920,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2610 49),(R Z5451 u120 120),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3320,(R (R Z6388 u24 24) u88 88),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3620,(R (R (R Z6750 u24 24) u82 82) u88 88),(R u65 Z116 65)⟩,⟨(R Z940 u20 20),(R Z4354 u112 112),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z2096,(R (R Z5066 u20 20) u42 42),Z2096,Z2096⟩,⟨(R (R Z2884 u24 24) u40 40),(R Z5751 u120 120),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z3811,(R (R Z7054 u24 24) u88 88),(R (R Z349 u72 72) u103 103)⟩,⟨(R Z1260 u26 26),(R Z4668 u42 42),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2261,(R (R Z5205 u20 20) u120 120),Z2261,Z2261⟩,⟨Z3068,Z5992,Z3068,Z3068⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z4022 u42 42) u72 72),(R (R Z7401 u24 24) u88 88),(R u79 Z550 79)⟩,⟨Z1467,(R (R Z4795 u72 72) u112 112),Z1467,Z1467⟩,⟨(R u49 Z2510 49),(R Z5345 u42 42),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3214,(R Z6212 u82 82),Z3214,Z3214⟩⟩,⟨⟨(R Z695 u30 30),(R Z4210 u20 20),Z7655,(R Z695 u30 30)⟩,⟨Z1785,Z4941,Z1785,Z1785⟩,⟨(R (R Z2671 u20 20) u36 36),(R (R Z5491 u42 42) u120 120),(R (R Z2671 u20 20) u36 36),(R (R Z2671 u20 20) u36 36)⟩,⟨Z3380,Z6456,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u100 Z177 100),Z3666,Z6839,(R u100 Z177 100)⟩,⟨Z1016,(R Z4456 u112 112),Z1016,Z1016⟩,⟨Z2133,(R Z5085 u120 120),Z2133,Z2133⟩,⟨(R u113 Z2955 113),(R Z5838 u42 42),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u65 Z434 65),Z3847,Z7149,(R u65 Z434 65)⟩,⟨(R u94 (R u90 Z1333 90) 94),(R (R Z4712 u112 112) u120 120),(R u94 (R u90 Z1333 90) 94),(R u94 (R u90 Z1333 90) 94)⟩,⟨(R Z2291 u112 112),(R Z5247 u20 20),(R Z2291 u112 112),(R Z2291 u112 112)⟩,⟨Z3099,(R (R Z6046 u24 24) u88 88),Z3099,Z3099⟩⟩,⟨⟨Z587,(R Z4056 u20 20),(R (R Z7497 u24 24) u88 88),Z587⟩,⟨(R u94 Z1536 94),(R Z4857 u72 72),(R u94 Z1536 94),(R u94 Z1536 94)⟩,⟨(R u113 Z2534 113),(R (R Z5390 u42 42) u103 103),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u127 Z3249 127),Z6272,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u15 Z730 15),(R Z4246 u20 20),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u100 Z1854 100),Z4979,(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R u49 Z2717 49),(R Z5604 u112 112),(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3456,Z6551,Z3456,Z3456⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33920 ok33920)
