import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H3_R1_H1_R1_H3_R1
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
private def s26720 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 123154966773776) (lf 57349) (lf 57349)) (node (lf 11275640964) (lf 134153237331976) (lf 11275640964) (lf 11275640964)) (node (lf 16577650899) (lf 81373255860236) (lf 16577650899) (lf 16577650899)) (lf 1153058410315284664)) (node (node (lf 1155085) (lf 102265856147496) (lf 1155085) (lf 1155085)) (node (lf 131403384938639) (lf 860280998322323492) (lf 131403384938639) (lf 131403384938639)) (node (lf 139103053717661) (lf 93469494558756) (lf 139103053717661) (lf 139103053717661)) (lf 1827007)) (node (node (lf 10182981046450943836164) (lf 131954281152576) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1116998273120665752) (lf 15838576703) (lf 1116998273120665752) (lf 1116998273120665752)) (node (lf 66528037642281) (lf 129754318340146) (lf 66528037642281) (lf 66528037642281)) (lf 3457325)) (node (node (lf 51129237020685) (lf 138552693194836) (lf 51129237020685) (lf 51129237020685)) (node (lf 43435743043599) (lf 1062960575552520266) (lf 43435743043599) (lf 43435743043599)) (lf 8255332435) (lf 3514795))) (node (node (node (lf 2483101701) (lf 8264898033328603856920) (lf 2483101701) (lf 2483101701)) (node (lf 100616656707719) (lf 828739303625916428) (lf 100616656707719) (lf 100616656707719)) (node (lf 15101239449) (lf 111060070252556) (lf 15101239449) (lf 15101239449)) (lf 16846250171)) (node (node (lf 5301723143) (lf 8043645199630836695080) (lf 5301723143) (lf 5301723143)) (node (lf 133053122240658) (lf 945846088077295652) (lf 133053122240658) (lf 133053122240658)) (node (lf 1843297) (lf 8707691955289546227748) (lf 1843297) (lf 1843297)) (lf 17249018097)) (node (node (lf 5838659603) (lf 123159530176596) (lf 5838659603) (lf 5838659603)) (node (lf 12886425756) (lf 1062954527366152242) (lf 12886425756) (lf 12886425756)) (node (lf 15906726059) (lf 16375513156) (lf 15906726059) (lf 15906726059)) (lf 3522875)) (node (node (lf 8117288054694580748428) (lf 8265105228598277226574) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1728595) (lf 1099008064269221996) (lf 1728595) (lf 1728595)) (lf 112434676557187077582389332) (lf 3457393))) (node (node (node (lf 2617368583) (lf 119856968712216) (lf 2617368583) (lf 2617368583)) (node (lf 31338833158153) (lf 1062954524816015372) (lf 31338833158153) (lf 31338833158153)) (node (lf 138003542139083) (lf 1098955282677825548) (lf 138003542139083) (lf 138003542139083)) (lf 16980599021)) (node (node (lf 1224996691971784716) (lf 9150593959243499175976) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 135801968320663) (lf 1004413778718703654) (lf 135801968320663) (lf 135801968320663)) (node (lf 1892581) (lf 115459861659686) (lf 1892581) (lf 1892581)) (lf 3293449)) (node (node (lf 10330320810210796666888) (lf 123157516910646) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 1441187619047669792) (lf 1099000916973879352) (lf 1441187619047669792) (lf 1441187619047669792)) (node (lf 131957302051044) (lf 16375513192) (lf 131957302051044) (lf 131957302051044)) (lf 3211591)) (node (node (lf 1564827) (lf 76972189384712) (lf 1564827) (lf 1564827)) (node (lf 1089988771796639890) (lf 828752495148040200) (lf 1089988771796639890) (lf 1089988771796639890)) (lf 1117027414004498644) (lf 3187075))) (node (node (node (lf 1812045835) (lf 123155772080156) (lf 1812045835) (lf 1812045835)) (node (lf 128654538793098) (lf 105013293137940) (lf 128654538793098) (lf 128654538793098)) (node (lf 51133398294557) (lf 120956211920916) (lf 51133398294557) (lf 51133398294557)) (lf 909407)) (node (node (lf 10403094675) (lf 102266795671606) (lf 10403094675) (lf 10403094675)) (node (lf 66524279021593) (lf 778308) (lf 66524279021593) (lf 66524279021593)) (node (lf 7852564517) (lf 120957688315946) (lf 7852564517) (lf 7852564517)) (lf 3473693)) (node (node (lf 6107389979) (lf 8265096213702441074752) (lf 6107389979) (lf 6107389979)) (node (lf 1468229559387742214) (lf 134153237332036) (lf 1468229559387742214) (lf 1468229559387742214)) (node (lf 16040911055) (lf 990907373722501202) (lf 16040911055) (lf 16040911055)) (lf 3408215)) (node (node (lf 6509830161) (lf 12818350088) (lf 6509830161) (lf 6509830161)) (node (lf 16443416787) (lf 851976) (lf 16443416787) (lf 16443416787)) (lf 16577650871) (lf 83572547584016)))) (node (node (node (node (lf 155659) (lf 8265006115321614434320) (lf 155659) (lf 155659)) (node (lf 15302172804) (lf 1004384090159480844) (lf 15302172804) (lf 15302172804)) (node (lf 1108007568553951382) (lf 738667309400621068) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 8389615707)) (node (node (lf 86321394720907) (lf 116559507521576) (lf 86321394720907) (lf 86321394720907)) (node (lf 1071961176664227982) (lf 1004400584444756004) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1135030266232520860) (lf 765702103586127908) (lf 1135030266232520860) (lf 1135030266232520860)) (lf 8658067553)) (node (node (lf 86321931657349) (lf 1736788) (lf 86321931657349) (lf 86321931657349)) (node (lf 12550824107) (lf 16375513151) (lf 12550824107) (lf 12550824107)) (node (lf 13282196226605860044840) (lf 111063023042616) (lf 13282196226605860044840) (lf 13282196226605860044840)) (lf 3506479)) (node (node (lf 10537361557) (lf 123159932829786) (lf 10537361557) (lf 10537361557)) (node (lf 16040714383) (lf 990907373118521426) (lf 16040714383) (lf 16040714383)) (lf 16846332147) (lf 3309923))) (node (node (node (lf 4630618117) (lf 105563317338136) (lf 4630618117) (lf 4630618117)) (node (lf 819750800968704134) (lf 122604942295052) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 1843353) (lf 129751768203276) (lf 1843353) (lf 1843353)) (lf 68727732084845)) (node (node (lf 11745239183) (lf 113260972589096) (lf 11745239183) (lf 11745239183)) (node (lf 31339772796967) (lf 105014367158308) (lf 31339772796967) (lf 31339772796967)) (node (lf 12987084341976450695200) (lf 1062939679261229092) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 9482761497348356702400)) (node (node (lf 12282175639) (lf 131955757547606) (lf 12282175639) (lf 12282175639)) (node (lf 16912957596) (lf 105015709057080) (lf 16912957596) (lf 16912957596)) (node (lf 16846250155) (lf 16375513158) (lf 16846250155) (lf 16846250155)) (lf 3440961)) (node (node (lf 221199) (lf 9150593983432754987092) (lf 221199) (lf 221199)) (node (lf 50033618214931) (lf 9395339272) (lf 50033618214931) (lf 50033618214931)) (lf 13724936101522781798484) (lf 3178869))) (node (node (node (lf 11208417415) (lf 138548666662936) (lf 11208417415) (lf 11208417415)) (node (lf 101716168335525) (lf 1099000914021089292) (lf 101716168335525) (lf 101716168335525)) (node (lf 138003407855771) (lf 9002749779680795328532) (lf 138003407855771) (lf 138003407855771)) (lf 141304224653533)) (node (node (lf 10805715085) (lf 1425454) (lf 10805715085) (lf 10805715085)) (node (lf 9076653869361651826838) (lf 1062972118746890278) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1990887) (lf 134151559610406) (lf 1990887) (lf 1990887)) (lf 3375377)) (node (node (lf 10268893333) (lf 105565599039546) (lf 10268893333) (lf 10268893333)) (node (lf 12953526433) (lf 111063492804676) (lf 12953526433) (lf 12953526433)) (node (lf 1957999) (lf 9002956965054864048184) (lf 1957999) (lf 1957999)) (lf 3162443)) (node (node (lf 1826967) (lf 122605478772744) (lf 1826967) (lf 1826967)) (node (lf 51132995625029) (lf 1062939679260966920) (lf 51132995625029) (lf 51132995625029)) (lf 8121147507) (lf 3416479))) (node (node (node (lf 2885902347) (lf 117658213859356) (lf 2885902347) (lf 2885902347)) (node (lf 7315218469) (lf 1004413777510744084) (lf 7315218469) (lf 7315218469)) (node (lf 68725987057693) (lf 945837291111743508) (lf 68725987057693) (lf 68725987057693)) (lf 2105583)) (node (node (lf 14161207443) (lf 123157516910646) (lf 14161207443) (lf 14161207443)) (node (lf 136902151184567) (lf 13556768842) (lf 136902151184567) (lf 136902151184567)) (node (lf 16443547813) (lf 8707691958588081111082) (lf 16443547813) (lf 16443547813)) (lf 3440927)) (node (node (lf 14698127515) (lf 9298167925027583557696) (lf 14698127515) (lf 14698127515)) (node (lf 58829979607051) (lf 115461539381318) (lf 58829979607051) (lf 58829979607051)) (node (lf 1974385) (lf 9003074078436385194076) (lf 1974385) (lf 1974385)) (lf 3391835)) (node (node (lf 12953329821) (lf 6375915528) (lf 12953329821) (lf 12953329821)) (node (lf 134704470319253) (lf 101162049536008) (lf 134704470319253) (lf 134704470319253)) (lf 66528440295481) (lf 8264843985735028801552)))) (node (node (node (node (lf 1204357) (lf 117657408552976) (lf 1204357) (lf 1204357)) (node (lf 56628540153895) (lf 1004393985764278284) (lf 56628540153895) (lf 56628540153895)) (node (lf 1843415) (lf 6789167508031340363788) (lf 1843415) (lf 1843415)) (lf 8255135803)) (node (node (lf 79174300680324) (lf 138549740404776) (lf 79174300680324) (lf 79174300680324)) (node (lf 63225610002451) (lf 90166329376804) (lf 63225610002451) (lf 63225610002451)) (node (lf 794719) (lf 11006427172) (lf 794719) (lf 794719)) (lf 8658034753)) (node (node (lf 7822122132367603810436) (lf 1966192) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 16845856939) (lf 105015306387506) (lf 16845856939) (lf 16845856939)) (node (lf 7315742795) (lf 129754720993336) (lf 7315742795) (lf 7315742795)) (lf 3424567)) (node (node (lf 10805813397) (lf 131956428636256) (lf 10805813397) (lf 10805813397)) (node (lf 1974479) (lf 1098993770618060882) (lf 1974479) (lf 1974479)) (lf 16577880243) (lf 3309929))) (node (node (node (lf 10000375941) (lf 123155503644696) (lf 10000375941) (lf 10000375941)) (node (lf 1035927981531652230) (lf 909804096918732812) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 51133398278219) (lf 1062926485121695756) (lf 51133398278219) (lf 51133398278219)) (lf 14020102025499227619436)) (node (node (lf 11745222791) (lf 123156577386536) (lf 11745222791) (lf 11745222791)) (node (lf 101717107957927) (lf 1098983323445657636) (lf 101717107957927) (lf 101717107957927)) (node (lf 2105569) (lf 9002956954059747770404) (lf 2105569) (lf 2105569)) (lf 3285391)) (node (node (lf 12282159239) (lf 138553498501216) (lf 12282159239) (lf 12282159239)) (node (lf 516155) (lf 1004418177973239864) (lf 516155) (lf 516155)) (node (lf 68727060930667) (lf 120960372670546) (lf 68727060930667) (lf 68727060930667)) (lf 3547567)) (node (node (lf 86441664369572614215221262) (lf 122605479125012) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 12470512453668838203410) (lf 738671705165299720) (lf 12470512453668838203410) (lf 12470512453668838203410)) (lf 139104664576213) (lf 3252619))) (node (node (node (lf 22541666230281) (lf 7822176177757792567324) (lf 22541666230281) (lf 22541666230281)) (node (lf 12349415588) (lf 12819005460) (lf 12349415588) (lf 12349415588)) (node (lf 9224371956933029675162) (lf 9002758786880050085908) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 16980549869)) (node (node (lf 1812111379) (lf 7822239238048180518958) (lf 1812111379) (lf 1812111379)) (node (lf 35737953558553) (lf 105014769516586) (lf 35737953558553) (lf 35737953558553)) (node (lf 7315726437) (lf 1098969576328691750) (lf 7315726437) (lf 7315726437)) (lf 3195157)) (node (node (lf 12416458905) (lf 113262583201856) (lf 12416458905) (lf 12416458905)) (node (lf 178126521409540) (lf 122609640030276) (lf 178126521409540) (lf 178126521409540)) (node (lf 7449731119) (lf 990907372917112900) (lf 7449731119) (lf 7449731119)) (lf 3490127)) (node (node (lf 1318945) (lf 105014769303560) (lf 1318945) (lf 1318945)) (node (lf 46734814781461) (lf 11408850952) (lf 46734814781461) (lf 46734814781461)) (lf 16712130803) (lf 3383707))) (node (node (node (lf 10403029131) (lf 136349911810076) (lf 10403029131) (lf 10403029131)) (node (lf 1433647) (lf 1004423673115541524) (lf 1433647) (lf 1433647)) (node (lf 105181121531399715726983196) (lf 8117513229723985657876) (lf 105181121531399715726983196) (lf 105181121531399715726983196)) (lf 2056431)) (node (node (lf 7748434236364146507923) (lf 1523770) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 106115288604825) (lf 14966997074) (lf 106115288604825) (lf 106115288604825)) (node (lf 7986815079) (lf 9003001993354556440618) (lf 7986815079) (lf 7986815079)) (lf 3178789)) (node (node (lf 14698111115) (lf 119860592590926) (lf 14698111115) (lf 14698111115)) (node (lf 1486246157188947978) (lf 12818645062) (lf 1486246157188947978) (lf 1486246157188947978)) (lf 1657395039200723048) (lf 3244381)) (node (node (lf 15100813465) (lf 115455096930312) (lf 15100813465) (lf 15100813465)) (node (lf 134705007206549) (lf 6979878920) (lf 134705007206549) (lf 134705007206549)) (lf 13872528070710259417144) (lf 8043537100045640073232)))) (node (node (node (node (lf 80273610948740) (lf 85772107743256) (lf 80273610948740) (lf 80273610948740)) (node (lf 10847144912192706764806) (lf 14966423564) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 1761433) (lf 97865930522636) (lf 1761433) (lf 1761433)) (lf 16980598971)) (node (node (lf 1171471) (lf 102265856147496) (lf 1171471) (lf 1171471)) (node (lf 102816619585683) (lf 122606552924196) (lf 102816619585683) (lf 102816619585683)) (node (lf 1843423) (lf 11006705700) (lf 1843423) (lf 1843423)) (lf 17249050873)) (node (node (lf 954848893111279748) (lf 123159127523406) (lf 954848893111279748) (lf 954848893111279748)) (node (lf 12953542813) (lf 122607492448306) (lf 12953542813) (lf 12953542813)) (node (lf 7181262891) (lf 14093533252) (lf 7181262891) (lf 7181262891)) (lf 3359035)) (node (node (lf 10537312397) (lf 138554572243056) (lf 10537312397) (lf 10537312397)) (node (lf 1974497) (lf 1062972122370768988) (lf 1974497) (lf 1974497)) (lf 9224480056519836713138) (lf 3285391))) (node (node (node (lf 1105927) (lf 8264961083723387158552) (lf 1105927) (lf 1105927)) (node (lf 57727112241189) (lf 990868890211549196) (lf 57727112241189) (lf 57727112241189)) (node (lf 104576584825608357357961242) (lf 9002920912068589207564) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 139105067245805)) (node (node (lf 1187857) (lf 8265096200508301541416) (lf 1187857) (lf 1187857)) (node (lf 135802102669479) (lf 1004400584578973734) (lf 135802102669479) (lf 135802102669479)) (node (lf 876647) (lf 97867675353126) (lf 876647) (lf 876647)) (lf 3178761)) (node (node (lf 1253401) (lf 7822284278442500816950) (lf 1253401) (lf 1253401)) (node (lf 1564859) (lf 101162049855544) (lf 1564859) (lf 1564859)) (node (lf 139104396091627) (lf 14764802140) (lf 139104396091627) (lf 139104396091627)) (lf 3260741)) (node (node (lf 1564833) (lf 1826879) (lf 1564833) (lf 1564833)) (node (lf 120410819158163) (lf 1098959680723648520) (lf 120410819158163) (lf 120410819158163)) (lf 139104664461525) (lf 3449251))) (node (node (node (lf 9740061028098481635332) (lf 105563585773596) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 7181131819) (lf 1004403881905946644) (lf 7181131819) (lf 7181131819)) (node (lf 53332555817045) (lf 9932668948) (lf 53332555817045) (lf 53332555817045)) (lf 1056863)) (node (node (lf 3422773267) (lf 123156980039726) (lf 3422773267) (lf 3422773267)) (node (lf 66524279136281) (lf 12819251250) (lf 66524279136281) (lf 66524279136281)) (node (lf 7852630117) (lf 101166478721066) (lf 7852630117) (lf 7852630117)) (lf 3424537)) (node (node (lf 3959660571) (lf 123158187999296) (lf 3959660571) (lf 3959660571)) (node (lf 47834057990151) (lf 6980100164) (lf 47834057990151) (lf 47834057990151)) (node (lf 16175194319) (lf 1098999263142838340) (lf 16175194319) (lf 16175194319)) (lf 3227987)) (node (node (lf 2214797329) (lf 1826824) (lf 2214797329) (lf 2214797329)) (node (lf 64327672045589) (lf 557064) (lf 64327672045589) (lf 64327672045589)) (lf 16577880279) (lf 3539327))) (node (node (node (lf 13624270987) (lf 95668786282536) (lf 13624270987) (lf 13624270987)) (node (lf 91277957943849737030778894) (lf 1062930883168428052) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 139103053766813) (lf 1098959680724336660) (lf 139103053766813) (lf 139103053766813)) (lf 2023647)) (node (node (lf 10182728842672787832836) (lf 116561118134336) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 864792845495894168) (lf 852031) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 16040911015) (lf 11945951282) (lf 16040911015) (lf 16040911015)) (lf 3326245)) (node (node (lf 51129237069845) (lf 119860995244116) (lf 51129237069845) (lf 51129237069845)) (node (lf 128657491845258) (lf 134155384815686) (lf 128657491845258) (lf 128657491845258)) (lf 1990771) (lf 3408225)) (node (node (lf 8265006124671490523280) (lf 6980100104) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 47834326425623) (lf 1098993765584617480) (lf 47834326425623) (lf 47834326425623)) (lf 17249018101) (lf 105562780467216))))) (node (node (node (node (node (lf 90117) (lf 138548129792016) (lf 90117) (lf 90117)) (node (lf 15302197413) (lf 134155384815624) (lf 15302197413) (lf 15302197413)) (node (lf 14430134423) (lf 90169349013516) (lf 14430134423) (lf 14430134423)) (lf 2056315)) (node (node (lf 1946263563) (lf 105564391079976) (lf 1946263563) (lf 1946263563)) (node (lf 855780147877691534) (lf 12819136548) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 1135030266232520916) (lf 6789167521225479897124) (lf 1135030266232520916) (lf 1135030266232520916)) (lf 9445859000902036996286)) (node (node (lf 10182981046451145187332) (lf 136352327729216) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 1531963) (lf 15839256684) (lf 1531963) (lf 1531963)) (node (lf 13282196226605860044900) (lf 134152364916786) (lf 13282196226605860044900) (lf 13282196226605860044900)) (lf 3359023)) (node (node (lf 10478164982626875818004) (lf 119861129461846) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 12322920488879339945998) (lf 1062960569982378058) (lf 12322920488879339945998) (lf 12322920488879339945998)) (lf 8255332403) (lf 3539297))) (node (node (node (lf 4630585349) (lf 95667712540696) (lf 4630585349) (lf 4630585349)) (node (lf 127005875314855) (lf 1004403881369075724) (lf 127005875314855) (lf 127005875314855)) (node (lf 2040021) (lf 115458116829196) (lf 2040021) (lf 2040021)) (lf 16846119099)) (node (node (lf 5301985295) (lf 8265006128515753967656) (lf 5301985295) (lf 5301985295)) (node (lf 133053390676114) (lf 1004418176631062564) (lf 133053390676114) (lf 133053390676114)) (node (lf 70925010313249) (lf 945846087204765732) (lf 70925010313249) (lf 70925010313249)) (lf 17249018049)) (node (node (lf 5838921751) (lf 131955623329876) (lf 5838921751) (lf 5838921751)) (node (lf 16913006778) (lf 105015709040696) (lf 16913006778) (lf 16913006778)) (node (lf 16040943819) (lf 14764703814) (lf 16040943819) (lf 16040943819)) (lf 3350935)) (node (node (lf 270363) (lf 8265123242996786741326) (lf 270363) (lf 270363)) (node (lf 50033618231379) (lf 666609712007053320) (lf 50033618231379) (lf 50033618231379)) (lf 13724936103172250681444) (lf 3482023))) (node (node (node (lf 4764917767) (lf 123155503644696) (lf 4764917767) (lf 4764917767)) (node (lf 57728185999397) (lf 1062926485121916940) (lf 57728185999397) (lf 57728185999397)) (node (lf 121510733373595) (lf 90169885884436) (lf 121510733373595) (lf 121510733373595)) (lf 16980599005)) (node (node (lf 1224996691971784712) (lf 9298167911833444024360) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 7010591510958326464662) (lf 1004418176765280294) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1925349) (lf 120957419880486) (lf 1925349) (lf 1925349)) (lf 3326217)) (node (node (lf 10330428900450345598996) (lf 136351656640566) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 1441222253865320504) (lf 12818366532) (lf 1441222253865320504) (lf 1441222253865320504)) (node (lf 138554573168874) (lf 134156257230956) (lf 138554573168874) (lf 138554573168874)) (lf 3227975)) (node (node (lf 1826971) (lf 122604941836296) (lf 1826971) (lf 1826971)) (node (lf 1089990970819895442) (lf 90164651393032) (lf 1089990970819895442) (lf 1089990970819895442)) (lf 1135041812513980628) (lf 3219847))) (node (node (node (lf 2885787659) (lf 131951865233436) (lf 2885787659) (lf 2885787659)) (node (lf 128655344099466) (lf 81370236370964) (lf 128655344099466) (lf 128655344099466)) (node (lf 68725718605853) (lf 9932963860) (lf 68725718605853) (lf 68725718605853)) (lf 115457138689183988937637950)) (node (node (lf 12013707411) (lf 105565330604086) (lf 12013707411) (lf 12013707411)) (node (lf 94300641436780481776779288) (lf 1826884) (lf 94300641436780481776779288) (lf 94300641436780481776779288)) (node (lf 6778560549) (lf 11409358890) (lf 6778560549) (lf 6778560549)) (lf 3490077)) (node (node (lf 10537361555) (lf 8855392024062220468288) (lf 10537361555) (lf 10537361555)) (node (lf 1663051) (lf 134155384815684) (lf 1663051) (lf 1663051)) (node (lf 16040911023) (lf 9003002015344788996178) (lf 16040911023) (lf 16040911023)) (lf 3424599)) (node (node (lf 6510092321) (lf 6375899144) (lf 6510092321) (lf 6510092321)) (node (lf 14295916693) (lf 15838576648) (lf 14295916693) (lf 14295916693)) (lf 9150697582724241866934) (lf 8264825971336519286800)))) (node (node (node (node (lf 1161938600137375748) (lf 9150449830861283524624) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 1368103) (lf 860277698176778252) (lf 1368103) (lf 1368103)) (node (lf 15101255893) (lf 738667311682322444) (lf 15101255893) (lf 15101255893)) (lf 8389615675)) (node (node (lf 86321394720901) (lf 119858042454056) (lf 86321394720901) (lf 86321394720901)) (node (lf 8781505959233624260750) (lf 828752497765449764) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1135028616763703452) (lf 97867541135396) (lf 1135028616763703452) (lf 1135028616763703452)) (lf 8658067521)) (node (node (lf 117108525703317) (lf 1753174) (lf 117108525703317) (lf 117108525703317)) (node (lf 12550824091) (lf 16376127604) (lf 12550824091) (lf 12550824091)) (node (lf 13282196226605860028456) (lf 115461069619256) (lf 13282196226605860028456) (lf 13282196226605860028456)) (lf 3522863)) (node (node (lf 10537361549) (lf 131956025983066) (lf 10537361549) (lf 10537361549)) (node (lf 131405532717199) (lf 115455701016658) (lf 131405532717199) (lf 131405532717199)) (lf 16443662547) (lf 3342691))) (node (node (node (lf 2483200005) (lf 1245208) (lf 2483200005) (lf 2483200005)) (node (lf 1035927981531660455) (lf 105012756267020) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 2039961) (lf 134149814779916) (lf 2039961) (lf 2039961)) (lf 70926889558125)) (node (node (lf 13892722831) (lf 116559507521576) (lf 13892722831) (lf 13892722831)) (node (lf 93696104730989123407855654) (lf 90166933577764) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1585337444088922144) (lf 1098968476817063972) (lf 1585337444088922144) (lf 1585337444088922144)) (lf 3162371)) (node (node (lf 14429659287) (lf 123159932829786) (lf 14429659287) (lf 14429659287)) (node (lf 16913006748) (lf 101161445670968) (lf 16913006748) (lf 16913006748)) (node (lf 15772246187) (lf 13556842570) (lf 15772246187) (lf 15772246187)) (lf 3473729)) (node (node (lf 778267) (lf 9298167936022699835476) (lf 778267) (lf 778267)) (node (lf 12470512453668972429395) (lf 76970377445384) (lf 12470512453668972429395) (lf 12470512453668972429395)) (lf 13724936103172250566740) (lf 3277173))) (node (node (node (lf 91269532598407) (lf 9150593950447406153752) (lf 91269532598407) (lf 91269532598407)) (node (lf 11342758052) (lf 860277698713649172) (lf 11342758052) (lf 11342758052)) (node (lf 138003407790235) (lf 91269397528596) (lf 138003407790235) (lf 138003407790235)) (lf 17249050861)) (node (node (lf 87970662170764) (lf 116559910174766) (lf 87970662170764) (lf 87970662170764)) (node (lf 9076653868811560468630) (lf 1099000915765919782) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1990891) (lf 828753597881057318) (lf 1990891) (lf 1990891)) (lf 3457297)) (node (node (lf 12416393367) (lf 116560715481146) (lf 12416393367) (lf 12416393367)) (node (lf 17248559289) (lf 122609103093828) (lf 17248559289) (lf 17248559289)) (node (lf 7584211023) (lf 1062950674377801784) (lf 7584211023) (lf 7584211023)) (lf 3244363)) (node (node (lf 1564815) (lf 105014366601224) (lf 1564815) (lf 1564815)) (node (lf 64327672045651) (lf 11140382728) (lf 64327672045651) (lf 64327672045651)) (lf 8121147479) (lf 3506557))) (node (node (node (lf 5033385995) (lf 119857237147676) (lf 5033385995) (lf 5033385995)) (node (lf 7315218445) (lf 945837291984273428) (lf 7315218445) (lf 7315218445)) (node (lf 68725718556701) (lf 990873288056537108) (lf 68725718556701) (lf 68725718556701)) (lf 2105567)) (node (node (lf 12013756563) (lf 136351656640566) (lf 12013756563) (lf 12013756563)) (node (lf 101717107875993) (lf 14966931530) (lf 101717107875993) (lf 101717107875993)) (node (lf 134156258156708) (lf 909820588183814186) (lf 134156258156708) (lf 134156258156708)) (lf 3473695)) (node (node (lf 12550627475) (lf 9298276011418640646208) (lf 12550627475) (lf 12550627475)) (node (lf 1486246157188972619) (lf 115455096930374) (lf 1486246157188972619) (lf 1486246157188972619)) (node (lf 62129856946281) (lf 1099008059235991656) (lf 62129856946281) (lf 62129856946281)) (lf 3440987)) (node (node (lf 15100813469) (lf 14965850120) (lf 15100813469) (lf 15100813469)) (node (lf 16443482325) (lf 1098979471933243400) (lf 16443482325) (lf 16443482325)) (lf 70926621122665) (lf 92368640737296)))) (node (node (node (node (lf 1138823) (lf 123154966773776) (lf 1138823) (lf 1138823)) (node (lf 30239724199943) (lf 860280996711710732) (lf 30239724199943) (lf 30239724199943)) (node (lf 16711950551) (lf 765688907030675468) (lf 16711950551) (lf 16711950551)) (lf 16980599027)) (node (node (lf 85771571798154) (lf 100066832859176) (lf 85771571798154) (lf 85771571798154)) (node (lf 63225878437907) (lf 122606552907812) (lf 63225878437907) (lf 63225878437907)) (node (lf 778331) (lf 111061680865316) (lf 778331) (lf 778331)) (lf 8657969249)) (node (node (lf 954848893111279762) (lf 2031736) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 16845856923) (lf 97862910771250) (lf 16845856923) (lf 16845856923)) (node (lf 7315742763) (lf 134152767569976) (lf 7315742763) (lf 7315742763)) (lf 3506487)) (node (node (lf 10805813389) (lf 136354475212896) (lf 10805813389) (lf 10805813389)) (node (lf 1695889) (lf 1099000918718709842) (lf 1695889) (lf 1695889)) (lf 16846315731) (lf 3342697))) (node (node (node (lf 11074117765) (lf 131951596797976) (lf 11074117765) (lf 11074117765)) (node (lf 1384489) (lf 945832893937762316) (lf 1384489) (lf 1384489)) (node (lf 67626206978123) (lf 1098955282677530636) (lf 67626206978123) (lf 67626206978123)) (lf 14020102025499227619420)) (node (node (lf 13892706439) (lf 136350717116456) (lf 13892706439) (lf 13892706439)) (node (lf 101717107957911) (lf 1099000915631702052) (lf 101717107957911) (lf 101717107957911)) (node (lf 1843361) (lf 9003001990056021557284) (lf 1843361) (lf 1843361)) (lf 3293443)) (node (node (lf 14429642887) (lf 102266795671606) (lf 14429642887) (lf 14429642887)) (node (lf 516151) (lf 990896933730746424) (lf 516151) (lf 516151)) (node (lf 7584194667) (lf 14093713490) (lf 7584194667) (lf 7584194667)) (lf 3178821)) (node (node (lf 1319067) (lf 122606552866852) (lf 1319067) (lf 1319067)) (node (lf 12470512453668972421138) (lf 9932275720) (lf 12470512453668972421138) (lf 12470512453668972421138)) (lf 139104933028069) (lf 3375481))) (node (node (node (lf 79790579942186610048679940) (lf 95667980976156) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 1400875) (lf 9932890132) (lf 1400875) (lf 1400875)) (node (lf 9224371956933029609626) (lf 93468420816916) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 16980549853)) (node (node (lf 3422724115) (lf 7822257252446690033710) (lf 3422724115) (lf 3422724115)) (node (lf 66524816023607) (lf 1004418177033715754) (lf 66524816023607) (lf 66524816023607)) (node (lf 7852597349) (lf 990883183661203494) (lf 7852597349) (lf 7852597349)) (lf 3277077)) (node (node (lf 828750302635278484) (lf 116561118134336) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 178127595151364) (lf 120952655151172) (lf 178127595151364) (lf 178127595151364)) (node (lf 110620845065368920025317422) (lf 115455700910148) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 3539279)) (node (node (lf 2214830105) (lf 122606955347976) (lf 2214830105) (lf 2214830105)) (node (lf 64327135158293) (lf 1062942977795899400) (lf 64327135158293) (lf 64327135158293)) (lf 16712130791) (lf 3408255))) (node (node (node (lf 11476770955) (lf 138548935098396) (lf 11476770955) (lf 11476770955)) (node (lf 61026049777679) (lf 105013293416468) (lf 61026049777679) (lf 61026049777679)) (node (lf 12839492374438441811996) (lf 945837292588253204) (lf 12839492374438441811996) (lf 12839492374438441811996)) (lf 2056415)) (node (node (lf 1220629) (lf 116560715481146) (lf 1220629) (lf 1220629)) (node (lf 136902151184553) (lf 14765514844) (lf 136902151184553) (lf 136902151184553)) (node (lf 7047274567) (lf 1062942977796407338) (lf 7047274567) (lf 7047274567)) (lf 3195173)) (node (node (lf 14698373275) (lf 123159127523406) (lf 14698373275) (lf 14698373275)) (node (lf 128657491869899) (lf 6980100166) (lf 128657491869899) (lf 128657491869899)) (lf 16175194349) (lf 3277149)) (node (node (lf 12953329809) (lf 122609640030216) (lf 12953329809) (lf 12953329809)) (node (lf 1098999269653364884) (lf 134148203773960) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 16712130805) (lf 95667175669776)))) (node (node (node (node (lf 1089541) (lf 92369177608216) (lf 1089541) (lf 1089541)) (node (lf 100617059377319) (lf 860285394758287372) (lf 100617059377319) (lf 100617059377319)) (node (lf 16711868569) (lf 101164465455116) (lf 16711868569) (lf 16711868569)) (lf 16846315739)) (node (node (lf 3154255887) (lf 105564391079976) (lf 3154255887) (lf 3154255887)) (node (lf 133603213631667) (lf 909832139095752740) (lf 133603213631667) (lf 133603213631667)) (node (lf 1827035) (lf 129753378816036) (lf 1827035) (lf 1827035)) (lf 17249050865)) (node (node (lf 1677910035) (lf 138552290541646) (lf 1677910035) (lf 1677910035)) (node (lf 16980123835) (lf 1004418177570586674) (lf 16980123835) (lf 16980123835)) (node (lf 16040960235) (lf 14764703812) (lf 16040960235) (lf 16040960235)) (lf 3391803)) (node (node (lf 121506572181645) (lf 138555109113976) (lf 121506572181645) (lf 121506572181645)) (node (lf 1843345) (lf 129755190755432) (lf 1843345) (lf 1843345)) (lf 2007157) (lf 3375473))) (node (node (node (lf 1006706695) (lf 102264782405656) (lf 1006706695) (lf 1006706695)) (node (lf 31338833174537) (lf 1004423672578670604) (lf 31338833174537) (lf 31338833174537)) (node (lf 121510733439179) (lf 9002956940865608237068) (lf 121510733439179) (lf 121510733439179)) (lf 139105067245789)) (node (node (lf 9346855575561) (lf 9150539916047970631720) (lf 9346855575561) (lf 9346855575561)) (node (lf 135802102669463) (lf 1004403883113906214) (lf 135802102669463) (lf 135802102669463)) (node (lf 942183) (lf 101166210285606) (lf 942183) (lf 942183)) (lf 3211529)) (node (node (lf 13745439023113) (lf 8265006136212335362102) (lf 13745439023113) (lf 13745439023113)) (node (lf 1564855) (lf 1062950674377728056) (lf 1564855) (lf 1564855)) (node (lf 139104396091621) (lf 129757136912476) (lf 139104396091621) (lf 139104396091621)) (lf 3293509)) (node (node (lf 1826977) (lf 14965850175) (lf 1826977) (lf 1826977)) (node (lf 133605361377491) (lf 747687700647411720) (lf 133605361377491) (lf 133605361377491)) (lf 9298276040563618513108) (lf 3473785))) (node (node (node (lf 9740061028098951421958) (lf 1277980) (lf 9740061028098951421958) (lf 9740061028098951421958)) (node (lf 32438747488267) (lf 105013293121556) (lf 32438747488267) (lf 32438747488267)) (node (lf 68725987057755) (lf 9932685332) (lf 68725987057755) (lf 68725987057755)) (lf 1007727)) (node (node (lf 5570256915) (lf 136351119769646) (lf 5570256915) (lf 5570256915)) (node (lf 35737953443865) (lf 12819300408) (lf 35737953443865) (lf 35737953443865)) (node (lf 7315693637) (lf 11409063978) (lf 7315693637) (lf 7315693637)) (lf 3490073)) (node (node (lf 6107144219) (lf 131954281152576) (lf 6107144219) (lf 6107144219)) (node (lf 1468229559387799623) (lf 129755190755396) (lf 1468229559387799623) (lf 1468229559387799623)) (node (lf 16175194287) (lf 129749620686916) (lf 16175194287) (lf 16175194287)) (lf 3277139)) (node (node (lf 4362346521) (lf 105015708942344) (lf 4362346521) (lf 4362346521)) (node (lf 64327135043605) (lf 13556596744) (lf 64327135043605) (lf 64327135043605)) (lf 16577880247) (lf 5756068777307456864272))) (node (node (node (lf 11476885643) (lf 95668786282536) (lf 11476885643) (lf 11476885643)) (node (lf 96218744414351) (lf 1062972117538930708) (lf 96218744414351) (lf 96218744414351)) (node (lf 139103322218709) (lf 91270471270436) (lf 139103322218709) (lf 139103322218709)) (lf 2023615)) (node (node (lf 83418980732527781374738436) (lf 117660629778496) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1116998273120780456) (lf 1564776) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 16577781927) (lf 115460666966066) (lf 16577781927) (lf 16577781927)) (lf 3162407)) (node (node (lf 18143888187405) (lf 123159530176596) (lf 18143888187405) (lf 18143888187405)) (node (lf 1053962173398212746) (lf 945866978798223434) (lf 1053962173398212746) (lf 1053962173398212746)) (lf 7852679251) (lf 3440993)) (node (node (lf 1351717) (lf 129755190755336) (lf 1351717) (lf 1351717)) (node (lf 12618104422856248672326) (lf 1098999263142838280) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 141303956283577) (lf 1179664))))) (node (node (node (node (node (lf 155653) (lf 105562780467216) (lf 155653) (lf 155653)) (node (lf 125355601207428) (lf 860268902083624972) (lf 125355601207428) (lf 125355601207428)) (node (lf 16577650839) (lf 6789140486433576091660) (lf 16577650839) (lf 16577650839)) (lf 8389615731)) (node (node (lf 1946296333) (lf 1376296) (lf 1946296333) (lf 1946296333)) (node (lf 1071961176664260774) (lf 11006631972) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1008927827197329564) (lf 765702101170208804) (lf 1008927827197329564) (lf 1008927827197329564)) (lf 8658067577)) (node (node (lf 86321931657363) (lf 138551351017536) (lf 86321931657363) (lf 86321931657363)) (node (lf 11585104751532957909018) (lf 15838576735) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 13282160193960349040680) (lf 12348588088) (lf 13282160193960349040680) (lf 13282160193960349040680)) (lf 3408175)) (node (node (lf 10478164982626875817996) (lf 123159664394326) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 16040714443) (lf 1062972121162809418) (lf 16040714443) (lf 16040714443)) (lf 7718199347) (lf 3162467))) (node (node (node (lf 1409392645) (lf 95667712540696) (lf 1409392645) (lf 1409392645)) (node (lf 127004935774343) (lf 105012756250636) (lf 127004935774343) (lf 127004935774343)) (node (lf 1745049) (lf 120955675049996) (lf 1745049) (lf 1745049)) (lf 9298289549712696230074)) (node (node (lf 9731956875) (lf 8855301938875533361192) (lf 9731956875) (lf 9731956875)) (node (lf 1089973376620322962) (lf 990896932388569124) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 1585320401457348640) (lf 990882084149559332) (lf 1585320401457348640) (lf 1585320401457348640)) (lf 17248952513)) (node (node (lf 10268893331) (lf 119861129461846) (lf 10268893331) (lf 10268893331)) (node (lf 138551351525532) (lf 101161445654584) (lf 138551351525532) (lf 138551351525532)) (node (lf 16040943787) (lf 852038) (lf 16040943787) (lf 16040943787)) (lf 3375425)) (node (node (lf 270351) (lf 8265123246295321624660) (lf 270351) (lf 270351)) (node (lf 63227757764691) (lf 738667307118723080) (lf 63227757764691) (lf 63227757764691)) (lf 13724936103172250681428) (lf 3506545))) (node (node (node (lf 4765048839) (lf 131951596797976) (lf 4765048839) (lf 4765048839)) (node (lf 57727112224777) (lf 1062972117002059788) (lf 57727112224777) (lf 57727112224777)) (node (lf 138003407855819) (lf 738671707312914452) (lf 138003407855819) (lf 138003407855819)) (lf 141304224719085)) (node (node (lf 1224996691971768328) (lf 9150666016837537234984) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 9076653869361651925158) (lf 1004423674323501094) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1990885) (lf 11140923430) (lf 1990885) (lf 1990885)) (lf 3244301)) (node (node (lf 10330428900450345598984) (lf 9150539923744552026166) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 11806492703664705568800) (lf 6375915588) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 138554371817700) (lf 945853783786160178) (lf 138554371817700) (lf 138554371817700)) (lf 3293511)) (node (node (lf 1237135) (lf 105013292728328) (lf 1237135) (lf 1237135)) (node (lf 1089990970954113170) (lf 945846087204503560) (lf 1089990970954113170) (lf 1089990970954113170)) (lf 1135043461982748884) (lf 3375485))) (node (node (node (lf 5033271307) (lf 105563585773596) (lf 5033271307) (lf 5033271307)) (node (lf 1053944579064422538) (lf 122605479182356) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 68725987057749) (lf 129752305074196) (lf 68725987057749) (lf 68725987057749)) (lf 2105595)) (node (node (lf 14161191059) (lf 1490998) (lf 14161191059) (lf 14161191059)) (node (lf 106115288719529) (lf 1564742) (lf 106115288719529) (lf 106115288719529)) (node (lf 16443613413) (lf 129753781469226) (lf 16443613413) (lf 16443613413)) (lf 3522845)) (node (node (lf 10537361547) (lf 9150539929242110165056) (lf 10537361547) (lf 10537361547)) (node (lf 58829979639883) (lf 111057050353734) (lf 58829979639883) (lf 58829979639883)) (node (lf 16040714415) (lf 1098993765584797778) (lf 16040714415) (lf 16040714415)) (lf 3490135)) (node (node (lf 10805813401) (lf 14965833736) (lf 10805813401) (lf 10805813401)) (node (lf 134705007206611) (lf 16375513096) (lf 134705007206611) (lf 134705007206611)) (lf 2039929) (lf 85771570872336)))) (node (node (node (node (lf 1106053) (lf 113259361976336) (lf 1106053) (lf 1106053)) (node (lf 30239724216359) (lf 738667311078342668) (lf 30239724216359) (lf 30239724216359)) (node (lf 1761493) (lf 91268860657676) (lf 1761493) (lf 1761493)) (lf 8255332411)) (node (node (lf 702640716170477700) (lf 123156577386536) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 1466419) (lf 1004403882979688484) (lf 1466419) (lf 1466419)) (node (lf 1135030266232471708) (lf 101166076067876) (lf 1135030266232471708) (lf 1135030266232471708)) (lf 8658034801)) (node (node (lf 117108525670533) (lf 1785946) (lf 117108525670533) (lf 117108525670533)) (node (lf 16845856947) (lf 16375513183) (lf 16845856947) (lf 16845856947)) (node (lf 1925227) (lf 120958627840056) (lf 1925227) (lf 1925227)) (lf 3162419)) (node (node (lf 14832345243) (lf 136354072559706) (lf 14832345243) (lf 14832345243)) (node (lf 1071978770998050958) (lf 1062964968028889170) (lf 1071978770998050958) (lf 1071978770998050958)) (lf 16443662515) (lf 3178857))) (node (node (node (lf 4630683653) (lf 116558433779736) (lf 4630683653) (lf 4630683653)) (node (lf 1035923583082487942) (lf 76972189859852) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 1117015867253227672) (lf 828739301948194828) (lf 1117015867253227672) (lf 1117015867253227672)) (lf 68727329366109)) (node (node (lf 11745222795) (lf 117659019165736) (lf 11745222795) (lf 11745222795)) (node (lf 93696104730989123407855638) (lf 1062954526426628132) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1843421) (lf 1062939679261245476) (lf 1843421) (lf 1843421)) (lf 3187075)) (node (node (lf 12282159251) (lf 131956025983066) (lf 12282159251) (lf 12282159251)) (node (lf 1564735) (lf 122607895101496) (lf 1564735) (lf 1564735)) (node (lf 9224444023324234301610) (lf 129755928952906) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3506497)) (node (node (lf 188431) (lf 8265123247394833252438) (lf 188431) (lf 188431)) (node (lf 12470404365078758055954) (lf 1062926485121237000) (lf 12470404365078758055954) (lf 12470404365078758055954)) (lf 139104933028083) (lf 3309941))) (node (node (node (lf 22541129293831) (lf 92369446043676) (lf 22541129293831) (lf 22541129293831)) (node (lf 101166412513444) (lf 1004392886789505044) (lf 101166412513444) (lf 101166412513444)) (node (lf 9224371956933029675210) (lf 747678906567671828) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 17249050845)) (node (node (lf 1204243) (lf 123156980039726) (lf 1204243) (lf 1204243)) (node (lf 1515577) (lf 12819185706) (lf 1515577) (lf 1515577)) (node (lf 133056612319460) (lf 9002839861568947552294) (lf 133056612319460) (lf 133056612319460)) (lf 3490065)) (node (node (lf 10805780629) (lf 123157785346106) (lf 10805780629) (lf 10805780629)) (node (lf 1153027620231119008) (lf 115461539381316) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 7584210991) (lf 1098979471933636664) (lf 7584210991) (lf 7584210991)) (lf 3342667)) (node (node (lf 1826959) (lf 90166329114632) (lf 1826959) (lf 1826959)) (node (lf 51132995624981) (lf 828753594659684360) (lf 51132995624981) (lf 51132995624981)) (lf 8121147447) (lf 3539325))) (node (node (node (lf 5033517067) (lf 123155772080156) (lf 5033517067) (lf 5033517067)) (node (lf 7315169293) (lf 1004418175557320724) (lf 7315169293) (lf 7315169293)) (node (lf 12839492374438441861204) (lf 81370840334356) (lf 12839492374438441861204) (lf 12839492374438441861204)) (lf 2105535)) (node (node (lf 14161240211) (lf 138550679928886) (lf 14161240211) (lf 14161240211)) (node (lf 136901614297257) (lf 14094426194) (lf 136901614297257) (lf 136901614297257)) (node (lf 1892455) (lf 1062942977796112426) (lf 1892455) (lf 1892455)) (lf 3490079)) (node (node (lf 14698111123) (lf 116562057658446) (lf 14698111123) (lf 14698111123)) (node (lf 1486237360290619402) (lf 122609640030278) (lf 1486237360290619402) (lf 1486237360290619402)) (lf 13577380161132323242088) (lf 3539291)) (node (node (lf 10805780625) (lf 111063492804616) (lf 10805780625) (lf 10805780625)) (node (lf 14832803989) (lf 115454224400392) (lf 14832803989) (lf 14832803989)) (lf 66528306077753) (lf 92368640737296)))) (node (node (node (node (lf 1204359) (lf 136349106503696) (lf 1204359) (lf 1204359)) (node (lf 56628540203047) (lf 12818939916) (lf 56628540203047) (lf 56628540203047)) (node (lf 15101255833) (lf 765688907164893196) (lf 15101255833) (lf 15101255833)) (lf 16980599019)) (node (node (lf 85771370446980) (lf 7822239234749645635624) (lf 85771370446980) (lf 85771370446980)) (node (lf 1378164161762451474) (lf 105014366879780) (lf 1378164161762451474) (lf 1378164161762451474)) (node (lf 778327) (lf 115459727441956) (lf 778327) (lf 778327)) (lf 8657969217)) (node (node (lf 954846693886673028) (lf 2064508) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 102816351084699) (lf 122607492431922) (lf 102816351084699) (lf 102816351084699)) (node (lf 7449960523) (lf 573508) (lf 7449960523) (lf 7449960523)) (lf 3522871)) (node (node (lf 121506840682637) (lf 138553498501216) (lf 121506840682637) (lf 121506840682637)) (node (lf 16175079631) (lf 120953259155548) (lf 16175079631) (lf 16175079631)) (lf 16846315699) (lf 3244397))) (node (node (node (lf 11074183301) (lf 136349643374616) (lf 11074183301) (lf 11074183301)) (node (lf 31338833174565) (lf 1004418175020449804) (lf 31338833174565) (lf 31338833174565)) (node (lf 51133398212635) (lf 1062926485121712140) (lf 51133398212635) (lf 51133398212635)) (lf 14020102025499227553884)) (node (node (lf 13892968591) (lf 138549740404776) (lf 13892968591) (lf 13892968591)) (node (lf 135802102669491) (lf 1004396186532397094) (lf 135802102669491) (lf 135802102669491)) (node (lf 843877) (lf 1062939679261524004) (lf 843877) (lf 843877)) (lf 3326211)) (node (node (lf 14429905047) (lf 7822257256844736544822) (lf 14429905047) (lf 14429905047)) (node (lf 516143) (lf 990893079467360312) (lf 516143) (lf 516143)) (node (lf 8389533805) (lf 129756465823826) (lf 8389533805) (lf 8389533805)) (lf 3195205)) (node (node (lf 1319063) (lf 105014367084580) (lf 1319063) (lf 1319063)) (node (lf 120410953392339) (lf 81368424022024) (lf 120410953392339) (lf 120410953392339)) (lf 139104933028053) (lf 3408249))) (node (node (node (lf 9739988966106397196292) (lf 95667980976156) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 3959808043) (lf 14966489108) (lf 3959808043) (lf 3959808043)) (node (lf 9224371956382669815962) (lf 97866467393556) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 16980484317)) (node (node (lf 5570207763) (lf 105564793733166) (lf 5570207763) (lf 5570207763)) (node (lf 31339772715033) (lf 1004423674591936554) (lf 31339772715033) (lf 31339772715033)) (node (lf 7047258181) (lf 9002956955159259398182) (lf 7047258181) (lf 7047258181)) (lf 3293461)) (node (node (lf 1269787) (lf 117660629778496) (lf 1269787) (lf 1269787)) (node (lf 1459221260487139332) (lf 122610311200836) (lf 1459221260487139332) (lf 1459221260487139332)) (node (lf 16175194347) (lf 1098993765584617540) (lf 16175194347) (lf 16175194347)) (lf 3162451)) (node (node (lf 2214830097) (lf 1564680) (lf 2214830097) (lf 2214830097)) (node (lf 64327672045637) (lf 11945787400) (lf 64327672045637) (lf 64327672045637)) (lf 16712130775) (lf 3441023))) (node (node (node (lf 13624254603) (lf 7896134290838605381660) (lf 13624254603) (lf 13624254603)) (node (lf 11142328850567594852366) (lf 81370840555540) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 139103053766869) (lf 9002956945263654748180) (lf 139103053766869) (lf 139103053766869)) (lf 2056383)) (node (node (lf 15944596496403) (lf 123157785346106) (lf 15944596496403) (lf 15944596496403)) (node (lf 136902151184537) (lf 14764728412) (lf 136902151184537) (lf 136902151184537)) (node (lf 7047274535) (lf 101167015591986) (lf 7047274535) (lf 7047274535)) (lf 3260709)) (node (node (lf 8043618171440365453450) (lf 136353267253326) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 119860593516682) (lf 129749620613190) (lf 119860593516682) (lf 119860593516682)) (lf 17248952557) (lf 3318163)) (node (node (lf 15100813457) (lf 120952655151112) (lf 15100813457) (lf 15100813457)) (node (lf 1761367) (lf 134148203790344) (lf 1761367) (lf 1761367)) (lf 136905775554745) (lf 7084333429808762830864)))) (node (node (node (node (lf 872488965) (lf 7084306412609045069848) (lf 872488965) (lf 872488965)) (node (lf 96218610196615) (lf 1004400582834143244) (lf 96218610196615) (lf 96218610196615)) (node (lf 1843413) (lf 9395798028) (lf 1843413) (lf 1843413)) (lf 16846315707)) (node (node (lf 5301739535) (lf 7600923341861002149928) (lf 5301739535) (lf 5301739535)) (node (lf 102266796662930) (lf 1004413778584485924) (lf 102266796662930) (lf 102266796662930)) (node (lf 1827031) (lf 134151425392676) (lf 1827031) (lf 1827031)) (lf 17249050849)) (node (node (lf 3691192343) (lf 117661971955796) (lf 3691192343) (lf 3691192343)) (node (lf 16980074653) (lf 990889780932476978) (lf 16980074653) (lf 16980074653)) (node (lf 16846266603) (lf 852036) (lf 16846266603) (lf 16846266603)) (lf 3440955)) (node (node (lf 14832345237) (lf 8265096221399022469198) (lf 14832345237) (lf 14832345237)) (node (lf 1974417) (lf 129749620686943) (lf 1974417) (lf 1974417)) (lf 68727597867123) (lf 3408241))) (node (node (node (lf 2617319431) (lf 105563317338136) (lf 2617319431) (lf 2617319431)) (node (lf 57728185999399) (lf 105012756545548) (lf 57728185999399) (lf 57728185999399)) (node (lf 138003542139091) (lf 9003001976861882023948) (lf 138003542139091) (lf 138003542139091)) (lf 16980599029)) (node (node (lf 18143082815497) (lf 9298113868637915480104) (lf 18143082815497) (lf 18143082815497)) (node (lf 100617327796375) (lf 122606687125542) (lf 100617327796375) (lf 100617327796375)) (node (lf 942187) (lf 11140628518) (lf 942187) (lf 942187)) (lf 3227913)) (node (node (lf 18143619751945) (lf 116560447045686) (lf 18143619751945) (lf 18143619751945)) (node (lf 1564847) (lf 1062972119954849848) (lf 1564847) (lf 1564847)) (node (lf 1135039063399416036) (lf 134155183489116) (lf 1135039063399416036) (lf 1135039063399416036)) (lf 3342661)) (node (node (lf 1269911) (lf 122609103093823) (lf 1269911) (lf 1269911)) (node (lf 1089990970954121427) (lf 765702099425329160) (lf 1089990970954121427) (lf 1089990970954121427)) (lf 1135043461982863588) (lf 3506553))) (node (node (node (lf 9740061028098951421956) (lf 116558702215196) (lf 9740061028098951421956) (lf 9740061028098951421956)) (node (lf 102266259726474) (lf 81370236354580) (lf 102266259726474) (lf 102266259726474)) (node (lf 53332555816989) (lf 111060607123476) (lf 53332555816989) (lf 53332555816989)) (lf 1007711)) (node (node (lf 5570453523) (lf 8265069182209072152622) (lf 5570453523) (lf 5570453523)) (node (lf 66524816023593) (lf 14966784056) (lf 66524816023593) (lf 66524816023593)) (node (lf 7315693605) (lf 11409080362) (lf 7315693605) (lf 7315693605)) (lf 3522841)) (node (node (lf 3959644179) (lf 136352327729216) (lf 3959644179) (lf 3959644179)) (node (lf 1468220762757849094) (lf 129749620613188) (lf 1468220762757849094) (lf 1468220762757849094)) (node (lf 16040943823) (lf 134148204068932) (lf 16040943823) (lf 16040943823)) (lf 3391829)) (node (node (lf 6509830169) (lf 101161445556232) (lf 6509830169) (lf 6509830169)) (node (lf 12544308438262509764628) (lf 14093533192) (lf 12544308438262509764628) (lf 12544308438262509764628)) (lf 16577781975) (lf 83572547584016))) (node (node (node (lf 13624369291) (lf 7600842277067709333544) (lf 13624369291) (lf 13624369291)) (node (lf 131403384971431) (lf 1099000914557960212) (lf 131403384971431) (lf 131403384971431)) (node (lf 123709890928797) (lf 6789149506826970382372) (lf 123709890928797) (lf 123709890928797)) (lf 1958111)) (node (node (lf 10182981046451145187346) (lf 119859653066816) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 1116998273120780440) (lf 852063) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 135255904018598) (lf 120958225186866) (lf 135255904018598) (lf 135255904018598)) (lf 3211559)) (node (node (lf 51129505521685) (lf 131955623329876) (lf 51129505521685) (lf 51129505521685)) (node (lf 1695823) (lf 1004418179181199434) (lf 1695823) (lf 1695823)) (lf 7852679219) (lf 3473761)) (node (node (lf 1315106069458231300) (lf 129749620613128) (lf 1315106069458231300) (lf 1315106069458231300)) (node (lf 12618104422856248672278) (lf 134148204068872) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 16712114361) (lf 116557896908816))))) (node (node (node (node (node (lf 155655) (lf 7600923328666862616592) (lf 155655) (lf 155655)) (node (lf 125355601207428) (lf 666609717040283660) (lf 125355601207428) (lf 125355601207428)) (node (lf 135804116164759) (lf 738667309266403340) (lf 135804116164759) (lf 135804116164759)) (lf 8389615723)) (node (node (lf 9887580933094851559428) (lf 113260972589096) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 1071961176664260750) (lf 14966620196) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 9298167940976811344028) (lf 765702101304426532) (lf 9298167940976811344028) (lf 9298167940976811344028)) (lf 8658067569)) (node (node (lf 117108525670547) (lf 1687630) (lf 117108525670547) (lf 117108525670547)) (node (lf 11585104751532957843482) (lf 15839518828) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 13282196222757368004648) (lf 12348604472) (lf 13282196222757368004648) (lf 13282196222757368004648)) (lf 3457327)) (node (node (lf 86322065875085) (lf 138552827412566) (lf 86322065875085) (lf 86322065875085)) (node (lf 13893197967) (lf 1099000918181838922) (lf 13893197967) (lf 13893197967)) (lf 16577896691) (lf 3195235))) (node (node (node (lf 2483134469) (lf 100065759117336) (lf 2483134469) (lf 2483134469)) (node (lf 100617059360903) (lf 76972189843468) (lf 100617059360903) (lf 100617059360903)) (node (lf 2040033) (lf 9396092940) (lf 2040033) (lf 2040033)) (lf 2072701)) (node (node (lf 9731956871) (lf 9298023796645367906344) (lf 9731956871) (lf 9731956871)) (node (lf 1499191) (lf 1004423674189283364) (lf 1499191) (lf 1499191)) (node (lf 12987084341976450695200) (lf 90166933356580) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 17248821441)) (node (node (lf 10268893319) (lf 123159664394326) (lf 10268893319) (lf 10268893319)) (node (lf 138551351525532) (lf 122607895085112) (lf 138551351525532) (lf 138551351525532)) (node (lf 16846250187) (lf 15838576710) (lf 16846250187) (lf 16846250187)) (lf 3408193)) (node (node (lf 778273) (lf 8855446078252865290324) (lf 778273) (lf 778273)) (node (lf 63228026200147) (lf 765688905285599240) (lf 63228026200147) (lf 63228026200147)) (lf 13724918087124272316500) (lf 3539313))) (node (node (node (lf 11208351879) (lf 136349643374616) (lf 11208351879) (lf 11208351879)) (node (lf 57728185999369) (lf 1098983321835044876) (lf 57728185999369) (lf 57728185999369)) (node (lf 120410684874907) (lf 7748371182666264117268) (lf 120410684874907) (lf 120410684874907)) (lf 17249050869)) (node (node (lf 9731956877) (lf 105564793733166) (lf 9731956877) (lf 9731956877)) (node (lf 9076653869361651925142) (lf 122606687420454) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1925351) (lf 129753513033766) (lf 1925351) (lf 1925351)) (lf 3326221)) (node (node (lf 101715094462613) (lf 8265123229802647207990) (lf 101715094462613) (lf 101715094462613)) (node (lf 1441222253865320480) (lf 14965850180) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 138554573168868) (lf 1098979471933341752) (lf 138554573168868) (lf 138554573168868)) (lf 3342663)) (node (node (lf 1564823) (lf 81370235961352) (lf 1564823) (lf 1564823)) (node (lf 1744981) (lf 90166933094408) (lf 1744981) (lf 1744981)) (lf 2023543) (lf 3391869))) (node (node (node (lf 2885804043) (lf 116558702215196) (lf 2885804043) (lf 2885804043)) (node (lf 2885984269) (lf 909808494965243924) (lf 2885984269) (lf 2885984269)) (node (lf 53332555767837) (lf 134150351650836) (lf 53332555767837) (lf 53332555767837)) (lf 2105591)) (node (node (lf 12013723795) (lf 116560447045686) (lf 12013723795) (lf 12013723795)) (node (lf 106115288719513) (lf 1826886) (lf 106115288719513) (lf 106115288719513)) (node (lf 15906676901) (lf 134151828045866) (lf 15906676901) (lf 15906676901)) (lf 3359007)) (node (node (lf 12550643867) (lf 9150593972437638709312) (lf 12550643867) (lf 12550643867)) (node (lf 58829174300683) (lf 122609103093830) (lf 58829174300683) (lf 58829174300683)) (node (lf 8855513644349823500462) (lf 1098999263142936668) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3539287)) (node (node (lf 10805813393) (lf 12818366472) (lf 10805813393) (lf 10805813393)) (node (lf 121510330785941) (lf 945853783786012680) (lf 121510330785941) (lf 121510330785941)) (lf 66528440393833) (lf 85771570872336)))) (node (node (node (node (lf 1138821) (lf 116557896908816) (lf 1138821) (lf 1138821)) (node (lf 30239321546759) (lf 1004392886252634124) (lf 30239321546759) (lf 30239321546759)) (node (lf 16711868629) (lf 93467883945996) (lf 16711868629) (lf 16711868629)) (lf 8255266907)) (node (node (lf 702640716170477700) (lf 131952670539816) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 63225878470707) (lf 105014366863396) (lf 63225878470707) (lf 63225878470707)) (node (lf 1826911) (lf 11006410788) (lf 1826911) (lf 1826911)) (lf 8658034785)) (node (node (lf 702645114753925252) (lf 1835104) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 12550758555) (lf 16376389748) (lf 12550758555) (lf 12550758555)) (node (lf 7449976939) (lf 12348883000) (lf 7449976939) (lf 7449976939)) (lf 3359031)) (node (node (lf 88521223348365) (lf 138553095848026) (lf 88521223348365) (lf 88521223348365)) (node (lf 1843407) (lf 1062972121699680338) (lf 1843407) (lf 1843407)) (lf 16577880275) (lf 3211625))) (node (node (node (lf 4630814725) (lf 119856968712216) (lf 4630814725) (lf 4630814725)) (node (lf 1035927981128999046) (lf 122604942311436) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 1794139) (lf 8707691942095406694412) (lf 1794139) (lf 1794139)) (lf 114852675792889672658419804)) (node (node (lf 13892706443) (lf 119858042454056) (lf 13892706443) (lf 13892706443)) (node (lf 93696104730989123407757334) (lf 1062972118612672548) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 15101304993) (lf 8117513238520078680100) (lf 15101304993) (lf 15101304993)) (lf 3219847)) (node (node (lf 14429642899) (lf 131956428636256) (lf 14429642899) (lf 14429642899)) (node (lf 532543) (lf 1004413779926663224) (lf 532543) (lf 532543)) (node (lf 1941613) (lf 134153975529546) (lf 1941613) (lf 1941613)) (lf 3522881)) (node (node (lf 778263) (lf 9298240000213807661152) (lf 778263) (lf 778263)) (node (lf 12470512451469814947858) (lf 1098955282677071880) (lf 12470512451469814947858) (lf 12470512451469814947858)) (lf 136905641320661) (lf 3342709))) (node (node (node (lf 22541666164743) (lf 92369446043676) (lf 22541666164743) (lf 22541666164743)) (node (lf 12349415590) (lf 1004396185324437524) (lf 12349415590) (lf 12349415590)) (node (lf 8191345281055680184474) (lf 7748380189865518874644) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 139104664527069)) (node (node (lf 1543675923) (lf 138550143057966) (lf 1543675923) (lf 1543675923)) (node (lf 35737953558569) (lf 14966669354) (lf 35737953558569) (lf 35737953558569)) (node (lf 1876069) (lf 945847186716393510) (lf 1876069) (lf 1876069)) (lf 3178773)) (node (node (lf 12416393365) (lf 8043735281518988918842) (lf 12416393365) (lf 12416393365)) (node (lf 178127595274309) (lf 115455096930372) (lf 178127595274309) (lf 178127595274309)) (node (lf 7449960527) (lf 9003074058645175894072) (lf 7449960527) (lf 7449960527)) (lf 3457359)) (node (node (lf 8191210140627507527822) (lf 122606552645640) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 64327135158341) (lf 91266444738568) (lf 64327135158341) (lf 64327135158341)) (lf 7986667575) (lf 3359103))) (node (node (node (lf 9597722763) (lf 131951865233436) (lf 9597722763) (lf 9597722763)) (node (lf 164933992218636) (lf 990873288258060308) (lf 164933992218636) (lf 164933992218636)) (node (lf 12839366271999406669852) (lf 1098959680724041748) (lf 12839366271999406669852) (lf 12839366271999406669852)) (lf 2056439)) (node (node (lf 14161436819) (lf 105565599039546) (lf 14161436819) (lf 14161436819)) (node (lf 136901614297241) (lf 14093639762) (lf 136901614297241) (lf 136901614297241)) (node (lf 7449944167) (lf 1062942977796128810) (lf 7449944167) (lf 7449944167)) (lf 3522847)) (node (node (lf 12550627467) (lf 117661569302606) (lf 12550627467) (lf 12550627467)) (node (lf 1486246156383641610) (lf 120952655151174) (lf 1486246156383641610) (lf 1486246156383641610)) (lf 1657395039200723052) (lf 3178845)) (node (node (lf 12953329817) (lf 122609103093768) (lf 12953329817) (lf 12953329817)) (node (lf 16443416725) (lf 120952453627912) (lf 16443416725) (lf 16443416725)) (lf 13872528070710259515448) (lf 7822176171160722800656)))) (node (node (node (node (lf 1204363) (lf 85772107743256) (lf 1204363) (lf 1204363)) (node (lf 10847144907794660253702) (lf 9396019212) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 2040023) (lf 765688909446594572) (lf 2040023) (lf 2040023)) (lf 16980599003)) (node (node (lf 85771571798148) (lf 8264961092519480180776) (lf 85771571798148) (lf 85771571798148)) (node (lf 1378164162030886930) (lf 90166329393188) (lf 1378164162030886930) (lf 1378164162030886930)) (node (lf 778319) (lf 120957285662756) (lf 778319) (lf 778319)) (lf 8657838145)) (node (node (lf 954848892909928580) (lf 116562057658446) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 9224227823600260169882) (lf 105015306403890) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 8255266891) (lf 13556596804) (lf 8255266891) (lf 8255266891)) (lf 3326265)) (node (node (lf 14832378013) (lf 136355548954736) (lf 14832378013) (lf 14832378013)) (node (lf 15101190289) (lf 1062970465587028060) (lf 15101190289) (lf 15101190289)) (lf 16309182643) (lf 3211631))) (node (node (node (lf 90169886736517) (lf 100065759117336) (lf 90169886736517) (lf 90169886736517)) (node (lf 22542605918217) (lf 990896930777956364) (lf 22542605918217) (lf 22542605918217)) (node (lf 67626072694811) (lf 1098955282677547020) (lf 67626072694811) (lf 67626072694811)) (lf 14020102025498824900700)) (node (node (lf 7600842263877932630150) (lf 8265069178910537269288) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 101717107859607) (lf 12819152934) (lf 101717107859607) (lf 101717107859607)) (node (lf 942181) (lf 93469628776486) (lf 942181) (lf 942181)) (lf 3350935)) (node (node (lf 7896026202252887867526) (lf 105565330604086) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1581247) (lf 1004423675531460664) (lf 1581247) (lf 1581247)) (node (lf 13429788193594314408036) (lf 134154512400466) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3227973)) (node (node (lf 1319055) (lf 122606687084582) (lf 1319055) (lf 1319055)) (node (lf 133605361361107) (lf 945837291111350280) (lf 133605361361107) (lf 133605361361107)) (lf 136905641205973) (lf 3424633))) (node (node (node (lf 9740061023700435124228) (lf 100066027552796) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 3959775243) (lf 1004400583371014164) (lf 3959775243) (lf 3959775243)) (node (lf 1810525) (lf 101165002326036) (lf 1810525) (lf 1810525)) (lf 9445872513900345131228)) (node (node (lf 5570224147) (lf 116559910174766) (lf 5570224147) (lf 5570224147)) (node (lf 66524279136297) (lf 1062972119015325738) (lf 66524279136297) (lf 66524279136297)) (node (lf 7047258149) (lf 97867943788586) (lf 7047258149) (lf 7047258149)) (lf 3326229)) (node (node (lf 1946378251) (lf 119859653066816) (lf 1946378251) (lf 1946378251)) (node (lf 1459221260487139332) (lf 12818645060) (lf 1459221260487139332) (lf 1459221260487139332)) (node (lf 16175194343) (lf 120953259130948) (lf 16175194343) (lf 16175194343)) (lf 3195219)) (node (node (lf 6509830173) (lf 778248) (lf 6509830173) (lf 6509830173)) (node (lf 51132995510293) (lf 12348489736) (lf 51132995510293) (lf 51132995510293)) (lf 16712130743) (lf 3506559))) (node (node (node (lf 11476787339) (lf 8043735265026314502172) (lf 11476787339) (lf 11476787339)) (node (lf 11142328850567594819598) (lf 1062954525352886292) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 121510733455517) (lf 9003001981259928535060) (lf 121510733455517) (lf 121510733455517)) (lf 2023663)) (node (node (lf 46731190542357) (lf 1572928) (lf 46731190542357) (lf 46731190542357)) (node (lf 136901614182553) (lf 14967079004) (lf 136901614182553) (lf 136901614182553)) (node (lf 6912794663) (lf 11945934898) (lf 6912794663) (lf 6912794663)) (lf 3309861)) (node (node (lf 1286173) (lf 117661971955796) (lf 1286173) (lf 1286173)) (node (lf 128656686538890) (lf 134153237332038) (lf 128656686538890) (lf 128656686538890)) (lf 140753663541484) (lf 3375457)) (node (node (lf 15101075617) (lf 122610311200776) (lf 15101075617) (lf 15101075617)) (node (lf 65426781003847) (lf 990907372917112840) (lf 65426781003847) (lf 65426781003847)) (lf 16712130745) (lf 100065222246416)))) (node (node (node (node (lf 1409359877) (lf 92369177608216) (lf 1409359877) (lf 1409359877)) (node (lf 127005338443943) (lf 860288693293219852) (lf 127005338443943) (lf 127005338443943)) (node (lf 16711950549) (lf 9395814412) (lf 16711950549) (lf 16711950549)) (lf 16846250203)) (node (node (lf 5301723147) (lf 7822284270745919422504) (lf 5301723147) (lf 5301723147)) (node (lf 133053390700723) (lf 945860936114782244) (lf 133053390700723) (lf 133053390700723)) (node (lf 1827023) (lf 828752498369429540) (lf 1827023) (lf 1827023)) (lf 17249050817)) (node (node (lf 5838675991) (lf 119860995244116) (lf 5838675991) (lf 5838675991)) (node (lf 16980123805) (lf 105015306682418) (lf 16980123805) (lf 16980123805)) (node (lf 15906726091) (lf 15838576708) (lf 15906726091) (lf 15906726091)) (lf 3506491)) (node (node (lf 14832345229) (lf 8043744299713359953998) (lf 14832345229) (lf 14832345229)) (node (lf 131956429406352) (lf 134153237332072) (lf 131956429406352) (lf 131956429406352)) (lf 68727597867093) (lf 3441009))) (node (node (node (lf 4764803079) (lf 8265006119719660945432) (lf 4764803079) (lf 4764803079)) (node (lf 57727112241161) (lf 76972794044428) (lf 57727112241161) (lf 57727112241161)) (node (lf 121510733439131) (lf 1062926485121990668) (lf 121510733439131) (lf 121510733439131)) (lf 139105067180253)) (node (node (lf 1224988445433233416) (lf 8855446054063609479208) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 135801968418983) (lf 122606687141926) (lf 135801968418983) (lf 135801968418983)) (node (lf 1594336947366314084) (lf 11140644902) (lf 1594336947366314084) (lf 1594336947366314084)) (lf 3260681)) (node (node (lf 31337759285257) (lf 117659958689846) (lf 31337759285257) (lf 31337759285257)) (node (lf 1581121) (lf 1098983324787834936) (lf 1581121) (lf 1581121)) (node (lf 1135039063399416036) (lf 15838576744) (lf 1135039063399416036) (lf 1135039063399416036)) (lf 3162439)) (node (node (lf 1269903) (lf 105012755791880) (lf 1269903) (lf 1269903)) (node (lf 981902380739747986) (lf 11006148616) (lf 981902380739747986) (lf 981902380739747986)) (lf 1135043461982863572) (lf 3539321))) (node (node (node (lf 1138699) (lf 117658213859356) (lf 1138699) (lf 1138699)) (node (lf 128655344124075) (lf 122605479165972) (lf 128655344124075) (lf 128655344124075)) (node (lf 68725718605909) (lf 115458653700116) (lf 68725718605909) (lf 68725718605909)) (lf 974943)) (node (node (lf 10134659219) (lf 8043735274921919152174) (lf 10134659219) (lf 10134659219)) (node (lf 66524816023577) (lf 1564740) (lf 66524816023577) (lf 66524816023577)) (node (lf 7852564549) (lf 115460130095146) (lf 7852564549) (lf 7852564549)) (lf 3391773)) (node (node (lf 6107127827) (lf 138551351017536) (lf 6107127827) (lf 6107127827)) (node (lf 1468229558850871302) (lf 129757338239044) (lf 1468229558850871302) (lf 1468229558850871302)) (node (lf 16040943791) (lf 1099008059235991620) (lf 16040943791) (lf 16040943791)) (lf 3359063)) (node (node (lf 4362346513) (lf 122607894986760) (lf 4362346513) (lf 4362346513)) (node (lf 14832804051) (lf 14764703752) (lf 14832804051) (lf 14832804051)) (lf 16577781943) (lf 7084234350616960499728))) (node (node (node (lf 13624500363) (lf 100066832859176) (lf 13624500363) (lf 13624500363)) (node (lf 131403384971407) (lf 1004393987374891044) (lf 131403384971407) (lf 131403384971407)) (node (lf 139103322218653) (lf 747687705076613156) (lf 139103322218653) (lf 139103322218653)) (lf 1958079)) (node (node (lf 10182981044251920580612) (lf 123158187999296) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 1116994424628641944) (lf 1826920) (lf 1116994424628641944) (lf 1116994424628641944)) (node (lf 66527500754985) (lf 11946229810) (lf 66527500754985) (lf 66527500754985)) (lf 3309863)) (node (node (lf 51129505521677) (lf 136353669906516) (lf 51129505521677) (lf 51129505521677)) (node (lf 61028197556295) (lf 1004423676739420234) (lf 61028197556295) (lf 61028197556295)) (lf 7986896947) (lf 3490145)) (node (node (lf 125905424130181) (lf 129757338238984) (lf 125905424130181) (lf 125905424130181)) (node (lf 12618104422856248573974) (lf 6051198665889813790732) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 17249018041) (lf 117657408552976))))))
set_option maxRecDepth 524288 in
private def p26720 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1ee43b147ab8f921f1a3b4c7c90ed11d763e4875c8e371f2438d47878fa21e1a35ac7d10d691d7e3e8875e8e331f4438c47998f321eaa3b9c7990ee51dc63d887708e971ec43a546c58f621b122a9c7c30aa51e163e087848d571f0435547558f821d52331c7d90cc51e5e3e986628f171f5c33147898faa198a3c3c7cf0cc5154e3cb8552897f1e1c25f47858f0a12fa377c78b097d1bb63c484be83631bb40d846eb8dd606c2374c6ef03611b9e37481b08d6b1b9c0d8400b8d6a002a359c6b300151aae355800a860b0cc4182430786620c1a21cc49308710fee24a83fa87fb12541fe43ff892a0ffa253c491094d129624884a4989f126c72f434d83c6313a08cc49b023107de0fb834c9adb1a5c6b64dd78b2e37fa6cec3311bad365619e8d9c9aff11e46bf4ccf806a3652142c33d05090a2e19e828a871b127c1c6444d89361132162c33b05890b2619d82c885970cec165431786720c5a204c49d08110b1e19d82c688ab126c22a445189361142227c49b089d114e24d845285df0bbc6674e8189ce37da103c4e9040d36c619d8db09c0b034c14a8e05020139fe3bd86d98f721b62143c229045e13e41434e7d88ca390a73dc189039d39e601683549cef13242de4e758e261d963c087648e231ee43884e73808e073a738c55b0aed39be0288bd69cdb169c735c3551cd31cec3d64c5181a6391a626cc4d18a1399e1f681129ccb1b543d64e6389f61802730c5390a76133272fc171023139763418281039d396e05880ad0031333e19d85d702520b1a627c4910d2e129a626cc4d189e0f6c6674c4d87a60f3c6264e5988ce390a72bc4c1040935461e98d509cab0f6c1e98d528dcb1cc43724e4383c6390a729c1610c220e8c21c4e5183da054a255c4910955393e2ab855509990b0e19d81290585358e3bd87b78f721eda6accc771ab20f446b14e4d8cce19bc32b4e47805a03fc66acbf706a933462cb8e4698a3314466a83d119a1392e53e8b9307a22d8a724cd2118ce0f4469b4e4781de0f02722c87108ce264a721c4910d2e129c6ed83469c8314ac2664e3f836606f40a94e3d837607240a94e3b81ca0f0a71cc49d093210b271bc49b093a0ef271ac4fb09f21a0a719c1e502a538c607283c09bab1a6c6ea4e2f89e600fc2838e2d80b21e6e3c886c18eea1b02381c79b0e0538ae04d82769c5314ac03f826285130cf41444e2789d20822712c4d50a0d1a9e2b1855f09990d36353834c9c4713541aa490384920b1c1184835906a23ae48188e305be23aa481c2d105b2240a41ac835104e0b4c4144999806a043a4c5c98b1332116c4c84e21997a08fc68e4e1f8052387626d83568e771dd439d4e1b89d216f236ac7750da9386601982009c2f00cc1044e158bfa0fbc0a781130b7e384e18f83009c23139432885bc9c1f194c706c3eb0b7d382e0c08bfb9b5e37245fbc73d0daf1c8c36b4bef97ee2fec1e78bee9c13131c26486249c0f153419a809b04e91e763e387c90f39381638686ce9c0737ac34c86828e1b1f043864e018a6a2652103c035040d37fe07783c4855b0ccc1564dfd80460d4c02a8dfb8d761cd26b6c32f1ad937e601183529bef00cc1024df580ea0dd26f9c16902ca0dd26f8c49d025e00640b181ce9bdf1c946f6c7d10e051b7e3bc87c90dbd37ae30a8de98c26133204bc5230acd024e049800f012d379e03a83769bcb0cdc35182e90699378e19b834c9bc315342b84ddf8a9a083413b4ddd80ea0de26edc72d0eff1e043bf4dd98062365c00c4dd78c2205841824621867218846eac5550d05374e24d83390c461a0a6e8c59701de0a826e7c0a91b9b07cc0654dcb8b0e13342e985c09b930f6c06981009b8f0b6c16a89369b8b135c0fe4dc38de61aee3e186ba9b8300fc09c80589b7f1bc40fe4dbd8c321a0a6ddc69b0cad36e635687329b6f19542a14db58c5a0f642d44db3861e073a3cac7b10f291ac635887ab0b5136c62f08135058d1d263a487c10e6536be26f802d1b5b0f6c1ab4dab87a603540804da983ae06c425386e70fa21dda6d3c1011b4b1bd4369c7990da5368e08f85cb028a17c436dc6db0f021ef26d0c3ef0225367e0db81b5051219dc1644d9d8ab60a22387c333023a173415785f10e1e1f443d941198c2e1142089c1190022044a6cdc52b00fe0dda6ccc0051b1d365e07080df039d365612482009b171c343e087a88df7362c37d4d93867a0a1a6c8c49f0aca0e326c7c57d05291d1637f87750e891e6e3e8879a8e7f1f043a446ad8d5a1cfa6c6c73f1b171f043c647178256073a35bc6b70e2d33ae289851119d51d6e358875a8f1f13cc1af46af8d5e1e3a3a0c6af0e811bf63e186fc85070cf41414d898d1a17ba6c3c7c10df5361627a85068d9703941f18116895307742488051095203142a3c77d02671e8c365412f825e04cc00c45438a8e130c2a14d83826204b400c4d81824e049400c4d7f8c2e05a422847c58e321f443e24347865e0d1a2e2c0e3054116fe2e284c50b7d303e607826d19c935f66018c9b04d632026bdc26d185535e60718d778b1a0a826bac16502d20de26a4c3d5079235226b9c2b105f935c6264829b046135be071801897ff19b43358bb1808e01240e74ba38062045a013cd6f004e00740108bfe804f35bc5d88027174535be00f802500562e926b6c1e30689) (q (ReplayFast.packedGroup 6 0x1bc437b86f315a21ab436086af1f4e0d8402b8505071a2d241fa80b90ad214443c2839f0af2161420e84ad169a114c1de4fa786720cf4295807f04c93e960178df90e7a1be46e24fa38d5e1e3c1b085850b0615fc02c85050a0e152c79f868d0eca1e2a7d0c0211b893e7e28987849b7f1aac6df4ed389ae3b4c6e24f9d9b8601627cdc497014606c27ccc6b30ded3696015813f1b493e5e26380130461377628f8ddc86b713cc1ad4f9588763772387c6850e1d1c2e19c833b01de165c15246638e16198a7c9c339067a3dfa7c8c339067a3b3a7c7c19906413e362c6829e9f033e2c19c81b903820cdc32a8f809f17139c70b4f8986720cdc1904f87806a389a7c2c33b066e053c7c1c5fd05f93e060d083209eff01cc12e4f7d830204026d2c0ff1b4a37127bdc5e505f93de6279803f06c13dde2798e249eeb039408a4f738f321bd27b8c62702ee0c927b7c4c5002208127b6c57d0b4d3dae32883229ed3222416788f89ecf162c71d4f659eca0b3c16a88289ecb206c16888829ec710ac17c4f6189d208127afc54d0add3d7634a8eb183be3ac2403c1e303c2201a7adc6a51d79165635085768b2316542c846358c1618d27acc5b10b721a9a77fc6670cee15da6d4c45b0c121a240eb8eff1b511d3e0f0809d0e9e12aa7abc021048213847aac0591ea7370c0fe4f51807a008c02c8dfb06a13d3e08f868f1e9b07740a186d90ef612aa7a5c1730c4611427a4c0a5014e006274ece9d06893d1e344845b094d3d163348bff05113b760f08edc9e8707cc79dc2f31e753d0618c8eca9e7f047c2e583fc9e7b090464c4f3b8d46378a79ccbd71a1e0914646471589563cd438a87829bb301cc6ec4f3783ae056c22e86de9e6b0b6408e85cd055d3cce613826d19313cc660d826d1919380670089909e5f04d42044f2d8b9617ba076c0ed01d2073a795c68f028b07740a24f29801a004c04a4edb8672059c0e74d719ae23b6a793c6930a6a182422d86348517086c1454f259cd21682791c26715053c860c88d968e4f0c1c39383469d37095430881611d360c1c393c71b0e4d3c760398f1c9e3f3bc41a94f1d8a42098278dc1e31d353c660ef8e070d2a37b439283449e2f18443e64f15813a07546d4854701813c4e630819918493c4609185cf03621c4c15642278162089c1444ec583c23b140614e538922047c72984aa9e1f13942de4f0d807a086277cc5651df13c2e14f84c51c2d3c2629482629e0f0e7c782ce8b016a1594714838c9e0719bc2ed85e11c6211423a7c3830e9e1df2780c0e305393bfe74286329dfb0f141f94e878d123a1a77dce5b05113be605a82888f9b095470387cd060d3bde00a810e8ea71ba43a94ef385ca378c33386691de51f3638d8704830b056430587cd03093bd60a78112860b086c14282830cee0c12779c21b05120c160e282c882bb05741824e8b816a3a2a778c5071ddf1abc39a4eed9d0a129a775c6d90e520d12774c4c309961702773c4e904053b961008203001e130c1304ee389ce0822770c61504c53b7e3b487788dc70d1c0c286e30e593b7604e80c09d8f3b1c1aa475f8ebe1ddc2554df1811637c20b1c16302ca006276dc2bd05413b5e2a6809b0eee1df46f681330f42381c76b80c08bb3176434145918b221a0a76cc55104e93b5e135856e9dab00d41044ed38a0e1abc3794ed182b2182c1834ecf8a42097a38bc49d0e2d3b360848105003139fe12a8306828b12ac73f81449d970a0c144855f04c53b260fe8ec78df21cf2762c54709551b2604d82550182381c6f686c89d8707b475d8ec1838a054a75fc62308a93af60f782f11bc53aee0f680ca9d7304a41634eb780220a8275ac4c505413ace018808e9d630d1c74e80c09d5f1e9c2b747cd8c6a1b9637287cc9d5b058430883068dc3061437080c09d471a5c7514eab82520b22754c261062d3a9e27382029d4b05a42294e939d2615ba36ec1730c46114a0a0c1410dba1db2751c1e31d363a86396877f09553a7e34a83469d3b1b3439647018152364a137c34704de1c043954e9b8d2e0d1a74cc77f0e111b7e0c286df094d3a5e30b84528f4f1cbc3d34e958d561cca749ce8f09553a461d184389d1f1dfc3d24e8d8ab6364a745c5651b253a262a882768dc304cc370475b8eb61ce2743c4a70c6a3a163d5877883ef0cdc0fb4e838e5a1dfc1a64e5f8e761bb272ecd1119b209ac60d4e538d6a1dda715c1e91bc5388e35986ec9c1707bc6f14dff83621e2a6eac4df1cd937266478db589be32726d4c68908d2129a6cfc3cf18b1240e5d48be304d62f423eccc271a7e09ac67147d7847e32623eac55b05091f4e077859705451f460068015022d1f3e26f8dbe8f930cf472e47c7920608b23e1c4911b511f0626c8db48e1f0b6438747b98926394a3d8c0231c451e8e30a8dd48f030cd47154775805a382a3a8c1b91b3d1cc60168dc884eb0cd413a42af86660aba13bc33504ed0aae19982aa84f30cd413c4345865e0d121a1c32f06850d0619783408707125c1c146e98e621ba2397c7310e5d1c8639887208e2b1cc438a470b8e621c2a36ec7310db906c63c081b08dc71e0437147238f021d42366c7810d99002e391800a8df31c8c37c46c78e461b1a361c7230d851ace3ba86b28f431e8c3d0474f8f461d3a383c7a30e0d1c063d187008ec7) (ReplayFast.packedGroup 6 0xf6c51b8a47041b194c54f405f865a286c1098a1301a6138c017829106720cec19e88e711e6232c147820d03fa1bc437c805e8427034c12c82128d6b1ad4392421385220ce419d833d11ce23cc10988ca84b3034c271802f07ae0f6c51b8a4704b2287c12dc5fd1c1d09661488257855208d40fe86f11b0e1c3414a84bb043200f44df420f841e29441eb8f89033e2bca107c20f1f262b32108c339066e1bdc37a86d50f3204047b885a8841f2b64528820f126a2c2a107c0d309c600bc1488339067a15f476381fd11a2083c108820d11a6095c12c8e228427096c1094a5b89c6296a49ac339066e2d3449a82690646194453b493580da0a4419e82691642034c46888cb0427138c017820d042636fa468c33906760cf449a825511a12c8619c83371ed62c825a6cb4d13f609a45c04b4d84d22c0c3288b4c842b03742c283b080bf0a4419c833d042a084c37786ab0a1a017c1324b4d89ca147c2a24aa58bfa170254fc5fd0b7d2a6e3488a8f8bde0d14540c72f0f7d292e3488344948310c448f4a3d87da3bd24e5ce6b0b51010603380410015253e32985be91bf10c41d846818676239a196c32d1396282c385833906760cf419b829d1e020a7c00b84cb0b1a09945408323153e2a3c52583d10cea0ce4340866d067a0cdc190819f1afe2a941f986571bba2a6c218894f04aa237a4e5c33906763eb414f84c51396385c52349cb86720cec14f84c51692272c70b8a0493970ce419d829d053e1314265833d002e09942bc8a41139628f470b8a24947b0f6c70b82911426144c4df8a3d0f6213d472f4a41969a290419c833b1e152d365a48339066e3e041914ab1827e391a4e5c32d1396137c26c8a8f144a3e2c5ad49cb865a2d3426d8fad1562291c7c58ba0865b0a344e584e309c20cb24e5c9cb142a0ce419d829d1f5f004400b80909723004c0484b578022280600b808e93972d5c5a489cb1f5200bc5398a0107b626d2500cfad01721c2c1488b9114020f4401e8e569f5b0ce419d8f8c9f530a446d6c23713a92d5e4e58b5680a700f409f8052969b0a341964b4986720cec78049cb86720cec78089ca95a317b42d349cb9396294252dc02f052208e47638dc49397296c01782910472371437b873b1b5a00bc14882391b8a1c2c19c833b13963e345c84a5b8e162d34512829109ea08e4146833906760cf414e8f01053e0cb4066801714b615e4265802b07a609946e28ad10de21d543c283b10a2614642178b5b1bba2d227d3c43106e13e961348acc9f2f13cc2824f658b160f0272bc02306aa37ec02b4ab7805e26d2554c19d022d0a4655b8aa905212e7e1f083c0973704e47234ae5848e008c39e87350d861abc02c82d91c492aa65548adf173e092456d8b9b173e09244ea8e5704662b927b1c4c11c2d2b96011866d067619ec19b8ae5164604e471386011069395e0118b9f049208cc01a8adb14a227445724b9f86760cf4114800d06760cf472b822a97372e6c01189d497371b0c39e835296ef131c2a24b7186720cec19e825f1f2e0972554caa916ae136c5cd84df13f62e7a554c4d515bd0a461488aa909ae13545474aa996ae138c554429185222ada5b4c7110dcd16ee32884e50b762d0e265853c967f0ce419d80e305492cce08f8f2d0db71b6c0a14b298ad214124a2c2cf12892c5e28f8de694c3139432785ba93cf10741cf49e18f32169a148c291150527167b2887e8aff0fbc32885be852319b419d867b067a0a444e28b7116862ddc017857f0bca18044f3824503fa1bdc379873b0d5e1ec471283c7079e0f6c2768b6914c208c4072814f001a04522bfc57f162e0cec19b89130bda2ca417e814f0272276c53049c593c2271457d49db87b631424e2c33b066e276c4e285e513da08cc7b149ed805e27b40fe49c5805e0cec19b82fd05f604e411981fd0dee1b0439d8355164628041ed814f13892c8e01f805893b713cc017866d067619ec19b86011226276c01f824503fa1bc437b86ad0d821cec1b080590f620fd409c83c7106a10b459f84ad07aa2cca4edca010bda276a4f0cb57164627827d1c6011ef717b44894f55805604fc1208f54852327ec1484b2389e60cec19b8245004200fc0fe86f70de61b0435780590a0e04e42f2883505fa2c8a5b0c53d1623132c2de4aad82723dea54ac00d002a04524fdc339066e3daa4f6c6f30d5e3dda4dacec703f91e3e017878f03f90a4614889b493a300fc09f805893970f4476349b595b215fe19c833b067a0d8e14f829d09920054118432d86720cec5b08f8d16210a4657d8291065a27ec1b1857f13d924ce39983528aff3e9c13489d086c70d8c33a83390cfe0cec19e857f098e14b4118801304b91e3e37b873b06a515fe19c833d04d2097c566432d93960a4619c833b067a0cb41198245045208ac5478a95155a00e400984c709da008c1328a8105222a6c1bb837d0f1e1ab43998df88523144c19c833b00da0d4c39987850d560a4c1488932865b2b941968fa5151e26d45568fa30afe2a6a7d1c02309e600fc28883530e661cf439a86ad0f0a1b0c7d1457f804626d4279803f065a3e9c54085131f521e4437685050a0e16142c1857f0d1a15ac3c5876506a61ccc39e86ad0d860d8479f80589f571bdc7d4c73b1bf13e96279803f0cea19fc0e581c100423e945ad8dc504d2))) (q (q (ReplayFast.packedGroup 6 0x5fe0f186971d060d12090c14f1fa5035e0218a6914ca297c0148aff09aa0d4c39b87950e7a1b1c03284990936127c06b848509063b1c0bb862714f6021c28888770a6d035e52f802915fe13541a987350d5e1ce43cc873d0d8e019406d84990936127c1e383eb07be29f4536857b01ae140c2d085690c4e0e7c24480b902ee021a06bca5f005213541a987330d5a019406d85ed139200fc4fd8361084a3a3c5c7404395fe146406b8a6914ca29f45388a5f07aa134c01483570e661cfc03280810376070c0d0804306e2145c28a84bd06da036c356838102fe04841b0803f139104861ea84d300520d5c399835902421aaa0bfca7d14e2297c1ea849b07420fcc4bc412182420f54269802906ae1ce43b9879913621274247849b14da375c52b80d902fe172c2d3417f87fa1d9c3b186e90f1205fc251846e8087036c1ea84d300520d5c39c87990e661ab44d8849d091e126c218843314da375c52b857d1eda179c2f587850a2a0d943c5876507060fec1fe804306bd0e0e24c849d093e268422e887481b713cc53240d795ee146457f8fd115c6135401480d701b62df45c383c90af60d5c399878509e62d9a06dcaff09aa3f445788029079236b43a4835681af035c7e88af081af12f425c8af70a322b8c0148aff09aa123c1e483570e661cf43aa86c7168e26f45c389ef075208541d583b10012001c06b80db1fb2153c3078ac10d7a0e0c05d8e57048a091c54e8ccf165d0e0e3a983828d7b00a40bf80bd010d183e3998d87005208fc49a82170d7a2b940518f10875300a426a83c906ae1ccc35683a913f62d9a1d4c60f137a00a426a83c906ae1ccc2478fb11fb60ea404f87229fb7126424e89848e47153c4de8499091e25ec21189930bce17ac391878a9f63153c307802909aa0f241ab87390f3212f422d85a10bce17ac3c3878b0eee1c8c0d284aa8e471c8c1c14e8f87520d643554b9989aa09142834b8f8932126c4c48f4f10812dfe04e8ec4968f2bdc56ac43109362432569c4f3168d1af60bf80bd0d7a021a21ac435086637fa520c49d09363ec243bc0b90ad20e7a28ccaff0a3221dc5208ad292671cfc4994ad39f0e2a9c136826717323f7456a4a4196fe3dac3398e8f09aa00a452083530e6e3f7c5c784e51f0e2a8c1338fdb15a53f8624c849b08c23f9a520c3c914813a3e7b586730932126c5a8843114822624232898f0ca22d7c7c3826d15252e16747856e96ff3dac5be8b7f16960f247f08b850932126c4bc897b08b619444c04fdf8e963f7a43bcf6b010206ec0e1849b14e229a40d08a6d08623fa443b83c914bd3fa65348a711ed629b421886731482126424d8fe788ce262228cc08115fe06ec0e183c707de29c453481a11fce29ec52f84d500520d5c28c8732949f10c410a45198ca21d5439f83c706520f8453684311b5a085428c8a570612293a7f3c49d09363f9c536858b078a00441368e2714993f9e28883c71b5a1cfc3998e1f14bd3f962c68fe381c60a8a7f0c26d1f0e2a727efc5111b5a09b47c38aa29fbb13947edc65116b53f6624d849f12e11af635e80569b57194c241476d808a13dc1af476b8af639946d547219ac617c22c1c49b1b5616a421cc17707ed01062be86d709be1cc406985a90b4e074c0ad8583052e0a542318439023a1dac3b687110e421ba479a80411da13f5e24c849d091e126c24f89ad1346048c79f809f0ec61b9a7eac57d0b513f4e1f68e389b470b846d14fd187c63e227e7c4990936067c2424fcd8d621ce25bbc4c116ed3f2e487885b08ba24327d2c49909363e927e4c64f07d63f2237ec6fd0e793f2624c849b09053f1e24d849f00fe14ac1bd4fc58ca6121a7e1c58d05450fe6329848887ef189c244437f87f20fdc1c0837f1bfd335606a80a199aa03ea04fc09f01421aaa7e0cf0d1f1606827dfc4e91c2d3ef624e849b1bad3eee18483209f730b2c17e4fb79e1a3ed67c386569db303fc732ce650b51261e0518ed89307127424d898308b6261a7d9c49b09321b160ce84848d7b1b1435e45719d1e15c27d8c0e507893e9e24e849b019a03540698a35143a165c1e24fa58c9e120a7c4c49d09363cba7c0c0e313313dc61e383db07a2292451a8f6b8b1638da797c0e5077d3c362738ed49e17126c24f8f018a3e0dca763c4990936195424146378d1218da2c1c5830c160a5a17ac1ef05ea378a6dec69b1b79388e17582c89b7f3bbc2824b9f81da2e7a6d6c0651f4d2f4e1338bd2974312f41d84a418742115c5204b818c2e1132520c44d14812d6e2908544969b14842a04b218a3e0dda58fc261098e08b253bc52b06f129ce09c842c80c301843554a5b82a2052c0e74a37890605a42464a2b8906123450fc16908a9284e18482a2940b0194288836e93f713cc01f835e937f0ac4117493589ea3c32469c4f30a0d234615882a08dfb1b5c07f46d58bc23cba147c11704b3005c04a42138426286a12bc75b06ad084e271802f05223e1450f8a2b055208d427b804503fa086437e86f2841f0f24520405f942a2a0c56f805f078e0cb41098257041e296c58f420f93f62c2c06982910afa36b4107425794b629ca109cb031f263e9202fc05f15bd0846270857d03fa0a5438686f0841f00ac270821103f9017e541832d052200bc271820f14362814069805f04ae287a02fc05f07ae) (ReplayFast.packedGroup 6 0x126424d86f103fa1e2c553436789aa1434288860f153a07f47d589ee8083036c0e486790082010c2f38a55142229fc7e884d7158612f42a7875315760b241218d791572161455e83670afe07f456486f10eca1e122a7cacb079e2af225ec04114aa010c50885e714fe3f4456184d701b61e2456584bd0af604e42c18abd06ce39b41aa85e50e663f4c3aa8785158a14343078ac10a9e293c55c45838f122b2c02085e714fe135c2c18ae68f13010452a85e714fe135c3a98abb04862af41b389b4897b010452a80431422179c53f84d715ce2b2c25e85839576090c2f689ed157912f60a7882d029e0fb44178ac480830aac4fb8abd09aa391c0208acb097a0aac5738abd06ce13541aa87350d5e072433c81391c7217942fe8f7715760b2416a88e68b033da44734041897a0aac55e836709aa0d5439c879900822b0c4fb857b1c8e169c09c8788897b0aac55e836709aa0d5439c87990e7a1b5c0208ac3097a2b141f58acb0af612642c144bd85562b9c55e836709aa0d5439987550e7e010456189f7136e126c24f837f15823f1c7858df5156a2b241358a1086ff1264247849b093e10c41d68989076225c425e8581084a108c1b88841131a01ac0ee868f06fd28be2188ba11b59010655e849d13ee0aac24c84d506ce01047b58e37159615e47368e470bca29ca020c3550e721e6439e86d70e661c3424e849b1bae2ae41d089f7136e123c1ef83e1158a2b2c2be804093ef127424d80d501a62b0c6eb8ab886cf00b401785e714fd0aae1e383671ed6291401584d715ce126424e89f716a227941e6824505562d5437b8a2f0d8217f45398b2293ef0f1c7b5802b09ae126424e83d113e627dc12282ab0bfa1bdc21686c11b810d9e522802b078e2b9c06d849d0936127c5348b6307a62d441df8e37019a005c2bc84cb06f62d2c1b389e494d3291401583c701e62b9c06d849d0936127c1ed8e4b077e38dc06680170af2132c1bd8b8714060d9e26b803f05561bc435686ab0f0a0d9c4fd4a45948a29a45368a9307b62aca536c3c701e6127424d8a6d14f60f6c7258a71159529ee1e3849d09362af45a88a7184920efc7b78e3694db0f1c079817894d329141e38ae71ed62d445518ac309aa00b453489f7966203cc4f98e3d13ed29a62748249040529161e38ae707a20f341e98b6316aa096c517ca2f09a23e945af4a4189d22a92517c9e5003e03cc71e8b2713ef38e4123813f0bca38ba4ddcb3713ee05f600f89d082f319ac24c849d0cf238f4300842c80831cc47368e470b520a540bc817d008211a47eb47898bca38e23b2c50d0a22183c560471381c6045a27fc2b105f513c612284d71b4a001c7aa43ff83323aca1accb29073d0abe1e8835681b7036c56942ab848a07f206dc4f31482036c1e383db07a22de47b58b6c81b7290401684b501b613cc27a82ab16f217f41aa873d0df21ccc38682cd09e212ec2768abf0f1227ac1578b190b1a0a84489801509fe08bc0fe824906b10abe01683550e661d543868499093a034c7238295027204ec157842d0e260f843b28b6d07fe0eba3c4c2a705622c640698294855729040168a2f06b213cc27a80db09e213bc25a84bb1cda17ac27f8abf005a0d5439c87990b5239b416689bb091e092452287890e22295c58c82ab056221fa52bc02d06aa1ccc38680d3052a3cd47234a458492126c304888a945f12d425d8a2e948313cc06d84b50976179c52a83591fa21d4c0178b6d16f20f3c517ce6d06aa13fc7644a099ee607f2417c499093620c4417845d0332205a3c5c19b0909036e2798b2d096a036c7de89eb0f162db456980d507a22ac23c5ca0909e6036c0218a550f1628ba504c4f3165a19ac33c8fa316f1036e50480db09e62cb458c80d313d6290425a83c715622b4a520c4f3165a282406d89eb027e38f433586791c72180441684f31ed62db41e88ad2941313cc59680f308660d641218a09005e2b4a504c4b503fa1bdc39d8ad3096a0d4a4dec2451f41153e52a814f14aa038c2a789b1806206640874877899613142a2487580e609823c5c0e303320fbc5d1476783322e8a3a9c5fd0ea515fe52a8043143215fc21581991b4115fe2bf8a548ea7053c1f78e388e4709144ec46bd85620a7a307c49b093e01d41bd45e7886629522d0c19b0932126c1f68484886710cc2a7819b0932126c24283ed0865153e0218a188a33038c55445178a221e1225cc4d11f3d10ce339866b097229547da8a550972010c21985170a3219f433981cd0cd6070c0cc8e171c32333c144832b0652130c2628ebd05ca26642e280171d51146651d8a450c5a3e1c52445179f0e145c33581bb149206646f1832a8a2f19ac0dd8de30a3218b428b8a448a3328ec28bc199065514560718eb51da9140e15083168867295476a84c3098a290457b849b093e0dcc24d8aeb08662bc225cc0431e1a3e2c50444338862263a1f8c3e11ed5010e0218f0b07e10f961f28f6a87e30fc4219804289473bbc71244339f8e09ac56743f1808629ec1f88aaf0936127c1b984c31da90fee00b810e87e3010c7e383f104da099c56b43f19e16010a06bc1770909010e1f880d71f66010a1f8c04307da035a1d4c4f5007a08fc10b4383833a126424d83f11f890e0626b84d509a62a4c7c38b6286cb1484131435f87ce3e221acc4f31531)) (q (ReplayFast.packedGroup 6 0x1f0e27c824e8247048c3e14fff8a46379a7fec0e5021d3fee01880950223005c08847c58f8a18d27fcc45b12191f0e22e815b0f853fde292825e9feb14d448a4ff381ee22227eec4771fb91c867d085cb0e4118de34484650c6d3fc60a98ed504a11666327854487770eec2cc4fef83c212aa7f6c4c90996159a788c11d0b9a1b6a098c2c7058a04c411646e79e221b9a0c1c46b03053fae018810e9fd3146c29f4fe78a4a21d27efc51b0a8124b62b0892c9fbb0edc5124fdb843a012a7ecc59709993bce1728ef30ea3086c3a84fd78b1617027e8c16903413f2605b81ce9f6b01dc130485388aa1b960de84088c6703dc42941838c661b940c14fb38b3e22227d8cd7f10513eae130807701953e9623c8ea48db71b6c2f74fa38612097a7d0c68f09553e7e27482509f3704d41654eed88aa0f7c24646379dda18da7bec7850d713dce09183fc9d9736b4765486390c603dc4914f3585d21802462c68f118939d6474811d1ce9215e42b80f711cd39d647489270b9a3cd473a83fc9edf1a2423284a697ef0b7c5fb42ad823a0ab27b5c453089a05b41e047158d1e077438a4f698d2612aa7b3c24b04a2086c17e4f558506073a594c4c309822ca22f8c5cd05b217c20a2c69702893d4e08e869302893d1e09a82c89e8b00bc0fe4f3d833e21a2741c0eb1d053cde7a980569e673a842294f118e220ab2785ce251dde0d3a76fc19f06553b260188e229d8701d40484ebd8a6a257a75ac173062d3aa62fe83009bf737ec02e4e3d809238f26e0c03d16cd36b60568dac8df71bec282496392c635fc4d34283837e37041414ea182e605a41944e8386160a8a73cc4810cad39b62e6811d1bfd394e34781dd0955392e0cc8092940300c45004e3d856e08ba711c071031602526efc429084e0bf26eec03f1cad3706187807b1d9536f6187826297ef076c5fb4dad80e60a0a6d3c31b0545369618f80929aff078c5fb4d719b2e043a6b1c1c501952fde34b8ea11ad92e860f98de2973f15941cf4a01833228040874b8f833e024a5bec0ed078929fe10d8a7e96cf008c02b8b559bf637e25a3cd6309552d0e0548282967b1cec5384b3784fa159a596c07301212ca61c98566963306cc0df80ca960f039c1504ae5870a379a56bc57d15a7034c14b4ad19b7e0d4a565c03504012b260f380ca958f034c6c747b38f6617ba562c27d04bd2ac626a8ab095870fc45cf4ac183ba394a55fc52306f12af62698ad093a3077c4e84213865a084a3c5c4590f150abe01682ae80a708ec0294abb809235c255ccf331a7d2ad601581fc8a9f0f342a74aaf89aa39e2554c3391b792a9e0148356954b0cd47cd4a9d81623d1254cc3351bbd29ee2718a7a950f1a946f149f7826227da49ac23f126929fe0948e22886703cc21943e987d23d9a53ec49b1afd01060208ac694f700bc1a94a7386460cac0b3831694e313546fc475387a61d4a536cecb04b929a601a8aa8948b365c08b42ad8b9a0ab251dc07300de364a0cac017002203240ca808e944b05a42284a198cee19c42cc8e4e942306f40da81a093ef088416449ed848e3cf24e8c3411bde1e024ddc1e7014e073a4dbc0d3074926d627a82168427084c51249b38b220a8a4b8c49f0156073a0a1c1db0285216642c88f901ee20a2496c55d09991b8e0eb86970dc5249629a86870add110e03e844306f1237e039826290d319a4338865685eb1a8c17a484983ca20be761808b011236040a9478b8f723b7c252478983c23d1a3b5c2d305a2212a3b2c68f1e591d7e0dd81c3090206823a9c02b0ed51c8e34781dd0ebe3cfa2c1c49d10d115fe22d88488a9f035446f43f98b1a16f21d2c02b1b4e07f21bfc42b0b810aae1558ae286cf2fdc08042ab86fe0d9c2bf854f074a0dfc1b384d5055600b406a83550e7a1b5c37c81fd07f115fe0218a5507de0e0c51d83c91211153e1d2857f059a0dfc1b38ae709aa036c2f382ab005a03541aa873d0e6a1b5c36186af13a2141c4e185e51c1e3df44dd43a5874a15fa1fcc1010932126c0bb83f90a9d15fe56e85fd1c1e1d4c52a802d09aa0aac1aa873d0dae0dfc06a836714323df457b454f941e0604553436786ce0dfe1f88af086cf2b9c1b3854f06fe29542bf8753155e2cf4121858286ff0d9c583802d15ce135415583550e661d5439f80d50a9e1c8c1bf8fc9154d0dfe24d8ddd153a26cc218837f12f11c8e1b3854f0e4600b426a82ab06aa1cd435780db0a0e14142f285690c1e135401682ab06aa1cf437c81fd155d183e2728e110ca22d0a2c1c4d50932127452a857f07de2abc01781fd13da1bdc2f286c1085a04e459189fe8a9f0d9c57384d50082179c155802d06aa1cf43618033074e13a41028f8b046627fc4e88b3c874f13a42a7436780820d9c1d384e90066153e1248204874f0d9c3a98a55005a135415583550e7a1be436b80d50bfa0204297867d0cd615dc24c849b02020e9c4898501125a24bc25ec68f1e6d0d9e1b38add074b091c4ec436795ce13541b385e7055600b41aa873d0d862b744e889d886cf2b9c26a8367074a295401683550e7a1be41d3c1fd150d0e9626a8ab707de0e9426a80db06aa1cf439a86c30d5e141c2f28e3902722c8c4e74367855629541b383a5804600bc4e7436787920f1c26a80db06ce12f43c2849d09360e941d38924897b) (ReplayFast.packedGroup 6 0x102230fc1731d7d186e30d861f099941b626f906c8223003c0884003892e124c00150638a3a147c2264933805224cc831474b898e15023a1c0e302290db60bb809280071d0c356874b0e660db40018352a0c7125c2499062a0e30f54236506f87ce38ea236c493092211b2836c3cf06aa1d6c835c493092a15ec1d55069892612541e7857b20d23872236c62d08d941a63ad83aaa0cf125c249851106d50d6e24b849506b541961218ab4a0c701941b650618eb6417e249849501aa0eb282ec6ad1ef10d7601f835c96c3161414a46e78a220dc2068c4e516c1033e06880cf01a61b9a82dc5ad0b6624b282cc33b0bae1a0a6d1c1d900a2368a53bc07f14ed415e2ea860097632ec41184f0986223c2282ac591053d414e00980ad045e3652657c59f1225163e2c9858f0d05328e1e58ca2987b0f3c6574c3b9642366c61cc0ad1b25083e61c8c3d1866083c61d50518a3a151279fc1d303aa1f822c4c5890b0e1a0a540c1df068b1a4454083449d3b13a42e14e898c320c5a6f0c107021a396a3b1c0a31d11174e812872c8ba3174c2e884cc8187077c06146d983be0144061ce9d01850f4e08f85cb0d220d1439486d90ec61edc0a18f3f07a617ba552c6931fdd2a6634c8656886f1404346809b1bc21c0c54c43fd8aa20cd424987290e5a1c943b18aa50f0e10dc1fe504b8caa068202ec1a10102017a02dc05d0002016a398c4df0e6215f4732501b8a96040a331c4c30996198a6b2c3c907aa35927eec109020a0cf472d81cf02ca3b32331c61520350d1e0ef834684ef125c19a85510cc609da7d2c12902a531266248d5c9e8f33a468d8d3d07b63182757c3d71a313a7e68d8d3107a2318274dc52706e51c9e28e853e8e0b19c43328576835304a418041a384aa1a542a681a304ea06940d4872683471c146f6871b0e4a0c1c0d18e9e9bfb0aac57f41038d2a3abc1a140fd8206001407e4d4581aa034c6a2483985b60b3c41c4d7d984e099c671475389c21d4a029c01f00a52aee0738aba990b078c74d4b378a4a2cda641c4e31bf925a63478968855b0b641564ac58a4a2b1263ec61b1fb92f0630b8fa495cb17847a349438a462b9221ac4930869224e4498943178225724a1c2cf05ba250a5e0c2d7126d211e5e08c7d108e257263ec2dd05c220f2609c26d1905211e16d8846981f35f463e8c0f04ce30a2603cc0704da09ac6424c07982609a46034cb59c92300261fc52306e52f2665a8bc9187d39ae1ab8c7b88da31e63b887368f1f138c3c74c499aca0f4463c4c47988e31ec6244c47879e0f6c6234e4989be00b41ed8e6b0b55367e8258d9f1c9140ce273820499d333a463383d518b133a61ec83d71a41212e16e884a912b0b4c44a4ccb8152032a49dc4f904550b5649d82d5107d2a3e3498a8e8f4f1e9c81b4ca18daa10b259bc4f9166d327e5eb8d0f047e32ea63fc4d7007e3cda449c8b311360b4c4494c2f994230bc1338ce898fb35f41348c0e977b34fc5f1824519352e965d2826b04da2ef2627ce9f0f4f1e9c8194bf9989e2c825f4c3d507922fe25e7c67f0cfa03b41e04bc1903e22cc16f889a80db01b474a4bbb81aa0f44723423989c2350a11acc7d046a2f1c5dd823d178108d611c8243046a2f3a11cc23917d131f663e82470476090463f4c7d999631f411f8c9e9997091411b8cca9bfb136c26a8cb49bab135c26e84e31ab5372627c822c979b350c1ed8c64847308e45e64cf3804637525dccdc909c2138c6904bb7807e37f25daccf3176a2edc1e78bb899e733cc1ed83d117f133ce5f983d317d931ee1e88cb08faf1f5c5f08cf3177d1f5e82887d718f5414612282371989413e5f08243177d37766488ddd191d412e8258e48a09b31746308c59041e317a825c3d307b6346212cc01104b133ce1228239179531162bd85a897a7328c62283d319552e9e5f18bbf04d22f425d2cba704d22e925e4c26719e52eb65d68bd31791412613e90049e6f008479b4dfb9bf2008c6fd5047805a0f6c6ea5045807e00f465f50278b2e409a821ccdb04d2323a820cc9104d2337281fc2df108540f622e8978a07703dc0e98f1185b23c42749c69303ba3a4a81cc0ed077d31c612a898698d731c41e78c6aa06f1a541a25035984e17b461550338d2a15ba6cfcd9f18bd2e163498e92951f2e14252476b8d2217942e6876b151d25364a6825511b1406622983c4968f05b480c47658d1e2d1c3b250318a460e141b9501f8cfe19f42928265203e01dc0e7502f88ea195a816c41112a940ae20181369da31f4c36a4045808a08623e2c7c51da125a6348896891bb027404d88dca02f094415b824a95032a047964fa183c23e82739c67f0cfa405c73982308e431a3c390502996ae3faa813c0ef078540963bf8feea047378c0da82c8a043162c70d48538ce219dc4294279814609e24b4c68512d114f6272853ca03f01ec80a501d88ba255a80dc5c10cad406622a84530772123280bc049200140562928264a027005c1514d63836a358a806c4c120194046009800d0442360c025500fa002092a806c4c30acd118e2318988a00319fc338867d0cd24002805c52306ed40262c68e1a80e301c403781ce9eab19fc33e827d04fe3d526d9c67f0cfa3fdc7da8db2a00f003400780b6861703ac185829ca00b1494130500380f6073a800ce350461)))) (q (q (q (ReplayFast.packedGroup 6 0x15fc339866b0cae14bc2a5457f8932243c2bf849909360c7c4c5457f8d2615fa2c1c58308ca11644c745839302116c4bc457f838619ac0dd8de3059a126c18f898301e6160c0a7857e8b07047c7a6457f8afe21021f8c1c301e63f8443783f1084a20621f8c49910da1a4c2c1811f1e9a0fc4751886487e319ac0dd90f88387115c0e181bb07e206848874ad58932243a435d11510e6116c43543f188ae313c56a83f12225445622e8469131d444e24c849b1cff39fc48a43f18ce619ac1f8865695ab2bac56a8af0a223243c75188f6a21f126424d8fca95d7126c24f8df515d5313e2978543221e0c7c2a5c499093e2444487890711ee152c0f18c4ea21f44348858457093a126c12c83c507e63f8624d8fe1207b443c233903ca21f21ac22c8866a21b132c2628540a21719442a14ae7807e2b9a5c8c00d172143061ce8092962b15ec2be8b511f7a2c527f0c49910da12647f0897a888311048604ff9866e1a942c74d8d9ef2091c6c643af81aa0f441d749cb89c600bc1e789ca9cff3fe4487427584ea196c73f41a983520b2a84ec6af126a0a9c84e51099f360bf2060c1e1018142762838aad00b140960288bb2987f4094384405d838206e402e452b82c6068203fc07f0a560982059c0b300312ffe79480ca8003000400380fe84f3154413c46318cd619a41058291039e2ffc0948d81147608c2285cde70c3d142633b86690c0112d628584b50a110e8e31883a29873366c84e8c3f1871051608f8144a1d715444e8502f80520d42345c1c121d50d36345834c84af0f2412b4fdb8c2e40ba3b4c1e30ed13d560588fda9b673d546d9510582d64412847c593211d3ea67d48a82a133156c84c509589be42526dac4e31b69419626b9064a103078c8404f1780e63c22736c3331cd91f3e01787ce9b6714946d94ac38b162b0a63fc24518fd39ce27c8e729c0f058478b47819bda1e02381c54d0d26381c381856e9f333e644de44ab8d1212aa744ce89064143b634583468f730204758476183be43b236cc2db0db118c63b087b886ff10941bf447d8d0e14d431840c38d22030a0f5c1eb08fa0682883c68b06852d0e85a8b42a20b0a6418b45f98be617e434151038ae615d42c4510189c6135464c40a1805a028266ac02d19a9313611f8c4ca1ff11542278617091943f626f83548b9f00fc80143a38b9e0e8a5d6c6a10c012e965d28baca1f7175c1644f73810a3002303c02316a912fe3038605097d3a162e682d30bdd0d3631a8e8506990e8e1d18f729b1b363446950f9859a378a87bc4d5155e13cc72f50f589020fca879c69f174143c666c8c8d04d2344276bc1e11dad43be66c8c8d04ce306a2e9c6890ba60d1a876c54b189d43ae0e1868284af00bc2718257149d3d162718f44a1d3175c16250e79f9a0d3a1d9c49509260eca777c4d514e23bbc7cb505da0ba1cca872c4db1bf12d565aa8058808b13dc02250e3857208ba870c2a32179437e0f48f3aa17b07bc1738129217a0b1a86ec1770911436e0288ba8a1b307845c24f15810a3c5286bc54b170943563528e7099af335c60c82671915364605a8d90a1a70ba42eb82c7036a3792868c4c1099230c2867c593077943360f28edaa19707bc35282e71bc53f460f28fd088d711ac43650c98d06111486346498c9218fc34150c78b1e0f0a704cea106263822862c64116ed3a1e23481d71d0d0996294831104c9430e21e8624a18311141f950bf8a3614743414fc980e23f2285ec6671bc542ee35384cd0a42364a431c863106542e628d85210e012c462618b109bab3c241a586829953162c1e14ca79baa320e6418ca909a2329a85bc5ad0b66133285acef91b3542ce3298e9c9b7f0d3c27a8dbea157148485550b1805a0d4a857c0ab014a0dda856c4d509ea2b42855c36504be01dc1444ab789c62ada854c02d07ae0d9e1b38352a14f02a4144479d8a42237a317c69b1ce115b6317879d0ad942962be907a9f3717847cd44a3894629c2851cd43214330ac1358ce6a13f149c2208378a13b29dc7458374a13701e41c383749d37110474d49fb86fa27ea84cc21b05112da608e8b690559425e26184cb0b8542561ea8aa69f1f0ce419b8f8ea12710ec1f445d9893a1762152c591054939ee1e381131e8d0ee62728540834b139c128416d84360c0208bc16d0772113a062cd97022a045c0a48e7a817f02fc0d280c48ebb0ccc08e86e887bb129c1ee875d0ef13d7604e8f5ca123026c06041238d1e048a846c25d04be005c846500389aa395a552c25d00ee400a2b8c54d0d2615c45524ed78d263b5c552508f887a0ef2846c4c709960a8c098508b92260b844425089921232bc48a50879b3e2422842d0270da93bae48982df10552d860ed8eea941703745b043d383b60f4a109c213141535ae26d84d509be35aa676c5d7058d30c67278576980f301c6768ca904ce30c2841c3390372070419b8f0d06460c847c5904aa103076c0ef87e2a0ff1a3c2e9507d90ce2604234897aa0f713d4154823d0a0e1e346c3870d0432001c14a507380c61aaa734c3cf154e39a46224a0989c2282462250378af60ec26edc6a50aed1da65528ddb206d1d863b487608b5f16dc2d784cc8ac70cf42b186828dbf075c36f417182e241ca83cc4170b8141de5c683d116b941d620b85bea0e705b400c4ebf838a) (ReplayFast.packedGroup 6 0x36c122814f07623f4a157c9d9004205e40e18af70936127c1578f0114522d2c032836907be2d4406a8aff15ce3e621b4c179147a0abe514826d16bd05e60bc81c315ee0abc1ef89f307d6280c2bd89e50082273c4e581c315ee126424d8627033e1222157c1c31f9e2bda0bcc041019e2bac57f8ae701b6126424e82af06b220ec52a83e509ae09144de81790de21bdc37c875506d210b41d8c5e51da50da60e18af7078e0fac1ef8b6316a22c5406a83b10dde0da435943e583862bdc24c849b152613541f283c707d60f7c3d88ab315461cf439c86b501aa1b5c3cc85a9087204021f2c1c315ee126424e849b085a120c2f285fd0c4e392455943598386168457b42af95fe2b9c06780410272053c41d8a55055609147ce89bc8557070c57b8a9309aa2eec55183e51f7a2acc4ed8a888243070c0908af6852f2bfc0bcc4e315ce091479b80b909c6126424f80db048a26f437986af06b1055e2c2829681af008476940cf81ae277c0208a8d164e03cc57f8245019e2adc1e3817881af010454689df03862bdc24c849d14b20fb406b842d02722c9c0ab8b4103772bfc6fe89c91379055e0e18af706be2cc41e78ab7048a2bfa06bc5e500422bfc06d82451da50106020815703860f7c57b4041808206ec59881c315ee126c24c80d7008206ec5a08157078e15ec59384df07da20ec87e87390f3216a431382af14b107262be82a9158e362c55e41bb82ae108c0e18af702ae0f7c1e380d712262bfc2f385ed14062d8c5c980d51561055e21980d7008205e206bcaff03862bdc1f580410bce10cc0678b27008210cc2f380cf01ae070c57b83e516a2179c06a813f055608fc573801f03862bdc24c849b00b21afc36980f902ee3f1206bc0410bce10cc4f280cf837607240a982ab01b6070c57b83e50932127401684d513c2033c4ef89f3047a0f4450e842c819f00b40dd81c902a6036c24c849d15ce08fc21685e51c4a1e44360873b00b21ec409f83d11661010606b82330bce09240208ae315fe135401680db059a070c57b848f13b226e457383fd161e0f6c87e8e570e661cf439c87351b0e1d5436b86c30f321abc4da893500b2141c282854d0136173409c813d027617942f580cf1c721aac08083df02ae2bc46ff8c450c1240da1fec1c315ee0f941f585fd15e238e406a83d117350fde43a84c31c2d035e5718e1901ad0abe06a873d0dae437408040d79d4e179c57f83f701ae27fc4e182af13de3f1c21a89d31406144c1ed83fd0af6288a157c4d5005a070c57b8499093614441fe80d507a20abc39e86d7020205dc24386270ca639a450143fd83862bdc4f983e51f7a280c1fe89eb07b643da06bc49b093e035c51a83730986081251ac49b093e003c1ba44358936127c7b08a41001e132c1bd40d783862bdc12d8aff15ce0fdc2f3802d01ae3dc41ed8b87086a29c40328e9481af2bfc2f383f7146a127424d80d7019a0efc57840d78f621cf436b802d03862bdc24c849b01ad292602887fc946b00b40e18af70932126c06a83d10f621cf436b80d781ae04021fbcaff0bce00b40e18af7078e0fac1ef8acf13863e9c5248a350f621cf436b810102ee0fda567c3c71d4e2bfc58d873d0dae2b747e38aff1d4e070c57b83eb07be0f1c58d8733165e2b9c2f3802d15aa03548398ace965f036c50189f313fe274c2bd84b896371ec470f89fe95bb179c57f8ea7078e070c57b83eb15aa135406d8add140627fc4f7857b0a2e387a56ec3c7005a0354080817703862bdc1f58b0f07ef1ec439c879909aa070c57b849909360fdc6224ad583862bdc1ef8af0947b070c7638af693b7137c4ed4a2f89921702511c4d101b61e143998aaf15c527266e189c88e9f13943a74a1d8bca3bc41aa49e183860fac57b49c9804200f411b8058855f135415745178a2e1cca4c7c00d1ded260e0ce8a3c92af003411640ff81a603fa4a2c73f0eaa28ba33ecdaf0e661c34069867c90830b6416b8b228cfb15f456384df1b5e19f439c82d913c120ee41d802d0046272241dca5f003e2792406c18121511d7e15882fe8e9f1484328853e8dfb13847ea46b58af615f45518fbd151119f66d7802d0df9117e16e8944886b127424d80cd01aa0efc5c943fd8af215ec2be8e3716350cbe197809d21da077c35a43f18efa04cc06041c38932243c0e1910e839b407443241c3a226070c22f831f039a0cd677588f6839b108c42041c38386126c1f884231225070e22f85e51c72260c4ab845f0386444c24d890d0bca19f40e6866b0936127c19a8e8d213230e417e8b2f08622cc41f18577063a1e743af433591920cd441e8c85063a20ea19ac1dd066a1a3c24f839d131e172c08f83fd12a220140518551086a1d3a1fec11f0b9607743478d6d20fe0ff4406498f893a35fc4aa495792ae126c2a5831f131735fc44d495792ae260e18f911292af117c11985e506022b72420c49b07e119ce77486568aff255c22d895e8a9722d422d88ae88bf126c21283f1921a116448441c3838605dc88741c38386444a1c0c5831312265422f897a83870fc41c081c3021615fc56a854b1d46254a2a5c49b08b23a8c4ab438187e2070c1c083ef08ae152c1f84381838638e433985e51f1203cc0e486790bfa2bfc6fe80430702082c1648d79033228745118a350b0a41ea339c4570a97)) (q (ReplayFast.packedGroup 6 0x1fa60ec87e887ff01c41ff4e4996a20b1a020c3370082126c1f94dbd80f636f271cc309053e132c46f4e378632024a5c3c49b170d38d60f48a86837306e40e38152935f066462248238d1e1a144d74633919618cc4114e258292370a701c6210a8137fe7648cee8c3b21a415742ab85561872296c66f0a592c3e587858e9bfb398c30085d7046137c60448df09b2f14a46cb452d8a5a2d426f9c31b05f937a63118eb49bb318843124dd58d3615da5a5c1931695370e03880949253004c4944dab831601c4324800d0121365e188825e9b1b12741e0415182a2053c0d04d719ae227826c5c1b90396032a335c25d04be003c2618208821f19ac087898f1b151b0635186c0906720cc4894d8b802e02da6c2c049045105d6677807102e935ee0f381a09ae30afc15a824e9adb19bc18682ca99e70d6424c4c098caa3022643c423084a0bf25afc64316bd2dc65b881b7190d33be06480c7038532b67b583bc990f3ed4263849898ef1c8c4004c758ab60cf4637c5390d3614ec3208c6b96a2073a634c33d050a364c0238c3898a3011c1174c4f891a12241ef861e891f1a642474aa58402080c0068aa4988b09647f54c3986b208ba597cb2f105930d61eb86f2982b1bcc1ed8d58981306dc0df8fc09763147430ec61d09992e6e2ec85dd09992e4e2658262965f2cbc48947df83ba1f7a5c3c49d07e52df6019809096f342dc2844b418bda363230dc4c716810eee30d83ba96db0f845204b319662385a5b1c0ed07812d7e32681ce895f065c25781f896a3177c2ed84cc8beb1a642fa8563216d2d2e7d78091026e01c2293c527039d2d0626585e29663130c46f4b2f91ce1c5449045fb8bea17ec0e74b2787e610b258dc5e3039d2c56855828494ab14842664929802e04da419c83312521c8c49743fd839e0c5c1fe85e287cb0f940c8818914a90c3e1878320961f0c3c0e14aff880a04da57bc6410c96073a578c59105fa2bae2fb85ff039d2b9e03b80b695c700a451a467f8cda19fc2bb41019cca040256ecde90a892b562e8860095a305240a681c2959f17b426990a4957b18842d18544956b13f46f54ab39d6e0822558c07d16412aa62848594954b13041174aa389f6438a432c08510c92a4e105829107fa0afc31084cc951b01d41bb8095098e37cc5324a89881a100c87f848494cb082c14881c31b06126251ec4e71479297e11781631b06070a52dc66f0cca1802219c4331ba6120a52cce8b073d27ee4fd8d9a94ab04dc0e1459989ca166250ec53b0d361a0c31c8a1c949b13cc51a4a458ba20aba51ed0b90a8128d626a8ad094530d641184a2380e2024250ec3590999284e2728544941f058c0e147e58ffa1f7407b87e4940732746bd8d4293ff0b4c48949f3a082349a4f7cc9719c209a469d49ed9a1a060460d49eb89c22ad24f2cf311a2127861fe82a0939f273c4f08c3504ce33ba4f0c26904da3052224c4490d15277e30d845293b3185c0ba494581aa060401289450d9e04024e9c7d30dba375a4e7cc09195a09ac64340f1825a03c20bcc1e7015205e406549cb836e3b024e4c33b0252070a4e1c6a11ce126ee0f383b0937307b405481c28e1f0c243e940498092011c0e1459781de165c46844e387b600ac87e87390f321ccc38680d30afa138c37e870f052926d61228ab6875f15ec1d749b3848e05f241dc4d31b09138e2718c508f930b0c5728cd08f47005c08a46f7830e070a379c6f30dee31d41ea8c688def0f241e58c6e8de731ac63b46d380f6070a360c5d71e691afe64e8d41048a2f9235ac37706ea149c22846b381920e0a020c0411ff11a0e02091028bf301042fc467980824152335c0411ae119260208fc88c43010485f45eb808243222f3c041218d16a602090cc8b47010432445a180823752062c041018916460208a5a8b1f010455242a580820a922b1c0410ac51626020903889ef01044d9449f80823f72038c04100e11276020858e893701042c4449980822ec2247c04120b110e60208a44886b01044dd443380822aa21fec0410b210f960208f208763010476d438380823762076c04101d90da602087c886bf01043d14359808238d2157c0411c050aae0208620852f01046cb41cf80821a0a0e1c041039d06ee4f6904e82f3010404580891b02079419e80a9039e43340b1821d1d950486020858f16f9036e290825f00fe1b72067c58d1425010e27b8784808327640908043019e01041208021059a05e47a286f70d82036c0dd813916462de20ddc66b0cf20a5a06dc0cf0082090455b849b0932070c57b81210906189c02182cd0cd619e406d83db037604e414bc6011c7106ee7a286f70d8200840e18af716462db41af8a6482f3126c24c81c315ee048424186270086033c020824100422d8c58a84e103fa1bd43cc85a30bda2bfa090c043019e010412081c315ee0f1c1f68ab714be2d8c09f80cf00822b9c7ab40db8af6272a021c1c315ee0e0c0e18af7019e010412084990936010c55b83c71b55010e02080cf14be04fc0dd404195fe01044e780cf0086293409f82aa80870104079804306b2283a067c04101b62a4c0bc804101b6283c4e780cf024217942fe804315661ad41ed8cf2824305e402080db141e273c0678aff0242293400e82ab02720f9206dc9d9052e276401080cf03862bdc1578aff14aa) (ReplayFast.packedGroup 6 0x3c8c1ce8577225e15646f181e9116944c631e85f8a25f15542ab8b7890cb21944024b4b812602440098b4aa047213c04287ec9dfb103c5c38efc9d83093c4508847225e1a946f181e9066e093c450839d0ae60e4489890230bbe3b04753824f1e4622d2898c24f05ad44be12788a1108e1a94450824f1dfe408c16b512d8f1e300a629cc6518a609ac600494d827e3162453cc9f0ad234145eb8cbb1a1e306c00e90ac914315a46828bd71976008c64f90ad1a1d1fc61198e810469174e03c81c288b7229c22d87f10ba622824a4c9491d4625324a4c8d504aa2522895c61906413c566a68ccd047e2faa45ac8a90fda22c44278f1511693a664c38e991ca5422e845882aa2531314104503f922640fc47f48bd917a227c45c85d30fdd1f8e0ea87e28fb707840eb87daa24f00cc761404b837e012a716ce2d0a0921f62d885b90999129625285470183030476e809b10f93cc6428889f11723cc40bf48af9162226c42788af08ba05fa047c071011d449687482cea24712741de512190ce0214407511f86b23ef2203c40716c544761cc8542a23711240e14b3d96a20b2237fc3a9167a1bfa88ccab7177d259e4b38d04a22f01444094ebd804601526a5c4d509b6352a2d5cebd12b516962d584b70b49355627a84a2924b3554451447d924a196c23e4b858a9a2e12889c0a91f69311e41b82a296ff0fac24643259e960c92344c68916fd2f4e6238bd2a21f39fc61746458c8a18e46355103832e06340e14da38d1a368a842c1930316070a73bc89f1afe22e2296c6770a5921fe2608e7685af244c16b891310fe0b6440d4deba10a10b241bc0e7106d30561ce854289fb13f46f54967956e323214bc29702291bce60a86f307b2259a16bc2e105ad14fe27286210c7214fa7a9cf53105943e662c83c918bd3d4e49088e71ea6248a224c4491f9d3bde41582db11ed03ae07580e71dee0a7a65fc4f5197d43de7fa888ea1cf149c1bc50e38612303a192ca2506492b8e2798ae2a1bb1a6430050d18b1a170a866c8f9105a0b6c4444f898d3e3e22864cfed0935149e2918526a17f42fc7a350c79a3e43161358cdaa17f10ec6cf5051a0a200b40148c008a7b425c29e50b98ac638f41b448278dfa33d216bc2d7104d429619d85d70c412b5634c8ad498d70cec635509fa016427c0e7467d87b619f283fc1cf214e099283dc07f181d41660df8d92938b344c62b83db1a09169e7b685a70af633ea167c2cf138941565668af6a0a330740128c5890e321bc28088709c0713943228e02a09f0d6426650439b3e40f2820cbfb191540f64bf88ab0a0225f23a5c4c10e9525166858c1b1a1234344a28c56a07319dc1654e639cc6242c08f882aa06f216c4878e8712293a161749022947b0e7451e46b3818e1aca06bc24501ad0cbe24b832e99ab0f4466a449f83ca127a5b8c27b16e12fee0168bfa8d231a44742473187b61cc2281c50315b5208e346882293730cf44dc4f55824e3d52809c309098a130c809826286b3082c1ac46878d0e15b22d0c3370b412da61998b688adf1a4c2b7501d9886314c1338c009ff325744af859f12a53f8605b81c29fbb323c68f826d183924e66218c6504da300222fc45f12720b5c4b24dc78d4a382a091c33312f625dc4338979024625fa167cdc7059d3f4e47f8d5590620b6c446496b92d21a244b5484b9b060b1a410c84b10410b7644282dd11ed30d601a8d6e92cf0f3461a8d549097212c16d82e112cd208645188c105be20824ffc8e513fe23da6acc8ff10620b4447448959176225444f483781d6070a281c29104762752167c83d059e20da0b5c16b19dd05be00b816f0a05262e4c5888c86270c4c3454d5188ca257a60acd59182a35443794873894221ca776ceed09113f3e07685e690e741f4232846710e5176629d869b1cc237ac2ec4fc99f9e3f241274fcf8d3619fc77f90d115520d7c85b4fc984160a4434d853b0a72287456a4ec78d36082c1488ec697372e6c0e74fc78d4243427e2c55b12753f0603e83749f7b01241164fa78112022c00c4f9d861a13da6ecc1691bb126ee19589bb06453e6621e848285bb0b744894f898c2e073a6ecc1c10d16059c6ec43438d220d0a744ce8906553dc67a58cd11bd13d5e105822b06b30a441ac417182e2113a4a2c3cd1289084e109805e9e9f188c7904277802e2c82051c0a304ed3d361508a72912f208445182d1112d3ce64a98ea312f53cde81e898912f611844364f35909e3cc623388aa9e4706ec79c45dd903e22cc4588f4f115913f62ee84fc9e43114c22a83df078136d66da90e684af34146848d0d19ea342c12b8c8c99cf30ac64e826719cd3bde19c81c29de33074647826719b51bee11f84f50df624d2728cacb1ca1305e159813684d309a41368c1692af080c10084c112ad3b6e74182ca991314a412f4c2f921e302e0bf88f69097212c41f48c3981609ac64448a791863a8c4534c1391623a8c44d4b03942a2c0c1368a8298233a8c4874c05985e30141358c12980b30141348c109da7207c45888b317ee226a764d0431a3d3b1e1118ec0959b3e445664ec18a7214ec6f58c6a9d6f19048284acd959a3c8c50a4eb584160a4411890c514513a5666d8c1d04d6347a734c4d509a2347a732c4e10749398e489882b1e56243a26ec97b02fe254a11cc4dd0471))) (q (q (ReplayFast.packedGroup 6 0x2fec67e43fb801e0fea42fc10d020e00623e4c85f10c21c8c40b47a78f9222543d388a091d325946bf89a891c7083c5e9824517691f6e0ee87da88b342d403f427f84fe3ed21d1c3a308b2239c61e43a39caa238c7428d7f11ea24ac49383a311d13a1675189249cab239c26e44a9905a222449087fd0d1e12a2480cd7f10521c8c47d45c59fc6171409485a8918f17b441d454d8a9a231c48088fe8d6b199c35a4deb83c21fe26d4c2471a71368e4468e43110510e601a84388e8b1d144164d95906e0a72231c4631329364611f8c4a9ad33a0c0d048e391de23f447183a311f531267978169189126fe00888d1099226fa6b3c4030802446a6b2c4d51e152fbe17e8bef1da210b2186c2b5061a073a6b0c3390539247668e8c631a82276c67f44fd866e13f20b5c33902d51aa61a586a8846f3274664823717c9051647c87fd12422474444882d00a205126abc2fd1bd62faa3ffc33705ca126412547dd8fba1ffa63bcd5711191f7663b87dc9aaf22244488fb31aab119469e4d53963212626a6cd4d121d353e03b8ae497371f4c1f944fd89fa2e6a6a6c911170a23226a3c2e5201d33c634785ee8fef1fdc3ee87151001333619d82f88797346469083cb1a3532ce213830099633a2c53b8d9099573a7c1e68eae92032e144804769991e34741228bd886c724443fd88f70ed2243a0b6c2b106c50386643842302d9037e7f5902901be03846774ca5a1921702651cf471e7131ce3798c3c98db0ae417e4c499c623cbc26489de987b23e46bf892097f3012415b8fe097df0bac1768bea97db072c5724beba21210b25f4cd4520e52d4610d824a95cb0e341cf4a4997662f645ea8bfb17c9288e12582ed0931276672d8d929397325c69c824517bd26067a48eba909f01e459045678c7e04546c180e3059502ce2b381ce815f02bc059454d9afe24bc2a688cc8ae315c442741a983520bea4bbcbf91e0109de1de83c104ee3daa453c14703851e8e87e84df1e4918fe00787a28acf0d642b345938c7e164c861489b905a23e45fb89208dcb185c867444f8dca113a27ec67109f91f2644d87c9114d1e9e12287a6912b2fbc44d82451129257e00a89be9167127471848a19aca2282453cca3195522866a983cb1ab9226e6598c3d194922566b38d57079e35823d3cbe917da0f2c5f94459921a1164487454d8a9a1e9a438c1dd21ad21be0b4844e90ab25ec4be89530ed2203a3f8c88f111a1fac43c854d21b11f9e7a9882d149222223e4c3d5079232c23b3c3bd1fda448a33cc29f1fda19e23a2c97f207a25f440788ab1b4625da38bc745008915c643888550fce21bc2b8886c8d6b19bc33b867b173503ae07582a0886f235c407893d12fe25f421b88aa8d132544402883d12be0144344467f826a1784206911b0da9160e4ac88d9102643ac4b9445f9d9a38ca16ec22b06b2186416e445b90ce26044bc8da912f50b761058291045608a46c28359002600544ec420f9892395463983cf18d906e68118c24824b116c215845b1aaa0794092831f112a14ec29c88b30372224c1268f8b1e1a38fc82541b9824a225429c8d5508b607941ce81b9020a04240858f0d02922b6c51180c51cb63ed487741b9912a049422d8d5503ca38fc825845b0852355409288950fe23e2c126831f1315061e72188f6824b061c22d81251e1a09340dc8dc705b906e622d81251aaa042c0828767114d04960c3845b1aaa38cc0f2845f1c7e068443b87f1024a06e44e58717084a0f047088f8b0de6093444441879142355422d889b021616fc082845f03ca10a420c8391030e2b940c48323067243a41618eab02521f2418486670cee3c0c35a9089121e160c1078d6904d633c20c3c89b1aaa116c084839d030e19fc04848a19aaa116c44d810b027216fc8448f151a9e351c6a68ccd17d61344011803d16a9226e450845b1aaa07947d28ae521d1117e6aa819d112a2b9444d845b1aaa06e40f28e3f13961c5c7d2842510ee29845b1824f1b3e117a44dc45b037235540f28e3f13961c5c44a8177027221dc6878d0518ae109426a8cd516c6342a44ac24f15ca116c5a88ae508b6327c44d445f88be22526aacae51b2a355422d8e850a7614e445990e9849e224a760c01306c93a161278ae51b2a2d4422d4d95849e3652432c87302fe2192716c03d09ea38b26cad0c1193e0e748118c1a9137226c6bf84291161355622d8dc7065521ce409808510d911ae439846b13292d4677f8eab112519fe037867e95cb371c22d467f8cfe2b4235ac1c31b1a01e435a4925922623fc16988e891cf244c47c82d311cd22d603b8ad083e307c47d248b396a23aaa369c0770da522b67da8b0e903f038c27b46459bd201fc30f445b8732116a1e9c89b1166207c208841d115a0f4c45545b7880217aa22dcec1116a43a435085d70c02163487d81c51b2a06d45728e85049e116c85284e51c9e13343228b7688b71a842eb86010b1a0cec561839d0aee30c42aa8559225e311c77385b71e46438c43a850b21e2120c492845b13dd22d61278ec10bca22d47538d55059e343c5eb8cbb01ae32326aac24f116a3a9c7918ec10d42378c0f485e5073a024c8118c271752303460180d789ea035a45ac24f1d821a842f28eff0c023b9c79188b5059e343c6828bd71aaa32ea45ac24f1d821a8477f86011dce) (ReplayFast.packedGroup 6 0xa4450e857905e219160a785839e8e30f22bcc20b052214ec29c85828ae3195408644fd9ac22782112c42d09fa0bf2020c0db021a189c11983c7084a1914125820b052228742b98ec7190e0c7c0498655063601041fd836520aa3bc427d8e610af215c2020c24b0d3615cc76380411cc2089410f8eb48c8b15cc06d810d0d3614ec104801b049215fc70b8f0d083a103421285390ad208cc6358c87063e19540208e6109da38441f983a10c891a2640887e110261c8c40a464592261f243ee8085183a28d46134583885a1ad457b457f8cde19c455a410d8aea04320b8c1711a3510de88c8bd8821b036c1c8810d10ee44742b984370afe053c786842d0496082c1488ef50c7e0bf42f08b511bb206445fc457f886e15cc88e80db021a21dc5bb82cd1e1e15fc125820b0522160c17584190bc6073c65184571f3218966cf84dc8b07092c1058291059a10b417e86d50bc2073c7cc8f47113623a22bfc877086e15cc88e810d16ee036c27382490a8a2954104851d002215fc1758f4c8aff2fbc17e86bd1aad10de88e80db072204341668425081a10dc1f18f0d0496082c6b980e10b060c8c6058d7f0c8a15fa21bc877059a3c3c489843707420fc41f944379202243a1f8c457185d03c60788c8f18b226dc67b40f1956e03c464e4171956e325a036cab7177e32646218c911926325464080230f6200fc06a806c821b036c43b8f0f0ad208cc086908917ca34846948eef1a81043606d8391081a10741f883e307da1a9419b8b7710ee036c17285e30722188426684e7049615cc0e7860306921a2418c8189021a189402487ff187605c21f8c6a5066e2ddc43b82e50bc615cc0e786030c421334273824b04163c3c17889130fee10dc1f983a106921a246ec81a10ffe020478b8e8d01321d141f88fa08e8b244c73a88308d1314bc81b443790ee3a6c0a28477086d0516627832881b7036c2fe80db085605122d1c3d5079234da219c7f902fe20020a2c0db0d123a9c21982cd082e108c21385f70b4636dc4c582cd0ed2272c35f83d50289168e17485df059a0c7c2d18e7b0fcd168e753852f0b460e7c2b287f11f521f5c2d1856512751a262a1843381b615cc2ef86890bbe0e6406d8417084610ca2efc337199910ce2fb88771d4e15cc35082cd039e177c19184330c460ef479c87a71315177e35085f70ae6073c5bb82e90bbe0ba45bb8ea704563c52344c5390a76174457b45dfa0a63c247468c510509164e2738fde8ae31e3c6b88c9c8ac701bc05b44a9912a34f2107cbb5189a083a221c5df0ac510de18c862481b70b3406d8e8101263ebc5c884370a861d2c886831f1c2610a42128419029e0e7c1e08a7d196208b43eb8e771b3e13942e0443781b62e447d780931d0202041cc83910aea15cc21b8b8f031606640c9805f0602109420c814b1b1a192417d8c7510ee38441668c72886f036c1c885730aea0e64049817717223ebc0408337063e0c640f48b77171e062c0cc879d09ee10dc0a582e70c9208bc3ea443790ee38447a38a49122610dc57384a8886f10341f983a10fba2214193c0511055036e193843701b60b342218429084a053c6db86511e8e2152221c301086f036c193831b0ca236dc2218429084a0b9c0a7839f1e0a3d1c21b4443864e443406d86410ca236dc18f8443083a0e3c208811304ee1bcc3a24443864e036c18d831f0a5e0e7c78285711e7e3532193c0db0a7614e42b9869b0ca219543208c6b05fe10940a783139e8e24220dcc23f198105465d4823f1819036e06d854281e32adc8208c4281b73a9c1668399072215d42b980f101b606e461d83130646059c0a8830086270c9c36e8443115d06e65bb8877059a0cac4c58acd0fae082c189858303ca35fc34440db81e22ddc43b83370692384406d8c3b03720c642c98b15057238f46ec81a10386378463b8ae7139506e619486dd088606e206dc87701e20d2419b8b77059a036c18c83130fae164c173804b01e6207c7cd85dc809700dc50881a1009614aa2c9c2ff083205442f18dd8862708ac7de82b91bb1036e43b8e1106920cdc5bb832906261f5c2c981b901b61af66f482b51ba5164e76882fe862708ac7de82b90625110e15289ca83730a940dc40f1859a03c4191830105f6109421982b90fae262a078c33716ee21dc1a48443187603c418c8c4e81e30ca458a818d033a38f402486bd006e440c1178aa31cb6073c2c980f088870d2419b8b771e4a0c64627848d0912147c03f8e9b088610346f48dd3056a0ff2792cb77065206347de8f158fae2212785c62101650e260e78389038526862488495092e2682781c63f06ed3b46212848d18ed3aee2ad8dc89d5f42dc2e885629d5700c408a4deb86b208c2435c42b0b7d118e6f588fe854b118c435886c8447082c14885750ae6088c152445188a2113403e8e8587220dda111c223152531de63b89129cab34c41e78d3c95cf243c4848465122922267a38888907309ec57342d590720b526dac4d70749287629c8a1c918f08f44634463a22a118a5e9c66517a5164e28e859296070cdc7c44acd959a2c0a5b8c1bf16e109fe292827e98170cd46054d718b3636d21fec33907f931263338d7082eb03240ba4a89837a2a22370c1d50dc10106352804097a719c47ce496582e63d3a450cc49098a38c244acd1b18c2)) (q (ReplayFast.packedGroup 6 0x31c7948231098e132442a874b10ea379c5b1806d9d92367c0364123885610a418a81231ac63944294cf2311090c560f680cb01520c540538123014a2c7c7728f14862b053c1ce812303da032c58c8425062a08041018ee70022130c2628419078242bc87f84851e6e1bcc81e8d38862b053c09181ed019602a40538425073a303c6db874b062a3d1c11687d71155048e0f680cb0152362c30d8fb504fe131c26184cb0a5224ec1758123082a12c458d493b83da358c7f8412383da032c30d80a91f6a130c26580a500fe097404c8425029e0bac5b885c104960824008841912ca0f0424281228c3710a430d48f1a192290230dc41903da032c05480a7014a358c58c8d8b0c36054c128824f006a3b546b784c1093242f4744461b884a07b40658b191b16053c17582f10c3623c2480c29d053e202600891288c3702ac0548099073a0cac1908e891012334448080ab014a1214326861f215e186c84f49019ee2048e3798123127923c617581ed019602a4053839d049608c43a58c0e901313a440448c39ad6134426c8d5c915f01f41bb489584160a447d28e3f0931219689586568897112c1bc445ba112116a42ac4c1145d20fe7d28e3f01d63a22408ce0d2192170431d84c1201a2c6a18ac425073a16ea03dc07b062a2e4c62348098c8e3292336c19f210a26ec33686750cad1fe66b587f91aba13646ad47f989a2134c6af47f79cae2eca371c45d0dc5113622682a48fc73f6c090475f89be3f3206dc0d1221a036a29fc66f0cca14fa11cc23919051af645b901b117d177619b8b191b9e3612134cbc9118609a45e444518d2224fa086d08102190e2684086bd03b220221b1d0511fba24e450183550e661c345638c191a0209b464543279a3e350c6808bfb18c90c9668f8ab71935043e0e987e281c3038402083ed021e07fe34d87050cad043e19380e107c60fb420e842500820b3408780e316922f4c0ff8325221d07fe07186a505ca376c1a48e71053a0c2c2ab831913321ffa087c391064e03841f183ed083a1094166810f06463d2c887410f9402010419b86a51bb60d2473887050aaa286427581ff021e114418c8ff71cfe0cc669d8c2504d63382193c425084603841f1841d081a0c040798041059a376c56584eb14321d7c3eb85dc81c30c9c6438423084a10341c880410e0a0cc41b180931f5e03841c4869b1cf10e266fa809306760c045c7819307e6274c6d58a7307ee405a070c423084a0c04643855b01c22d440198efa86c701043828327084610941808233073215a416683630d36195c22b848120a221941c4436386620c9c1cc82cd221d0cc60208705064e321c19d8423084a0c041c883630662024c5c884771d4a01d4048803316a2405c05b908486c71a6c7ed433180821c141938423084a0c041198c87054e0e442b483c706c60cac23b86dd1b3629cc6b9905107121f644818e6906610d8e193832286630d8c3c687911b0e1cec49a902f19790c9e1988da50662108c212840d073215a418f9051064e08cc1c487f190b602143fd433180820e643828ddb0662024c4a1817706322e3c1f98ea50fa639fc25443318082376c2118425081a0e441cc8569064e08cc17283310632174c1528489184a34e46918ae31a35174e19b81730692174c0a286dc8ba7402c49485d286630e64206842508460c9c11990510ad20b343f883df07120d2419481a11d420cc23f8d0510ad20fcc194847707120cc6489882b1cc623c43fd8915121e242c486868501760cc40b08ac0864f0b3419388848fbf08fc6a043279cc60c9c3fd47dd959a163a35ed081021a20fa252c1e10949135e8808c8f09ae3472322cd7d193115e664c8ab71a3914166908ab719390f965738c2e8713307c6138a4d18390d8e2828f97197d040e13b897681b71d2c2f18e02808301043288578808315e41b1869901b60bdc17982ed00820b3421184170bee19140818f0d0226092c10582910c822bdc0c4819119e6012414083e48207109c211852f1e8e0e24125820b05222bdc4b1854902062584749882c8713139c1c446458caa15e21c4c74b084e15047ef82af0a3e2fb21b1c5790caa0e2421480db05e20d8c16686448713036c02083630af219541c4838f082212cc35e8f0d0c7e044c125831f0312082c17e829116a22fe235ed10d0c8209dc35e43898af2036c320864b06c610b43ee824b04160a443ef863f02260c7c0c4819105fa2d442f0813507122fe23efc0db0fba092c1b185790caa0b347a38c3d04160b9459747dd8082420c78684e706c610b42bc86551fbe2bdc3e4c4010d7b1bcc4844363883a1af402082cd06c51af606d804105e215e4320831f01261a7c32a831b083a0b943e4824b06b21af44c783fb04620d9452c47c9881a15e406d804105ca0cdc27387448f4f411472b47458e9644347ef85e315ed1c8e5998f788d7b08cc1e383f31ba22ee4125820b12261fdc07880850aff44b460e45798082150a112c9531aa22562086c1e10fbd010606d8041021a17dc2b982250496082c1488af68ae33ebc75542258ae6420c57b410d808217dc06d86a1084e0bcc2b982cd0646374c88740418ae6010406d810d0d3614ec29c83990ae215e4125857f041231ac008822505e210643288f0d2106363435ac6f31e7115e62b880db021a0e6402082cd0416) (ReplayFast.packedGroup 6 0x25658c80390496025409380a915920c84744831104fa2baa093c0950072092c1ce8393181e365c59b8aea812b00e41cd80db05fa0b3411c8095078e0a9c1b140959272280c61e807f87b63f7202bc86101ee20c201cc1271f1602540a281271c2e131426184cf0066092411980db018e03240ba83c707e603b403f82e501d60a1c0bb80891e823e9c43a803901720e4c6f38a49064e0e8c3d38ceb003e347467b8d211a2a015c279857d1ef90a1e794902b1b8501fe19589bb064602240978d83078a03ac36e8de9168601fa0bac127019202540a28e17098a130c01981751e760e6c06480c701b610b41c98e231bce33bc0b7812f080a1bcc227808908b505d606480c7065626ec044812f16c61bcc1cd8f38812b05140938e17098a00cc0cf8edf065207cc17280db018e03ac79482591b86025409b80731bd2122c2058488828b049c70b84c5098600cc12481451c9a21a48538875050e05d41f943a38fee31620bac0c7019203b41fe83a3063e0d2c18d8b0302ea100c09043fd881e17fc3f143a381b60bf41d181bd1db50e8e67782b31b0602247444287824e09240a28e17098a133c019839b0192031c4348e4d046602e4143831f06962c0c7e786f31e6e346c2c98bde850f03240638e2319de1ad40b7c40316c50516093819f0c9a190c0938033012a01cc1248dad1c46385c26280db073a33bc0a282e51252101459481ce828b0c8474482b302dd049e0938b19073a05142738db7041207ae1f980111fbe150c88685411d6e2bdc28f8401203105160938b19028a079c6bd8d6312e2332c0bb824904660b341ce80b903d60c64172834b0cd619e45248327118641441e383df208a1e9c02b8c59183a336c5f486b883d72c646bd81eb07e1071e26c84d11a81051616682330492049c0e381f31e760b941a5828701962c646b18dcf078e103420e814507e637441d183290c6237a21d1c0db01720a947318d1b1ad6164a0a2c1f312e20d2c1728f3b0492036c2448145065218c422090af098e174c1fe42879b9e0c6c33583c701721f644818e95208a400a0e3c1271ac6092406d81c7083e12c42568286838f0cac6b182490466036c190861907462a6472682fd05960c240e345939cae00fc01e8cd28747115c1668c2e838f02e474a8d6b038e240a093cb19073a049c6bd8db7024e079c66583a3063e0c6486f866b0b410e8e58c81271af62b240f38d63049212b42c983230c360bb42fb85ff09060e8c30f843d1ba637446d983168c370c8c25680db17d60c242d0d0892145164e58c8d7b095a115c6b181e712e2332c12482cd01b60e7418e84790c9a164c20b87670c49164e2568bee8747149c857428785fa0c841958d6d0cad049e1cd82cd073a049c7a1832106561864575859307e221a20e3d04516cd049e1cd80db073a10b40938db70a86192c27386411fbe1f240e741278736036c09381c71cf624220e3cdcf03e6358c246831b0b1e242406d882b10b603dc629412787360b341f88f391cf6036e06d81c7024e06646c541c7824e036c14380810116168409381c703960cdc06d83a30cd91686713805e874702047c5805e850f362c09341ed8312229a0bcc2491c31049e21580db024e06640bc812783da049c41780da824f053c093417981b604140848980824f049c06380db02964212093c17908320e6c093839d01b62c646bd861b159202a40f68db7050e0b9c2ee8631181d0a1e06d83a3059a10942d04179884a036c20c83930736049c1ce80b915922c640548d7b0746186c10082030022133c8068d8d20860a1a093c17901b609444248035020a1a2c4c081271f4d1a2e06d8105021237fc4c0417987360e4c20c814b029e05e21d1cb1904b635ea0bcc0db02f20bac17883a30116388c67743a381b610940f6839d15922c646bd861b07460c8c24186230d1633cc318468b8c46029406d84251bd2334450f90af2016131c1fe4631814a098413f84c70996178c83f43a3863a11e41d1461b8c9a1aa22d0cf3919d230ba2c1cbf31ef62fc226bc59f1121112e1c2807d08961a2a18acc631b222eca0aac0650dcd048e45c8ea3113d036e21580db024638640aa831501b6048c2128f2304b207dc879848d174616fc4444315884a048c0aa80db1e4607b4214825917463e94449898a82ab036c0918e1902a90a1e09c8d1d17c22edc69241558852048c0a58315066e33bc0f6807105ce0e7406d80c7029e10947948419072605545518287166e16820aac155066e02043eb858309ae121451b843f02e61a7c6cf8ecb1021135e19b84d71e6a243a2c1c8b91176214479a868f0dbd135e7a38ac31d3d0c56091814b029e020402f8cef03da106421480c7084a0c5426b8484862b0b3418a8ac3187a3a7c79b84d782e60c8218ac2cd0b050c3e0188e2481b707b406d824f04160a4409182510066031c6e181bd061e2e847b18630861f048c06d8251006607b4127820b0522370c0a480c70066025403981ed1c2e131441f40db8246052c17582f101b600cc70b84c503da031c0758dc303823e4c74440db8852052c0f681230496082c14882f105d6053c166823308320c544dc8dc300360c3c054842503da04e41ce84d701b644345b18d9f1879135e26b8ba713e63b2401f8b54862b106412581ed0726048c105829105d6053c1198425073a))))) (q (q (q (ReplayFast.packedGroup 6 0xc742138037016e05dc180816d05fa08cc12482b9194e0c2c059c20b052218f477480b280bb10a434e841d08fe0c742138411073600dc05b831f00ba0bf4180833b049623c432b85930c061b94379897912fa252c46b880f02c21f3202ec24f108e327c1e94037816e12cc23f80371f16068458c8399221a02dc23f84b3006e3e2c0d084e7041200348418c091d4e1944320831f063a1a74623804109ce3e2c71f84b1049e0d6485d8dfd066900de1cc86510c820c741c780b708fe05dc1cd841d0822010488682770de600dc7d782a317723c8c078403788fe10441cc910d0e960e6c0208427085202dc02e8651063e12cc0d08037037e0594741852b072a2bdc2f190110843211c25843958ca219dc4258394872f36f40d04395906a12c21bcce8b03b31ff4465891f1246381c47940b7816e10740ec851f06f2036c1cb8f0286f302dc0ec851f083a12cc1bc884f162e0ddc0078f0d159a03121bcc1d9072a443405b8387072a076423f83b906f20a4459f8ad915f62c2c567867315b50de605b81d90a3e35d420e84b315a2070c0b78a7d0c7e0de20ecc0b703b20c7471441d9833207647c38c0e879731e41ab41d9883a03cc34e847f0942189c32b81990c2e184c71d81d904d30f2c2d18e5483b305dc0ec84730ee61ce413490c71c3e42546a142699856307426f834e83b334ec670826b1e2502de1cd80b6822b362c01c40b7884e10840a7831f05fa0c0405b8115202d02de20e847f084219cc05b85fd10aa07642dd86831cc10766210814f0c7e0c7405b85fd1dd2098c08a8199194e166c16680f31c2a08cc1348c07174a273c5388023007e13cc3998a3516aa2d9c25186ad0d1a076439140b78842053c54a863f063a11fc08a867309661a742b886710c2a207c1318041063e06240e1838f1966377c05b84eb0747086c1d1457188fe1a742b846738d3a19d47c285718082195a210c429084e108408a839b083a18fc18e857106ca094484590ee8843109c210466d94b6195a210c31f022a06643368421066a2792336c199063a0c7c34e847f085218fc19a8c051e1219cc131411588fe00d420e866d1142039420a81148cdb062434e847f1f6e19d42598035018a071418e8f871e1a21a440f8ed509823934565831f0cda09241658dde8cdb071423f8e4d09661a7430082c7038a093c24c8049015a117c19a8631921234346a483ca8c3f3c2413f81ce8c370bf41808b510166092a2fbcdf51f8206822e9cfaf0341164e23c81690c2e2f0434e84b30cae06841c78b168a8f09543814329865238d4191452d898a13044af88d08a173c2454c40e1873a038227ec15b1d2112c66868c571836341467a87751a2506b60d68ec4820315f4069810089170bcc7e4445b812a17721dcc51f0771113e22786931189113e45f868d118110de1f18f74886b0a7414f801717250b16162858d0999107e77b8884881f449442342d185a2239205fc547017d102e6c0840a80330424082801902c622d2205c26304c2396c2d443fd99fe2f541228c8a87cb300c5d48245184d0eee0248aa286c7358c06580a90b1d076e2118f471e61049e5e68d1e81bf029c5ff4039873a00e4036836305da036c78680df03b61d2c0f3812681bf066406f436383b6079c1b1806d007206741dd831d084e2a646658d9710d21a647a18417084622cc79c90a312920f2c1e78cde877701b47a182cd084e108c1f241db80da00e406d8423022505d606d839d0a9a05ce0b9883103b623fa036c36300720e741dd874b1e1a01b40f982e502e901b606d82fd00720eec786839d0a8619043258b5100da092a1ddc3630072036c1dd81130c7e2a540f38ccb07360ff41248035041235bc56484c31f6a036c089840b063e1682205c0db17d50eee1b180391632358c1dd803907fa00d410484c304920d8c6b180db07f63e0420582611b9e429c81c82fc881700e41fe80350412133c124836304660f1c05c89030f4e3a521ddc43507762b221fec24b06c60b341cd83fd08160b94143440b81b60bf45b88dcc87fb0d8c60743bb814a217a093cccb024d0e8e29682ca86c700e4188c0db135d0c2e7a380f0850f243c6bf88f684cb365c6d981ce83bb3d1c5dc814482eb373c093417383ba078c414406d85720e4c7854039807201b4119839d177236dc05c8f470289049e6a9824a81d73e6c09a807b038501b603682e503e600e412580eb01962dc460740eb818e01b4075839b00722ee41a581f31e7608cc06d80b9028a0f1c7a38d9f085a067c6b38f291a8d03ae03682e503e63cec01c824b0466087410f839b0696031c0f980db02e638e418585971b2a20dc07584fd1d1633bc093831b0996250c09b850b15120a944f74173977213ac06380db017205141e38f471b3e10b40cf8d67080212141dd86a6828b15e421b8ddd156e31fc68a412781b6067c6f88b2680db0e6c03640958ce23c5c380406d8726025406480c70072092c11984eb024e0bb42fb85ff082e108c036821d043e05140cf8fa701da1ad20a2c0db06420cac12c861d026e12140b98cee80db036c0a2808b0112062c8428a8d009233cc09b80e904ca01b20a2c3211e520cac30c8a28824f00e412582cd01b60bf46b9901716a2421458783211bd23f2c61740958072025409380a91592438c1904127812a00e412590e302d9) (q (ReplayFast.packedGroup 6 0x19e26c857d003e15346d790470c5618a439980670e690cce01683db0a990c1e070839e84e70f7c0ca409f87ea0eba033cbfb13b6074c3868ad702b22b1c2be80d307b600b404f83070a261e1401d85b709de39b201dc03b00ce1aaa04fc5cd06660474069802d0e3a1c7c38d87110f6e06c43cb8a570be2027c277856b0a1e09cc2a9418582b218d40c287c50f9641cc01d81b08c37007c0804613847e42b2306c57d1c09170e012801f005a2eaa2dbc75d0f7e17c22a6c75f21f9121626a8dbe88b335042be8cfe872f10ec818839688930adc6c2421997ae34146838d0f20ba29c2108c211000e086213ec4ad033e09f2203c58d0ca6170a1ffc2a7158d0fee069857d1db109f63298b7e8383070413e431787ae2aba0e5c1cb062d0c3e7c7830e877719ec1dd424d836a09321c4cf8f0d6504361c484a10219043e0eb810e87a7011c41c418f8cea2f4a06fc39d01bd0236018808d031e3e3c37b43a3944609421c1c33b17f10cf633b8c4885af16dc6c6427d83661122132d055181d09667c783fe849b0714203420f8e2e1db20fad0b7153107be382869b0cae16c461841d19eb6432c0e88ddb1f8a07d43eb8dc7029e10642ac86a51ce207bc1ce820104063b9c80384c5084a2f3c107890883eb07d47ad8dc703a2053c20c8ddb0d4a07bc21285591ce20e7410082031dce401c2628bcf1b3e22aa0fac1ef03a2371c0a58ddb0ab23bfc3528e71066e0e741328c0f1b56024a0edc26b196d07461e98dc682eb38247ab40eb81b600e417c40df8736150c06f81751632373c306874f01b6195408a8e7b1e71037e2a1817501520cf4306874f01b61e740648f8b221a037c3a5825903ba0e0c0e88459214e1f5c33b814501d6437420b82cd12ca121418d81da81d710b407582d70636262a0e8cf8b067a0774054827d045e1e7430c848f0192036c0a2842d0c9619fa0bac5430a42098432a860d01b605d40fa83fb03a23b3c3a786190a423e8c13080131f221a64514831b001e3c7406d83a3081e12c20fac1f502ea1d3c767831b0a4209840098f9101b62d343a584e7046209343eb8ed2849b01b412643a38c32192c5148ee3049907d60fa83a282eb0e6c297874f1d9e0c6c290826103a211440ba800f1dc63e440ee41d19d9e0c6c29782cd074607440fa854c8c1b150c306831d1d9d18362a1860d063a1e72306c1e7199517de21582ce8bcf1a647578ad48bbf07cc19b87d71b9e2c647de41959f2a10ec265909b0786065407645d390a6287c1c6866f1d7d173e34d8539073a14ec02085cf1daa04942b9820b052219543208b87209d173e1ce804104a1171652883d115d916ee2c5816e8b471ccc39e87351b0e1b0c84e411187da04422b3c2fd060209242b34293992e30941368d3a82bb1834149815c8b33244c47682d312090ce619c81b3037e059c21c4367805a0d9a2a5ccc7196e09ac6064503a0b60e7a0c3c187121d0c5e03b861e83d7152c45841cd81b600e41804115822a07ac87984230c96107432081450caa036c1ce83930e9644346c581dd049e139c7868a3d1e163f7c5a685411af6147c74b840d0e8a0afc18b84b1129240fc6708ea3039907ae08a8423083a19541c990f30a5e0e742c985990a06139c78681eb206516662978f230b27036c1ce84611d46208435e446181b60e74230881c822b108c06d8145022a0bfc19d8ea70c96190418083491b9e447c78a41dd807209420a2c14501023e2c0ee803909c73e3c02f41dd884610340a280db0bbe3e2c20e8655073a02e418083490636031c88689af188e0fcc1d084e30fae0772271c0db073a02e4105891303ba20cc28083fd0ed21afc64c84e318c505167c58f231f16094421181450636107406d8ed2828b108c1e3814501b602e4879824f108e164a0a2c40d04160a44211864b078e0e7406390f3028a15043a286210582421419041458172133c2738f230289164e64f8d071a1e2f5c2e78d0489fb3fcc4264461914a228c438889c828324a4369411f823e074c23084fd01ee05022b8c64f07d6166443b8b770a362984295c4e50bf2147628e8adc88ff162c859447389c2008412081fc81a313943938fe90bf60342187c14d061d11462eb90dc87a70e7402043a38a423c747d54317976229545498316872f439c00b85e6872b073c2fc8ee91b950d06416891305be23e20bac0db108e05d2145c6a7202905862c685c50e8502de47f88ef08c623f43c588fa806f0e6401b405d802200547d7852a809735a47d782a2806f0e3c1cd841d0822017419e804b006e02dc259869d08fe1b9432b8ac31eca06fc2e9404b80ba0e6c21384110d3a10742148037016e12cc23f8a7d0bee0c74331804b063e058419a87fb11ee077c1a0828b0e4a1bcc38c897912fa252c4b68ead1eba09ac3b0428b8b3613a47df8ee70b8228442c683a303be0d0439487b712262a04228404b88fe1a7401b841d084e198c18e804b02c302dc259847f01e3237c1cb404b80ba03c418f84270d3a10a41cd80b7096611fc3fd891111ee1a5402582510abe19c433b833d0c35012e12882fd0516086c04c87b9009503c6214842721160c7c1808f2307a5017602e820b052210a434e841d063a109c01b831f01e205847748ca504be13a41288165908e43c20b0c47f016e0c4a078c31f00ba10a434e841d08fe) (ReplayFast.packedGroup 6 0xe4c3ae475b95c21d74586875b0a86036c24b849309220e6c1c98145134626745e083db1ff6294a3afc3d507b629ba3aec75b0a86024c01b874f178211e47618af515c200c401989d715fa33a43ae475b87321d6c586475d936a2a123adc39d0126125c2498491171e066457a8a5307b20e4458b89a1134626741da886e8e9f124c24889888e8b00a4393c4db06a50d7624b849506b90dae24b84930a220dac39f873314f51c8e38081dd04551c862488959092a40b238fc2cf19da211a38ece011d4616aa38dcff512211c5e0f280db020a017238ac70b209917ae5bc85ea8e1706e443347038092188214bc0db052e00c406541fd8a6a2a3a010cbd7191a344c01084e1141207f468586f51ba21e6441346f78da63c22373c10107f91b9663385ed18c50e5e3fe892311f23d7448b405f80be0e5a0cac05f032903ae02f80ea8893017c22444ef80be13ba139c05f04e516ee02f85ba852f017c14b414180be05020eec05f03b9073602f81cc8da7017c36946e380be36aa1cac05f0729187e02f861e8ae3017c2b8403980be00e21b1c05f06c5006602f801883db017c0f6407b80be01ea0b7c05f02dd10e602f84388c3b017c30e46df80be3652186c05f06191b1e02f8fbc8d7f017c63746bd80be2d2a047c05f011d1ae602f88b285af017c16b43a380be0e8a359c05f103d1a5602f91308d27017c77e424d80be0932345c05f223d1a0e02f8d8c8d03017c623467f80be20da33dc05f220514fe02f853e8cf3017c5b1467580be4212293c05f0a4d19ce02f90c88bb3017c2ec466380be2bda324c05f16bd0cf602f833c8c6b017c677462b80be2b42314c05f15e1188602f8c388bf7017c2fd45f980be36122f8c05f143917ae02f8a448093017c02445c580be2af22dec05f14bd048602f81208b23017c341458f80be17e22c4c05f0c91153e02f86208a5b017c2f540c580be0312295c05f0b2113de02f858e8973017c2c4449d80be13da038c05f00e1126e02f849c8933017c24d445980be12621ffc05f12e10d7e02f8ac281db017c07642e980be0d7a157c05f0f8d0aae02f82ae839f017c0e741c380be070a0adc15b0dc5074e5f1813f18c9054633782aa812b0c7c04980db188a025442d882b03a6318c2118150812b0c7c0498f2900da017c18f83490d3e221448880090a02244c1748c39012a0b720e9c0db188a036c16689131056074c6318151083a10344878721121501b6178882b07fe11640368911063e216c02f82f312261a3420e89092076166c01c406d85e6244c02f82f3059a01b42cd8911121e17346c487bd0efe394a22cc2e511c90ffe17288e5063e0bc41ff87e1108a2064049808508b21074421839f1dae209418d8f0488b30bc408981b918010ffe179891312221fec1ff890f0e2a394c76b820b0efa2324099831f1df2216c48380851db90ffe3fd82f1006e107442d8093022605447b9431580be14ac5d642d180be2baa11dc2d111ed076e02f81e5141d06e6415815181ee242207ac359049d034602f85252261021e02f80d0809f106466840098fae08cc004804f1c32309a027c0810012054411987d71c4212e47538d3f1c3e1ccc38687d90fae08cc100800f0406130c56583151dce002480982630a5a11641818ad2801308cc3eb800915960c52004c15104661f5c11f80091c323032004c5bd0a9e054411987d70476327c71084b90f621cf436386c30e6608fc7538cc70012014402689db1972013c06a81b90e1e076a027c023046641cc0438202801308cc7538cc70012080c02789db1972404c0ed404f804608cc09c804f07fe41cc65c8087a02632da004c0230012001c04380f51d7916f61198ee70fad16de2c58b6c89730f1c0a8823b193e1f5c2db831507b60f442a784b9037116de3eb81510476327c1198035040e153c1e78553037108ee123823b198906e60dc8d328973162c52041518fae08cc0a88ee717c905463eb8be10b7a00cc0a885b717c612e42be857b17aa2f74135870f17a116de3eb82331d4d12e65f087d70b6e0c542de803302a208cc5e58bd907b6135427a8e1f0e661c3425c878517a214445ed8e2904060c0c56b901317a916f611982010fad16de1198acb0fad154e0a784368a9f2f943ef8cc88a5b32e45ea823f19fd144e2c685bd0677393c2ca4337849214b4102432da22e22c218bc05f11590aa618b875b0a9d00ee6a08c6319c633fc01d8d1c8523017c01c824e847b156c5cf421383ca07a417c41c98bda319a0a1cb610285017e1488adf15f6084c56d823d05520cb450a805f15b23e3c52881c91f7e2c2a154c33706762c2c7c3833706762c2c7d68ad915f62b7c26a8a5101a6203457983eb055211fc2e242a986762c2c7d68ad901a6084c56d8adf15f613544068af307d60a44154868086772b7c014821315b62bec26a8291159e231c56c87910e162d2439d85c506a90cde0408acc84270a4457d84f515be135419d833713aa00f411f84a3155a181a108c5cd19e1017e14884f515be0cb41098a8300be00bc6e28f8f0de2291c50d8d8705520842271c4d51e3d07261ed81c88427138c109450f81a603e2277c4e51c9e17e21ffc57d1b5e411c39985e50e1a0ffc17f43af847e20ea01dc3db0afa007c0698bfb13b636bc823854d027a1ccc342870d00762b1c56b81590b6d))) (q (q (ReplayFast.packedGroup 6 0xbc00183c701c629741e6827d16a5038e00283a1005e066c07182730eae1d040a1c35d13c5038e0798003092612542488b131af2038c7f286d502863d2c21489ac828700bc7558a5c800b00141e483d1078e0e841d98a53005e000c24b8493092a00c40cd8b1d1af2038c7f281610daa3d2c057899e800b001439986ad051d0016249849506f60eb41d58005096e0d52017c02f095a069c50b8ae10052124c24881ab03060d440a18a628307050c0c18a75142e2b84014849309220d420d3cae1034e0f5c0d5cb6f03062e520d3c14314c629d40c1cae109aa285c014875d06a500be24b849112e6124450b802f072621ca017c1430006166c32f8493034e1254248802f131226140b48fd1034207a43908417132640fc54d402f8356000c017864f030500be2498491131206ac1c8845715c2285c001859b0cc219742488479005e26444ca853517061a1c26a8932805f11e423b81ab0722115c248843b1c02050c57080030b36198432e8659092229e45ba9077005e269c2b689aa8357124424b897283070e442a141438006050c095c3cf035e04ac0c18bc10b1638c420c81128307000c0a1858b079e41d47184143879e06bc0a1812b01e6000c24b84910a8225cc4bd8183035618ec22a81bf10a60e320d5c0f30256050c0d78491079e25ec0c1849712e615042e9848c83071244001859b0cba06ac0d38659170221bc4ca818310d906be24984911312050e24b8495071e10444b7412b82560e3c09583cf092e12540a18113082a25ba0a1c003079e04ac01b8429212e3c0a095c497092225cc2a081430006124c2488385070e04ac0d783e90daa251a0d7c54101e6000c2cd865f034e06bc32c849112821b546d88445088e163c31582cd13261b6c421412b870e0e14001812b07d2111422380f30006166c0d386590922163c31589931e22210a095c54101e6000c2cd81a70cb2124409584090baa264c7888419108504ae24880f30a82000c2cd81a70cb204ac4218f11082e264a1d9c27306f71d5c3a0828e8287000c24a84911af20f3c0a190930a32003c1bd838f0daa26121bdc3770986101a0a1c0031af23f941e783cb001e0dec2c68e310286125c24884111231050e0018d790b1a3f941e783cb001e0dec71885e101c603cc0d7865909220e141c78419082e14b42df869f207e210c0a1872086f7124c24a84911e960dec1c783b2879f0fbc00143cb9fca1c4c3a1831d10d50ece36a89ac86f7000c24b8493092a12441bd89a3133e104c774416182c21c4a1a8c18108de1dcc39c8350851f0d6c1ae89f884e7161406e83b2848b124c24883d7005a136c73540c9895a162c327853d14c23e642b9858e805f1d74557400389662c3400180c9005e09145138b5307b2392c52e4245805e032400184b3161a0f543af8e4b147100be4eb80c900060f2c01182731c96000c1e589d700462c341478245161a29bc0178a788797032400184b3048a2c342498491144e2d745a9862d07961dbc1b6847087971ab44eb835d168903264eb83cb01b6000c2598245079e289c5ae8b5314ba00c4064843707ce2d3a21bcb0d0c5a124c248906b0eb21dc4238817718890f9e06d84368193000c1e583cf0966289c52e80c701920f1c14b43cf81b612cc58683e708da0f541e7875f14722e2401881991ff911b60118b0d005e2dbc1ae8db921f900be26f802e87cf0914582428f87ce0a3c23643cb93ae000c1e58ae088db09145ba43e786ba36e46d743cb803e2c34079875f09be09141ab87330d5a0d745ba828f961a137c1ab87390ee611b45b74273961a137c2598245148628e4017c3cb08d9000e570802f0006066e018819b07da0a3a001c02f161a1ae483683e7161a1ae483684ad000611cc1398a6a88e70f6c6d7847309361cca001cb0d0d7241b425684df00060f6c6d786c50e660f7c24dc6ad0935000e4e38a6700060d72362c49112f50f9e2568245161a298c5b58b7507b611cc1f38b648d73008c01689c6805f12cc513802f140e12cc0168b0d07b628b43b08a3e88e7124c24883df087626921f3d0670e923872017c4b3048a290c35c8a0d005e28cc25683e71462419c3a686f908e50f9e1f3843b0d8900be01784b3048a290c8348b0c8d7312cc58686b907ce1c9a239c4b3161a260c510847313811c9e0728a688a831254248898489672b842a084b3161a137c0148245092a1c9c5ba89fd0ec22d041ed83d5167629e44c18b968e4f137c49980290e4e1ccc39c86ad0ee60d6c5b2874f20e22dba3a7c493092210ec25689888a8300a41228b73173a27e43938db906b912ce586802920da09145c687270e661ab45b5849b86b62e2a122cb0d0eb6126c26f84b30d7200a4499876920da2dec28f85411716139c5508b6b13e20d6c12286ad0f9d1ae6519906d00462702259c75b142e2c3424d84df092e124435c87690a86189c3b384b307360e4c4b944b3a21a125402084b3071e1d3c21d8b9516de27d45a08b3489670e7c427841d082212cc33c4769892e12441c8839912e51ae6586849b09be24cc574449b961a125c24a849116b22d144f184d316822c94020803907360e4c75388b7048a2a4221ec3ed09361ae48378401087a073a3b3c493092242541ea8c7a8ec343f43aecdb906b5090e12189cd048e2aaa121c243048227e23adc75b162e) (ReplayFast.packedGroup 6 0x682010c0270402080c00884c5004211e424083c3210d0086013820100220c7410184c50546003c261826309820034753802b0042029401b8a1110d239342bb82cb14b20aba013c02b00420c74052831f0256050c0ae8a11004e040433b8ac500820b22080c365002e004c3208663091e42ac24e8aa30841009e0ae802b004e040401082a71406044449c415d82020c7c01b84571b45050e0958021063a029401b81e502521bdc27b86d31b66050c1b28ef90aee0e7a095c101005600846078655203a339c153802702230c7418f80370c4e05dc441888d11023c6c3928719022204ac30683d91b4504060158021054e0c740bb800902022b146078ce7203a195401389cb07b2183479182b107f90406010800902020ae47914143863a1b4c13d83650cf6195a080c31d004200ac00481010c4e05dc324866304720a4c501893907b2009c3734101857e12740e78265002e3b82015c021063a029418f8037032638640cf818b020200ac0a180490cee19c46e490b91e45050e01b831f014a0c740108193033e04040c581430c821e7435f8a590d15050e052819f063e0c747a3802b0102195c2bb86171e2e050c1bc839682873864211842506023c8a015c0211c3200dc18f831d033e0204153862702ee220c446888103c61a5c78d87250e3204440958f470286034c0158c971cca34f20a1cc671886318c37e87a90f5e1c3437c8d991b8900ae069802b1a8236d464e402b81a615f46c7860d0e1a00ac3d487c104dd04ae6818c55191633f427083d913d60e9437a815d0d61044618e8881051a1f4c6ce8a7d11150406004810110d2195c2bb86031e2e0a144418881111e068c43c4101801202042978883111a1fac440810103c62c5435f88790d92223a010c0a5063e00dc0888671025614bc01080810326062c381800902031524441888d0fd63c6c396872b0d9a1e8476e856f110e1564447402182563a9c32a81110ce20c7418f862702ee050c0108621158a009c00a8ce70c8a407414e84d307b2040466b4021863a0c7c01b8627001200840d0816905060652010c1e504260b3c0108d1307b2315a0a1ca1102ee318464b8d3d184a1d4c1338d3119c21f4c6d98ac503ca084c2078d0c82570444338831f006e21a422b8197031a1c0c0a14111863a029418f8037022204ac0b086430c2e18540be800903060a140cac883111a22044458c8510f1060e3378d9703960a220bec31d063e2a940be8c0f01e2079410982cf13c905f618e80a5006e064c0c588df14b217e20b0c037014a0c7418f81110256195c0e78457032e06340a184fb009208ba0a1c0091b4504ae29786410cc604ac0048b15111a1fac44788810a8e21e2095cf5709f608bc7608c68822315dc75386630a7214ec2e8889305f63c8c4c540ab8252076a053ccab21f23a7a052c0a5018e19d418f80a7015616d406d811105fa0294044808b1b05044605280a7015616d47df80db063e00dc7918ed301d73efc12840ab8222029c05580a5018e022404581e7063e21a40cc831d031619d4075812b1662385c70c87010982299412740eb90d203ac0e6812d091e1a6430b8692825702940638111015619d472680890116036c18f803702561324262861d1b0620d47918251131504ae08880ab063a02940cc8e4d014e0f1c06380890116079c06d831f0c4e05dc340884b03ba0b3c6898cf5191a315c270802b0201044605380a50ca20512053c0ab014a031c0f38297014e194418940a7814e029406380ab03ce0a5c18940a7814a031c044808b014e360c33a40a7814a0c7418f8111031616b42d980a5018e079c05580db063a1b7c0458fbf01120c7c31a812f0c7a19e453e80a701b60e4c1ba8251059e095a088cfbf01b63ba417e883511be43c2055c19f0149029e17c85fb04961a9c73940a582220674564831d03ce0d8c05280a701522c646b181110156303c01a8acb1c4e3b5461a82911c9a130415740ab81560e74886884f0ca22f0408a8e3b04d22422088c0e3163235ea071c31f006e115c0c340c9833a0442018c2f304a1001600280310b5a18e42774031800a139435085f30a9e1512017c44900921622002c39d17221a84020860114b6175c7c582510c420492001c005168a00145b9817d005e03240018a630062066c0a78b6f0aa6038c1e48b6a800703240028b7302fa000c0a18b6b07c204ac5b78a9f0c4e19441228b748257001400183e10b1603242fe8161152e00bc530819516ea0dac5b240c982c2001454b8b7302fa00bc0018b2b02562dbc1f5819b14c6050c8328b6b0de203240ca873f030504ae0028b2b16e605f40b08a970256298c1eb84f08257000c095800516e605f40b081a7152d06ae06d8149029a09620d3caef079226d20c1cb6520ce2dd20bec00513d1050e1e890610f61038e26a802306aa1ccc3aa802f0926125457783ad019a26c2002c00515de2b840a180e300060f842c5802f0b8217f459c828f13f21d1c01186c303062c8c0be813914ea00c47ba4183805e08cc6fb82428287038c00183e10b161354279835b0d5a1e342e081430bca17f4283824315162e644ee416180063efc0174143805e000c2e08df70bca08cc28340e38006133c274828f0d5a1ccc53d8df9139900160028003028629741f780e28287058482f87570e8200140a14161800a)) (q (ReplayFast.packedGroup 6 0x3b8c00680f50462093a04fc31d00763d1c05884e7005e00ac18f8f8b1dc60584508800d0022192c08390f502220a8c2658b3d1bfa0d0404f41119e8e33b41a084b0820f1f4c6d882c71c92176c28f8110813f00ac0b080371a0a34346898c1b18ae12c484a87d30e6643d46858755013e10b2058c03b005e00ac052831f0c4e05dc72680b5063a19ac7a380b11c2e00cc26281071a0a34346898c571a1e1cc467a87d31a163b0c2bd82a91a11041e01981071b623ae4163884b068204b403a83f302232f041e241078fa60a8c87a812d1c660d02058cf4702c2284472e834117360b1a056c459049d00ee01d819103120c740cc8021005602d4726802f063e094476a866b098213141278fe308b23ae419a8e5c80773c3401d402f805600bc05880ad02860582056c0ad004200ac0a08f8b04a102b618e80b1005e00ac010812b10d2041c0568284820f00bc18e80b103ca38a45e0814301e2132c08384250e2e0f0a083c02b016200bc18e812b016a38a40a1816103ca03c426181071c72385c18f90f50de604420a1c189020a042472d862a825700ac010812b005e050c74580b10056008411980a5063e05dc0b0808102ba3d1c3e990f5072d05860f28e3f034105767c5814797720c2a056cd93043a0714056845e828702c40f2802f00560084290879d1b7a0684095cf0d04a104464738256820f02c40f2802f00560084094830514fe1b4c726831d06c902c605880a5006e08f2058c02f016207fc01580b1063a00847e480370b9e2c5410f85d9085902d634c866c807700ac1288020805f195431780b0805700ac09580b080570294095802b063a00bc0838037181e41ec7fb8d4f04b900be18e802f0076050c0838021014a00dc1cf80b5022100be083802f033e00ac010823302ee051a01dc02b033e041c01d802f00420c7c0bb8675029608cc17e82b3028f08e418541438056050634d8f3d0aed041e083812b8d3600ac2bb80e310d1041e0178021005600dc0528249073e3be418f8107059a0c740718f471196252c4a9897d101e095478c41078042092401780a5063e12041f98c871c9a21a418e87d3059607145089127071901ee01e84f50b4500ee015831d007618bc03d403b80760c740108107022305b4125410780761fe4010802f059a08cc18f803702ee0fc4185403b863a008417685e5005e08cc31381770492041c4808a99022232240018f470ff229240a0812b0075050662c8d210c3633da095cd65004612ec27a87a3199104464348285051202b42854107890211e4083841700ed041e2408457005e0b3418f80370c4901de1df8809077900be010802b005e066418f8037063a06440ce818910d22a642ca86150162097c03b84c11daa303a058c31d00f7029401b8f0680ef0e8c01a855304d2108c79c402f805606744348e4d063a06640108233014a0c7c01b8dd5005e00d4667814f05fa159c15381071df619ac2a5839f12920df41078cdc805f00ac0c8831d0332008418f814f04960bf47b382b7004f13dc6074021804e0084565831f005e01ec18e81990322062432586410cc61acc03b81c3080a18ac058836521560b040a040b1a1de364c345840e80ef0c7403d8021004e192c3598199005e2b2c18f81c500ee43bc38f8105016101de03b83648163071418e807b0042009c32586b30c8206240ce8191005e0c7c38f81090216396c34582c30b02224c20d868304d101ee0138677005e0084565831f006e0c740cc8191031201ec0e180b10252044487790dd108d044633b908d06ca2b14138863f0846211c6878cbb17ae1bfc68240b18ce219a45658703016208d44c540b18c560b3a03dc021031206440cc86710cd219dc0178acb063e071413f805d21de0b2486e889280bb0da4345402f804e00ae0528040804f0084565831f0332009c18e8191033a21a4607802b03da041408481471cb61f72015c2f90602123c34c86f7056e060a013c021033a39340c48191063a0664565831f181e279486e8847112604a44e4908d0162127a010c31d014a0c7c01086670cd21a6c34c864b0c9a009c01580810326062c03d811102020bec18089c9084a00bc05a8f47072d00be052802b00421a6418f831d0cce19a4325864d004e01ec08881010602064c21281a9031600bc3638419099204ac02e83c082570c7c01086990cce192c18e86690c9a009c03d811102020c0434d80a514fa1bcc2128378820304048784111863e0c7401086670cd21a64325864d004e01ec01580810d3602943e98a7d0de604ac08890f1108e10940ec4111863e029401086690d361a64325831d0cce1934013802b010201ec3e986f3025600dc166816d00121bcc088412b850a3a2c27f90f1072e1094423407b8056062c0c9831f063a008433386690d32192c3268027006e38a47bf88df17822a7426384cb00f61f4c14f86810de6071413d800905920b34088c3f31ced01ee03d82cd0203211c75c889280f701cc0c9810104f608bc03d867500220adc09a83c504ad0406004898a80f709ec2de402b8042192c18f831d0cce19a434c864d004e08e4313817714220994501893915720a4c7bd83d913ca0bec18082a703ca06843ee81bf00f6089c055801b0dce0442013ce190402080c00780110986131413182a30fb2428c7bd8e5d060206a40f2895720b2) (ReplayFast.packedGroup 6 0x27c1ce8ca70bfa024c0bb8faf17220e4420b842b1c9601742ab855b045a158c0048b8f0cea305c185409f873a2e440928ebb00b902360758bac80bb00142ca405386460544539404782920534038830f011a011c76640458d1e014417081ad1e5500ae058809f0b1a3a0c0158fbf0c6a0af407382b3049e08d46d3839b182500ae05880db014a368404f858d1d06194c323865120a200ac0598119014e29dc629870b0b72017402280b510b5011653b80b9054e30a46068c1d1c3a1ccc39e8d870d86303c1048ee7001e00445d48233157e3f0c0298045061a30b205ac18119c209ac69d40b38056163432386510c7a03bc3e983e105ae148c87184e91dce290407a8fd88057163474186531d2e00ac1f090268057163474186531d2e02c406d80a51b42194405c809f014e02d42da80b30022033c6d383351cba0ac418082330fb2240c734802b0f4e431460e40b38ca202cc71390e28167194c05880a501b636842c68e831d2e02d42da809f0c8e02cc15a80d08167036c5d080b281a316342dc812b0546005c14586511c4e303a05ac0a70e2902ce19a894481631944033802101620c8487180b5013e194401080b106420a647dd86470b1a13a47738305186202cc496833d025502ce323839f067a093c213841d016502d6328802101620c84033809f0c8e0c34871858d09d229044968e4f13cd02c63288067013e191c2c68da70022005c71380b106920ad433f861f181d02c62c68da70022389c00a80170636194403386471bc607dc0db80b114da303a058c09f057e04ac11e82511b91027e2c682a11f1a2c1c04f816b00cd027e2c682a100223e3471383090ca2303a033c02101250176323863d06b20afc293887c804f0d641164021806e0c7c033809f0162009c0108ea9063a029402e80b50a061a5205acea9108e43c44f28f071efd01763178dd51fee44bc0b24027884a02d401080a5004e0c747d78fc2804f02d4010831d004e017446f84c7098614941558ee880bb009c05a81e50162027c0338021063e191c31e818b00ba0b34215810080bb43c4215814b00b9009e08680b5033e00842c380d1004e0794053824d02a5043605a818b033e0084068802703ca019c18f842b07760bec7cd80a70e2e3d92068c31d016a07940338021063e00dc0688111021a10ac17d81290c8e18f40c5805d05720024091405d80ba06a2088c0210b1638a446f8bc1098e130c2928ee9077a1754155410d8162027c033831f021a1604878410d804e07947d240d1863e0c7405a802703ca02c404f806714fa03440868fa50b010436685819f123e343487884311c523422068c0210bfa0c7c05a808103ca02c40338021014a00dc17d81290cea02640df80d10776199c33b857700121fbc44f844f1d6103460df885503521b1c140812a816b008432980270222079405a85a90162027c60780f101a23ba205ac1bf0ca60682013c10903320c740a4810503ca02c404f81890386396c01340b18ca2008204fc0671dce0082033c0210ca20c7c01b806712b2019c01080b50b6a029418f8037013e04342cd840d12ba0cd43b2895480cf3a8c05840038006019a0b6c003030905760018b688287000c3754141800606c209ac0030dd104b600187868163008405a85b5006e0c7c052809f021a40fc058859b0256171c54d8037132504ae323863d039d02d60588021016a13a4323863d072902d6058809f016a0082071c199181d02d618f86470c7a073c128824b0bf631b2058c09f004202c42b085650aba21f407180b51f0e18fc083c261181d02d601080b120b6027c18f80b50b1a24b427481071ae60942083c021016202d42c6892d09d2092a05ac02101c60444058856120b6159433b809f063e0c747fb8107181e082400680b5055e3ee2088c653142102d607180b4820f13a460740e38162041c26281110332038a088c09f032600847df85610aba21f482d831f022219d433c813505fa0942088c021014a15842ae887d07162f047d78ca881c729f405280210aca0c742b0855d10fa15640cf80e2820f02940108565063a15842ae887d0ab224b42c58a7d033e0664071c0a703b102c601080e31f7e02c412840e38162094405880b581c600842748f870ce219a433b809f063e0c745088e2701ea093c006800f002241247e182c7055e157c2f388351cb902c60718021014a02c42dc81ef13cd02c6071831d01620084052831f006e041c713800f016a402c5e04107981e08f47fb40b5802232a405a8f87181e2b1412540b5814e3ce2058c671013e008418f8fbf0162157c2fa8f668163064c0c580211f7e02941258e730496405c0388382813f02d433b80210162027c0c5863d0c8e3efc0f281070496052c1b4410785d639cc12540b5813e00847df80b10832008432384990c7a073c17582f70bc613ec12540b1813e03ac010409f81c60084052831f013e3e1c0b082cd05d60bdc2db84251f0e166c053893d12fe203c4a985cd03be2a6a04fc0e303ca008401d816105ee0c742128ee901e2303a01dc14f04a100be0f286d3081500ae69f8c651a3e331c7348aaf003e01ea010c0e300560084128803b005e00ac010831f0c4e05dc04f80b1016a0c744808107106a058470b8193031602b626080ac820f34146898c570e6233d2058c02f013e00ac010864b0c82)))) (q (q (q (ReplayFast.packedGroup 6 0x2212023cc0118560f6c60e402f9a8202fc63140198032041408581090852036c5658149005e053c0108047085616a42df80af0632038c1e98235122622f426b81991405011e017801902922b2c082810903ca06240e18e5b09ee038a017c10b005e0064010842b0b7e0664565908919cd00be0a48105021214840174019829e0414085810903ca006472d80c48033011c0828019063200ec76a84c521c1011e0f28189007602b476a401988560414084842901b60084127820b008e05240de809112d2067402d81cb100223fc4668caf0832249c2e58a81124a088405581631d9a006405780791232028c30186090c1624ac47a8de905363c8202dc10b0852036c02d88f908c6071202dc10b0852016c573817e80b7078c214896904160414085810901b60b4c0e080af00b607143fe405b839a232c02d8916839b078c0e2ccaf0c6d07060a4810b021210a40f2862b03b60ec40b4822111c20e041a6419d885200840488969029206f4127820b020a042406d8931120a06740578d7f03b608842cc40918852264c751895c808f0244023810b004216fc0e281c10397042c2148920838b0244023810b004216fc0e08d7f11f107066578d12812300844828021085224c46bf8047849e082c0108105021210a406d81c10436088405580af008e24c4048819d9236200c467805b987e1d8a023c24f0382088408480ab020a02bc023821b0416042c01085bf0852016c0e28091020a042411080ab015e086c085819d039632bc47c41cb8442006402390a0833b042c0ce8e7d122d06760f1820b0216036c0ce87fd0fe63dbc3bb8ded04d609e20cec20b02163fbc3bb8ded0ec6067446541c581b6041408481c1049e088405580af0436082c01084291002244c48c88ff119a25a43b18ded0e4a0d1a02dc10b0b7e08cc214813900b6248465781ca80b7042c2df823301e610a406d8139012207343fe8caf038a30dc6208baf03c6201c27984d100b6202c3fa86bb0bd212fc05141cd8b7e03cc0f081c5039618b425387830e5e0d1c47c41cb986e31045d7803f09a2181c61941c5995e119461b8c41175e0f7401f84d10c0d070608580210b7e10a447389250b3206760ce8caf1aa906f67aa849e836f26cc3cd8f9681231a5c4b5406f873a024c019839d0346008410482011f1613143828ddb1f5e2cb404889d900de067c0c98a73036e19d20d1c399073a15640198ec30ce22e3c8608ea50326156c0d1817703623efc7f38e4b0412080426281b714e612a471a80e1070106de0258b0715760acc12741b1873a019a0cac3bb032906be1768450808f036c02341ad8046184a0d4c1bd0891069e0df81c0830b0f840c2416f838a05ba0d1c1930dc506867c388648337351c12841978466177a08ac6510229065685c868a83230b34207418d8a4e112a0c2c1c50b7505be0da816e830740d460d417d83ae11a429a81fd0cb63a1a025cfe3009505ee042885a82eb40fc751895d107a254474c88d482db1a94609416b88d641f20b2c32300420c82075c39d01d5056611d882a816737b438c80b282a724a40e1412d9e8e423c6cf4063825a1e12012c025183639748778d0d09ce3b5462b818100c6052c2a141518a7e183c3288fe90b1d018e72e85730aea343c60d80251a1a43bc2738ed518ae06040a580630b22080c708832917ae341411985e50b1e128c276815080c7397460d90ef004a34342738ed518ae0604031814b8042216a031ce5d0ae615d487784e71daa00945bb8877096204945498ab2804b306c72e86551a1e43bc66c84e71daa018c2a28c570a1a147c0128d09095a15c46828d1309aa0f6c55387330e7e0dc41b7842f09060f7c68582191d1e341a067c57d00521dd406983331b5e2fec06789db0e6605ec342813b0e1a05b456b41378226216462b412d8b9218142ce8685025a1eca091c02b07f1009e01380088223211c22882ce821b01c480b8928820317fc35440ef96063f2a075c0210a85039e1208d1281a3002421382330d4603bc1a480d101d6008416e40d1882e108c06881bf037a03bc2fe8349059a08cc55282f50d46040431082d1152a3f1408680e70bb904360df82330fce238c7a3843f097104060df81bd0ce21bdc6c940d184661a8c07783490e0617e422d81011e0a109c1cf804101a1040621380ef069208cc35187030c460c6c18c8aa508460e0424389ca81df08cc5528f2281d708ac0ba85f881cf19d479440d184663f1c738822b0011033e2be9046817f0f6c68e408d9a8617b469f405380a60b3471a833480a700840298877011a014c0108b76811b014c1668573017e38d401083150cde175c12884e71dc629540088f4c80a71a842bb8e71059a2aa405f805304a213a4104808d049d014e7e382cd15521a842bb85551dfe02fc71a8021019e0b1428982510412003c8248052819f0b3405f8f9f155102fe1668e35004202fc35080cf1dfe1c147e38aa91ce215dc00282cf0aaa04c42d7858d1d3a0494013801521c60a8a067c2cd017e1a8471a8021059e175c8528a13175902fe1668e35108d02d616a88968167056412a82748163236c4cd87631bde43b2052c3eb01c10236006900080bb02fc7d0400588560e74002805d138602941c88563082e3ebc0498eff011a0bb409b8674814b0e745c8409f89fa206a02ec0051c32) (ReplayFast.packedGroup 6 0xdb40388e1900e60b940bc82cd04663e2c7df87f90072392c5c7807b019a13d46338d2117ca128c557848500c61cca066c1791c3208cc70b84c51f16392c03d84f502120d3c2428d650e761674376853118ca34ec19390a9019a0a82084c1091a3d01ce313807102f238641198f8b1f7e1fe401c8e4b1dbe3d1c03a807b00e6347c69081098c5a346a03dccc7199218b466140759a7e35043168d3880e70d3c39d8733059a13d42428d6500c61674376853118ca2f8c016807a80c7350c584856b00c501c601c809300723efc7258e1700ce13140c9819f1e8e042400b807300ea01c448483f30806274c1e28f331bd219947158164821300e45be40678072019a031c53100c5041605080070c0d039600a8dd48167264c0598812818f3dec85140c3802a2aa2059c8dd018502461248090812b00542a140298af214142f68966804b306c6828029016500561c880c7004a0e642b985750caa15c402081a50b8a19bc128806f046615a443b85450a3e039408289091456123421e809502de271400b801508be014a082c66f04660fb4211842508ee414477680b30366378c19a40e58ad2120c24483ed084a414402980b2804b031c020825100de069411985750ae604942b483990212036c0728b5b020a0a940748024820b01040d28125073215cc2ba810904a201bc0728b770a3a151443b86dd1d4a418c4ef8b47044605ac1f081b3037e0f8c21184251bc642ec08284b081cb15d42b985cf004217c44848f371e8e09a474b80e5012a069a084c51f15623c0459085450232005c2e782d681b734e468d8bdf0046036a074c0f300a5036e6918a4d1a35031e75380410a5102ce6838d0f149a341204ac66708021a0a044c9371d462502043c05702fe2162036c2cf0cee04c427c819080730e6c48780c7016602240368039010e0e6c06d8021012a1a6443284571c8635640d78fd28197063445740c79afe0222059c06d016600842da80890736242442d8e59121d02ce044839b012a02a66bf890e812b022406d8eea8117044c62b805780ae2482044c03911ed01b61cd80890116243c16680390736036c1ce882b02b205cc20f83350b56256c2eb89f7170a01b446a408b87363042044c03907360a1a036c08701520c143a881d30712032a024c02306a900e601c90f303e601246b18b1907fe045201cc1f30092032c04c8d6316320ffc6e7810b02120e6c06d834b105600e448988b1011221ec729831b063e1ddc44c80b310b500e60f980491ac62c641ff8dcf01960424043839d00da00e458886731f6a386c607404980920e4c1ce80950229022606d882b073a223c45890f710e222a2024c0db02160424043839d21e6051402490f721163442024c19f0112031c33a808b03160c4408481f30736036c1278251025e01247df842d1f4e03a41f94145a1e60e6c1ce885b121e24440be8914822b036c415839b073a241c48789110e3621c2085c233010e045470c8bbd02160e7404a871a822b002411981f3010e2c640658dcf0d8e131c889810f92ae303a085c00904663c8c70c8dcf12ad04260f98de501a23d0c4424105929205d207ecfb11061037606e8156817f02fc3a140f986861ca43db869081e700640b040eb9f96061a073d05b0255038e0ea909081bf006471940bf80321c4a05cc4f509c502d608787db0fd102b6246816b17bd02ae36b80fd005a143c05a83d119f61b5c07e83c7005a03e406683db0a1e02d468186f90d8602ac1e8800719fa11fc05680b90bfa3c8a05cc3c7129d02d605c80b51dce1b0c37c86d701fa0f1c1e8802d01f2001c06680b91aee02fc05682b11e4502fe36186f90dae03f41e383d1005a03e400380cd01720024056cf45015902e636b80fd01720f6c64e86f90dae03f405c83db01e63d1405f83db1e8a039c5f240bf9b3e165c11b4059847e016205cc6d701fa03cc6cf80b50dae03f470c83db1d4e1c3c85140b58df208cc7a2802d0dae03e4066800701fa0f441e3850f0d8602d405c80ad805a01645e38bc509aa3d941fa80ad178502e636186d701fa00b428780f9000e08cc05a80cd07a20f1c27480590172028c2c6837f0042205a05ccbe70b1641e47b240b587b6340c1ed83c7005a03cc02c8bfd176a135466883f517ea02b627983610d5a1ccc85840ab87ae03f2051c4e921a101060438040809f10940274087873a442c1ce85430156021c1ce80a314b644342a186550d32415c056851f195a3dac1c98451073614bc01090f31e6e02d478686b4816b036c1288f2308c2343475180b4815b0e742a18021073a150c0518699010e415c32a8a5b221a0e4c0818f6b04ee0e6c79b839d0e96150c04385eb09ce133c22885090caa037c05640a3873a150c043865501b6037c05190f301d6094473d8f8b06820092051c393073a150c043839b1d4e3c8c297864b1742164a043c39d0e96028c0758c15010e00e475380db0caa02e458c8197022a39ec45540b9982a028c1ce8094815b02e439189cb1a362f7c13487a68147305404380a30157051458c8114814703ac06d8113182a195432080870072037c18082f90642441420b8f71077e021c1cd80eb059a3cdc37984dc810f19441ce808681230cdc00689be80b70e7424087f1012611d423d885b121e1fec486815b11ee0744415805b091612f4489405ba1b6)) (q (ReplayFast.packedGroup 6 0x57c0a18135065e1c1c3c188f7130e1e2408b88d8810f00543ec4075810e0e440928233002a343c6138d1d1a7e2f8400e84db06a609ac39e8ce30d86062403a8121022e426447580b080eb021c128801517c2309c00e8d3f1a3a136c1a987370f2a15a41c8826b19c6366c69585110a6e189c39e86c31a1e0494105823300ea1a8435288f7012e0b7c058cb231a4901d631383911b36343c03981030732049400a80f5028e15547fb90051f46003c00982af1c4e37ac094807500a6313a04bc0b112e9022e18484350cd6404c1018ef302c9021e037825081030ba443e40519d2a314c1ed90a2806301442118909063e00c4040842b0846044c360806301a205f4023408180a20c7c17980310856108c089862700c606e4097406d80c63002028c051004208cc2158423022617940868c631766316c62c84f30945014601080290062014430c8a9900da115c6d1842b0846044c28482cd010e03f4812819080a310ac01081570846044c20b80310d32304c004808b0102367c7a38ce900da0144284843f0329022e8668c3c80a3304c04580b71c8624ac47a8861026e249c418861100a2047a045d0cd09b901b62158423005200c454c82d108ae044404540318d2a16cc2d686a70d3219c40368097004216d407385fd085600ac2f2803121a63c8c04f8bb31eae310c63180d7189501b604b85fd04a23c8c07385ad0b6616d4010863d0b1e00ac353842b013e01b462b40e78b6a00842158112812f16cc0c282050b5a16d40108699005618f404b81130fa20bdc12782ef020237aa04bc5b3030a18f4102817f0ca6060c2d685b50be604ac07386a70bfa1f0c04b80f1014e104c65641858be6039c095863d001e194c2d685b52016061420b8cac830b194c01a80a7030716d4484417f8b5a16cc00a833a8197149c0654175802a18ba0adc1b50351054600a8dba829700546ed4147802a15da098c0151ce102d609c80b4825b06d40c24121802a270a081c0150e0902c605881308113056c3b54081878e04b2025c04b011101064978137119a381c49540378102048401480150082109c256911d082210a43208037221a040c65681130c621bcc0fb834082431074014408189ca00540a84029810200a402082508103048400a860f012a005432a84e700520204020864b0c823c341f9840d01ea08240088147221a0f120a3c095010200541db84cd0a36147c74b81bf032d04be60e8183196a30aa090c423010100a604a86511d4e02040208423078e048401489128243010479140818102025208cc69f1c150206010804100c61954040814b1212119c72c8c25010a04bc34f8e0b0231020632a802100c60054886804102f2309479b8617024210ac20c8f6b0772060c04041218caa008403186511cf6044c02b81a71801046601086511cf5045e00a90d481f30b4c07c410d80ae3a8c42c41018d4e163a051c5af014503b60e48c56815f3fe40bf89930b3e2652040ce45135100ce0198f608097256407c89928073018c010819f01020104025870507320e44057834b21aa376c7ff817503463a941c8819b004e07ac01c40af81da012c1c8800500c6062c0c980af01c210347df8ea91f0604347b38187049502be025800500c600840cf8199015d03b6025800500c600840cf8199084a02ba025c063033e066402584230bfa0c4a025c0630042067c0cc804b015f16fc189404b80c600840c5819f033205dc020841d081a109408080f100960fcc1d080ed105606340578dd7064e2924028814702321c72057c453022e19c40c7838d149202bc0288033028d03b60318199033e0fcc212840d0326250c1c3867501da048422081cf057605d457f404b81e2018c010819f059a20ac0de89971326266c09881e11afe12ac4ae877900961eac793898c837b166c166890b10463cb43de87b50f761dfc3d587a11ca6264423e899482e3096c5ef41099e8e05c201cc039021102ce01c80b2816b00e405a41b980721fc20d7c0390659069e01c9120834b00e4183419d8072392a05bc039016d065e01c8ae4832300e4219418d80721a220c4c03907a5061e01c838282fb00e48114179807221ca0bac039172105a601c84ae82c700e43f2416180723aca0adc0392101056601c8b8e82af00e40fc414580721fb209bc039102504c601c8814825f00e440240f180720e7a025c0391c6e0d2402083c702d200840cc804b0bfa0f847df887f1622289407887051d161ffc01c8b9100420104116800921ee0c92025c039069231f41a58e3700960664010817700820fcc1da811909d630c438d8326823300e470c803305e20b9435e408b826e05fc04540c7818e1f6208ac0150b2902fe01a80be8217397c3a2405b802a016c34d90d503a206c40108dd50aae155443e8113021613a461882090b16003c8028c530ca6029c385410b981e0c6c7fb405b83a200543828dbb0042399c0e88015063643546ea8ff70e0a36ec01081b100b6216c0dc8c52804f00543828026821322c425287ec819b326c7738d4281270b6c737408f8252037a03dc59f068901ce00a8efe80c700e4049400380e2385c26280391c9600cc7df80730692000c1e38f471b3e067c0b7808e800700e470b807100e6386417284c51f16392c7df80631a7e35045f08d1d18c601d4001819f19fe2d5c15040638072) (ReplayFast.packedGroup 6 0x326c3c78d1e800734fc00b8e691a3e004c6328be3003e42c4399873d1b0e1be40078127137a326c0018d010122331c004803d017224d41d4800d1ea20a9c138809b185204f400a83f702ba1aac0348ce4800739a468f8c6521621cf437c8be3001e350c4de8c9b024e1ce43cc8b01019e3f540018c28801f39a468f8c6521621ccc356801700262f8c00f802504662ef4004804d006602446148d0101a6003a012c59b1cd2347c63290b10e7a1b0c3998d87002e004c1668be3003e2c040128c9b004e331c01e80b9035a24d41d4800d00b21a3415385cd04e2026c614813b027a00542f783f70d561ef467280690281009e00980251936166c12480cc801f41cc355800f19c900967348d1f18ca42c439e86f917c6007c6e24017802e326c5f18c7f1a4d005e00980170492009470c8c28804b004c5f18017012234041248d1f18ca07ec58080cf0199005e7348d1f17c6331c0048dc0802b03540698d351ba23402009cbe31a22004c1238d3e802731945f18d11027e007c009873d0d862c8c69340139a3e31940168d3f1cd20d4a007c0651a5a27ec693400d89ea02ec05e801d007a2c047348d1f09c637e485686070d1a1ccc6c38935042e04747af879f0f4a1c440a082ad01b20182002c399001a1a8400781470ab204c42fe81a5121210ac0028017002a004c5658ee500a1004e00280151406303c7ee83d5200a0f6c14980c91271003600a8017000a003c1668025007235fc47b86a5022e052c0138555001a004c1008106807300941cc8993072204dc00782cd12e6027401c811702ea23dc4b4899503be1b644158419084a261403d8908807304dc004820b11b21d8c3848ded0d9a1c9401c885b02f2038a01cc017001e00240ad82cd000a00540108995220e23dc0a5831903d2407c0874025802e00941cc88b0804b005c4898145001e0b342508d7f1f4205b447b87770efa04c41c88ded026621ec06088a918e205f418c8898801f009402d86a50732049400785691c56378c0d980391e46040c05b4039802e045c4ab402591ee0e64092800f000a005c00a80251f8a00e407281471a12341460d8d111a1e341c10c8d7f0d4214446a584f3026e264c4ca810b0b3a2a02012c017024a001400a80250ab61554029801304c2043a01cc0170bee224a012c0730732005c07281470d4205b479180250832109475c8cd11212402405f8d9e804b23dc4158847012635fc09b400f804a001400a8c0f002e080c10084c3001e3a12012c3911b35001601c8005004a109401283c7002a15a40258bd71a0a34446878d0709b6012439a86af1f2e01bc7914053802e3aea012c02500c5012e00b908a804b00940d880171c6a014c5eb8399033e3434112882b1afe06ba012c017004a06ac0928e3f009606c42b48f29045207c4246816b015a34346d480da8097005c04781e50bf20492012c55b147600940d885bf002e38640e88edf08522b9c7918108804b00640b04017804a09440378016804b00e400bc04b002e00541c880251b361f541248e5d002e0e440128d9b0faa086c090811713fd009600b8117073223dc012824f059a02a2012c017022e0e6400a88f700ea39a4025812102ea08cc2b482490436009441a8097003210942df8ea30162264a025c017022e09441258b5102ea156c0818015181e09ec191832b02ce18a200bc3910096005c040805f001e01f403c82090a56130c274808906e5017e025805f0102005c805837506ee04542618b111daa0384043408981c218fc043d0bf1211020600a907a80bf012c00b839901ca1564805807900e61a6c065802100b614ac0ab81c30aae40c404081030112054402f8087085a1b5417e40898bfa3e0c0968ca08097005403a8e69002e0b341cc804b0042016c47b8d7f01120294484820d130605e402340898ad2016c47b8d7f026e236407285570a9201cc1748391020601d400a81f502a202cc4c9859b01f21bec4e8404b8ad2005c1cc81030466012c05b80a3036606fc070840d014a0d7c22680da809715a400b8399020608cc02580a501b63a9473f404b8ad20e6408182330096036c752838080970e640818a2b08ae005403a8e69002e0b34025808921be30ba044c5690722005c166839900ea005421684030112052c0f48db30b7e1682044c90911ee06440b980af1afe02cc4c988d912e6292c04485510e4a1bec3c0404b802e0b341cc8f5b05d610ac47b90891afe012a00bc3990206093c00b8025012e008402980e9084a037c00c81e5145605bc2648894812f08cc2b480970146016c88840a3891a05ac06d40978846109405184250846040c1198569016e06cc5438096816f3bb422982a501b5028e02d809791ee3a8c81f40818d3600540408fda802f0e64888839104a2093c0398103067e1a9402d8f5b1c56378c0a583590a4e06d48058013002e37ac1578999054e025c05183c7018601d411980150ad239a40129051016212d43c887930e761adc1aa82e3129a160a058c6e50bda2f940db8d2881470e446cd8399002a12340b58330812f028c804408785da0bdc20b816902a500961198569004901d603a80390722021c6cd825300ea08cc00a856907322ae469f8af9184e2f8468e8d2b04921d1400e84db00ca144466287330e6e370401e873f0f2a1aac05d80bd0c0e055450285370236))) (q (q (ReplayFast.packedGroup 5 0x13644ed8cf5009e342c66a817700c60092007c4290051000601382cd00e2003c001801b006e071c0009051005e367c02380510e1e008c12380131a4217b47178d148027004c1a9402380962f62009c73d002637ea007cc530116003c00182cd18c6006c07680410046319a007c00f1f0e006a007c3c7007a000c166800f009a3b545658149029a0064261824f087200cc063404d8006003c09c81c720a2318c5d986e5048e38bc62d400180820004481808b0095000601b85c30082000c0e3803d009a387c39e86d701fe00043ec808b19fd000612380010c0d01366138f7b1855012e5ea867d17c9010601e8d1d1ef6348200dc03d09d2389c7078ee70246006c119804500822f6462c8cf7027e03fc36886bb16463452022c3c71fae029a020c00309b60b347738233007a383c0228c0100822ecc09c80f302f637ea022c03d1c1e000c713801b1c3a1cf436b84db1dce08cc2748123008a00de09c8036808b03fc60c8bd519fa060408240419766314c0458c550006316426d9051000a00f43a287330e7a1cd438686c30d5e316c631824711a621043728a0b2042317a01ec0170856001201cc3211306145456583390c563a245b8824e806f003c001402389b200dc3d6873b1c3e0d5c0118ba8806f13647b685a50b4e14d4316801507be33f2019c27b062d00c65ea8f51197100ae1248aa4803b01fc49c4013810a02aa007c00f000b20ac002841d006624240108113002603dc42d4013804201b2002c005006600dc01380210062244c0098e4d10d239ec42e8921113612f4581891e802700c44898021000a044c05a80330b36019c600816300ae004c7b48ed7008a01745fb877b0c66027c09f88f70f6e3bcc1088856800b008401880391b420f8403185b10b72244c1e38033006e009c0018c25180241446138c1d1846387426880d50e660d9c38687550c8e00ac31e8c1901ba161414a8a4f042a0c0c15382d9184210bc22e8c1b1c52001400e82ff1eb209241424039806600dc0338c25004e21a4726802101de444201bc6530042018c3138e6720a200cc6158c1d008e24241ef854d0af6308a019c0210371009e014838f006d00960458e5c803b303c83d8e411c52110c6f94017801e000a002c00500810056002892280270014431400f800a1c6a006c1fb000609b41f2857e80072f8c00780031f0e004c001800f011a34446678009198e000c0ce8c291a7e347c734800d1b81004e69f8d1f14e21cd435780131a22091c7bb8d268027003c68f8003033a30a400e80351a7e004c6a18207074e08cc05c8cc68027003c69f8d1f14e21cd43578003075e333c663400f977a) (ReplayFast.packedGroup 4 0x2c1f68a69007203140199104801700040038019065600d43658165001206847a5869d01d5002678680018002001e0028003812a005a000c0090002003c773813909d23efc119800705d608240088d77049216dc01e825b008a414400d825b0006002c5ec8d1d183a346465e8cf71a36351426885851c5a060407d85330d9e010c68a400b8006136c01880d30142002c0b881811751002e6fd8f51010a3032003c03d0006315c6828bd709b6181c7078007008a27b405040098026003c00181c702720004214842b08321094011891d004a002c6cf8027001233dc5ec801f0029009e6908bbb1a6d002e0078419084a008c09c891d004a000c0e38077085e002c5f28d211a52340c01f80d31c8e42fc69790e50c0e1ccc119873f1c320554615400b8832004c2128077001e008c09c891d004a10ac2148003038e00040048cf717b234542be80d3003e00fc279801519d23d1c85f843f1a2e14ac28880990dde1b5c361800b0a1e0154041806b0dc1005600a853507f5002609c802d1b5e0f6c4ed873d002a2f5467c86c316460024280802b05ce23a2012c003038e2ecc62c8c6718aa316c2be84f3004a367c03b90bf18ba145c6fc4025802a01242998e5e80471094027908680372ecc62c8f511895004e00780030272000462b8d131a0a)) (q (ReplayFast.packedGroup 2 0xf5c7ee4005800a1094484400580060f1c0318159004221ac7a34003833a003c000800d1806053c4f28019007606ec0be4001800206740048003000e053c0a4814d1cba3b5456584c3049e36f4019862a80070b34005800302320012005c0011daa0b34565824f098600d40b280070292053400c832b0c32) (ReplayFast.packedGroup 1 0xe10940028003000224240078009003a280a004c42b0b7e003c0008005000624e448486530526))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26720 : (runProg 6 (evenMask 217) (s26720,get4 s26720 0) p26720).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H3_R1_H1_R1_H3_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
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
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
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
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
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
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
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
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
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
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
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
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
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
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2470 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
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
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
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
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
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
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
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
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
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
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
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
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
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
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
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
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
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
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4385 := (m.poolC true [25, 37] [16] 0 0 (by decide))
  have Z4386 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4387 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5887 := (m.poolC false [17] [30, 46] 1 0 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5898 := (m.poolC false [23] [30, 46] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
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
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6187 := (m.poolC false [17, 27] [46] 0 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6296 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6389 := (m.poolC false [23, 51] [30] 0 0 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6393 := (m.poolC false [23, 53] [30] 0 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6397 := (m.poolC false [23, 57] [30] 0 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6435 := (m.poolC false [24, 45] [46] 0 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [18, 23, 40] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [18, 34, 45] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [20, 23, 40] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [23, 24, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [23, 24, 40] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h24 h26 h38 h86 h88 h90 h94 h100 h102 h104 h108
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u30 := (R u94 Z1500 94)
  have u36 := (R u100 Z1818 100)
  have u99 := (R u108 (R u104 (R u100 Z1849 100) 104) 108)
  have u98 := (R u108 (R u104 (R u100 Z1855 100) 104) 108)
  have u116 := (R u108 (R u104 (R u100 Z1861 100) 104) 108)
  have u68 := (R u108 (R u104 (R u100 Z1862 100) 104) 108)
  have u40 := (R u104 Z2030 104)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R (R (R (R Z4385 u26 26) u38 38) u90 90) u102 102)
  have u81 := (R (R (R (R Z4386 u26 26) u38 38) u90 90) u102 102)
  have u33 := (R (R (R (R Z4387 u26 26) u38 38) u90 90) u102 102)
  have u97 := (R (R (R (R Z4388 u26 26) u38 38) u90 90) u102 102)
  have u22 := (R (R (R (R (R Z5331 u26 26) u38 38) u86 86) u90 90) u102 102)
  have good : Claims4 f s26720 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4822 u26 26) u90 90),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R (R (R Z911 u81 81) u86 86) u90 90),(R Z6026 u68 68),(R (R (R Z911 u81 81) u86 86) u90 90),(R (R (R Z911 u81 81) u86 86) u90 90)⟩,⟨(R u108 Z2218 108),(R (R Z6887 u24 24) u88 88),(R u108 Z2218 108),(R u108 Z2218 108)⟩,(R Z3119 u116 116)⟩,⟨⟨Z247,(R (R Z5223 u26 26) u90 90),Z247,Z247⟩,⟨Z1174,Z6174,Z1174,Z1174⟩,⟨Z2393,(R (R Z7188 u24 24) u88 88),Z2393,Z2393⟩,(R u127 Z3262 127)⟩,⟨⟨(R Z484 u26 26),(R (R Z5539 u26 26) u90 90),(R Z484 u26 26),(R Z484 u26 26)⟩,⟨(R Z1446 u90 90),(R (R Z6393 u24 24) u88 88),(R Z1446 u90 90),(R Z1446 u90 90)⟩,⟨Z2665,(R (R Z7499 u24 24) u88 88),Z2665,Z2665⟩,Z3531⟩,⟨⟨Z689,(R (R Z5801 u38 38) u102 102),Z689,Z689⟩,⟨Z1990,Z6622,Z1990,Z1990⟩,(R u49 Z2929 49),Z3763⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4933,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z951,Z6055,Z951,Z951⟩,⟨(R u108 Z2281 108),(R (R Z6951 u24 24) u88 88),(R u108 Z2281 108),(R u108 Z2281 108)⟩,(R u127 Z3165 127)⟩,⟨⟨(R u15 Z318 15),Z5263,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨(R (R Z1285 u81 81) u90 90),Z6211,(R (R Z1285 u81 81) u90 90),(R (R Z1285 u81 81) u90 90)⟩,⟨Z2454,Z7236,Z2454,Z2454⟩,(R u127 Z3295 127)⟩,⟨⟨(R u15 Z525 15),(R (R Z5568 u26 26) u90 90),(R u15 Z525 15),(R u15 Z525 15)⟩,⟨(R u94 (R (R Z1547 u86 86) u90 90) 94),Z6442,(R u94 (R (R Z1547 u86 86) u90 90) 94),(R u94 (R (R Z1547 u86 86) u90 90) 94)⟩,⟨(R u113 Z2733 113),(R (R (R Z7530 u24 24) u88 88) u98 98),(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3596⟩,⟨⟨Z719,Z5824,Z719,Z719⟩,⟨Z2083,Z6710,Z2083,Z2083⟩,Z2986,Z3829⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z5024 u38 38) u102 102),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z984,Z6094,Z984,Z984⟩,⟨Z2329,(R Z7035 u116 116),Z2329,Z2329⟩,(R u94 Z3212 94)⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z5308,(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨Z1387,Z6264,Z1387,Z1387⟩,⟨(R u113 Z2525 113),(R (R Z7314 u24 24) u88 88),(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3357⟩,⟨⟨(R Z587 u44 44),(R (R Z5621 u38 38) u102 102),(R Z587 u44 44),(R Z587 u44 44)⟩,⟨(R (R Z1627 u24 24) u30 30),Z6492,(R (R Z1627 u24 24) u30 30),(R (R Z1627 u24 24) u30 30)⟩,⟨(R (R Z2802 u86 86) u102 102),(R (R (R Z7565 u24 24) u88 88) u116 116),(R (R Z2802 u86 86) u102 102),(R (R Z2802 u86 86) u102 102)⟩,Z3644⟩,⟨⟨(R u79 Z749 79),(R Z5955 u68 68),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R Z2133 u97 97),(R Z6752 u68 68),(R Z2133 u97 97),(R Z2133 u97 97)⟩,(R Z3015 u90 90),Z3866⟩⟩,⟨⟨⟨(R u1 Z199 1),(R (R Z5111 u26 26) u90 90),(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R (R Z1072 u81 81) u86 86),(R Z6134 u99 99),(R (R Z1072 u81 81) u86 86),(R (R Z1072 u81 81) u86 86)⟩,⟨Z2355,(R (R Z7091 u24 24) u88 88),Z2355,Z2355⟩,(R u63 Z3244 63)⟩,⟨⟨(R u65 Z437 65),(R (R Z5509 u26 26) u90 90),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1414,(R (R (R Z6363 u24 24) u88 88) u98 98),Z1414,Z1414⟩,⟨(R u49 Z2550 49),(R (R Z7407 u24 24) u88 88),(R u49 Z2550 49),(R u49 Z2550 49)⟩,Z3455⟩,⟨⟨(R u15 Z634 15),Z5734,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R (R Z1789 u33 33) u36 36),(R Z6566 u98 98),(R (R Z1789 u33 33) u36 36),(R (R Z1789 u33 33) u36 36)⟩,⟨(R u127 Z2849 127),(R Z7837 u116 116),(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3718⟩,⟨⟨(R u15 Z767 15),(R (R Z5990 u68 68) u98 98),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u108 Z2165 108),(R (R (R (R Z6803 u24 24) u68 68) u88 88) u116 116),(R u108 Z2165 108),(R u108 Z2165 108)⟩,(R u127 Z3063 127),(R (R Z4742 u38 38) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4855,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R (R (R Z915 u81 81) u86 86) u90 90),Z6032,(R (R (R Z915 u81 81) u86 86) u90 90),(R (R (R Z915 u81 81) u86 86) u90 90)⟩,⟨(R Z2241 u99 99),(R Z6908 u99 99),(R Z2241 u99 99),(R Z2241 u99 99)⟩,(R u63 Z3127 63)⟩,⟨⟨Z275,(R (R Z5228 u26 26) u90 90),Z275,Z275⟩,⟨(R Z1180 u88 88),Z6184,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R Z2398 u102 102),(R Z7199 u116 116),(R Z2398 u102 102),(R Z2398 u102 102)⟩,(R u63 Z3267 63)⟩,⟨⟨Z496,(R (R (R (R Z5552 u26 26) u38 38) u90 90) u102 102),Z496,Z496⟩,⟨(R u94 Z1478 94),(R (R Z6397 u24 24) u88 88),(R u94 Z1478 94),(R u94 Z1478 94)⟩,⟨(R Z2672 u36 36),(R (R Z7504 u24 24) u88 88),(R Z2672 u36 36),(R Z2672 u36 36)⟩,Z3542⟩,⟨⟨(R u94 Z703 94),(R (R Z5807 u38 38) u102 102),(R u94 Z703 94),(R u94 Z703 94)⟩,⟨(R u104 Z2013 104),Z6659,(R u104 Z2013 104),(R u104 Z2013 104)⟩,(R u113 Z2943 113),Z3773⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4968 u26 26) u90 90),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z964 u81 81),(R Z6064 u98 98),(R Z964 u81 81),(R Z964 u81 81)⟩,⟨(R u108 (R u100 Z2286 100) 108),(R (R Z6957 u24 24) u88 88),(R u108 (R u100 Z2286 100) 108),(R u108 (R u100 Z2286 100) 108)⟩,Z3182⟩,⟨⟨(R u79 Z334 79),(R (R Z5277 u38 38) u102 102),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1343,(R Z6222 u116 116),Z1343,Z1343⟩,⟨(R Z2478 u40 40),(R Z7255 u98 98),(R Z2478 u40 40),(R Z2478 u40 40)⟩,Z3316⟩,⟨⟨(R u79 Z544 79),(R (R Z5574 u26 26) u90 90),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R u94 (R (R Z1551 u86 86) u90 90) 94),(R Z6458 u99 99),(R u94 (R (R Z1551 u86 86) u90 90) 94),(R u94 (R (R Z1551 u86 86) u90 90) 94)⟩,⟨(R u113 Z2744 113),(R (R (R Z7538 u24 24) u88 88) u99 99),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3616⟩,⟨⟨(R u15 Z732 15),Z5848,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z2096,(R (R (R Z6717 u24 24) u68 68) u88 88),Z2096,Z2096⟩,(R Z2990 u26 26),Z3842⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z5028 u38 38) u102 102),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z998,Z6100,Z998,Z998⟩,⟨Z2340,Z7052,Z2340,Z2340⟩,Z3217⟩,⟨⟨(R u104 Z394 104),(R (R (R (R Z5422 u26 26) u38 38) u90 90) u102 102),(R u104 Z394 104),(R u104 Z394 104)⟩,⟨Z1392,Z6288,Z1392,Z1392⟩,⟨(R u113 Z2531 113),(R (R Z7319 u24 24) u88 88),(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3392⟩,⟨⟨(R u108 Z595 108),(R (R Z5654 u38 38) u102 102),(R u108 Z595 108),(R u108 Z595 108)⟩,⟨(R u94 Z1644 94),(R Z6538 u98 98),(R u94 Z1644 94),(R u94 Z1644 94)⟩,⟨Z2806,Z7677,Z2806,Z2806⟩,Z3661⟩,⟨⟨(R u79 Z753 79),(R Z5960 u68 68),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z2141,(R Z6762 u68 68),Z2141,Z2141⟩,(R u63 Z3019 63),Z3875⟩⟩,⟨⟨⟨(R u1 Z211 1),(R (R Z5159 u38 38) u102 102),(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R u22 Z1083 22),Z6140,(R u22 Z1083 22),(R u22 Z1083 22)⟩,⟨Z2364,(R Z7131 u98 98),Z2364,Z2364⟩,(R u127 Z3250 127)⟩,⟨⟨(R u65 Z447 65),(R (R Z5517 u26 26) u90 90),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1427,(R (R Z6371 u24 24) u88 88),Z1427,Z1427⟩,⟨(R u113 Z2576 113),Z7432,(R u113 Z2576 113),(R u113 Z2576 113)⟩,Z3463⟩,⟨⟨(R u79 Z648 79),Z5749,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1891,(R Z6578 u99 99),Z1891,Z1891⟩,⟨Z2859,Z7851,Z2859,Z2859⟩,Z3735⟩,⟨⟨(R u79 Z787 79),(R (R Z5995 u68 68) u99 99),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z2172,(R (R Z6826 u68 68) u116 116),Z2172,Z2172⟩,Z3080,Z4764⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4870 u38 38) u102 102),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z926,Z6040,Z926,Z926⟩,⟨(R u108 (R u100 Z2273 100) 108),Z6934,(R u108 (R u100 Z2273 100) 108),(R u108 (R u100 Z2273 100) 108)⟩,(R u63 Z3140 63)⟩,⟨⟨(R (R Z296 u86 86) u102 102),(R (R Z5234 u26 26) u90 90),(R (R Z296 u86 86) u102 102),(R (R Z296 u86 86) u102 102)⟩,⟨Z1251,(R Z6195 u98 98),Z1251,Z1251⟩,⟨(R u63 (R u15 Z2411 15) 63),(R (R (R Z7206 u24 24) u88 88) u99 99),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,(R u63 Z3271 63)⟩,⟨⟨Z507,(R (R (R (R Z5556 u26 26) u38 38) u90 90) u102 102),Z507,Z507⟩,⟨(R u94 Z1482 94),(R Z6410 u98 98),(R u94 Z1482 94),(R u94 Z1482 94)⟩,⟨(R u49 Z2706 49),(R (R Z7510 u24 24) u88 88),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3575⟩,⟨⟨(R u94 Z709 94),(R (R Z5811 u38 38) u102 102),(R u94 Z709 94),(R u94 Z709 94)⟩,⟨(R u104 (R u100 Z2062 100) 104),Z6670,(R u104 (R u100 Z2062 100) 104),(R u104 (R u100 Z2062 100) 104)⟩,(R u113 Z2953 113),Z3799⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4975 u26 26) u90 90),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z969 u81 81),Z6071,(R Z969 u81 81),(R Z969 u81 81)⟩,⟨Z2300,(R Z6999 u98 98),Z2300,Z2300⟩,(R Z3199 u30 30)⟩,⟨⟨(R u79 Z343 79),(R (R Z5281 u38 38) u102 102),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1369,Z6230,Z1369,Z1369⟩,⟨(R u108 (R u104 Z2497 104) 108),Z7282,(R u108 (R u104 Z2497 104) 108),(R u108 (R u104 Z2497 104) 108)⟩,Z3324⟩,⟨⟨(R u79 Z555 79),(R (R Z5583 u26 26) u90 90),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z6472,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2755,(R (R Z7553 u24 24) u88 88),Z2755,Z2755⟩,Z3620⟩,⟨⟨(R u15 Z741 15),Z5882,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R Z2108 u33 33),(R Z6731 u68 68),(R Z2108 u33 33),(R Z2108 u33 33)⟩,Z2997,Z3854⟩⟩,⟨⟨⟨Z158,Z5066,Z158,Z158⟩,⟨(R (R (R Z1022 u68 68) u88 88) u116 116),(R (R Z6114 u24 24) u88 88),(R (R (R Z1022 u68 68) u88 88) u116 116),(R (R (R Z1022 u68 68) u88 88) u116 116)⟩,⟨Z2344,Z7067,Z2344,Z2344⟩,(R u94 Z3221 94)⟩,⟨⟨(R u1 Z411 1),Z5436,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1400,(R Z6310 u98 98),Z1400,Z1400⟩,⟨(R u49 Z2542 49),(R Z7361 u98 98),(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3413⟩,⟨⟨(R u108 Z610 108),(R (R Z5717 u38 38) u102 102),(R u108 Z610 108),(R u108 Z610 108)⟩,⟨(R (R (R Z1734 u33 33) u36 36) u38 38),(R Z6548 u98 98),(R (R (R Z1734 u33 33) u36 36) u38 38),(R (R (R Z1734 u33 33) u36 36) u38 38)⟩,⟨(R u63 Z2826 63),(R Z7755 u98 98),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3686⟩,⟨⟨Z758,(R Z5970 u68 68),Z758,Z758⟩,⟨Z2145,(R (R (R Z6779 u24 24) u68 68) u88 88),Z2145,Z2145⟩,(R u127 Z3045 127),Z3881⟩⟩,⟨⟨⟨(R u65 Z225 65),(R (R Z5163 u38 38) u102 102),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1129,Z6156,Z1129,Z1129⟩,⟨Z2371,Z7159,Z2371,Z2371⟩,(R u127 Z3254 127)⟩,⟨⟨Z455,(R (R (R (R Z5523 u26 26) u38 38) u90 90) u102 102),Z455,Z455⟩,⟨Z1437,(R (R Z6380 u24 24) u88 88),Z1437,Z1437⟩,⟨(R u49 Z2596 49),Z7485,(R u49 Z2596 49),(R u49 Z2596 49)⟩,Z3488⟩,⟨⟨(R u79 Z659 79),(R (R Z5791 u38 38) u102 102),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R (R Z1896 u33 33) u38 38),(R (R Z6590 u99 99) u116 116),(R (R Z1896 u33 33) u38 38),(R (R Z1896 u33 33) u38 38)⟩,(R (R Z2884 u24 24) u40 40),Z3745⟩,⟨⟨(R u79 Z791 79),(R Z6007 u68 68),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨Z2181,(R (R (R Z6845 u68 68) u98 98) u116 116),Z2181,Z2181⟩,(R Z3096 u44 44),Z4779⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),(R (R Z4912 u38 38) u102 102),(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨(R Z941 u17 17),(R (R Z6048 u24 24) u88 88),(R Z941 u17 17),(R Z941 u17 17)⟩,⟨(R u108 (R u100 Z2277 100) 108),(R (R Z6946 u24 24) u88 88),(R u108 (R u100 Z2277 100) 108),(R u108 (R u100 Z2277 100) 108)⟩,(R u127 Z3154 127)⟩,⟨⟨Z300,(R (R Z5249 u38 38) u102 102),Z300,Z300⟩,⟨Z1273,(R Z6200 u99 99),Z1273,Z1273⟩,⟨(R u127 (R u79 Z2437 79) 127),(R (R (R Z7212 u24 24) u88 88) u116 116),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,(R u127 Z3291 127)⟩,⟨⟨(R Z511 u90 90),(R (R Z5562 u26 26) u90 90),(R Z511 u90 90),(R Z511 u90 90)⟩,⟨(R u94 Z1529 94),(R Z6416 u99 99),(R u94 Z1529 94),(R u94 Z1529 94)⟩,⟨(R u49 Z2719 49),(R (R (R Z7525 u24 24) u88 88) u98 98),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3589⟩,⟨⟨(R u94 Z714 94),(R (R Z5815 u38 38) u102 102),(R u94 Z714 94),(R u94 Z714 94)⟩,⟨(R u104 (R u100 Z2073 100) 104),Z6696,(R u104 (R u100 Z2073 100) 104),(R u104 (R u100 Z2073 100) 104)⟩,Z2961,Z3823⟩⟩,⟨⟨⟨Z88,Z4987,Z88,Z88⟩,⟨Z974,Z6087,Z974,Z974⟩,⟨Z2318,Z7015,Z2318,Z2318⟩,Z3208⟩,⟨⟨Z353,Z5294,Z353,Z353⟩,⟨Z1376,Z6244,Z1376,Z1376⟩,⟨(R u49 Z2514 49),(R (R Z7307 u24 24) u88 88),(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3351⟩,⟨⟨Z565,Z5601,Z565,Z565⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z6483 u116 116),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2781,(R (R (R Z7561 u24 24) u88 88) u116 116),Z2781,Z2781⟩,Z3637⟩,⟨⟨(R u79 Z745 79),(R (R Z5898 u24 24) u88 88),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z2116,(R Z6747 u68 68),Z2116,Z2116⟩,Z3008,Z3861⟩⟩,⟨⟨⟨(R Z165 u36 36),(R (R Z5104 u26 26) u90 90),(R Z165 u36 36),(R Z165 u36 36)⟩,⟨(R u22 Z1032 22),Z6124,(R u22 Z1032 22),(R u22 Z1032 22)⟩,⟨Z2349,(R (R (R Z7085 u24 24) u88 88) u98 98),Z2349,Z2349⟩,(R u63 Z3235 63)⟩,⟨⟨(R u1 Z423 1),(R (R Z5477 u38 38) u102 102),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1404,(R (R Z6350 u24 24) u88 88),Z1404,Z1404⟩,⟨(R u49 Z2546 49),(R (R Z7399 u24 24) u88 88),(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3434⟩,⟨⟨(R u15 Z621 15),(R (R Z5721 u38 38) u102 102),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1783,(R (R Z6559 u98 98) u116 116),Z1783,Z1783⟩,⟨(R u127 Z2840 127),(R Z7765 u98 98),(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3701⟩,⟨⟨(R u15 Z763 15),(R (R (R Z5976 u24 24) u68 68) u88 88),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z2155,(R (R (R (R Z6796 u24 24) u68 68) u88 88) u98 98),Z2155,Z2155⟩,(R u127 Z3056 127),Z3886⟩⟩,⟨⟨⟨(R u65 Z233 65),(R (R Z5208 u26 26) u90 90),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1155,Z6163,Z1155,Z1155⟩,⟨Z2384,(R Z7171 u116 116),Z2384,Z2384⟩,(R u127 Z3258 127)⟩,⟨⟨(R Z480 u26 26),(R (R Z5535 u26 26) u90 90),(R Z480 u26 26),(R Z480 u26 26)⟩,⟨(R Z1441 u90 90),(R (R (R Z6389 u24 24) u88 88) u116 116),(R Z1441 u90 90),(R Z1441 u90 90)⟩,⟨(R u113 Z2633 113),(R (R (R Z7492 u24 24) u88 88) u99 99),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3496⟩,⟨⟨Z678,(R (R Z5797 u38 38) u102 102),Z678,Z678⟩,⟨(R (R Z1922 u97 97) u102 102),(R Z6600 u99 99),(R (R Z1922 u97 97) u102 102),(R (R Z1922 u97 97) u102 102)⟩,Z2912,Z3759⟩,⟨⟨Z810,(R (R Z6019 u68 68) u116 116),Z810,Z810⟩,⟨Z2204,(R Z6873 u68 68),Z2204,Z2204⟩,(R u108 Z3109 108),(R (R Z4815 u26 26) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4825 u26 26) u90 90),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R (R (R Z912 u81 81) u86 86) u90 90),(R Z6028 u68 68),(R (R (R Z912 u81 81) u86 86) u90 90),(R (R (R Z912 u81 81) u86 86) u90 90)⟩,⟨(R u108 Z2219 108),(R (R Z6903 u24 24) u88 88),(R u108 Z2219 108),(R u108 Z2219 108)⟩,Z3124⟩,⟨⟨(R u22 Z255 22),(R (R Z5224 u26 26) u90 90),(R u22 Z255 22),(R u22 Z255 22)⟩,⟨(R Z1176 u88 88),(R (R Z6178 u24 24) u88 88),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R Z2395 u102 102),Z7190,(R Z2395 u102 102),(R Z2395 u102 102)⟩,(R u127 Z3263 127)⟩,⟨⟨(R Z485 u26 26),(R (R Z5540 u26 26) u90 90),(R Z485 u26 26),(R Z485 u26 26)⟩,⟨Z1447,(R (R Z6394 u24 24) u88 88),Z1447,Z1447⟩,⟨(R Z2668 u36 36),(R (R Z7500 u24 24) u88 88),(R Z2668 u36 36),(R Z2668 u36 36)⟩,Z3536⟩,⟨⟨(R Z694 u30 30),(R (R Z5802 u38 38) u102 102),(R Z694 u30 30),(R Z694 u30 30)⟩,⟨(R Z2001 u40 40),Z6623,(R Z2001 u40 40),(R Z2001 u40 40)⟩,(R u49 Z2930 49),Z3764⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4952 u26 26) u90 90),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z952,Z6056,Z952,Z952⟩,⟨(R u108 (R u100 Z2282 100) 108),(R (R Z6953 u24 24) u88 88),(R u108 (R u100 Z2282 100) 108),(R u108 (R u100 Z2282 100) 108)⟩,(R u127 Z3166 127)⟩,⟨⟨(R u15 Z320 15),Z5264,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R (R Z1286 u81 81) u90 90),Z6212,(R (R Z1286 u81 81) u90 90),(R (R Z1286 u81 81) u90 90)⟩,⟨Z2470,(R Z7251 u98 98),Z2470,Z2470⟩,(R u127 Z3297 127)⟩,⟨⟨(R u15 Z531 15),(R (R Z5569 u26 26) u90 90),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u94 (R (R Z1548 u86 86) u90 90) 94),(R Z6454 u98 98),(R u94 (R (R Z1548 u86 86) u90 90) 94),(R u94 (R (R Z1548 u86 86) u90 90) 94)⟩,⟨(R u113 Z2738 113),(R (R (R Z7535 u24 24) u88 88) u99 99),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3613⟩,⟨⟨(R u15 Z726 15),Z5828,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z2084,(R Z6713 u68 68),Z2084,Z2084⟩,(R Z2987 u26 26),Z3830⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z5025 u38 38) u102 102),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z985,Z6095,Z985,Z985⟩,⟨Z2330,(R (R Z7039 u24 24) u88 88),Z2330,Z2330⟩,(R u94 Z3213 94)⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z5309,(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨Z1388,Z6272,Z1388,Z1388⟩,⟨(R u113 Z2526 113),(R (R Z7316 u24 24) u88 88),(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3359⟩,⟨⟨(R Z588 u44 44),(R (R Z5623 u38 38) u102 102),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R (R Z1628 u24 24) u30 30),(R (R Z6534 u98 98) u99 99),(R (R Z1628 u24 24) u30 30),(R (R Z1628 u24 24) u30 30)⟩,⟨(R (R Z2803 u86 86) u102 102),(R (R Z7566 u24 24) u88 88),(R (R Z2803 u86 86) u102 102),(R (R Z2803 u86 86) u102 102)⟩,Z3645⟩,⟨⟨(R u79 Z750 79),(R Z5956 u68 68),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R Z2134 u97 97),(R (R Z6755 u68 68) u99 99),(R Z2134 u97 97),(R Z2134 u97 97)⟩,(R Z3016 u90 90),Z3868⟩⟩,⟨⟨⟨(R u1 Z200 1),(R (R Z5112 u26 26) u90 90),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R (R Z1074 u81 81) u86 86),(R Z6135 u99 99),(R (R Z1074 u81 81) u86 86),(R (R Z1074 u81 81) u86 86)⟩,⟨Z2358,(R (R (R Z7092 u24 24) u88 88) u116 116),Z2358,Z2358⟩,(R u63 Z3247 63)⟩,⟨⟨(R u65 Z440 65),(R (R Z5510 u26 26) u90 90),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1419,(R (R (R Z6364 u24 24) u88 88) u98 98),Z1419,Z1419⟩,⟨(R u49 Z2551 49),(R (R (R Z7408 u24 24) u88 88) u116 116),(R u49 Z2551 49),(R u49 Z2551 49)⟩,Z3456⟩,⟨⟨(R u79 Z645 79),Z5735,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1871,(R Z6568 u98 98),Z1871,Z1871⟩,⟨(R u127 Z2850 127),Z7839,(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3719⟩,⟨⟨(R u15 Z768 15),(R (R Z5991 u68 68) u98 98),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u108 Z2166 108),(R (R (R Z6804 u24 24) u68 68) u88 88),(R u108 Z2166 108),(R u108 Z2166 108)⟩,Z3068,Z4747⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z4857,(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨Z917,Z6034,Z917,Z917⟩,⟨(R u108 Z2269 108),(R Z6914 u116 116),(R u108 Z2269 108),(R u108 Z2269 108)⟩,(R u63 Z3128 63)⟩,⟨⟨Z284,(R (R Z5230 u26 26) u90 90),Z284,Z284⟩,⟨Z1181,Z6187,Z1181,Z1181⟩,⟨(R Z2399 u102 102),(R (R Z7202 u24 24) u88 88),(R Z2399 u102 102),(R Z2399 u102 102)⟩,(R u63 Z3268 63)⟩,⟨⟨Z498,(R (R (R (R Z5553 u26 26) u38 38) u90 90) u102 102),Z498,Z498⟩,⟨(R u94 Z1479 94),(R (R Z6398 u24 24) u88 88),(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨(R Z2673 u36 36),(R (R Z7506 u24 24) u88 88),(R Z2673 u36 36),(R Z2673 u36 36)⟩,Z3543⟩,⟨⟨(R u94 Z705 94),(R (R Z5808 u38 38) u102 102),(R u94 Z705 94),(R u94 Z705 94)⟩,⟨Z2019,(R Z6663 u116 116),Z2019,Z2019⟩,(R u113 Z2946 113),Z3774⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R (R (R Z4970 u26 26) u38 38) u90 90) u102 102),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z965 u81 81),(R Z6066 u99 99),(R Z965 u81 81),(R Z965 u81 81)⟩,⟨(R u108 (R u100 Z2288 100) 108),(R (R Z6958 u24 24) u88 88),(R u108 (R u100 Z2288 100) 108),(R u108 (R u100 Z2288 100) 108)⟩,Z3188⟩,⟨⟨(R u79 Z335 79),(R (R Z5278 u38 38) u102 102),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1363,(R Z6223 u116 116),Z1363,Z1363⟩,⟨(R (R Z2479 u40 40) u44 44),(R Z7256 u98 98),(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,Z3317⟩,⟨⟨(R u79 Z545 79),(R (R Z5577 u26 26) u90 90),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨(R u94 (R (R Z1552 u86 86) u90 90) 94),(R Z6459 u99 99),(R u94 (R (R Z1552 u86 86) u90 90) 94),(R u94 (R (R Z1552 u86 86) u90 90) 94)⟩,⟨(R u113 Z2745 113),(R (R (R Z7543 u24 24) u88 88) u116 116),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3617⟩,⟨⟨(R u15 Z734 15),Z5849,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R Z2104 u33 33),(R (R Z6721 u68 68) u98 98),(R Z2104 u33 33),(R Z2104 u33 33)⟩,(R Z2991 u26 26),Z3847⟩⟩,⟨⟨⟨(R (R Z139 u68 68) u99 99),Z5052,(R (R Z139 u68 68) u99 99),(R (R Z139 u68 68) u99 99)⟩,⟨(R (R (R Z1019 u68 68) u88 88) u116 116),Z6102,(R (R (R Z1019 u68 68) u88 88) u116 116),(R (R (R Z1019 u68 68) u88 88) u116 116)⟩,⟨Z2341,(R (R Z7054 u24 24) u88 88),Z2341,Z2341⟩,(R u94 Z3218 94)⟩,⟨⟨(R (R Z400 u68 68) u88 88),(R (R Z5424 u26 26) u90 90),(R (R Z400 u68 68) u88 88),(R (R Z400 u68 68) u88 88)⟩,⟨Z1393,Z6292,Z1393,Z1393⟩,⟨(R u113 Z2534 113),(R Z7340 u116 116),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3395⟩,⟨⟨(R u108 Z601 108),(R (R Z5673 u38 38) u102 102),(R u108 Z601 108),(R u108 Z601 108)⟩,⟨(R u94 Z1645 94),(R Z6540 u98 98),(R u94 Z1645 94),(R u94 Z1645 94)⟩,⟨(R u63 Z2814 63),(R Z7685 u116 116),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3665⟩,⟨⟨(R u79 Z754 79),(R Z5962 u68 68),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z2142,(R (R (R Z6765 u24 24) u68 68) u88 88),Z2142,Z2142⟩,(R u63 Z3024 63),Z3878⟩⟩,⟨⟨⟨(R u1 Z212 1),(R (R Z5160 u38 38) u102 102),(R u1 Z212 1),(R u1 Z212 1)⟩,⟨(R u22 Z1086 22),Z6147,(R u22 Z1086 22),(R u22 Z1086 22)⟩,⟨Z2367,(R Z7133 u98 98),Z2367,Z2367⟩,(R u127 Z3251 127)⟩,⟨⟨(R u65 Z449 65),(R (R Z5519 u26 26) u90 90),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1428,(R (R Z6372 u24 24) u88 88),Z1428,Z1428⟩,⟨(R (R Z2593 u98 98) u116 116),(R Z7445 u98 98),(R (R Z2593 u98 98) u116 116),(R (R Z2593 u98 98) u116 116)⟩,Z3464⟩,⟨⟨(R u79 Z656 79),Z5752,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R (R Z1892 u33 33) u38 38),(R Z6579 u99 99),(R (R Z1892 u33 33) u38 38),(R (R Z1892 u33 33) u38 38)⟩,⟨Z2860,(R Z7852 u116 116),Z2860,Z2860⟩,Z3737⟩,⟨⟨(R u79 Z788 79),(R (R Z5996 u68 68) u99 99),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u108 Z2174 108),(R Z6828 u68 68),(R u108 Z2174 108),(R u108 Z2174 108)⟩,Z3082,(R (R Z4770 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4872 u38 38) u102 102),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z934,Z6042,Z934,Z934⟩,⟨(R u108 Z2274 108),(R Z6936 u98 98),(R u108 Z2274 108),(R u108 Z2274 108)⟩,(R u127 Z3151 127)⟩,⟨⟨(R (R Z297 u86 86) u102 102),(R (R Z5238 u38 38) u102 102),(R (R Z297 u86 86) u102 102),(R (R Z297 u86 86) u102 102)⟩,⟨Z1254,(R Z6196 u98 98),Z1254,Z1254⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R Z7207 u24 24) u88 88),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,(R u63 Z3272 63)⟩,⟨⟨(R Z508 u90 90),(R (R (R (R Z5557 u26 26) u38 38) u90 90) u102 102),(R Z508 u90 90),(R Z508 u90 90)⟩,⟨(R u94 Z1483 94),(R Z6411 u98 98),(R u94 Z1483 94),(R u94 Z1483 94)⟩,⟨(R u49 Z2707 49),(R (R Z7511 u24 24) u88 88),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3578⟩,⟨⟨(R u94 Z711 94),(R (R Z5812 u38 38) u102 102),(R u94 Z711 94),(R u94 Z711 94)⟩,⟨(R u104 (R u100 Z2063 100) 104),Z6672,(R u104 (R u100 Z2063 100) 104),(R u104 (R u100 Z2063 100) 104)⟩,(R u113 Z2955 113),Z3800⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4976 u26 26) u90 90),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z970,Z6079,Z970,Z970⟩,⟨Z2303,(R Z7000 u98 98),Z2303,Z2303⟩,(R Z3200 u30 30)⟩,⟨⟨(R u79 Z344 79),(R (R Z5283 u38 38) u102 102),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1370,Z6232,Z1370,Z1370⟩,⟨(R u108 (R u104 Z2498 104) 108),Z7289,(R u108 (R u104 Z2498 104) 108),(R u108 (R u104 Z2498 104) 108)⟩,Z3325⟩,⟨⟨(R u79 Z556 79),(R (R Z5589 u38 38) u102 102),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z6478,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u22 Z2757 22),(R (R (R Z7554 u24 24) u88 88) u116 116),(R u22 Z2757 22),(R u22 Z2757 22)⟩,Z3632⟩,⟨⟨(R u79 Z742 79),Z5886,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R Z2109 u33 33),(R (R (R Z6734 u24 24) u68 68) u88 88),(R Z2109 u33 33),(R Z2109 u33 33)⟩,Z3002,Z3858⟩⟩,⟨⟨⟨Z162,(R (R Z5088 u26 26) u90 90),Z162,Z162⟩,⟨Z1023,(R (R Z6115 u24 24) u88 88),Z1023,Z1023⟩,⟨Z2345,(R (R Z7068 u24 24) u88 88),Z2345,Z2345⟩,(R u94 Z3222 94)⟩,⟨⟨(R u1 Z414 1),Z5447,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1401,Z6328,Z1401,Z1401⟩,⟨(R u49 Z2543 49),(R Z7366 u99 99),(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3417⟩,⟨⟨(R Z612 u68 68),(R (R Z5718 u38 38) u102 102),(R Z612 u68 68),(R Z612 u68 68)⟩,⟨(R (R (R Z1735 u33 33) u36 36) u38 38),(R Z6555 u98 98),(R (R (R Z1735 u33 33) u36 36) u38 38),(R (R (R Z1735 u33 33) u36 36) u38 38)⟩,⟨Z2829,(R (R Z7756 u98 98) u116 116),Z2829,Z2829⟩,Z3688⟩,⟨⟨(R u15 Z759 15),(R Z5972 u68 68),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z2146,(R Z6791 u68 68),Z2146,Z2146⟩,(R u127 Z3049 127),Z3882⟩⟩,⟨⟨⟨(R u65 Z226 65),(R (R Z5164 u38 38) u102 102),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1148,(R Z6158 u116 116),Z1148,Z1148⟩,⟨(R Z2374 u38 38),(R Z7160 u116 116),(R Z2374 u38 38),(R Z2374 u38 38)⟩,(R u127 Z3255 127)⟩,⟨⟨Z459,(R (R Z5525 u26 26) u90 90),Z459,Z459⟩,⟨Z1438,(R (R Z6386 u24 24) u88 88),Z1438,Z1438⟩,⟨(R u49 Z2597 49),(R Z7486 u116 116),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3489⟩,⟨⟨(R u79 Z660 79),(R (R Z5792 u38 38) u102 102),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R (R Z1918 u97 97) u102 102),(R (R Z6591 u99 99) u116 116),(R (R Z1918 u97 97) u102 102),(R (R Z1918 u97 97) u102 102)⟩,(R u104 Z2888 104),Z3746⟩,⟨⟨(R u79 Z792 79),(R Z6008 u68 68),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R Z2187 u98 98),(R (R Z6847 u68 68) u98 98),(R Z2187 u98 98),(R Z2187 u98 98)⟩,(R u108 Z3100 108),(R (R Z4799 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R Z4923 u26 26) u90 90),Z35,Z35⟩,⟨Z948,Z6050,Z948,Z948⟩,⟨(R u108 Z2278 108),(R (R Z6947 u24 24) u88 88),(R u108 Z2278 108),(R u108 Z2278 108)⟩,(R u127 Z3162 127)⟩,⟨⟨(R u15 Z308 15),(R (R Z5259 u38 38) u102 102),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1274,Z6202,Z1274,Z1274⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R Z7213 u24 24) u88 88),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,(R u127 Z3292 127)⟩,⟨⟨(R u15 Z513 15),(R (R Z5565 u26 26) u90 90),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨(R u94 Z1530 94),Z6428,(R u94 Z1530 94),(R u94 Z1530 94)⟩,⟨(R u113 Z2727 113),(R (R (R Z7527 u24 24) u88 88) u98 98),(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3591⟩,⟨⟨Z715,(R (R Z5816 u38 38) u102 102),Z715,Z715⟩,⟨(R u104 (R u100 Z2074 100) 104),(R Z6702 u116 116),(R u104 (R u100 Z2074 100) 104),(R u104 (R u100 Z2074 100) 104)⟩,Z2965,Z3826⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4993 u38 38) u102 102),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z978,Z6088,Z978,Z978⟩,⟨Z2326,Z7026,Z2326,Z2326⟩,Z3209⟩,⟨⟨Z354,Z5296,Z354,Z354⟩,⟨Z1377,Z6248,Z1377,Z1377⟩,⟨(R u49 Z2515 49),(R (R Z7308 u24 24) u88 88),(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3352⟩,⟨⟨Z567,Z5604,Z567,Z567⟩,⟨(R u127 (R u79 Z1598 79) 127),Z6487,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2790,(R (R Z7562 u24 24) u88 88),Z2790,Z2790⟩,Z3639⟩,⟨⟨(R u79 Z746 79),(R Z5918 u99 99),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z2121,(R Z6748 u68 68),Z2121,Z2121⟩,Z3012,Z3862⟩⟩,⟨⟨⟨(R Z166 u36 36),(R (R (R (R Z5106 u26 26) u38 38) u90 90) u102 102),(R Z166 u36 36),(R Z166 u36 36)⟩,⟨Z1037,(R Z6130 u98 98),Z1037,Z1037⟩,⟨Z2351,(R (R (R Z7086 u24 24) u88 88) u99 99),Z2351,Z2351⟩,(R u63 Z3238 63)⟩,⟨⟨(R u1 Z424 1),(R (R Z5479 u38 38) u102 102),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1411,(R (R Z6354 u24 24) u88 88),Z1411,Z1411⟩,⟨(R u49 Z2547 49),(R (R (R Z7401 u24 24) u88 88) u98 98),(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3437⟩,⟨⟨(R u15 Z622 15),(R (R Z5722 u38 38) u102 102),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R (R Z1786 u33 33) u36 36),(R Z6562 u98 98),(R (R Z1786 u33 33) u36 36),(R (R Z1786 u33 33) u36 36)⟩,⟨(R u127 Z2841 127),(R (R Z7766 u98 98) u116 116),(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3703⟩,⟨⟨(R u15 Z764 15),(R Z5982 u68 68),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z2156,(R (R (R Z6798 u24 24) u68 68) u88 88),Z2156,Z2156⟩,(R u127 Z3057 127),Z4733⟩⟩,⟨⟨⟨(R u65 Z237 65),(R (R Z5213 u38 38) u102 102),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1167,Z6164,Z1167,Z1167⟩,⟨Z2386,(R (R Z7174 u24 24) u88 88),Z2386,Z2386⟩,(R u127 Z3259 127)⟩,⟨⟨Z481,(R (R Z5536 u26 26) u90 90),Z481,Z481⟩,⟨(R Z1442 u90 90),(R (R (R Z6390 u24 24) u88 88) u116 116),(R Z1442 u90 90),(R Z1442 u90 90)⟩,⟨(R u113 Z2635 113),(R (R Z7495 u24 24) u88 88),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3498⟩,⟨⟨Z682,(R (R Z5798 u38 38) u102 102),Z682,Z682⟩,⟨(R Z1923 u97 97),Z6607,(R Z1923 u97 97),(R Z1923 u97 97)⟩,(R u49 Z2920 49),Z3760⟩,⟨⟨Z864,(R Z6022 u68 68),Z864,Z864⟩,⟨(R Z2210 u44 44),(R Z6880 u68 68),(R Z2210 u44 44),(R Z2210 u44 44)⟩,Z3110,(R (R (R (R Z4817 u26 26) u38 38) u90 90) u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4850 u38 38) u102 102),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R Z913 u81 81) u86 86),Z6030,(R (R Z913 u81 81) u86 86),(R (R Z913 u81 81) u86 86)⟩,⟨(R u108 Z2225 108),Z6905,(R u108 Z2225 108),(R u108 Z2225 108)⟩,(R u63 Z3125 63)⟩,⟨⟨(R u22 Z261 22),(R (R (R (R Z5226 u26 26) u38 38) u90 90) u102 102),(R u22 Z261 22),(R u22 Z261 22)⟩,⟨(R Z1177 u88 88),(R (R Z6179 u24 24) u88 88),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R Z2396 u102 102),(R Z7192 u98 98),(R Z2396 u102 102),(R Z2396 u102 102)⟩,(R u63 Z3265 63)⟩,⟨⟨Z486,(R (R Z5541 u26 26) u90 90),Z486,Z486⟩,⟨(R Z1470 u30 30),(R (R Z6395 u24 24) u88 88),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R Z2670 u36 36),(R (R (R Z7502 u24 24) u88 88) u98 98),(R Z2670 u36 36),(R Z2670 u36 36)⟩,Z3538⟩,⟨⟨(R Z695 u30 30),(R (R Z5803 u38 38) u102 102),(R Z695 u30 30),(R Z695 u30 30)⟩,⟨(R u104 Z2006 104),Z6624,(R u104 Z2006 104),(R u104 Z2006 104)⟩,(R u49 Z2932 49),Z3765⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4957 u38 38) u102 102),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z953,(R Z6062 u98 98),Z953,Z953⟩,⟨(R u108 (R u100 Z2283 100) 108),(R (R Z6955 u24 24) u88 88),(R u108 (R u100 Z2283 100) 108),(R u108 (R u100 Z2283 100) 108)⟩,Z3175⟩,⟨⟨(R u79 Z328 79),Z5265,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R Z1287 u81 81),Z6218,(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨(R (R Z2476 u40 40) u44 44),(R Z7253 u98 98),(R (R Z2476 u40 40) u44 44),(R (R Z2476 u40 40) u44 44)⟩,(R u127 Z3299 127)⟩,⟨⟨(R u79 Z539 79),(R (R Z5572 u26 26) u90 90),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R u94 (R Z1549 u90 90) 94),(R Z6455 u98 98),(R u94 (R Z1549 u90 90) 94),(R u94 (R Z1549 u90 90) 94)⟩,⟨(R u113 Z2739 113),(R (R (R (R Z7536 u24 24) u88 88) u99 99) u116 116),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3614⟩,⟨⟨(R u15 Z728 15),Z5843,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z2086,(R Z6714 u68 68),Z2086,Z2086⟩,(R Z2988 u26 26),Z3831⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z5026 u38 38) u102 102),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z986,Z6096,Z986,Z986⟩,⟨Z2338,(R Z7043 u98 98),Z2338,Z2338⟩,Z3214⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z5310,(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨Z1389,Z6280,Z1389,Z1389⟩,⟨(R u113 Z2527 113),(R (R (R Z7317 u24 24) u88 88) u116 116),(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3375⟩,⟨⟨(R Z590 u44 44),Z5636,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R Z1629 u30 30),(R (R Z6535 u98 98) u99 99),(R Z1629 u30 30),(R Z1629 u30 30)⟩,⟨(R (R Z2804 u86 86) u102 102),(R Z7591 u98 98),(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩,Z3649⟩,⟨⟨(R u79 Z751 79),(R Z5958 u68 68),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R Z2135 u97 97),(R Z6758 u68 68),(R Z2135 u97 97),(R Z2135 u97 97)⟩,(R Z3017 u90 90),Z3873⟩⟩,⟨⟨⟨(R u1 Z201 1),(R (R Z5139 u38 38) u102 102),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R Z1075 u81 81),(R Z6136 u99 99),(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨Z2360,(R (R Z7093 u24 24) u88 88),Z2360,Z2360⟩,(R u127 Z3248 127)⟩,⟨⟨(R u65 Z441 65),(R (R (R (R Z5512 u26 26) u38 38) u90 90) u102 102),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1425,(R (R (R Z6366 u24 24) u88 88) u99 99),Z1425,Z1425⟩,⟨(R u113 Z2572 113),(R (R Z7409 u24 24) u88 88),(R u113 Z2572 113),(R u113 Z2572 113)⟩,Z3458⟩,⟨⟨(R u79 Z646 79),Z5736,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1885,(R Z6571 u99 99),Z1885,Z1885⟩,⟨(R u127 Z2852 127),(R Z7841 u116 116),(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3722⟩,⟨⟨(R u79 Z785 79),(R (R Z5992 u68 68) u98 98),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z2168,(R (R (R Z6805 u24 24) u68 68) u88 88),Z2168,Z2168⟩,Z3071,(R (R Z4754 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4868 u38 38) u102 102),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z922,Z6035,Z922,Z922⟩,⟨(R u108 (R u100 Z2270 100) 108),(R (R Z6918 u24 24) u88 88),(R u108 (R u100 Z2270 100) 108),(R u108 (R u100 Z2270 100) 108)⟩,(R u63 Z3137 63)⟩,⟨⟨(R Z294 u86 86),(R (R Z5231 u26 26) u90 90),(R Z294 u86 86),(R Z294 u86 86)⟩,⟨Z1235,Z6188,Z1235,Z1235⟩,⟨(R Z2400 u102 102),(R (R Z7203 u24 24) u88 88),(R Z2400 u102 102),(R Z2400 u102 102)⟩,(R u63 Z3269 63)⟩,⟨⟨Z503,(R (R (R (R Z5554 u26 26) u38 38) u90 90) u102 102),Z503,Z503⟩,⟨(R u94 Z1480 94),(R (R Z6399 u24 24) u88 88),(R u94 Z1480 94),(R u94 Z1480 94)⟩,⟨Z2700,(R (R Z7508 u24 24) u88 88),Z2700,Z2700⟩,Z3553⟩,⟨⟨(R u94 Z707 94),(R (R Z5809 u38 38) u102 102),(R u94 Z707 94),(R u94 Z707 94)⟩,⟨(R Z2029 u99 99),Z6667,(R Z2029 u99 99),(R Z2029 u99 99)⟩,(R u113 Z2947 113),Z3793⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4972 u26 26) u90 90),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z966 u81 81),(R Z6067 u99 99),(R Z966 u81 81),(R Z966 u81 81)⟩,⟨(R u108 Z2291 108),(R Z6973 u99 99),(R u108 Z2291 108),(R u108 Z2291 108)⟩,Z3194⟩,⟨⟨(R u79 Z340 79),(R (R Z5279 u38 38) u102 102),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1364,Z6226,Z1364,Z1364⟩,⟨(R u108 (R u104 Z2491 104) 108),(R Z7263 u99 99),(R u108 (R u104 Z2491 104) 108),(R u108 (R u104 Z2491 104) 108)⟩,Z3318⟩,⟨⟨(R u79 Z550 79),(R (R Z5578 u26 26) u90 90),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1553,(R Z6460 u99 99),Z1553,Z1553⟩,⟨Z2750,(R (R Z7544 u24 24) u88 88),Z2750,Z2750⟩,Z3618⟩,⟨⟨(R u15 Z735 15),Z5853,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R Z2105 u33 33),(R Z6729 u68 68),(R Z2105 u33 33),(R Z2105 u33 33)⟩,Z2992,Z3848⟩⟩,⟨⟨⟨Z147,(R (R Z5059 u26 26) u90 90),Z147,Z147⟩,⟨(R (R Z1020 u68 68) u116 116),Z6104,(R (R Z1020 u68 68) u116 116),(R (R Z1020 u68 68) u116 116)⟩,⟨Z2342,(R Z7058 u98 98),Z2342,Z2342⟩,(R u94 Z3219 94)⟩,⟨⟨Z406,(R (R Z5427 u26 26) u90 90),Z406,Z406⟩,⟨Z1394,(R (R Z6294 u24 24) u88 88),Z1394,Z1394⟩,⟨(R u113 (R (R Z2540 u81 81) u97 97) 113),Z7342,(R u113 (R (R Z2540 u81 81) u97 97) 113),(R u113 (R (R Z2540 u81 81) u97 97) 113)⟩,Z3397⟩,⟨⟨(R u108 Z604 108),(R (R Z5676 u38 38) u102 102),(R u108 Z604 108),(R u108 Z604 108)⟩,⟨(R Z1657 u88 88),(R Z6546 u98 98),(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u63 Z2815 63),(R Z7686 u116 116),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3670⟩,⟨⟨(R u79 Z755 79),(R Z5963 u68 68),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z2143,(R Z6767 u68 68),Z2143,Z2143⟩,(R u63 Z3025 63),Z3879⟩⟩,⟨⟨⟨(R u1 Z213 1),(R (R Z5161 u38 38) u102 102),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u22 Z1095 22),Z6148,(R u22 Z1095 22),(R u22 Z1095 22)⟩,⟨(R Z2369 u38 38),(R (R Z7134 u98 98) u116 116),(R Z2369 u38 38),(R Z2369 u38 38)⟩,(R u127 Z3252 127)⟩,⟨⟨(R u65 Z450 65),(R (R Z5520 u26 26) u90 90),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1429,(R (R Z6378 u24 24) u88 88),Z1429,Z1429⟩,⟨Z2594,(R Z7451 u98 98),Z2594,Z2594⟩,Z3465⟩,⟨⟨(R u79 Z657 79),(R (R Z5789 u38 38) u102 102),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R (R Z1893 u33 33) u38 38),(R Z6580 u99 99),(R (R Z1893 u33 33) u38 38),(R (R Z1893 u33 33) u38 38)⟩,(R Z2881 u24 24),Z3741⟩,⟨⟨(R u79 Z789 79),(R Z5998 u68 68),(R u79 Z789 79),(R u79 Z789 79)⟩,⟨(R u108 Z2175 108),(R (R Z6842 u68 68) u98 98),(R u108 Z2175 108),(R u108 Z2175 108)⟩,Z3086,(R (R Z4775 u38 38) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4874 u38 38) u102 102),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z935,(R (R Z6046 u24 24) u88 88),Z935,Z935⟩,⟨(R u108 Z2275 108),(R Z6937 u99 99),(R u108 Z2275 108),(R u108 Z2275 108)⟩,(R u127 Z3152 127)⟩,⟨⟨(R (R Z298 u86 86) u102 102),Z5240,(R (R Z298 u86 86) u102 102),(R (R Z298 u86 86) u102 102)⟩,⟨(R (R Z1259 u17 17) u26 26),(R Z6198 u99 99),(R (R Z1259 u17 17) u26 26),(R (R Z1259 u17 17) u26 26)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R Z7209 u24 24) u88 88),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,(R u63 Z3273 63)⟩,⟨⟨(R Z509 u90 90),(R (R (R (R Z5558 u26 26) u38 38) u90 90) u102 102),(R Z509 u90 90),(R Z509 u90 90)⟩,⟨Z1490,(R Z6412 u98 98),Z1490,Z1490⟩,⟨(R u49 Z2712 49),(R (R (R (R Z7522 u24 24) u88 88) u98 98) u99 99),(R u49 Z2712 49),(R u49 Z2712 49)⟩,Z3579⟩,⟨⟨Z712,(R (R Z5813 u38 38) u102 102),Z712,Z712⟩,⟨(R u104 Z2064 104),(R Z6691 u116 116),(R u104 Z2064 104),(R u104 Z2064 104)⟩,(R u113 Z2956 113),Z3813⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4977 u26 26) u90 90),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z972,Z6080,Z972,Z972⟩,⟨Z2304,(R Z7007 u99 99),Z2304,Z2304⟩,(R Z3201 u30 30)⟩,⟨⟨(R u79 Z346 79),(R (R Z5284 u38 38) u102 102),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1371,Z6236,Z1371,Z1371⟩,⟨(R u49 Z2509 49),(R Z7290 u116 116),(R u49 Z2509 49),(R u49 Z2509 49)⟩,Z3327⟩,⟨⟨(R u79 Z557 79),Z5591,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z6479,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u22 Z2768 22),(R (R Z7555 u24 24) u88 88),(R u22 Z2768 22),(R u22 Z2768 22)⟩,Z3633⟩,⟨⟨(R u79 Z743 79),Z5887,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z2110,(R (R Z6738 u68 68) u98 98),Z2110,Z2110⟩,Z3003,Z3859⟩⟩,⟨⟨⟨(R Z163 u36 36),(R (R Z5093 u38 38) u102 102),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R u22 Z1025 22),(R (R Z6116 u24 24) u88 88),(R u22 Z1025 22),(R u22 Z1025 22)⟩,⟨Z2347,(R (R Z7082 u24 24) u88 88),Z2347,Z2347⟩,(R u94 Z3223 94)⟩,⟨⟨(R u1 Z415 1),(R (R Z5455 u38 38) u102 102),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1402,Z6336,Z1402,Z1402⟩,⟨(R u49 Z2544 49),Z7387,(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3418⟩,⟨⟨Z618,(R (R Z5719 u38 38) u102 102),Z618,Z618⟩,⟨(R (R Z1736 u33 33) u36 36),(R Z6556 u98 98),(R (R Z1736 u33 33) u36 36),(R (R Z1736 u33 33) u36 36)⟩,⟨(R u127 Z2834 127),(R Z7758 u98 98),(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3697⟩,⟨⟨(R u15 Z760 15),(R (R (R Z5974 u24 24) u68 68) u88 88),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z2153,(R (R (R Z6793 u24 24) u68 68) u88 88),Z2153,Z2153⟩,(R u127 Z3050 127),Z3883⟩⟩,⟨⟨⟨(R u65 Z227 65),Z5166,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1153 u24 24),(R Z6159 u116 116),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2380,Z7162,Z2380,Z2380⟩,(R u127 Z3256 127)⟩,⟨⟨Z460,(R (R Z5528 u26 26) u90 90),Z460,Z460⟩,⟨Z1439,(R (R Z6387 u24 24) u88 88),Z1439,Z1439⟩,⟨(R u49 Z2598 49),(R (R Z7489 u24 24) u88 88),(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3493⟩,⟨⟨Z669,(R (R Z5794 u38 38) u102 102),Z669,Z669⟩,⟨(R (R Z1919 u97 97) u102 102),(R Z6595 u99 99),(R (R Z1919 u97 97) u102 102),(R (R Z1919 u97 97) u102 102)⟩,(R u104 Z2899 104),Z3756⟩,⟨⟨(R u79 Z793 79),(R Z6015 u68 68),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z2189,(R (R Z6855 u68 68) u99 99),Z2189,Z2189⟩,Z3101,Z4802⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4926,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z949,Z6052,Z949,Z949⟩,⟨(R u108 (R u100 Z2279 100) 108),(R (R (R Z6949 u24 24) u88 88) u98 98),(R u108 (R u100 Z2279 100) 108),(R u108 (R u100 Z2279 100) 108)⟩,(R u127 Z3163 127)⟩,⟨⟨(R u15 Z309 15),Z5260,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R (R Z1282 u81 81) u90 90),Z6204,(R (R Z1282 u81 81) u90 90),(R (R Z1282 u81 81) u90 90)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R Z7214 u24 24) u88 88),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,(R u127 Z3293 127)⟩,⟨⟨(R u15 Z518 15),(R (R Z5566 u26 26) u90 90),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u94 Z1536 94),Z6435,(R u94 Z1536 94),(R u94 Z1536 94)⟩,⟨(R u113 Z2731 113),(R (R (R (R Z7528 u24 24) u88 88) u98 98) u116 116),(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3593⟩,⟨⟨(R u94 Z716 94),Z5819,(R u94 Z716 94),(R u94 Z716 94)⟩,⟨(R u104 (R u100 Z2075 100) 104),(R Z6703 u116 116),(R u104 (R u100 Z2075 100) 104),(R u104 (R u100 Z2075 100) 104)⟩,Z2966,Z3827⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z5003 u38 38) u102 102),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z979,(R Z6090 u116 116),Z979,Z979⟩,⟨Z2327,Z7033,Z2327,Z2327⟩,(R u94 Z3210 94)⟩,⟨⟨Z364,Z5297,Z364,Z364⟩,⟨Z1381,(R Z6256 u98 98),Z1381,Z1381⟩,⟨(R u49 Z2518 49),(R (R (R Z7310 u24 24) u88 88) u98 98),(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3353⟩,⟨⟨Z576,(R (R Z5618 u38 38) u102 102),Z576,Z576⟩,⟨(R u127 (R u79 Z1599 79) 127),Z6488,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R Z2800 u102 102),(R (R Z7563 u24 24) u88 88),(R Z2800 u102 102),(R Z2800 u102 102)⟩,Z3641⟩,⟨⟨(R u79 Z747 79),Z5922,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R Z2130 u97 97),(R Z6749 u68 68),(R Z2130 u97 97),(R Z2130 u97 97)⟩,(R Z3013 u90 90),Z3863⟩⟩,⟨⟨⟨(R Z167 u36 36),(R (R Z5108 u26 26) u90 90),(R Z167 u36 36),(R Z167 u36 36)⟩,⟨(R (R Z1070 u81 81) u86 86),(R Z6131 u98 98),(R (R Z1070 u81 81) u86 86),(R (R Z1070 u81 81) u86 86)⟩,⟨Z2352,(R (R Z7087 u24 24) u88 88),Z2352,Z2352⟩,(R u63 Z3239 63)⟩,⟨⟨(R u1 Z426 1),Z5484,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1412,(R (R Z6356 u24 24) u88 88),Z1412,Z1412⟩,⟨(R u49 Z2548 49),(R (R (R Z7402 u24 24) u88 88) u99 99),(R u49 Z2548 49),(R u49 Z2548 49)⟩,Z3439⟩,⟨⟨(R u15 Z630 15),(R (R Z5723 u38 38) u102 102),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R (R Z1787 u33 33) u36 36),(R Z6563 u98 98),(R (R Z1787 u33 33) u36 36),(R (R Z1787 u33 33) u36 36)⟩,⟨(R u127 Z2846 127),(R (R Z7767 u98 98) u116 116),(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3708⟩,⟨⟨(R u15 Z765 15),(R Z5983 u68 68),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R Z2162 u44 44),(R (R (R Z6800 u24 24) u68 68) u88 88),(R Z2162 u44 44),(R Z2162 u44 44)⟩,(R u127 Z3061 127),(R (R Z4737 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z238 65),Z5214,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1168,Z6168,Z1168,Z1168⟩,⟨Z2387,Z7176,Z2387,Z2387⟩,(R u127 Z3260 127)⟩,⟨⟨(R Z482 u26 26),(R (R Z5537 u26 26) u90 90),(R Z482 u26 26),(R Z482 u26 26)⟩,⟨(R Z1443 u90 90),(R (R (R Z6391 u24 24) u88 88) u116 116),(R Z1443 u90 90),(R Z1443 u90 90)⟩,⟨(R (R Z2645 u99 99) u116 116),(R (R Z7497 u24 24) u88 88),(R (R Z2645 u99 99) u116 116),(R (R Z2645 u99 99) u116 116)⟩,Z3500⟩,⟨⟨Z684,(R (R Z5799 u38 38) u102 102),Z684,Z684⟩,⟨Z1977,Z6608,Z1977,Z1977⟩,(R u49 Z2921 49),Z3761⟩,⟨⟨(R (R Z888 u17 17) u26 26),(R Z6023 u68 68),(R (R Z888 u17 17) u26 26),(R (R Z888 u17 17) u26 26)⟩,⟨(R Z2212 u44 44),(R (R Z6882 u68 68) u116 116),(R Z2212 u44 44),(R Z2212 u44 44)⟩,(R u108 Z3113 108),(R (R Z4819 u26 26) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4851,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R (R Z914 u81 81) u90 90),Z6031,(R (R Z914 u81 81) u90 90),(R (R Z914 u81 81) u90 90)⟩,⟨Z2231,(R Z6907 u98 98),Z2231,Z2231⟩,(R u63 Z3126 63)⟩,⟨⟨(R Z269 u38 38),(R (R Z5227 u26 26) u90 90),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R Z1179 u88 88),(R (R Z6180 u24 24) u88 88),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2397,(R Z7193 u99 99),Z2397,Z2397⟩,(R u63 Z3266 63)⟩,⟨⟨Z492,(R (R (R (R Z5551 u26 26) u38 38) u90 90) u102 102),Z492,Z492⟩,⟨(R Z1471 u30 30),(R (R Z6396 u24 24) u88 88),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R Z2671 u36 36),(R (R (R Z7503 u24 24) u88 88) u99 99),(R Z2671 u36 36),(R Z2671 u36 36)⟩,Z3540⟩,⟨⟨Z702,(R (R Z5806 u38 38) u102 102),Z702,Z702⟩,⟨(R u104 Z2007 104),Z6628,(R u104 Z2007 104),(R u104 Z2007 104)⟩,(R u113 Z2940 113),Z3767⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4966 u26 26) u90 90),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z960,(R Z6063 u98 98),Z960,Z960⟩,⟨(R u108 (R u100 Z2285 100) 108),(R (R (R Z6956 u24 24) u88 88) u116 116),(R u108 (R u100 Z2285 100) 108),(R u108 (R u100 Z2285 100) 108)⟩,Z3177⟩,⟨⟨(R u79 Z331 79),Z5267,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1341,Z6220,Z1341,Z1341⟩,⟨(R Z2477 u44 44),(R (R Z7254 u98 98) u116 116),(R Z2477 u44 44),(R Z2477 u44 44)⟩,(R u127 Z3300 127)⟩,⟨⟨(R u79 Z543 79),(R (R Z5573 u26 26) u90 90),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨(R u94 (R Z1550 u86 86) 94),(R Z6456 u98 98),(R u94 (R Z1550 u86 86) 94),(R u94 (R Z1550 u86 86) 94)⟩,⟨(R u113 Z2743 113),(R (R (R Z7537 u24 24) u88 88) u99 99),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3615⟩,⟨⟨(R u15 Z730 15),Z5847,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z2089,(R Z6716 u68 68),Z2089,Z2089⟩,(R Z2989 u26 26),Z3832⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z5027 u38 38) u102 102),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z990,Z6098,Z990,Z990⟩,⟨Z2339,Z7047,Z2339,Z2339⟩,(R u94 Z3216 94)⟩,⟨⟨(R u104 Z383 104),(R (R Z5420 u26 26) u90 90),(R u104 Z383 104),(R u104 Z383 104)⟩,⟨Z1390,(R Z6284 u116 116),Z1390,Z1390⟩,⟨(R u113 Z2530 113),(R (R Z7318 u24 24) u88 88),(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3380⟩,⟨⟨Z594,Z5643,Z594,Z594⟩,⟨(R (R Z1630 u24 24) u30 30),(R (R Z6536 u98 98) u99 99),(R (R Z1630 u24 24) u30 30),(R (R Z1630 u24 24) u30 30)⟩,⟨(R (R Z2805 u86 86) u102 102),(R Z7651 u98 98),(R (R Z2805 u86 86) u102 102),(R (R Z2805 u86 86) u102 102)⟩,Z3651⟩,⟨⟨(R u79 Z752 79),(R Z5959 u68 68),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z2136,(R (R Z6761 u68 68) u116 116),Z2136,Z2136⟩,Z3018,Z3874⟩⟩,⟨⟨⟨(R u1 Z206 1),(R (R Z5158 u38 38) u102 102),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u22 Z1082 22),Z6139,(R u22 Z1082 22),(R u22 Z1082 22)⟩,⟨Z2361,(R (R Z7094 u24 24) u88 88),Z2361,Z2361⟩,(R u127 Z3249 127)⟩,⟨⟨(R u65 Z446 65),(R (R Z5514 u26 26) u90 90),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1426,(R (R (R Z6368 u24 24) u88 88) u99 99),Z1426,Z1426⟩,⟨(R u113 Z2574 113),(R (R Z7410 u24 24) u88 88),(R u113 Z2574 113),(R u113 Z2574 113)⟩,Z3460⟩,⟨⟨(R u79 Z647 79),Z5748,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1887,(R Z6572 u99 99),Z1887,Z1887⟩,⟨Z2855,(R Z7850 u116 116),Z2855,Z2855⟩,Z3724⟩,⟨⟨(R u79 Z786 79),(R (R Z5994 u68 68) u99 99),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z2169,(R Z6812 u68 68),Z2169,Z2169⟩,Z3073,(R (R Z4759 u38 38) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4869 u38 38) u102 102),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z925,Z6036,Z925,Z925⟩,⟨(R u108 Z2271 108),(R (R Z6932 u24 24) u88 88),(R u108 Z2271 108),(R u108 Z2271 108)⟩,(R u63 Z3138 63)⟩,⟨⟨(R Z295 u102 102),(R (R Z5232 u26 26) u90 90),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1248,(R Z6194 u98 98),Z1248,Z1248⟩,⟨Z2401,(R (R (R Z7205 u24 24) u88 88) u98 98),Z2401,Z2401⟩,(R u63 Z3270 63)⟩,⟨⟨(R Z506 u90 90),(R (R (R (R Z5555 u26 26) u38 38) u90 90) u102 102),(R Z506 u90 90),(R Z506 u90 90)⟩,⟨(R u94 Z1481 94),(R (R Z6400 u24 24) u88 88),(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨(R u49 Z2701 49),(R (R (R Z7509 u24 24) u88 88) u116 116),(R u49 Z2701 49),(R u49 Z2701 49)⟩,Z3572⟩,⟨⟨Z708,(R (R Z5810 u38 38) u102 102),Z708,Z708⟩,⟨(R u104 (R u100 Z2061 100) 104),Z6668,(R u104 (R u100 Z2061 100) 104),(R u104 (R u100 Z2061 100) 104)⟩,(R u113 Z2952 113),Z3794⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4974 u26 26) u90 90),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z967 u81 81),(R Z6068 u99 99),(R Z967 u81 81),(R Z967 u81 81)⟩,⟨Z2295,Z6980,Z2295,Z2295⟩,Z3198⟩,⟨⟨(R u79 Z341 79),(R (R Z5280 u38 38) u102 102),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1366,Z6228,Z1366,Z1366⟩,⟨(R u108 Z2493 108),Z7279,(R u108 Z2493 108),(R u108 Z2493 108)⟩,Z3320⟩,⟨⟨(R u79 Z551 79),(R (R Z5581 u26 26) u90 90),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z6464,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2753,(R (R Z7545 u24 24) u88 88),Z2753,Z2753⟩,Z3619⟩,⟨⟨(R u15 Z737 15),Z5870,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R Z2107 u33 33),(R Z6730 u68 68),(R Z2107 u33 33),(R Z2107 u33 33)⟩,Z2994,Z3849⟩⟩,⟨⟨⟨Z149,(R (R Z5064 u38 38) u102 102),Z149,Z149⟩,⟨(R (R (R Z1021 u68 68) u88 88) u116 116),Z6112,(R (R (R Z1021 u68 68) u88 88) u116 116),(R (R (R Z1021 u68 68) u88 88) u116 116)⟩,⟨Z2343,Z7062,Z2343,Z2343⟩,Z3220⟩,⟨⟨(R u1 Z408 1),(R (R Z5430 u26 26) u90 90),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1399,(R (R Z6296 u24 24) u88 88),Z1399,Z1399⟩,⟨Z2541,(R Z7356 u98 98),Z2541,Z2541⟩,Z3412⟩,⟨⟨(R u108 Z607 108),Z5688,(R u108 Z607 108),(R u108 Z607 108)⟩,⟨(R (R (R Z1733 u33 33) u36 36) u38 38),(R Z6547 u98 98),(R (R (R Z1733 u33 33) u36 36) u38 38),(R (R (R Z1733 u33 33) u36 36) u38 38)⟩,⟨(R u63 Z2820 63),Z7687,(R u63 Z2820 63),(R u63 Z2820 63)⟩,Z3684⟩,⟨⟨(R u79 Z757 79),(R Z5964 u68 68),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z2144,(R (R Z6776 u68 68) u116 116),Z2144,Z2144⟩,(R u63 Z3037 63),Z3880⟩⟩,⟨⟨⟨(R u65 Z221 65),(R (R Z5162 u38 38) u102 102),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R (R (R u22 Z1102 22) u24 24) u30 30),Z6155,(R (R (R u22 Z1102 22) u24 24) u30 30),(R (R (R u22 Z1102 22) u24 24) u30 30)⟩,⟨(R Z2370 u38 38),(R Z7136 u98 98),(R Z2370 u38 38),(R Z2370 u38 38)⟩,(R u127 Z3253 127)⟩,⟨⟨(R u65 Z452 65),(R (R Z5521 u26 26) u90 90),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1430,(R (R Z6379 u24 24) u88 88),Z1430,Z1430⟩,⟨(R u49 Z2595 49),(R Z7459 u99 99),(R u49 Z2595 49),(R u49 Z2595 49)⟩,Z3467⟩,⟨⟨(R u79 Z658 79),(R (R Z5790 u38 38) u102 102),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R (R Z1894 u33 33) u38 38),(R Z6587 u99 99),(R (R Z1894 u33 33) u38 38),(R (R Z1894 u33 33) u38 38)⟩,(R (R Z2883 u24 24) u40 40),Z3742⟩,⟨⟨(R u79 Z790 79),(R Z6000 u68 68),(R u79 Z790 79),(R u79 Z790 79)⟩,⟨(R u108 Z2178 108),(R (R Z6844 u68 68) u98 98),(R u108 Z2178 108),(R u108 Z2178 108)⟩,(R Z3094 u44 44),Z4777⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4907 u26 26) u90 90),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z940 u17 17),(R (R Z6047 u24 24) u88 88),(R Z940 u17 17),(R Z940 u17 17)⟩,⟨(R u108 (R u100 Z2276 100) 108),(R Z6943 u116 116),(R u108 (R u100 Z2276 100) 108),(R u108 (R u100 Z2276 100) 108)⟩,(R u127 Z3153 127)⟩,⟨⟨(R (R Z299 u86 86) u102 102),Z5243,(R (R Z299 u86 86) u102 102),(R (R Z299 u86 86) u102 102)⟩,⟨(R (R Z1260 u17 17) u26 26),(R Z6199 u99 99),(R (R Z1260 u17 17) u26 26),(R (R Z1260 u17 17) u26 26)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R Z7211 u24 24) u88 88),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,(R u63 Z3274 63)⟩,⟨⟨(R Z510 u90 90),(R (R Z5559 u26 26) u90 90),(R Z510 u90 90),(R Z510 u90 90)⟩,⟨Z1499,(R Z6414 u99 99),Z1499,Z1499⟩,⟨(R u49 Z2717 49),(R (R (R Z7523 u24 24) u88 88) u98 98),(R u49 Z2717 49),(R u49 Z2717 49)⟩,Z3587⟩,⟨⟨(R u94 Z713 94),(R (R Z5814 u38 38) u102 102),(R u94 Z713 94),(R u94 Z713 94)⟩,⟨(R u104 Z2065 104),Z6695,(R u104 Z2065 104),(R u104 Z2065 104)⟩,(R u113 Z2958 113),Z3820⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u98 98),(R (R Z4982 u38 38) u102 102),(R (R Z87 u68 68) u98 98),(R (R Z87 u68 68) u98 98)⟩,⟨Z973,Z6086,Z973,Z973⟩,⟨Z2314,(R Z7008 u99 99),Z2314,Z2314⟩,(R Z3203 u30 30)⟩,⟨⟨Z349,Z5288,Z349,Z349⟩,⟨Z1375,(R (R Z6238 u24 24) u88 88),Z1375,Z1375⟩,⟨(R u49 Z2511 49),(R (R Z7293 u24 24) u88 88),(R u49 Z2511 49),(R u49 Z2511 49)⟩,Z3328⟩,⟨⟨Z562,(R (R Z5599 u38 38) u102 102),Z562,Z562⟩,⟨(R u127 (R u79 Z1589 79) 127),Z6480,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R Z2774 u38 38),(R (R Z7556 u24 24) u88 88),(R Z2774 u38 38),(R Z2774 u38 38)⟩,Z3635⟩,⟨⟨(R u79 Z744 79),Z5890,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z2115,(R Z6742 u68 68),Z2115,Z2115⟩,Z3005,Z3860⟩⟩,⟨⟨⟨(R Z164 u36 36),(R (R Z5102 u26 26) u90 90),(R Z164 u36 36),(R Z164 u36 36)⟩,⟨(R u22 Z1031 22),Z6120,(R u22 Z1031 22),(R u22 Z1031 22)⟩,⟨Z2348,(R (R Z7083 u24 24) u88 88),Z2348,Z2348⟩,Z3224⟩,⟨⟨(R u1 Z421 1),(R (R Z5474 u38 38) u102 102),(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1403,Z6344,Z1403,Z1403⟩,⟨(R u49 Z2545 49),(R (R Z7398 u24 24) u88 88),(R u49 Z2545 49),(R u49 Z2545 49)⟩,Z3420⟩,⟨⟨(R u15 Z620 15),(R (R Z5720 u38 38) u102 102),(R u15 Z620 15),(R u15 Z620 15)⟩,⟨(R (R Z1737 u33 33) u38 38),(R (R Z6558 u98 98) u116 116),(R (R Z1737 u33 33) u38 38),(R (R Z1737 u33 33) u38 38)⟩,⟨(R u127 Z2837 127),(R (R Z7763 u98 98) u116 116),(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3699⟩,⟨⟨(R u15 Z762 15),(R (R (R Z5975 u24 24) u68 68) u88 88),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z2154,(R (R (R Z6794 u24 24) u68 68) u88 88),Z2154,Z2154⟩,(R u127 Z3051 127),Z3885⟩⟩,⟨⟨⟨(R u65 Z232 65),Z5173,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1154 u24 24),Z6162,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2381,Z7169,Z2381,Z2381⟩,(R u127 Z3257 127)⟩,⟨⟨Z472,(R (R (R (R Z5533 u26 26) u38 38) u90 90) u102 102),Z472,Z472⟩,⟨Z1440,(R (R Z6388 u24 24) u88 88),Z1440,Z1440⟩,⟨(R u49 Z2610 49),(R (R (R Z7491 u24 24) u88 88) u98 98),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3495⟩,⟨⟨Z671,(R (R Z5796 u38 38) u102 102),Z671,Z671⟩,⟨(R (R Z1920 u97 97) u102 102),(R Z6598 u99 99),(R (R Z1920 u97 97) u102 102),(R (R Z1920 u97 97) u102 102)⟩,(R (R Z2907 u88 88) u116 116),Z3758⟩,⟨⟨(R u79 Z794 79),(R Z6016 u68 68),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z2203,(R Z6870 u68 68),Z2203,Z2203⟩,(R u108 Z3107 108),(R (R Z4813 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R (R Z4928 u38 38) u102 102),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z950,Z6054,Z950,Z950⟩,⟨(R u108 Z2280 108),(R (R (R Z6950 u24 24) u88 88) u99 99),(R u108 Z2280 108),(R u108 Z2280 108)⟩,(R u127 Z3164 127)⟩,⟨⟨(R u15 Z315 15),Z5261,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨(R (R Z1283 u81 81) u90 90),Z6210,(R (R Z1283 u81 81) u90 90),(R (R Z1283 u81 81) u90 90)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z7235 u116 116),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,(R u127 Z3294 127)⟩,⟨⟨(R u15 Z519 15),(R (R Z5567 u26 26) u90 90),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u94 Z1542 94),(R Z6438 u116 116),(R u94 Z1542 94),(R u94 Z1542 94)⟩,⟨(R u113 Z2732 113),(R (R (R Z7529 u24 24) u88 88) u98 98),(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3595⟩,⟨⟨(R u94 Z717 94),Z5823,(R u94 Z717 94),(R u94 Z717 94)⟩,⟨(R u104 (R Z2080 u102 102) 104),(R Z6706 u116 116),(R u104 (R Z2080 u102 102) 104),(R u104 (R Z2080 u102 102) 104)⟩,Z2977,Z3828⟩⟩,⟨⟨⟨(R u1 Z92 1),Z5008,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z980,(R Z6091 u116 116),Z980,Z980⟩,⟨Z2328,(R Z7034 u116 116),Z2328,Z2328⟩,Z3211⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z5307,(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨Z1382,(R Z6260 u99 99),Z1382,Z1382⟩,⟨(R u49 (R (R Z2524 u17 17) u33 33) 49),(R (R (R Z7311 u24 24) u88 88) u99 99),(R u49 (R (R Z2524 u17 17) u33 33) 49),(R u49 (R (R Z2524 u17 17) u33 33) 49)⟩,Z3355⟩,⟨⟨Z579,(R (R Z5619 u38 38) u102 102),Z579,Z579⟩,⟨Z1606,Z6490,Z1606,Z1606⟩,⟨(R Z2801 u86 86),(R (R (R Z7564 u24 24) u88 88) u116 116),(R Z2801 u86 86),(R Z2801 u86 86)⟩,Z3642⟩,⟨⟨(R u79 Z748 79),(R Z5954 u68 68),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R Z2131 u97 97),(R (R (R Z6750 u24 24) u68 68) u88 88),(R Z2131 u97 97),(R Z2131 u97 97)⟩,(R Z3014 u90 90),Z3864⟩⟩,⟨⟨⟨Z194,(R (R Z5109 u26 26) u90 90),Z194,Z194⟩,⟨(R (R Z1071 u81 81) u86 86),(R Z6132 u98 98),(R (R Z1071 u81 81) u86 86),(R (R Z1071 u81 81) u86 86)⟩,⟨Z2354,(R (R Z7089 u24 24) u88 88),Z2354,Z2354⟩,(R u63 Z3242 63)⟩,⟨⟨(R u65 Z434 65),Z5489,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1413,(R (R (R Z6362 u24 24) u88 88) u98 98),Z1413,Z1413⟩,⟨(R u49 Z2549 49),(R (R Z7405 u24 24) u88 88),(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3452⟩,⟨⟨(R u15 Z631 15),(R (R Z5724 u38 38) u102 102),(R u15 Z631 15),(R u15 Z631 15)⟩,⟨(R (R Z1788 u33 33) u36 36),(R Z6564 u98 98),(R (R Z1788 u33 33) u36 36),(R (R Z1788 u33 33) u36 36)⟩,⟨(R u127 Z2847 127),(R Z7768 u98 98),(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3716⟩,⟨⟨(R u15 Z766 15),(R Z5984 u68 68),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u108 Z2163 108),(R (R (R Z6802 u24 24) u68 68) u88 88),(R u108 Z2163 108),(R u108 Z2163 108)⟩,(R u127 Z3062 127),Z4740⟩⟩,⟨⟨⟨(R u65 Z239 65),(R (R Z5222 u26 26) u90 90),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1171,Z6172,Z1171,Z1171⟩,⟨Z2390,(R Z7185 u116 116),Z2390,Z2390⟩,(R u127 Z3261 127)⟩,⟨⟨(R Z483 u26 26),(R (R Z5538 u26 26) u90 90),(R Z483 u26 26),(R Z483 u26 26)⟩,⟨(R Z1444 u90 90),(R (R (R Z6392 u24 24) u88 88) u116 116),(R Z1444 u90 90),(R Z1444 u90 90)⟩,⟨Z2656,(R (R (R Z7498 u24 24) u88 88) u116 116),Z2656,Z2656⟩,Z3505⟩,⟨⟨Z686,(R (R Z5800 u38 38) u102 102),Z686,Z686⟩,⟨Z1989,Z6616,Z1989,Z1989⟩,(R u49 Z2927 49),Z3762⟩,⟨⟨Z906,(R Z6024 u68 68),Z906,Z906⟩,⟨(R Z2214 u44 44),Z6884,(R Z2214 u44 44),(R Z2214 u44 44)⟩,(R u108 Z3116 108),(R (R Z4820 u26 26) u90 90)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26720 ok26720)
