import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H4_R1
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
private def s12360 : Store4 := (node (node (node (node (node (lf 155655) (lf 32439284441139) (lf 16846119099) (lf 123157785346106)) (node (lf 774698310208405636) (lf 103916332482716) (lf 3350935) (lf 990868890009862156)) (node (lf 10537361555) (lf 120410953392339) (lf 9664102416) (lf 103358656905264)) (node (lf 96218610196615) (lf 1843423) (lf 783718698971414568) (lf 115455969345604))) (node (node (lf 1122437) (lf 3691405351) (lf 1007727) (lf 138553498501216)) (node (lf 79724190736521) (lf 47834058006599) (lf 3162451) (lf 846758097833033748)) (node (lf 103914386186389) (lf 64327672045589) (lf 1080959575597105176) (lf 936857579513495600)) (node (lf 102816082665643) (lf 6912794663) (lf 11543150636) (lf 102816082665643))) (node (node (lf 40133852274697) (lf 991285) (lf 8658067569) (lf 74771354484744)) (node (lf 10403094675) (lf 57729796874249) (lf 3408241) (lf 891794097059708948)) (node (lf 8117414155484147122316) (lf 15034138836) (lf 13825064984) (lf 120954064437296)) (node (lf 59927477755949) (lf 131957436039342) (lf 11677532206) (lf 59927477755949))) (node (node (lf 11476770955) (lf 1548349) (lf 3375377) (lf 74774575874056)) (node (lf 117108525670547) (lf 62128917192783) (lf 3416479) (lf 7674692304856976687146)) (node (lf 270353) (lf 68725718605853) (lf 9297933718055750565916) (lf 7674737350748855124028)) (node (lf 1071961176664260774) (lf 13724936103172250681428) (lf 138546787188788) (lf 1071961176664260774)))) (node (node (node (lf 1204357) (lf 12483739827) (lf 68727329235005) (lf 15033172040)) (node (lf 3154255887) (lf 1564859) (lf 3506497) (lf 801717707270930444)) (node (lf 12550627475) (lf 981902380739747986) (lf 131951059927056) (lf 945859281344233520)) (node (lf 100067236438150) (lf 12987084341976450695200) (lf 11274715176) (lf 945870278205522000))) (node (node (lf 1105927) (lf 1107989974220161174) (lf 2105583) (lf 7305541231908302716936)) (node (lf 114908697043081) (lf 13826056326) (lf 3375457) (lf 990873288056373268)) (node (lf 88521223348365) (lf 121510330785941) (lf 116553870114840) (lf 108859436351536)) (node (lf 102266259734699) (lf 13282160193960348811304) (lf 11543314476) (lf 102266259734699))) (node (node (lf 92918464454791) (lf 991257) (lf 1056865) (lf 74773770403848)) (node (lf 14161207443) (lf 119860593516682) (lf 3506545) (lf 990873289667346452)) (node (lf 1319067) (lf 1794139) (lf 15033171992) (lf 8117414167024857743410)) (node (lf 11611234445) (lf 62129454063665) (lf 12214255668) (lf 11611234445))) (node (node (lf 13624500363) (lf 8389107771) (lf 3293461) (lf 936823496263729160)) (node (lf 116558232961156) (lf 62127843385361) (lf 9663873040) (lf 93465736675370)) (node (lf 15100813457) (lf 139103322218715) (lf 1134992876326256668) (lf 8117504244514963456060)) (node (lf 3288719401) (lf 16712130775) (lf 16107044916) (lf 3288719401)))) (node (node (node (lf 80273610948740) (lf 3557187605) (lf 139105067049149) (lf 1080980466318344264)) (node (lf 13892722831) (lf 1441222253529661472) (lf 3195205) (lf 846753703007846412)) (node (lf 1286173) (lf 1744981) (lf 92363808899096) (lf 103361878130736)) (node (lf 57727649128457) (lf 17248821457) (lf 1080956277062434856) (lf 57727649128457))) (node (node (lf 11208302727) (lf 3691421721) (lf 2056431) (lf 666607516205088776)) (node (lf 936828446616682632) (lf 57729259987013) (lf 3162467) (lf 846758098370002964)) (node (lf 121508719763613) (lf 14430134471) (lf 138546787024920) (lf 990906273405468720)) (node (lf 1417261) (lf 7315742763) (lf 131952938975276) (lf 1417261))) (node (node (lf 756683911430455428) (lf 103916399648939) (lf 17249018097) (lf 7674692286165279014920)) (node (lf 7748434236364146507923) (lf 100949364644900102929432590) (lf 3309941) (lf 91266444820518)) (node (lf 1269911) (lf 9224371956933029675162) (lf 1080980466318344216) (lf 936846586813218866)) (node (lf 1433647) (lf 17181843694) (lf 1116992771199516724) (lf 1433647))) (node (node (lf 9887652997285959254020) (lf 8389107765) (lf 3309863) (lf 666609717912698892)) (node (lf 14429642899) (lf 132506252353681) (lf 92368640737296) (lf 93466273873962)) (node (lf 11611218053) (lf 123709890928797) (lf 1134992876326420508) (lf 990895279094595644)) (node (lf 3288703017) (lf 8121131113) (lf 1080977167783411764) (lf 3288703017)))) (node (node (node (lf 4630618117) (lf 4094074901) (lf 1153060609606779068) (lf 136353669906516)) (node (lf 1187857) (lf 680003) (lf 3342661) (lf 891789699013197836)) (node (lf 51131384569869) (lf 46734814781461) (lf 11543085080) (lf 120952453627952)) (node (lf 1400875) (lf 942183) (lf 783720896652492844) (lf 1400875))) (node (node (lf 11208417415) (lf 991287) (lf 2023615) (lf 666607519426314248)) (node (lf 3422724115) (lf 57729259986953) (lf 3178861) (lf 945837291111743508)) (node (lf 6936696433977169445004) (lf 9076798001593970114710) (lf 1116992771199516696) (lf 990907372917112880)) (node (lf 33538124898317) (lf 7584211023) (lf 9298276000423524368428) (lf 33538124898317))) (node (node (lf 2885787659) (lf 7010609527555859234970) (lf 3285391) (lf 936823494653018120)) (node (lf 46732801155093) (lf 8781650092016033906830) (lf 3449251) (lf 93465736511530)) (node (lf 8191210140627507527822) (lf 53332555817045) (lf 8855193845887406506012) (lf 936852081955340348)) (node (lf 96218744414351) (lf 7852679251) (lf 589876) (lf 96218744414351))) (node (node (lf 86321394720901) (lf 33538661785629) (lf 3162419) (lf 846753699786522636)) (node (lf 963870385950048390) (lf 1080987069898670224) (lf 8855211853688846254096) (lf 936846584397054000)) (node (lf 1368103) (lf 1135030266232471708) (lf 8855392004271011168284) (lf 936857579513495620)) (node (lf 3288670225) (lf 8389615675) (lf 12214403126) (lf 3288670225))))) (node (node (node (node (lf 155659) (lf 92487031301390908245950482) (lf 2072701) (lf 138550948364346)) (node (lf 774704907479523466) (lf 138551150198956) (lf 3375425) (lf 76972793659404)) (node (lf 10537361547) (lf 118211795902611) (lf 9664266256) (lf 891816085010481200)) (node (lf 100616656707719) (lf 1827035) (lf 95668786282536) (lf 7248609348))) (node (node (lf 10000375941) (lf 100617327796375) (lf 974959) (lf 9298239993616737894484)) (node (lf 114908697059469) (lf 98531217821732469624815622) (lf 3277139) (lf 81368424251412)) (node (lf 103914386186381) (lf 64327135043605) (lf 100059182432280) (lf 990900775847247920)) (node (lf 96218878664843) (lf 66528037642313) (lf 1080958476085526572) (lf 96218878664843))) (node (node (lf 40134926016521) (lf 8120606745) (lf 1056893) (lf 891787497708060680)) (node (lf 12013707411) (lf 12175328519691862294538) (lf 3441009) (lf 8117513229723985657876)) (node (lf 8117414157133615890572) (lf 16644751572) (lf 14227767320) (lf 7785480240)) (node (lf 59926672416781) (lf 62129722695761) (lf 123156980039726) (lf 59926672416781))) (node (node (lf 13624254603) (lf 4094124085) (lf 3457297) (lf 7674737322161552801800)) (node (lf 117108525670533) (lf 62127843434513) (lf 3441021) (lf 846770195413827626)) (node (lf 794657) (lf 53332555767837) (lf 8855220867485170778140) (lf 8117459208518689669180)) (node (lf 1071961176664260750) (lf 13724918087124272185396) (lf 14227767348) (lf 1071961176664260750)))) (node (node (node (lf 1138823) (lf 12215279762) (lf 68726792364093) (lf 16107044936)) (node (lf 9731956875) (lf 1564855) (lf 3522881) (lf 846753700323491852)) (node (lf 14698111123) (lf 117661972979858) (lf 10469212184) (lf 990895278289027120)) (node (lf 1384489) (lf 106390194929471084095471648) (lf 1080956277062271016) (lf 990906274479308880))) (node (node (lf 4764803079) (lf 1107989974220062870) (lf 2105567) (lf 630578721601978376)) (node (lf 114909770817677) (lf 14362927238) (lf 3473761) (lf 81370840170516)) (node (lf 103914654638229) (lf 14832803989) (lf 123151745187864) (lf 936859778536783920)) (node (lf 95669055742090) (lf 13282196222757367775272) (lf 1080958476085690412) (lf 95669055742090))) (node (node (lf 92918464454789) (lf 33539064487979) (lf 17249050873) (lf 801715508247674888)) (node (lf 12013756563) (lf 13826089098) (lf 3539313) (lf 91264028901414)) (node (lf 1319063) (lf 51133398278219) (lf 16107044888) (lf 846774593728774194)) (node (lf 103915460059277) (lf 111225898279995991999184944) (lf 954863182198259764) (lf 103915460059277))) (node (node (lf 7453250302387237781643) (lf 68723570860085) (lf 3326229) (lf 945830696323792904)) (node (lf 954848892909928580) (lf 62128917192721) (lf 1008885487810838544) (lf 8117504234619358806058)) (node (lf 319523) (lf 123709890977949) (lf 102265050841116) (lf 936852083566051388)) (node (lf 3288719377) (lf 16712130743) (lf 16643981364) (lf 3288719377)))) (node (node (node (lf 872488965) (lf 7852171315) (lf 141304224522429) (lf 123159127523406)) (node (lf 11745222795) (lf 565315) (lf 3227973) (lf 891789696731480076)) (node (lf 33537050976269) (lf 51132995625029) (lf 11274616856) (lf 108856349327408)) (node (lf 7046766601) (lf 15101206689) (lf 131952670539816) (lf 7046766601))) (node (node (lf 13355786375) (lf 8120623157) (lf 2056383) (lf 7305577260705321746440)) (node (lf 936836693155233932) (lf 40136939708425) (lf 3228003) (lf 846758100785922068)) (node (lf 103914386137229) (lf 14430134423) (lf 12214255640) (lf 114356189265968)) (node (lf 33538393350187) (lf 68727060930605) (lf 136350985551916) (lf 33538393350187))) (node (node (lf 92368171745412) (lf 103916399583387) (lf 17249018081) (lf 846751503716155400)) (node (lf 1220629) (lf 114912858300615) (lf 3342709) (lf 801732000922091558)) (node (lf 1269903) (lf 9224371956933029609626) (lf 1117024657037197336) (lf 97864320352306)) (node (lf 26941189349415) (lf 16175186128) (lf 1135007169977434164) (lf 26941189349415))) (node (node (lf 86321394720907) (lf 4094009373) (lf 3162411) (lf 765688905688498188)) (node (lf 12282159239) (lf 131956429430990) (lf 8855193839290336739344) (lf 846774590507466800)) (node (lf 1417385) (lf 139103322218653) (lf 119857237147676) (lf 990895279363031100)) (node (lf 3288702993) (lf 13872528070710259515496) (lf 1080980466318344244) (lf 3288702993)))) (node (node (node (lf 4630683653) (lf 7852236853) (lf 139104999932092) (lf 123159932829786)) (node (lf 26939175837705) (lf 1459205866317692932) (lf 3342663) (lf 990868891083964428)) (node (lf 85837127663781805736280084) (lf 64327135158293) (lf 1080958476085461016) (lf 6979878960)) (node (lf 32438747504683) (lf 13060808272824844697634) (lf 8855220876281263800364) (lf 32438747504683))) (node (node (lf 13355901063) (lf 8120623129) (lf 1958111) (lf 6936741458422261956616)) (node (lf 5570207763) (lf 57729796874309) (lf 3244397) (lf 990873288056537108)) (node (lf 8117288054694580748428) (lf 16711868629) (lf 12482723864) (lf 115456506216496)) (node (lf 59927477723179) (lf 7584210991) (lf 11677368366) (lf 59927477723179))) (node (node (lf 5033271307) (lf 9224227824150620029082) (lf 3211529) (lf 945830694041976840)) (node (lf 46732801187861) (lf 1712209) (lf 3187075) (lf 7674647268860702900266)) (node (lf 270365) (lf 68725987057755) (lf 774704901304713244) (lf 990895278289092668)) (node (lf 131403384971431) (lf 7852679219) (lf 113254932742196) (lf 131403384971431))) (node (node (lf 95118293082253) (lf 68723570745373) (lf 3326259) (lf 76970377740300)) (node (lf 1677893641) (lf 131956429430928) (lf 95667175669776) (lf 97863514603568)) (node (lf 88859811120685952419553314) (lf 794719) (lf 94569274638376) (lf 108858631045188)) (node (lf 7583703081) (lf 8255135803) (lf 123157516910646) (lf 7583703081))))) (node (node (node (node (lf 1106053) (lf 92487031319405306755432466) (lf 68727329366109) (lf 13825065032)) (node (lf 774704907278172292) (lf 138551150198940) (lf 3408193) (lf 76973062094860)) (node (lf 12550643867) (lf 120410819158163) (lf 1080943082922901520) (lf 909830483788398640)) (node (lf 95668787273862) (lf 1827031) (lf 8855220874082240544808) (lf 936857581124190278))) (node (node (lf 1155205) (lf 135801968418983) (lf 2105595) (lf 6936606350433440595976)) (node (lf 114908697059465) (lf 14362984647) (lf 3490139) (lf 891794094777827348)) (node (lf 121506572230797) (lf 14832804051) (lf 4832264216) (lf 108858631045168)) (node (lf 102816082649227) (lf 62129453998121) (lf 1135001672419278892) (lf 102816082649227))) (node (node (lf 79791760605864921497911300) (lf 335897) (lf 8657969249) (lf 936823494652854280)) (node (lf 14161191059) (lf 120410416439435) (lf 3457393) (lf 945837293393559572)) (node (lf 270363) (lf 16644833494) (lf 14362001432) (lf 7785513008)) (node (lf 59927477723149) (lf 62129722695729) (lf 131953073193006) (lf 59927477723149))) (node (node (lf 11476787339) (lf 4094124077) (lf 3490065) (lf 891787499989942280)) (node (lf 85771907383428) (lf 62128917192777) (lf 3506557) (lf 846770195682263082)) (node (lf 10805813393) (lf 68725987057693) (lf 10469408796) (lf 891816087292264508)) (node (lf 1071961176664227982) (lf 13724936101522781667380) (lf 14630469684) (lf 1071961176664227982)))) (node (node (node (lf 1204359) (lf 12483715218) (lf 114852675792889672658419772) (lf 16643981384)) (node (lf 9731956871) (lf 1564847) (lf 3547567) (lf 7305757406889440149516)) (node (lf 12550627467) (lf 119860996235410) (lf 1080949679992307736) (lf 103361072824368)) (node (lf 57727649128487) (lf 12987084341976450596896) (lf 100066832859176) (lf 990906275016179792))) (node (node (lf 9597689991) (lf 9076653868811560468630) (lf 2105535) (lf 630578721870413832)) (node (lf 114909770817673) (lf 117661570228358) (lf 3490145) (lf 81371108605972)) (node (lf 103914654638221) (lf 120960574963860) (lf 131948911951896) (lf 990902974870536240)) (node (lf 102266125508746) (lf 13282196226605859799080) (lf 1135001672419442732) (lf 102266125508746))) (node (node (lf 756683911430455428) (lf 11585104750433446281258) (lf 17249050865) (lf 846751501300236296)) (node (lf 14161240211) (lf 14631395466) (lf 3178869) (lf 891803990382477350)) (node (lf 1319055) (lf 104576584825608357357961242) (lf 16643981336) (lf 846774594265645106)) (node (lf 12684992653) (lf 111225898279995991998988336) (lf 1008906378532012084) (lf 12684992653))) (node (node (lf 1155085) (lf 4094074925) (lf 3490077) (lf 74774039298056)) (node (lf 116558702747780) (lf 123709085573265) (lf 6346436645261274316816) (lf 936842188229836842)) (node (lf 352291) (lf 139103053766813) (lf 9297996768450533867548) (lf 936852083834486844)) (node (lf 7583703087) (lf 16577650871) (lf 16912449588) (lf 7583703087)))) (node (node (node (lf 4630585349) (lf 64325524299827) (lf 140754468946140) (lf 131955220676686)) (node (lf 11745222791) (lf 581699) (lf 3260741) (lf 76972793823244)) (node (lf 51129237020685) (lf 64327672045651) (lf 1080956277062172696) (lf 114354578554928)) (node (lf 11342766217) (lf 9445746397716005126304) (lf 136350717116456) (lf 11342766217))) (node (node (lf 11208351879) (lf 450601) (lf 2023663) (lf 7748299118475156291592)) (node (lf 936836693155233928) (lf 57729796874311) (lf 3260771) (lf 846758101054357524)) (node (lf 121508719730837) (lf 14430036119) (lf 954863182198259736) (lf 114356457701424)) (node (lf 26941055131661) (lf 1639371844329750572) (lf 138550008840236) (lf 26941055131661))) (node (node (lf 92368641532038) (lf 138001394393259) (lf 17248952545) (lf 846751503984590856)) (node (lf 29139004497941) (lf 8191291231262545068174) (lf 3252619) (lf 846770192460939306)) (node (lf 1564827) (lf 9224371956382669815962) (lf 1135043453861691416) (lf 97864320385074)) (node (lf 11142328842871013457934) (lf 140753663541456) (lf 12482723892) (lf 11142328842871013457934))) (node (node (lf 95117487743115) (lf 8389107757) (lf 3195179) (lf 6936741460621285212172)) (node (lf 14429642887) (lf 123159329751184) (lf 6420241635954756255760) (lf 97861098684464)) (node (lf 1384581) (lf 139103053717661) (lf 123155772080156) (lf 103361341620284)) (node (lf 7583703085) (lf 17181909238) (lf 1080987063388209204) (lf 7583703085)))) (node (node (node (lf 9463472261) (lf 7852171285) (lf 140754468700348) (lf 138553095848026)) (node (lf 82209907429036952849072140) (lf 11953868501719538221060) (lf 3244363) (lf 76973062553612)) (node (lf 85837127663781805736280076) (lf 64327672045637) (lf 1116987273641295896) (lf 7248314416)) (node (lf 90068884478223274941366282) (lf 7047274567) (lf 837764092583641132) (lf 90068884478223274941366282))) (node (node (lf 13356032135) (lf 434217) (lf 1958079) (lf 765686710691774472)) (node (lf 5570453523) (lf 44535120437257) (lf 3342701) (lf 81370840334356)) (node (lf 8117414157133615939732) (lf 16711950551) (lf 589848) (lf 120953259130928)) (node (lf 59926403964941) (lf 16175194287) (lf 1008901980485484590) (lf 59926403964941))) (node (node (lf 9597722763) (lf 9224227824150619963546) (lf 3326217) (lf 74773770567688)) (node (lf 83418980840614172431630340) (lf 53331750412361) (lf 3219847) (lf 801734199945347114)) (node (lf 2214797329) (lf 53332555816989) (lf 6862963500321660567580) (lf 103361072889916)) (node (lf 131403384938639) (lf 7718199347) (lf 123151745351732) (lf 131403384938639))) (node (node (lf 95118293049477) (lf 139100906021021) (lf 3359035) (lf 891789696731316236)) (node (lf 6107144219) (lf 50033618231379) (lf 8855220860888101011472) (lf 97863783039024)) (node (lf 88859811120682653817520134) (lf 778331) (lf 8855211866882985787432) (lf 108858899480644)) (node (lf 62125695639569) (lf 16980599003) (lf 9150666024534118629430) (lf 62125695639569))))) (node (node (node (node (lf 1138821) (lf 102816619585683) (lf 68727329366077) (lf 14630469704)) (node (lf 774704907479523460) (lf 138551150084252) (lf 3473729) (lf 6936777489418304241676)) (node (lf 14698127515) (lf 119861130461395) (lf 123154966773776) (lf 936852081955274800)) (node (lf 100066833784966) (lf 1827023) (lf 92363808997416) (lf 108858899759174))) (node (node (lf 1220741) (lf 1107989974220161190) (lf 2105591) (lf 630578719186059272)) (node (lf 88520417976457) (lf 117661570228358) (lf 3318163) (lf 936830091722620948)) (node (lf 121508719730843) (lf 14295916693) (lf 426008) (lf 108858899480624)) (node (lf 837765199746654346) (lf 13282196226605860044840) (lf 102266124582956) (lf 837765199746654346))) (node (node (lf 79791760605869319544422404) (lf 991273) (lf 1056881) (lf 990866690986606600)) (node (lf 12013723795) (lf 14631420107) (lf 3482023) (lf 990873289130475540)) (node (lf 270351) (lf 16644833492) (lf 14630469656) (lf 7674692309255023198258)) (node (lf 12684992683) (lf 62129722499121) (lf 9150666020136072118318) (lf 12684992683))) (node (node (lf 11476885643) (lf 4094124061) (lf 3522833) (lf 891787500258377736)) (node (lf 116558702747794) (lf 53331750363153) (lf 3383707) (lf 846770196219133994)) (node (lf 15100813469) (lf 68725718556701) (lf 1080949679992504348) (lf 891816087560699964)) (node (lf 3288719405) (lf 13724936103172250435636) (lf 15033172020) (lf 3288719405)))) (node (node (node (lf 1204363) (lf 4094074931) (lf 114852675792889672121417788) (lf 16912449608)) (node (lf 11745239183) (lf 499761) (lf 3178821) (lf 846753702739410956)) (node (lf 14698373275) (lf 119861130453138) (lf 783718697226534936) (lf 103361341259824)) (node (lf 7046832169) (lf 15101305041) (lf 11274879016) (lf 7046832169))) (node (node (lf 10134560903) (lf 450613) (lf 2056439) (lf 6936642379230459625480)) (node (lf 720655664502898824) (lf 44535120453701) (lf 3514795) (lf 81371645476884)) (node (lf 121506840682637) (lf 1761367) (lf 136347495333912) (lf 945870276460675120)) (node (lf 102266259726474) (lf 7315742795) (lf 123156845821996) (lf 102266259726474))) (node (node (lf 79174032212100) (lf 11585104750433446215706) (lf 17249050849) (lf 7305757404690416893960)) (node (lf 14161436819) (lf 119860593516682) (lf 3277173) (lf 936839987327270950)) (node (lf 1564833) (lf 8191345281055680184474) (lf 16912449560) (lf 8117504239017405317170)) (node (lf 103365704237196) (lf 111225898279995991730552880) (lf 1080963973643681844) (lf 103365704237196))) (node (node (lf 9887652990688889487364) (lf 4094074909) (lf 3211559) (lf 666609713886167052)) (node (lf 12282159251) (lf 132505178595473) (lf 756683907067609104) (lf 93465736970282)) (node (lf 417827) (lf 139103322218709) (lf 10469572636) (lf 936852084371357756)) (node (lf 62125695688721) (lf 2039929) (lf 1008919572671742004) (lf 62125695688721)))) (node (node (node (lf 1409392645) (lf 64324987412501) (lf 140754468946108) (lf 131955623329876)) (node (lf 13892968591) (lf 614467) (lf 3293509) (lf 76973062258700)) (node (lf 51131384569877) (lf 64327135158341) (lf 783720896249823256) (lf 115454224400432)) (node (lf 11342758024) (lf 876647) (lf 9150666016837537234984) (lf 11342758024))) (node (node (lf 13355835527) (lf 450585) (lf 2023647) (lf 666607518621007880)) (node (lf 936836693155217544) (lf 44535120453641) (lf 3211625) (lf 891794094777991188)) (node (lf 121508719730829) (lf 135804116066455) (lf 1080963973643681816) (lf 114356994572336)) (node (lf 59926672416811) (lf 1639378441399517228) (lf 9150666019036560490540) (lf 59926672416811))) (node (node (lf 92368641532036) (lf 138001260109979) (lf 3219847) (lf 891787497708224520)) (node (lf 46731190542357) (lf 8781650092566125297806) (lf 3424633) (lf 936842186350526506)) (node (lf 1237135) (lf 1810525) (lf 6420223628153316507676) (lf 891816085010546748)) (node (lf 11142328842871013425166) (lf 17181843664) (lf 1135009369000722484) (lf 11142328842871013425166))) (node (node (lf 95118293049483) (lf 8389107741) (lf 3359023) (lf 765688909715030028)) (node (lf 14429905047) (lf 131955422773392) (lf 774698305577123856) (lf 891810587452260400)) (node (lf 11544100996) (lf 1135030266232520860) (lf 138548935098396) (lf 103361878523964)) (node (lf 62125695672337) (lf 8389615707) (lf 1135039055815114804) (lf 62125695672337)))) (node (node (node (lf 10000343173) (lf 1499191) (lf 1007735) (lf 131956428636256)) (node (lf 82209907429036952849072136) (lf 1459212463387459588) (lf 3490127) (lf 765693303735009300)) (node (lf 86322065875085) (lf 51132995510293) (lf 11677319192) (lf 7785185328)) (node (lf 90068884532266470469812234) (lf 7047274535) (lf 94562832252972) (lf 90068884532266470469812234))) (node (node (lf 1122313) (lf 434201) (lf 9445859000902036996286) (lf 846751500763267080)) (node (lf 10134659219) (lf 57729259970569) (lf 3285391) (lf 81371645640724)) (node (lf 8117414157133615939724) (lf 16711950549) (lf 131948912115736) (lf 120953527566384)) (node (lf 33538393350157) (lf 16040714415) (lf 1080959575597154350) (lf 33538393350157))) (node (node (lf 10403029131) (lf 9224227823600260169882) (lf 3326221) (lf 74774039003144)) (node (lf 83418980840616371454885892) (lf 62127843434569) (lf 3391869) (lf 846770192997908522)) (node (lf 270361) (lf 51133398294557) (lf 94568469331996) (lf 103361341325372)) (node (lf 855780147877691534) (lf 68727597867093) (lf 131948912115764) (lf 855780147877691534))) (node (node (lf 702640716170477700) (lf 139100905906333) (lf 3391803) (lf 936825693676109836)) (node (lf 6107389979) (lf 102158438020455122562727954) (lf 9150368766067990708240) (lf 97864319909936)) (node (lf 100617059377319) (lf 778319) (lf 783718697629237288) (lf 114356189265988)) (node (lf 7583703057) (lf 16980598971) (lf 12482838586) (lf 7583703057))))))
set_option maxRecDepth 524288 in
private def p12360 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x116c0224439885a10e41fa828b0a451ffe02c806e8ffb01a40d7437d87620df23fdc03305551fe61c7834085df0bbc05a47f7878a0ed22e9c2370ba5175e13385d68feb003c074417d85720e74015817c8fe7031407447f187b60f8a3f7c3f10bd51fb622883d08fd7043c20083508fd3022c04680108fcf1c94159871a842f018410b40cd81ee0ce2064c0cd01920562262c0070016014a23fc3b30b650a26144810502b10fee1b58394849f041412e40ff833609941fd80ff098a093c23f84848fcb058c26247b3820a1eca3eec3bf0fb9103e1fb840e8fc7077c0d2879e8fc3081c04941018202038409d47df812607923eec09703c91a162518685097d1f6e00680e48fb3042c0ac47d7884e10a43ea47d1830a08aa0f0c17f03c2077c21a87d08fab05fc3e9c1e50fa3055c11547cf834212fe04b84be8f9b117c24c47cb88ae124201fc03f02f2065a3cdc79101d1136e0a980b4896b00ec19a82aa840b058c10244ab818603a208ec291023a11b424444a9889e136a081c10102061b920eac07908ed027e08081030021010e1d28043013d03d608080e1027902761dd8089095212ac04380f5096a07543cd809c876f0edc3e4c45f09791e8e062832701d11e6e0de83cc80e30064038438d82c611241c64673888614e6148840f09661212273c17f0456055c07644e5835a077a230c08708c113863cf822a86ab10041aa44df8062061226dc16706e60e52240c48109c90d4e087840106a513560ad84ca899f131424484ad0719132e2238290898f023c0f144c588920a4225dc08f098908162248291097608121e7c4b5079d0b46031808485430ee415082d08917122c2654051895e0142262c3bd03c512fe1df81e288cf07343d7409f813e119c1e7434d87ee0d32257c02d005e0562233c467099512960108176891b0ef40f0446b819e083220ec0230839077614681dc871706fc339437b802a14e2151c01b08d5053e0a787a281bf006c06f419f82da067a0cec16d03390a560b0879a840b0dec1c5417d852a0a8a0b5c16b02f905ee0b5817a82df05bc102448b891a122a233c48d08cd11b6257846c893f12bc24f4481895e1292232c4af08c9117e240845e88bb120422e447b890211ea25ac4c7098912ce27084de88ff138423f447d89ce11f2258c4bf099d127626a849c86fb136c1be44a189b612821cdc4b507350dfe259839a86fb12c41cd434d86fa0d32168c37f05a10b0e14b82c285ff0a6417f438982c60e223dac1950f69039e1c180e68f6f06543db47b385121eca3d3c2930f4d1f1e01982a881db0a34076479d86da1e720f0c28d03c10b561c382d4844f0a2c113422b851608aa116c28b0459097e144825e84b30a2412c4339870a0ce2114c28b04510d561c1835486a30e0c1a8434f87060d3a1a9c38306a50e561c083948f530a2c3d4404d811e01323e2c3bd07a11f0e1f1829d092e13423e0c32b00ad077621f81dd02b1025601e82ac812702540498010853b0a4c14e438986f611241c447bf8d521c2c089868086c709cc1b184d88f730a3404780ec89b3058c3dc438d86f60e3226bc4d909ad1ef6213842f08290376149801b01ba0b5c14e47bb819e0c2a3dcc37b08920e2425d829084b70a2412d47b7804200c4026430d818a0c323dac031030d080e0b782028f670ffc12d41d78112075a12ec28904b91ec614483ff04b91a1603481ac8cef0dcc17d467582ca01ec05941e5851a07922e8c5d10ce619d40db86908ce71e3c0d986768ba319cc33c81bb0d0906d60df81b48a730afc14e452f84520622291c5390a4608dc12485d08a4714e429782390a45129e01380e4853f006414f4497894e125a234c4a708d11ebe012817688d70a4c08a87a701be0b5e24c848108d5046e06d811a83df0e04176809105ad07561dd81ef01120752260c4df09c2130223cc2750521107603d8077083a00d4008429b85260a6a05bc4db08f102c605b814d01611eb6067830e88b7116c24847ab806e025c15646db82da05bc36d4477870a03c4008810102b1021e27384768107020c003808689470e1c04b84a289bb018c16644bb891212b625784ac842f008c3c880108287033c1054141828205240a140df842e0c8c05c80de88b7137422d43d5877a0f52249c49309aa12ea3d4c3ed01ee08a23d3c01b06460a7a3d2c31b0176037a3d1c14d0296079421a822a81db0ef40f240e787fa0d4202bc0ed0012039a02ac057000a01521ebc79101c90f4e1e9842907ad1e861d783b68f23030405f8158896f11e426d84cc89470efc16b41e3851a078a16cc387077e0b6220ec11f025201dc0ac80bf0945106e20d84250839128e03f8011023e04a43c84473870e0b5a237c4db08e5116622c84a287570eac22bc457096d0f861d5839907c1118e26e846e83bf0a340ef40f5898e118a078c0f101ea00423cfc0f301de00423cec3fd020e0d423cdc08903d6027a3ccc03d030d1e5e061820a8dcb012402580108a730904117823f0a7106d60e181b50dc91dbe0a58151027d1d461f883e08e8f1d1c10d820f0ea11d1e3a382130edd0f260a68153027d0f1e2168425020a096a1e1c3c9078e0f0c38643c98e1e0f243ba47958f2a184c281c60905d6140a309c2e505be184a3cac61f0a120b9c3054793806a1e4601c81588f1f07140e081bb0ce5) (ReplayFast.packedGroup 6 0xf3624583cc85471aac37d82a30e79165628982490b290c6618c86310c6a0c5c31c43198c2a0c8c18c866a8c2b198418d865a8c1b002440442bd857a191439982bf0e290af615e82bb0582190215ec649057a1c6a1dbc3b70c92190c1588640876f1f9c15c82bf0e2506f61b7839480df01bc329864d05761942037c06f05820afc3ac406f8eba0af43b54059876206f402c83b700dd170e30685c30e360abc392460d8e2a1c8415887328c0b1b540de870e89ab06e43c786d8879f111c1e784d48c030bf43c4430981920c222fec6c3062e1aea2fbc339068917ce1708604879b111c1e645c3856a0aec38944cf85661a62224c1630892133a0cdc6010336170a181c34706060d122e3c0c309f901fe03f84fc86d30da420a45b7827e0cac09c45b382d2024417680b28b3715dc134856a8b331db41e2876a8a3b059403d80ae8297052c28e45978bd608fc2a6456d84c609bc138856c8a37052c28d45858c1607b42e041af839e096c0d7458181220bca2bec05f00ba056201bc037055113ce02f84f280cf019c0ac44db8292136a28bc14b0a2d13fe0f381f309fd15e61ad85e48acf0ecc2f6455d85ba18520dac1b50ba1154e11f85ea84cf154c2ad82670b39154e13782630ab9146e0ab80b48a2f055c05944fd8046039227dc1ed0b3113e62fb85b289e7049404240eb81860cac07543f980ca06aa126c3f9049903be24d81e709e603bc1de851e89e7126c07781e7077a08fc2dd44ed83e2079c2c0449b8b4208fc28c447f83ce13ea1c3c0f7045905f61c3817d0acd0e1e06a80d70be505f606c8578808b00ac0be849b008908ce0b28386841713f410582328877145c0f6851a84bb1e4407c42438122017c0318387096a0b52119c25d09f1089e07b822a83bf19b43c182b30f0d07762cb81f50b2503ce27984ed0afa07e427c4095812a1eac0ef40ef846607742db80ef01e5053e29e82490c1903be2148435004206541fa85230b8e139421a814f045610ec0778226847704dc1434233894a07762db81dd0466065c214843507ea11fc2e34233846613cc2cd81690cd21612119c0b109e61f840cb4231846217ac2e7823b0a5908c61188243046614da118c5fd0462154a0eec5b701e61e7421a842907ea00940cb81dd0b8f07d437881e70482171a3f0c74b056e00f415483bf09fb07d427e479d88ce03ca3c2c1e70b891d2e0fa874a89e707d4279477f8766183a2c2c1f50b091df60fa81f10b211dee087825e8b0b07c40f385848ef300f40c244e582a613940ef443b8876055c3f1443b887a10ec21a81590fc208b23a5c1f30a091bc60f385be89fb07cc0f384fc89e707cc0f884f28cd30efc17940ef81de08322dcc0070cd11396129806709c916de2fb843508520fd42d9459b8b3614760ab80ae89eb0ae415f877c88ff05fc29141dd886210a40bf81db03ba105409b828108fe021217cc3bf05f111fe007805f086d07760ed8431087610a421a8283050e041409681dd0dc2097a105c1ed03fe13d2079c0f3085210d41fa81f50a3903ce0798429086210d420b83f508fe082c2db447f885210d41fa847f0b7209042d2447f88fe17de12085a08b3710f42da80af070e023c1e044878032121c14944ed83fe07ec27645978b6207ec2bd40f381e60a3c3ba40f381e610d421483f5078a147628e8241047e154a28ec5eb049214b212ec1eb0b35082e12085a281e714742148431082e17dc079418f8de2086c3f740f3886a10a41fa84310eee0fc40c7859702ea17ac109821d0e961ad40618385041603cc008810d04ba06940fa81e70b8d165e0fa85968a3b10a421a83f5051e1ddc1f885eb047e1472376c061010119a6005804e8b6b05240a980ae84d719a42da826b0b4d1b86063820a8cd31694134859c8ccb059409c466385621a322fbc1f504ea09b42fb43a987520a6a150c165015d02e605c881683ef07dc0e081b30dd907de3b681b70dc102760fb809c833b0b7c1504183837a0672079c0f303050fee139881c853f059c1fd429385260a7a1bdc29306f50e0e1c1879c8cbb05240a980b28cb30a0c143810504bd067602c83b1033914e627281a681d7009c09a80ea87131e44075435986b20e22074c01f01d106860d085388caf018402e81e28a0f00dc0ac42e78a0e0b9c17285088a0f141c174861e8307060c11542b78cae196433282b9056d196632b86630cb20ad432e46578cae199433482b68caf198c32b46698cca0b043bc42b7856e1dfa332c2bd057e0acc3c242b785820adc3bd46638cca19a415886628ccb0aec1578664870f0e1c0488158904301a41b682cc903f0ecc22083cc903b07d426a481b80c206b240cc429086210523ecc3830fb1205e1ed8202902b08743f743e386360f8a409c0210061202e03081aa8937117424d437d826a015a0b6c16d06f910de105825e8857003c075405381860392018c03100a50e16061820c870310ac1c08385086e0fd41a247cd86b6153a243c7cd10150f3e1e784869023030c25345398802043c12e43f788860fdc29c47cb807a0aaa1d4c7cb0751203e3f58351020e0a12406c38f05e5202e02d806e865f0cbc1a040cd87da0332404c00f0109201e0078080823b056c08e416f800605ba03fc009001e01fa402c38f0165200e18b83e290030fc41f140ff83ce03fa22dc015053a)) (q (ReplayFast.packedGroup 6 0x17842e385f085a307040d880ef098e206c084808f0cae0a3401281df054a03c40ac80ab02ca0b4423945f1836203bc263881b047205fc2f083ff082e1776225823089eb1d9c0e1868c887b1d7c0e1868a80d71b943f4806a885b10b421e83d0856b17742ed85f7057e17c2157c2b5055e1dac158876083bf077c27a865f0562199a235c46b0d1d17e62fb81c30d1e0afc34545f78eea0afc3af4537860617da118c1f50461127629b849d0ead11ce239803d056d17c60db86e28bdf1b8c0db87748bbb19540db863a8bb71b7c0db875e8a1319540e1862483e707cc28445d78af61fb22e7c3eb07e9171e22680ef07a117160fa830488ff07cc23f41dd836207c40ee45b7836217140e1868f0b6e18922e2c6550eea16de0c881dc851310e40ac879f0311061e225841680730094047843901de195c2638085035a061c01c828888b307c422c4187830e027c3cf81588b1707d42a544b5896a05622b8c42f084a0fd2097c27504e615c2092c12f024a0562284c1f50a1113ee019803d08c513c60f8858a893b1d9415f864e87970f2c278446b8cc61a2a22cc1f309dd0eb61d68490887707d4308440b83ea1e121d7c335054d079e0f385c08737030c008437f880a102c388434b869608fc21d434b89f6168a170c0c701f10b76170834b05be0b721a5c2e10be20b942f7429788d60d4c3d64003875e0a5c1a583d906fe0e6c24e845900050b862ef85db05c21772240c0b30cba03443f4440f821a042400843ad88ae0eb21c6c2e507190d360b2828885af103c240834c806b00e401a815881bf0c8c06f82d7053916b600f83d68b37166c2d686c5063a1ae22d6c313062a1afa2cdc5fd0d9116662d4877f0c150e060ac809f07ad00ee1c0803a87170e041c5425d870209722bec3810f3501961c080648af30e042e2430987020c222bbc3810af906261c0818880a30e040284575870218aa1c4c38107110a261c08288842f0e0410b40c987020322257c381095d10761c0841c87af0e041eb44b787021e4221fc381087d05661c0815887b70e0408f83d681730f6c11080b9096e171a0b6c3d902d915ce00287da8a2300140c24507865603a217fc23d047e1442161c01f01c9000e161800305fd0d861b085e687cb17ec11785e686c308fc2a4435d8f9a151a1adc35b0c42186c1b0857486b70d742bb835b0ae50d761ae83650c3905be28385ec816f0f6c20383b107ca133423780b702dd141e2bc85e6831b0634156403b8076141a2cbc1f50799164e04f813a8b1713b40f9808f09dd15ee21a842907e9110e221857a80cf09dc033413d85da04f2275c16309d5137e0ca84de808b0ae40224095897e0252125c6f904961b5a2bfc5ad050111e62218478834f05840d3457b84d20a42177c09105dd15b6138857686370c6c3df45378a6e193415c875c8a6f0acc1588652865f0c44197452d82ca16da28ac4510f89134e30f8340817b084c05e4461852a11840eb447b87d608aa1bbc16500f61452124c2b10d4507f60478248808707f402141a78772069a087c10f06ed02f61ed80bd08f6134c40144c1820a096223ac4c108e914361fa8279885e105a08dc27902351356088837685b3025c16c42f588aa0bd2260c2770b3511d62cd856d0bad118e3ee82a88857112c1fa43e987d21fea16ec2dd0be90fb62c581ed0afd0f2e0f9857a874f05f428680db0a590e2e04f816502b202cc039879e860b0c1411b838a873f05a4059438b845e14b21c3c3c30b310c162e7823f0a6d0b8e32b8084848701dc215419f8392202a0b7c24b02de067a11cc08f03c9074e26083ca83a309842e8838b09a906361f6838682f706341e2839f0486074c23a846308ae05ec11c83a6830707440c1429385a600f2124c17f03c9090e0e9818283df0c7414941a783fe0b8c1e6410b82160c141a7413d82d2018c0f7843d048504760b2813c80cf110c07e8361023901960d3806500cd080e2cb82410492149a05ec0bd04050ad63ae8759056a1d5a2c6c5f9045e176212ec25d02b1160e2c1858d0b2509ae135827504ca180a30bc3b30c2d190e1f582288c83027c09c45c58f2203a2275c15f02c213aa18dc5c50cde045c33c40bb81760c6c17fc3d905fd18e620684210795041e083816706d604f21aac16500f604fa087c10f06a9154e12485528c33186412485428c6b024433a442b800e10aa2e3c21d10010ca609985c6861b0ca418643dd8042013a101c3dd04050b0e1d782c28c570a2c1f5843e88f307cc23c462980d20b3201ec03d0551187e1f483f48013002440341898f2606222d6c3ff04bd11e60b08478877f112c20a42a58f9607941df82a48b5705841e6429182c20a4227bc74b09ee07fc2d5459f8bc2167c13885ac8bc309b413a85e0863f0c7c38c874106461aa230ac375083515661e187068aaf155c0f685588b8b045408c86a08b2b1cf439182b10e3103fe0b180fe837b113c0de422787da089a26cc27d0f65010e174804289531364304401d803a02a425480848b0707ec0f68582848f165412385c48c2705a41ca45c5848a15322aec5c50c2615722e2c6130c3d16360f485c4864305a440242af855e0aec3b2431f863e1abc18e86a2863f0c8418f871e8a2b023c057450f8a2a07b428744cb8a2608dc2c643cd879a132a2f9c629056218aa245c5f30c15) (q (ReplayFast.packedGroup 6 0x43c14242e78ec61dc4158875a827315e409c405380a611d2152c7ab054906362b9838503190b66191871483f70eec2de41f98e2e1c7c18a8718818303040fc81fb0a09095e25f862905b1030627781ff0b21014e01184fd00a6030412c422d804e12aa05fc811094e02fc116424585ce140c3054007800e1fd2106c15904ae0832097c245025d0b8617083b483230afc0c842e38e221c3c202870a85c3124c14d419b8892066a03ec3ff050101de03e807709c10aee2a583b30a9d09be04783f8841b031c106426384c609c430142458c1e09dc2b740db8656184a06cc0db01b2142a098c1310aca09dc2f6413184de15b2093c131024e056200cc0d5003107a638387370df21b5c05b87348197143c0fd81e90a41031e06380ca803300641f6423d847a0912018c249048e0fac0108030848b091429342a385461d0a00cc1fb0575005e00b801b003219ba168c0d50d510a362ae828c857707a42df42b98bd2140417585e6856b112c20c4215842a07ec2ab4031898a00c427042b38e221a841918700851b122c30440178cf6005c35142158aae07a42b14095812a1de205cc21d017102de10a80b684cf159c2d042658386099a0eec26d03b9072e0e5881a81bf006c06f425d801a207a12dc00d0fed0956006836281a30724068425383fe16aa0f5c1eb08c10946006849a8493132c0fac24503e907de0fb82ff048a149211ac79f045108c611f858883ef0bfc2c341f383e60eda065c0cb02b107d611a8532821b003c086843683e70a3c24e40d781ae178a0f8c0ad014a05620efc1df0b49079e039807900210796143834d0505077e13b855a83bb09c4137856083ab11242d741d18afe0a1a0e1c26504e615aa0e0c517090106de32382b90e4505de2888176836b0a1c387403b80760ebc0ac412f8c12183c2b78365025d06ce0e8800d0c0a17420d6c6830cf60ac433e418f84e61592097c2050c1103fe35582490d49029e30385c10c1203fc2ff4039814e028425b86e4801b003401c81b1094900e601c847f031e0034097819507a60bc41a282270a45063e2eb812e81ef01cc0ea406f88021dea028c44d07a100de005806e801b00e423f812f0072063c0b282ef001a0a84028803703590146006803901ee01440f340f7825e063c0b282ef007a065a006c12f085a0f4c0c78165007200340d8807300f2048c07b87af0f3e06240cb41ad80a213b20c7c12f001a06c42e3828682fb05f41d3855082eb059409d412f8072102a07cc41101f103de05580a302b100e60d681750072123425d87b680a3063c09785f3057e133a01cc1ad02ea1f1421383bd007201443e98039035a01540ec8039035a05d41e987c508a201442268455051a00340d880ad068a03dc0da815880a30ef4146800d03621ed401084e503ca1ee40a68050835b00e40d681b1036506d61298282836707c41e541ad835a05d43e2844d001a06c404782a1050d06b601c8467001906963cc8462831f070c0ef4181889615d20bac03903b904be34986950572189a079c4d3068d00e601c85150072063c3e240ef804a020201cc03903c21712068c0250dd900e60f9800d0362023c079803901a209f440d82a081a305d40d8800d0502069401c808f01e603bc11c817f0302004409780af02d200340d8828104a6052c12881b301a209540da8325035906d600681b10502094c0a582510366034418183410896187a0d9c00d03620a0412a87c1035b177420a412f836203bc17140398362023c01c80f3832a06ca01cc08f001a06c414381650506069414682a1004a03bc09b8133007208e40c0801101920cb43e5858b01e6166c07d83188213032418540f9882610fa079c43b03be185c0fa862281db03b435e863705661b02076c0ed057e0ac431940ed8c620ae435b406f801e03e2026c1590686097407c80c9065900e614681ad01e2094c0ac400d801a06c4084806f036a00e426281aa8073003408484ed00de06da006c1b10212013401c87dd001a03cc07684f1006e1272079c1b1021200e4006804d0b6e01be0d881090f5d00e60268109102600e428485f903e2163a01cc1b10212204c03783bd07a6009432b8039010101be02681b102121df4079806f0b6e00e60558038809b04bc3ee81c107a61f143dc82f4801b008407787df03ca003402641c1825e06c408480f3011e06ce07781e4825f04240d884a503821f1422681b3021206c422c812f011e0a840b28038838304243be8813036706c408487af036506460c883a8821304240dfc5d704050426084840a836f06cc2fc8508836707040df86970c5a0afc34e410982121f14228818f8fae148a084c28f021206c421e818f032a1f7407787c7047213d427b82b108d6070c3ba418f832e05fc2e24109836203bc084880b03ee08c40c785ef09fe0fc43bb81b70dcd063e0d981c1031e1bba118c7ed041507de0d881091016079c11885ef0bb60ad415d80a903ed08c60d981c10dde1ba415d82bf03ee02a431e4109836203bc0128657010206c40778657051a009411c84c7011e06540bf81811036004408482d104b608c41e983d10c1a02ac23b83c705c2056212dc06f093a02ac25a4231836203bc263881b0212023c146823108e602ac0ac80c70ae2096a239c3870bbe08fc29f42d1804a06c4077865704720604008819505a2) (ReplayFast.packedGroup 6 0x8a20bbc2670bd1055e0fa818b0062091c0bb851d06ee055c046818508f505de0c587af0316091c0fa803102960a8423d808f02ed06062128658815f02bc29a822f0a5104e60b28103015204e2078c0f10ff102be11f81bc8047060400f8023015d06f611b85ca837710e411941b988720e2209cc4390271049621c8124818f10e406341278872049a07bc43901ed068e21c81f0807710e401d40f9887203e2026c4390099067e21c8380831310e42d64181887215f2032c43900c905fe21c830882e310e42bb416f88721f62064c4390191056621c84ae829b10e423b413388720f5a084c43902b1038621c8108819f0c6c0d9855e81030944040821f07a608bc040c203010214cc10183a9010308c404083eb09ce033c0f0817f02e208e206cc533045e149a06bc3a701c1033e175823f05e103361c782e6818b0444062854301b2149a062c0d501ad02060df808103da17a411f854a810316ec11f851e80ef1ac435a86b30d42020403b862e8103020412886a080a710e40e68053004a1fa4047814d02a606e40c480cd011e0c62029c0cf00a5030639781bb05fe1cda029c133018200943f480c3011e028c0a981bf033e096402981b90b3a068c2d1824b03020f0a029c0250fd2030c0a9808f01820244051808b037e01ec02b8053067e036c21382350a45014e18880c3033e031416e832b08360b2c02940c18182023c01287e90186023405080910146055c0678747034601ec02b81bd032e023c0b741bd887214bc0df842701b60a320d1c439029a033c01287e9018602340508091011e054c0dc81890f520ab40f9834e819f023c0cf80250fd2030c0a981cd0345030601287e90186033c06081b8819f023c01287e9018602840518157029a054c06740c1839a004e00980c0819f10e415e80cf031104ce04781530362003401287e90392076c106819f019a04cc19481d0819b02840518217057a055c06680cf8c86053a066c0cf040e089406681bd06060a0a0dec0a302ae0d0c29b832d037a08ea10bc0910079084e3998737102a1a9a107c733073a1c82106c439029a054c0c441db801a028405181db0e0e18fc38683c30582064c3808711002a0a6c1f883ac83b706c40e4800d030310e401287e90142024404780a302ae05340a981bf057a0f040c4814f0c8615c40c0820704d507260d881b98142065c3d7419b877a0be20b7c1bf0b0505b619180b88233022c3728030822f084c3f840dd81f60372070c07b01c205d2089c1130d6a19c408c86c6822705b408b81130d3505b634881150ee500e621c8038800b10e4002414988660832094c439042d04162278104823f00340cd40f782ca03da06ec21d01b904161fe836881c3040c2da40b780c2007204ac2d3074d02060b9803080ff0654018405d84c60bba029c16f016d00d6171834d0695001e068805300fe02543d78197006a0e1401182030bae15ec040807f0266014c003865706220cfc10582fb048a06ea01ac439023e04a401a813300461304082824f0736088c02e820c81831bcc1098710817f0ba42ec4095887200141ee405382e60924029824680ef00540a44053839a0fac21580950656014c03b80be812b008c25582430469014e1888031037e07240e680e1094e014c062833b012a1274060863f0e1a1c3c38886d50e021c0c384837b073a05b42474013841e086c00941a3826607420b8c1a303b610d40b884e0832308142f34105820a1e5c12c4183881e1ec20bdc3d907c5026e3d3821d03721252009c191051e06c40e681c70eaa1a2437f86dd076205ec325801301361ffc22f84bd04b61d4a0bdc191051e1d540e386dd0762073434486ff0ea605ec12d86d30972137c2378182851f094437f41918e9a0a3c37f4149857e0f140068191072e0b82002c573005a00140a48129095d01c601387a280b7016c3d087c900e10f6e13f83db0a46112c28643db84fe18541ed407780ee1dbc11543db86e60d1c181c44b0b9d0146179805084f30dcc1a341f9884e09e20aac1f9060605521e9c3a90a4d0f4619f820286e70dcc3de844f07ea080a1e5c5e3047e150a14cc5b5020600c2104c1430fd608220b6c29902d90f1e0d581d0876b00c405843af806202d2118c23d0462144a1d4c237047e17221d3c1bf1019058e2ec823f0a79057e0b1815f0a5506f60b481bc87170dbc20d438782d2024417680b486ff179c17285e8857706fc15d4365837e0a321b1c38f063d0d3e0df8584863306fc18c40df8b32037a1a6c40906fe1d121a5c73f080e1d0218cc00d06950bce2148431082d0a961c385588443166438740bd844202f20efc1bf05e501f620a807d083507761528256814f029c2d4418f83ba063c0ef41e9837e02c42c080ae81bf1c743a286fd01be1ab20ddc7350e0e1b5c0dd81e8816f1da43c6878b0e9e02dc375431382fe1f72185c2750ce50b2e165834e86070c74189873a85ff0c5c38a42f18a9607fc27440e181c20bc20aac739062e1d020a4c155029102de0dd80b680d7012c035428b85160e2a001c315000505260a483da832300540c841b989620f9a09fc00d0e0e19fc0dc86d6813f027c09f401181c6038400842f582ce1902125c24b0e0d0bc621c841c85df17b413485d484330bbc35782190e210bbe10d821d0d410bae2f481ff0a010b5615582d4821f)))) (q (q (ReplayFast.packedGroup 6 0xf3200ec0310206000c006804b047e08bc00e82db03be068c299879f06c208141ab835d058a0d4a00ec00305760034018804900961cd41b2853d01220a2c00e83e4807700340df803a806f004c24d800d037e00dc143803b8e1e0aec11f8176806f00dc22580130936003401880090092187c02282ab06ae170c2544037893600c400480490096077c054803b0502103c0d1844b0062065430f83030fba1b8401b83c6807706cc04783ff030d004e24d826d04e60144130849b001a00c400481bf000605dc2cf837f00261cd200ec1bf05ca0c12009c103014a02a42968138801300741378009073e00ec01880490096004a004c0310076040c00481690092012c05480a101ee0a2c02d823b072a114c026405b807602a401880a1009205a400e806101ee04a400481070356077427d805b0072167a02dc1bf054a0abc305403b80120a1c0c78031009605a400e805b00ee00ec028405b84de04ca01dc009050e063c0df803b01aa153c02c854a807706fc0bb870f001a168200ec009006205a4024804b003a00ec0c782870366157c02d815102a6067c03b851901aa168202dc03b003a0024143818f00e600c402d8119058601ac1cf805d04a2033a02ec357037a033202dc05d0076007400482870366157c0c78169037e016c052818900ee044c04f821102ed016e0df805a80bb0074004803b050e06cc0c781bf00ba029402d405d803a0c8201dc01d00620124025803b014a004e1e88013071e024a01dc031020600740048049009606fc1cf808b00760bd40d9839b04b2017402dc2a50b6100ee0b4801d073e046401d808b0062040c08885b300120124025828300b60df41b5808100be081c15485c30b19017e04081690062002402581bf03820c1c19885c301bd016e0b4839502ea10941cd865880770dc4080401d801200c40b480490152028400e803b06e2079c1ca805b018e060201dc0a9014200240b480310096063c143808500be04f4039803b055d01ce1288072803b028405480090062012400980a708a602b4143801c815b028407b8342814f028400980a9001200c40b48049009606fc309823b09e600740f380f7018e096413582ab055e0944110401d837e063c03b82a502f900260188003089e02b414083ff016601f41b78009003a04340ca822706060d0a004c44f000600c402580b300fa0dbc05384030132014404080c5001102ce001844f016e01f41378320815b113c056803103f2105c179842b07fe06a40fe8522815b00c40258003089e029c0248183071607e421584f9001a070c1598618814f05a402b8133014a036a04fc0a5015202b40638749022a1a1a04ec12102560422049c1650b2501e60a0805080e706fc110406581020eda02dc16501ea079c0a080e3013d0166201851907660144040827b03690146285823f0ac900ae1d9830a804b110426184e30c71008e3dd82270285005e39981930c89004e02b81650045002600b86ad0d3e0164337400387b609440018065004a04d41ba822d0025000e0328025026a0dd4004800306e600ac02882b9045a13640d482fb018100ae032802506da0c32012c02b00ca000c004802504160dcc33b824500e500ae032802b04c2000c004802504160d5c1b982b9032100ae0328375004a000c1b980090416086415c836d09d617a42f285e30b42179c2dd8501088a02741ac40258bae01941ba82788013002440c8025001208c43de87d4804b148c022800980f2002422683d4801301e405384a307b600ac0018373080604443ca800901021cac38387150e6a19fc0e2805a8013009400480d101260bcc0f140a786da208425f82c680f300ac00180510ced00ae001837300f2066c07c841108260db41b981df097e1f7412b81dd066e00aa03cc413026a09f413f826106ae000c1b983d50d0a1e54040819100e71cdc10e86a68057076409384148007029c001802b014601cc03c80a902ca106c40c827d0246072c23384c70512065a053c00300560dd403c8073014603c4092402b82ca0dcc0f4802b00ca04d41ba80030062029409c408f835206543ee4065840601162b883be805700ac14c817480570dd40b2837303d200c402580490c82104c079400382ca0dcc001865d016202cc0ac8091011e00ac09d866506da09fc13e82a90102170c053402b82ca000c059808b011e0ed4058804b0cba056428b81c907361364015813507b60194040813f0496169a015c165000602cc04583b50162012c32e815907361364047851703920dcc1e4826104fe019404086d7023e0752001c003011a039c1548003014207241b9807b056e094439987210e2a19140ab80150056026422d832f0089000e001807302ca0ebc05a807b0dca031c26c804900f20a2c3da8538807302042e1400382ca0ebc05a804900e601e40a6810300720dcc001811d06ea0d02001c165075e02d403981c900f6039c37280c70db603241c182c9009201e40a682a706e6098409b81d1001a1cd410787310e561cbc001873683a309440ea40e782ca039a0e4c16506e607240e880e781220ebc05a81db024604dc024809100e601e40b286e5029a032416a80e709b9076e024809100e601e40b280390206053408e82d506da13720e8c37306c90726059809106c906f616987c6830b0a743e1849107320eaa0a4c42f0292) (ReplayFast.packedGroup 6 0x6600882b101020024010804f005e00cc016871f07e217ac40a821b01fe00dc3804011801200842dc807f0022053a00bc009010206fc00240158012008402780330072053c0048021009e00cc01c85b900fe0046009858c801f0c7c01581ad05460ac436686a50e5202e437b4005848a0052001c1cd0006020c00181cd000e02040968137063e0014007806100c605c41e5832d06660a5c187806f003900160e680ef000706fc0018009000a004405884db0a36014c0848169008a0c12008c0110606080a008c009000602c40e680530012000c28d81e4801702040048003057900160028003807e000c005803f048d002e1f582488007002401d804900160024001809500ca00d400b82db0045000e005803b002e000c0d88035013200440058017006a0de2008c311064a0204098810f0e0219e42438704801700ec00b8003036200d404c800b0102004400c802700ae0394188810b06b61cb438c84870d010066028801702620034040803505b6007c1a980248023000c00485b502ca147409d8011008e05541e5400b800600ec00485b50296005c01a800b02ca14740dd813b06aa022c00882cf008e203c2b883468017002401d85b50296005c001803f0032073c14282470af615c4263825f1022002c166820904561de401e400b80161f440864019807e002401d814b006a18a400c8345068e0c0419687eb067215cc3fe8293034a0b4c0c640198ae2000c0e38629007e002400b8019034211d42bd8239052612740fb40198c52002401d85b506a2000c0e38069007e052c0d781430456204400b8779006200641a7403f82e6000a01ec1f7003300240768019076d007e00b8003001200f400f402586b60b44012401f850a007a01dc003039a00ec00180a300f602ac01f800900ee020400680fb0c7d00ee001807b0262005e1018303002d000e040804b006a0b6c0018203089601f41ab803b040a0c0c1f2403b84c200ec0c3404b8102003411f85ed006a0d8424d827505b61122024c165006a07a201ec1650a3a01ec0a9813a806b0bb4004823102c6065c01e80648063086418d80350ad1002601881730011011e01387f2808b163417283e4807f009c099403b84ca0ffc0c7401182ca054c045808d002204ea00cc1bf0196006410a4037813a15ca015c71b0d461c7c36580b90de90096040819080470204097400d804602040068549008a1122011c00d0a9206fc01b854a801b14f40df854b001a153c2208081004a13a411880230a3e149c138803b0521008e11881bf004a02042a584e905d2000417b8023001a153c18987cf097e14cc29d819904d2110c241847d049a08042934025804600342a7808102d2009404882ed0b660e1c31a83af00da01d402880670dca170c2a3816f066a1fea012c3d10a8600342a781bf0a9602042a083b905be0004015805106ce09dc01283cf0a2600fc1c78197007a06da01fc169009602940dc836280570f442a180230a8200ac04081bf0a960b7c00080d7004e1fcc1d38154805706fc2a583b9001a153c289803f004b0e9404082df079e055c0284023801a153c0df854b0a320ecc1e885430882020402c8275004615341ef83a3004a135c1f9841f0846074c206402382ce00342a7851904ea06fc2a583b307a2150c220808108a6008c16d8395053e0d5c19e85470a8a0bf41fb814505ad008e28c83d1005613a402380230a81011e2298167001a153c0df854b0a320ecc2a1809105da0cf414f85450a8e05fc3004023801a153c13a81bf0a960ecc1dc825d0b2e13240a3849f033a008a015c167001a153c28c8275037e152c1d983d10a861104040816108f2069c12984850a8210841dd84b30056103428f831d062a025c19e80e10f010116006854f007f09c4293400d808a0f4401f85190a8600342a1837300a2011c1af8048808f0dcc028804701fa01260828546808f00fc28c81bf0a960dcc02883fb091211b40ad85430236149a006c54904aa0032022c03f0a32149c13681bf0a9602042a487e5091212b41c6853c807f05cc118403b85d2120c043848908ca0eec0eb803f052900de172853c80470cf42a2401f81020c6c03c401d8506000c140401b8aa615541208530802f0ea406c401585f60002009c3eb09c100360018050800b0204000c0010d4e003416c8736800301c439b872f000a1c5418b8000801b0014000c0010e65001600280130d4d00163998737000a0c9c397871507e201fc36780bd0019001639b873307e21c5403f86cf003e00143f986f9017a1cba006c0050df10006322871500021a9c00b873706f6124422b849509620afc00a800c80031c54322837b0932117415f8015002e03ec023800101ba1cda006c3f1030a0f8408b821b001a1be438380eb0e61001600986a70186001418880e8800b1c5400986a70186008425387a30a0e1cbc39883d9001a1d44268849703de19fc003800503cd004e01880d304261ccc38a801b032a1b3c1f7818b0e6e08740b683230df206142e183e907ea10ac22980130e620074397817b099a1344250846901761e941a484d4803b0c9401140138646026c006c4050e69002610180370006126c009803b0506003401880090092012c0df801d02ee011416d836506fe0244145858c808b149c11b815f006206fc39a81df089217342fa831303f6)) (q (ReplayFast.packedGroup 3 0xcc392807f0da20e843a1802903161c6c007816b08e2125c003400f843e148a003c7a703de1aac0038682800b0084004804f00660204001807f0e8600440df85b9002600742ca871b063a00640024003802202040048021009e00cc2dc807f00061ca40078013003a1654389831d002e006619f80ae801f020400481bf000a0084004804f0066000c040801d0e461ca400a802d005e0e441c987270a46052420284150035000e00880810012008402785b900fe0064009801d0ae20ac40168033005e1c7c2ca80030e020ad410d84090ba614c2001c003006e003c18f8143065a02ba00ec015010200240df838f0009) (q (ReplayFast.packedGroup 2 0x16240048003000216ea001c00300090006002800903fe002c000800d000e0c4c1d4400b817e0012001c00d02ba02241dd84470bb20104174804303d605e40018588800f06fc0034009837e17a2001c003032d00160028500800f0bdc002c00b02c5000e0108009009e005400b8003010201541c7873d000a) (ReplayFast.packedGroup 0 0x6823f047a)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok12360 : (runProg 6 (evenMask 217) (s12360,get4 s12360 0) p12360).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H4_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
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
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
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
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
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
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2529 := (m.upC 48 1 [49, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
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
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [23, 24, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  intro h28 h32 h38 h76 h82 h88 h90 h96 h100 h102 h108 h114
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u92 := (R u28 Z1394 28)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u115 := (R u114 (R u113 Z2525 113) 114)
  have u117 := (R u114 (R u113 Z2526 113) 114)
  have u121 := (R u114 (R u113 Z2527 113) 114)
  have u97 := (R u114 (R u113 Z2528 113) 114)
  have u81 := (R u114 (R u113 Z2529 113) 114)
  have u50 := (R u114 Z2541 114)
  have u116 := (R u114 (R u113 (R u82 Z2571 82) 113) 114)
  have u118 := (R u114 (R u113 (R u82 Z2574 82) 113) 114)
  have u122 := (R u114 (R u113 (R u82 Z2576 82) 113) 114)
  have u98 := (R u114 (R u113 (R u82 Z2577 82) 113) 114)
  have u63 := Z3230
  have u127 := Z3231
  have u31 := (R u63 (R u32 (R u15 Z1563 15) 32) 63)
  have good : Claims4 f s12360 := ⟨⟨⟨⟨⟨(R u1 Z9 1),Z1236,(R u127 Z3166 127),(R (R Z5676 u38 38) u102 102)⟩,⟨(R Z296 u102 102),(R (R Z1547 u90 90) u96 96),Z3613,(R Z6955 u88 88)⟩,⟨(R u79 Z645 79),Z2110,(R (R (R Z4817 u38 38) u90 90) u102 102),(R (R Z7512 u88 88) u98 98)⟩,⟨Z949,(R u127 (R u79 Z2437 79) 127),(R Z5212 u100 100),(R (R Z7757 u98 98) u118 118)⟩⟩,⟨⟨(R u82 (R u65 Z64 65) 82),(R u28 Z1343 28),(R u63 Z3238 63),(R (R Z5813 u38 38) u102 102)⟩,⟨Z380,Z1770,Z3697,(R Z7084 u88 88)⟩,⟨Z703,Z2155,(R Z4963 u76 76),(R Z7532 u88 88)⟩,⟨Z1051,(R u49 Z2610 49),(R (R (R Z5331 u38 38) u90 90) u102 102),Z1051⟩⟩,⟨⟨Z159,(R u32 (R u28 Z1407 28) 32),(R u63 Z3266 63),(R (R Z6796 u88 88) u98 98)⟩,⟨(R u65 Z437 65),Z1837,Z3827,(R Z7142 u116 116)⟩,⟨Z722,(R u108 (R (R Z2290 u76 76) u100 100) 108),(R (R (R Z5021 u38 38) u76 76) u102 102),(R (R Z7563 u88 88) u122 122)⟩,⟨Z1091,(R (R Z2855 u115 115) u117 117),(R (R (R Z5464 u38 38) u100 100) u102 102),Z1091⟩⟩,⟨⟨(R u65 Z226 65),Z1500,Z3392,(R (R Z6847 u98 98) u122 122)⟩,⟨Z492,Z2038,Z3875,Z7437⟩,⟨(R u32 (R u15 Z766 15) 32),Z2358,Z5087,Z7698⟩,⟨(R Z1177 u88 88),(R Z2986 u50 50),(R (R Z5550 u90 90) u100 100),(R Z1177 u88 88)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R (R (R Z1283 u81 81) u90 90) u121 121),Z3196,(R (R (R Z5757 u38 38) u100 100) u102 102)⟩,⟨(R u15 Z308 15),(R u127 (R u79 Z1595 79) 127),Z3618,(R Z6970 u122 122)⟩,⟨(R u79 Z656 79),(R Z2131 u97 97),(R (R Z4873 u38 38) u102 102),(R Z7516 u88 88)⟩,⟨(R (R Z969 u81 81) u115 115),(R Z2477 u44 44),(R (R (R Z5226 u38 38) u90 90) u102 102),(R Z7821 u118 118)⟩⟩,⟨⟨Z88,(R Z1390 u92 92),(R u127 Z3250 127),Z6722⟩,⟨Z392,(R (R (R Z1814 u97 97) u100 100) u115 115),Z3758,(R Z7091 u88 88)⟩,⟨Z708,Z2169,(R (R Z4972 u76 76) u90 90),(R (R Z7538 u88 88) u122 122)⟩,⟨(R (R Z1071 u81 81) u117 117),(R Z2670 u50 50),(R (R (R Z5373 u38 38) u100 100) u102 102),(R (R Z1071 u81 81) u117 117)⟩⟩,⟨⟨Z173,(R u32 (R u28 Z1413 28) 32),(R u63 (R u32 Z3274 32) 63),(R (R Z6803 u88 88) u116 116)⟩,⟨(R u65 Z447 65),(R (R Z1919 u97 97) u102 102),Z3831,(R Z7169 u122 122)⟩,⟨(R u79 Z742 79),Z2295,(R (R (R Z5025 u38 38) u76 76) u102 102),Z7584⟩,⟨(R u82 Z1108 82),Z2878,(R (R (R Z5512 u38 38) u90 90) u102 102),(R u82 Z1108 82)⟩⟩,⟨⟨(R u65 Z239 65),(R u32 Z1504 32),Z3418,(R Z6866 u116 116)⟩,⟨(R (R Z509 u76 76) u90 90),Z2049,(R (R (R Z4742 u38 38) u76 76) u102 102),(R (R Z7451 u98 98) u118 118)⟩,⟨(R u79 Z793 79),Z2377,(R Z5114 u90 90),Z7714⟩,⟨(R u32 Z1187 32),(R u127 Z3050 127),(R (R (R Z5556 u38 38) u90 90) u102 102),(R u32 Z1187 32)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),(R u28 Z1291 28),Z3213,(R Z5771 u100 100)⟩,⟨(R u79 Z335 79),(R u32 (R Z1630 u31 31) 32),Z3633,(R Z6990 u118 118)⟩,⟨Z671,Z2136,(R (R Z4927 u76 76) u100 100),(R (R Z7521 u88 88) u122 122)⟩,⟨Z989,(R u108 Z2497 108),(R Z5274 u100 100),Z989⟩⟩,⟨⟨(R u65 Z117 65),(R u28 Z1397 28),(R u127 Z3254 127),(R Z6738 u98 98)⟩,⟨(R Z402 u88 88),Z1821,Z3765,(R Z7118 u98 98)⟩,⟨Z713,(R u108 Z2217 108),(R (R Z4978 u76 76) u90 90),(R Z7548 u88 88)⟩,⟨Z1076,(R u49 Z2707 49),(R (R Z5387 u38 38) u102 102),Z1076⟩⟩,⟨⟨(R Z190 u100 100),Z1478,(R u127 Z3295 127),Z6832⟩,⟨Z455,Z2002,Z3848,(R (R Z7317 u88 88) u116 116)⟩,⟨(R u79 Z747 79),Z2344,(R Z5039 u76 76),(R Z7617 u122 122)⟩,⟨Z1129,(R (R (R Z2907 u88 88) u116 116) u118 118),(R Z5519 u90 90),Z1129⟩⟩,⟨⟨(R Z272 u38 38),(R u32 Z1513 32),Z3505,(R Z6899 u118 118)⟩,⟨(R u79 Z551 79),Z2076,(R (R Z4775 u38 38) u102 102),(R (R Z7488 u118 118) u122 122)⟩,⟨(R u82 Z902 82),Z2387,(R Z5156 u100 100),(R Z7727 u116 116)⟩,⟨(R u32 Z1193 32),(R u28 Z3086 28),(R Z5563 u90 90),(R u32 Z1193 32)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u28 Z1300 28),(R Z3226 u122 122),(R (R Z5800 u38 38) u102 102)⟩,⟨Z353,(R u49 (R u1 Z1679 1) 49),Z3641,(R Z7006 u116 116)⟩,⟨Z691,Z2145,(R (R (R Z4943 u38 38) u76 76) u102 102),(R (R Z7527 u88 88) u98 98)⟩,⟨Z1023,(R u49 Z2515 49),(R Z5313 u90 90),Z1023⟩⟩,⟨⟨(R u65 Z128 65),(R u32 (R u28 Z1401 28) 32),(R u127 Z3259 127),(R Z6747 u122 122)⟩,⟨(R u1 Z414 1),Z1828,Z3810,(R Z7131 u98 98)⟩,⟨Z718,Z2241,(R Z4989 u76 76),(R Z7553 u88 88)⟩,⟨Z1084,(R u63 Z2814 63),Z5417,Z1084⟩⟩,⟨⟨(R u1 Z200 1),Z1494,Z3324,(R Z6841 u98 98)⟩,⟨Z475,Z2029,Z3861,(R (R Z7409 u88 88) u118 118)⟩,⟨(R u79 Z757 79),Z2349,Z5070,(R Z7690 u98 98)⟩,⟨Z1167,(R u49 Z2920 49),(R (R (R (R Z5542 u38 38) u90 90) u100 100) u102 102),Z1167⟩⟩,⟨⟨Z284,Z1517,Z3553,(R Z6948 u88 88)⟩,⟨(R Z562 u76 76),(R Z2080 u102 102),Z4796,(R Z7494 u88 88)⟩,⟨Z917,(R Z2400 u102 102),Z5175,(R Z7734 u98 98)⟩,⟨(R u32 Z1199 32),(R u63 Z3128 63),(R (R (R Z5608 u38 38) u100 100) u102 102),(R u32 Z1199 32)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z1259,Z3177,(R (R Z5679 u38 38) u102 102)⟩,⟨(R Z297 u102 102),(R (R Z1548 u90 90) u96 96),Z3614,(R (R Z6956 u88 88) u116 116)⟩,⟨(R u79 Z646 79),Z2113,(R (R (R Z4859 u38 38) u100 100) u102 102),(R Z7513 u88 88)⟩,⟨Z951,(R u127 (R u79 Z2443 79) 127),(R (R Z5213 u38 38) u102 102),(R (R (R Z7766 u98 98) u116 116) u118 118)⟩⟩,⟨⟨(R u65 Z66 65),Z1381,(R u63 Z3241 63),Z5851⟩,⟨Z383,Z1789,Z3703,(R (R Z7085 u88 88) u98 98)⟩,⟨Z705,Z2156,(R (R Z4966 u76 76) u90 90),(R Z7535 u88 88)⟩,⟨Z1052,Z2664,(R Z5337 u90 90),Z1052⟩⟩,⟨⟨Z160,(R u28 Z1410 28),(R u63 (R u32 Z3268 32) 63),(R Z6797 u88 88)⟩,⟨(R u65 Z440 65),(R Z1896 u38 38),Z3828,Z7159⟩,⟨Z723,(R u108 (R (R Z2292 u76 76) u100 100) 108),(R (R (R Z5022 u38 38) u76 76) u102 102),(R (R (R Z7565 u88 88) u116 116) u122 122)⟩,⟨Z1092,Z2871,(R (R Z5477 u38 38) u102 102),Z1092⟩⟩,⟨⟨(R u65 Z227 65),(R u32 Z1501 32),Z3395,Z6849⟩,⟨Z503,Z2040,Z3876,(R Z7441 u116 116)⟩,⟨(R u32 (R u15 Z768 15) 32),Z2361,Z5099,Z7701⟩,⟨(R Z1179 u88 88),(R Z2989 u50 50),(R (R (R Z5552 u38 38) u90 90) u102 102),(R Z1179 u88 88)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R (R (R Z1285 u81 81) u90 90) u121 121),Z3197,(R (R (R Z5758 u38 38) u100 100) u102 102)⟩,⟨(R u79 Z328 79),(R u127 (R u79 Z1598 79) 127),Z3619,(R Z6982 u98 98)⟩,⟨(R u79 Z657 79),(R (R Z2133 u97 97) u121 121),(R (R (R Z4912 u38 38) u76 76) u102 102),(R Z7518 u88 88)⟩,⟨Z970,Z2478,(R Z5232 u90 90),(R Z7828 u118 118)⟩⟩,⟨⟨(R u1 Z92 1),(R Z1392 u92 92),(R u127 Z3251 127),(R Z6728 u116 116)⟩,⟨Z394,(R (R (R Z1815 u97 97) u100 100) u115 115),Z3761,(R (R Z7092 u88 88) u116 116)⟩,⟨Z709,(R u108 Z2175 108),(R (R Z4975 u76 76) u90 90),(R Z7539 u88 88)⟩,⟨(R (R Z1072 u81 81) u117 117),(R Z2671 u50 50),(R Z5379 u100 100),(R (R Z1072 u81 81) u117 117)⟩⟩,⟨⟨Z179,Z1452,(R u127 Z3291 127),(R Z6817 u122 122)⟩,⟨(R u65 Z449 65),(R (R (R Z1920 u97 97) u102 102) u117 117),Z3832,(R (R Z7310 u88 88) u98 98)⟩,⟨(R u79 Z743 79),Z2300,(R (R (R Z5026 u38 38) u76 76) u102 102),(R Z7586 u118 118)⟩,⟨Z1110,Z2881,(R Z5514 u90 90),Z1110⟩⟩,⟨⟨Z244,Z1507,Z3420,(R Z6873 u122 122)⟩,⟨(R Z510 u90 90),Z2050,(R Z4747 u76 76),Z7470⟩,⟨(R u49 (R u1 Z827 1) 49),Z2378,(R (R Z5129 u38 38) u102 102),(R Z7715 u116 116)⟩,⟨(R u32 Z1190 32),(R u127 Z3051 127),(R (R (R Z5557 u38 38) u90 90) u102 102),(R u32 Z1190 32)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u28 Z1292 28),Z3219,(R (R Z5792 u38 38) u102 102)⟩,⟨(R u79 Z340 79),(R u49 (R u1 Z1669 1) 49),Z3635,(R Z6992 u98 98)⟩,⟨Z688,Z2141,(R (R (R Z4928 u38 38) u76 76) u102 102),(R (R Z7522 u88 88) u98 98)⟩,⟨(R u28 Z990 28),(R u108 Z2498 108),(R (R Z5282 u38 38) u102 102),(R u28 Z990 28)⟩⟩,⟨⟨(R u65 Z118 65),(R u28 Z1398 28),(R u127 Z3256 127),Z6739⟩,⟨(R Z403 u88 88),Z1822,Z3769,(R Z7125 u116 116)⟩,⟨Z714,(R u108 Z2219 108),(R (R (R Z4982 u38 38) u76 76) u102 102),(R (R Z7549 u88 88) u116 116)⟩,⟨Z1078,Z2768,(R (R Z5388 u38 38) u102 102),Z1078⟩⟩,⟨⟨(R (R Z191 u76 76) u100 100),Z1481,(R u127 Z3296 127),(R Z6836 u116 116)⟩,⟨Z459,Z2004,Z3849,(R Z7331 u122 122)⟩,⟨(R u79 Z748 79),Z2345,(R Z5054 u76 76),(R (R Z7631 u116 116) u122 122)⟩,⟨Z1130,(R (R (R Z2908 u88 88) u116 116) u118 118),(R Z5520 u90 90),Z1130⟩⟩,⟨⟨Z275,(R u32 Z1514 32),Z3517,(R Z6932 u88 88)⟩,⟨(R u79 Z555 79),(R (R Z2077 u100 100) u102 102),Z4781,(R Z7490 u88 88)⟩,⟨(R u114 (R u82 Z903 82) 114),Z2390,(R (R Z5160 u38 38) u102 102),(R Z7728 u118 118)⟩,⟨(R u32 Z1196 32),(R Z3092 u44 44),(R Z5569 u90 90),(R u32 Z1196 32)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u28 Z1301 28),(R (R Z3228 u118 118) u122 122),(R (R Z5807 u38 38) u102 102)⟩,⟨Z365,(R (R Z1735 u38 38) u50 50),Z3651,(R Z7032 u118 118)⟩,⟨Z694,Z2146,(R Z4949 u76 76),(R (R (R Z7528 u88 88) u98 98) u116 116)⟩,⟨Z1025,(R (R u49 Z2524 49) u50 50),Z5324,Z1025⟩⟩,⟨⟨(R u65 Z129 65),(R u28 Z1404 28),(R u127 Z3260 127),Z6782⟩,⟨(R u1 Z415 1),Z1830,Z3813,(R Z7133 u98 98)⟩,⟨Z719,(R u108 Z2271 108),(R (R (R Z4993 u38 38) u76 76) u102 102),(R (R Z7556 u88 88) u122 122)⟩,⟨Z1085,(R u63 Z2815 63),(R (R (R Z5422 u38 38) u90 90) u102 102),Z1085⟩⟩,⟨⟨(R u1 Z201 1),Z1496,Z3352,(R Z6842 u98 98)⟩,⟨Z478,Z2030,Z3866,Z7416⟩,⟨(R u32 (R u15 Z761 15) 32),Z2351,(R Z5074 u90 90),(R Z7693 u98 98)⟩,⟨Z1168,(R u49 Z2921 49),(R (R Z5543 u90 90) u100 100),Z1168⟩⟩,⟨⟨Z287,Z1520,Z3561,(R (R Z6949 u88 88) u98 98)⟩,⟨(R u28 Z579 28),(R (R Z2082 u100 100) u102 102),(R (R Z4804 u38 38) u102 102),(R (R Z7498 u88 88) u116 116)⟩,⟨Z939,(R u63 (R u15 Z2411 15) 63),(R (R Z5199 u38 38) u102 102),(R (R Z7738 u98 98) u116 116)⟩,⟨(R u32 Z1200 32),(R u63 Z3140 63),(R (R Z5621 u38 38) u102 102),(R u32 Z1200 32)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1260,Z3194,(R (R (R Z5753 u38 38) u100 100) u102 102)⟩,⟨(R Z298 u102 102),(R (R Z1549 u90 90) u96 96),Z3615,(R (R Z6957 u88 88) u118 118)⟩,⟨(R u79 Z647 79),Z2116,(R Z4865 u100 100),(R Z7514 u88 88)⟩,⟨(R (R Z966 u81 81) u115 115),(R u127 (R u79 Z2446 79) 127),Z5219,(R Z7779 u116 116)⟩⟩,⟨⟨(R u82 (R u65 Z67 65) 82),Z1382,(R u127 Z3248 127),Z6720⟩,⟨Z386,(R (R (R Z1812 u97 97) u100 100) u115 115),Z3739,(R Z7086 u88 88)⟩,⟨Z706,(R u108 Z2163 108),(R (R (R Z4969 u76 76) u90 90) u100 100),(R (R Z7536 u88 88) u116 116)⟩,⟨Z1063,Z2666,(R Z5339 u90 90),Z1063⟩⟩,⟨⟨Z164,(R u32 (R u28 Z1411 28) 32),(R u63 Z3272 63),(R Z6799 u88 88)⟩,⟨(R u65 Z441 65),Z1912,Z3829,(R Z7162 u122 122)⟩,⟨(R u15 Z726 15),(R u108 (R (R Z2293 u76 76) u100 100) 108),(R (R (R Z5023 u38 38) u76 76) u102 102),(R (R (R Z7566 u88 88) u118 118) u122 122)⟩,⟨Z1096,Z2872,(R (R Z5478 u38 38) u102 102),Z1096⟩⟩,⟨⟨(R u65 Z232 65),(R u32 Z1502 32),Z3397,(R Z6853 u116 116)⟩,⟨(R (R Z506 u76 76) u90 90),Z2047,Z3878,(R Z7442 u118 118)⟩,⟨(R u79 Z786 79),Z2364,(R (R (R Z5106 u38 38) u90 90) u102 102),(R Z7702 u116 116)⟩,⟨(R Z1180 u88 88),(R Z2990 u50 50),(R (R (R Z5554 u38 38) u90 90) u102 102),(R Z1180 u88 88)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R (R Z1286 u81 81) u90 90) u121 121),Z3199,(R (R (R Z5759 u38 38) u100 100) u102 102)⟩,⟨(R u79 Z331 79),(R u127 (R u79 Z1599 79) 127),Z3620,Z6983⟩,⟨(R u79 Z658 79),(R (R Z2134 u97 97) u121 121),(R Z4918 u76 76),(R (R Z7519 u88 88) u116 116)⟩,⟨Z977,(R Z2479 u44 44),(R (R Z5238 u38 38) u102 102),(R Z7829 u122 122)⟩⟩,⟨⟨(R u65 Z115 65),Z1393,(R u127 Z3252 127),(R Z6729 u118 118)⟩,⟨Z397,(R (R Z1817 u97 97) u115 115),Z3762,(R (R Z7093 u88 88) u118 118)⟩,⟨Z711,(R (R Z2187 u98 98) u122 122),(R (R Z4976 u76 76) u90 90),(R Z7542 u88 88)⟩,⟨(R (R Z1074 u81 81) u117 117),(R Z2673 u50 50),(R Z5381 u100 100),(R (R Z1074 u81 81) u117 117)⟩⟩,⟨⟨(R Z188 u76 76),(R Z1469 u31 31),(R u127 Z3292 127),(R Z6829 u98 98)⟩,⟨(R u65 Z450 65),(R (R (R Z1922 u97 97) u102 102) u117 117),Z3842,(R Z7311 u88 88)⟩,⟨(R u79 Z744 79),Z2318,(R (R (R Z5027 u38 38) u76 76) u102 102),(R Z7587 u122 122)⟩,⟨(R u82 Z1119 82),Z2883,(R Z5517 u90 90),(R u82 Z1119 82)⟩⟩,⟨⟨Z247,(R u32 Z1511 32),Z3456,(R (R Z6881 u116 116) u118 118)⟩,⟨(R (R Z511 u76 76) u90 90),Z2065,Z4768,(R Z7472 u118 118)⟩,⟨(R u49 (R u1 Z830 1) 49),Z2384,Z5137,(R Z7716 u118 118)⟩,⟨(R u32 Z1191 32),(R u127 Z3063 127),(R (R (R Z5558 u38 38) u90 90) u102 102),(R u32 Z1191 32)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1295,(R (R Z3224 u118 118) u122 122),(R (R Z5793 u38 38) u102 102)⟩,⟨(R u79 Z343 79),(R u49 (R u1 Z1675 1) 49),Z3637,(R (R Z6998 u98 98) u116 116)⟩,⟨Z689,Z2142,(R Z4934 u76 76),(R (R Z7524 u88 88) u98 98)⟩,⟨(R u82 Z999 82),Z2504,(R (R Z5283 u38 38) u102 102),(R u82 Z999 82)⟩⟩,⟨⟨(R u65 Z126 65),(R u32 (R u28 Z1399 28) 32),(R u127 Z3257 127),Z6742⟩,⟨(R Z404 u88 88),Z1824,Z3771,(R Z7126 u118 118)⟩,⟨Z716,(R u108 Z2224 108),(R Z4984 u76 76),(R (R Z7550 u88 88) u118 118)⟩,⟨Z1079,(R (R Z2776 u38 38) u50 50),(R (R Z5389 u38 38) u102 102),Z1079⟩⟩,⟨⟨(R (R Z192 u76 76) u100 100),Z1482,(R u127 Z3298 127),(R Z6837 u118 118)⟩,⟨Z471,Z2025,Z3854,(R Z7400 u88 88)⟩,⟨(R u79 Z749 79),Z2347,(R Z5056 u76 76),(R (R Z7632 u118 118) u122 122)⟩,⟨(R Z1153 u31 31),(R (R Z2909 u88 88) u118 118),(R (R (R Z5523 u38 38) u90 90) u102 102),(R Z1153 u31 31)⟩⟩,⟨⟨Z276,(R u32 Z1515 32),Z3519,Z6935⟩,⟨(R u79 Z556 79),(R (R Z2078 u100 100) u102 102),Z4784,(R (R Z7491 u88 88) u98 98)⟩,⟨(R u114 (R u82 Z906 82) 114),Z2393,(R (R Z5161 u38 38) u102 102),(R (R Z7730 u116 116) u118 118)⟩,⟨(R u32 Z1197 32),(R (R (R Z3119 u92 92) u116 116) u122 122),(R Z5581 u90 90),(R u32 Z1197 32)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u28 Z1304 28),(R (R Z3229 u118 118) u122 122),(R (R Z5810 u38 38) u102 102)⟩,⟨Z377,(R Z1736 u50 50),Z3665,(R (R Z7034 u116 116) u118 118)⟩,⟨Z695,Z2153,(R Z4950 u76 76),(R (R (R Z7529 u88 88) u98 98) u118 118)⟩,⟨Z1046,(R u49 Z2597 49),(R Z5328 u90 90),Z1046⟩⟩,⟨⟨(R u65 Z130 65),(R u32 (R u28 Z1405 28) 32),(R u127 Z3261 127),(R Z6791 u118 118)⟩,⟨(R u1 Z426 1),Z1831,Z3817,(R (R Z7134 u98 98) u116 116)⟩,⟨Z720,(R u108 Z2274 108),(R (R (R (R Z5012 u38 38) u76 76) u100 100) u102 102),(R (R Z7561 u88 88) u116 116)⟩,⟨Z1086,(R u127 Z2841 127),(R Z5427 u90 90),Z1086⟩⟩,⟨⟨(R u65 Z221 65),Z1497,Z3359,(R (R Z6845 u98 98) u116 116)⟩,⟨Z483,Z2035,Z3868,(R Z7422 u122 122)⟩,⟨(R u15 Z763 15),Z2352,Z5076,(R (R Z7694 u98 98) u116 116)⟩,⟨Z1174,(R u49 Z2932 49),(R (R Z5547 u90 90) u100 100),Z1174⟩⟩,⟨⟨Z290,Z1536,Z3589,(R Z6950 u88 88)⟩,⟨(R u15 Z622 15),Z2084,Z4810,(R (R Z7499 u88 88) u118 118)⟩,⟨Z941,(R u63 (R u15 Z2417 15) 63),Z5205,(R (R Z7739 u98 98) u118 118)⟩,⟨Z1201,(R u127 Z3153 127),Z5650,Z1201⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z1273,Z3195,(R (R (R Z5756 u38 38) u100 100) u102 102)⟩,⟨(R Z299 u102 102),(R (R Z1552 u90 90) u96 96),Z3617,Z6960⟩,⟨(R u79 Z648 79),(R (R Z2130 u97 97) u121 121),(R (R Z4872 u38 38) u102 102),(R Z7515 u88 88)⟩,⟨(R (R Z967 u81 81) u115 115),(R u127 (R u79 Z2447 79) 127),(R (R Z5225 u90 90) u100 100),(R (R Z7794 u116 116) u118 118)⟩⟩,⟨⟨(R u82 (R u65 Z69 65) 82),(R Z1389 u92 92),(R u127 Z3249 127),(R Z6721 u98 98)⟩,⟨Z390,(R (R Z1813 u97 97) u100 100),Z3756,(R Z7088 u88 88)⟩,⟨Z707,(R u108 Z2166 108),(R (R (R (R Z4970 u38 38) u76 76) u90 90) u102 102),(R (R Z7537 u88 88) u118 118)⟩,⟨(R Z1070 u81 81),(R Z2669 u50 50),(R (R Z5354 u38 38) u102 102),(R Z1070 u81 81)⟩⟩,⟨⟨Z165,(R u32 (R u28 Z1412 28) 32),(R u63 (R u32 Z3273 32) 63),(R Z6802 u88 88)⟩,⟨(R u65 Z446 65),(R (R (R Z1918 u97 97) u102 102) u117 117),Z3830,(R Z7168 u118 118)⟩,⟨(R u15 Z728 15),(R u108 (R (R Z2294 u76 76) u100 100) 108),(R (R (R Z5024 u38 38) u76 76) u102 102),Z7581⟩,⟨(R u82 Z1107 82),Z2875,Z5506,(R u82 Z1107 82)⟩⟩,⟨⟨(R u65 Z237 65),(R u32 Z1503 32),Z3399,(R Z6854 u118 118)⟩,⟨(R (R Z508 u76 76) u90 90),Z2048,Z3881,(R Z7443 u122 122)⟩,⟨(R u79 Z788 79),Z2367,(R Z5112 u90 90),(R Z7703 u118 118)⟩,⟨(R u32 Z1184 32),(R Z2991 u50 50),(R (R (R Z5555 u38 38) u90 90) u102 102),(R u32 Z1184 32)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u28 Z1289 28),Z3201,(R (R (R Z5760 u38 38) u100 100) u102 102)⟩,⟨(R u79 Z334 79),(R u32 (R u28 Z1617 28) 32),Z3632,(R Z6989 u116 116)⟩,⟨(R u79 Z660 79),(R (R Z2135 u97 97) u121 121),(R Z4922 u76 76),(R (R Z7520 u88 88) u118 118)⟩,⟨(R u28 Z988 28),(R u108 Z2491 108),(R (R (R Z5268 u38 38) u100 100) u102 102),(R u28 Z988 28)⟩⟩,⟨⟨(R u65 Z116 65),(R u32 (R u28 Z1395 28) 32),(R u127 Z3253 127),Z6737⟩,⟨(R Z400 u88 88),Z1819,Z3763,(R (R Z7094 u88 88) u122 122)⟩,⟨Z712,Z2189,(R (R Z4977 u76 76) u90 90),(R Z7546 u88 88)⟩,⟨(R (R Z1075 u81 81) u117 117),(R u49 Z2706 49),(R (R Z5386 u38 38) u102 102),(R (R Z1075 u81 81) u117 117)⟩⟩,⟨⟨(R (R Z189 u76 76) u100 100),(R Z1471 u31 31),(R u127 Z3293 127),Z6830⟩,⟨(R u65 Z452 65),(R (R Z1923 u97 97) u117 117),Z3847,(R Z7313 u88 88)⟩,⟨(R u79 Z745 79),Z2343,(R (R (R Z5028 u38 38) u76 76) u102 102),Z7614⟩,⟨(R (R Z1126 u88 88) u118 118),Z2884,(R Z5518 u90 90),(R (R Z1126 u88 88) u118 118)⟩⟩,⟨⟨(R Z270 u38 38),(R u32 Z1512 32),Z3500,(R Z6887 u88 88)⟩,⟨(R u79 Z550 79),Z2066,(R Z4774 u100 100),(R (R Z7486 u116 116) u118 118)⟩,⟨(R u49 (R u1 Z831 1) 49),Z2386,(R (R (R Z5148 u38 38) u100 100) u102 102),(R Z7717 u122 122)⟩,⟨Z1192,Z3071,(R Z5562 u90 90),Z1192⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z1298,(R (R Z3225 u118 118) u122 122),(R (R Z5799 u38 38) u102 102)⟩,⟨(R u79 Z346 79),(R u49 (R u1 Z1678 1) 49),Z3639,(R (R Z6999 u98 98) u118 118)⟩,⟨Z690,Z2144,(R Z4937 u76 76),(R (R Z7525 u88 88) u98 98)⟩,⟨(R (R (R Z1021 u88 88) u92 92) u116 116),(R u49 Z2514 49),Z5310,(R (R (R Z1021 u88 88) u92 92) u116 116)⟩⟩,⟨⟨(R u65 Z127 65),(R u32 (R u28 Z1400 28) 32),(R u127 Z3258 127),(R Z6745 u116 116)⟩,⟨(R Z405 u88 88),Z1825,Z3794,(R Z7128 u98 98)⟩,⟨Z717,Z2235,(R Z4988 u76 76),(R (R Z7551 u88 88) u122 122)⟩,⟨Z1080,(R (R Z2778 u38 38) u50 50),Z5415,Z1080⟩⟩,⟨⟨(R (R Z193 u76 76) u100 100),Z1492,Z3320,(R Z6839 u98 98)⟩,⟨Z472,Z2027,Z3860,(R Z7404 u88 88)⟩,⟨(R u79 Z751 79),Z2348,Z5058,(R Z7688 u98 98)⟩,⟨(R Z1154 u31 31),(R (R (R Z2911 u88 88) u116 116) u118 118),(R Z5531 u90 90),(R Z1154 u31 31)⟩⟩,⟨⟨Z281,(R u32 Z1516 32),Z3536,(R Z6944 u118 118)⟩,⟨(R u79 Z557 79),(R (R Z2079 u100 100) u102 102),(R Z4789 u100 100),(R Z7492 u88 88)⟩,⟨(R (R u82 (R Z911 u81 81) 82) u90 90),(R Z2398 u102 102),(R (R Z5164 u38 38) u102 102),(R (R Z7732 u118 118) u122 122)⟩,⟨Z1198,(R u63 Z3127 63),(R Z5585 u90 90),Z1198⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z1341,(R u63 Z3237 63),(R (R Z5811 u38 38) u102 102)⟩,⟨Z378,(R (R Z1737 u38 38) u50 50),Z3686,(R Z7068 u88 88)⟩,⟨Z702,Z2154,(R (R (R Z4957 u38 38) u76 76) u102 102),(R (R (R Z7530 u88 88) u98 98) u122 122)⟩,⟨Z1048,(R u49 Z2598 49),(R (R Z5330 u90 90) u100 100),Z1048⟩⟩,⟨⟨Z141,(R u32 (R u28 Z1406 28) 32),(R u127 Z3263 127),(R Z6795 u88 88)⟩,⟨(R u65 Z434 65),Z1834,Z3823,(R (R Z7136 u98 98) u122 122)⟩,⟨Z721,(R u108 Z2280 108),(R (R Z5018 u76 76) u100 100),(R (R Z7562 u88 88) u118 118)⟩,⟨Z1090,(R u127 Z2852 127),(R Z5428 u90 90),Z1090⟩⟩,⟨⟨(R u65 Z225 65),Z1499,Z3380,(R (R Z6846 u98 98) u118 118)⟩,⟨Z484,Z2036,Z3874,(R Z7434 u98 98)⟩,⟨(R u32 (R u15 Z764 15) 32),Z2355,(R (R Z5079 u38 38) u102 102),(R (R Z7695 u98 98) u118 118)⟩,⟨(R Z1176 u88 88),Z2977,(R (R Z5548 u90 90) u100 100),(R Z1176 u88 88)⟩⟩,⟨⟨(R Z295 u102 102),Z1546,Z3591,(R Z6952 u88 88)⟩,⟨(R u15 Z634 15),Z2108,Z4811,(R (R Z7500 u88 88) u122 122)⟩,⟨Z948,(R u63 (R u15 Z2421 15) 63),(R Z5208 u90 90),(R (R Z7751 u98 98) u116 116)⟩,⟨(R u32 Z1202 32),(R u127 Z3154 127),(R (R (R Z5663 u38 38) u100 100) u102 102),(R u32 Z1202 32)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p12360 ok12360)
