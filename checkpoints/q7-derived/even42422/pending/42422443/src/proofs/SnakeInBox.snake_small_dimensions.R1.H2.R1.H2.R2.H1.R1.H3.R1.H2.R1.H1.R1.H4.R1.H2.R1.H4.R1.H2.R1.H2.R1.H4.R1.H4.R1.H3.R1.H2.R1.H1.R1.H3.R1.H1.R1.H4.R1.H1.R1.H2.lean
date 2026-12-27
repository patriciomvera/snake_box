import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H4_R1_H1_R1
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
private def s31333 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 107213658325008) (lf 8560118002699601379364) (lf 57349)) (node (lf 8486322024707362447522) (lf 8053587984) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 12101532530700077006856) (lf 837769591886659638) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 16577896691) (lf 1044943972181205062) (lf 16577896691) (lf 16577896691))) (node (node (lf 11342520453) (lf 819749701120606252) (lf 111063291478076) (lf 11342520453)) (node (lf 11611185293) (lf 837755300651417628) (lf 11611185293) (lf 11611185293)) (node (lf 102158438020456222074355730) (lf 138546787303496) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 14020102025498824769596) (lf 6936777487219280986120) (lf 14020102025498824769596) (lf 14020102025498824769596))) (node (node (lf 12013756563) (lf 1135007172595253302) (lf 7748515317645549535288) (lf 12013756563)) (node (lf 135802102669479) (lf 92364077596712) (lf 135802102669479) (lf 135802102669479)) (node (lf 843877) (lf 891817738975625228) (lf 843877) (lf 843877)) (node (lf 3293461) (lf 114358605185036) (lf 3293461) (lf 3293461))) (node (node (lf 121506572181645) (lf 13086933076) (lf 9002956972751445442630) (lf 121506572181645)) (node (lf 139100906021021) (lf 95661807009838) (lf 139100906021021) (lf 139100906021021)) (node (lf 1080992019110461608) (lf 12617244732) (lf 1080992019110461608) (lf 1080992019110461608)) (node (lf 3457359) (lf 6936777493816350752788) (lf 3457359) (lf 3457359)))) (node (node (node (lf 1597579) (lf 10939449360) (lf 9002947946860493013028) (lf 1597579)) (node (lf 10920940896786378424328) (lf 113255335444496) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 51132458688581) (lf 102260219052090) (lf 51132458688581) (lf 51132458688581)) (node (lf 112434676557187077582389332) (lf 1044956066809110620) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 7453250302387237781643) (lf 819750800632234030) (lf 134153707094086) (lf 7453250302387237781643)) (node (lf 1466419) (lf 85767544733724) (lf 1466419) (lf 1466419)) (node (lf 12544308438262509879316) (lf 138546787582028) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 1007735) (lf 8560136001704948105224) (lf 1007735) (lf 1007735))) (node (node (lf 5838921751) (lf 13086818368) (lf 9003056044246666379320) (lf 5838921751)) (node (lf 66524279119913) (lf 1134999473396285480) (lf 66524279119913) (lf 66524279119913)) (node (lf 1925315) (lf 882786897200971796) (lf 1925315) (lf 1925315)) (node (lf 3309863) (lf 7453367388276404027404) (lf 3309863) (lf 3309863))) (node (node (lf 86441664369572614215221262) (lf 131954482544752) (lf 9003056058540317540434) (lf 86441664369572614215221262)) (node (lf 11806492703664705601592) (lf 95663283666990) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 16980517099) (lf 16375513183) (lf 16980517099) (lf 16980517099)) (node (lf 3490139) (lf 8117414150532183326740) (lf 3490139) (lf 3490139)))) (node (node (node (lf 10000343173) (lf 837759151358033948) (lf 6936804525309719674918) (lf 10000343173)) (node (lf 1044936279962452104) (lf 756690504405811228) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 100949364644900102929432590) (lf 131948912115776) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16577781943) (lf 6936642379230459625480) (lf 16577781943) (lf 16577781943))) (node (node (lf 94568470126730) (lf 1080971124630487086) (lf 6936804531906789441586) (lf 94568470126730)) (node (lf 8929061901273685835922) (lf 774711499985092648) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 138003407855771) (lf 860280996443275272) (lf 138003407855771) (lf 138003407855771)) (node (lf 2105473) (lf 9002947931467330224136) (lf 2105473) (lf 2105473))) (node (node (lf 3959660571) (lf 10939367496) (lf 8560226102284798001212) (lf 3959660571)) (node (lf 102816351084699) (lf 94566053478444) (lf 102816351084699) (lf 102816351084699)) (node (lf 1876165) (lf 860290893927120932) (lf 1876165) (lf 1876165)) (node (lf 3359035) (lf 9002947933666353479692) (lf 3359035) (lf 3359035))) (node (node (lf 1351843) (lf 819747494782369808) (lf 1351843) (lf 1351843)) (node (lf 97926090784102505085681668) (lf 1080966172666970164) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 7449960527) (lf 891813887665029176) (lf 7449960527) (lf 7449960527)) (node (lf 3441009) (lf 8117513229723985657876) (lf 3441009) (lf 3441009)))) (node (node (node (lf 11208302727) (lf 774711505823563816) (lf 107764085456946) (lf 11208302727)) (node (lf 8633913991695749628042) (lf 819740897712701468) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 44535523155985) (lf 138546787582016) (lf 44535523155985) (lf 44535523155985)) (node (lf 16980599019) (lf 6789149491433807593480) (lf 16980599019) (lf 16980599019))) (node (node (lf 44532435656717) (lf 131952334995508) (lf 9002902918560800620594) (lf 44532435656717)) (node (lf 64325255864341) (lf 1134999473396023336) (lf 64325255864341) (lf 64325255864341)) (node (lf 68725718556701) (lf 936823495659749384) (lf 68725718556701) (lf 68725718556701)) (node (lf 3178761) (lf 6567779557548658819084) (lf 3178761) (lf 3178761))) (node (node (lf 33537050976269) (lf 13086933068) (lf 8560199085085080240196) (lf 33537050976269)) (node (lf 33539064438813) (lf 94563637723180) (lf 33539064438813) (lf 33539064438813)) (node (lf 16577781959) (lf 12819185706) (lf 16577781959) (lf 16577781959)) (node (lf 3260741) (lf 91269397528596) (lf 3260741) (lf 3260741))) (node (node (lf 1026915284114751620) (lf 4295393296) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 126457663250626) (lf 138546787188788) (lf 126457663250626) (lf 126457663250626)) (node (lf 1657386792662138960) (lf 909834889686761540) (lf 1657386792662138960) (lf 1657386792662138960)) (node (lf 3187075) (lf 111061680865316) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 77978150488493595035746308) (lf 100066497314832) (lf 8560136017098110894116) (lf 77978150488493595035746308)) (node (lf 1384489) (lf 5637734416) (lf 1384489) (lf 1384489)) (node (lf 50033081278475) (lf 1080963973643763766) (lf 50033081278475) (lf 50033081278475)) (node (lf 16577880275) (lf 1044946171204460618) (lf 16577880275) (lf 16577880275))) (node (node (lf 5033271307) (lf 94568939356204) (lf 127555966140476) (lf 5033271307)) (node (lf 25841409253391) (lf 85767544635420) (lf 25841409253391) (lf 25841409253391)) (node (lf 133055068520594) (lf 1080977167783411788) (lf 133055068520594) (lf 133055068520594)) (node (lf 17249050869) (lf 8560090965708674318344) (lf 17249050869) (lf 17249050869))) (node (node (lf 1220629) (lf 107214866546746) (lf 7674737348549831868472) (lf 1220629)) (node (lf 9076653869361651925142) (lf 981877083783888936) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 942187) (lf 1044940126306500620) (lf 942187) (lf 942187)) (node (lf 3473693) (lf 134149814779916) (lf 3473693) (lf 3473693))) (node (node (lf 990878240020267148) (lf 13087211604) (lf 7748569370736682729546) (lf 990878240020267148)) (node (lf 138551150198940) (lf 95665565106222) (lf 138551150198940) (lf 138551150198940)) (node (lf 131957033566376) (lf 13288333382) (lf 131957033566376) (lf 131957033566376)) (node (lf 3277139) (lf 8560090972305744085012) (lf 3277139) (lf 3277139)))) (node (node (node (lf 1089541) (lf 131954482479120) (lf 8560280132286187012132) (lf 1089541)) (node (lf 101716168335497) (lf 131948912214032) (lf 101716168335497) (lf 101716168335497)) (node (lf 44535388872717) (lf 102259682246714) (lf 44535388872717) (lf 44535388872717)) (node (lf 112434676557187076642734132) (lf 6124949611188743929864) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 24740957921293) (lf 95668450951214) (lf 127556905664586) (lf 24740957921293)) (node (lf 63225878470707) (lf 1134992876326453276) (lf 63225878470707) (lf 63225878470707)) (node (lf 51133398278219) (lf 981897974504931406) (lf 51133398278219) (lf 51133398278219)) (node (lf 115457138689183988937637950) (lf 7674728314962298044424) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 12282159251) (lf 113262784528448) (lf 7748515319844572790844) (lf 12282159251)) (node (lf 1531963) (lf 1134999473396580392) (lf 1531963) (lf 1531963)) (node (lf 8929278100447367282850) (lf 936830092729516052) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3244331) (lf 8560172032700990390284) (lf 3244331) (lf 3244331))) (node (node (lf 1237135) (lf 756690501989793808) (lf 1237135) (lf 1237135)) (node (lf 1597507) (lf 837769590141796404) (lf 1597507) (lf 1597507)) (node (lf 16175112365) (lf 891817741525762098) (lf 16175112365) (lf 16175112365)) (node (lf 3342685) (lf 7453367392674450538516) (lf 3342685) (lf 3342685)))) (node (node (node (lf 11074117765) (lf 107212853280796) (lf 8560136018197622521894) (lf 11074117765)) (node (lf 58827831877675) (lf 756690507358601244) (lf 58827831877675) (lf 58827831877675)) (node (lf 131405666967751) (lf 5637767232) (lf 131405666967751) (lf 131405666967751)) (node (lf 113643749955258445950943288) (lf 90169080578056) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 1140973579) (lf 102265520603188) (lf 7305757427780161077298) (lf 1140973579)) (node (lf 64325255864371) (lf 783718698971414568) (lf 64325255864371) (lf 64325255864371)) (node (lf 1126020867820241050) (lf 801715506838388744) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 8658034801) (lf 9003001974662858768392) (lf 8658034801) (lf 8658034801))) (node (node (lf 10537361555) (lf 13086916680) (lf 9002956967253887303740) (lf 10537361555)) (node (lf 9224227824150620029098) (lf 819749698234925100) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 15369543845) (lf 891802892548751396) (lf 15369543845) (lf 15369543845)) (node (lf 3506491) (lf 9003001976861882023948) (lf 3506491) (lf 3506491))) (node (node (lf 1351717) (lf 92364614205456) (lf 1351717) (lf 1351717)) (node (lf 15302435010) (lf 5100798004) (lf 15302435010) (lf 15302435010)) (node (lf 16175194319) (lf 990896933730746424) (lf 16175194319) (lf 16175194319)) (node (lf 3539313) (lf 9003056024455457079316) (lf 3539313) (lf 3539313)))) (node (node (node (lf 11208417415) (lf 837761900606865448) (lf 134152364916786) (lf 11208417415)) (node (lf 33538124898317) (lf 85767007666204) (lf 33538124898317) (lf 33538124898317)) (node (lf 62127843418185) (lf 131948912148552) (lf 62127843418185) (lf 62127843418185)) (node (lf 16846315707) (lf 93467615510536) (lf 16846315707) (lf 16846315707))) (node (node (lf 10035389081661512728584) (lf 13087211572) (lf 9003001997752602951730) (lf 10035389081661512728584)) (node (lf 64324987297813) (lf 819747496258879528) (lf 64324987297813) (lf 64324987297813)) (node (lf 16980353243) (lf 1044940126038065160) (lf 16980353243) (lf 16980353243)) (node (lf 3178765) (lf 8117306059743079727116) (lf 3178765) (lf 3178765))) (node (node (lf 85835946946058649289785356) (lf 13087211596) (lf 9002947964452679057476) (lf 85835946946058649289785356)) (node (lf 35738221977629) (lf 94563637755948) (lf 35738221977629) (lf 35738221977629)) (node (lf 1908841) (lf 882810541734133802) (lf 1908841) (lf 1908841)) (node (lf 3211591) (lf 97866467393556) (lf 3211591) (lf 3211591))) (node (node (lf 56628540153895) (lf 131948911951888) (lf 56628540153895) (lf 56628540153895)) (node (lf 1035941177349128326) (lf 8053686324) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16175194345) (lf 945863680263340100) (lf 16175194345) (lf 16175194345)) (node (lf 3416479) (lf 127554355527716) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 1335429) (lf 10939334672) (lf 7748515306650433257508) (lf 1335429)) (node (lf 31338833174537) (lf 8053653520) (lf 31338833174537) (lf 31338833174537)) (node (lf 1053962173398212802) (lf 100061195894838) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 16309182643) (lf 990906273606893648) (lf 16309182643) (lf 16309182643))) (node (node (lf 10403029131) (lf 107213927120940) (lf 114362363281476) (lf 10403029131)) (node (lf 96218744414351) (lf 85767007830044) (lf 96218744414351) (lf 96218744414351)) (node (lf 51132995624981) (lf 8053751884) (lf 51132995624981) (lf 51132995624981)) (node (lf 16980549821) (lf 7305739390291907379208) (lf 16980549821) (lf 16980549821))) (node (node (lf 10182981059645553156114) (lf 102265520832570) (lf 8117477220718175928376) (lf 10182981059645553156114)) (node (lf 35737953558581) (lf 92364614500392) (lf 35737953558581) (lf 35737953558581)) (node (lf 1990885) (lf 860280997248581652) (lf 1990885) (lf 1990885)) (node (lf 3490079) (lf 7453313345080875483148) (lf 3490079) (lf 3490079))) (node (node (lf 270363) (lf 131954482479190) (lf 8560235117180634153034) (lf 270363)) (node (lf 532543) (lf 837765193840148526) (lf 532543) (lf 532543)) (node (lf 2056427) (lf 13959422032) (lf 2056427) (lf 2056427)) (node (lf 3539285) (lf 7674674278363839266836) (lf 3539285) (lf 3539285)))) (node (node (node (lf 4630585349) (lf 138551552344080) (lf 101166210285606) (lf 4630585349)) (node (lf 128105521160357) (lf 8053768208) (lf 128105521160357) (lf 128105521160357)) (node (lf 12249052440094493458444) (lf 102260219150394) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 16443654372) (lf 7231754255613330292744) (lf 16443654372) (lf 16443654372))) (node (node (lf 81000833945388945089052676) (lf 927848737299611694) (lf 127557308317776) (lf 81000833945388945089052676)) (node (lf 92487031319405306755432466) (lf 981870486714236956) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 104576584825608357357895706) (lf 1135039055815114836) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 2105535) (lf 9002893888271801679880) (lf 2105535) (lf 2105535))) (node (node (lf 1515671) (lf 13086933056) (lf 7674737350748855124028) (lf 1515671)) (node (lf 94905178124558541550665754) (lf 837764092583641132) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 7852564549) (lf 1044940126843371540) (lf 7852564549) (lf 7852564549)) (node (lf 3359023) (lf 9002902897670079692812) (lf 3359023) (lf 3359023))) (node (node (lf 2214830097) (lf 85766739034128) (lf 2214830097) (lf 2214830097)) (node (lf 680003) (lf 100061195714612) (lf 680003) (lf 680003)) (node (lf 1135039063198040236) (lf 990889780932476978) (lf 1135039063198040236) (lf 1135039063198040236)) (node (lf 3309923) (lf 9002893894868871446548) (lf 3309923) (lf 3309923)))) (node (node (node (lf 13221798021) (lf 107212853379100) (lf 107763548586026) (lf 13221798021)) (node (lf 96218878664843) (lf 774704902110019612) (lf 96218878664843) (lf 96218878664843)) (node (lf 1071971074416656582) (lf 8053686336) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 13872528070710125199416) (lf 7231862342004387381256) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 5301985295) (lf 10939334708) (lf 8560136024794692288562) (lf 5301985295)) (node (lf 29140480991253) (lf 92363272126504) (lf 29140480991253) (lf 29140480991253)) (node (lf 51133398294605) (lf 846751503112175624) (lf 51133398294605) (lf 51133398294605)) (node (lf 2105597) (lf 6789068428839538032652) (lf 2105597) (lf 2105597))) (node (node (lf 12550627475) (lf 131954482479176) (lf 7674737355146901635140) (lf 12550627475)) (node (lf 1548349) (lf 837764096744439852) (lf 1548349) (lf 1548349)) (node (lf 7449927751) (lf 990882084351082532) (lf 7449927751) (lf 7449927751)) (node (lf 3408193) (lf 6936714443421567451156) (lf 3408193) (lf 3408193))) (node (node (lf 88255274414891845003001860) (lf 94562295316496) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 47834058006599) (lf 138546787123252) (lf 47834058006599) (lf 47834058006599)) (node (lf 16040911055) (lf 882810542942093372) (lf 16040911055) (lf 16040911055)) (node (lf 3252619) (lf 8117315080136474017828) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1122313) (lf 927833893154439208) (lf 111063023042616) (lf 1122313)) (node (lf 103915460059301) (lf 1134992876326256668) (lf 103915460059301) (lf 103915460059301)) (node (lf 16174948559) (lf 1080977167783411784) (lf 16174948559) (lf 16174948559)) (node (lf 9298289549712696230074) (lf 107761266884616) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 5570207763) (lf 100066497396790) (lf 7674692312553558081592) (lf 5570207763)) (node (lf 65424633258023) (lf 837761894499958824) (lf 65424633258023) (lf 65424633258023)) (node (lf 138553297944732) (lf 860277698176778252) (lf 138553297944732) (lf 138553297944732)) (node (lf 3375377) (lf 8560036924712169029644) (lf 3375377) (lf 3375377))) (node (node (lf 85837127663780156267462668) (lf 113262784577614) (lf 8560280149878373056580) (lf 85837127663780156267462668)) (node (lf 68723839311901) (lf 1080958476085788716) (lf 68723839311901) (lf 68723839311901)) (node (lf 66527500509225) (lf 990896932791222314) (lf 66527500509225) (lf 66527500509225)) (node (lf 3195211) (lf 108861583835156) (lf 3195211) (lf 3195211))) (node (node (lf 88859811120682653817520134) (lf 100060658843664) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 57729796874311) (lf 119852807913524) (lf 57729796874311) (lf 57729796874311)) (node (lf 16175145169) (lf 1098986074036666436) (lf 16175145169) (lf 16175145169)) (node (lf 3359103) (lf 7231925407792333471780) (lf 3359103) (lf 3359103))))) (node (node (node (node (lf 1335431) (lf 113260637044752) (lf 8560181053094384680996) (lf 1335431)) (node (lf 57728185999397) (lf 119852807847952) (lf 57728185999397) (lf 57728185999397)) (node (lf 8634058124478159274122) (lf 1080963974181027894) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 68727597867093) (lf 990907373118521426) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 13624270987) (lf 1080958479508570156) (lf 134153572876356) (lf 13624270987)) (node (lf 1071961176664260774) (lf 1080949679992668188) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 64327672045637) (lf 138546787303500) (lf 64327672045637) (lf 64327672045637)) (node (lf 1056891) (lf 7231970428395444469768) (lf 1056891) (lf 1056891))) (node (node (lf 10537312403) (lf 102265521111098) (lf 9002947957855609290808) (lf 10537312403)) (node (lf 66524816023607) (lf 927833890268758056) (lf 66524816023607) (lf 66524816023607)) (node (lf 1990887) (lf 801722103908155412) (lf 1990887) (lf 1990887)) (node (lf 3260709) (lf 8560117989505461846028) (lf 3260709) (lf 3260709))) (node (node (lf 221207) (lf 1080983770423492698) (lf 9002956978249003581520) (lf 221207)) (node (lf 1564859) (lf 95662612480046) (lf 1564859) (lf 1564859)) (node (lf 16040943787) (lf 14764728412) (lf 16040943787) (lf 16040943787)) (node (lf 3490135) (lf 7231970434992514236436) (lf 3490135) (lf 3490135)))) (node (node (node (lf 2483200005) (lf 783715955829489692) (lf 114360350015526) (lf 2483200005)) (node (lf 1044936279962468516) (lf 756690502795198492) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 44535523139655) (lf 1080966172667183162) (lf 44535523139655) (lf 44535523139655)) (node (lf 8121147479) (lf 8559919828922833928200) (lf 8121147479) (lf 8121147479))) (node (node (lf 95118293049477) (lf 107214061355054) (lf 134154512400466) (lf 95118293049477)) (node (lf 837769598262853778) (lf 6715389554328785485864) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 138003542139083) (lf 860268901815189512) (lf 138003542139083) (lf 138003542139083)) (node (lf 2023663) (lf 8560181037701221892104) (lf 2023663) (lf 2023663))) (node (node (lf 1515657) (lf 131954482479168) (lf 8117477222917199183932) (lf 1515657)) (node (lf 138001394393267) (lf 927836086473228332) (lf 138001394393267) (lf 138001394393267)) (node (lf 16443580645) (lf 12819136548) (lf 16443580645) (lf 16443580645)) (node (lf 3162419) (lf 8560199054298754662412) (lf 3162419) (lf 3162419))) (node (node (lf 303139) (lf 85769960259600) (lf 303139) (lf 303139)) (node (lf 1728707) (lf 102258876825652) (lf 1728707) (lf 1728707)) (node (lf 138554573095084) (lf 860290895269298232) (lf 138554573095084) (lf 138554573095084)) (node (lf 3309929) (lf 7748542319452104507412) (lf 3309929) (lf 3309929)))) (node (node (node (lf 4764803079) (lf 89620667629596) (lf 8117450191423830261802) (lf 4764803079)) (node (lf 6862972516324592599178) (lf 8855211860285916020764) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1071970524325265550) (lf 131948912214080) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 8389615707) (lf 8117306057544056471560) (lf 8389615707) (lf 8389615707))) (node (node (lf 13892706439) (lf 10939433012) (lf 8117450195821876772914) (lf 13892706439)) (node (lf 33538930286613) (lf 92364748521512) (lf 33538930286613) (lf 33538930286613)) (node (lf 51133398229021) (lf 891787499385962504) (lf 51133398229021) (lf 51133398229021)) (node (lf 3219847) (lf 7748299120674179547148) (lf 3219847) (lf 3219847))) (node (node (lf 14698373275) (lf 138551552344136) (lf 9002902928456405270596) (lf 14698373275)) (node (lf 68723839311931) (lf 94563637657644) (lf 68723839311931) (lf 68723839311931)) (node (lf 15638257863) (lf 12819152934) (lf 15638257863) (lf 15638257863)) (node (lf 3522881) (lf 7748371182666264117268) (lf 3522881) (lf 3522881))) (node (node (lf 774711505958748292) (lf 1080958476085461008) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 98531217785703672605851654) (lf 5771952180) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1974385) (lf 936852082962071612) (lf 1974385) (lf 1974385)) (node (lf 3449251) (lf 101166076067876) (lf 3449251) (lf 3449251)))) (node (node (node (lf 79791760605864921497911300) (lf 1134999476013858856) (lf 127555697705016) (lf 79791760605864921497911300)) (node (lf 12684992683) (lf 837755296893321244) (lf 12684992683) (lf 12684992683)) (node (lf 50033618214931) (lf 138546787287112) (lf 50033618214931) (lf 50033618214931)) (node (lf 14020102025499227619388) (lf 115457848393736) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 12013707411) (lf 100066497577014) (lf 9002857885863061717048) (lf 12013707411)) (node (lf 93696104730989123407757334) (lf 92364614402088) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1810641) (lf 860285394758287372) (lf 1810641) (lf 1810641)) (node (lf 3522833) (lf 103363488743436) (lf 3522833) (lf 3522833))) (node (node (lf 121506572230805) (lf 1080977173353726030) (lf 8560226107782356140102) (lf 121506572230805)) (node (lf 68723570745373) (lf 1080958476622889004) (lf 68723570745373) (lf 68723570745373)) (node (lf 108807751456828358694338600) (lf 11946156082) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3457357) (lf 120956211920916) (lf 3457357) (lf 3457357))) (node (node (lf 100616656707719) (lf 102260219002896) (lf 100616656707719) (lf 100616656707719)) (node (lf 44535120437257) (lf 8053768244) (lf 44535120437257) (lf 44535120437257)) (node (lf 1990771) (lf 945864786217418822) (lf 1990771) (lf 1990771)) (node (lf 13086752803) (lf 9002812838871671652388) (lf 13086752803) (lf 13086752803)))))) (node (node (node (node (node (lf 155653) (lf 94568939094032) (lf 9002839860469435924516) (lf 155653)) (node (lf 8486285992611741450374) (lf 138546787123216) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1663051) (lf 100060390490166) (lf 1663051) (lf 1663051)) (node (lf 16846332147) (lf 1098987173548294214) (lf 16846332147) (lf 16846332147))) (node (node (lf 92368171745412) (lf 837764099630121004) (lf 114361826410556) (lf 92368171745412)) (node (lf 12684992653) (lf 9297996768450533867548) (lf 12684992653) (lf 12684992653)) (node (lf 133605361344659) (lf 131949449314376) (lf 133605361344659) (lf 133605361344659)) (node (lf 16980599029) (lf 7231925392399170682888) (lf 16980599029) (lf 16980599029))) (node (node (lf 14161240211) (lf 102265520652346) (lf 8117450199120411656248) (lf 14161240211)) (node (lf 135801968418983) (lf 927833887450136616) (lf 135801968418983) (lf 135801968418983)) (node (lf 876645) (lf 909832137485139980) (lf 876645) (lf 876645)) (node (lf 3326229) (lf 115458116829196) (lf 3326229) (lf 3326229))) (node (node (lf 121508719730837) (lf 119859854393428) (lf 8560280150977884684358) (lf 121508719730837)) (node (lf 139100905906333) (lf 95662343880750) (lf 139100905906333) (lf 139100905906333)) (node (lf 1080992019110461608) (lf 13154902084) (lf 1080992019110461608) (lf 1080992019110461608)) (node (lf 3490127) (lf 7231925398996240449556) (lf 3490127) (lf 3490127)))) (node (node (node (lf 1335443) (lf 119857706909712) (lf 8117513238520078680100) (lf 1335443)) (node (lf 101716168335525) (lf 1080977167783411728) (lf 101716168335525) (lf 101716168335525)) (node (lf 42336231399437) (lf 1080966172667019322) (lf 42336231399437) (lf 42336231399437)) (node (lf 112434676557187077582258228) (lf 1098999268176199772) (lf 112434676557187077582258228) (lf 112434676557187077582258228))) (node (node (lf 1155085) (lf 837765199141748782) (lf 114362765934666) (lf 1155085)) (node (lf 32439284441139) (lf 85767678951452) (lf 32439284441139) (lf 32439284441139)) (node (lf 12618104422856248672278) (lf 113255469711438) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 1007727) (lf 9002857859474782650376) (lf 1007727) (lf 1007727))) (node (node (lf 1237139) (lf 10939367488) (lf 7305793462074738245692) (lf 1237139)) (node (lf 66524816023593) (lf 1080956277062549544) (lf 66524816023593) (lf 66524816023593)) (node (lf 1925283) (lf 891817739512496148) (lf 1925283) (lf 1925283)) (node (lf 3326247) (lf 7674728317161321299980) (lf 3326247) (lf 3326247))) (node (node (lf 1269911) (lf 1135039058432458864) (lf 9003056064037875679324) (lf 1269911)) (node (lf 96718788228421268288241696) (lf 1080959575597416494) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 16175161517) (lf 860290894866645042) (lf 16175161517) (lf 16175161517)) (node (lf 3539291) (lf 8560136008302017871892) (lf 3539291) (lf 3539291)))) (node (node (node (lf 11074084997) (lf 89620667170844) (lf 8560118003799113007142) (lf 11074084997)) (node (lf 1400875) (lf 756690504942682140) (lf 1400875) (lf 1400875)) (node (lf 114912858300615) (lf 8053653568) (lf 114912858300615) (lf 114912858300615)) (node (lf 135805928259766) (lf 8117233999950018412552) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 774704907278172292) (lf 95668451344430) (lf 7674674294856513683506) (lf 774704907278172292)) (node (lf 33538930286643) (lf 774711500521963560) (lf 33538930286643) (lf 33538930286643)) (node (lf 138003407790235) (lf 12818907144) (lf 138003407790235) (lf 138003407790235)) (node (lf 8658067577) (lf 8117513223126915891208) (lf 8658067577) (lf 8658067577))) (node (node (lf 6107144219) (lf 13086851144) (lf 9002947960054632546364) (lf 6107144219)) (node (lf 138001260109995) (lf 1135001672419278892) (lf 138001260109995) (lf 138001260109995)) (node (lf 1876133) (lf 882810541331480612) (lf 1876133) (lf 1876133)) (node (lf 3391803) (lf 8117513225325939146764) (lf 3391803) (lf 3391803))) (node (node (lf 1368227) (lf 92363272028176) (lf 1368227) (lf 1368227)) (node (lf 97926681079912863791333380) (lf 102262634922036) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7449731119) (lf 936853738202202168) (lf 7449731119) (lf 7449731119)) (node (lf 3457393) (lf 9002956945263654748180) (lf 3457393) (lf 3457393)))) (node (node (node (lf 13355786375) (lf 878296496611885096) (lf 114361155321906) (lf 13355786375)) (node (lf 1417261) (lf 837755296490618908) (lf 1417261) (lf 1417261)) (node (lf 62127843434569) (lf 113254932774984) (lf 62127843434569) (lf 62127843434569)) (node (lf 16980599003) (lf 6936723444023752441864) (lf 16980599003) (lf 16980599003))) (node (node (lf 10035172900632860393480) (lf 8053489699) (lf 8117477217419641045042) (lf 10035172900632860393480)) (node (lf 33538661720085) (lf 6863008542915004121128) (lf 33538661720085) (lf 33538661720085)) (node (lf 68725718491165) (lf 945860934235734024) (lf 68725718491165) (lf 68725718491165)) (node (lf 3211529) (lf 6789140486433576091660) (lf 3211529) (lf 3211529))) (node (node (lf 51129237020685) (lf 119857706909772) (lf 9002920942854914785348) (lf 51129237020685)) (node (lf 68723570860077) (lf 1080958476085690412) (lf 68723570860077) (lf 68723570860077)) (node (lf 16577781927) (lf 11409285162) (lf 16577781927) (lf 16577781927)) (node (lf 3293509) (lf 6936723450620822208532) (lf 3293509) (lf 3293509))) (node (node (lf 1368103) (lf 4832264208) (lf 1368103) (lf 1368103)) (node (lf 113263053914246) (lf 5637767220) (lf 113263053914246) (lf 113263053914246)) (node (lf 1657395039200723024) (lf 909834883244310596) (lf 1657395039200723024) (lf 1657395039200723024)) (node (lf 3219847) (lf 114360215797796) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 1106053) (lf 102265520603152) (lf 9002857874867945439268) (lf 1106053)) (node (lf 31338833174565) (lf 5771952144) (lf 31338833174565) (lf 31338833174565)) (node (lf 99739700883462732043010058) (lf 100063611715638) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16577880243) (lf 1098989372571549770) (lf 16577880243) (lf 16577880243))) (node (node (lf 2885902347) (lf 927836092177694764) (lf 134153036005436) (lf 2885902347)) (node (lf 61026049810471) (lf 1080949679992602652) (lf 61026049810471) (lf 61026049810471)) (node (lf 1089990970752647314) (lf 5772050508) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 17249050845) (lf 9002812823478508863496) (lf 17249050845) (lf 17249050845))) (node (node (lf 46732801187861) (lf 102265520750650) (lf 8560181064089500958776) (lf 46732801187861)) (node (lf 9076653869361651826838) (lf 1080956277062434856) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 106994141370981130044981282) (lf 1098983321835044876) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3490077) (lf 8117369110137863028748) (lf 3490077) (lf 3490077))) (node (node (lf 990895282651873428) (lf 138551552344148) (lf 8117504252211544850506) (lf 990895282651873428)) (node (lf 1135011022429847708) (lf 819750793988456494) (lf 1135011022429847708) (lf 1135011022429847708)) (node (lf 1925227) (lf 13557555274) (lf 1925227) (lf 1925227)) (node (lf 3293523) (lf 9002812830075578630164) (lf 3293523) (lf 3293523)))) (node (node (node (lf 872488965) (lf 10939727888) (lf 9003001990056021557284) (lf 872488965)) (node (lf 128105521160359) (lf 8053751824) (lf 128105521160359) (lf 128105521160359)) (node (lf 51132727140365) (lf 927843783054786618) (lf 51132727140365) (lf 51132727140365)) (node (lf 138554908754148) (lf 76974940848136) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 42333143965709) (lf 107214061240366) (lf 134153975529546) (lf 42333143965709)) (node (lf 92484965266054652776169490) (lf 8855364982673246896156) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 67626206978131) (lf 131948912230484) (lf 67626206978131) (lf 67626206978131)) (node (lf 2105595) (lf 7748515291257270468616) (lf 2105595) (lf 2105595))) (node (node (lf 12282159239) (lf 10939433024) (lf 8117450201319434911804) (lf 12282159239)) (node (lf 33539064487979) (lf 783720896652492844) (lf 33539064487979) (lf 33539064487979)) (node (lf 7852597349) (lf 945860935041040404) (lf 7852597349) (lf 7852597349)) (node (lf 3375405) (lf 9002893890470824935436) (lf 3375405) (lf 3375405))) (node (node (lf 1564823) (lf 774704900767711248) (lf 1564823) (lf 1564823)) (node (lf 565315) (lf 100059853537332) (lf 565315) (lf 565315)) (node (lf 16980517037) (lf 936846585403932722) (lf 16980517037) (lf 16980517037)) (node (lf 3318163) (lf 7748515297854340235284) (lf 3318163) (lf 3318163)))) (node (node (node (lf 13221601413) (lf 107212853313564) (lf 8560280133385698639910) (lf 13221601413)) (node (lf 32438747488267) (lf 9297915703657241051164) (lf 32438747488267) (lf 32438747488267)) (node (lf 114912858267791) (lf 5771984960) (lf 114912858267791) (lf 114912858267791)) (node (lf 13872528070710259515448) (lf 6567779555349635563528) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 1140973575) (lf 10939269172) (lf 7674692309255023198258) (lf 1140973575)) (node (lf 33538661834789) (lf 783718702192640040) (lf 33538661834789) (lf 33538661834789)) (node (lf 1126020867820175514) (lf 860288693024784392) (lf 1126020867820175514) (lf 1126020867820175514)) (node (lf 8658034753) (lf 9003056017858387312648) (lf 8658034753) (lf 8658034753))) (node (node (lf 10537361547) (lf 13086933064) (lf 8560280145480326545468) (lf 10537361547)) (node (lf 9224227824150620029082) (lf 837764092986343468) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1892455) (lf 936838888822538276) (lf 1892455) (lf 1892455)) (node (lf 3326269) (lf 90169885884436) (lf 3326269) (lf 3326269))) (node (node (lf 29140078370853) (lf 1080956277062172688) (lf 29140078370853) (lf 29140078370853)) (node (lf 13222035588) (lf 5637668916) (lf 13222035588) (lf 13222035588)) (node (lf 16175194287) (lf 1044940129259290680) (lf 16175194287) (lf 16175194287)) (node (lf 3178869) (lf 91270471270436) (lf 3178869) (lf 3178869)))) (node (node (node (lf 13355901063) (lf 92369916002344) (lf 103366441533496) (lf 13355901063)) (node (lf 33538124849165) (lf 85767544537116) (lf 33538124849165) (lf 33538124849165)) (node (lf 44535388905489) (lf 8053686344) (lf 44535388905489) (lf 44535388905489)) (node (lf 16846250203) (lf 97865662087176) (lf 16846250203) (lf 16846250203))) (node (node (lf 10035389081661512712200) (lf 138549404860468) (lf 9003056040948131495986) (lf 10035389081661512712200)) (node (lf 1499191) (lf 819747496795750440) (lf 1499191) (lf 1499191)) (node (lf 14832853149) (lf 1044909887320743944) (lf 14832853149) (lf 14832853149)) (node (lf 3244301) (lf 9002749775282748817420) (lf 3244301) (lf 3244301))) (node (node (lf 85837127537679366701088780) (lf 138549404860492) (lf 8117513256112264724548) (lf 85837127537679366701088780)) (node (lf 68723839311925) (lf 1080958476085723180) (lf 68723839311925) (lf 68723839311925)) (node (lf 66528037642313) (lf 882798991828877354) (lf 66528037642313) (lf 66528037642313)) (node (lf 3490121) (lf 101165002326036) (lf 3490121) (lf 3490121))) (node (node (lf 30239724199943) (lf 8053489680) (lf 30239724199943) (lf 30239724199943)) (node (lf 44535120453701) (lf 138546787221556) (lf 44535120453701) (lf 44535120453701)) (node (lf 16175194321) (lf 990899676537126980) (lf 16175194321) (lf 16175194321)) (node (lf 3441021) (lf 134151425392676) (lf 3441021) (lf 3441021))))) (node (node (node (node (lf 1597573) (lf 13086818320) (lf 8117450188125295378468) (lf 1597573)) (node (lf 57728185999399) (lf 113254932774928) (lf 57728185999399) (lf 57728185999399)) (node (lf 981897982089117834) (lf 100063611813942) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 9224480056519836713138) (lf 1044949469739343952) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 11476770955) (lf 94568939438124) (lf 115461874925636) (lf 11476770955)) (node (lf 131403384971431) (lf 927827290380369948) (lf 131403384971431) (lf 131403384971431)) (node (lf 64327135158341) (lf 138546787287116) (lf 64327135158341) (lf 64327135158341)) (node (lf 139104664395965) (lf 7674674271766769500168) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 10182981059645083369476) (lf 981886984287633466) (lf 7748569360841078079544) (lf 10182981059645083369476)) (node (lf 31339772813353) (lf 92367030419496) (lf 31339772813353) (lf 31339772813353)) (node (lf 1876163) (lf 12819005460) (lf 1876163) (lf 1876163)) (node (lf 3178789) (lf 7674674273965792755724) (lf 3178789) (lf 3178789))) (node (node (lf 270359) (lf 13087211606) (lf 9002956974950468698186) (lf 270359)) (node (lf 516155) (lf 95662612414510) (lf 516155) (lf 516155)) (node (lf 1925323) (lf 14094426194) (lf 1925323) (lf 1925323)) (node (lf 3408215) (lf 7748461254658811691028) (lf 3408215) (lf 3408215)))) (node (node (node (lf 1409392645) (lf 756694358065217564) (lf 103365233573926) (lf 1409392645)) (node (lf 128104447385737) (lf 138546787303440) (lf 128104447385737) (lf 128104447385737)) (node (lf 12249052438445024641036) (lf 102260353368122) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 138554908754148) (lf 7305541231908302716936) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 81000834017446539126980612) (lf 95668451049518) (lf 134154378182736) (lf 81000834017446539126980612)) (node (lf 102816619585683) (lf 1080949680529866780) (lf 102816619585683) (lf 102816619585683)) (node (lf 121510733439179) (lf 131949449314390) (lf 121510733439179) (lf 121510733439179)) (node (lf 2056439) (lf 7674737322161552801800) (lf 2056439) (lf 2056439))) (node (node (lf 12416360585) (lf 119857706909760) (lf 8560181066288524214332) (lf 12416360585)) (node (lf 94905178124558541550600218) (lf 94562295382060) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 7852564517) (lf 1044916484390510612) (lf 7852564517) (lf 7852564517)) (node (lf 3408175) (lf 7674755338759085572108) (lf 3408175) (lf 3408175))) (node (node (lf 4362346525) (lf 85767007469584) (lf 4362346525) (lf 4362346525)) (node (lf 1614019) (lf 1080963973643681844) (lf 1614019) (lf 1614019)) (node (lf 131957100675244) (lf 1044940128856637490) (lf 131957100675244) (lf 131957100675244)) (node (lf 3342691) (lf 7748524305053594992660) (lf 3342691) (lf 3342691)))) (node (node (node (lf 7231862348606289805445) (lf 107212853395484) (lf 114360618450986) (lf 7231862348606289805445)) (node (lf 129204361732267) (lf 774704902646890524) (lf 129204361732267) (lf 129204361732267)) (node (lf 936862535504150670) (lf 138546787221568) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 2056315) (lf 7305649318299359805448) (lf 2056315) (lf 2056315))) (node (node (lf 11745222795) (lf 10939367476) (lf 9002857882564526833714) (lf 11745222795)) (node (lf 64324987412517) (lf 92363808997416) (lf 64324987412517) (lf 64324987412517)) (node (lf 68725718605909) (lf 882810539452432392) (lf 68725718605909) (lf 68725718605909)) (node (lf 2105585) (lf 6936642381429482881036) (lf 2105585) (lf 2105585))) (node (node (lf 14698111123) (lf 10939727944) (lf 7748524331441874059332) (lf 14698111123)) (node (lf 35738222026805) (lf 9297996777246626889772) (lf 35738222026805) (lf 35738222026805)) (node (lf 6912794663) (lf 1044940127917113380) (lf 6912794663) (lf 6912794663)) (node (lf 3440961) (lf 7231862348601457147924) (lf 3440961) (lf 3440961))) (node (node (lf 88255274414894044026257412) (lf 94562832187408) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 47834057990151) (lf 5100863540) (lf 47834057990151) (lf 47834057990151)) (node (lf 16040911023) (lf 882808887433527356) (lf 16040911023) (lf 16040911023)) (node (lf 3375481) (lf 8560036937906308562980) (lf 3375481) (lf 3375481)))) (node (node (node (lf 40133315338245) (lf 981877088682983464) (lf 114361557975096) (lf 40133315338245)) (node (lf 95119232770189) (lf 819740898383806492) (lf 95119232770189) (lf 95119232770189)) (node (lf 16107839694) (lf 5772050504) (lf 16107839694) (lf 16107839694)) (node (lf 2072701) (lf 108860778528776) (lf 2072701) (lf 2072701))) (node (node (lf 5570453523) (lf 107214598045750) (lf 7748479288848530505784) (lf 5570453523)) (node (lf 65424633258007) (lf 837761897721184296) (lf 65424633258007) (lf 65424633258007)) (node (lf 778331) (lf 860280996711710732) (lf 778331) (lf 778331)) (node (lf 3408145) (lf 93467883945996) (lf 3408145) (lf 3408145))) (node (node (lf 85837127663781805736230924) (lf 113262784593998) (lf 9003002007648207601732) (lf 85837127663781805736230924)) (node (lf 33538661785629) (lf 94566053740588) (lf 33538661785629) (lf 33538661785629)) (node (lf 108807751488355205487820872) (lf 1044940128319766570) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3260747) (lf 111060607123476) (lf 3260747) (lf 3260747))) (node (node (lf 100617059377319) (lf 100061195714576) (lf 100617059377319) (lf 100617059377319)) (node (lf 44535120453641) (lf 131948912214068) (lf 44535120453641) (lf 44535120453641)) (node (lf 17248952529) (lf 909835989198389318) (lf 17248952529) (lf 17248952529)) (node (lf 3383707) (lf 7305712384087305895972) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 1597575) (lf 113262784528400) (lf 9002902910864219226148) (lf 1597575)) (node (lf 57727112224777) (lf 131948912148496) (lf 57727112224777) (lf 57727112224777)) (node (lf 44535388921925) (lf 1135007169977974838) (lf 44535388921925) (lf 44535388921925)) (node (lf 68727597867061) (lf 1044950569250971730) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 11476885643) (lf 94568939716652) (lf 114362497499206) (lf 11476885643)) (node (lf 1071961176664260750) (lf 85769960620060) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 51132995510293) (lf 119854821228620) (lf 51132995510293) (lf 51132995510293)) (node (lf 1056887) (lf 7305757404690416893960) (lf 1056887) (lf 1056887))) (node (node (lf 10537312389) (lf 1135009371618508858) (lf 8117513249515194957880) (lf 10537312389)) (node (lf 66524279136297) (lf 92364748783656) (lf 66524279136297) (lf 66524279136297)) (node (lf 1892547) (lf 860288693830090772) (lf 1892547) (lf 1892547)) (node (lf 3309861) (lf 9002839847275296391180) (lf 3309861) (lf 3309861))) (node (node (lf 221199) (lf 119859854639194) (lf 9003056057440805912656) (lf 221199)) (node (lf 1564855) (lf 95663149350958) (lf 1564855) (lf 1564855)) (node (lf 16846250187) (lf 15570821224) (lf 16846250187) (lf 16846250187)) (node (lf 3359067) (lf 7305757411287486660628) (lf 3359067) (lf 3359067)))) (node (node (node (lf 4630683653) (lf 878297595318222876) (lf 115459861659686) (lf 4630683653)) (node (lf 1044928033423917192) (lf 6715371533333206204444) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 61028331806791) (lf 1135009369000935482) (lf 61028331806791) (lf 61028331806791)) (node (lf 8121147447) (lf 6051198663690790535176) (lf 8121147447) (lf 8121147447))) (node (node (lf 774704907278172292) (lf 981880387217866798) (lf 127558113624156) (lf 774704907278172292)) (node (lf 1089973376620322978) (lf 6862963506918730334248) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 121510733373595) (lf 666607518017028104) (lf 121510733373595) (lf 121510733373595)) (node (lf 2023615) (lf 9002902895471056437256) (lf 2023615) (lf 2023615))) (node (node (lf 101165137297544) (lf 10939727936) (lf 9002920938456868274236) (lf 101165137297544)) (node (lf 103916399583387) (lf 94563637559340) (lf 103916399583387) (lf 103916399583387)) (node (lf 15638241477) (lf 11006631972) (lf 15638241477) (lf 15638241477)) (node (lf 3227955) (lf 9002920912068589207564) (lf 3227955) (lf 3227955))) (node (node (lf 319523) (lf 1134992876326060048) (lf 319523) (lf 319523)) (node (lf 1613893) (lf 102259413696564) (lf 1613893) (lf 1613893)) (node (lf 1957999) (lf 882810542673657912) (lf 1957999) (lf 1957999)) (node (lf 3285391) (lf 8117477200926966628372) (lf 3285391) (lf 3285391)))) (node (node (node (lf 4765048839) (lf 107212853674012) (lf 8560172049193664806954) (lf 4765048839)) (node (lf 8633913991695816810658) (lf 774704905868115996) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 1712209) (lf 8053751872) (lf 1712209) (lf 1712209)) (node (lf 8389615675) (lf 8560027915313891016712) (lf 8389615675) (lf 8389615675))) (node (node (lf 13892968591) (lf 13086916660) (lf 8560172053591711318066) (lf 13892968591)) (node (lf 64325524332597) (lf 981877083783725096) (lf 64325524332597) (lf 64325524332597)) (node (lf 68725718605853) (lf 909832137216704520) (lf 68725718605853) (lf 68725718605853)) (node (lf 3285391) (lf 8559955859918876213260) (lf 3285391) (lf 3285391))) (node (node (lf 8043618171440365453450) (lf 113260637044812) (lf 7674755369545411149892) (lf 8043618171440365453450)) (node (lf 33539064504365) (lf 94566053576748) (lf 33539064504365) (lf 33539064504365)) (node (lf 15638257831) (lf 882796792805621798) (lf 15638257831) (lf 15638257831)) (node (lf 3547567) (lf 8117306064141126238228) (lf 3547567) (lf 3547567))) (node (node (lf 1026915284316102818) (lf 94566053412880) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 98531217821732469624815622) (lf 119852807815220) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 62129856913489) (lf 1044940129527726140) (lf 62129856913489) (lf 62129856913489)) (node (lf 3473785) (lf 103365099356196) (lf 3473785) (lf 3473785)))) (node (node (node (lf 9740205152082650513412) (lf 783720904101576748) (lf 134152767569976) (lf 9740205152082650513412)) (node (lf 11611234445) (lf 837755297430192156) (lf 11611234445) (lf 11611234445)) (node (lf 102158438020456222141603906) (lf 119852807929928) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 114852675792889672658288700) (lf 120955406614536) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 14161191059) (lf 981884785264377910) (lf 7305793459875714990136) (lf 14161191059)) (node (lf 101717107957927) (lf 1080956277062369320) (lf 101717107957927) (lf 101717107957927)) (node (lf 2105565) (lf 860288693293219852) (lf 2105565) (lf 2105565)) (node (lf 3178773) (lf 107761535320076) (lf 3178773) (lf 3178773))) (node (node (lf 103914386186381) (lf 113262784872526) (lf 9002947965552190685254) (lf 103914386186381)) (node (lf 95509714816837451367415836) (lf 9298239971626505338924) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 132506789404841) (lf 12819300408) (lf 132506789404841) (lf 132506789404841)) (node (lf 3490125) (lf 127553281785876) (lf 3490125) (lf 3490125))) (node (node (lf 127005875314855) (lf 4832362512) (lf 127005875314855) (lf 127005875314855)) (node (lf 57729259970569) (lf 119854821228596) (lf 57729259970569) (lf 57729259970569)) (node (lf 7852679251) (lf 945864779774967878) (lf 7852679251) (lf 7852679251)) (node (lf 89620666875920) (lf 6936804524210208047140) (lf 89620666875920) (lf 89620666875920)))))) (node (node (node (node (node (lf 155655) (lf 95668450738192) (lf 7674692301558441803812) (lf 155655)) (node (lf 8486322021408760414342) (lf 5100863504) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 50033081294923) (lf 100060658925622) (lf 50033081294923) (lf 50033081294923)) (node (lf 16443662547) (lf 990902981514461258) (lf 16443662547) (lf 16443662547))) (node (node (lf 1138699) (lf 94568939257900) (lf 115461338054716) (lf 1138699)) (node (lf 846771849111306380) (lf 85766739329052) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 133055538421954) (lf 138546787582024) (lf 133055538421954) (lf 133055538421954)) (node (lf 16980599005) (lf 7305712368694143107080) (lf 16980599005) (lf 16980599005))) (node (node (lf 14161436819) (lf 107214866481210) (lf 8560172056890246201400) (lf 14161436819)) (node (lf 7010591510958326464662) (lf 92364614467624) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 942181) (lf 945860934504169484) (lf 942181) (lf 942181)) (node (lf 3375389) (lf 120955675049996) (lf 3375389) (lf 3375389))) (node (node (lf 121508719730829) (lf 131952334995540) (lf 9003002008747719229510) (lf 121508719730829)) (node (lf 103916332482716) (lf 95662612316206) (lf 103916332482716) (lf 103916332482716)) (node (lf 128108541542568) (lf 13154115652) (lf 128108541542568) (lf 128108541542568)) (node (lf 3162451) (lf 7305712375291212873748) (lf 3162451) (lf 3162451)))) (node (node (node (lf 1597587) (lf 119859854393360) (lf 8560235096289913225252) (lf 1597587)) (node (lf 92919941079177) (lf 5772050448) (lf 92919941079177) (lf 92919941079177)) (node (lf 51132458688525) (lf 102262634971194) (lf 51132458688525) (lf 51132458688525)) (node (lf 112434528969722038816768052) (lf 1099005865245966440) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 42333143932939) (lf 95668450885678) (lf 115462277578826) (lf 42333143932939)) (node (lf 32439150206995) (lf 1080949679992700956) (lf 32439150206995) (lf 32439150206995)) (node (lf 12618104422856248573974) (lf 1080977167783460942) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 1007711) (lf 7305793433487435923464) (lf 1007711) (lf 1007711))) (node (node (lf 1237127) (lf 13086851136) (lf 7453367414664683094076) (lf 1237127)) (node (lf 12416639145) (lf 981877085797302312) (lf 12416639145) (lf 12416639145)) (node (lf 1990851) (lf 891794096455729172) (lf 1990851) (lf 1990851)) (node (lf 3522857) (lf 7748515293456293724172) (lf 3522857) (lf 3522857))) (node (node (lf 1269903) (lf 1135039060579942512) (lf 1269903) (lf 1269903)) (node (lf 11806492703664705601568) (lf 95665565368366) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 16980467885) (lf 882810542271004722) (lf 16980467885) (lf 16980467885)) (node (lf 3178845) (lf 9002857866071852417044) (lf 3178845) (lf 3178845)))) (node (node (node (lf 13221568645) (lf 107212853215260) (lf 9002839861568947552294) (lf 13221568645)) (node (lf 32438747504683) (lf 8043537106642709839900) (lf 32438747504683) (lf 32438747504683)) (node (lf 131405666967755) (lf 138546787188800) (lf 131405666967755) (lf 131405666967755)) (node (lf 66528306077753) (lf 9002677715489687502856) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 94568470126724) (lf 1135002774548742190) (lf 9002839868166017318962) (lf 94568470126724)) (node (lf 31339638579237) (lf 774711502937882664) (lf 31339638579237) (lf 31339638579237)) (node (lf 1126020867820241098) (lf 9127583752) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 8658067569) (lf 9002956938666584981512) (lf 8658067569) (lf 8658067569))) (node (node (lf 3959644179) (lf 113260637044808) (lf 8117513251714218213436) (lf 3959644179)) (node (lf 138001260109979) (lf 819749694476828716) (lf 138001260109979) (lf 138001260109979)) (node (lf 16443547845) (lf 882795693293994020) (lf 16443547845) (lf 16443547845)) (node (lf 3440955) (lf 9002956940865608237068) (lf 3440955) (lf 3440955))) (node (node (lf 1400995) (lf 92363808899088) (lf 1400995) (lf 1400995)) (node (lf 97926681115941660810297348) (lf 1135009369000722484) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16175194347) (lf 936849883938816056) (lf 16175194347) (lf 16175194347)) (node (lf 3482023) (lf 8560280123490093989908) (lf 3482023) (lf 3482023)))) (node (node (node (lf 11208351879) (lf 92369915904040) (lf 115460666966066) (lf 11208351879)) (node (lf 33538124898341) (lf 85766202359836) (lf 33538124898341) (lf 33538124898341)) (node (lf 44535523123217) (lf 5637767240) (lf 44535523123217) (lf 44535523123217)) (node (lf 16980598971) (lf 8117315064743311228936) (lf 16980598971) (lf 16980598971))) (node (node (lf 82209907356971112272592904) (lf 10939727924) (lf 9002947954557074407474) (lf 82209907356971112272592904)) (node (lf 64325524299813) (lf 819747495453573160) (lf 64325524299813) (lf 64325524299813)) (node (lf 12839492372788973043788) (lf 945830694914506760) (lf 12839492372788973043788) (lf 12839492372788973043788)) (node (lf 3293449) (lf 7231862344203410636812) (lf 3293449) (lf 3293449))) (node (node (lf 51131384569877) (lf 119859854393420) (lf 8117504248913009967172) (lf 51131384569877)) (node (lf 68723570860061) (lf 1135001672419442732) (lf 68723570860061) (lf 68723570860061)) (node (lf 15503777959) (lf 860285396771553322) (lf 15503777959) (lf 15503777959)) (node (lf 3342661) (lf 93468420816916) (lf 3342661) (lf 3342661))) (node (node (lf 30239724216359) (lf 5100699664) (lf 30239724216359) (lf 30239724216359)) (node (lf 1035941177349128326) (lf 5771984948) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 13577380161132323209296) (lf 936856481008582724) (lf 13577380161132323209296) (lf 13577380161132323209296)) (node (lf 3375485) (lf 115459727441956) (lf 3375485) (lf 3375485))))) (node (node (node (node (lf 1138821) (lf 10939269136) (lf 7305793448880598712356) (lf 1138821)) (node (lf 22542605918217) (lf 119852807815184) (lf 22542605918217) (lf 22542605918217)) (node (lf 99740291179273090748661770) (lf 1135007169977516086) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16846315731) (lf 945870283775557712) (lf 16846315731) (lf 16846315731))) (node (node (lf 5033517067) (lf 927848737165393964) (lf 108864805060676) (lf 5033517067)) (node (lf 11142328850567594852366) (lf 85769960554524) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 51132995625029) (lf 119852807913548) (lf 51132995625029) (lf 51132995625029)) (node (lf 17249050813) (lf 6936804508817045258248) (lf 17249050813) (lf 17249050813))) (node (node (lf 10182836931262867980292) (lf 927848738104918074) (lf 9002902921859335503928) (lf 10182836931262867980292)) (node (lf 9076653868811560468630) (lf 92367030386728) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1892581) (lf 860277698713649172) (lf 1892581) (lf 1892581)) (node (lf 3522845) (lf 6936804511016068513804) (lf 3522845) (lf 3522845))) (node (node (lf 990895282651873420) (lf 119859854393430) (lf 9002947967751213940810) (lf 990895282651873420)) (node (lf 1135011022429847708) (lf 819750795330633774) (lf 1135011022429847708) (lf 1135011022429847708)) (node (lf 7181262891) (lf 13556768842) (lf 7181262891) (lf 7181262891)) (node (lf 3342675) (lf 6936804515414115024916) (lf 3342675) (lf 3342675)))) (node (node (node (lf 1409359877) (lf 13087211536) (lf 9003056033251550101540) (lf 1409359877)) (node (lf 128104447402121) (lf 138546787287056) (lf 128104447402121) (lf 128104447402121)) (node (lf 51132458639373) (lf 1080966172667084858) (lf 51132458639373) (lf 51132458639373)) (node (lf 138554908754148) (lf 6789032397843495747592) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 42334217707533) (lf 95668450983982) (lf 115462680232016) (lf 42334217707533)) (node (lf 92487031319406406334308386) (lf 1080949679992766492) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 67626072694859) (lf 1080983764853276756) (lf 67626072694859) (lf 67626072694859)) (node (lf 2105591) (lf 8117450172732132589576) (lf 2105591) (lf 2105591))) (node (node (lf 1237141) (lf 13086916672) (lf 8560172059089269456956) (lf 1237141)) (node (lf 32439015923739) (lf 783720898799976492) (lf 32439015923739) (lf 32439015923739)) (node (lf 7047258181) (lf 945837291984273428) (lf 7047258181) (lf 7047258181)) (node (lf 3391789) (lf 7453376395475658784780) (lf 3391789) (lf 3391789))) (node (node (lf 1564815) (lf 85765396856848) (lf 1564815) (lf 1564815)) (node (lf 581699) (lf 100060390408244) (lf 581699) (lf 581699)) (node (lf 16980418733) (lf 945860937054306354) (lf 16980418733) (lf 16980418733)) (node (lf 3514795) (lf 8117450179329202356244) (lf 3514795) (lf 3514795)))) (node (node (node (lf 11074183301) (lf 927831143905607708) (lf 101166478721066) (lf 11074183301)) (node (lf 90068884532266470469812234) (lf 774704901304713244) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 131405666967695) (lf 119852807848000) (lf 131405666967695) (lf 131405666967695)) (node (lf 13872496543863466164280) (lf 6789140484234552836104) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 3154255887) (lf 13086752820) (lf 7748479285549995622450) (lf 3154255887)) (node (lf 33538661834773) (lf 819747494782468136) (lf 33538661834773) (lf 33538661834773)) (node (lf 1126020317460381850) (lf 828737104602660872) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 8657969217) (lf 6051198665889813790732) (lf 8657969217) (lf 8657969217))) (node (node (lf 12550643867) (lf 119859854393416) (lf 9003002003250161090620) (lf 12550643867)) (node (lf 9224227824150619963546) (lf 837764093523214380) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 7047274567) (lf 945860936114782244) (lf 7047274567) (lf 7047274567)) (node (lf 3350935) (lf 6567779561946705330196) (lf 3350935) (lf 3350935))) (node (node (lf 88253503491431971867082756) (lf 92367030124560) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 125357547602052) (lf 131948912050228) (lf 125357547602052) (lf 125357547602052)) (node (lf 16040943823) (lf 1044936275599810616) (lf 16040943823) (lf 16040943823)) (node (lf 3277173) (lf 6789149506826970382372) (lf 3277173) (lf 3277173)))) (node (node (node (lf 13356032135) (lf 107213658521640) (lf 107764488110136) (lf 13356032135)) (node (lf 1351112876580225036) (lf 1080949679992504348) (lf 1351112876580225036) (lf 1351112876580225036)) (node (lf 62127843418129) (lf 138546787221576) (lf 62127843418129) (lf 62127843418129)) (node (lf 16846250171) (lf 101164197019656) (lf 16846250171) (lf 16846250171))) (node (node (lf 1204243) (lf 138551552344116) (lf 7231970454783723536440) (lf 1204243)) (node (lf 31339772796967) (lf 819747496929968168) (lf 31339772796967) (lf 31339772796967)) (node (lf 139103053766813) (lf 1098983321566609416) (lf 139103053766813) (lf 139103053766813)) (node (lf 3293453) (lf 91268860657676) (lf 3293453) (lf 3293453))) (node (node (lf 85837127663781805736280084) (lf 138551552344140) (lf 8560235113882099269700) (lf 85837127663781805736280084)) (node (lf 35738221912093) (lf 94566053675052) (lf 35738221912093) (lf 35738221912093)) (node (lf 66528037642281) (lf 891817740988891178) (lf 66528037642281) (lf 66528037642281)) (node (lf 3539273) (lf 103364025614356) (lf 3539273) (lf 3539273))) (node (node (lf 56628540203047) (lf 138546787024912) (lf 56628540203047) (lf 56628540203047)) (node (lf 57729259987013) (lf 113255335444532) (lf 57729259987013) (lf 57729259987013)) (node (lf 132507192074449) (lf 1044942878508122180) (lf 132507192074449) (lf 132507192074449)) (node (lf 3506557) (lf 6789203550022498926628) (lf 3506557) (lf 3506557))))) (node (node (node (node (lf 1138823) (lf 10939367440) (lf 8560172045895129923620) (lf 1138823)) (node (lf 57727112241161) (lf 5637767184) (lf 57727112241161) (lf 57727112241161)) (node (lf 1053955576127045770) (lf 1080963973643927606) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 2007157) (lf 1098992671106433104) (lf 2007157) (lf 2007157))) (node (node (lf 13624254603) (lf 981879287706239020) (lf 120959433146436) (lf 13624254603)) (node (lf 131403384938639) (lf 85767544700956) (lf 131403384938639) (lf 131403384938639)) (node (lf 46734814781461) (lf 119852807929932) (lf 46734814781461) (lf 46734814781461)) (node (lf 16980353213) (lf 8560117987306438590472) (lf 16980353213) (lf 16980353213))) (node (node (lf 83418980840616371454885892) (lf 981891933633462330) (lf 8117504242315940200504) (lf 83418980840616371454885892)) (node (lf 66524279136309) (lf 1134999473396219944) (lf 66524279136309) (lf 66524279136309)) (node (lf 1876131) (lf 9932890132) (lf 1876131) (lf 1876131)) (node (lf 3195173) (lf 7748461250260765179916) (lf 3195173) (lf 3195173))) (node (node (lf 270351) (lf 138551552344150) (lf 8560280153176907939914) (lf 270351)) (node (lf 516151) (lf 95663149285422) (lf 516151) (lf 516151)) (node (lf 1925291) (lf 14093639762) (lf 1925291) (lf 1925291)) (node (lf 3424599) (lf 8117396136133673811988) (lf 3424599) (lf 3424599)))) (node (node (node (lf 2483134469) (lf 774708756574732316) (lf 107763280150566) (lf 2483134469)) (node (lf 128105521160329) (lf 131949449314320) (lf 128105521160329) (lf 128105521160329)) (node (lf 12249052440094493409292) (lf 102262635069498) (lf 12249052440094493409292) (lf 12249052440094493409292)) (node (lf 16913440996) (lf 7453115184498247565320) (lf 16913440996) (lf 16913440996))) (node (node (lf 81000834017453136196747268) (lf 107214061338670) (lf 120960372670546) (lf 81000834017453136196747268)) (node (lf 133603213631667) (lf 9298239962830412316700) (lf 133603213631667) (lf 133603213631667)) (node (lf 138003542139091) (lf 1135039055815114838) (lf 138003542139091) (lf 138003542139091)) (node (lf 2056431) (lf 7748524298456525225992) (lf 2056431) (lf 2056431))) (node (node (lf 1220745) (lf 119859854393408) (lf 9002902924058358759484) (lf 1220745)) (node (lf 103916399648939) (lf 94562832252972) (lf 103916399648939) (lf 103916399648939)) (node (lf 6778560549) (lf 1098983322371915796) (lf 6778560549) (lf 6778560549)) (node (lf 3457327) (lf 7748542315054057996300) (lf 3457327) (lf 3457327))) (node (node (lf 4362346513) (lf 85767544340496) (lf 4362346513) (lf 4362346513)) (node (lf 1630403) (lf 100063611633716) (lf 1630403) (lf 1630403)) (node (lf 138554573144236) (lf 1044932977064927282) (lf 138554573144236) (lf 138554573144236)) (node (lf 3178857) (lf 8117459186528457113620) (lf 3178857) (lf 3178857)))) (node (node (node (lf 1105927) (lf 981891931620196380) (lf 127554758180906) (lf 1105927)) (node (lf 102815948431499) (lf 774704903452196892) (lf 102815948431499) (lf 102815948431499)) (node (lf 1071971074416656526) (lf 5772050496) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 8389615731) (lf 7674584199774221926408) (lf 8389615731) (lf 8389615731))) (node (node (lf 13892706443) (lf 13086851124) (lf 7305793456577180106802) (lf 13892706443)) (node (lf 64324987412501) (lf 92364077432872) (lf 64324987412501) (lf 64324987412501)) (node (lf 51133398294557) (lf 882780300131205128) (lf 51133398294557) (lf 51133398294557)) (node (lf 3162371) (lf 7231790286609372577804) (lf 3162371) (lf 3162371))) (node (node (lf 12550627467) (lf 13087211592) (lf 8117459212916736180292) (lf 12550627467)) (node (lf 35738222026797) (lf 94562832351276) (lf 35738222026797) (lf 35738222026797)) (node (lf 16040927463) (lf 1044925280483532836) (lf 16040927463) (lf 16040927463)) (node (lf 3473729) (lf 7305649324896429572116) (lf 3473729) (lf 3473729))) (node (node (lf 95119098552453) (lf 94563100622864) (lf 95119098552453) (lf 95119098552453)) (node (lf 98531217821735768226848834) (lf 113254932742196) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 16040714415) (lf 891817742196850748) (lf 16040714415) (lf 16040714415)) (node (lf 3408249) (lf 93469494558756) (lf 3408249) (lf 3408249)))) (node (node (node (lf 40134926016521) (lf 1080956280485314600) (lf 115461069619256) (lf 40134926016521)) (node (lf 11611234469) (lf 819740899189112860) (lf 11611234469) (lf 11611234469)) (node (lf 1728595) (lf 131948912214088) (lf 1728595) (lf 1728595)) (node (lf 68727329235005) (lf 111059801817096) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 10134659219) (lf 100066497462326) (lf 8117414170323392626744) (lf 10134659219)) (node (lf 65424633159703) (lf 92363809095720) (lf 65424633159703) (lf 65424633159703)) (node (lf 778327) (lf 12818939916) (lf 778327) (lf 778327)) (node (lf 3457297) (lf 97865930522636) (lf 3457297) (lf 3457297))) (node (node (lf 86322065875085) (lf 981897981551394894) (lf 9003056050843736145988) (lf 86322065875085)) (node (lf 68723570810925) (lf 1080958476085805100) (lf 68723570810925) (lf 68723570810925)) (node (lf 108807751488355205487820840) (lf 1098983323848310826) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3342667) (lf 114359142055956) (lf 3342667) (lf 3342667))) (node (node (lf 96218610196615) (lf 100063611633680) (lf 96218610196615) (lf 96218610196615)) (node (lf 57729259986953) (lf 8053751860) (lf 57729259986953) (lf 57729259986953)) (node (lf 141303419314385) (lf 936857586962661446) (lf 141303419314385) (lf 141303419314385)) (node (lf 3408255) (lf 7674647265562168016932) (lf 3408255) (lf 3408255))))) (node (node (node (node (lf 1204363) (lf 10939432976) (lf 8117477209723059650596) (lf 1204363)) (node (lf 57728185999369) (lf 8053686288) (lf 57728185999369) (lf 57728185999369)) (node (lf 51132727140427) (lf 102259413745722) (lf 51132727140427) (lf 51132727140427)) (node (lf 66528305913909) (lf 1098993770618060882) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 13624369291) (lf 1135001675037114412) (lf 120959567364166) (lf 13624369291)) (node (lf 1071961176664227982) (lf 1134992876326420508) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 64327672045589) (lf 131949449314380) (lf 64327672045589) (lf 64327672045589)) (node (lf 1056879) (lf 7674692286165279014920) (lf 1056879) (lf 1056879))) (node (node (lf 85771907383428) (lf 1135014320964337722) (lf 9002956965054864048184) (lf 85771907383428)) (node (lf 35737953542185) (lf 1080956277062533160) (lf 35737953542185) (lf 35737953542185)) (node (lf 1892515) (lf 860290892853379092) (lf 1892515) (lf 1892515)) (node (lf 3326245) (lf 9002857861673805905932) (lf 3326245) (lf 3326245))) (node (node (lf 778267) (lf 1135026965952036954) (lf 8560280157574954451026) (lf 778267)) (node (lf 1564847) (lf 95663149383726) (lf 1564847) (lf 1564847)) (node (lf 16846250155) (lf 15570108511) (lf 16846250155) (lf 16846250155)) (node (lf 3391835) (lf 7453331363877431509012) (lf 3391835) (lf 3391835)))) (node (node (node (lf 4630814725) (lf 89620667072540) (lf 127554489745446) (lf 4630814725)) (node (lf 8560118005452542083208) (lf 756690503600504860) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 100948774286038799349235726) (lf 5100863552) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 7986667575) (lf 81372987424776) (lf 7986667575) (lf 7986667575))) (node (node (lf 85771370446980) (lf 981891932828155950) (lf 134155183489116) (lf 85771370446980)) (node (lf 1089971177395601554) (lf 774711499179786280) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 138003542139035) (lf 860277697908342792) (lf 138003542139035) (lf 138003542139035)) (node (lf 1958079) (lf 8117477194329896861704) (lf 1958079) (lf 1958079))) (node (node (lf 1269787) (lf 138549404860480) (lf 7748569363040101335100) (lf 1269787)) (node (lf 138001394393259) (lf 981879282806980652) (lf 138001394393259) (lf 138001394393259)) (node (lf 15638241445) (lf 860285396368900132) (lf 15638241445) (lf 15638241445)) (node (lf 3359031) (lf 7748569336651822268428) (lf 3359031) (lf 3359031))) (node (node (lf 352291) (lf 774711497837576208) (lf 352291) (lf 352291)) (node (lf 46734412161093) (lf 102259682132020) (lf 46734412161093) (lf 46734412161093)) (node (lf 7584211023) (lf 882806688410271800) (lf 7584211023) (lf 7584211023)) (node (lf 3375473) (lf 9002920916466635718676) (lf 3375473) (lf 3375473)))) (node (node (node (lf 9597689991) (lf 1134996726765027356) (lf 101167015591986) (lf 9597689991)) (node (lf 8633859947400709554314) (lf 9297933718055750565916) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 44535523156041) (lf 138546787287104) (lf 44535523156041) (lf 44535523156041)) (node (lf 8255135803) (lf 9002749773083725561864) (lf 8255135803) (lf 8255135803))) (node (node (lf 927837190347636870) (lf 119857706909748) (lf 9002893911361545863218) (lf 927837190347636870)) (node (lf 31339638464533) (lf 1080956277062271016) (lf 31339638464533) (lf 31339638464533)) (node (lf 68725718556749) (lf 909801897895477256) (lf 68725718556749) (lf 68725718556749)) (node (lf 3293443) (lf 9002677717688710758412) (lf 3293443) (lf 3293443))) (node (node (lf 1286173) (lf 113262784528460) (lf 7748542345840383574084) (lf 1286173)) (node (lf 33539064504349) (lf 1135001672419377196) (lf 33539064504349) (lf 33539064504349)) (node (lf 16040911047) (lf 936839988334166054) (lf 16040911047) (lf 16040911047)) (node (lf 3178821) (lf 8560027921910960783380) (lf 3178821) (lf 3178821))) (node (node (lf 8412490009117514285188) (lf 95663149137936) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 98531217821735768159698950) (lf 131948912115764) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 13577380161132323209296) (lf 891820491177246788) (lf 13577380161132323209296) (lf 13577380161132323209296)) (node (lf 3506553) (lf 107763145932836) (lf 3506553) (lf 3506553)))) (node (node (node (lf 9740205152083120300036) (lf 878297596391964716) (lf 107764756545596) (lf 9740205152083120300036)) (node (lf 103915460010125) (lf 837755297698627612) (lf 103915460010125) (lf 103915460010125)) (node (lf 102157552558725185994768402) (lf 131948912230472) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 14020102025499227422780) (lf 127552476479496) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 12013723795) (lf 1080963977066709046) (lf 7453367412465659838520) (lf 12013723795)) (node (lf 135802102669491) (lf 92367030321192) (lf 135802102669491) (lf 135802102669491)) (node (lf 2105553) (lf 860290892316508172) (lf 2105553) (lf 2105553)) (node (lf 3195157) (lf 108861046964236) (lf 3195157) (lf 3195157))) (node (node (lf 121506572230797) (lf 1135020366734786638) (lf 8117513257211776352326) (lf 121506572230797)) (node (lf 103916399599773) (lf 819750793317351470) (lf 103916399599773) (lf 103916399599773)) (node (lf 132506789388457) (lf 12348809272) (lf 132506789388457) (lf 132506789388457)) (node (lf 3359055) (lf 134150351650836) (lf 3359055) (lf 3359055))) (node (node (lf 127005875364007) (lf 5100797968) (lf 127005875364007) (lf 127005875364007)) (node (lf 57729796874249) (lf 131949449314356) (lf 57729796874249) (lf 57729796874249)) (node (lf 7852679219) (lf 990900776048754758) (lf 7852679219) (lf 7852679219)) (node (lf 107212852920336) (lf 7231952429390097743908) (lf 107212852920336) (lf 107212852920336)))))) (node (node (node (node (node (lf 155659) (lf 10939170832) (lf 8117414159328276348964) (lf 155659)) (node (lf 8486322024707295297670) (lf 113254932742160) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 58829174317131) (lf 100061195796534) (lf 58829174317131) (lf 58829174317131)) (node (lf 16443662515) (lf 990902975072010314) (lf 16443662515) (lf 16443662515))) (node (node (lf 2885787659) (lf 107213926957100) (lf 120958896275516) (lf 2885787659)) (node (lf 1433647) (lf 85767007764508) (lf 1433647) (lf 1433647)) (node (lf 119860928987282) (lf 113255335444556) (lf 119860928987282) (lf 119860928987282)) (node (lf 16980598973) (lf 7748434226463977652232) (lf 16980598973) (lf 16980598973))) (node (node (lf 7748434236364146507923) (lf 102265520717882) (lf 9002893914660080746552) (lf 7748434236364146507923)) (node (lf 9076653869361651925158) (lf 92364748685352) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 942183) (lf 990896930777956364) (lf 942183) (lf 942183)) (node (lf 3391773) (lf 127552744914956) (lf 3391773) (lf 3391773))) (node (node (lf 846763051944411276) (lf 131954482479188) (lf 9003056051943247773766) (lf 846763051944411276)) (node (lf 138551150198956) (lf 95663149187118) (lf 138551150198956) (lf 138551150198956)) (node (lf 131957033582760) (lf 13289119814) (lf 131957033582760) (lf 131957033582760)) (node (lf 3195219) (lf 7674647256766074994708) (lf 3195219) (lf 3195219)))) (node (node (node (lf 7158066364012550996100) (lf 131952334995472) (lf 9002956954059747770404) (lf 7158066364012550996100)) (node (lf 128104447402149) (lf 119852807913488) (lf 128104447402149) (lf 128104447402149)) (node (lf 51132727140421) (lf 1135009369000771642) (lf 51132727140421) (lf 51132727140421)) (node (lf 112434676543674628493180980) (lf 5460866824533992112136) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 15944059559941) (lf 107214061174830) (lf 120959835799626) (lf 15944059559941)) (node (lf 32439284424723) (lf 85769960652828) (lf 32439284424723) (lf 32439284424723)) (node (lf 1794139) (lf 1135020364117213262) (lf 1794139) (lf 1794139)) (node (lf 974959) (lf 7453367386077380771848) (lf 974959) (lf 974959))) (node (node (lf 1499287) (lf 113260637044800) (lf 7674728343549600366652) (lf 1499287)) (node (lf 12416630952) (lf 1080956277599633448) (lf 12416630952) (lf 12416630952)) (node (lf 1990819) (lf 909808494965243924) (lf 1990819) (lf 1990819)) (node (lf 3162411) (lf 8117450174931155845132) (lf 3162411) (lf 3162411))) (node (node (lf 1564827) (lf 138551552344184) (lf 1564827) (lf 1564827)) (node (lf 11806492703664705568800) (lf 1135002771931168814) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 16980517093) (lf 882803389875388466) (lf 16980517093) (lf 16980517093)) (node (lf 3277149) (lf 7305793440084505690132) (lf 3277149) (lf 3277149)))) (node (node (node (lf 10000375941) (lf 89620667236380) (lf 7453331373773036159014) (lf 10000375941)) (node (lf 32438613270539) (lf 8855193845887406506012) (lf 32438613270539) (lf 32438613270539)) (node (lf 114912858300559) (lf 113254932774976) (lf 114912858300559) (lf 114912858300559)) (node (lf 13872528070710259515496) (lf 6125057697579801018376) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 1171471) (lf 100066497314868) (lf 7231970451485188653106) (lf 1171471)) (node (lf 31339638579221) (lf 9297933724652820332584) (lf 31339638579221) (lf 31339638579221)) (node (lf 990912328639266970) (lf 860285394489851912) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 8658067521) (lf 8560280116893024223240) (lf 8658067521) (lf 8658067521))) (node (node (lf 6107389979) (lf 113262784528456) (lf 8560235109484052758588) (lf 6107389979)) (node (lf 7010609527555859234970) (lf 819749695819005996) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 16443547813) (lf 891817740586237988) (lf 16443547813) (lf 16443547813)) (node (lf 3473723) (lf 8560280119092047478796) (lf 3473723) (lf 3473723))) (node (node (lf 1466531) (lf 92364077334544) (lf 1466531) (lf 1466531)) (node (lf 97926681115943859833552900) (lf 4832362548) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16175194343) (lf 945860937456959544) (lf 16175194343) (lf 16175194343)) (node (lf 3506545) (lf 9003001981259928535060) (lf 3506545) (lf 3506545)))) (node (node (node (lf 13355835527) (lf 819747502097350696) (lf 127555295051826) (lf 13355835527)) (node (lf 24741897609229) (lf 85766739230748) (lf 24741897609229) (lf 24741897609229)) (node (lf 62127843434513) (lf 5771984968) (lf 62127843434513) (lf 62127843434513)) (node (lf 16846315739) (lf 8560036922513145774088) (lf 16846315739) (lf 16846315739))) (node (node (lf 10035389081661512728588) (lf 8053612596) (lf 8560235103986494619698) (lf 10035389081661512728588)) (node (lf 64325524299797) (lf 819747495990444072) (lf 64325524299797) (lf 64325524299797)) (node (lf 12839352759550854397980) (lf 990866691188293640) (lf 12839352759550854397980) (lf 12839352759550854397980)) (node (lf 3326217) (lf 7674584201973245181964) (lf 3326217) (lf 3326217))) (node (node (lf 51131384569869) (lf 131952334995532) (lf 8560226106682844512324) (lf 51131384569869)) (node (lf 35738221977645) (lf 927836086473424940) (lf 35738221977645) (lf 35738221977645)) (node (lf 9076870068535266164902) (lf 860288695306485802) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3162439) (lf 6936741465019331723284) (lf 3162439) (lf 3162439))) (node (node (lf 30239321546759) (lf 5637570576) (lf 30239321546759) (lf 30239321546759)) (node (lf 126457193447558) (lf 131948912148532) (lf 126457193447558) (lf 126457193447558)) (node (lf 1657395039200673872) (lf 945863686705791044) (lf 1657395039200673872) (lf 1657395039200673872)) (node (lf 3391869) (lf 120957285662756) (lf 3391869) (lf 3391869))))) (node (node (node (node (lf 1204357) (lf 13086752784) (lf 7453367401470543560740) (lf 1204357)) (node (lf 57727112241189) (lf 131948912115728) (lf 57727112241189) (lf 57727112241189)) (node (lf 99740291233317385788735498) (lf 100063611781174) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16846315699) (lf 945870277333106768) (lf 16846315699) (lf 16846315699))) (node (node (lf 9597722763) (lf 94568939421740) (lf 111063828348996) (lf 9597722763)) (node (lf 11142328850567594819598) (lf 1134992876326354972) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 64327672045651) (lf 131948912214092) (lf 64327672045651) (lf 64327672045651)) (node (lf 16980549853) (lf 7231952413996934955016) (lf 16980549853) (lf 16980549853))) (node (node (lf 10182981046450943836164) (lf 107214866645050) (lf 7674755362948341383224) (lf 10182981046450943836164)) (node (lf 1515577) (lf 1134999473396187176) (lf 1515577) (lf 1515577)) (node (lf 1925349) (lf 747678908379611156) (lf 1925349) (lf 1925349)) (node (lf 3359007) (lf 7231952416195958210572) (lf 3359007) (lf 3359007))) (node (node (lf 990895282651824268) (lf 131952334995542) (lf 8117513259410799607882) (lf 990895282651824268)) (node (lf 138551150084252) (lf 819750797746552878) (lf 138551150084252) (lf 138551150084252)) (node (lf 1958123) (lf 13960208464) (lf 1958123) (lf 1958123)) (node (lf 3391829) (lf 7231952420594004721684) (lf 3391829) (lf 3391829)))) (node (node (node (lf 2483101701) (lf 138549404860432) (lf 97867675353126) (lf 2483101701)) (node (lf 101716168319113) (lf 119852807929872) (lf 101716168319113) (lf 101716168319113)) (node (lf 12249052440094493458500) (lf 1135009369000837178) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 16913441010) (lf 6936606350433440595976) (lf 16913441010) (lf 16913441010))) (node (node (lf 42334217805837) (lf 927837191689322542) (lf 120960238452816) (lf 42334217805837)) (node (lf 92487031301390908245950482) (lf 1134992876326518812) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 104576584825608357357961242) (lf 131949449314388) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 2105583) (lf 8560172030501967134728) (lf 2105583) (lf 2105583))) (node (node (lf 1237129) (lf 10939449408) (lf 9002893916859104002108) (lf 1237129)) (node (lf 67623924949035) (lf 819749693805723692) (lf 67623924949035) (lf 67623924949035)) (node (lf 7047258149) (lf 990873288258060308) (lf 7047258149) (lf 7047258149)) (node (lf 3457325) (lf 8560181039900245147660) (lf 3457325) (lf 3457325))) (node (node (lf 104463940632718) (lf 85766202163216) (lf 104463940632718) (lf 104463940632718)) (node (lf 614467) (lf 100060658843700) (lf 614467) (lf 614467)) (node (lf 138554573144292) (lf 990896933328093234) (lf 138554573144292) (lf 138554573144292)) (node (lf 3162467) (lf 8560172037099036901396) (lf 3162467) (lf 3162467)))) (node (node (node (lf 13221666949) (lf 927848736091652124) (lf 103365502009386) (lf 13221666949)) (node (lf 102816082665643) (lf 6862963500321660567580) (lf 102816082665643) (lf 102816082665643)) (node (lf 113813078204559) (lf 131948912148544) (lf 113813078204559) (lf 113813078204559)) (node (lf 13872528070710259417144) (lf 6936714436824497684488) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 5301739535) (lf 4832264227) (lf 8117414167024857743410) (lf 5301739535)) (node (lf 64325524299827) (lf 837761893560385576) (lf 64325524299827) (lf 64325524299827)) (node (lf 1810525) (lf 860290892048072712) (lf 1810525) (lf 1810525)) (node (lf 17249050865) (lf 81373255860236) (lf 17249050865) (lf 17249050865))) (node (node (lf 14698127515) (lf 131952334995528) (lf 7453376426261984362564) (lf 14698127515)) (node (lf 9224227823600260169882) (lf 837764094328520748) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 7047274535) (lf 945846088077295652) (lf 7047274535) (lf 7047274535)) (node (lf 3375425) (lf 6789140490831622602772) (lf 3375425) (lf 3375425))) (node (node (lf 88255274378863047984037892) (lf 94561490010128) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 125357547602052) (lf 8053588020) (lf 125357547602052) (lf 125357547602052)) (node (lf 16040943791) (lf 1098983324787834936) (lf 16040943791) (lf 16040943791)) (node (lf 3309941) (lf 6936723459416915230756) (lf 3309941) (lf 3309941)))) (node (node (node (lf 7305658333200028598407) (lf 92369916067880) (lf 108863999754296) (lf 7305658333200028598407)) (node (lf 1351112876580175884) (lf 85769960456220) (lf 1351112876580175884) (lf 1351112876580175884)) (node (lf 62127843385361) (lf 113255335444552) (lf 62127843385361) (lf 62127843385361)) (node (lf 16846119099) (lf 103363220307976) (lf 16846119099) (lf 16846119099))) (node (node (lf 3422724115) (lf 837769597188259894) (lf 7305757431078695960632) (lf 3422724115)) (node (lf 30239992635415) (lf 819747499211669544) (lf 30239992635415) (lf 30239992635415)) (node (lf 16980353181) (lf 860268902083624972) (lf 16980353181) (lf 16980353181)) (node (lf 3326221) (lf 6789149493632830849036) (lf 3326221) (lf 3326221))) (node (node (lf 85837127663781805736280076) (lf 113260637093966) (lf 9002956971651933814852) (lf 85837127663781805736280076)) (node (lf 68723839311917) (lf 1135001672419475500) (lf 68723839311917) (lf 68723839311917)) (node (lf 62129453998121) (lf 945860936517435434) (lf 62129453998121) (lf 62129453998121)) (node (lf 3162443) (lf 107762072190996) (lf 3162443) (lf 3162443))) (node (node (lf 88859811084653856798556166) (lf 100059853537296) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 40136939708425) (lf 113257751363636) (lf 40136939708425) (lf 40136939708425)) (node (lf 17248952553) (lf 1044942872669577284) (lf 17248952553) (lf 17248952553)) (node (lf 3539325) (lf 6936777502612443775012) (lf 3539325) (lf 3539325))))) (node (node (node (node (lf 1204359) (lf 13086851088) (lf 9002893903664964468772) (lf 1204359)) (node (lf 31338833158153) (lf 5771984912) (lf 31338833158153) (lf 31338833158153)) (node (lf 1053962173196812426) (lf 100063611879478) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 68727329415253) (lf 990907379560972370) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 11476787339) (lf 981891932693938220) (lf 127556503011396) (lf 11476787339)) (node (lf 855780147877691534) (lf 85767678918684) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 64327135158293) (lf 8053768268) (lf 64327135158293) (lf 64327135158293)) (node (lf 9445872513900345000124) (lf 9002839845076273135624) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 10182981059645553156100) (lf 1080966176089964602) (lf 8560226100085774745656) (lf 10182981059645553156100)) (node (lf 35737953558569) (lf 927833887852838952) (lf 35737953558569) (lf 35737953558569)) (node (lf 1925351) (lf 860285395295158292) (lf 1925351) (lf 1925351)) (node (lf 3227941) (lf 8117396131735627300876) (lf 3227941) (lf 3227941))) (node (node (lf 778273) (lf 1080983768276009050) (lf 9003002010946742485066) (lf 778273)) (node (lf 516143) (lf 95665565204526) (lf 516143) (lf 516143)) (node (lf 16040943819) (lf 14765514844) (lf 16040943819) (lf 16040943819)) (node (lf 3473751) (lf 9002839851673342902292) (lf 3473751) (lf 3473751)))) (node (node (node (lf 4630618117) (lf 878296495806578716) (lf 111061815083046) (lf 4630618117)) (node (lf 828755251310133384) (lf 138546787581968) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 1695823) (lf 1135009369000869946) (lf 1695823) (lf 1695823)) (node (lf 2023543) (lf 8117197971152999383048) (lf 2023543) (lf 2023543))) (node (node (lf 95118293049483) (lf 95668451065902) (lf 127557442535506) (lf 95118293049483)) (node (lf 133602945163411) (lf 774711498374479912) (lf 133602945163411) (lf 133602945163411)) (node (lf 121510733439131) (lf 1135039055815180400) (lf 121510733439131) (lf 121510733439131)) (node (lf 2056383) (lf 8117459179931387346952) (lf 2056383) (lf 2056383))) (node (node (lf 1515669) (lf 131952334995520) (lf 7674755365147364638780) (lf 1515669)) (node (lf 103916399648923) (lf 94563100688428) (lf 103916399648923) (lf 103916399648923)) (node (lf 1908965) (lf 860280998322323492) (lf 1908965) (lf 1908965)) (node (lf 3506479) (lf 8117477196528920117260) (lf 3506479) (lf 3506479))) (node (node (lf 1335331) (lf 1080949679992307728) (lf 1335331) (lf 1335331)) (node (lf 1663171) (lf 1135007169977434164) (lf 1663171) (lf 1663171)) (node (lf 138554170441900) (lf 1098983324385181746) (lf 138554170441900) (lf 138554170441900)) (node (lf 3211625) (lf 9002902902068126203924) (lf 3211625) (lf 3211625)))) (node (node (node (lf 2617319431) (lf 1080971123422527516) (lf 134151828045866) (lf 2617319431)) (node (lf 129205167038635) (lf 774704903586414620) (lf 129205167038635) (lf 129205167038635)) (node (lf 1071971074416623758) (lf 119852807913536) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 8389615723) (lf 7748371176069194350600) (lf 8389615723) (lf 8389615723))) (node (node (lf 11745222791) (lf 113260637044788) (lf 7748515314347014651954) (lf 11745222791)) (node (lf 33538930286629) (lf 92364614303784) (lf 33538930286629) (lf 33538930286629)) (node (lf 68725718605901) (lf 891817738707189768) (lf 68725718605901) (lf 68725718605901)) (node (lf 3187075) (lf 7674512144379207122956) (lf 3187075) (lf 3187075))) (node (node (lf 14698111115) (lf 138549404860488) (lf 8560181070686570725444) (lf 14698111115)) (node (lf 35738222026781) (lf 94563100786732) (lf 35738222026781) (lf 35738222026781)) (node (lf 16577798375) (lf 1098983323445657636) (lf 16577798375) (lf 16577798375)) (node (lf 3506497) (lf 7674584206371291693076) (lf 3506497) (lf 3506497))) (node (node (lf 125905692598437) (lf 94563637493776) (lf 125905692598437) (lf 125905692598437)) (node (lf 98530627489893313900199942) (lf 5637734452) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 8855513644349823500462) (lf 891816086688284732) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3424633) (lf 97867541135396) (lf 3424633) (lf 3424633)))) (node (node (node (lf 9740061023700435124228) (lf 92369916461096) (lf 120958627840056) (lf 9740061023700435124228)) (node (lf 103915460059277) (lf 819740902141902876) (lf 103915460059277) (lf 103915460059277)) (node (lf 50033618231379) (lf 8053751880) (lf 50033618231379) (lf 50033618231379)) (node (lf 14020102025499227619420) (lf 114358336749576) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 10403094675) (lf 100066497495094) (lf 8560136028093227171896) (lf 10403094675)) (node (lf 93696104730989123407855638) (lf 92364077531176) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 778319) (lf 9396019212) (lf 778319) (lf 778319)) (node (lf 3490065) (lf 101164465455116) (lf 3490065) (lf 3490065))) (node (node (lf 103914386186389) (lf 1080977171206242382) (lf 7748542346939895201862) (lf 103914386186389)) (node (lf 68723570810909) (lf 8855419034664868462636) (lf 68723570810909) (lf 68723570810909)) (node (lf 108807456308923179341512744) (lf 12819251250) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3391821) (lf 115458653700116) (lf 3391821) (lf 3391821))) (node (node (lf 127005338443943) (lf 102259682131984) (lf 127005338443943) (lf 127005338443943)) (node (lf 57729796874309) (lf 138546787287092) (lf 57729796874309) (lf 57729796874309)) (node (lf 1153054011731804368) (lf 936857580520210502) (lf 1153054011731804368) (lf 1153054011731804368)) (node (lf 3506559) (lf 8560090981101837107236) (lf 3506559) (lf 3506559))))) (node (node (node (node (lf 1335435) (lf 13086916624) (lf 8560226089090658467876) (lf 1335435)) (node (lf 10920940896786378440712) (lf 138546787221520) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 44535388921869) (lf 102259682181178) (lf 44535388921869) (lf 44535388921869)) (node (lf 68727329169461) (lf 1044956072647655516) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 13624500363) (lf 95668450787374) (lf 127556637229126) (lf 13624500363)) (node (lf 8781505959233624260750) (lf 927827290380402716) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 64327135043605) (lf 1135039055815114828) (lf 64327135043605) (lf 64327135043605)) (node (lf 1056863) (lf 8117414143935113560072) (lf 1056863) (lf 1056863))) (node (node (lf 1237015) (lf 10939334720) (lf 9003002001051137835064) (lf 1237015)) (node (lf 66524816023605) (lf 92367030485032) (lf 66524816023605) (lf 66524816023605)) (node (lf 1990891) (lf 882810540257738772) (lf 1990891) (lf 1990891)) (node (lf 3162407) (lf 7305793435686459179020) (lf 3162407) (lf 3162407))) (node (node (lf 188431) (lf 131952335061104) (lf 9003002015344788996178) (lf 188431)) (node (lf 11806208975238779568160) (lf 927837186387722286) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 15772246187) (lf 16376127604) (lf 15772246187) (lf 15772246187)) (node (lf 3473755) (lf 7674692292762348781588) (lf 3473755) (lf 3473755)))) (node (node (node (lf 9463472261) (lf 819744752848519196) (lf 134151559610406) (lf 9463472261)) (node (lf 1044936279962468488) (lf 756690504137375772) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 100949364644900102929465358) (lf 5637734464) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16577880247) (lf 6567707497755597504520) (lf 16577880247) (lf 16577880247))) (node (node (lf 94567463469188) (lf 1080959579020197934) (lf 134155988795496) (lf 94567463469188)) (node (lf 1089973376418857106) (lf 774711499716657192) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 120410684874907) (lf 738665112055087112) (lf 120410684874907) (lf 120410684874907)) (node (lf 1153058960071049406) (lf 8560226073697495678984) (lf 1153058960071049406) (lf 1153058960071049406))) (node (node (lf 1946378251) (lf 138551552344128) (lf 8117504244514963456060) (lf 1946378251)) (node (lf 138001394393243) (lf 1080958476085526572) (lf 138001394393243) (lf 138001394393243)) (node (lf 2007269) (lf 860288694903832612) (lf 2007269) (lf 2007269)) (node (lf 3424567) (lf 8117504218126684389388) (lf 3424567) (lf 3424567))) (node (node (lf 417827) (lf 92362466721808) (lf 417827) (lf 417827)) (node (lf 55531042086981) (lf 102260219002932) (lf 55531042086981) (lf 55531042086981)) (node (lf 7584210991) (lf 891817741928415288) (lf 7584210991) (lf 7584210991)) (node (lf 3408241) (lf 9002947938064399990804) (lf 3408241) (lf 3408241)))) (node (node (node (lf 10134560903) (lf 1135014318951071772) (lf 103366038880306) (lf 10134560903)) (node (lf 8633913990596238000266) (lf 783712102706954268) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 62127843434573) (lf 131949449314368) (lf 62127843434573) (lf 62127843434573)) (node (lf 16980599027) (lf 91268592222216) (lf 16980599027) (lf 16980599027))) (node (node (lf 44531361882121) (lf 119859854393396) (lf 8560181060790966075442) (lf 44531361882121)) (node (lf 64325255864357) (lf 92367030222888) (lf 64325255864357) (lf 64325255864357)) (node (lf 51132995575837) (lf 936853734980976648) (lf 51132995575837) (lf 51132995575837)) (node (lf 3350935) (lf 90169349013516) (lf 3350935) (lf 3350935))) (node (node (lf 18143888187405) (lf 13086916684) (lf 8117477227315245695044) (lf 18143888187405)) (node (lf 68723570860085) (lf 94563100852268) (lf 68723570860085) (lf 68723570860085)) (node (lf 16040911015) (lf 1044926379995160614) (lf 16040911015) (lf 16040911015)) (node (lf 3195205) (lf 9002749779680795328532) (lf 3195205) (lf 3195205))) (node (node (lf 1026913085091496068) (lf 100059182432272) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 127007486173319) (lf 8053653556) (lf 127007486173319) (lf 127007486173319)) (node (lf 1657395039200723048) (lf 891820484734795844) (lf 1657395039200723048) (lf 1657395039200723048)) (node (lf 3539321) (lf 108862657576996) (lf 3539321) (lf 3539321)))) (node (node (node (lf 11342520455) (lf 94568939159596) (lf 108864268189756) (lf 11342520455)) (node (lf 12684992677) (lf 8855274910680699322396) (lf 12684992677) (lf 12684992677)) (node (lf 102158438020455122562727954) (lf 8053768264) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 14020088513050675216444) (lf 134149546344456) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 14161207443) (lf 100066497855542) (lf 7674728341350577111096) (lf 14161207443)) (node (lf 101717107859607) (lf 1134999473396121640) (lf 101717107859607) (lf 101717107859607)) (node (lf 17181671632) (lf 882810539720867852) (lf 17181671632) (lf 17181671632)) (node (lf 3277077) (lf 111060070252556) (lf 3277077) (lf 3277077))) (node (node (lf 103914386137229) (lf 1135020368882270286) (lf 8560235114981610897478) (lf 103914386137229)) (node (lf 139100906021037) (lf 837765192095268910) (lf 139100906021037) (lf 139100906021037)) (node (lf 131957033582820) (lf 12819333180) (lf 131957033582820) (lf 131957033582820)) (node (lf 3408207) (lf 6789203541226405904404) (lf 3408207) (lf 3408207))) (node (node (lf 6715398561535624495238) (lf 131948912050192) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 12101532530700077023240) (lf 138546787582004) (lf 12101532530700077023240) (lf 12101532530700077023240)) (node (lf 7718199347) (lf 1044943978019749958) (lf 7718199347) (lf 7718199347)) (node (lf 92369915805712) (lf 7674674287159932289060) (lf 92369915805712) (lf 92369915805712)))))))
set_option maxRecDepth 524288 in
private def p31333 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xee424341ff838607fa1f3c3b507cd0c161cd830486130e6c18442c1838e0b0215dc1c705750afe0e382be84c3071413043e5876a0f921f0c3b507c10f8e1da83e2882b0edc20a4417876e105a245c3b9091546de1db91b687d30ed41f452c78a864a1a962c547244d49260e09248a40f071c90352c380964732960c04f0f114afe0558be8a57b172c2fb52bb80ca080a95cc177035d4ade01d83c4a56b48dc1e252b38a3218b23ccc7ad0f311cfe3ec873ea563093c1a352af829a061a956c1ff0402002c28681de8f9f18941e287630f9d4aae0778b50a5531c043e752a780ca4a8410152a58b42169c29452a382ae477a14ac6bf052a06ba1f4c06d0aca0fa2950c0d701a6009a1e2c3ab07894a7e7bc908702c23c1294ec66309da1a5a244c3b909114a6e0d98357253305040b65297892e45aa94ac5370b091c363ad870ca527051c32e8477095d4a463328348a51f484c0b543cf808a0f3a946c55b0b09390e2e385c50a5138de1cd812706091f5e3ec87d69c5f38bc71b816502ce389a71bce4302c238da720c55b0b0138be7208e2f02c63a7a945cfc722e612548cf4b51875600ec089923707891226308848895032d445468a8106aa296a944c14b016e061a8a4cfa5229212548974c25a1323df424a90b8891304142444b51984a2d6c1ab8b50a50f012414080c486970e641a55285834604ea941c13b2503068c0c5527f81f6122a93ec5630abe1afa157c1bf055d30961b0836d184949ee1dc80fb091149e624a91449eb719941a54f59a4f23d642468f5aa4f3126c24a9022986b31445538357186949de1dc8488a4eb153402c857924e701ec938c7b90dcb1eac372526f824e0c2a936d0a1215610e48594f319e623cec21c8f40a4d745648b1843922d1476e0e1855b04011cc68ed8730a4d30334147434d87320d32933c3990cca0d32932c14d0319498e361861b0cf50a761ce829c83c307042a381e0a4c314b42bc525f853249762e985cf0a510f061d583c0a4b706f4043824ca4b3281454880a916bd495e1fd852d078949560e082230612081a929c42b0852107c8af52519cda037c77b524fa06a085484b524d837a0234126524b838209f491f47638f561d8a924c54900a2077a923c0f100720ba424b91e9248b478c08947018f561c02921c04903b149060e3812501fa081428c82bca47f01240f0523d8a7e48ee348862ca4731a4c31752378eca1c0e3a68702a46b3b0c76484931d5948ce28b85190ce148c6085816ca45f16fc1cb80cd05191efe362865909ae19f42f187e70fd21efa916c6c70745469e05b91a700ca009a37dc7390df548ae14f809901b61052914c25104a6105a39cc7e10e71489e0e0804d03bd0bde1ca82f6a44b1b8c3af52238a7a0312910c0310785302e17d8c0aa43f009c8e382b70611487604a8412a437053c0a58412a4331d3c90bc7f30e611c1e3f487068cc3198432f852883bb3f8c81c820d1ced03160e081dc8183030400680c48407070c1015215812a1052605c1c31815484e0cd80e6a423050c25851dd81b64772907c095082d483632e81470661482e1cc866d0b8a1afa904c3990cde1afa1e6c04f0799481e3088105057948163008630a4070b5424f80ef0229480629781d0a3ff073c03c87e38e2a1b8e3f186e2a3fb016403d51fb8cca1afa8fcc21b039d47de36b875ca3eb144c28683e4a3e7060c27851f183720b9413281d28edf1dbc3f0875ca3df14c401d849f078d47b6307866f057d47ae24b80f1022947a629982e903a5479e1d885fb01e211fa8f2c11523c71c6437fc7bb0dfd47862e5829ca3bf198c26451d78a7a076a8e9c3b70b3e027c20a40f78cda0d2207ac0f701ea06ba772c02907963b948e980290502473e0e0854303c11f2e39c87e10f951c7e8e7871e9dcb00c4017802b0052475c77251dd8baa115214dc39d053546ee2ea8458a34f05d405b81af01ea070c05e802702ea469a391c1c723751b7e36f8722a3b71fcc3de47678fc21dba36bc6d70ecd473e3f087b48ef31f143bc47898766473a393c7e10e4d1dc63b487708db71b6c3c451d98a9a0f623dbc5790db31b643db46218af2141c31047698db21da2772cee507970ecc1e551d7806200ac0148efb23ab0ecc2a483cea3a700c40178fdca3a309fc77c51cf8a8a0f3a8e6c3b30a760f3214bc39d052d472e3f0871e8e770ecc1e647298e761f4439451c98382078237ac54f0af116e63e286f48b6b16e428785b4a38f04ac0948026a38b04940918026a387198c8e0c14f099146fe06680e8886302b42184c0b80da08121d2c391074918d607c82bc8c5f18d4288862e95df302c18f8311063a2bba605d1bf18160c4c57e51bf862a0c8457251bd86b630828ddc0f90c0e0af28dcc1a3031944468dc9103084644428dcc425085a43f28dbc14b029e105a878d0f1236e430c1679118a36f0b6c16190e4a1e3432c87882c9228546d60d2818ca3671264246911c839f06e40e751ab8386146415a82069fdb3fb48d591b320160b148694fed9fda0b6c16182d71ff146b68d682db05ae3faa8d9c2c905be3fba8d8cfdb05a6417a8d7c3b9076e0ecc897913b2292453421084a912c946ae8d58feda35e0b3c1728feca35f400c16590c4a35b3f64172907aa3573fec86082d321f146a603291a780d206ba8d2c0470239) (ReplayFast.packedGroup 6 0x4d4e5379355168227ac05481b106a22f3c366935326c7066c9a253618e3a1d929afc0cd048a039c91792170de14d5696985ab26a94d760d4813aa6b7197420284b0a6b3471c185535781a211029aacbfd14de4b4c1bf8bc302822f3c1a889eb26a729bc9a8d3150eae1c2c0d98be9015605bc26f8bf4a69f49a4073534d8cde13329a4c5a90a514cb60938308a5a70e3c96986d314de2ffc5f4932d25be0d4447488e5179e0e2436381b313d602ac9a4934b819a4d129a4cb890b964d0c0d481a5049e0a640fb85a30b5214a433482950c160d3a9a3c04701794d161d2930f01cd4d062df9340a687093c14d52d397fa2fa45ff86c514de138c9968351179e4c549a087510d464b4a9a0d31525f2178a99fc79b0e094cf60ac84caa62f19f43f7c70d0fdd4c462358bdea61b051c32e8332a5b34b6407352fb828e12c2909d21302dd4b7e98b8adf06a21b4c99692df179e4c344f5933114de13fc26792faa61b11c44f58bdf17de01d40da80cf261a03a296fd3170da60d445ff9311179e1b1c96f84ff099e13ac5fd865913d606d499dc3a526734b4c3a853378ab6080a99ac54107914c46996931715be0d4423889eb17be2fbc03a80cf179e1b1c0da9310a6674c3c1d2533189de13fa997c69509fd4cb65f48bdf08d627aa995c54303b54ca60a784caa64f15941f353258cb212c2991c46917bd4c862de8beea63f056433784caa62f2ff456f835117d22f7c234856f179e17843e48759262d4c763e185e0a6370ccc2f3c243053517862f3869d0bc14c6626e8bf4a62f4c4c0da89eaa62b06cc989c6cd07494c461d280e9261f1bdc3ab530d8de216e43be8755074a1a74985c44126130f445fc53078086077a982c5ab17f94c0e29c8584a6031f0c2f252ffa12a10a478252fd8cc6132a97dc1b109d22fa45fd80ab028605bc38485b917be01d423580eaa5f31d643e452f780864ac297ac12d035d4bce32d867c87ff0f441ff52f1877a101484752ef80be020a96fca6f17be2ffc5e7838f07121b1c0d992dea5db050c32c8477095d4b7e1a883a50eae1bdc96f89eb25da11ac5f452ed87b603a45c480c7019e093c975c29b0baa2fba974c77d0de14b9e2e5829aa5cb175414d52e38b860a3a970c5590b094b7e56f807513d54b7629d83c8a5b703a493485e4a5b316e438452d78db61d8296ac2151fd14b4e3dd867ca5a3003c93b52cf819e2fba387c7630e1d4b3602692b18a7a077a953c14f17f5017e02e805f035d0026004870ea52714dc2c0527583421ec2937c0e70bc649a637c87c88f9f14c43e747cd8cb21f3292fc0cf01d1495e2e485f6a4ab010c0ec5247815a2fa2920cfdd0a623faa916c4931edd48ae2e58298a453041430882bea443002c00b811ca43f1eec34051a7808e469a14ac39d0529484692a8202a4070e6c90f46218a561882900c39b24dd47c61ce925ea3d30fd493a51d9876e48aa8dfc1c3254d1fde1cc92b08feb13cc94947f38062495a3f8c39724d11fa609392408fcf0e4491647e18372491a3ecc3ab24411f461db92288f9b13cc90847c5875a47623d6c03923d11eae29991f08f4306e4900475b8076480a155c1bf055507360dc81cc874f0e441d3428d872e0a32126c1bd0499103e1d7840e87b706d48df43d5875a0f521cac3ad07b50be61ca82f883e306ec0f841ef837607ba147c397051d10361d7840c83a306e40e841d38372074a158c1bf05610ab60df82ac87470e441d143a187220e821cfc391073d0f0e1d583c2878f0eac1e343d7875a0f5a1ecc3ad07b10f761d683dc88f70ec423d44818762120223ec3b108f912c627984b0887f13dc21f47598eb61d62392c75b0e491be63ad86f883431eb40d0470b8f5a1c2a3bdc7ad0ef51e0e3d687828ed71eb43d046f78f5a1bda3a6c7ad0ed51d2e3a6874a8e3b1d3438e46ef8e9a1bba373c74d0dcd00263d580088ddb1eac376478b8f561e2a3e1c7c50f851e063e287808e6b1f1439a472f8f8a1cba3cac7d90f291eee3f487e68f3b1fa43ce478f8fd21e3a3bbc7e90eed1d0e3f487428e5b1fa439647af8fe61eba36ec7f30db91e6e3f9879a8efb1fcc3be47418fe61d0239ec7f30e791ece3dd87cc8f4f1eec3d346eb8fa21baa285c7e10a151b563f086d48f0b1f843c246a98fea1aa23d8c7f70d511ebe3f886a88a171ebc28547118f66142a387c7b10a15068638881a08dbb1c3c0d040098dba002236ac6d500110cc61c9833086670e4c19944af89e612ba251c4f50945129627a84a4887b13dc21e444189ee1102205c3af081511fe1d8847ea5230e6494843cf87660f3a7adc3991eb549fe1dc927e98171594605523f838248fa921c1c1248549362c6924ca4370edc90d521d876e4872907c3b7241d47be1d591eea3db071c8f6520d872648328ebc1c123ad48561db9214879b0ecc1e651e1873a4782965c04b0e7503de1cc80f6a38713b48e152c9809e0f2a14cc39d05310a7e1ce829e83bf07040ef41d9838207620edc1c103b509660e2825884bb071412e425b838a096a1e4c3b3079110661db841888270edc2094411876e104231ac1c70c690c1e1cd830686170e6c185430d87360c32242c3b909090d3e1cc834e86930e641a4434787320d1a102c1c3040908060e18200840f070c103425f838a097a15cc1c705710af60e382bc890f)) (q (ReplayFast.packedGroup 6 0x420c1b68a6f06aa2f0c0a6836f17fe499c3fb8595012602fc0148049007e012c0238fe31cee42447ba85b30a6a14dc29f90b121660fec10d87a1093e2e269b083c48fef031c5a092471e011dde4f592bf179e031c06488e911ca420c5ef80b917d24bac5ff835917861ddc5c487f725be13ac06d8bfb17de487420290a28eef031c9758bff0d8e028c9b693390de61ddc9af8bfd0da613fc26781811eea2fd431790b3093e10d25efcbcf018e2f7c975c6d126612f7e06380c9210623a44728bff0d8e0d645e1814d2702061c5c48be917ea4bac2d483cd21220ef45ef52eb81922ff42df85e30f7a485c9178243050a0d342a1866d0b5d4afe5378bcf13d64db406380c921060dc41ab8bff17864afc05192eb1712093c93381a5053616ec2e585d517fa2fbc36680cf24dd4bae4f58a6f179e0324063908306e22ffc95f80a326ca4c1295fc0c714de4afc78042b38566009a969c14125a54ba60a4814b004d4b6e0a881aea5a70d9496952a786aa4c623b6c6f90ed91dfe3ce877e9dcb1ef42f147c98ade01d496d4431829a499a153c65b06b219f2063c9eb26da4ba45e782a71682031c2388be917be2fbc05680cf01ce1bc4379877d0eee10c42f38bff1dca4c2421e45e78d8e0dbc98c4431899e13ac5fd84050861031e1538b4101922f3c97489eb26da23a44728bfd0f921b349b5839d254e4bac063930b17fe179c1aa8bc3029a499c0c581af0126011c8e245e7a6da0e949a28751019e1cb45f7826d0baa179a985c6730b694bae27785b4a54f03245e78ef906aa0dbc5e18bff243713bc93242a781922f3c97489eb26da23a447292a708e22f7c5f780cf054e028c05c80e70de21df490d92eb17121fdc5e1935525e31b1c1ac93448fef05343fb92df031603e495052eb8b864c2a90dcbef17be2fa42758bfb243a2fd41e592f0854f4a9c2388bef17be2fa497489eb01920a9c0c7818d25d64b2490d92cf9e0a3bec2108efe854f03245e7936d11d2239426784eb09de2fec5ff86c7259e2e249c08bc306b20a9a975c18f031a4b2490d8adea59f033c26784eb17f62fd49be8405077a1dfc3bb842ea54f2f3c4f5936d17fa1f2436692a725d609ec063829b0b761754967926ea6431df421f52eba5d227ac0648bcf17fa4db43e492a725d62ffc2778f05031e06345f492c91df6108477f85a5236d4bae366936d01924cf406392df17860d649a280cf04f64baa063c0c701b64c84937533d819223a44728ef927024cf2953c9eb26da1f245fe80c9179e4ba447488e501462fa49c08bc3254e2ffc277818f236a0634964814f15be486c3e892e4a54f1b34064865b06b24cec26784d7254d4e060a687f7049e4b7c0c380f9050a0134950537f848a413a9bec40526f7170c21f53798cd20d2c9bbc60b0d7d4dd62e1828ca6e701348e453718db21c5296fc14d25bd4dbe01b80b4a6db06d45e747c993d62e245fe8bcf0d9a1f245a0935f26d7491c4f547c997fa2e245e786cd13d64d7c9748b890192028c3e48bff09de06340c785a517d24b248db8adf95be10b4212908e95bf425421190a68f932ff40648bcf0d9a16fc4f580cd25d219cc2f187c70f7a1f2437b92170eb203a491787f1074a0e9c108824306b22b7c1428bc303ae05342d7866d06994cf61ac8bc2a54f4a9c0c652e997d229bc4f592e917fa11c45f789eb019e03245e78a6f17d202ac0d880e70b721d549a88bff267a2f0c1ab8ef90b56030299ec1b101922f3c06780ab01ce16e43aa935117fe1bc43be933d0d3a16ec2e1934517120db45a09369849e4d0c0d29266a6cf05041ab816ea6a30dc436383a4a5d302ac9a880ab26ca2e240648bcf03620db41ab837116822f0c5ff824f24ce06949a185bb0baa2fbc067933d25d2039a9a8cbcf0d9a06c49a2819b26a14d965e786cd03624d7e06685bf24dd4d562d58bfea67303340735323809a04ea96fc24f26861ad41a652d38cb60cca5fcc6d309fd2ed62ca825a819327ac98880c891cf1b1c99d40c993d6032496983510da62f3c0da8bb509fe4cc426788e6976b2f3c0da80c925a611c45f48bef019e2ed45fc869d0d8e2ffc1c18b41015a039c378877d087e3b96201840517f6198c9944bf9819211c45f780cf17d22f3c969835126322d045fc838317fd2fe61a88bcf01922fa42388bef019e4c645a08bb51dca0c3c06492df17de2f7c5f48bf517f213741de83d1264609fc2d4823907920fa48aa53238afa15ec1e483e122a94c660da80ad26893b961a88bcf036a1f9c9698be906fa2f0c32d87510f764c625dacbcf036a4b4c1a884cf09de239e2758bff17f6238e36382a7874a196499c40cb8236046401340c997fa2fa499189eb17d22ff496992df04120d4447388e326aa0e041c18bcf17862d0436681b5015a4c4c9af93450eae1d3c3a887551712031c0cd80cb0192033c37b87410e5a1f0c5f780eb04da09bc2f185e10baa3b9412187a10d460a7c389833103e61b541538bb4a6ab2fa45fe835117fe1b145e781b526261d443aa87bb0f86178c3519319a63219f299ec66526794d4e02583ca8b9f0a5c14e85cf04bd4b4e4f592d326234c445f452d3a6a62ff49698a6f26aa2d044f580a903620d445f480c11e0211c45f780cf01ce1bc42dc877d0eaa2f3c1c283a50cca1a7499ec43f080610145fd84e92679) (ReplayFast.packedGroup 6 0x31c6b28ccb00b23742665cced0c8a332a6b2c03d278208240e8871b0ec60f146b28dcf093e04d468d4d65818e19146cf4cd39bda37c46d28cd3045236ec680c645018d06e66c18d011a3a06e4a068d86837306e41f68d9a837318546b2839b1be648ec0dc820904324f041938ccaa47700e429f839b073a33a49e080610412081c0e885190e361d8c1e2849b0c661a3c70f4df381de37cc5a8849b27d2387a6dcc039042e4e92680cd1d1b0636e46808d9b1be70fbc02c803d1ba3086c9d24d0180e218546b2803d1a3a50346ff8d2304360fec0e8871b0ec60f0c6808d6d026e14fca06839b073a37246ea86910c66090428c82009b930e641958bba9a034fe413d94271a02108c6f94db9a81a366c6c38d830372082410c93c11996336e09b8cb883730fb4a19803d075614fc0dc86b7034e0e6c1ce81d10e261c6c36b8763078618bc318868f0a3217e428f8605040e142c2648055002a01841ec8417080e336a6d2c21b005e0fd402c93a49b47147c3164d1da87a34746a18da528820b2c6f893ef1ba1347668e8d389acf181493d4d1d873200f4a228d6505960b441628da3247636e468e838704c609e414181cf0e361bb41cc838704c60e240ae8d13030604dc6e48d6719f610b438b4db98d2234766dc81371a3908a611493c0a47734d409b8dce9b470e6c1ce820904024f0428685191b46389410d8cec9b47368c91d8dda9b47086c6614d65a87a50346db94371b663594104821b2782331a6b2cd65007a511c0e74d658732098c9fc8d6504ca4f2c6d1544787da14fc38d8763078a18c431786050d1e36b42468daea88b50f41698d76a8870e6c19354419a860b4c6d24575a6e215d29edc7150db24f6aa1fcb8903a150f61cc839b073a50ee15d82b90a32005c103543787320e6ca1b543987320e6c6f893f51b4950de6d493f51c0550d604982608167021c0595433a81a0e6c1ce854b0a9a081c0308cd6a863508c1e1542f80b2507aa16c059284550aea1187f2a8530164a08542787320e74a12c59f013e0982a11c7650dce01eaa10d411039d507e372807aa83b4dc42bb541b80161ceaa0cc58d0819505e1119226a82b1b5438981d0a8270e6c1ce91db045635eaa08c7e300f5503e38986d70f891e2e3c5871aa81b0e6c1ce940b8aca01b410351e380720b748f154098b26483aa03c01501790f562a683d4a80b018c1f354038a8a0f22a00c6050c554ffe1cc839b27fb041430882c0a7f7164c2d751cd809e47329efc399073a4f7a8eac05123a94fe61cc839d17694aa608992a90c494fde0d5813aa7eb181c15d53f38a860a0491f53f186ae2f1238bc08701691bae3758716a7df1a4431753ed8a7218c29f5c18123494fa6347862ea7cf18149f2c68f0c654f8e5328a6306b229c29f0c69507114f7e0498258a3c7044c8f187a0872b01641ca53d381e24f4a9eec03927a14f6e1f6854d24c14f6609a8236a7af15641f353d58a8a0f3a9e9c0390a664f4692281d0a79f19cc0ae8388a79b17f431253cb8d220e1a9e4c53b079d4f1e302927ea78b010c9e1c54703bd4f061cd839d00c207fa9dfc5bf0bc54ef61b587e6a7770e4c32d87aea7734ee45e3835917754ee61af836b18394ede3669345836a4d129dad361039d4ece0e281c305314dde307937697eb009c9508bf4a76302ac0d8816ea75f151496553ad85360a7412981f70a51191e31c8646a75716fc23785e4a75316542d7537b81a24dea9d3c02f042e14cc16f93a580f61f8c0e853a380ae00c403d922507814c3e0ac866f099104fe98783a6814b029409f816ea743190418647458e7e1d125fec4e317f94e7e84f83ef212d4e7610b8fe8a73714d41e24bfd86ca2ff2353ce6d20f2086c7ec45dd8fae1f0c32786a70bb94e6631c864aa72f040c07f81aea6771b1c32c84d726754e561cc814d035d4e4e27584fea72305341a6538f8baa036c22b538d84ce34e29c5cfdb1df2099c82752bf82424afa9c4c355261b09149865387a6123fb29c1c33327060e929c2c33327071d0c3a8472f81261cae2ca825c88630e04218426d848a0d54136872b0e5e485c3aa828d0d3a0e929c0c14d1eb527d618889f4a6f3181c318536d836a48bc36692170e9e0e9a9afc14309aa48c25ffc65d17fd3b96055935e8b131ebc77245878b0e14342c4521383621bdc38592128fa317545f480db053a1f440fa81f726d70f9c22c53658a7e18b29aac05703e14cf623992e58baa4b92998c279262f2fa4239531188e613fa33ec6590cf904a60948304a6170a8c906530981f20ae2982c3b9076e131a972c0db05392ffe122922f17fe0cca96fc60724794afe31e82f6a54b054c0d752478fde05ba3a4c70b0e912ffe3a1873297fb050432d931702dd2fee02380ba97eb094414d44af828612ba5f7c1f305320a5c35c81a906152fa606d92e497bf02cc5e7c6ef0ec927ae36c875e818f031c4f5466d8cda095c1a64bc387324de2022c0450795031e98880c69683053c275818c94df04d47ba48e98a1e147c31848e58a8e076a159c25505651fde02191ce89631dac2584777874a05bc064c70b0ead031e4f580c7019223a44728bcf0eee2d046c7908306da0dbc1aa8a6f17fe2f0c0a6866524ce3d6c3fb80930b2a09745ef85cb0d9e17dc35f860b0aae4a925efc0c70eee2d045e789eb0192))) (q (q (ReplayFast.packedGroup 6 0x34461cc8185197b1a4c1c44b7f8bfe11fa388cd7f1a7208d40d38d1119fe33e46778187007a14d41658dad03a61c4c38d871d0e021c420f6c05503760e641ce81ec8e2303bc1d58ddb1c1a38545bf832b0e2233ca5bfc3ab00aa06ec1cc839d16fe07ac36a808519791c4602a81bb07320e741548357170207b60f681eb0e221b542c5808504c13856077810c9c1b0e645988b3306ae29326d6c26304ca4fe46794d119a7208d46888d829adf14fc2c985b69a230e646b78dad1a2e0b2c5df832b1a2136b629a803d07320b8c5df8bcb06aa0d5c0e9871b0e02045a6b7cd6f1b59380e1fd807a9b5b345c24f8db7092a36b4302849b045236ba6eac05700f535be7018d11092a127c24d8d6e9aeb1c6c380810c9ae30d645994d6f9baa35d46b78d711c1714fc9f34d119baa3442701c2cb06560e645de83bd177537fe3ac87de9bf30dc45a94df589522fc26f9c2830709338e1cc8ce29be31c0c0894de78a1e368a6edc39907362ea45d5835714c1338e3488ce29b8f0e6c5d84d65836a4bc236fc6df0ec935362ac94049503141c1574235846a2a0469c4ce385060e1a65cc27327bd2a069f98cf48763191454042a187f62d4211ac2a1046a14d42999438846b360c68f83b119ea344c6cd93ff046a125424f8d691c3908d601e82351972338c17481d10e361c046a6815d022d356600a80be9a9b0e641cd8ddd0571338e65c803d1a9a4f441cc839b05ba376a65cccb900a908d66b2839b064e0ba401e93ff041208d40e88d590e36338c3b183c507f20fbc7068dc71bf135360768d4c9bb74fd46e74d5985d235640e84dc78ab206fe29b81be9ad30e641cd93f49acb0e641cd8d689ab3125c078924480ef015c03b4d1f87320e6c9844cb9841635ea1d8c39907364c241d846258c8a18921d8c3b127fe0e641cd8d1f1a5632e42498d64997300f41d58055041e356465c805707f650aa6acc399073635646b2d3f51a6935669ff8d2b0bf6359409c8d589acb00f402a820f0f421c643d986250c8a04e468d4d1f876200f41d58055041e4ffc1cc839b1bb61e8438d87190e021d8c3d98d1f093e1fcc6b28ce30272044c6e380ed0c8a0b042fc86249a3f0e641cd8d1f27ea342a68fc03d00aa083c3d0871b0e02347c6f3839907360e7404982610a3e0aea6f3d3ff07320e6c6b78d7501e212543038115058237860ae8ddd801e007405e4d1f807a015410787a127fe0e641cd8d1f27ea387268fc0550a9e0e641cd80f1092a0aec2fc86071a3d376e1cc839b05d235a615d86071b3d347e1d5805503761c4c3c2850b08fe163425394091c150ec6150839907360ec4984943905d2347a1d8d3ff1bce0ec467f80550a9e083c15081bb07320e6c1ce82b926120aeca1c80ed003a347c2fc851f0072125c13087a11ad21c4c3c2850b08fe163425394091bc137561cc839d0b2a50d26e4c3ed1b0d36ce1fa91fc9b5301e493885769a0733cca138d028ee315342bb440d8ee210326b9c60524ed35b629c873a9acb03c40894d5985be0ba468d4cbd87320e74660440783a24d841e141b987de0fe46fa40559ab20e6c1ce93350372476c113822d2826360c02a803d006232f202ac39b073a476c1138d3900aa0b14a1e8d7680ab14d41cd839d0ab6081c02a91db041208b4a0684069a9b03c41cc839b27fe0b043038e1c9a8f14e434994009a7b03bc0788d3d27fe3532674c1810179333e16f81d0998f00c41e2922500f1101e0e8871b0dca101c6614cc1850a1654130440780f60fbc6c341bf8be215fa0dcd3351ab206e40df8dc9044635ea0dfc1c307360e740df92ac83af08740189422837f50346a38d9b1b0636cc6b9943d037e331c13a827f1982359466741bf9ae650f4a068d471b36360c6d981bf1b5209d413f8d6d1aca37520dfd43d1aee360c6748d471b3608246b981d7037e0a04018940d1b6637741e183c51bb6101c6f84ddd806250b2203c0590a9a00c41d586310bf2181403d8d050dc2123436b850b07b2101c21b8ddc9be3342c6f6c64523d1376e02c854d006250346d98ddb24c215dc322807b0dc21b9c36b876507b20f0c21b845f085a108c6ee8e1509f2388a6eec39b073a18c431785190a3e081c00a84150d1e38126edc0311ba350bc3dc4dc983860e6c1ce92ac9b670fb41fd8cd69ae7351c2a18d729b4b145c2db4d739ae6088c8e481ab264535ce1cd839d03fe002c0624ce99b4a36cc6748d731b7f09d49fc4db383860e6c1ce8223255933a66d28ded0a623894a068dff1a8e33a41f783991b9650f46d98d651bb609fc9e54da58a5a360a6b2c2c31b91351e11293c083734cd40dc8d439a8e14bc2968d429a8f37b429a8d5283734cd40dc8d589a83145c2d74d378a7e18ac28f85ae9a470e641cd80f9058134369df87310fe1334e18b8c169997164c90a42298a7e4f920dccd1d0372350c1148d1d0a7e50346a38d431aa60fb4a1e8d3d07320e6c1ce86310c5e146428f8691040e350400a8dc904c234da114d40d1a8e354c1f6943d1a7a355c06386451a7e04dc66d8d0c83733474a0681b9199637fc6ee8e03281a50f46d480c70c8a36fc114813719ae348c1fd8cda9997334c6658d9a99b7127c9554ccb999608a466d4ced807a4f6c0e84cdb87da00f41cd83270412074438d86e50ec60f148fe8ced093e336a665c3ed007a) (ReplayFast.packedGroup 6 0x1340ec545f81de517aa41c01504b94eb6288850d05f62e4400b82c0a34f070c8d344b18d8e12c2150c52d05412fd69d98bf4a40749749d64ea98a4a480a312c52b0c49350e0da8ea8800f08d40034077842201da0f4c2d303d134766a18d1ca3c708748f14d0d8b7e3432676c52d19d94d063669340a69706d49a551d9873a4762a34c10128d14c0629a9300a87314bca1c544f8072513a993c037264d5176296945c9b5b0e646d64d118066344291dc03724754df6068937ca6b7051c9ad5339836a4ce2976c4d525d94ab60e092aca8ef14d4a41422d845a51da759c12b1d6547e601791f8971b08545c6535183664d423f9c3ab0fe5488e02192228e5f09ec3975483807a0f0aa40d4812906246c1ab885ca9070d641b88840a903240c49e836510854f9629693e4a8ff14d424d9300a8fb12cc20b45cf8b9e0962a3dc04d03060472a3cc0f5023951de29c928ca8eb15542ab86bea8e718ec17b5471846e14f411f546f89d62fe2a36c093011e0a6a911c23324454e7628d85130afd466e03583e2a2f3068c0c451678aba0f9275cc067035d3ace0fc830a9d5f08749ce4ea9873e48643f84ea59d4a3aa48bc83f51d713aa67528eb31d520fc47574ea59d4a45e48b38eb89d4b3acc7525167a2f20ff48a84eb99d72459a8bcc3f922f1438687083ed07d6466a870d18707ee45ea7dbcfb705a20ba48724fb79f7e0b4c7c34f859f0a0b4c1688fb69f0b3e1417490e0a5ef4bdc87582e91f114bde16982d11f9145e61fd83ef22f13ae61fe83f322ad3ace75c8ebf07da3aca75cc3f707d63ae26e5c23325ed33fe02a820f0416372a003c00719fd51ae02a820d198551a60d39467a6ee0afaa32c1c3076a159433045cd8b9a14a2a31c09d0976105a980c03d26015186049825e8963135c32c867d26761fb40c884b0a63704f40d2931aa6cf06cc9b352d9836602a406792d926cd517e2fe82aea8bb0fb495b545b84f602faa2cc0ef05a22d42a2bc7d70c9551563038b46a8a7181c31651e5807247940e85451a46e0452a27c2dd03a151361128082a89714440ef54498a8e18c2a23c695071d51161118e3ea88303e408e4db9843614bc16e91e3000a36e25fdc17f17f550fe1708d00a87b08949e2543984360742a1bc039022550460179410a86b147c28885b6a86700f4a1f542d81f250ae0bf91a49a0f12342108d06a74b015c9d2541585f60aeaa09c2bd069d4fd630e8cb0a7cf1d9437780b287b310e41ec4bcf878e2f3c05a53e587f61f620f7c54f00ae08540f751f98a5e47e29edc52f039d075e1fd81d6a7a3165412f4479979e0f0a1e9c47907a61b529e5c5950b612dfe2548b7ea783181c9bac0f9057d0aae29a82aa87b3016c2a983d8a6c709f491f4da58a1a3692993c423078d4c8e1e5800f090d4c061e3936105554bc628f848a9be337c43b252cf826a08fa955c607057d49863eb864ea47f151c91f5245807a4ed41e3523b885a0f1a912c0d126e9486e02681e0a3f748dc08751eb8d9a16f40da8467074e4c043aa51e98a86489a8edc0fb090d392e2a193069c7f09fc9954e3b85d20742712c27f1c47150c9b94e1f8b26104270ec06307c51dde271846d015606c4362837126c61dda70bc66f02b20d32706c283018137d656f92ce9be73b3c7b984231edd36de0e181c1047136be03693269b5b1b3c8fd46fb8df60ac24f5c9eb0aed34d69cb92769a6334c416982d51c7534c671f82e91c9534ae2f885af0a2e06fa0e9c2e504d6074a68bc6951a093446173816123d5342633184c49a0f12a46464d058b2a09e42db4d038b2a16ca67ec593082933ce2cf841699df04c40d74ce3829e133265ec00500f530062a683f500b20f625c8c2fb04092e362a79354968f0bec15e47ad9be21e32388c50f0a1a110c1f282ad802a1052155c03d03a50aa61c0921a84ef011c08e801d0185001e67c8007058a09da0f5d2d7078d001e0038cfd0552341c1558d0303d6359c68241eb891a03cc0f542ab9a0e1adc0d3840309964f1c682848d1be90aa61cc81831979001e09b8dad007a14d40e987130e4e1ce40038cf32396015467d82ed04160aa415785f90bfe49ec68242a9838a015400280f303e234142a5854f0772181468485390b2a14a2003c0550656001c1768277826e33ea003c2ad05561424003824c848f1b2c1d18dff0c9500260048d8283db007405f41e98a6617f40e882af0e721c4a004c7111a7208d40048cef03d208d467c824719e603bc1688535007a0eac02a839907360e745d88bbf170e0aa40f281d10e261c740f6424781de0b440f481eb80aa0e641cd839d17622efc0f58b8683d3126c24f8d072472342a004c00903d2345c24d849f1b5e34446db41e9801207a4123849b093212346988d35049634aa123c00903d2344c24a849f048e388c70f8e17049714e4124c6050c61091e24f8d111b3d07a66898055041e14d401e82d101de074438d870103d2057408641e9873237ca0f3c1b30eed00260048d6104ee4f7a004cd7719c6344c5c6800919c6367a004c0ef0a6a00f41d5805503760e641ce85fd04961eb40e88263168e079c0f481e51722091c1248008849703bc92241eb849607aa5c6c2d305a234d20f5c535007a0eac0dd81e503d650525a3c39907360e746008b8d048a2d1a6b7c691050635ba5bfc0f316fd)) (q (ReplayFast.packedGroup 6 0x4244aab8e70969b2d34aab83eb1ce52d365a68e76aaaf0fcc1fc908caaab1554949554baa9639dc85883fb2121552eaa583f707fa39c2aa5ce7d07f2425a9cfd39f1cfa39cc1f68e70a73f4e7c1fa83fb21191d1e1ab8746a7a743fc74983fb222d45ee01d849f0f9d427e308917a983b125c9e94b4d87de426a53dca7b150a2d541b08c1c95572aacaa5909707d6427a555d09121360fb48584a9f955611a42318a9e95572a9422e8aaa94f729ec1b68357169929ee529835514f51d1e0a081e687e344241fb83f121f51cd69c482450e8e1cd491255538d7a4e5e9cb8486aaa315ac2f24fc19f82124c7d6554f8d9a0e9a375c5350dd5553678386451e11178e36685e28763420c85990b1076241ca916d22d1eed552e1f883f721193cbe1f78f2e8bbf1b342ef5549a5f24c4a059c2670165538694894e11eb544e689c8427083a449289cd139083644aaaa3c0fb0c25551609c823aaa8707540408240a43f0dac90f94b0aa2314fca29510f8846443a2ccc597088a1042130c6bd0b320984a888097035d51cea39819983320cc2aa0c35f183d487e271921eaa7f1014799553d838a07041424a0394060ddc4f0553b80b607c2a9cc35d06be2a3a994c4eb265154de01f80bcaa6b090417f823aa77b186c36181b5063e4ef46ffcdff273154ce8b484f922e5526e1718fbe8fa71f4ca4d55318b1e16ba606cbd1062a3032a97c5ad0a5154b6120823900fe081a8bdc10509153a5e74b83ef220d3b068b4917b07de3b025c7c46f08d6313a500c31f06322df24fac311171d27be4fa89ef140127d64fa831f0632277a4fac9f5018d54ae31d83192929528e02d94a2aa53186c30e8a2c94ff17a453f49ed93da0dac1b889ac93db26ec1b489ecaa4f1c2c0b8552583660da4a4a55238022007c05e54078016501aa90c3ed0ee1547e1f68f54aa3b10842168f38aa3714fc2d75519845e0894185551181365442a8bc2e911b154562b58f5caa271b2c1d150cba1ca0b2c8104c23a00a432c16991429517181c15e4a6d94da2f34611835d151552563659494a3ff00bc8ff55118b320982a87c55d07c1431616690c4aa1b43e47c682d521813aa67598ea8a91f2484494845d124923e636583a30ea61f5ca47864f0c7223e2541c35306d20dac541550b863e303a5e0c6cb0d9a320a53fc53729a929b653f8a6d06ae2f0253fc36906a629fa55ac36906d62ad2a84c6bd0d6a1abca7b55078b2e1052a82d17323460fb48c25503a3060fbc8b855018122023c0d7433782020cdc15c54ff80ce0f92220c63907a2110425254fd85464afaa7dc605098953e604d81aea9ef49f410354db8c72536aa7ac175018553ce15f830ca9e307140e389332942240aa77c11f06194d7e1b4935ea92f1574a4b54ed8aaa160aa75c01907c953a672e817307e63d52a58c1b306d20e8a870d0e1296153460d983710fce37fca6854e78a32147c2eb46a989ee4d6c32e86a8949f293c52683571661293e1b48353149d53963168feca9c70c24183812b040553860aa825ca9bf0da45aa416d89c205b2918c14106ba48c2a6ec1c3038e0c1aa6dd3bb0cb60d94a6cc7e50cf51aa63ce86a8a9af3e5427c8f90a9ab15542bf54d38b1e16ca2e6c5d10b99534636186190c95533e1bb8a509f5f15ac1de8faea99b07d40375019838e0ee430885288d3713bc34b4651a0320fbc80a464d8ca21a6c32654cb8c72193a9b3c0af26cd53260a78188a98f0d6432d86190cf551ee07c947aa98b03740d754c3812e0972a60cc8518f218745f04f858c3a2faa3bfd35b0efe4df23f7c6c31f0905b633d87ef02d952fe30f80c68d431f5c3dd86a0a97b137430f86808d43186c3505109a22e44241f690fea3cb03c48f250e1a1c245d41f891589f0b1864a528f85273110062b88400a94b1b0c30c94a489db13b499454bb8156294a5b3c46508d62d9aa5cc01d002e0372a5bc1831cb94bde09084a29f6f07cc11c4f5da5ee3d74a5b902c9cbb3edc8108f5705aa3fd20b9c1731cb91a8633c86a10c9552de16a82e91fed52d6268840522bd52ce1de84df1e4d52c68709168a95f0f448aa54ad83460c32a55c4cb098a054c93b54a9877a137c21a4f858f761f527aed2f71eb93d567c28f548883067c220500d87f60fd480654a7807a0f1a03cc05900f21dc2a52c4dd0d01487e90f8750a947154c1ee547782b205442455247847604e411c4e45807a0742375c03d0dd534c60d983710fcd1bae9da9476816700d405986eb039d19f60a192470cf905ce0e48d311c8a0b44745417182e206440b94ac181562b0280dc2e9093e4c027f9d49900da17548b349ef93de0c544f0406980d208127aad01b1eaa0b547f954a182b20d3aa4cc06d04051c7e034949883df153c0f7871f0aed39766988e5ca7eb186c9fa549f9d763b2c1f68eb0a93b01ac1f3549b8d86186c3255271a4e22d241888b5a8dbf1b7ca2e549985fe0812a4bc44900da0f92a4ac3a324c349843a95271862a0c7c5a24079a4e201e20c2c1850181524e9cb848aa92311148e9548f8c76193aa46c7d70f81340616d8d009ae335c45a9d48d06d60d4c5a9548d96960d7c5ae548b812602fa13bc18104ed35c65a18d711661522601f80bea90f111490a4ac7958e2adc1b58abc80fb4f9401887650dce01f2a42c06307c927ae4f583c283b3) (q (ReplayFast.packedGroup 6 0x28baaf7c5932bdb027420b55eb813251f2af4c4b328fa147c24255e78b2614a2674c04719d1579601b840b0ede0f0aaf1c5690bed578627b84f3011a163420755df8a2e16ca312c2e10c49333e10c8cce881713dc279840aabbb04d469952d789260f1496b95db89e613d42fd847aabb3025401355d7811e025422a43d589ee13d41ea55d58432513a205c0890815574e96b95ceaba3058c27355cf89e613d4078847c828b01641eb408b8e4e022c12681450da952ee2ff82aea89b09d439541d780ae075a028c0510a9247229a4c043201b0184a264ff18b464d22679c09f19e507b600781ec9f07004400f80be9ea746a41034f0b9ea60ba41698f829dd34d4c96481889cb7396c4e780af1359396e05580ad1499394e05694ba9ca33ba41698f0a8ca3394480686509ca3396c72883ed1ca53d4e7a982d51fe156ee2e591e12b760a62ae6c5170a1e1612ae5d37705754cfe9ad933f27611d260a092d30e924ec2a60d4c1297e2f5c30d8c76ab9357244c589a70c3a23b2ae4d4bf1312186c46d54bf8c3252faadfd1d32b7e1052ae3c1432761571630686090d7d40462479010ab87124c81155c199262f8c30d8c90830b0a0c0c255bf81a60a6aadecf3b1e923cac6838f44ab77034c12f55b998ca321c1e88c8aab6f08c48eb55b58ab60812ad9c6030c021afa6ffc1b50d9637fc1d355b18a8e18caad7c665069d56b61b783a4ab5706d41aa83a4a5c7034497153ab8a6e15fa934c46f0d9a0f6c93493aaaa5f1694a97413f836a04fc07455a988e2569e2e495a58da617da6e1c695031136ee00f841699f7370c67d84291b75568e0c480a30011120e24184ccaacb16fc06687c89fe755947f9821904263f2aabbd5771609543e1f0950f2b43158435f559fa8ea15faac5d58b0b0d56762ad82368e634ee43984e979d2e4432acdcdaf053a1754a8751a1891a12648d05599823604641ce92a1035e052c06555978ad62b72acac0110032020aac9c1b52085533603f94ccab035604587557f86be0dac6105551836a0e92617c56b0b7e55fc3234731988a0d4c617428f8b7e0a3c39887c18d925542220c5bd0d9215ac2f287c10f8e1e542205591827e039a999c127027535d601c8d7503a13ece7d9917d0936454a220c7830881038e0da933301c5368e29f8da30b61563e3028484ab1b4244857849b1ee9562e11b855b0afd562628c857ea37b2d342ac857e969f46f4ac48b3b06a62d3aac4c36706aa2efa8decb59237a2f2aac3c56b0c9d53ae28e94ea81d74ccc07554ff8a3253fa7bccfcd212a42f424f8f78ab0b126c84955838a1a145c2d85581ab022b4a9dbc467276d559683c95651fb156065838b0d138a4ef457a557fa91a1792abec3e700ce1152abdc063010555e684a83fb1cf555de58f856b163955d66c18dc99b92366a9c1d0b7212e12547bd5261a4c20e9a199d095216a12547bc42f78b3610420ccc7530e9e1cfc3a0819905ed0656093830c83230d5412286cd0b7e0644146819503364e0a0c8c733242e1d0c3a7833303224c4aab9d22526f61e0c39b41178a6a125407893dc8223045c0018110aae315642c1556f8456161a86bc0f101de435aab6c16302ce3db2ab5caf1147e0d5c57a4b89893e2e22ab4d0bb213a0fb484a54999e0e099c82a5109a12e3c1c21190a887e344241f8910507d6442a03bc02d00ed4d5e2e19356a87300bca1c44ed8cc613b2a43c56529314e062cb94869a570e049c043d3875a0f4a609c5371a551f2623787c8980b41e483683ed20dd2ba65748c13180a3142609c3170646304a602c31b18093fce81e820b1fd1303e97c8c0f06360c8c601455f8abe3fca607cc0f062e310aab3c44922cd55562f49554aacb083c81853e7806e10a49f383c2aac710b42138f12aac3109c20e908eaabf26444cc8477130d557604d83410202056aaadc06322cd55666fa8c64aaaf106c83e522d8a6e16ca799c06124812a7e2108f3295272a7c54944078a6a00f42034fc9892e3c92739d1a1092a3f22612ce73245a3092616cc2d2111412e215842d21213f367e68f7d09323dba7e6c49d09364262616cfdb041e40ca575c31915d530ae6158c2908be30b2549ca931532117c5484e599cb23f3410d820d209550662af820095c72b8c1ab8a3aa5f32bd4586831915cd4b562f1954e9c7339b483c8215206138a671c82131c514a8e55e8ac506322ae2574cb1315ee0c6457451878aba11242eb50438bc64c4a816d07920da0fec7364e339c660fb471c502987f60fbc8c350018ae215bc65745e3a5f2178a7e9c08d28313f469518cfc9ccb12642468ec49cb3399472c820f1d8d3f3681482151fa12e261558535007a2e227c9c5312059399e7c78f9709263e4a5a2c32306362d12730c2171cbd3936078849516a1391e7e68e611cb6391c1098e4c9cc3398410c820b1ccd39867308e949f9b3f3410e8211042e3f4a7e6d0431f9a085480050438436083482152418abe080a730c20f1cc1447692085330a6a4262824d049093e125488e5049a20e125c8804e63a09239f47318e48a093412496a8fcaa093086c106903c9f9f39f410c8e489ce739cc6124f739ee63de47b78d071eed39ce24b849f2125398e10d820f1cbd189e2fd86269c9f39cc7508e4f041e398a739ce73201208547e74e73841a086c8244b4d969a) (ReplayFast.packedGroup 6 0x24a449c8467124a11cc49094b52cdb0ef4496566b89d6599aa5ac3b321214fc61b292f2a2fb17541da83b701b611627d9c3b307723ecc8b58fb5892e3eb27d9c3b507723ecc1f6917d092a3ed27d9d19d092a3f127d3c3bd21293ad62e4845092bb46bc4a1885310921b4c01083b300260ed41db84ff08e2212c05e884f077a0f4478f9155084a453a4a1d6012cce3ad409a895d2cd2250a4aec3b3077225741de8fa71f6625d44b984d1230311dc8b54fb3877a0ecc1db83d1296a26327d3c3b3076a0ee48aa915309223e9a4aec3b3076a0ee44b2895d12c211dc1e88fb29d6b58049f8895d12862584b3389650a4a0ecc1da83b908ee0f448be91531d6a12641fd918127da45fa9f8d66727e25804b3483bd2cd625d4b3694d92cc959b61d983b522aa0f444c6566b877a0ecc1db83b909a245ac8af8477080a25cab34c3b70772251c4a684d1080a463c23b894aaccf053c98253f197f2063c09a93f0accb1374268899cacc70ecc1da91711d5a59861fa9154a7e317c41d983b5076e37d49cf8942a35f0ecc1db8851235e37d44af53b78a2614842d951afa35e028c0a6890f034a207c49693b708b6262436593f106a6236a9f8d3f126894ede9f883b5076e4bac5fc84531316261c4b88359276d4fc61da83b7019a033c9f854d98042004c2d580bea377036c8dd51afa35e236a9f8c971237622d28d7d3f1131646bc1b5892ca35f149428993f10c664c14ae491aea7e3149428985210c624fc4332939124ca1a5c13d86cf0b654fc628985250c62009415f818b031a4fcc09b8feca5db196497686c30c321e6ca6c4ff986e24f8a541d3e315064fc27a6cf4d05ca3e2a7a6cff91ebe0b3c7a64ff9859a0b9c7fc565f8d161a1435f565d84f20e3ab2dc44319f95966ae2848aacaf17dc2ac9294a55f0df495756558ac25012b29c6871b49466616e81169e1745a47df84952331381621684231c09394e7858e52aca3163c2c886bea98b5404a624d418a1a35029dac5352769593e2e589c2a5b70a4496d93d0ac9b4b94a8391d30531592e302848aa76b00f49da83c481a70e74069809d035d59261bb8c268d271a4cad85647845e4f12a30c59528c13fde1668ff684a7147c129564580760f0ab21c22501893b8e77184291ffd5906296854f13d5270e36785f69383270c18c89c0ac7f1ab435c85f6a8c34f4412d8097053950ce29a9432a8a300ec216849b28a20f0a9dfc59504f65182985c31b17554afe23693be80d3049c03442af8bfa0b2415752b5a56a044286ed06905a23df2729d0dd202d1d16259909e84a7094c8f842a386be0a8c9858745257d274e72989d2ac7b151c062563b8b3612e420b563988860fa2b1bc5190a2215fab1ac4b905ed50a68fc821b285158ce21b8c00ac630b4c17282e91f013e2e7c582d105c6434a7c5cfa505963e2ab17c1f3053958b68a6849f225503ae0da836d015203aaac3c6392b0d3b960d88ee482df05041b2816e8cfb136c33e53e3a7c62a0ca9c8a78ac570e640d3827f070a370c1c356298a6e17c42d75627893248ea9f0c18327c132e665c8008a1830a8c86056258a3214442c25623a6ee0b02b10c6c524dd48c626f9230ac3f14442d7561d88ce410ab0dc53f0b65586605781e6ac2f0da406356158a860902954c5fb01e24aa295cc0f5023a04b495c41d38a66074a2eec6c90ea617743aa56138d8e050c26d81e6ac23033c9db538586ae4c540a09384ac1f0b547f5426f815e09ba663c52d07f6331a959c50d25651cf61af873c84b30964a7cc09729f15706105820d1cd939867309030a09312d42424e67a092399a640cc812b81403e7f1900f1dbd583684c8f09085242caa5dc9251246009a887c0f32975403e20f8429201d3cce35c8f33061533c62c98416800f001c67850fd8a4614542db4f13a1fa3c3c789841b1e2143f688790ff083e43f2887c429221d582e28e85150afd43760e48f0b21ba0b447d84f938a5a3e4a258c4050961582628e85150b01581e29185150b5d581629085130b5d580e28b850f0afd58062388bf8abff09e49fc556d824e0e6c35f830d068a51a22bcd56d1d9e059477c42af8a9e0bb410985790f6a472c39c81f1000a0aba5efc1bd010e1b523eccbdf0fb11a86363831f0fce1d4c3508750a8e703c424b85fb08fd1f4e2a093fa8e7b0c54151863b0cb61f4c39e874128e557f6a4380db07d157ee0a784eb03151e7626987f4895f135425747938f3a1e4a2e9c39d0ba61afaafbce430bed579e2ac83e09f0b1b4427f415782ae3e12aecc03f2bb12896afb8a250d12579aafcc0ab03cd57de22d84ff2bce1a3c51254d186325342afac4f5154547063018605238157ce0ac866f069557c630292d6abcf18bc512534d8a7218aa96bc3b70a7e579a7c2c153004d36ee6dd8528996705649a64c978da213a427f4c81990252fc6504c818c323e1263fcc6b0c3231b2335c6670cd614a263dc5c908a9289627a8c7b18e6116c5128c7b18fe11a427f84f50da632aa63fc4f5191531ee5128da109ea31ec64b84f508b613fc63f86d308d232ca63dc45b0c3213fc36986d1193232042348cb4946314c496b4a2589e613d45128c7b192928966d084e92be213d45128a3108d6320430c8c7e946328cc30c8a30944b31cc2358a24abe313d46458c990c3e2f9263dcc7b08d6))))) (q (q (q (ReplayFast.packedGroup 6 0x172c2d586950452597c257884f0ffa20dc23080cf254d12be19480210a42097c2a883a90d96149428d81b306ae12bc32187572a260c3c1918bef10c656ac400477f92aa133c975893f0efe230441d888711624d6c3d1870d00364d9c2d5887c8eff255426792eb127e0e4c2a8877f10ae1f34443884f0b8625ec354477f92d22554267893f0aa2006c0d983571052221c4c089730efe11744a549818d961fd43d18759074920a600d83570d96051c00d95f9105125a64aa84cf25d624fc32e84f3072615444c3895f10a22484443897126b61e8c3b5870d12d222d42e187b112f71b2c00d4969875216ac9b3889092ab133c49f8551076a0edc3648955124225a42dd85bd08a225c2490c9210aa125a64af865d09e60e4c3d786a90f7a25c48be88b5257e207a4aac5510d92133c975893f0cba13cc1c989550f9a25a43d8876b0fea214a4b4c3b5076e16ec2de8451109d25564aa801a92633c8c4988f3c92ab133c49f852503660d5c34a8229095e1d5c98944af86ae19741d983b90e161dac94d84af0212125c8a4494d8b7a1aa249fc93f133225344b292eb0aa21b2442a898309be050400d882506ae57e24a6c965127e26644c183290aa2144c29083b3077216cc27c939d129a25a41de856b12aa45b48b8827b0506123c248905b228e45d47d7832b2782436a4b4c999130615441d983b7273a25341de856b22c210948b849559332260c2a883b3273a25341de856b1e5124fe4c180210766004c2d58897104a02fc4a68965015a0ef477d493988ee4bda490c6391301216e31c898c8aa315444b4482d893e3cd40c08fb88aa31544443897b131224844aa882d2cd6266c27c8928905b26244908955105a00841d9801310b602f4055893589f252ca490c9210aa2221c4bd882d08c200841d98013076e456c202899b2cd6216c05e892d81563c8a490c92d131115464c4852500420ecc00983b9134215444908969086a269c975885b105a02f423680ab1e7a3c8c114893189263d02496c3bd12a924862a889a11312008400989692c0a21b4975899b10b602f441684d1015611b479f4551931214942898955273a24b431589a71242266cb35885b09c213e41d983b5077254147d98135246a598c1fd83ef0aa124b64368921133524a61d983b709a210141de915e924b3ab475b83ed1d8d24864aa898907660ee44b484d1077a13e48c089928e1f14b4a2e854d0e1d24163648c2e91e70fb47b748cd8c722652453c31f003521168268fd904ce3bda407c4f509e626323e6c63910a51e7e2de961c8f033f64375906c856317fc15845e58d9a17923bec8870b5d1de6211913a8e5311b477247098152079a0f5c03d0a6a10840f58b7e8e0b14d472242b181e60cac1588729249916e60a68346890313d42798480885f14d492243bf9ff22a0a0b5c535039d03462a9953a80372484496892501a2006c1d98fa681a3034449f801b087e24d449284d11259006e0b580a3003505ae40780d1127e05ac21784ef077d10be1d983b7085d05ae068893f10da24d41db83b902d63bfc2548f02885f37d4492416b9e0a006e068893f10da24d41d4801b1272229c40780cd099e13bc4928845125a11b40d8814301ce1bcc383816b021623321dfc9250156211200dc0250036008400994bb085e034449f8887077e24a2217c42f087b0ecc1db8df4885f0344a6c893e82df0ed41db8eb481a30344422966b126a24940b7892d086a221c4948405085d10d6339960482df249406888450ce6581421e88871251034640783b9076e19ccb02888712521e0465989050752229c068892509c606c4055846102de1c14384877d0b721de49ab80e52a7e10d23c0c935124a138c1d488a7086e10143e6879f0f02523c9be4887876a0edc2e4847108a110be49283b3076e2484a47842e90db13a421f47f9ac623e2a3dac1331eb91d2618082048c2f0edc1dc8909196625322e0c40512e115ce81582d121d115461d983b50772460c8ab848d22fd142e7288f48887f0edc1dc8d0887530ea42e594b4875345f449483a9120a24941dc83b7196624d420283b3125a24c423b915d077a24821d4c80f22fa24a44928461296a0ea421f893f192e248428588452cd624d420285730aa216ac05688868ae7142c4228021002602fc1c1895c8aa30ecc1da83b71e5a3c842f883ed1e71142e4908925101e00841d9801302ba02ac05e94b3125910fe1d4880f22fa24a4492802100260edc32d843d108a02f40d880ab09c60d940b78f370e0a10143a0931b260a24d221ec3b3076e59ac49a8921080a135cb36915e8753203c8be8929124a1184a5a83b3076e0efc49f83a903622114b358935125a2484202842f877a13e48ad43bf901e249401083b300260edc27784e9108a02f449a892d124202ac20283bd1e410ea6267839322fa24a423080cf09ee0ea442280ab02820d943a4816f04861c1438486dd0b72039414c8931024223cc0f9886d00ea24821d4c65b099e45f44948461019e1fe4b358935125a10149ad879f0f361de43c087e5087a10fc34e83a882df02ac0b743a98aa217042ec83a9076e0ee42178677077a0efc24986190c2e142c8c487b50be215cc8c8514787660ee48a3914b091a44b2a9fc3ef1241325e492880f0042004c1db92eb192e211405e8935015654faa5ac80f22fa) (ReplayFast.packedGroup 6 0x10fe21d801b0726133c26884df097a257421f8915070221522e1d17308463d222e0c4f91e79146e211916889b30ecc1dc8930897b12f426e87ed10bd134e8888f16895b0ecc1db83b9231e45ac2118f428877006c1c985250a2610ecb0284d3087e245426886310959134e21d801b07660ee43478c2507260ecc1da84f9026a2d3448444ad87660ee485e90b50926425221ec5250a2618c221dc5250a2618c4b0286650772006c01285130a420ecc0098c250b660dfc368869b023910d6895849322890ea63598696872345c4794842522c1006e1c985511242243c1d4898b086a261c364843d10a210ec00d851b07720edc6598983087a214426c83d111220e442dd85bf26d222d21c8c01b0722134c27c84ac8a3711a44a444ad89e60edc1dc90a3215a12b42c444d389e60ecc1db83b9214e42d484a84ad0836162221ec38102ba13bc8d7443b87720edc659898306fe006c1e88890886b0ea44c585ab0aa2006c36583b9076e0e4c4878cb31306224421a8851028613641b68709103d10d6448801b0752262c1dc83b70726243c6598983004214841c0843104ba45f44b88405076e42041b388da87a3050c26c836d2c310ea61db83b90726243c65989830a4a144c339862b07a20ea421a888712e2101440f846109f257248c643d18726243c33983b9076e32cc4c184d70042004c0ae84f10b810ea629285130ce618ac1dc83b70726243c659898309ae57241d4439389a60f441c9843d10a259ac4c184d712421544361865b0876572446d86770fd61f5c453864a87532144289852107660edc1dc919722e646bcb3384232b7a0a0c2db439389a60f4426e85510c3210f42928513087618ac1d983a90726599c28d91728727170c1d484d307a213742a886190d86196c21e85250a2610ec31583932cd6214c27a877f0f5e16ec1d983b5076e13e4228884f0a3649aa2e1c3a90aa210f4b3587cc8753134c1e884dd0aa21864361865b08760ea431c885b028e170c3d193248b87144c29084050efa25ca1d4c3d10aa2134c21d9605101e1374361865b0726221c3548975131a1dfc3d785c3117a0ea441293bd11bd1dfe36187e5298e006a354c4dd0c321b0c1c9877f12e64d6c35485c30f3622e43f294c707511dfe26e865b0f39134e2a883d10d86196c3bf966b12be259430c84d312c21e763ce87a38f361f9433b477f887a212a37cc9390f261e721e8c43b12da10ec1da899509ea10f442f877f0aa223344c58393076e1fb43fe899d0fea1dac37c83d1134a1b243d187b112fe16ec27c84508ffb10ec21e966b10bd1fb626796672cc91e8e1c986c912991dfe1db83b90ca61974671899c887b10ec2a884bd087a1dfc1b287a312ca257c97689608f471dfc1b2865b0876057421e84f1097a1494289862b0aa2008400987a3130617063f680bd076e581479b88870b811fb6055881e8f471b0c1d983b7077218648cb919f22e619ec21184952a4e1fb23bfc43b02ba10f427884bd12da1be64c5899d0ffa256221ec43b087a196c4b6815d0a4a144c21d862b004a0ecc00983b70772262c21e8653098a0474ae488ed09f2042c7df8fbd08363ec21e8c99507660ed4443897f12b211741de83d109f2454225ec4bd09c6137c4c544bd92da13844af443d876e0ee437c843d0d6612f426246f9876e0ee435584fb098910f621e9305097b05742928513087618ac2a880210766004c1da83b7017a12f4b0288870df2207c418881b0c3213e4798926b084610a48c646f98876581444384f90156133c0a085250a2610ec31585510df24ec438587ed0efe262c36193f08eff0edc1d983b5077252944bf84611e623cf42498f22897b05042928513087618ac2a883b3077225b44af88170d860d9430c81b102da0424612443d8a4a144c21d862b0aa212f421e896d12be138430c90bc887b0084009815d017a10f225ec0210026057405e81a70a4a144c21d862b0766133c25e86bf0b7613e43bf95c92c191dfe21d855112da257c4b086c30c3213d4a6d46f986ae006a061c021002616ac061443b90da10ec257c55112be205c46a801b063e18746ff8960887710ec49f86f9095e11cc8be84d908b6154427c87a30ffa207c45a877f130d1e8e4a888ab10261dfe3648ee4895f1be449f843b0042004c0ae80bd110e0ecc1dc801b06ae1dfc257881b128e25cc05583bd08ee3c92257c4d9080a4d6c3d1870d2536042427c84ae8eff13640a38971267e207a37cc43b08b624fc2a886f9099e13448d7885106a20e0c448877f003625c4365881f019e4c6237cc93f0652200437c801a90031494012851300260edc42884ef235e0e0c31882bf2392236c3bf8971080a438c8cb82d320391dfe44393b68df310ec49f877f0df213bc49f87a30fea1ff44a546f989de1be422d83b3076e0ee43fe9669129645f423b88ab1026463c8b5842326711ff62a883b307720ef4494916b08ee25cc443955f273a15ac8b8477f887624fc1d983b910a611dc27c916b0a370ef442444af87660edc1dc915f231e12547dd443b8da213fc975893f0aa2133c4b4843b1096006c0d983571302258221dc955099e24fc32e84f3072615441da83b707721dfc8be83a90d9612bc4bc840526b62644aaf876b0c7245dc8c4843b0f6112be2a8877f07521b2c8be839d12d2133c975893f0a4a)) (q (ReplayFast.packedGroup 6 0x68431b94ee905325ac1ac890a8d3321e41ac88688a431484189815d290220a444288830d8e4d4432d874f0e824b4c33d839711361a64145889309ea18e43d7482982ba12f2153c6c7054d1486189815d290256542908e6e86270c4c43c88291202071c0e28347029a217433d81e5127a070c819836911d50c4e0e381c5068e0534189883110860dac41e4839a81240da41bc0370e2d20c60e381c5068e053418981c106e22214a918284905b004c29385150a4614746dd43138cf620b418981e5106e2182416c1c7038a0d1c0a683490ca620a426c88f111f620fc0d984db11cd0c4e0e181c7038a0d1c0a6882909b220b441b883106260c9c8204837838e07141a3814d09b221ac43988330d8e06cc33e4831838e07141a3814d107a004c0e181c5038e0d1c0d283490d6a194c26c85270a2a148c28e8831106e24cc49185af1b76411c202892708e2115241bc1b311cd20c626c84e309b6258a416c885112a20d426d81b311c520a60e381c3038a0d241a386b32959209605d87b0903f071c0e2881ba0c60cac82942f1865e0bbc1789274902f56bc1c248138c6e0c32407cff51ffe0b1c7ab4805901a202c1ab87fa90030d6444147fd8ffa20d41ab88828ffb0d541b688408feb232c47587eb86b223223f3d32909d61aac98844d78cb6135c20292fa8f371e6c42688430f3f06d43cf479b815606c43cd85bd019e5844b10893c8f3725f43bb89268f270d64aa846f98f261fd231ec63d0df119ee33d81c325ca071491593b30d5e4c443cd84e92c0d1e6e33d81c325ca071491593b30d5e1e6c988952309e2070428a8523038a16cc34a82848f3711cc97596068cf719ec3cd87a38a4614542d9479b8cf621ec4568805015a1e6c3f387a30fd61a5478087ed803e148c0088471079610546fa47eb8cf643f23f3c8ad100a11ac45447e585a205a23d1c7a30cf621ec3cd87b1838207149c547a38cf621ec4528367113d1e6e7c1867b914a07040e2867b107206cc3d1879b118a1b1c1b882850cfa028c45d88ad09b22ff4451467d8382071414280a30cf91e8e33d879b118a20e444f83890f62136445d479b8b561e8a33dc7a30cf622b42d588c509ba22ca33dc5b911461f941a88383118a227c402865b114a1b1c0da879b0ea21eec33d861f11651f962dc88a30f46201400988ad114a149c28a85230a3a00443f284ef09d622cc39d88c5117636ec1ac88a908d60ef4893912508e2101445747e5915a14540089601115e22a439d94eb116622dc1de94ae8f471dfcb0387e511461e8c41c83830fce227c452835309de071c0e0914d200e0b4c86747e78efe581c3d18839070622b445984d111761b4494e47a3ac0e1f943d188a28fcb071c0e2837f25211e8e452889f06d206cc45f86cd0f460e8c3ab870b115a48c445947cd8cc61a5a3d8c8a503661e6c3a887bb06e2136c32c926311851e8e452831f11851e7629385150c651e6e452836b038e070c3f3830f062238dc45045b9838e07141be85b88eff149c28a86308d33070c8194681ac123fca26cc15909b104fe365813e8cff1a0434c867e8efb1754a83470987de00c417680d1285e1c82354c5eb0be656ca34dcdaf2caa480233bc49b092a446a325c5cb1e65185e29a852d1fd1170e01d91fb078915e62bc9561214e106c84a4579a14642bc21090908aa30dac5544525a362422a290c879105e01d44ab451b8af24a7a289c36517a113660e381c50cde0d3a25ed5232a7912be257836b06d22aba257cbf706e229aa256c5370b5d10fe21f8e9907ea44b221fc3ef07da3a8221ec531078910ee1fa90fa8773394ca8f8f5c876f3a441f68e94876b0fbc1fd910a876718f449c43938be24e7a0b7cfe319da4242061d5c11cc1009635a86968043187418f8dfe803700c4a184013895e0e4c1db83b9087610f422d816f0026129c659890d08ba185a009c01b087610f42928513002618ac010845b02de15441db83b909e2009406184290766464c25e8f3a87670edc1dc84931059030e1d983b722c618644bf845d12b10096009801b087610f429285130c560084278845b02de15441d983b90836107c25686191e560604612402188b62fe2009c021087a006c29283b707720ed40098429004a3cd411484931e750096061802080270edc1d983b50772457421e845b25d6008400d8525004a004c1149163092e04747d443b5887a116c4368021087605bc00d83b3076a0ee420d841f01863c7c792843912ea11dc4b94021887e10f422d80210766004c1db925325d602f479b841b1e4d12f624a81811f7910f621e84d9003610f428985250c6212f226cc3b3076e423a25ec3b7077242941db8493215510f600d83930aa21494289802100260edc1dc843f087a32cc436966b0c56247430c80bd097910f621f843b110e006c2a885250a2610f431584ad0c3212f428980210a42004c2db828309b2250c05e44d987660ee427884f903023c2a25ec3b30b8613e428d84d8895b2674202897e887b0e4c21d8887095a006c292843d09de030c32585ab0452101442a84bd112d030e27780c30875192e21d888709de213c00d85250b5608a444684bd815e13e426c44ad922a1014486443d887610fc00d802500420ecc00984bd017a12b421e8691023a170c2498fb4887b10ec33286d3087a1a5a25ec3811285) (ReplayFast.packedGroup 6 0x209c40686cd02860bcc33d839725d62084415845b0c721622144c26d02860bcc29380230a2a004414481b509de49dc39d892b210e4214246907c8513070c1369033038a413c051828905e21b24366893a85e309b428a8967259626144a783bd20f90a2633d8289051609b40a182f3065a24dc178934a865b050c179926f05e3116c975411f84da148425e82f50cf60e5c0e381c3038a200c44c8885019a16fc0da86cd2626413c8198d810e9e0cb419786dd05e21ebc08f8813110112f617a826d0cf607149bf42f5838e0714179929105ea220c1368f830f610bd60e381c505e64a44485880b04da19ec2d589170b7e11b4ac9890284db09b417a84bd06aa0d4c33c887e897b0bd41368679110a0d6c46544ab88e24baa17ac1c7038a0bcc948826d120619e4441836711910a3677982651dbd09b60a182f325d6116c13681c7038a4a4433d82f51016245c46481b50b7e0a3217ac14305e64bac22d826d0cf6071c0e18353100e23840da85bf0bc6553c18782ef1c6e231a177c319018d0a362f1954f063e2462136c9371196050c179867b25d6116c49d891f125624bc30e8904834307040e18ff30272398a0a1c1a104da050c290426d834206647b64143828620f40d081c105a23f6a0d0c1c7038a0bcc9488143108220f41a98842828712f40a141998046004408e41438286071c0e282f32522007c0088803100a20920a1c699038e07141799291003e004425e80bb051a12f40cc86590d3209b40a184f30362071c0e282f3252206840e381c3023e0bbc4408305061e0e7c3ab870b111e4d7c43f42ef8242224a0ccc1990cb21a6400f8011097a02ec17986d105de09b444a84e911121fb427f426d836219ec06680a904d90bbe17981c7038a4a44146c7b11105068633d80cd072e1b740d0874f0e6e554434e86cb051a2464122889a8333196434c82f30da2066417782f5132e198c274877f0d2d0bd60e3867b0362033417981c525220e5c29380230d9a4c4c3a9874f1b021f5c90b922f05ea1b7409e8141122613a493b91de85eb19ec2df81c7038607141799291072e047c182830d061e18dc3d7867d1232071c0e282f325220bd2177c1c70386066433d86590d3206c406682f3038a4a441cb84f302860bbc2df86cd26261d4c3ab874f0fae068408f8305061a0c3c31b87af0cba246417ac9112b0e241a177c2ef2aa21b2c4cf42ef838e07141799291122e19ec3a78741271212f444c41998cf6196434c81b1019a071c0e282f325220e5c0e187eb09e6050c17a891711fa267c32e86cb063218ecaa8875703320684177903285eb050c27984a70cf606c406681c7038a0bcc94883970a4e008c2df86cd26261d5c3a7870b0342485c3a0922f0fe21fd43fe88ef05ea0bbc3d790cf0956122c86647fd8cf616fc989874f242e1fc491787410d9a13cc0668397241a0bc42f1846f11e91fd60a184f3036219ec06681c7038a0bcc9488397099e4ec448588f705e248323f5c6590d3206c40e381c505e64a443fa93130eae1c2c3f584cf09d2258c489814127611fae36687fd0fd6258a3fec2f30da2149c28a86630c621a5a3fac2f30da223f44cf89970d960c6431d866309d2554434b87530c2a515a32cc4bd038e071417992911206007c00880bb0cb2221234cc69906ae0d8425e88848fd71ca433d4699838e07141799291120612f43fe467d865e148233cc5ab05e519661b087b085e70bcc13190fc8b73194c32c865b29e10c4e1a9831285eb1d3c90b8757072e03340da87f105ea0682189c31121810bce0e381c506260bcc44e85b910020dc41a3814d106916e617985270a2a1a6443f42f3862619e4179953d0cfa548c2dc87f48cfb149c0e381c10a2a5392179c2f3062619e46db81c12a7a070c11b92c304121474290906b0cfa0b14819907d05da0aac38991cb01a2501483f467d83823f6a33cc5270a2a19e4475867d10ba0da434cc6990c5a422a33ec8eb0b72246c1a987ea8cf319e42dc867d06d61fd233ed53d0cf2581c2dc80a30cfa1fae34c879d21151a660e381c1236119f633d88c9100e234c06681b51aca4cec22d946f11b919e6363830f2a7a028c40f8699036619f433c88dd09b223245fe88d28cf307040e391b11a621d443dd86c7243e1fac33c4699903e20f429385150c5a1a6442c481f86d60dc441e47eb838e0714329865b0692242a189c313119624f42938515127618b434cc61b211514860e3905e86bf28946ec4313927a0c4c442893d0b72210c1bb88ca86270d7c48142f386261484179893d110a240c34c835f86be232a34cc1c12a7a21ac29181c3185a248cb1492c32aae420a179c2f306261a64b0387eb1052246c417881f08d6255a40fc1c10386207c2f895951cc51a660e08019038600448198fdb041a020c73742f3862619ec1cb81c70386071443c88690d321b1c3ff90331b02413c82f80cd036a1e4c145832d0eae1d3c0d093bb023e0bcc31b830d10cd200640088848fd70dac3f54521862614844188839108621ac0e081c3105920e60e081c31076520434c882daa7a581caca8e630be251bc41688391fc2083473a483baa7a420466594092a46581c275960090630c4c442889d10c2220c3638359112613d440181b52aa21d5c3a7867b072e071c0e181c52066413c82f81e505160a2419688812776))) (q (q (ReplayFast.packedGroup 6 0x1d5443787c308de1f020a1c1c70382070c2b687b51cc502ee3bf81430321022e3bf82eb0cf6022c0f280ba83230c9c577802a81771dfc045814310de02ec23788748287147428a857f0cf60a1c0e081c3047604e4a9640bb8cf6050c0f288f1017623f20a1c67b10d621d405dc1b5017604f62df92d48117071c0e081c3011502ee18e831110cd00ae0e381c1004741ec7ec82d320b9007e00f802b0045022e8178fcb05a640fa015c02b12b611ac4a2402b88c211944a040239032007c40a845d1021007e33d8143005604f42df811f06a20644045802b0286007c33d85bf023e0d44ac9893c803f148c01585d9003e105408f867b028616fc1a880230032004405d94bb0f7e1f9c49941998cf616fc08f83512b26232a045c67b028600ac09e85bf023e0d440458191ab26210a045c6730cf600ac2df811f06a2564c0454143827a00ac08f867b0ff620640a1882f07020e0c045880b100609140c895730ca6197420193291045050e40686c50cf616fc40385e3023e0d440e381c307420c3c1888e37101104f6015813d023e050c015815d038e070405d88cb03320a9c7b48f4b05a61a4486e42a7821624aa05dc0bb0cf50a967be8f6905a63d2a0dbd6090341050e015815d023e0d440118019003e00443cd94bb023e00ac1a8867b0b7e564a09ec11f06a219ec9a0880c817716fc08f83512b25022e08f83510cf6249c49e83810706240c44282452ae64894201873309da1d0c9868932805700ac41388e1126e26144cf861d063e37fc4c7402b8056022c05d86d3265e047a05dc0bb0382070c2f89246817716ac33d81b7019a565408f8351038e070400f81c5002202ec0a1883310e221840d880a901ce1bc437992170e0e489412288692b5e04f44328edf0fca3bd20a1c1c10386050a0dbd5950382070c3ff81439cc617c40ee408b8056022c403883d036223ac08f83510712232c26c88dd09b6238a045c5270a2a18cc0e380190382145428e801103323974a91873b07ca394c7aa808b02863d741f688111282255c42384e30156142a0a1c5232c51022e0cc81c7038213e472e402b823e145400882a707061e7426b802b102a201c0a1873b1022022c0c1817f0fd9022e0e381c11ca60ef440e402b823e0e0c3ce81c70032070428a852303861474008802b1196022c0a196290e760f9448f823b047204cc1dc4143823e071c0e094b717f1022e0e08523038621acaca808b1cc500ae08f802b0506047c1c1896b0a46007c20a81b728de050a0dbc96b09f21fb2045d62903b900ae33d81b50a46007c20a811f06a21b1c9a595510eae1d3c3a886f70f06485c3a087bb07b600ac04588d712b61b1c08f8351297a25ba045c11f06fa098c0ae83510cf606dc9bd9357244a4b8c1d7808d0b1a016c39a890b11a61c5c32d86e901161b5415283308e6b19ec9bd86c7023e0d449be842525e6239c48986532651135e291801f023e0a9c1c1841506fa209c4bb8967122e268c49b87930eae1dac3f384d7132d0a9e7c182a70f4643f4291801f082a047c33d8023003200441c084ef25d613b43f694bb12b6242c39a8962854f3e0c44c88031112222c44282a7113a13bc3f692ea854f19ec08f83510d8e4d2caa887570ea21e0c3dd937d26f6225421284d9054e220a457c1a72b4501ae0358eb8915b02ac90948ab82b219bc9878489069522a605493448b3f027c2cf825c914f033c0da80ad2632101434ec0e70d3a4c8437848a5a50a061a451d0f521e6123487648a1a0160b547f7489f81b2009a44dc34f035e0a4495d48978126516a449c231244d0006000800502252246078847e867f0cfc1c4478f812253d237cc55d2b410ece32684a10f1e1f52129c6f90765004e0098252911f004caec488d802654ba335c0130cd5055e0098156910f004cafb488180264ba243fc0132b3121f6009935890f7004c7f842b380260aca2e6c0130b9921e60098bf490e7004c90140cb8026032a436c01324b9218e00991be90bf004c721485d802647c242dc013234d1986009866090b3004c8e3485780264712013c013004d14a6009852890ab15ac32344b58c1a12d42454853ac1e3f5a428c1391fe5213e2df8d42909b071c0e18e3711e1212e02a8d53042634fa424c6b50bed21060d386be907f145428e8584907706d41d347938d8e1e4a0f5c48d03d517962df85e490730dfc9b4483586a23d32418d3f32c5520b61b8961290530154ad948258d92561a410c4232bc9207e2978cce9027035ca6648058a725352178c52705e105ae01e816a9003183482447fda8d634e23fac5cb2c5d074e01a81d28fe314c4b1347eb8a6a3e4a3d8c52f2ba9120e0da954e82a7054c2414737944a34a236eca251b211a665128de48cfb28946704679944a384a32cca251c2118de5128d5c8b1328946d54521944a371225eca251a950cbe5128e0e865b28946fb42f580260a1c33d92a085e70c7ca9242f18c7e3aa2145c6051a690a261a9953884db06cc9af40c381863f2c7ec82111c91050e08f8527004607040088bf90f3a060c1e5848b184a37cc80795172c19047e33d81c504da0bd49bf811f02860bcc255811f05e616ac17981430a46007c20a84ed04da22244458895080a42020a3c14717fd047e0e081c5023e0a14136852105ea19ec0e1904f20663604145832f0512) (ReplayFast.packedGroup 6 0x3e3a49dd6510b6524e629b93ab2b061a34343959e8f1f011c3c7486b8a6e21aa49bc53d249519a61cc86bf241619a2464c8c904b124ce367891e9263106c79b492f81fa2052495c66f294124a6b288670924f14fc3548632924756cc9b2492182f65404a62800b017d247e37c83e6923b571493b4915922a2052424c6ab1091246e03583e6923356cc318850d0c85245e8d481fe922b0c0c17e823e92271acc19c830c922349f47a9490f8c765342486d4ab0909242e2978d749213168436785a70d0e241e46d86be92071acc19c830891fb23f471983fb1e5d240628c927691ff49f410248fd9e3e3ca41fa8e3091f7126c3ac48f98eb2127c94548f78b2219a6334852891eb0fec1fa915322b2123c8aa473d945a279c51589f30e7a27e2478c51711b123be76d8e2707f63b52476c049291523ae24a849f1e89238eae28d3491c33b5476e84931db1237e46f849b093a441a46fd103093e447a46ec4991f29236e320863f0a51132e0ab84ca8b37166c35f48d98a3e190a46bc03f112d2356a30829891a7165429448d1aa52279a466c33b1197026c9e848c9867606ba463c6870d1a1afa449c893118e3a6c1f58e98918f0fcc1fc9122918b300c18a8c4291873a3487683ef21dd230601b888480f300c42968078917f16dc32f8528914302bc05689b0887f10fc4509122855f191429582ae917b1a5c35985670cc122eeb28965f0b6d22e62a193ca8e93158c3a448b783c601549bb83032ca214a244ad139112a449a45ac1a50315221e45a8887150922d61b7836d1539201635a88050d2d22ce16e93dc916314fc43285b6914344cc1fd8e9a913b43e41748f8c912b44e444a48658b4e1b3c354868310c922662a68884903320648a14895a27e108489b4893a2623a741f7912691171a24ad94771807a14bc6e887709113012c05f488786f23112442c52d13d5220e192940a90ef3694a42487580ae153c6d448538bd2214a438c2e1201521be16e840690d7577c2bf4869825e219ea8080be90cb49f42944861825e06ba429c11f0af614dc2f78bc30a51213644081ae909703e401348239046214a423c2dd05c23faa421c2dd1fc520fe9388b2f05de2cca41ec68728e920be7f18f0104d6420a415c2ed14c1209e18585570afd208e17490dc8a1341dc0b18ef688ff14cc01c8e3a883314242c5847f094e106240ecf011fc6099c829481985d23e7a40ad3770579204690085570b0913062608840901b19ac265415b8cc6056a405c155004d202617182e51ef9201e40382dd058a3e1a403cf9105a2430a401c15502a2009a3ffc5c929d91fee29b93fa8ff33bec848841f211d1fb6555955b2a951f9e2df87c08fcb0db45e847e38736049c0d747d59c2e427a3e5c55929391f2675180df22851efe3fc88a11ea1184629a94a6820b04143088b468f6b0fec10d94328f470fac293479d80b208741fa879c8deb14ac37a479d805a01ea3cdc53528b11e4e2448e368eff010cb1e476b8a624ada3adc49f0eb648dc21e47598eb21dac7e184991f551dae246848f1f611d667e08fc68e9f033c2de87c88e870ba45c446039fd642fc10d8e7e8beb1054209859b099117b631587430c02180c2f685f50d7d1d0eac4862a8e832bbc56680c706322b4239aceaf1f9d1cce75e8ea7085a38d238ad5c529251c1e03583e48de710e463146f18be2161a2c0c5190b011b7e38a86d90ee1160628885808dab00bc10693a48a4f14c429346818a622d42312c5fd05da517c3e586248cf7508c21e465d84e6490a32dc5190c61076e1388335275a076a324c6df01a1178e3f185b9805e015c106807a8a4f0b5466d452381de0eba26bc53505ba135a28ec16328a1145697884188a1704cc11d44d980764ad21e0c03b022a48dc1e044d7a94e4d8438243db8ad615bc52443b98a5a00ec1e343afa3de00ec6f843a18e0a14d49b094a6873f0c8c6694331802a020a153c51f0a2216ca143c00b1ab1068624586050cbe1a5a0ccc3990da2199437c419187960f2400591f4828716a4443857b10f5022e67f884a805704e4602401f8a7a224a00cc019100e00644698019003e11ac468401f8022145439d8019003e424446883bd11b1007e00f845b005611c400c88e100320662015c8070033007c04585c90032050c41f802a828700643bf81c703861ab40ca8190805711c42fb40198efe050c01581a10032254a0d0c1a11022006600f808b0efe071c00c81c10a3a11c409b813907ce53a20d0c2870342022c0a1801f0efe071c0e082a7026e04e40b942a78382070c038823b0ad218ec08f86d3073e0a9c198439f88e24cba198c11f06a224f40da952a854f047c1a8861b0d8619243ea87df0f761d6441d85b908e213fc2679262850f071c0e183251c6d06860a1877f101223fc0e081c311e20684aa28569023e0d440da88f88287071c0e1830f1c6e0a1c0a1831f11e10a1e1758315028507961f38ea4836f1b1495f414391fe0c4449d40bba82247e2045c77f0116209c41580bb036e1ffcb048142836f02ec045882710561dfc0e381c10386582c11d81332a2a204205dc08b0a2a147405d857f1b6d02ee0e081c30d021ffa045c1c70386022c05d88ff1c6e0c940db8876834300ac18f884c8177047c1a8867b038e070c05d8e37061e0c94b0481a110d621d40da839f0b7e)) (q (ReplayFast.packedGroup 6 0x352a20fced3083e3e72046cf671ec63e6c0468f9c8aa315445e48a6906e22faa3dfc8350f7d15462a88c5306ee2a1a2a8c3690aa137c66f88f2702ca3b526f8c16702c23eb26f2d2330df137663448683120d374667991dc953f10b454f4dc58b26518a6a1cd131b3e1d6c6bb4b5582f606ba577cf6d21160b5482f48fb9eea0b9c85948f99a863d2a07ec0fd15dd1d6647c8759093a23ea269d11109a62d542108f108b6314fcb2886830b6136ee2cb84109b6f3dbc2468f768983130438a4dab908e3f647b582e920f536a60638da915a615b45ee4da98ae2565a6c8c597082d35967b5907b05aa41726aec2e305a2417a6accfdb276a41f22cdcfd91ed60b4482e45978b2e166a6a9c4b3090d300e601803b006e3b3a6a5cf23084a456a51dca3b1fee4022423c8471e960b7c7be4d4385ce3faa421c2cf05ca3fd2411c8431ee91d0e4118fe88e3f42447f190b30e863dd22e9c5d30e3e0a524b1c9631fb534c67ba82e92165208e7bd82e9217d0a9641182a499c7338c2cf4b55a2223c3a4cfc99f16a9241e1cd89069a533b7c7ee84231fc13386b268cd2839b0aac67081cc99ff58ec35f4ced9a2635dc291c49f0a45338e9c791d299c300d401c8ed499b7018cab34cd399e657cca124ccfa1163db424f907c992f41ec7b5849f20d930be8368f6b092a41d22c1c5370b06145c9164ab38a2216c21edc3db156615c45234c2d8b9a115a601cefb00663dba5ffd0ef21ee0fb4876493b8a7e1a2449d4bfda466264a5fdc50d2bbd2fd646d887c97df0c1c31f862a9713147cb0f4a4fa12e4c047f44a3b94760b8c1658f88947743441688fa2933b426485584231e11190631f864110f5261e8388ef7084641b203cc3ed00f1189617086248a470b5429148a986da22a2453c461114d257e09394f2883b116c20e48ed91da293a497c95f133923b61b3898690ab06ac49747e788de1f9a3adc03b0eb50de636488548027143c009426f86f209ba220c463088121ce00c887290bb006442e420b841635ea307c60f147509ce13988ec917309d445c48cd807a4e6a418ce251061204e09288128ccf09e446641538cce054a5bfc5a70b420064294499383c6264a3ecc0310fb12d9624b92a883df08540f742b3838e0aca5adcf6b20da3f643a1907a8ff34774a4342679e963d941338ece8acf16a400c887b10be159a20dc41b0ff2428c2118f00873f0b8c1728f9686370e7c603831b18b52d268a19127093e3e7a4f9c9f320e52d1601f80bd066300341984b2f984a319242cc30929ba21624a8c95103860c12498c41d23163cfc2119164883b10744984b0996122cbc18f831d16252cbe57b832118a12c2656a831d179123ee24888fb22dd2c1e7718ffc951331741bb8a8890fb537443e48c5918a0c44a854a71a2e646141f78ec88857260c538842b1e1d2bae58f8aeb15f126164c281ae95df04040d74aaf9792314430d8c52841701541058d389553181cad84a8d947e2c3c1b88af482ab00740aa941294e72a3418d8a72951f41cc541d06d08523bda538c98322051cce31c82f282e3109439940c9819205c2289c51317710a26144964891f34a2c47c92970eb1262e5338bc706e22f82498c98b24a624c2531c2390fee08fa4b3c6cf03c601540e1896692b70e6c367895a93432d0c4d08b3290470424411499d933a533c5ae46a186d61a82530c57726e205aa52ec5cb283128ee19c82ba882702742094a2da352080a4fcc33928cd24a60a7892893e741b41f5906e93d70d945a549a7ab664fb24d2c7e311b655b218ec31d0646031a4d1c3571bf126861b88a4c9253069c420814d1251267e5b2837114a526761b5836914b9266e90c92e2902f205c1c74999968a2d6c18b8b48932f4c3c244892a932b078c100899380aa49f24c7d19b131d264637c891a931f521c9d083e0931b2bc45738b09160e094c582498ba2ca494c79340a18346028442c498992be29941b78a7086c30d84532498786aa0db45314151869a054440a8348800f001c004498582ae57b239ac01d19f91076215841d084e3c82353c7350d4d260eab1911508523c5a4c0cfeb04ce415a4bfcfe32072082c839474195de1d02442cefb1fba099c8284875949228ec18c8a3c8b1b4f4c2c683fd07f244122c6ce8f07ee3a52107c03d0a9e083c442440d842a21d21ecc2df286502362c6808d087210341ec497d8eca47ba2cec59d04b525ee03583e28e831d040638323261525e68448e6f07f641f24bbd0891cde0854819496f92de4f8a4bacfdb2112086c73749738aae190a4b8d0bb20ee191485e496f86da0de41b08c2692db360c661896b87f6366a4b4c06f1101259e0fd895a84d309a482a49659e0e3bec1f68efc92c73db4174908a92c33fa47ef83ed1fb91f961bc87e484cb35841328d3892bf0d9c1b98375151d0a369c5828d04d609a47ea495984c64fe44ac495da0d63bdc1358fd892b716842d38661120d23ce7bd88f31ee125666b0938d19e9255e0f18055040e594ca7b441b8ff210a420d8efe92ab00ec7a54953aa022fea4a8c8db0611253e46d932c929b56dc91193f6929714dc2db4947826a251a4a4c03f01050ebe24f83ae928f04dc11b483d8a6e57342c2883d0b6d2516364864e928723dc1a741739eaa394c1f78172928351c49258236927f156c7a9493d8932) (q (ReplayFast.packedGroup 6 0x7bc09d812527ee083c2f185d91d7a4fcc27792830d0e24cc1da8770841f07bc2f1820f0daa388c723823d025a40b449a81770e820e1c1cd920112261ab44c8939e926b2b1c4bc475b926a38d418f8311182d1b5699986d50bc62a3236ac20f27ee4a142f183b51b4a246a107c5e30bb21b543ad8e230c5e391c11e94c1161e2c1474891072242411488f900309ba083a3adc1ef0daa4a140c485e30eb608fc921475b9c8e08f4ac045e796c230fc6328a0918f2179c63746d583de178c3ad81831c464fa4723823d158e39bc8198983223a1b547ed475b8bc64ccc709875a91d73034630475b89f218bc0f7813b02464ccc0ae9435057a1d6a470c8eb11c124d671a8c07062a316a475c8eb1f923caa43ac119023605e417a92f483df07bc2d58934862f0c5c43a431b86362baa49aca7303de3a542f180190b4e168442a89c1047e40b453b8ae915d6266449a88749c5306940d68990938327045394e13847e303a6fbcc3d18d60c7c5e94a7394e6178c11f8e90951b08fc3a046418c821d022bbc0570a9e15da539c1ef1d2a16ac361c8a11ded07be2f1823f14e619043a081ef0bc640b20f7c5e314e6190411f8c0f03dd190600c8641240107be2f1823f1d2a176471c8b01161a2c3c51f8af5151a271436180ab24a23c647878e2d1dde4d2c0f74a738bc629cc4e084711b4a0f849cf4a77847e384c71c8e9916120ef44da8df694e7178c11f8e951142384cac049c18bc6552a18bca7306460c5c53b499993322704054887493ef27dc50e4abf9c522afa74ac5e3003208fc06085a30b523a5406082630bc608fc9638ebd0bb210ea76cc08f25e93a5642a87408bc717c42f145f5835e247404c85f49c6b031c5e58319176127c64f882e105923e024f8cfa5058e434a4e3c09725e920ae84a8e7b07de4272408c52720f51e3e77e83ef1c55178e3c785e31db207544e388110af600644f888c5169a3a3ca4e8e9510560464383817910f717bc27f470780d606bc38380d5004d20ae76c85e304fe1e3c76c89c70af620444f888c51d1e27bc00c8e350bd217bc2d5887b12464ddc2a8846b1e0240e483190f1015620aa76cc5e30a7a4dcc74ac8110f1e15ec4f8813b266652745a688c4925b11ac1de892c9d1f360c6c783f9198538d68418e6f07f241f253dc8a114c329ec77c49af9df2420c06f8e6e8eb729847b5906d20f61d6c82e48118bc60a042f180490a7a47223c7c5e30a7a1e3c40885850ab23b623c7c78f0bc638d48eb85ab04fe4b3445289af20d51e3e74a85e3846e1e3c4e387410bc5271e00c92010c7e155c43d45e38f1e098c2f1485591b648022f1c0c314c23f648368e6d2062178c0b5478f8f1e08dc06180190a6e2154584874108363a3c9004855951e38d44e3478f846e2154096878f008e02fc04795010fc62b9e3a08d7a90ab08dc09d93330e8229847ec906d1cda40c429a86d50bd217bc42a859a921f2bd45868ae7161e28fc4878b049db32d346074c67987a31945028c6b18ce00845e94ed5817202dc5d6c8570275231646280c7143f2eb418c8bc694333e7c8029127022e44f2464d4c31191285e07c94669143228492c4a03836a4cea156c3e107c6145c15649f781522a9a4e9d06d133f3bdc2169076910f446478d8429220d10ee8168a02876f221c4cf43b588760ed41db48a19142274a4f8ce3514c22a3c502463d943e28544fb89f1142e18f450c4ed3abce0f9c00a80d919e21152756d2771ccd2b1e7568ac69d8f115462280d907cd26a64d48a410152271a2cbc597241d3aee1f58eba99c33c1c1fd8e2a953b39dc7f190b10f6a4242530d06d1d8e39b2501d06d206241e47ec86170a9e29823b8d06d1cda41e483787711fb127b604f8ce0935f27b450189ae93172a744c548dd91be3e3c46e8f969d8f0fe48394e8f8b26236a21dd10508763a3a050c1a901413af610492c71c8d3ae604c81ae9d6f222c34186f916fd07be29681ee9d5b3ab457f836715c13abe16782e71efd3ab61ba836f15a115de93985769d5302e405b887c9d4f540405e4ea1ab8a121274dd5b326993a66738821120693a5602492b09d274a344084e91863a2bd4569831f16193a36abe95e69cc31a3c2da4e518d9a1ca24ccc999254526d672880af015a26d2728caa10152285255ec6d3157939164e28af516061e7c5854e29938a02a451f4a2d932628b255ec6d10b692aee1f48e28957303f415e45e7819e179a55bd3b521d90c4e55e8ab9156e0c4c55d4e4387ce566ca4149c193822732621c55912350c7618e8c4306422f1a6fbcb7306462d624c1d1ad130637dc8454e3b9fc639dc10b90729c6b49448394e33a8ea14a2718c8db061538a61f0919b0ac20c2a4d4c0af015a26a214fc5d501b60a7a709ce131c5208741088ef09c4f1afc37c86429c273c6471682151ddd18a607e82c08c4718a428286228ff31fe41f44e11a22e3a4c10d8ffe9c1f05dc8d44df985923f5a080c1010699227644e8ffa9bef0b7c7ed4de581fa0afa4c1d1ad20d510ae215898321fd31162e68450986f55046294a8986a60dac61b44af895e2a245e54a9d953a31141bb8a849567147c5594d4b98da30f41b88a9095e32c3c57a835915e12a761b5836915392a7e6f283e68e634ee43988be092631244894483585ca526a40cc8192009107620e8931153e) (ReplayFast.packedGroup 6 0x3b6c04681f59a821cc474e898a811b088c19281e300aa1b4409b8ef0802702340fa92e500260a0413d8e63052e0a640d286b5069a11cc36a92eb1225004e08f81f500264b9404681fd0a8609d45ea81df0b5e217414b8299001a197c0d28e65004a541c1a684f90fb107f60fa808d1e0907d6046826303ea0a0413d8be908e604dc38f8f03064d07d604681f50a8609d40ef8be9001a11cc67e841b18cd07d608f828505260a4412780d317121cc4a0a8e6f21123f6c292821b15a5034e1ce85ad0da233bc1939469060207f42608612811b047c04680d30476004c2a185ae81a702345c4832504120e7408f8263044607d4069827b17d2332c23981370262540412880b91102062c6748c7884a3262c3358895159d034e0fa8223011a2e24192839d023e0a141498291049e094455c8731026e014c3df887910ae0ff495287d0811b0c942d68b8304764b94140827517aa0a5c14c81a503523994012926701a613e474f808d083631925c1c6d10412047c13181f70446223457484ef09d22e0c1428ddd234a121c6128bd71ab230fc1b48a949707088c368839d0526093c9bb87d1026e1efc5dd83fc909f0c3c0f182fb054a278c5ee8bc7109e2e0a578c759083a3192489caf112253c16142825125ca11cc7824f1f9df241f421190808ef31de48974e9d829a3d4a58acc61162933a667484eb090a3092679cbe117a6138c5334c7998f230fc5eb836b1ab119ae4c5866b0f7e0ff2660d0932132123c84a4c2b89f633fa575cf79182d1f6636a8e63050209d420d8aeb0fb12d265f48cf323752a4e19984912b09178e5028c69187a4db45cc441f850a1b4427c8697004a19946609425012e1164239408d88e6178c5498c2b18c2042c1ae841f0119178e5a48bbb1d3a178c6124f1b888a37d24c2c525130a3f5c1678fea9e332bd458589c526da2b22788c7311e1f53048a44f0b826e1efa782ce632c9a106c5804f0385f61efc6304ef58c5e04dc7e64ef18f7e3b941a0834312213bbe06c82069dcb0beca1d4b919ef22e426aec2cd1aba3f5a5ddcbbb178e0d5c5334ee3a4f244aa76dcfdb1cde00bc76d4edd9fb64224737907f23f20164a074883910608ea76dcfdb211239bca14907e9dab088c90881df0a324b4275ec8db03293aae229845101b24902406d27b23b614644064e9f97d20fa442e94ff052d2f56026941717a91f6614291d120fa420c21487d89817088c6054e9d9d3a3e1c17390e49d3b0b341678fbe868f12bc14483470eb13a6624c8f989d2b3e9424d912e8c27223433086128fb326bc3ec48fb91f6420a745ce8b25fe42ba745d04b1df6109c78047d984c647448448e6f209e41f4043852d0fb139960d281869ca335041014bd58532217414b86b90d6a0bd407c954683ff078c0ff805517a9393e7f190b1043639da707c20317ab383c910498f85ea0a6a4a2c09919f91e7e2b585e1291a2512289c39b07c2263ca87919b07c61464033834487fb2f544f18bc70f3e2f721dfceb107fa45d2144c51327c60efc1444513877e144c9f1489f81aa227a71ad651230e1afa032c06508ad38be5e48a8706ba307a320c4cd26ea1902716c45701aa33c2012c6af0049384e61e836915212bae5758c3c87531ab41d44195832a0c9a6f8cfd11c3d1cd624292770e6a52aa6e1c99311192c565c18bdd13c62c545e34c23900238a44c884b7272d1de63bc8f1c8c8319046114913853e244a630cbdd13c611b45e94c5b8aae597a61dc46d1411305e54a8c3f18ea31945cd8e5114113036a3a92929723279c5e58b8717e62c560da813c95d72a441ab8c2895d3047c2d68adb8cc21a5a1a2c1af068a3792567cc81159d29ce7178a731be20fec7e281611e8d2b663f585330a5e45d2567d00b0dd644ba129cacd15aa2b3c56c8adb09a2094a452cbfd04051dc63b888a4930b0b2c1728e8b043643aa3b8c77113092b1e15c95cb057603f422694e6951b005c5c848ef82ca059c4774a77ab8a49ea539ce9f22560fec8a54a4184363a7249ad1a112690ac686c905922d60ac48af49c19382138426f8b149383292c26e8a4093332f842708a66930b404480b4935a2da123c8ba49139c9e3912452d02b2b86404a43ad1a322e2124c8ce4435886a4532421ce651d56123c7584835aafe31741a98c3a8c1b4a740d043479c2e427c1a483470c1a51da40cd62d1f411f568b88f47084646523bed09f1c2e48a23b8c499091a409a36ad56b1c8919ae5c484f11c2e0aea320c8432195178e3ea93fc8b9f164c223898481a7164c8ec80d30ef9133640c883520420b9c7ab443b82fa53120adc201132619940f18055040207fc48b8993002a005c0ad4313a93e40a48ac83f522e9083e33584cc83df178c107823f0c8207bc10785e3047e098c2ec8313023616a40ef8e4708750c4e00c81ef041e178c13185d91daa229471c827f0875083e0f785e30032083c2d385a110aa0c4c3a0823d27e6388c45292851b850c4e10785a103de178c2ec86d50232046c7118e47025a35ec433831325720bd4a61884508750c4e0f7820f0daa046c2f18e23047a04b46bd88671c8e00642d385a110aa1dc40c691b524ca052c98485cf051a0c4a3b8c1ef041e1b5408d85e31c4604b46bd88671c8e16842ec817910ea06bca61828d08751b5610781ef250a1b546e188a48dab)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x5442f1c39b05fa59422b9c7c91e391316456875688a7115422985d107cd13062b98fc688bb08547b04431a3ba521c755441f9452118c51043eb9cd23bcc06f9052877f4cd4009434da3b6053c406434782ce3c1a1a2c0252a610d0675e8326861b127474c42ff95b21fac80b852b20290a5e234845d08d6288a149c2fd06721afa148c2911eea42b424a9090852342442178fe284570e6415c420f82ae083a0ead0971ef642fc293906683730e241cc8290814331d42b68c76802704e4009409f99c23bea009c013013e075429b80a12c0615fc53f85590aae06e446384ac83ab027cb01962900260284141809f0a6e15fc2ac81d50a3248f42ab8587041229fc13f8695118e08ac4158d831b3e34e42168499074108ae04f80130a6e15fc28c80a1247a156453f960304fe0064343868d06fe241c15d813702e507563c78efa813f004c04f954a827b0fb4742409f80264e7c11581d501420a0c13f8013027a1c441499487013d0a4e09e8473089608ac287918703aa028413f823b2816503417f830109fa06bc35f8341067d0a460d7833f0d7d04f60ea80a104f20a0c13f801327f60a4409e809f9cc613e404f8df51dea2c42148c1d50b5e08ac050827f0476502ca06830109fa5942115d33101410756050827904fe004c2d685a50d0e1a342398be900324e7c8c38293120e08ec19341b99b0606e41f583f919ad0286050801303aa14dc8de41b99b0606e466f41d58142161c0ea80a12c0658a2100d12f226a0fbc75141d588e60a4436880a1046208ac22d8537061e15fc53f85190ab218c410084f903aa0a5c34b86632812116404793471721075627c84730da2080414b86971bba199415f8f0a8143004c050954a81a70efc1fb83f91d950286069801301424e7c4bc84f9013e075427e84f908b60c3c1938131026e144c3178ef508962e4425793951069075600980d3014213f49cf9487003216b42d28473230e112c4d283268143004c9cf80a101a613e427e830d06820a040ea434184760fa4a05940d292e112ca9a8301171224a40d7430d89f2028400980d3110609d409b8d37068e25e2050c013273e004c06986d106820a0405084ef03ab04dc0c740a1802611cc221844b01a616948c386d10682075413a82810b5a0284009834d12f1028611186d100320e6c46d80a1120e0c3432f8344869b004c239844301a616948c386d108b60c3c27c8137069a0e643328150869b29b46fa851b186a29d431d879e868316942d6801904764e7c149d1872816519448340d381a6004c14c8ea481a74c5c009829301a60d341a0827b168211cc1fed2e51b5e2d221a6c24f262d0d06144843f0533566c06b80db07c5034e00c847317d24b942ea80db049e16942d683271bb2034a149c29308e62fa413d8b410fa10a4e009829108e62fa4972824f051236bc21f4291873a00642d686d108e64b942ea80db03ee21cc330888b0d2e13a43e8409faaf242ea009c0130526004c29b86d1013e0e0c27792eb2ade20142c3857f04621564148820108e50a462c38231052204dc457420187064bac27786d1253a0a5ca048459034a04dc0c5409f8026027c2c341f59fd640fc1068e7e813f027c141827b002608c411586d10a6e15a4187857f14fe15642ab82990402567cb2f866328120d0414881f4868311442bc8c3d140a318c8f58c688403028c10041f58da211cc27c86970cc6502422c808f268e2baa04fc09f0d2207d204fc01304620c3c1428243013e1a3c148839d1b06509c0038e050bc5027e0098231050a090c1158537061e15fc53f85590aae0a5c1a085e308363a2ca13809f18550d06368839d066f597c27f4297a67a107a149d60309590a4629b82518d061a24acf4201826e00220aad0392162085473b413d9d3e521a009c013027a1a4469b413d802634dc09e80130a7e1854131830f0da21a3c34184ff26f204dc58a8631240a18140aa80a30502002435f93811c6a131476d8d5d1ee505560c7851b13622a1454d8dff152d04f608f80131a6e0e74368868f0d0613fc23980db25ca1754acd84591326222c96b4013802609fc18781f502aa094409e830f162a35041a882011a3a383c427425182aa004c0fa8b891a8209fc187832504762c541038017057a09420aac01304f209fc1a88be902aa391473183fd064e0bec128c13705490556009827917d211cc0fa8b891a820a0c13f8351064a08ec1fe81370262190c1529415066e183c2448155052a33f427d8af083fb292405589cc83eb09e43688695070613fc09b847317d22baa046c4f90eb1004e1878013011a07d4140823b027b398c4e28b0115ea2c2c56481b508da04f20fac08d00260c3c12881f50a8609d48f481fc84a30234009823b0a8609d409b81fd98ce07f4a6093fb133907f62d281fd182e13bc0c741fd984a07f43be8d831a26367c2938d7683fb3de461284f909d2106caf5939683eb0a1473182431e3102360098263061e0234140827b162a07d409b87bf05f60c9a0fac1e300aa0c94a058edb03ea0c3c58a81370f7e3b940828431184a305a046c1e300aa004c187808d162a07f42a192ad282e077c093830105f6002c90892411daa3504b2f8c25031e305a0fec1e300aa0c3c14282431e32261477282fb0682245a046c01303c60154131830f064a088ca058285162a) (ReplayFast.packedGroup 6 0x4b412080190232046c96484ed0da2232c2f585a10b4e07bc0f18055142e21945c18097129e10144c781fe919704d45a38e2325d604b412084ed23b61b4427792c9131211cc1fe8bb5119605fc52d8b82919737d44d08b091089101669584ef031a3fb4465840516792d1e9758b398be230da49dc6b90d7a24ec012460d8da213bc9e3860c882748742098188880b2cec27784a709562ce459b92c9166a10141de84d11c3e457a44ec89d16d12a36146851b1355296e35b869694af14442868a8d168d2956347892291171b3c29c86830b4217a44458e3294a3010c119957a82df2b64839882302dd29362f8922c935726ac52d42f985f2078c97247db86f2177698e87da8907177424149ab94aa26ac5288a570042293266bc5932c35331e00985b488f300dc23c936e8bcb55242f249c788521baa43fd06d1fb241dc83d8499085d201e246861088af114422b81a9109d0d2e1c484f11966474c4954343844e08cc0f7425f805e508207ac11b023207140138881138d025e096811b0232071412f8015012e21fc07a425f84be097417a9394853b09e4aff8d050d0e340c2ca85c9053a1caca6180151266116214ec2992375014613a932b04ea150c681822323c209d40d285952b76172c11782310a860e748e4800f00a20d2c2f9834305390d2e424964f28a60d2a028c27500a24fcc111822f046208247118cd7198e201a66bc2750a86472400782230b2a56ec2e5822f04620e742f98cd706870d0c48a86be99af088c2e58543053b0a742db4cc7844608c4b2791e11cca0dca403c9af199e201a032d40b00ca081a63ccc69140a119c6314c3797f606fa041c00f002e020a06ec5ab0025017602e80dc91eb3de401595588e3f1c7c47a8874986b15bc65b4c33a13239fc1fd90be985b1afc18094f696e72dc42b58b7293432d7c5b48b6d13422daa54acc3f06da2a5252cc541002523b652c84df16e10d7627c8f7886b723b41ad835d06c12d3e3ac8b4f182d2d769368c6e8ca319447b749eb93d62d72615c6970b6916062c093ec9197232c1464917ac6e4fb20ffc91703fe4a12158d1032256436416182b0957725147894a9b8e823a4455d8ea48fab33b46cf43918faa54741c848418b0e028418d90788987116404e84c3108111767bd845d1c792a667098bd287b70f6c51f8a9b0ada2a62613d0c71d020fbc86440a1aaee40040504c199ef236ac56b4c17a10a421c83e8d0721012d2e34186891c4d1eb63d691e69263126c498425384a62b5a405c1c300da009a33bc9190d7d096688186771f2903d609681c501ea4bd44058258950b027420a4a5383c6015499992851ea5130e26184168cb7143432d4a418cc652aa4d0c56b10e924be6c1896d1a85203e8a08a412009201e737903300ae41f47378cc7211119467bd83fb1c790dce497865086cf0d9ca6f8a5286cf0d9c1b98a848fcb0c4418f8c1885df0bbc5d946518fca26822d8c807101d15261da865105be0c4a1aecb4b06ba294225fc103097d145635986ab0b610d6e1ad8360897f027425f8514879f15241e742bba72a0aec0c581a71bc90aee0bd87e3057517762b585dc97d716d45fd8ada91e3052c8db88f11b212f560d48107113d2eee10a90be95132a2461b4b918c2e3f742979096969352647f4416fa16205bc84d4895912a0a32132c2651afd262629f8b48902b07cc97247e58fca2622115c22b10292e0e0238866895342ac85e84a921712d4e24c848d21712d261538630968314fca1a862c962b085481d4af19c56085477649298c8624a2575ceef08b12a5e54b885495b342c47f1821920e52b3e34486830b4a14fc4a788550c0e370a55cc993040d2ade7f1908305c63dd253cc1e300aa17cc2f58a792c452a5e387894e8f9304643e44a7983f61c3a49ad0b5092642f243ac93510e929d67088a751d7e086472a4a75843a085c80f49f993f218d47f6839926ed29b604c8c2c94471a3c69b4a218dca32f21b2c365186521962d0886493f34e1c1cf46f584261bd24d2c6ab13490dd61ba8b5293e31b1cad6484b838e212a469c1c511a502ee10a80ba922b1ab448a49d78d5a247a48cc6ad123122c60e188b091370e6444d48b7803a4b6a402c6af100921960e188648e1f071c45b45ed8a7217b2015c02b273d0eb61d6870e934b1ad44fc426b84d63f721a6c34d130b144493d4635873e18d47f649699226059c0b28ed0853b0a7446a81a51eb509ae83e826b1df50d6e1b988ed06b629e21bac36706b60dd46134101857a040415d49139f1a43d40b18f0c91b746cc883489d8156275a44ac59529c22ed243ccdd1053d21c603881e304790d864768bb906c22cca3e6c6d109d21f32436c0a9166d21765358b3b17e62f8c5e58bf10d9a0f4242dc0ad1359213eaf78eb919e1210e192933290574dd431a81272729206e8da91b912d2063237ac6450de9203628c863f29c51fae17a886d05351f6640d90828f93078c02a885a8f3f2fac5e4835917790e7e1cf878f8f1e1e7c4388f508f3f0b6c16c8f5e873f22741cf900305ce3d3a384c2110e1119ae55b8ffa8c7719ac31d478f85ba0b5c16f8fa48e3f210c91a46d593e25432346c04d28f119ae3358f7d05b2422a335c2db05c23db231dd06b20f60b9c7b540fd81fa0ae20d6c1ad0d7a1152309c5e30575183e2c8839901ee)) (q (ReplayFast.packedGroup 6 0x236c40b82bf266a15ec29b85e90be217bc104801915ca098c1f589110f4614a4469859304ce26048f7875d0eca1d9c38e847f1fc23f547e984391d1a3f7a3d1c2630a3e57149bb943510f6309434a87a3051a38a47214ae591b60afc99a857b0bd217bc10489d52b8a56cc9bb8ae5184a2852572c0df184a0a9498087a3280a39224eac57b0a6e17a42f885ef0032050c29489d516be164c7638b6691b7205c15f8959266a17c49f488da94fb344c24a8d9291b700246c1820911b604e45728d391b063a3c37548db9b06002446d8a7d15cb10a46c74a7d9a2629f469e83af1aad29f680d8d9e91b7360c68d8d3f19f6406c6e747a387423f7c7a58feb0f463f5a43dc95926ee0a9240bc5f110f50c1629b8e92825704ac18247fda0ee41c4210906c8a17142c46d911e8a17142c88d84932205142e8d9848f22010d0e09b81350ffa05d4140937324860064045947123523b640654277830237749f5408b902e34e41408277102e34e4285808b06860a0435886b71855205e0e492c91b060d0c40b496b9b3e124c6c9481780aa078c1cd8137026a251c6618d7b0b0e25ac60747fd85020302285c0a3259208d413e881684171ff4099820a868701540f182a9068629f49f9850a94fb01540f192ce868701540f19443259204d40f742a980aa078c09a91cd026e07ba045c08b0502486a045c2a9026a296c1a1830f011629f2571c05507320e6c6bb8d7f05da2b8c5724a7d87364b044b692f88687296c35b86b1073a04d48e683430b0d296e09b805503c64f6240bd3df034e05fc40b4319818e2edc18c8bd0947b14a44d0c1fb10a9263e01b8bce92c703bc0b2849b128b00ec08a9237078d094629f888b04a10dd636992bc86c7324c6468c3118220a8c645435586ea0d8c5e88b4306aa2f121b1c6731ae20d8c1b78bb8927b41847b782d5213124ee26e8ad2926b4cd40f748039006499a26ecad5137e11ac04b8ae115ae13741de862f297e4cd4a9942fd8d5a0bf4115487188de15ac066926910e20a3a1abc6cb064649821a9ce2f06ae29f41a98a6886af0d5c1b48bbc92231a3ca1a82288bcf28246328c6f08c2179a032cdaf271e019245fced30b2338b470f42bfa3aa0afa1f5c591117d091612283ea91f317bc29b94750b0923d60968ea687cb196c1f2476b893e1daa46fc2271c81232e10b9198915f14e42bf48698b0e4a340f743af85c20eba41fc533005e0b7c10b81d090571a446d14307acaa0c1a40dc5350035202e03089488dbf14bc10d91f907ea1b7a404c52f04360fd402c825e80a30144a26480584624ac238ac53d04624b8204ec09d10c10dde38a837706e22b4238aca3906d628f2330c963101223e2306d1a92b690d3e47b88d30e1e0d3a277d2050d7d13b675790c51f2d12ae75491b906150e0e303882a87030bb45d44345834e061a1a1c39b026e26540f7420d80ae083412f42c1a59a0afe1188342856306441f481ee853f14ec946426189ea13cc64a418d807e21a204bc09704c1052646f94d7127a3e5a04bd3350292025c277818d106222ba0c6c5a702921a1c97585eb0da200642d089070be21a440a3818d09da025c277950f053e06240d287150eb21d6c47a429fa5d6052434386d1028e16842f585a70032543c48383812b9617c43488383031a13b404b84ef03da4fccb2c87590eb60a940158bd682e32444a62813103dd05260c684ed012e4bac277811f031e4a040c581a7029605340a48171291209842f585a10b4e17c49a9886700920a7c35488b11bb207bc11d82c106810a7e36881a1169d0986975814708e505c697581470b5611ca0a3c18d09da025c97586d109de12ac00c8147031e4a040c59353034a069c0a68149277e09842d680dd0b4a02e41408be9110205c434180190342567c14f84590b9a174430389512a5a1d046178840853f01b42248e312b662d2a0b8c5ad068a05c2130c09709de051c0c581a5031e12ac0c68bfb12760a1c9b5414789560634276809709de0d441c183810d2209840bd81490cce0a7c153933509161d646fa8b69191e28546188c8d028e2e7214fd1bb1b5e0a7a130c2a703123ba40f693bf27e60afc2458759054a2fa459d89e7170e2fc45f98147177d063604b92eb09de164c8db818903163ba4a0492150706470c2558447054e4fcc4578d34812f025c2c991b709de09844a28ccb082a063400683831c4a4ae409b839b12b220fc6bd4261812e164c8db86d109de12ac1308519054e0e0c0c68ae923825022130c0970b2646dc277826107060634a04927b2385098604b92eb0886111c25585932592293466b826100aa360c6918dc91aee366c6cf82af055304dc6bd4261812e164c8db92f483ff33045a9893482e32ba41ef8458812f025c1c1811f02e202dc2d680470b4a04dc0ff8bf50b564bac23982810da213bc13086b70d2e245c11c8ae684c305d40238119113e4bd20ffc0970f9205c62768097070613bc975818d029218340a591b523720aa409b811f04c616ac964811b026a032c23981ff101611648dd8025100a09849e08acf080a134c1c8875b118a0ef447e82b102e210941fa914e880b4e7c63341ff8b564bac1c184730b5a1694277818d034e047c368885503fe0f7c2248ae90cc219da0ffc11f1035025e09b812d012e0e645c182a8812f04d45a38e2325d6) (ReplayFast.packedGroup 6 0x367c6b48d7701de2f7c02d87bf1b0d1e8667a893700110aa668980a302be0aa4418895885530e740d5857b1ac214dc6c1803b0756015441b86e90dde1bb43b2871b23de367c6b48d7701de2f7c02d80571b0e330cab88a51041207c60b58d388167366c6c181ab073a022c67a80371c4a34e44ac820b0a6a073c38d86ed0af60aa46b0854f016620dc0d881f08a9f360c21684231b2e362c34a87fa83e33894105808b12b234e46c186eb03e20fe409a8cc283e3366c1ce81ab0af635840458cf51b06389469c8535041600dc4ac81cf0e361bb441b815d0552347c6bb835107320e141c481f111b6004c348887e83e30e649f040078012022c0038d3903e20b7c68541f180aa153c6c18235000e34e4004803d0f42022c3898d0b19f2472c17681f08c4b127c3124007800e237e045800891b7015417682c511ab0e6c1ce8b7d175617945d9485f86a20d141a9480d8386217c2e5880d14b9232616493cc917f492406e932a916f354c00e95e89127088c77647ada166037c78446fb81e21eb22fec161006603bc2fe832b0df60452442c39906a635fa43dc9c508c22c0a429c1611afd07c60f4800503e1105604c889f082920e601c847f27ba288438d47d98d721f62401c11f10052076296952085fb1ae417e46b78d6e269240bc5a914b11fae35c89148d771aec4eb460f8b1e183a0a8c39902a11f6635d89188f7f177cb2b47a3873a22da3cfc0190fd5184e28f86128f030d446ae47078116254a362c6cf1d6d1a0617086808d472a243cf461b88da118463845df80be17da12ed4f904b90d561aa8b348bb726a44d58ac11379175e20b8a6d08210dde1bb8aff15c20da4525459d94b216ba15ed1ab0a5207ec15e459992d2244c78b81611f2915ee2ca82792bfe2322291c5ab00be17a49fc929511f2156c33288d50b390afe2b68523057d15b62d583be857f30f404b8a91036616ac63486cd074a1d543e1857b0ada177c2de82bf18c515b62d58c690b5a098c2cc869104fe2f4c6fb8c6b1b5615b41e687808b3337dc83542bf88b616ac63485bf0bb62e6415f8be9275609e4844457b8366410c9a086a30b7616f45cc883918c630a45f482432709148e04b8a98899b1564245c05f252910e62c785d6871b0e3436686c7193d0e3662786c518a50d564f180a914cd06b62e884510ac215640d683372b4a350219bc6d1066d0d262378a14857f4b942b2938e8037085400d42918a7a237a0a3c5b508e6051c060426b8b6a11cc0a388a0841b14bc1fd820c84cf0b14834420f8886332a0f9c593096651f42cc801d09165964288868b0be64fea0e6cbe915d5061629b8a7f0afe316c6a04171834a46dc22941438472264ca9641078bee17243f640bfa17e3c248508feb1cfe260436f4065831e2a3202fc0bf00ca028c40b9335057e09dc00481850af614dc2f485f10bde00640e6817d012e017c00a9289011e51b4aeb83eb0fc621840b840bf80ca028c40b9335057e09dc00485e90be217bc00c95c5028607b448e405f902e01940e680a3266a0afc13b80090af614dc2f485f10bde006402f8143117602fc01f88430c85017e0be80a304ee002452a818500324ddca1a8bc30f7e02e442b81070e0e009c02f8b4d1e222f5a0e6c5ef0bd201940518817266a0afc13b800914aa06142bd85370be2006406094070b56050c13d84f12b8a4ddc49587bf05120f9c0e6953711263c3c5eb41cd801a02541074065857e073452d8817039a0afc29b85e90be217bc00c806526ee03e40a188bb04560c0c4a340658bd217bc40b81cd14aa0afc99a857b0a6e17c400c8065028614a44698b7f1176164c0f9826712e63a3419281351fda0d54135426783060e320f9c0f7125647ca032c5e90bde205c0e68a55057e4cd42bd85370be2006428f806504ce3a344a38137026a3fb44a7826b052223dc5e1834902f24884103824f169a2a640f98b3485230a442d5809706c10a461aa8289050a05e48d480f484d7224c4d789e284cf00642f785f10bd215ec40b82bf039a0194ae28695030613c4659838880cb147c52a853728c601940c18d170d2a250c1c440658a3e14dc03285b70f9a22fa032c065050907360e688db102e4cd42bd85370bd217c42f780190836164ca31852926ee099c68b8695128622fc275838884cf17bc46d85e9003215ec29b81cd102e4cd42f8841b0b2614a4ad982bf26ee0a94a3181f310a601941428b35139e2cc423587d883e7098c20d85930a5216dc9bb869500ca0a320e6c817057e4cd429b81f3039a221468b826a839b07cc46d82bf266a17a42f784391fba56cc9bb8e530412073438d95b32b8a3094ad993771ca657147b7870121ae50da0f9c817057e08240f9829104cd10e646d8817057e15ec29b85e90be217bc00c814311a6275430d429184c624447678edf1e12127c17483a084cf099c0f988db057e4cd42f485ef04122754ae295b326ee23842178ecd1dc2148c775426783e6205c15f85370be210e41488ee71dae133480d92391e8107ce46d8817057e4cd429b85e90be217bc104801904ce10e4148861b03e6050a30dc5370872133434a8e9b16da2dbc59b861b216513361428911099a2cda148c5f10a6e205c15f843911b64cd42bd85e90bde082446981f3ab8a0a42032c9ed19a6474c0f980648873207468b882e84cf))) (q (q (ReplayFast.packedGroup 6 0x46a2334c007117501ae003806a8c2f001c37c460b800e1aa22fec0072b9516f600394c48af7001cb28454f800e597a294c00719dd147600393968a07001ca3344d9800e5712254c0072b65119e003950e88c7001c7a9445d800e51e2206c00728e90f9600386be835f001c0d743cd800e238a1cecc6f14121184632439b800e1b3c3319474873358949a6438196e62d821a2c96f06890d9e0da85bd25a90d164d589a313d50b3e16682cf1ef907de2d185a90b9600641279343245606940fb85290cd2182c4a1432b836206cc4fe42fd80be0902173c00710990ace237846314250ab6996875a8517110c1564215800e0a2a109c907064d07560ea90a9266a425c21084f9217507560ea9335212d07560aa820903aa001c03081c30662020c67e888f088e3c1c2168215217507562c983bb02aa1a9c10981d5026e3dea0eac3bb0d4e185c0aa810905661d0c0ea8e4d020a42da159cfe902aa0acc833879b09364fa485d42b38a7e070c30395110a521a0c3448992842758e49cf415582aa084c42842a99df6058483e426b800e4bba12ec007025e4bbc0a68ea684af001c433425585d6481a10acdc510c1084e1048e4b02ab398c10a815527e63c1a0aac21504260824731826b1c7249249278257014609544bb854323d24cac45f827503be11741319055001a058412e842922120554b2d8cf1273e385c398425d810e00c438b898f0dd2140c393925b06521a8a12ac2091c7e398a10ac2091cc608548f4845c842b084c731821504aa4fcc776425584ba095410982091cc649249278257055238fc4bb42a987f614b4173816109b1097610982091cc64924927825707f614b410a854711ca4a1c578825d207603c413f897702c2170a12ec2651cc5095e1098e6304ae117424f849504aa099412e42578426095c135c21d042240f212ecb15216d084e7318209249239c412e8e7f258a117410984951cf2099630294488427001c73e8e630412397c1098e3904ba39fc9e1804915e2239413192c508ba4924738852d117e38fc009827512ee39a40b08087131e10a44938e7684bb001c73e8e6304ba1174132804915e2003c00682091cbe084c71c92491ce2127c296932b1c7e098c009827512ee39a417381610bfa021c735898f05fa10a4211842d1cee39d473d85f30bd633fa132c2091cc6150c0ef425d9cbe39f41098257826e38e212ace7f177640fa121c22314ae077a11ac2b303f202d2105c0f927d507c6a4e8826835702ac51f41a786ce2cd45e3836d14cd061e003825c82bf01fc09d40e181c232942378c6e81c3119c2328c7481bf15c41ab40bb8272552a05ac25704aa2fd2058c9b5113a26aa045d0b309f212a2044d0b120e642cca1f8f7480b742c42a6909a80ab26141e6401b8a6600261748838800f4cd402a83990736360c004801b1af6084c02d823519ea001c6bb808b016a0bb46898d61058e18946cf93631afe0cac5d4405b8012015400d8d7b042615a40f181a70146016c044896d047e02c46cf88311ad24b140c38ae2811304d402a801b1af6016c04480b11b3e35a46bb82ed014600246c1852d034e344c16380ef0a3a365c05d8a7d0c0a1a4c0c38ddb1afd02ee04480b11b3e35a46bb801b1af60b1c02a82ed1b8d02c66c18037003635ec004852d00aa0abc37a8d770f724ffc68f876314fa0f12044c089026a344a044c01b1af601540448d691aee0b1c176839b001215a4aba8063018e0f942b595a91765022600d8d7b001250fc6cf405b9b06028c0048055003635ec109856903c60e6c69c823912b2016c09a8d1305ba045c6c993ff1aee0bb4566405b9b06002402a820d1985006e09c805b00aa00242b4896d1986006c02b80b1011234e405d8959015a237a044c1a7011233d405680ab1c4620c40c389aa8163330c00d800900aa360c018856912da016c29681e3073610342ec83270476022467a842904d6363a044c0090ad2028c04580c1247e08d40ae892e80b7098c02a80090ad20e6406e813912da330c39880571afe02ec4188d38803701540048d830a5a15a44b68cc300ae006a004cd9b00b601541cc839b0112028c04580b5046a00246898d611aee02c4166832b070235ea044c0891b0633d421684291b2e13e46c7405b80b635fa05ac0a3011632e2044c0df00b60e641ce8d61176a0e741cc94251b16360c13180e1011633d401b8089110a057405a86ed0e3636fc6c1820b03e103866bf839906a60d140518cb881bf016c1cc80e101be366c6bf894d0502217a06fc0e10486016c0d3800904ca028c0c3828501be26aa070c24300b6360c04580e10416099469c8cf502d6021c38d86ed26de057444240e180b6347c02a83990736366c6bf8d7701620cac6bd82ed05862ea206fc8531a2502ce03f8081004d016e0598d9b00b61e846c184291b1e17c42a7405b8166344c6cd835100aa078c1cd87a100b6057c6bb80e1016235ec6e582c705da330c0f788d501be277a070c7a10146344c0af81ab1aee360c69c895905a24c04a3f80e083571f546c1415f9b060e649ff8d691b2625ac6cf80f10a6247bc3b087b302be25149e7862682bf0ba41708d39016235ea070ca7d1a8e365a058c2312885016e6c18d1300760eac02a81ab0d7a1ac41ce857b1ac21e840af8087055217c46c780e101621ba4377876523de) (ReplayFast.packedGroup 6 0x236c4a592af0ce1017609c8045025e2fe426786d328de028c1ba88490bee56a4091864b0662265402e8155272a2aac4c641238da651bcad4963f0ff60dd4022812f17f2028c04b807f0876106c08dc62f18ce3204870411994a607ba070c6450aea207a051c097014613ac27c84fb01c204643cd85d10f7e025c08c879b0a1a0f2466380a309f2046c0d4806f0c5204ea08dc1190f3614341e480a309f6025c95988391b5e223c03785290dde1f8c0f78c25047e210208cc0a309d6068c427806f0346028c27d809709d6053442680630276002c1e584f901c2069463d8cc681c31e841f08467029a48ca051c0a301c2069422587a081c3028c14584fd00de025c0708ee9035e06243d0879b00d6062c3dc8123089214349598351107a1d64263884d0672492c152891481c3028c27e8097029a053c07083e12466119a070c06f0346028c27e8097029a053c4268063027611c404b800b0796331a065c48317e5028e06580a303223ba41e583c9034a052c0a7800b0a1e105c22940cb819604bc03194051c3a145c0b881af089e06b2051cbf900de025c187813101460624a64841d034a147407a862f0eb1028e18784ff0d5e1ab43608bf91b5e01bc04b80a30232005c0358067029a053c28e80e108aa21e48db851f1bce257c3ac82a30e7a242407a80cd123211ac2368c7481c30464033806b029e14740a68287002e04c418784ff0d5a1b045fc8daf00de025c1f0850d0a324acc15d895f0eb2065439e80f510e603840db411987c60f9c28b8171012e0f9c959851907c604c418784ff0d562fe403781af089e4ca424287590af203d64888c650692323a065c4ff0d5601bc09d935d250a0494a4e91792336145c28c8453106e1324907406f812e00640968135026e046c964862f019605e40ba814d029605dc0a7888100de36bc0f780f509fe10743568c810d4621f42b9863c81eb36bc0a6809709fa11cc22483df10c204ac5c4892880df04dc065817702360064440814f029a05d40bc81a5259204d4096809700de101420e84fd02322ff407a4119825a032c0a7884e81eb18bc2698415037e0c4c1c88d01087d032e964811b023204dc09a809700321bd444f82f504a613ac0c1818109f213ec3d082b1069a032c07a80992722101417b88a5082a3a9420fc05f0309105631794c10e621de2202c62f1902319c3518200869b1e8434982f783de118c0c28abb047e2a6a158c1352592094c0c084f90232046c00c86f5113e13ac17b841b08c5094e15885170f36046c08c86f505ea006444f92c9026e04d4096825308e613f40f785c50d2617d42de81bf0809094e15885170f36147c00c811902361bd41a680970c5e4b2409b8135025a2fe427f96030d5a1aac75284c918ce10740bf834304ae1f2475486350cda10547238252883b213c20e441586861f2411e42b18032046408d86f5069a227c04b92c9082a0ac45fc862f0af2320463381ff083e42ca231cb4d18cd0ac600c811902361bd420a846305ea227c9648137026a04b423981ef05621a4c2de84050df24cdc2be8a3c880b4b2409a8df50809118e04b8135026e046408d92c90dea14643c1851100320bd444f812d101211cc0f7846312a20ad453c48098a22025c5fc85ae8f07144428c886303de16ba1a6d27b069a147c20a475588c648cc55c43679d9240ac4049184836f1104151873d10761d5c3aa87830f860d9c0db8ca526fa32b21b3ccb106ce329a48cc1b52b2112c65f18bf717e22fb42588bca922b2f2c5f18bf717e2280c4f3417d807e05f4135436f98c630f46368a0516be033c363836f2689244e00c808100fe0b9a488cc6518923244647848314290a8e5e58c5d18aa315c61082a3180d11064848b9b174a244c5d38b95088227745cd8b9f019e1b2c04b8a5f08ca22a4488491393ba2e945d08b95277a2e1a06fc1b501bd11065cf8ba308822e82488c5ab165924264848ba308e22e543698b87122624441b58369174e025c52f49138b92578a488c9dd036a2e945c3831f292a18e45d04909972a27745cd846f174a120c18f8b8686c70d8c5f1485397e64fd465745818b021b3c42942518d22047c12848ff987e28246ff8c7691f3241c115441f81c2107a47bc9ab036606c44e848f59efa19147bd46299c3a501428b81ad28c6113c3774007800e18a20f9c00703e50cde003833684a3001c1284185800e0612478c00711e90276003809c91c7001ca7c48df800e2482277c00709dd222e003888a91b7001c47c418d800e0632306c0070c19115e00384568bdb001c2f648d5800e247a463c007185903d600380f48cef001c33b468d800e1a3207ec00701f90a4e0038292917f001c47848bb800e2422427c007109d22c60038ea6913b001c606488f800e308a442c00714ed173e00385ce90cf001c5634865800e38d2430c007142d217e0038ea08b2f001c2cb4853800e269a362c0070d8917d600385f48877001c21d4851800e28b2426c007153d20f6003891c9073001c6214515800e145241bc0071a6920c60038b548ff7001c6dd47eb800e231a3eac007124d1ee600389908f43001c4bd479b800e246a3a1c00712451c5e00387ea8df3001c49f46f5800e4bd2377c00710c11bb600389388dd3001c41e46bf800e24ca35ec00711fd1ac600388648d53001c4584693800e)) (q (ReplayFast.packedGroup 6 0x2ac517409587aa025467540f38bfe03cc240417b8faa34da0bbc59304a258a20a2d403006902661f6814b28b9025627b84f50289024e04a80930131053627b84f5294501ae22183e3097e01aa04ccd6b2bc2378a01ad3351b0a00d46d08531013205d424c81311b31026604c8cf6806b00d46c640b989e61094ae840358dba164c05c80991b4229340bb85430a821c4467b8d9d1a7636146c4803507da053451884991b2a07cc6cc41778b2616cc2db8cf702ee331408d8593149a36741fd8179812e22820bbc06f08e233f20bac42308161dbc99341738a6210f43e7875f0a0e1eda0a3c05f11b502e613180991b4202e413a827f19ee1b746b18d8123aa36140a3849902e5051e29880870dba051c0b9c4f91b3105361f6843d029747dc1ea414782ce10b44c740b98132368400c8cf71a7602e40988d99085a046a098c4f90db902e629980350dba098c05c8d99266a361480d8d150262074c1558d8105be0b4c6be8d79102e004c07c86b70b4617ac2f988f882631b74389871b0ece1d8c20583c71b1a124c0f98d94817302e408dd3351b0902e636e84f30fe212643ae8761085e4c043c287a705be0b4caed84e51afa35e46ca8673182604140aa40a3814632fc10e8d548147086410b8cea8133046c1408d3b1b420a0c6c082e50dba02646b1826301724d4c0518d851b3a0aac29b87130ece57846c694090f9a4fea08dc0b9028e1b7205cc0991b421b742f88d631b3a028c05bc0490181028e1409353050634ec6c28d81007a1eac38986d70ece57846c6820f1b1202761f683d48133368404c86dd04f6024c44488d70be2225c1398d85198a34ec6ce80471a2a127c04e409981321b7204ec2e90f69026613d8146811713dc27a805907de0f5a037c099013901762c0862e80a71d242e94049a66a017427e811b024601bc04b80490c5e0232024c08b012e01bc051805d09fa046c091804908e2014c05b81312666049c27c80b9122622d41a8827d122a18bc6d540b98116025c03780a300ba13f408d8123009211c402980b702624ccc05c84f904d6252412e817b00c212ac71b86b928d104c61878139064a161c317808d273e05c205bc05d023613e403781892bde01bc02e84f9011606240d28053024e012423880a323761164009933312263cca029c05d009211c427e811b024613e4037809700a6062445f862f011a1d6c07a8cc709a5014e045805d009211c427e811b024613e4051806f003202e405b805310ae46ec0988139029622d44898f73152621020a5c0b9106205ec1be886717a904c6024805d0032022c05b80b908e201bc0098bac80a7483c28b8052811701740248471012e16d2029d20f11b2165a024c05300ba11cc04585cb0092046c27e84f9014601bc14d8131024e1f8c9ca8667277e063a098c473266a172c2098123012e1d0c046831b064e1ff40b9405380ba11cc04585cb09fa046c091806f012e1d0c0bb805d08e6022c99a804923c24b9c3fa80a3102613e408d806f082600643ad814b026204e4111939505ce4efc029414b88e617c40a584d304e6235c120414bab7241ba045c05d09f2046c037841309fa048c04b814b031205340ba830f027218bc045884302ee0d8c99a8df48117025c037805d0c5e13f408d8123011605de99a808c8117025c0ba8139061e01bc02e84f90296046c209817100ba13f408d812309f2116c04b8177011601d449d8b1f16422c6c9de8af8811718bc5138a2b11a2022a0bbc62f1cfe39d473d8e2b084a32020b8d4c102e105d6037805d09f2052c8bc81890092046c20984fd0246028c04b9285008a244c317808d1bea05ce3178c812b722c446488be3064244320a5d353029601740bd814d09f2046c037841309fa048c04b862f011a305c41a8bcb177e0d645fb414b8092017427c811b00de11cc27e809703161bbc29487e3035e07bc08c81250eaa143428b837d0b6d012602e84f900de06940d488b50312012414188de809301bc02e84f9116a06940c481a91dd211cc27e811b0246028c04b85cb029606340f68257027601241a8862f070e02342f384b102e60a4c115414b80de017427c81a503120a0c45a41238a3a217c22684730b96052a08dc05d00de13e4a6495fb012e048c08d417191fe31ca08dc4f909fa046a091c05d09f201bca6482832bf5046e0f68387132e4c3c98f9491107901760378123025e017427595fb299200fc141825680bb025c03780a300ba048c0228139023604bc01f82571a6e2e246a0828328120a0424293ab073e2aaca608bdb18c2022a08dc123008a028c04b81710236048c097884f0246011420d417180ba053a091c05d0246053eb0180970959048e02e80a300de025c00c812309d6053cafd939329923ba41a886ab1d4a4ca42648095091216d405c827d175a18bca608463061e05c40638be117b21fbc5eb41719cba394c21384c08247017404b8d3700ba025c0918b89090904ae99a8ea482470174051806f012e4cd46638ea50246309463a8a0908da022202ec0a300de025ca3786d300ba04ac1ba963f0bee56a43fd93351d4a052c31794c1184a2d720a5d5532972121a095c05d28de028c03780970ad24b7402f83992c4a12145a68c25160a31dc5048c73187e18e40da835682472d34597405d80de017402f946f17f2025c0be95cd2c4a) (q (ReplayFast.packedGroup 6 0x4ebc6ef40278006012c0358027026e3492013c14b0006012c6a48e01004e00d404c8dfb011e37f424d87b505c618bc3488dd6811f382c01a406b8006012c196816d0006012c6e08e01004e0fec0a58d4900d6349424d8db880d700d46b3800300963804013814b02363522025c02700e2052c01b8a25009601ac25e867914ea14840a2869907f6023c049832f0132123439b87b5276a0b5c09682630e0e0d7a049c1450d3200d46b38d730e6e03b424d91e2811f01ac33c8027028a1a640a584bd0a5e012c2908071144a29d401b8035011e0cbc6b38d7309121cdc07685b11bc235d2047c0990e6e027416287050f1603ca035c06b011e012c0138071029613dc27c8093025238846e68e1b014612340988e09088658e411e8b16826300d40f58db5032a4de2094c09309f201ac04780271b32046e10d83fb006213cc27a8d95091a1fcc3ae87650f0a1b9c65e847c812713e4035808f004e052c27a8d551a9e35441fd848d18e5023e025802700e2052c01a84f5028a13e46f78d451b7a37ac10d808f1bd235cc6d78489047a356c0948da705da2bb2047c1451bde009c0a58d45043614bc0258dbd011e348404980f91b4e0b14079878b2871024e0a28d21009636f40a58d45006e024c16b942b1ba5024e0a28d21006e011c6f7802702963514a1c87130f0a03cc098408f85ba03c424893dc8097012c08d406b89f200d43028d7300d6121400b810325fa4acc1f3404b804e052c01a804b097a19e410d83fb026e1cdc04c832f0c0a12242c482d12866126c1148658809700d427b84f509f204dc0258e211a66126c0478e1b1ae6328c081844b0a51023e0a58d55006e060436d8761100e10841078e08809704dc27c80270096365404c8d2f091a023a013c14b006a13cc0498027027219f465f818b09f204dc6738cbb093618443b087a709ca19cc3174027806e009c0488ccc804f024c013852d029600d40a6867d197e028c27c8ce702ee1c6c3b1818b0c22201c24d8ce51ace32ea0c5c67d0006336427c8ce7006e10841078cdc82ef00dc382944f058a0b5c65d8cc9285a33420b6c4f91bf905360488036804f024c0a58003006e380433c8ceb1aaa13e4031803f0a6a55ec71081350032022c1048d330272009c24d8dcd01da22ca049c14b006a05349ea8d45012604d409c87751a4236f438e87b11bdd053601b8035275e3352048c08b0121052e9f9803681331254ae987f2812700dc0498091809254da047c03509e613d43f9875d23961e1423e80f301da346454582eb05f60262001c00300963652045c08f01221bba025c195049200d2001c0370006012c3c480348007000c045814b1a41022e04580032b9e1e343c387030ed205346ad84f709ea05b46f78c010a9a33541ee8139269200046de82dd1a8905b605c86988117000c34c814b0116124427c8dea8297000c0a580f30f1a1e1c38e8769006e13dc27a8135026e0d0c66a8dbd1a8a016410b82c5005e0f7428081d0829700dc02381319b4e043e024944081332e34687408b806e00d49d78d208007000c246849508ea026407987870ed2022a04cc099006e00d427b84f309ea011c13b8db1038e03e49e0818b261e227c654409d806e1624105865881331cdc27c8d2e812b14e49bc400380061d7436b87852b9e022a001c03509e613d404a95cf08fa11ec00185050bf20f141f683ef01324fb46754099826a1cdc05c8d32812b1e1c3b48099011702740a680350116577411681351a1d022e045810f19d60fb404a410f817219f204cc7870ed2022c04c810f0cfa02e4675410f81321e1c3b4814d006a043c31b822d0cf1043e04c87870ed205343c6871d006e02e46af9349027201846aa8dcd129214d4104944e817305d401a40378dba13e409880b90dba33dc08d803509e636642168037021e058c27387a70ec20ee414581771c01043e36e80b902da0a2c692403799ee046c21680b902da1b7401a814b006e05dc699403799ee046c216803709ee13cc27a816309ce1e943d487a70dae1c0c3b0923b0a020f74002810e8263046c098849b1b3104c60b6811b19ee34bc216848d1a5a065c692814b026234ca0cbc0b900d61b720a5c11b0a5a33dc01b83ed02960f0a098c03502da046c697848d049634b205cc13103a605b436e8cf7023600d427980b91c0e349c0b1849b09ce1e9c3b083b902ea382205cc13103a61b7467b803508161dcc3d38197017205d62f889168173046c67b81750a5a05b471080b91a65065e36e8cf70262074c20587670eba05b408d8035035a34bc2468d2d032e34cc29693e5104232ec1f6819d1a49065e09886dd032e00d20d6c1310dba046c01a849b092a38640d68e21032f065cac741ad8dba04c40e9811b006a14b49f2964519ce0fb46fe819d9c3a112c10a41978c0a29042f64181892a573a0b6c1810dba01240d6803503da13e46b38d09021200d430a86a5033a065c34f84f51ace322cafa8c9919660d940b641ed8dba06b427c81d2830301240c08cf683a7046c67b8423085a381a0dfc049244106b601a8d67035906de29f86890be616ba0d6c6dd006a04c40db8445035906de2c9853f1be21f542d741ad8b261b7401a853f08e2546c0d1c6d10d0613ba0cac53f006906462a3937883170e0ca2041898d1e17bc2f48742830313cc27a8ab104c2) (ReplayFast.packedGroup 6 0x42b408b90910496095c7f182e9092a50cc104928d03b9095e07881171cee424401d83ab2b6e14f41188715250e2d3484d8f010ed601643ae876517be1c0c8298d1104e2420a125d091215a1254078810920e607b43408fe304672d340f4c53d02fb15640134117827241cc0f490ad033a42cc1709091092a03c401d829b022e0cc437d83af094e105c2bc841b02fa2d1208bd091216641cc17090ad041208cc08b8fe2833b067448b41e98496372c09c81e912fe09562ad82e283d33f8c84890b3027241cc1708d4d21361c1417187130ab6472c81c82a901a20954831416f9fc64244382871b03d2095c0b741e9a16241cc3728fe3021239dc12081ed2a962a743ce85b92b1a426c81c88b70ff105be7f1909102de42cc08482b703d2563215bd09128665014555416fa16241cc84881090c8a127c0b794051539095e85890731fc6424438287190f6614d401d854b0cb642cc32280e1093e188c2ec86731a81091601c903920c60b1c18780ef041209141208fe300be156c12b90910a6a4f7424f88af21650ad65a691fd2135095e18782450482017c29d958a848b00e481c822723aa42c473b954b20c60b1c077909105420424ac68527216607a624a8e0b215900e683182c7061e03bc10481e305da00e411f8e7728e208dc02f802d00ae095c370807b23aa46f201cd06305da078c18780ef0412091411c8fe3007207a485993d505530bb416390910e0a1c4c8e580d11a9a426a122c233216215a418781e3047208fc8318245216618941e79090848b15a418781e3047e08e4122906305da0b1c10493d52122192484d8307176109162a393d52122125412490ac811308cc1178109032202220f5c6752106055e13f91ce82333de493f81fe815b02ac05689aa81ef094434a82770d1e025c08c82e3047209047db804501ee169c2d680c11306055c181854f018e553409a88a1065e23d40b082a903d642220abc68f0d2a260c04b80c1112a031c5958b33166a273c4388b3e81ef046412882e31f6e08e404b8695023e1a2c347824502ae2a5c38785a50b2a03dc7f680c1051a273c59f8361166e2cac59989ab08da4d020abc25105c60904040823903f23edc08f86b90b1e534c21c932d147a0adc178889f0dde022c0ab955d0509091608c825105c609040408045012e049c34a811f0d1e16ac2d0895b16fe254412294410bd6172415a8c250fda0e741d842e38a6e009a08cc2510a86009c08c91d5012e1a5408f868b0d1e0bdc2a78a970b4a165406083212caa0b8c3c99373184a02c477c896506590c8611f83031b5e03dc9cf8a7a85ef09442a18027024e1ae4a69932d2a32550ca209332823347541288695023e16ac4ad87f71c46046213bc4f906420bdc15f82630d1e4cd4547827705022d6a197c20b10b626aa196c097152a2d82190c2f7012e030436142f78d161a1417b830d8a6e0a5217bc4f9266a1a2c34283f10b1a185ca0242f5870a1f32173c62f297e3df2172c2db05b23df2171c0432c850a4e14993aa85a73f6483a8c1d20f50b062ad80348577142c1338770856332bc62c82ab863e2fca151c1b5019e1a749a2418b83163c0214dc5170a1e009a0d6c1ad1d810a562068026852756742c3428788de327213dceb50b9216420b1c163041509ce1f283390a05099e16f826684d714dcb0a4027804e1612130c21720f509766d7823684b71ffc2284257a3961ce4540935484a7220c12042518032143428b89a0848b40644a8423d84fe20aa064c4e301924d42116c1a5098506b60d683f91d75086e2cc820a841f127c84b420b950e2a9c55189b314d2008455041c5838a2a1c55386cb136606d41d387530fae2a8c5528825152107165438aa7063e29a204dc1c50b2a1cac04d94c30de9071610784f90e56005400681c50b2a096c332859f0996473c105809701360074a61872f07961bbc12086a718321a44b25851b0146290a107c5951499082e2ca872b0136530c2944207886212e425d8850801314ac10d8008840742c410e8e76823b0134ad88097023907ce02f823a83db41cc73b8f752122232c85641eb87ee0fb48418cdb20fd074e5698b0f06d62bd20e3c5ab038d00fe01f957a83a31a44a2941c7812e03020d6d16922b20fcc758419d80be14e4b1282510c59065e04595368233172c08c41958582245a0c5c1631ee906064988f6c82ef11241f0416d8d061a24445889c80a7014c428414da5064a0445a89128007000c3d7403d807a25547ee403d807a00e47b74131826e04c20a5c0a3108105164258858826304d4120412980ae508a08dd2c903fd03ce14a885081730a9417d8daa81472a4c6db83328133121c612408f8bd61abc0478098813b0c3474a40998b261724208809928de0e3a04cc5c92a0e00542c9841117f212cc006826304fe16a439d806f0bd217243f691670b8e172c2ec809928de027411d8241040e0bec1a5409d8406055443d8b0081333f8c858909b0dbe39da049cb490c8a2604aa6408f8b2600642d585a70d2a023c2e485cb0b8e17a4a8391d3150a48546f890191286003439d8e8b0fda2d7c5028b99185201bc122408f8b56177c37485f680d71cec0f7404ba6e2207201ad3030a72009e02f857e8007009c0018035006f14e42ac857f00be4c0a001c027000602e41964027800600dc01a804b004e))))) (q (q (q (ReplayFast.packedGroup 6 0x50e438d86e5005e393c6d9909a812b42cc02681c1216200cc01c91d52122552c24c81eb215d00d60268033289649ea016c02d1eea00d404491d5005a3dd401a8089009e42c47f1809520e6044c3c490b2822714bc01980391cee20fc32287190f6623240424089826e0222078c03901e205145a64035805a3dd401a803281e341cc84880391fc638ec0bf83d92165025601681bc806b589493d402d806600e473b802d006a1bfc04a8fe3021203c4698811301de418c56b920703ba0bec71d40f18a7e025401a86ff007239dc016817d022603bc0b940958066099401c91d5000242c429e8095007242cc8ea909100662d3429380858912418a01ac0850ec21c6401980391cee3f8c07890b30c0a04542a2817d287242c46b685870c56003c01a839b2c95045601c8e7721221fcc4668117216103c67f187610e3200e473b802d08fe393c0ee829f2122058421e40858ec200e473b802d010a42cc8ea80392122000421e90b1169a14f404acdaf0e2a07bcab8408584ca00ca02dc0d127464fcc745403780b60212019d0ad007239dc01990b30bf600dc7f1802f0a6602547ba8d3101e2125c0c587130e361c643c287010f66224408a8627094e057426d867309e242ba0c5c0951eea00dc7f18033216600e423f82091c9e077414f824a812b04dc01b809500ae060e99a909082c336bc5a64095a15a00cc85991cd2122124c01b91cd21223f8c8598039026e41cc71d83d900bb04a45a64037806642cc01b8f7500724754856909109260004858801f20e6389484182db03d22d345eb4037806600dc8ea824a806f00cc85990ad092e00e485891d5000100ce85680370066017404a818b1ee9025696080950072552c0c890630a8e48148398e2521060b0c063932d143d0256962805f122d01760199073215a00e47f18e3b00ba3dd404a91cd0a7242449bc9063058a1c143898739221e0bb41609038812b015c960909080bb00e47f1803302124cd40f64033806e42b401c81371eea12540788491212242bc2a292dd24724b2c9bc90b1210600cc0b087811fc6393c4854037807200dc104805d012a07741608e4e812b04dc7ba8547250e00ce0b0803280bb00dc01c8e7720e638ec10182112072025410485471c82203402e4037806e3dd4960817f826e022409b907327da180430382ac8113424401c90b10002015a01bd0ad007239dc0168037011214e496e93ed02fa181c83182c7059a41cc841936324720ada044c109007242c40bf9091000214b455b9239011105fe2a291d502fb3f8c1688173a6f2418a01bd0ad01e200e473b802d02261bf437f86e30e3200dc85882a1287242448ea8fe2806f00e496e8037056a39da0b7c039077605bc7f18001216208c456b416f877600e40e49433153a045e01b8b4c807304e401c40899fc63dd40448ab705a24b7c8314089a15e42441d091e51d1615e40b28d6f210500e60229073026a3dd4848811700ae42c4021808920c600e48598625201a40e201cd073026a3dd404481172122015c2a3804303be50f401c4089826a3dd408b909100ae05bc8598089278905be09a8f75022e095c8584057877605bc09a83bb02de2b647f1853520e639dcaa5824102e6015c0be8f011d1605fc0c1882f04bd05fe4d481ab23fd05f656c83bb02de552c120804711e2025c0bf81d32105015e73b805700b240e46d7909a82e73f8c20382c505be0b5c83190b325be420a0b7cad920e63dd4411816e828b41cc7f182df212205141ec8daf02e6552c0b78a6e82e7353429b81ef046e55c20a2cad91a9a38ea094c53702f903466e58232810b015c858801f20e600c404290b30e46418c17680d1283e1c82068d3550a9622ba042c057006219ea02dd039212239dc01882eb00b610f43ae91cb01a24d5484d854b03e1016e5a687cb104d000673b81c1212215a43f9875d0e4e00047ba804d00b6418c07c812920e6080c0eb903902e642cc90d92c50a8e181c39193c104c608d438b879f03f2051419482bd20a602142c5824c82e71fcc3af86d90ec21ecc1fd803102e504a602690910fe60fec2b48031048640e40aa812880b700047ba805b037506f609b8f74837704dc839405b80023dd48488e7707f62f5c1618e252105000608482af212239dc3f987650dce1c0c1fd85690062016c839820300f60014000868105b242cc84186070d2256c202dd091032204243f9875d0f0a1b5c1fd8569006242cc154909b00b601641ca87c505e242b4a3985fb05ee06ec0de88cf2072414c47d822303b50bde07884370f0a0f4c1d680850812106485142f18ad2481c08282eb2072055432442af855e42cc7ba906301de42442b4954b0a5a2d442e182cd02ba420c9b18f0104fe2282157cf7520c642442b4954b0a4d0aa63f987650dce00c42b48c0b207205546ea41eb81f6121c25b848920c642cc83982af20720fa444f86f482e70134296864502e6188446482db03d6418c841947b215d095ea1f9072807300e481c40339e0200cc12b82a923aa0ade74590912c8e38fca22823d041208c481c85d92162552cb2042a984ca42b412b90af0922151c0849083031e4de453582cd20c5095e13290ad0a8e4de491c862f20c6420c04b82cd14d6062e24a91d52121058678081090316058485792392105092e29b8117049605f45a6424ba166) (ReplayFast.packedGroup 6 0x221c2c9947d0fc2444c88084291e2903ce0228135027201ac07988dd17f203d2079c049008a020c0978135027201ac13b862909f613c408a8e671d5a12d425b84890c1258940798309020504564f98c6482070554555890e80d701ac317868f0d1213fa035c1150c16040c29f806b0c650456081806b1a6d040e081862e82270864a0e87b082071a0c03086890d7a1a4408f804502060374567410380c204d440593490d061a2435e89930d22047c347853f0272040c46980648207147c303894e80d704e4035868f012e0cc4a9b81390d2204d4041811f02da14fc02285ab159e040c30393070e8205547b5859907b628ec51c41038d22047c56785ab0d1e49dc0a5406b8efe1a4408f816d0d1e14fc022818d026a040c0358df50109040e681806481ff553477b406b8b4e01ac07f8cfc80d70034037806a81ff172423889c281e31b3c27f40e389524b5a06bc86d13c90346057861d1cb502be05689db015e26e2064c4970df502960648afd014a2c9c36680d7012e29240d980f1074a1d5c58980d1099e038a068c0f101ae025c52480d1161a2c7c26f83bd266a44aa078c0d7012e2924b0b8afc81a3029458f80d106a2032457e80a5164e025c52493150eae2c4c26f80e3915a273206bc0a501a3012406840c9814a2c9c586846f1399029605280491491029657e80a5158a03c45948b1301fe172c271815d03fa0dc436389cd0da6079c064882d0e8e066c0848b2515e6038c1279343241201c491580d70e924d7207fc0f116522c4c0ae81fd15fa0dc436389cd15964d2c2358b0c81e302942d58ac4814b2bf45898b1f09be029459489cd161a11ac0788b1901f711c400f40f181520db445382a325b22c942018af309d24c7a052c9cd162606d44f887510f761cb43ab877b0e1602a4416836d0192138c13788e70cfe484c052847f0cae1954174846108d61c4c8bd8767081e10ca068cb2914922c9c57e89cd0eee2c4a04ac27d0cba385a044c46f0905017628d805c810b025c348851b0415019e28d818f038901760c7820a80b70e1c04b838480b31efc5a640579e0e42ec212842d21521f4c84b40539c6e18fc9ba404f809e014a02ac055140227d4063405597162e0418a8b9680a730245e6831518bd013e3f282ee8083313c23789fc807306cc0da89ac80533fac84c8603133a1baa008c1370082013c008803900220104026853705fa562a008c00d0052011c0278041009a098c02986a70482004404f954b273e596c02a84f915bd0156027804100b2013402a8ad505be0b1416b8c3300ae418202cc04f009a010402a800d2a964e7cb2d8047013e016473a842315aa0b7c16282d71866015c7354059809e01040268055001a552c9cf965b008e0fec8848ad505be0b1416b8c3320ce015e96f897880ab3f7472483fb1fd100460068029008e013c020804d04c6014c353824115a62c04008801f10f6271423695a916150046026804f008e004469482df05ae267478f869102f50046027804d0082011c0148011001e0034b2d859319fa33c42238437088a015476f8fdd085a3f9c6e286f480ab2e4416f82c5039e0b5c3898edd0dae015473f8e6b0a7e06dc8f688f880ab01548468c01212d015602a90bf0d2206dc3a14055980208348508691036e20a49b240538d4e39b48368fd920f240b49ed86eb0e262a3c4c386d72cb633f4b19906e8047008c1338df91fd500e629b8868806f1acc4818861061100d6302890c80673de44008c24806331e41598c8908ca286a017c5cb0b9252e200fc02d003e00cc02f8001144642ca000c001006647340188039169a00bc01a90731cee426c02c93a71fc500d609b8000806700bc0298000806300bc0198001003e00c4029402f800200cc00f8137006a47540178031012a0222018d1db096e4f5c03386f4805f47548488033000204dc839802d007239dc84d802f044e40e43848084805f426c0198001006a42cc8ea90910a6200e473b8031026e41cc01682091bda42c2000c03900663dd4016800120e6122412240019eea00cc00f80370002382c859400180023f8c01c802d05d24b7411d8daf005d00de00f802d083e3dd4000801f007200dc8599239156e015454e4037a1223f8c174849f153900060168033007208c413290b121664754848849f0001007e01b91d5006e007c0168209007239dc848958d000242c4113805b207100de0168039006e42cc02b824100be14e4ac54057806e42cc00f802d0412015c848958d02de4fbc55b4057806e42cc0198545049100de99a801f1eea3f8c17490af093a00b4104803921222a7402e9432803f42bc00f8036806b03ec01a4037806603ec02991d52122022424c803680a704c4016401f805a00e402f801f00a642cc29c81372b15014e00f91cd212242bc24c813701e1007e016805f239a42bc29e8291032a42cc068801e806f42cc01ac6050239007e81c801f239a4244016805f0ad2082401c8e77093200da016c0391cee00cc01680572136016401a800f003a005c07f810301f6161c14d80490da613fc09d92dd017a51f4400880521222d3420d80531fc6077440d4035806600d40164057a7ae005c01ad62524ed00b601680351eea0154859849f0305015601986051ae6003c3c482292b1900d60198035026e015c02a9090805f00e473b90b11fc6)) (q (ReplayFast.packedGroup 6 0x85c3824105816a181c11440b5800a00043818111016a127c7f5871d0e06044405a849f02120eec3828105093e1c141308e7e820b309408281f4816b1c0c088810907763094002932b04ea09fc3be40b38002001601d87030222127c70a81090776048c002803b0e0604340768111092a3854059822f044a010c05a826520c902d62a381c1155207440f0920515164aac75980b5100502ce38e82090e0a1c0c08884951fca00ec381810d01da35ca03dc8e30165001609d871d04121c1401d8703021a03b40028111092a3854373814f02a601ec6b98e5707f6409203dc03b00f635cc72b41538dce1c0c088803b1c2a043400282090276053c0768495032235cc0a9413d82ba04f4744415d87de0fec86f41539d0e380c873414f892a127c01d810920d212247398e031d8904ee01d87031c2a044424f805f02120eec48b8123a0d21224612410789360442080cd4d04b903f63488b4081030204000807f01f90206040800081fb04d407e8019279204bc14d8185024629fc25683370fd611cc2e78df500cd03f60a78196805f00bc2fe40ef81de012452340ef9646029431c8b1d139606c456e861d15f60da418f824681bb2c441918c90805f0ae401780fc80a32ce40b685e902460cda009c19d0026041ca0190bb212e014421684271e0e007c30581c726c9014609b93ef211201448339403212e041c85d80131ef6126c0778165059a04ec1e09647273e552c2f985eb0d8a1d0a028d403212e041c85d80130a7e037402881d1211103762168f07038e5442028d4030a7e014406e945280a3181c08390bb00a2025c9b24051841603041a34013820e500c29f80130a2a331c48b85b31a06335c15386890d2242ec84b90a9084201442f1810080a3500c00981070a7e42240a9921b239248fc006818f0a363c1c02882691355054e84490672806041c7f482cb026e04ee85d90972112419c7bd8b9112c5041e3479403198e1f54347853f2802500c6638189003e04dc9c184fb2b52041c1ce411f823e2b6a091c55705c503c62df9042815b02b44ec8b6b08d62d8a056c0ad009226aa056c0f116f627640ae8123018202b427c8f00824705745b588ed018227640568b7116f22d8c30c94b328063d22078c15d13b202b40608b6b11da1b440788b7116ea2ddc23b813b16c617040919323125904ee27f81231e8503c60ae80c113b202b45b58b7109d22d8c99a94b2815b02b40548b6a81af0cbc72d80d681c704ec36a40898c3a31aa01ac049006a270452184e3164100d6267803509be038c4e48b0515f22c740528089063e2b5a071caf913922c1423580a501c61b2c58b80cf115216ac56140e388e203c201aca3f014a290c2688a451066133c51c861d00024cd436884ff0cc6038c6848a4102a600d441e962502620c4a071d3350da213fc14580e30de20c4a071c65b2be2038c2228df081733b3c784849f1df502567bc8c250b0e05ec6d480951efa042c1ed80b909d6427a05cc58702f636a404a82a520d238fc0b040958b0e05ec6d4817d1ef2187430f849f014a05540b98daf1ee20fb404a8f690d2a057a04acf79184a481c84f8745245202e404a8df318d505f661290991ede24f430e82e1240e029464b82fb02a905ee85f820f1ef505de09c830f00562ce45a640e78f321bdc251819f0326039a0b9cc35190905be225847282db0a6c4a54161859e2bba0afc2cf05aa3db2029c0530615052e18c88eb06220c7c60d4095812a490a0a4c59d0b690496092815e828b11ac30d413b85ca13b2098c55d02ed04760d48836822f0c941284115815206c49474113808a24c4771410383860af2079c1c3069d009601288bc8107047c5f54065850a0192035c6b30d75015e2ca860e808f011c4784001808a032c02b8083026a04e4000925500d6040c07989012809040e08980cb00ae020c09a81390002495403580f3020649dc2438f7909d22aca089c0cb00ae020c09a81390002495403586d32b52011470e80f3020620f41ae8c970fda303a081cdab063630145eb40f3807a0bfc6d58c2506363dac83d906d20f241d41698b650ae23932065c5372aaa04d400092550b0e0a6c94a85ef0aae06344a586e90cd2148c032405782720c1402480450272000492a806b026a36ac063818d026a04e407f85db114215c484b90bf1ef6127c058403f84560c0c139402d8a9a044a000ce4b026a04e40168001008a116c0358dab018e015c01f84f90291015e6d582630be216ac83c8b5b0ae203ca01fc45b17ae279c0658bca805b00040228331010604d409c826300d600b428885ad0b5214dc2a184f9009249dca9b8759014236ac02b8a4e805b3a449838b09000201ac09c81351b56031c27c80451ef200b42c38da903aa2b5a016c5f10b5603cc2b881d4800301147258135027201ac6d580010b5603cc09c8001005a00fc09785a90b46006418e87411c624a3455540f395a226fc56984dd15c22b540da86c706ee28e423583a509c61312000c001005b00fc09c869b0e8100062c38001066200b45558155101603cc15f803102aa01849c78e5081e73a2c20d84fb0b2633f420b938f040d00060358587155600045558b0080032c2c4e2846d000242ca01fce4b026a04e4131806b008a03cc01f89f316b503ce022813502723dac198826300d603cc2158f13160e) (ReplayFast.packedGroup 6 0x242d3933500c607bc03694650d7d018e08885c90d9e018c035854f08e213fa088d33500120fa470e81ee821b1d643ad41079c3a0f8ca0d81ee805b00b47b78f7111323dea082d06f20f22264836402d805a3f7c437908c805b00b444c90bb1fd2126c26b402d9722425c0168fdc81eb0afc0bc40ed84ee274a075c009052503961c482891ed9037eaa485e0800b00144be40dd8aae15543f5958281a3004442540478092011a064c00914c502ee6b282e105923da205ac06f19f902ce127892a816306c49a740a381461d6a050c1b5036626da04fd45317dd02562ad81ee80e74884092407187fe1db492f401b98b202c465780710eae1c2c3a987d70d9632ac0248aad14524e645f9885306d2006c26784e9195a571c01440718d96012455694b117e5006e5148049155a02546578cab0c721b4427f845b18ea0124556809f145206d400d80ad115203acaa8819b033e01cc3a987570f2a1f5c38580e7094a05a401483f507a2191c17980c880371b4427f845b1452027c9a5844118ea32bc655863901be03bc0248aad036a0a6405883a30ea61d5c39f870b0dee028400d837f01ca30e45f98071028253f40b48c150212210a050c45b266a0282058c2ab195d02866578a290ea61d5c39f87d70dee006c0728071087e15a4158864e803728a40cf80cf0036329460a875b05f1027e3658cae812b02ac014401b819a033c22088151949002600d800880cb27dc5b6405986a2016434b4057828a00c2004c0570a7e143c0a480090f9a150404b88170a86144409b84850cc2030406b88e110b9002602b88170a1e052404b80c10a7e1504288830f0d2a002402d806508e6111478d931f023203d2032c0570a1e052434a8f848013015c28781490a6e150c288850d0fd604e4004823b0602190a02bc3bf0b6616d404b86d11a06025406080570c260d6c77c905f1142035c03285251c460582032c00910d63984083822f0266019204ac3bf01fa16d42d985930d2a025c1538e0d070a4c7c99a81191bea00a2004c09f0ada00244c48097266a160c05081370129028606080a101623c1a04fc09f00120efa04fc0090b6902162ca818680130004004401388b6004a02cc35b0cca0dca028c001273d00ce33982e6805331940148c9118922f8c18f80f4805301646248c910d96012402885ab0416312450a802900be00ca028c029142a017c028405999220164649403396d222a4067803280b328546248be3277a322a028c465006756a46434029962232440148a150066007c632807508e2321c0678c4901ba04fa019ca150066321c2328c64806700cc014845b0b924cd4000805918c900ce36980299892037407a401b82720022009c013001204e4009c001266a16a4ad281ef0b92172c2af92411556002c00981df0d4d004e580887b003d002609b830f0092006c2d580090052004c99a87d506ba12bc083817080270144004c009026e15a42f88147099a004c00f9335169a00cc1ce4009803616a400485c9010a17c40a385ef099a096c22b84b909fd02162388051ab4e00243698051064e006c00485ab0da60dd499a851315560554ac04051826e0024024801b005216ac92b8327061e0fa417d84ff0c5e4cd42788aab2be61cc4667817080531b4cad48049003638340048e3f0b56098c02886b50bd6023c00f84ff24724cd4233812b083600a463f839c80a3006c02480090b52168c2d58137061e00642fb838904260cfc19c83270e860d043f180ed2bfa005a00dc051010a012400d80c10b4e1b3c004932b09fe0f2434a80bb013d0216024801b0182169c004932b003217ac2f88085013e041c1ad8dad240a13e41d4409f834e02d2042c0b3064d006e004932b0092021422d80c1266a006c05d83b7071e02d2042c0850be2007a042c6d300124cac0248137286a369499a9365013e069441b80d108e20f8404240d189fe13c40ac838b068a19044078a18813f369409b879b003e0216a1a9365266a13e42388f7902ee179a00dcda50915005e99a802a8013012409b80170b56169c060933500121a3c318860b1d160212004c017266a16ac060805f026e00243288c33013e035c058810b01a2082a004c017266a16ac060805f026e1764450820918063b3c77d8f071c563c2405c80090a5a3b7c2bb8892802f1b4c317805f002e17ac00d80bfa66a552a00dc0170b96017c2ec898b020a0e3cb2e827f0506094ca6080be802f177c02f830f002e006c0838373051216a40fb8551079200ac145825327e613e46fa4107a66a25e200dc05f071e0e2413f85a903ee094c1e4802a802f0c941048137061e262c07685fd240e08ac00780170796309400d81f7020a0ce413f88c703e50416a60908a80370e3c8e7908b1cde3db400d8fda81db262c076838f01822bbc1aa8ef881db262c22d80ed018e2f1c4f18a6717a633cc01c84c52a2503b6577827f054902d677c8975157d02ce45d838e807758dc0948c44800b1c0c088803b1c2a001424a90650e06044401d810d01da127c70a80051ae641a2002c00500761c0c08680ed02221254083874b0e3a042405a80b3020a04ec31786730d2251546b9914502462394955826306520dea09dc105016602d401d8703021a03b40888495020e1c740c8813b0a7239643828d73204504ee9bc80b482470eec7618f5904b2))) (q (q (ReplayFast.packedGroup 6 0x4493b808c814b011401a803f09f24cd40068d4105c6002402480730052019c3ad812701220034004954300d5024600480910481019e006803f1a820b8c5c493351a6e13e401a80e5008a098c004804900ae01cc257802907ce274c140828317fe19aa01fc03f003d00d6022800d0b0e03940528263007e002400f84f91a6e4cd403380ef006a25c2077cb0910fd019e00680090a864fcc13f91e927f603fc56f806681cb00c40068009041200042c381550d4e150c45c81df17d2002c72840a1806200349fd93a9039900fe317804901ca00fc07780f5001a2ad405080f90d4228d42358c9c81f332d465b8639063e4fd412340f581de00345c789fe81df0034234804108de11a4077820b143a0cac35040ef946e26ec519856b0e65039601f800d007a03864f2846f17cd033e0068086807f0024a6080cf001a008401f89fa819f005483d4031819e0034018405791ba49ec285403180620a5c02b8020819f007c065c00d08e502be38f81350119027604e881880cb02bc03240c5801a2fea05ec00d10d502d60048daf014f08e4021823e81030034040405780ae00c422f8a06813f2c0423689c4807b11ac23489e88033006401e407b803201ea01dc0190075025600c85d6804b0064012408f80322b3a045c0190b9d01fe00c888c80f300642e6406d801a16ca021c079001a010c8ea8dcb027204d49a484f909f6007c043807f0a8e4acca00809f280a01b46174087803600a42348c3a80ff325c6128793111e01b203cc04309f2000402191d500fe372c09c86d101ee1a1413b88d500db2aac4624043801a010c097800100fe475403c806b026a01b411e806680d70064035407980da000409c813500864d8c045814d017901b69f9813500024754021801900fe3de4097802900d73a2c6fa85cf08e5018e006802080bf0034077404b827a436c86a83f51d0500865078c831882006c0108bdc808b00342da4021804231f201fc46d187900f614d82910a7a2152016cdaf07ce15849004015802a284418f89e2802b003400a846d18cd0056641831f18c1004e39482be801b002400a85a9266a003402f80cb10d100360098063002a4cd4006845b155616ac024898a8027003422d801506ea00243698013109200b414080490286550c09388b0805b005400480132b521b4c006845b0bbe08241ba8063266a2aac2d58263005a00f411c81e3007e023c20d8c6d140a30f45cc8c630d8e266caa8403fa0fa3be44e38fda807b018c00a9335001a116c55581351806176413f934923a241f4844903308525902016c209001a116c03185d900120bf413f907d20fe42244d780791cdd004e00a80130019005600c8009266a1b4c00a853700be0a54065809507d5005699a800d08b6018c55580491142030400a8eb5005a3bf200ac03d002a387a01ec6d3001a116c0318049266a2aac2fb88a10182003422d80630b923bf40168ce3011e385c530402d88b6106c3798efe802b003422d806304f5003607d803f001a00f403185d900120004104805f008a007c0c684f9026a02d46fa8c03020a0054016403f801a018c01f800100be0114555403f801a011401e818d09f202d46fa84f9031a04d402285f100c623cc4b295690092058a00ac03d0fee003600a800c80472494a8183fb2cc1005699a806a801b4cd400f84f9003e003400485f104824fcc13581ef0be617ac01e80231bea164cadf8e1f19fa1aa42db87cd002a259c4ab4023807a00fc1b780491141003600f803d0046150c9f980c503b2002c006800903de13e467e8df5007e36949998204807f17c400480f50d6203fc6354023803e17c400486a70be617ac0f7803f00462b4a01fc009003e17cc2f581ef09521ac49b24023930636ac01180f9007d00f601e804b00da007c13180630bb200242f882fd0d4e2c0401a84f91fce39ec85d86df213901b699a803d00d5012e01e91d5009601ae0318393003d012e13f803d009601248ea85ab00c6176400f85f100d628146318c6d187a352c10580cf0d8e4d14737907f20fa4224053821d113101ae13f804923aa0a0403591d120fa10b427c908680d716ac4c5404ba3aa0a0413a827f007a168c2d485ab04c6007c00481ef00c600642f885eb0be60ed4836907920d6413477b852d010e012c03589871b8a56fcb1a8693120e2ae2035cc6d187a0dc423c404b9dee41dc4cf816708f100f60318009008a007c2f8803d009630142f585f3269200242d485a300d601142d5806d01c2136409a84f9021903862d185ab0be2002413f93490b5201ac2f585f3009209d403185670d660544144813509f2039439a81130eb501b6254863280974d2400485a90b4601ac14088c5009501ae00c8854809717c40aa804500c61764004903120da41e48378ef70aa6230427c89d2807b007c2f8804504c6018c2ec80090002082401e906d20f23f64837804b02d500f601e8001003e17cc2f585a30b52006403588c4807b007c2f88009000208242f985eb008a16ac13180630bb201b44b08b91180a04d427c803d11e655a416e947f212e42342a680e10e864262036c01f008a13e405a80911be901ae0048117152d018e004806b00c616a41f4810680c7002403583e9126a01ac031887680d701ac000805f2b5101ae004806b00be36bc11f406b80120a64a43893480c7) (ReplayFast.packedGroup 6 0x16c38b8103157a15ea022c0451ef9011e01e8f7d0042011683482c7001241ea010c271004100fe01e803f23ae0106004827f0c7500fe6e5803f0462089c31d907b128240fc020899d2156372c73f853d1efa09fc0188437053a415c7e987750dce01dc59c87ac808314f413f859300d900fe8ea803d801236aa01dc03d001a14dc0ce8e25017a00c401a85a50f9a58dc0948095007500f600680ea806f003429b81012ae100b6076804480470904353805e80430cd402d4011826e000e0068049004204b40238003004600b401a84f92592274c01b85ad0b4a0044462810f12a100de96484f9010649ec6fa884f261e0bd2016c023004213e496480470006274c3178067011e2312011c02109f24b24023800313a604d4011802d007a245c317869100ce16b421f93790586012a016c023037e008427e8049005a235401b8687006900f60118003037e008427c8047025a04d4964806b009a152400880bc804700840df804900460f9c0b7850d0a2e1174008806c8047008c01084f92592011c00181bf025a00440354023808e4b2409a804901ae02f447e4019803629ac22089e7019a1f9c05580b0800706fc01084f909fa04b4239845b026a01241058029003227945f38bd317ca031c3648639004600b401e803f170a0e5c06687e70b7e241414787c70f7a000c64081e30dee02a4329869700a60dfc59b403f826a008422d847300322f940968023037e00b401e802909f213f496485d5110a07fa01ec0c717a62f9c9648615122e24141da8b85102a2c22011c0c717ca2f4c5f381bf09fa11cc22d80230c2a196c47487d9120a0f9c5c280db0baa08b40d7402388b613f45f38bd317ca031c5d78121004600a427c811a804718e423a8885094616ec01f8796803300a40df802109f213f4964812d026a0124633801900464c2401e83e7026205bc32d88850d1a0aea01ec13518ce4b2401e8917273d00f60248135004213f40df8c67003204b4011803d09f24b241a88029041611cc00b832b273e116c2b4963704aa4b9402b80550bca013a01ed30925920d4c01b843f1186309c0ce82c9040100de1f3813102de196c01b4023841606fc27c84fd2592008c01e83e7026205bc0cc92b3006f1a344fc4023841606fc27c92c9004600dc1bf8e2300ce03742a44037805218bc6408e9714e213840a5402389fa0f9c098816f033215840dc401998ce012410581bf004213e427e92c9026a00b400c803d0052082c02392c9002e00dc47e8023076a138418f8ca106fe019201bc12d006e0c3201ec0291156005c8ed8369114610fc18f819d1936135421a4019826a06fc0168c672592012401e8353087e067400c8982807b04b409a81bf005a319c01084fd259200dc186939e806723144e94021804213fc3688034804306fc964813502120124267801f010e00d42748041006600f40108c6108da1874508403d807a11a4235861d146900ce0388033122e196c0f240718042318423689b11416283423b84a10f221c3413689fa808301c402089170cb60794633407180e2038430e8287143901c60448c608083319c019c0d327ae06b200bc017187a010457b8c510ae203fc27480b2802f312c61e8c5100822bdc2b889fd00ea0124105832b01fe1b4427f845b002e03e42388071188d005e628802901fe1b4427f845b002e1f7461e804115ee15c46258b092995005e6258c3d0c72005c4fe804115ee01d4024820b06561c2c3cc874d0dee1004074819f0946123424a80fa802f27f40208af7187a01d4024820b01ea039c00b8c4f0052314408585710c3a19343ef87250442087c0e481cb03c62d5c2d58c53006604d409b80c2802f30f40208af70ade005c059c0b31899039e0208b08816703d4024820b0082312c0148c511612187408584d508ee0eca00bcc3d0bb20104337815901661b443dc85871612005a059c159187a010457b856f0bb20124105832b13fa0e342a8874f2aca311c5c980db25ca1f8c0d7860d0fd24224059838e808300346278c3d18a201042b580e70dee03da073c9fd18a203fc0148c4f189630f404b820b020a2d5c020810706f215ac31c80f7015302a438580e7092e123c08a41078ad61772082c0ff005230f43688105001a010400f847301b6175440a87d1079a13a433193350cee07fa082cc4b005230f46288b93020a313c02089050c3a03d2082c5ab01ff00346278c3d00822abc6288c4b0ad61f6a07dc20b0656307c1a9929881f3313c3648c5081eb00345e689e101ea11b45e440f5818e00345e68bc70ad603d407bc7c70bc103d64f0804914ca2f1c3bd8bc9015652a45e540f384f22fa401840ef94e623bc0c040e5801a2192042c7a3010901ee097807a806f1aac01b408f8012023a06ec00d0dd902d600680dc815f00340c240a5801a08f2050c00901ed022e0048276810700341534073801a020a017c02f10cd00de35a803680cf00344c4403f8f861f0201ac035008a00c40068009007e13f427c8d41266a2e24171806700e6150c9f9804304fe4feca98823f016a116405081a5236a03cc144939f1e3e37da039c00d007e35041718b89266a34dc27c8035008a098c004804900e60f9c05280e5011604d493d810f015e21d415d94c113320d9a045c00d00622e2427c808d090a0474045931f07120a2404e40e5801e)) (q (ReplayFast.packedGroup 5 0x3c002801f00fe4cd400480150da2025c34b80191326185c009401f800a003c0019335002a1b4404b85190cbe00c45748601095200440728009011e007ca84806114a5007e00480128037000c002800f019616b433187cd00361114a7d8078803700143e6800f0b5a068a009c0a70025005e0048033057d004e028815500c628fc4e28af5007a004c5644015801e001400180150f9a16b406585d50345005600183fd0195003e00286d1012e00240609335018a019c00887cd023e01640058543013a1e3c01040058012000c99a869106a2116c04b800504fe00440798dab06ba03d400d8441007203c2002c005008a025c47b83510006116c0078b59007e037a007c003266a1a44008835c8017274c10d400380124cd436884ff00061a1402680af15561ee43149284800b003c13180fd0092098c0079335000a0044a238f78800b003c13180dd002a003c008800504c6005c00480fd0016211404980c6802f0024007826300b60cd40088005002e008c00f865b0aca158c99a82ad20da3dac82e802b1021008e0028263048201ec0978084803f0014008800f04c6016c19a8017067a0cec034889a802f08e471b81550636166c56b401584c602da007c00504c602dc1468595006a003c04d806d019614fc3e683fc801f098c0028011016e00d4004895d00924cd400f80cf001e1a3c4238036801f4cd4745805c800b0014011854304c613f490d84f9002d0016007826300124cd47b5906d00860054005907b192e033c00f80b709f200b42848004802b00240249335001e4d740ce80a5042a40b48358c2f1529003e18793350086003c9ae9333042a4fa4051400f80860c3c99a8263002a473c01a800f0f9a4ccc04c875a802b150c1318015016a009a00ac043061e4cd400a835d26661d6a01bc0d70171008e09a803b0029005e7128072802b008c004801f006e4cd400b92c7008e098c13a804b002a41e48368ef7209a14b49f34015802a27ea025c017008e00dc031801f08da0afc01a4017806e018c011801f00124fcc025846d002d012e1049335001227ec00a8e6d20f241b4541807c808f4cac011c00904821a9c0238022802f005c0258a04809b00d40458e9101422312025c01524a1011e01b809f003d00de05f800925ba2d340f492dd006e2d3200cc5390529003600680188037003400d4045801a02b2020c00d009d00fe0068380807b00345e04031801a58da010c00d10b9002e0048dab007e00f40048543006218ec05d802104fe055c0058e3e807f002431d804101b900f601e80090c7500f601e803f008e011413f81570a8638fc018800b8fee002c00780c917d2) (q (ReplayFast.packedGroup 3 0xc06584472812007c03f93350012025c03786f500164ccc00b875b0eb205d434180ef132608fc18b4001801e16b400180cb003e01e40048013000e1164000808100224d72003c6650d061acc00785ad00060014065801f00f2006c99a8009002a116c36880970896217c00c80070022038c04680c7005200345eb4019801e007c03f856500124802000c0130d061acc00785ad00060014065801f00f201fc00486d1004a11640d480d901aa00640fd8309000203449ae40198da2078c3328683000a003c0018015012e056c00893350012116c01780e301ea031c365801900160a04048401980aa27bc68680408027) (ReplayFast.packedGroup 0 0x6a000c27c86d10036001400785a50002105c00e81a12bde)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31333 : (runProg 6 (evenMask 217) (s31333,get4 s31333 0) p31333).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H4_R1_H1_R1.H2 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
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
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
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
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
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
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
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
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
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
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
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
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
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
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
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
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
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
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3930 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4381 := (m.poolC true [25, 35] [16] 0 0 (by decide))
  have Z4382 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4394 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4413 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5979 := (m.poolC false [3, 24] [46] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6267 := (m.poolC false [18, 39] [46] 0 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6295 := (m.poolC false [20, 23] [46] 0 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6351 := (m.poolC false [23, 24] [46] 0 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6355 := (m.poolC false [23, 27] [46] 0 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6359 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6367 := (m.poolC false [23, 34] [46] 0 0 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6435 := (m.poolC false [24, 45] [46] 0 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6614 := (m.poolC false [36, 45] [30] 1 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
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
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [18, 23, 40] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [23, 24, 40] [] 0 0 (by decide))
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
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [23, 36, 40] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [24, 29, 34] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [24, 29, 40] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [24, 36, 45] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  intro h24 h72 h76 h88 h90 h96 h100 h102 h106 h108 h112 h118
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u80 := (R u112 (R u79 (R u76 Z791 76) 79) 112)
  have u44 := (R u108 Z2242 108)
  have u107 := (R u112 (R u108 (R u76 Z2275 76) 108) 112)
  have u124 := (R u112 (R u108 (R u76 Z2287 76) 108) 112)
  have u48 := (R u112 Z2454 112)
  have u49 := Z2507
  have u113 := Z2508
  have u54 := (R u118 Z2753 118)
  have u63 := Z3230
  have u127 := Z3231
  have u111 := (R u127 (R u112 (R u79 Z2437 79) 112) 127)
  have good : Claims4 f s31333 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z3984 u72 72),Z7235,(R u1 Z3 1)⟩,⟨Z965,(R (R (R Z4857 u72 72) u96 96) u124 124),Z965,Z965⟩,⟨(R Z1844 u44 44),(R Z5591 u106 106),(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨(R u113 Z2940 113),Z6591,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u76 Z181 76),Z4262,(R (R Z7514 u24 24) u88 88),(R u76 Z181 76)⟩,⟨(R u118 Z1121 118),(R Z5136 u124 124),(R u118 Z1121 118),(R u118 Z1121 118)⟩,⟨Z2109,(R (R Z5778 u100 100) u107 107),Z2109,Z2109⟩,⟨(R Z3203 u54 54),Z6807,(R Z3203 u54 54),(R Z3203 u54 54)⟩⟩,⟨⟨(R u65 Z449 65),Z4466,Z7646,(R u65 Z449 65)⟩,⟨Z1376,(R (R Z5268 u100 100) u102 102),Z1376,Z1376⟩,⟨(R u49 Z2509 49),Z6066,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3418,(R (R Z6952 u24 24) u88 88),Z3418,Z3418⟩⟩,⟨⟨Z715,(R (R Z4652 u106 106) u107 107),Z7786,Z715⟩,⟨Z1536,(R (R Z5420 u90 90) u96 96),Z1536,Z1536⟩,⟨(R Z2695 u124 124),(R (R Z6359 u24 24) u88 88),(R Z2695 u124 124),(R Z2695 u124 124)⟩,⟨Z3684,Z7096,Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4026 u72 72) u107 107),Z7277,(R u65 Z30 65)⟩,⟨(R Z996 u24 24),(R (R Z4876 u72 72) u106 106),(R Z996 u24 24),(R Z996 u24 24)⟩,⟨Z1929,(R (R Z5656 u96 96) u106 106),Z1929,Z1929⟩,⟨Z2986,Z6691,Z2986,Z2986⟩⟩,⟨⟨Z244,Z4318,(R (R Z7538 u24 24) u88 88),Z244⟩,⟨Z1235,(R (R Z5158 u102 102) u106 106),Z1235,Z1235⟩,⟨(R Z2159 u44 44),(R (R Z5816 u102 102) u124 124),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u63 Z3237 63),Z6836,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z4516 u96 96) u100 100),Z7686,(R u15 Z531 15)⟩,⟨Z1409,(R Z5297 u106 106),Z1409,Z1409⟩,⟨(R u113 Z2535 113),Z6131,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3505,Z6993,Z3505,Z3505⟩⟩,⟨⟨(R u15 Z741 15),(R Z4724 u124 124),Z7841,(R u15 Z741 15)⟩,⟨(R Z1628 u24 24),(R (R Z5488 u106 106) u107 107),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u118 Z2781 118),(R (R Z6399 u24 24) u88 88),(R u118 Z2781 118),(R u118 Z2781 118)⟩,⟨Z3739,Z7124,Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4142,Z7332,(R u65 Z63 65)⟩,⟨(R Z1022 u88 88),(R Z5064 u102 102),(R Z1022 u88 88),(R Z1022 u88 88)⟩,⟨Z2002,(R (R Z5714 u96 96) u100 100),Z2002,Z2002⟩,⟨(R u127 Z3062 127),Z6737,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R (R Z297 u72 72) u102 102),Z4360,Z7567,(R (R Z297 u72 72) u102 102)⟩,⟨Z1287,(R Z5199 u102 102),Z1287,Z1287⟩,⟨Z2340,Z5970,Z2340,Z2340⟩,⟨Z3264,Z6868,Z3264,Z3264⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z4554 u100 100) u102 102),Z7715,(R u15 Z621 15)⟩,⟨Z1490,(R (R Z5338 u90 90) u124 124),Z1490,Z1490⟩,⟨(R u118 (R u113 Z2573 113) 118),Z6190,(R u118 (R u113 Z2573 113) 118),(R u118 (R u113 Z2573 113) 118)⟩,⟨Z3589,Z7021,Z3589,Z3589⟩⟩,⟨⟨(R u113 (R u65 Z847 65) 113),(R Z4771 u72 72),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z1734,(R Z5529 u90 90),Z1734,Z1734⟩,⟨(R u63 Z2820 63),Z6459,(R u63 Z2820 63),(R u63 Z2820 63)⟩,⟨Z3828,Z7159,Z3828,Z3828⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4190,(R (R Z7491 u24 24) u88 88),(R u65 Z117 65)⟩,⟨Z1075,(R Z5102 u90 90),Z1075,Z1075⟩,⟨Z2034,(R (R Z5752 u96 96) u124 124),Z2034,Z2034⟩,⟨(R u127 Z3152 127),Z6767,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z368,(R Z4410 u90 90),Z7604,Z368⟩,⟨Z1304,(R Z5234 u90 90),Z1304,Z1304⟩,⟨Z2367,Z6003,Z2367,Z2367⟩,⟨Z3351,Z6904,Z3351,Z3351⟩⟩,⟨⟨Z688,(R (R Z4600 u102 102) u107 107),Z7745,Z688⟩,⟨Z1508,(R (R Z5375 u100 100) u106 106),Z1508,Z1508⟩,⟨(R u113 Z2634 113),(R (R Z6294 u24 24) u88 88),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3637,(R (R Z7054 u24 24) u88 88),Z3637,Z3637⟩⟩,⟨⟨(R Z915 u90 90),(R (R (R Z4815 u72 72) u90 90) u96 96),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R (R Z1812 u100 100) u107 107),(R (R Z5550 u90 90) u100 100),(R (R Z1812 u100 100) u107 107),(R (R Z1812 u100 100) u107 107)⟩,⟨(R (R Z2882 u24 24) u54 54),Z6538,(R (R Z2882 u24 24) u54 54),(R (R Z2882 u24 24) u54 54)⟩,⟨Z3866,(R (R Z7207 u24 24) u88 88),Z3866,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z3998 u72 72),Z7245,(R u1 Z18 1)⟩,⟨Z970,(R (R (R Z4861 u72 72) u100 100) u106 106),Z970,Z970⟩,⟨Z1886,(R Z5605 u96 96),Z1886,Z1886⟩,⟨(R u113 Z2952 113),Z6619,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u1 Z201 1),(R Z4278 u102 102),(R (R Z7519 u24 24) u88 88),(R u1 Z201 1)⟩,⟨Z1141,(R (R Z5141 u96 96) u106 106),Z1141,Z1141⟩,⟨(R (R Z2133 u106 106) u107 107),(R Z5793 u102 102),(R (R Z2133 u106 106) u107 107),(R (R Z2133 u106 106) u107 107)⟩,⟨(R u118 Z3214 118),Z6815,(R u118 Z3214 118),(R u118 Z3214 118)⟩⟩,⟨⟨Z459,(R Z4476 u100 100),Z7653,Z459⟩,⟨Z1390,(R Z5272 u100 100),Z1390,Z1390⟩,⟨(R u49 Z2518 49),Z6090,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3455,(R (R Z6958 u24 24) u88 88),Z3455,Z3455⟩⟩,⟨⟨(R Z719 u80 80),(R (R Z4668 u106 106) u124 124),Z7797,(R Z719 u80 80)⟩,⟨(R (R Z1549 u90 90) u96 96),(R (R Z5429 u90 90) u124 124),(R (R Z1549 u90 90) u96 96),(R (R Z1549 u90 90) u96 96)⟩,⟨(R (R Z2699 u100 100) u124 124),(R (R Z6367 u24 24) u88 88),(R (R Z2699 u100 100) u124 124),(R (R Z2699 u100 100) u124 124)⟩,⟨Z3703,Z7104,Z3703,Z3703⟩⟩⟩,⟨⟨⟨Z35,(R Z4040 u72 72),Z7287,Z35⟩,⟨Z1004,(R (R Z4886 u72 72) u106 106),Z1004,Z1004⟩,⟨Z1937,(R (R Z5663 u100 100) u102 102),Z1937,Z1937⟩,⟨Z2991,Z6715,Z2991,Z2991⟩⟩,⟨⟨Z261,(R Z4330 u100 100),(R (R Z7543 u24 24) u88 88),Z261⟩,⟨Z1248,(R Z5164 u102 102),Z1248,Z1248⟩,⟨Z2300,(R Z5823 u107 107),Z2300,Z2300⟩,⟨(R u63 Z3247 63),Z6841,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4524 u96 96),Z7691,(R u79 Z550 79)⟩,⟨Z1447,(R Z5312 u124 124),Z1447,Z1447⟩,⟨(R u113 Z2540 113),Z6143,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3521,Z6998,Z3521,Z3521⟩⟩,⟨⟨(R u79 Z751 79),(R Z4751 u72 72),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1659,(R Z5509 u90 90),Z1659,Z1659⟩,⟨(R u118 Z2792 118),Z6414,(R u118 Z2792 118),(R u118 Z2792 118)⟩,⟨Z3749,Z7129,Z3749,Z3749⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4152 u100 100),Z7350,(R u65 Z67 65)⟩,⟨Z1032,(R Z5071 u124 124),Z1032,Z1032⟩,⟨Z2009,(R (R (R Z5718 u96 96) u102 102) u106 106),Z2009,Z2009⟩,⟨Z3093,(R (R Z6750 u24 24) u88 88),Z3093,Z3093⟩⟩,⟨⟨(R u15 Z302 15),(R Z4374 u90 90),Z7579,(R u15 Z302 15)⟩,⟨Z1292,(R Z5212 u100 100),Z1292,Z1292⟩,⟨(R Z2344 u111 111),Z5979,(R Z2344 u111 111),(R Z2344 u111 111)⟩,⟨(R u63 Z3269 63),Z6880,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u79 Z645 79),(R (R Z4564 u100 100) u106 106),Z7722,(R u79 Z645 79)⟩,⟨Z1495,(R Z5350 u124 124),Z1495,Z1495⟩,⟨(R u113 Z2577 113),Z6199,(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨Z3595,Z7033,Z3595,Z3595⟩⟩,⟨⟨Z864,(R (R Z4777 u72 72) u106 106),Z864,Z864⟩,⟨(R (R (R Z1759 u100 100) u102 102) u106 106),(R (R (R Z5533 u90 90) u96 96) u102 102),(R (R (R Z1759 u100 100) u102 102) u106 106),(R (R (R Z1759 u100 100) u102 102) u106 106)⟩,⟨(R u127 Z2840 127),Z6478,(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3832,Z7171,Z3832,Z3832⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4206,(R (R Z7500 u24 24) u88 88),(R u65 Z128 65)⟩,⟨Z1084,(R (R Z5106 u90 90) u102 102),Z1084,Z1084⟩,⟨Z2042,(R (R Z5758 u100 100) u102 102),Z2042,Z2042⟩,⟨(R u127 Z3163 127),(R (R Z6779 u24 24) u88 88),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R Z378 u24 24),(R (R Z4416 u90 90) u124 124),Z7629,(R Z378 u24 24)⟩,⟨Z1308,(R Z5238 u102 102),Z1308,Z1308⟩,⟨(R u112 Z2377 112),Z6018,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3372,Z6913,Z3372,Z3372⟩⟩,⟨⟨Z692,(R (R Z4616 u102 102) u124 124),Z7753,Z692⟩,⟨Z1512,(R (R Z5383 u102 102) u106 106),Z1512,Z1512⟩,⟨Z2647,Z6310,Z2647,Z2647⟩,⟨Z3644,(R (R Z7082 u24 24) u88 88),Z3644,Z3644⟩⟩,⟨⟨Z926,(R (R Z4823 u72 72) u90 90),Z926,Z926⟩,⟨(R Z1817 u107 107),(R (R (R Z5557 u90 90) u102 102) u124 124),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u118 Z2886 118),Z6547,(R u118 Z2886 118),(R u118 Z2886 118)⟩,⟨Z3875,(R (R Z7212 u24 24) u88 88),Z3875,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4010 u72 72) u100 100),Z7251,(R u65 Z22 65)⟩,⟨Z978,(R (R (R Z4866 u72 72) u100 100) u124 124),Z978,Z978⟩,⟨(R Z1918 u102 102),(R (R Z5618 u102 102) u106 106),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u113 Z2958 113),Z6639,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u65 Z225 65),(R Z4288 u106 106),(R (R Z7524 u24 24) u88 88),(R u65 Z225 65)⟩,⟨Z1167,(R (R Z5148 u100 100) u102 102),Z1167,Z1167⟩,⟨Z2143,(R (R (R Z5800 u102 102) u106 106) u124 124),Z2143,Z2143⟩,⟨(R u118 Z3221 118),Z6820,(R u118 Z3221 118),(R u118 Z3221 118)⟩⟩,⟨⟨(R Z482 u12 12),(R Z4490 u107 107),Z7663,(R Z482 u12 12)⟩,⟨Z1395,(R (R Z5278 u102 102) u106 106),Z1395,Z1395⟩,⟨(R u113 Z2527 113),Z6110,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3465,Z6974,Z3465,Z3465⟩⟩,⟨⟨(R u15 Z726 15),(R Z4684 u107 107),Z7805,(R u15 Z726 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5447 u106 106),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u118 (R u113 Z2731 113) 118),(R (R Z6375 u24 24) u88 88),(R u118 (R u113 Z2731 113) 118),(R u118 (R u113 Z2731 113) 118)⟩,⟨Z3715,Z7111,Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4048 u72 72),(R (R Z7308 u24 24) u88 88),(R u1 Z39 1)⟩,⟨Z1011,(R (R (R Z4892 u72 72) u107 107) u124 124),Z1011,Z1011⟩,⟨(R Z1948 u54 54),(R (R Z5673 u102 102) u106 106),(R Z1948 u54 54),(R Z1948 u54 54)⟩,⟨(R (R (R Z3015 u90 90) u106 106) u124 124),Z6721,(R (R (R Z3015 u90 90) u106 106) u124 124),(R (R (R Z3015 u90 90) u106 106) u124 124)⟩⟩,⟨⟨Z269,Z4340,(R (R Z7549 u24 24) u88 88),Z269⟩,⟨Z1260,(R Z5178 u107 107),Z1260,Z1260⟩,⟨Z2319,(R Z5851 u106 106),Z2319,Z2319⟩,⟨(R u127 Z3252 127),Z6847,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u108 (R u76 Z601 76) 108),(R (R Z4532 u96 96) u107 107),Z7698,(R u108 (R u76 Z601 76) 108)⟩,⟨Z1470,(R Z5328 u90 90),Z1470,Z1470⟩,⟨(R u49 Z2549 49),Z6158,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3536,Z7008,Z3536,Z3536⟩⟩,⟨⟨(R u15 Z760 15),(R (R Z4758 u72 72) u100 100),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5514 u90 90) u106 106),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u118 Z2801 118),Z6435,(R u118 Z2801 118),(R u118 Z2801 118)⟩,⟨Z3773,Z7136,Z3773,Z3773⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4164 u106 106),(R (R Z7401 u24 24) u88 88),(R u65 Z71 65)⟩,⟨Z1052,(R Z5077 u96 96),Z1052,Z1052⟩,⟨(R Z2024 u111 111),(R (R (R Z5723 u96 96) u102 102) u124 124),(R Z2024 u111 111),(R Z2024 u111 111)⟩,⟨(R Z3097 u44 44),Z6754,(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R u15 Z320 15),(R (R Z4382 u90 90) u100 100),Z7585,(R u15 Z320 15)⟩,⟨Z1296,(R (R Z5224 u90 90) u96 96),Z1296,Z1296⟩,⟨Z2353,Z5987,Z2353,Z2353⟩,⟨(R u127 (R u112 Z3293 112) 127),Z6889,(R u127 (R u112 Z3293 112) 127),(R u127 (R u112 Z3293 112) 127)⟩⟩,⟨⟨(R u79 Z656 79),(R Z4580 u100 100),Z7734,(R u79 Z656 79)⟩,⟨Z1500,(R Z5361 u124 124),Z1500,Z1500⟩,⟨(R u49 Z2606 49),Z6219,(R u49 Z2606 49),(R u49 Z2606 49)⟩,⟨Z3615,Z7042,Z3615,Z3615⟩⟩,⟨⟨Z888,(R (R Z4788 u72 72) u96 96),Z888,Z888⟩,⟨Z1770,(R (R Z5541 u90 90) u96 96),Z1770,Z1770⟩,⟨(R u127 Z2849 127),Z6494,(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3854,Z7184,Z3854,Z3854⟩⟩⟩,⟨⟨⟨Z141,Z4222,(R (R Z7504 u24 24) u88 88),Z141⟩,⟨Z1107,(R Z5114 u90 90),Z1107,Z1107⟩,⟨(R u112 Z2064 112),(R Z5765 u100 100),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z3175,(R (R Z6796 u24 24) u88 88),Z3175,Z3175⟩⟩,⟨⟨(R u1 Z415 1),(R Z4426 u96 96),Z7636,(R u1 Z415 1)⟩,⟨Z1356,(R Z5248 u100 100),Z1356,Z1356⟩,⟨(R (R Z2399 u102 102) u106 106),Z6034,(R (R Z2399 u102 102) u106 106),(R (R Z2399 u102 102) u106 106)⟩,⟨Z3392,Z6929,Z3392,Z3392⟩⟩,⟨⟨Z696,(R Z4624 u106 106),Z7763,Z696⟩,⟨Z1516,(R Z5400 u106 106),Z1516,Z1516⟩,⟨Z2667,Z6334,Z2667,Z2667⟩,⟨Z3663,(R (R Z7086 u24 24) u88 88),Z3663,Z3663⟩⟩,⟨⟨Z941,(R (R Z4829 u72 72) u102 102),Z941,Z941⟩,⟨Z1824,(R (R Z5567 u90 90) u106 106),Z1824,Z1824⟩,⟨(R u118 Z2897 118),Z6566,(R u118 Z2897 118),(R u118 Z2897 118)⟩,⟨Z3880,Z7217,Z3880,Z3880⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4018 u72 72),Z7262,(R u65 Z26 65)⟩,⟨Z985,(R (R Z4871 u72 72) u102 102),Z985,Z985⟩,⟨Z1923,(R Z5650 u124 124),Z1923,Z1923⟩,⟨Z2977,Z6659,Z2977,Z2977⟩⟩,⟨⟨(R u65 Z233 65),Z4302,(R (R Z7530 u24 24) u88 88),(R u65 Z233 65)⟩,⟨(R Z1177 u88 88),(R Z5154 u100 100),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2153,(R (R Z5806 u102 102) u107 107),Z2153,Z2153⟩,⟨(R u63 Z3232 63),Z6829,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u76 Z486 76),(R Z4506 u124 124),Z7672,(R u76 Z486 76)⟩,⟨Z1401,(R Z5290 u124 124),Z1401,Z1401⟩,⟨(R u113 Z2531 113),Z6119,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3493,Z6979,Z3493,Z3493⟩⟩,⟨⟨(R u15 Z731 15),Z4700,Z7822,(R u15 Z731 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z5464 u100 100) u102 102),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2739 113),(R (R Z6387 u24 24) u88 88),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3722,Z7118,Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4130,(R (R Z7313 u24 24) u88 88),(R u1 Z43 1)⟩,⟨(R Z1018 u88 88),(R Z5059 u90 90),(R Z1018 u88 88),(R Z1018 u88 88)⟩,⟨Z1978,(R Z5690 u106 106),Z1978,Z1978⟩,⟨(R u63 Z3024 63),Z6728,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z290,(R Z4348 u107 107),(R (R Z7556 u24 24) u88 88),Z290⟩,⟨(R Z1282 u90 90),Z5195,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2329,Z5958,Z2329,Z2329⟩,⟨(R u127 Z3257 127),Z6853,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u108 (R u76 Z611 76) 108),(R Z4544 u96 96),Z7708,(R u108 (R u76 Z611 76) 108)⟩,⟨Z1480,(R Z5332 u90 90),Z1480,Z1480⟩,⟨(R u113 Z2569 113),(R (R Z6178 u24 24) u88 88),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3553,Z7013,Z3553,Z3553⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R (R Z4766 u72 72) u124 124),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5521 u90 90) u96 96),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u118 (R Z2805 u102 102) 118),Z6450,(R u118 (R Z2805 u102 102) 118),(R u118 (R Z2805 u102 102) 118)⟩,⟨Z3799,Z7146,Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4182 u124 124),Z7449,(R u1 Z92 1)⟩,⟨Z1070,Z5085,Z1070,Z1070⟩,⟨(R Z2029 u111 111),(R (R Z5735 u96 96) u106 106),(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R u63 Z3127 63),Z6760,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z344 79),(R (R Z4394 u90 90) u106 106),Z7593,(R u79 Z344 79)⟩,⟨Z1300,(R (R Z5229 u90 90) u107 107),Z1300,Z1300⟩,⟨Z2357,Z5995,Z2357,Z2357⟩,⟨Z3320,Z6895,Z3320,Z3320⟩⟩,⟨⟨(R u79 Z660 79),(R Z4588 u100 100),Z7740,(R u79 Z660 79)⟩,⟨Z1504,(R (R Z5366 u96 96) u106 106),Z1504,Z1504⟩,⟨(R u113 Z2623 113),(R (R Z6238 u24 24) u88 88),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3619,Z7047,Z3619,Z3619⟩⟩,⟨⟨(R Z911 u90 90),(R Z4796 u72 72),(R Z911 u90 90),(R Z911 u90 90)⟩,⟨Z1788,(R (R (R Z5545 u90 90) u100 100) u107 107),Z1788,Z1788⟩,⟨Z2859,Z6507,Z2859,Z2859⟩,⟨Z3861,(R (R Z7203 u24 24) u88 88),Z3861,Z3861⟩⟩⟩,⟨⟨⟨Z164,Z4250,(R (R Z7509 u24 24) u88 88),Z164⟩,⟨(R u118 Z1111 118),(R Z5127 u96 96),(R u118 Z1111 118),(R u118 Z1111 118)⟩,⟨Z2096,(R (R Z5773 u100 100) u106 106),Z2096,Z2096⟩,⟨(R Z3199 u54 54),(R (R Z6800 u24 24) u88 88),(R Z3199 u54 54),(R Z3199 u54 54)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4446 u107 107),Z7642,(R u65 Z440 65)⟩,⟨Z1366,(R (R Z5261 u96 96) u106 106),Z1366,Z1366⟩,⟨(R u112 (R u108 Z2491 108) 112),Z6050,(R u112 (R u108 Z2491 108) 112),(R u112 (R u108 Z2491 108) 112)⟩,⟨Z3399,(R (R Z6948 u24 24) u88 88),Z3399,Z3399⟩⟩,⟨⟨Z704,Z4640,Z7779,Z704⟩,⟨Z1520,(R Z5415 u124 124),Z1520,Z1520⟩,⟨Z2671,(R (R Z6351 u24 24) u88 88),Z2671,Z2671⟩,⟨Z3675,(R (R Z7091 u24 24) u88 88),Z3675,Z3675⟩⟩,⟨⟨Z951,(R (R Z4842 u72 72) u106 106),Z951,Z951⟩,⟨Z1831,(R (R (R Z5575 u90 90) u107 107) u124 124),Z1831,Z1831⟩,⟨Z2912,Z6578,Z2912,Z2912⟩,⟨(R Z3930 u96 96),Z7226,(R Z3930 u96 96),(R Z3930 u96 96)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z3986 u72 72),Z7237,(R u1 Z5 1)⟩,⟨Z966,(R (R Z4858 u72 72) u96 96),Z966,Z966⟩,⟨Z1871,(R (R Z5598 u96 96) u100 100),Z1871,Z1871⟩,⟨(R u113 Z2943 113),Z6598,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R (R Z190 u72 72) u100 100),Z4266,(R (R Z7515 u24 24) u88 88),(R (R Z190 u72 72) u100 100)⟩,⟨(R u118 Z1122 118),Z5137,(R u118 Z1122 118),(R u118 Z1122 118)⟩,⟨Z2128,(R (R Z5786 u100 100) u124 124),Z2128,Z2128⟩,⟨(R u118 Z3208 118),Z6808,(R u118 Z3208 118),(R u118 Z3208 118)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4470 u96 96),Z7648,(R u65 Z450 65)⟩,⟨Z1382,(R Z5269 u100 100),Z1382,Z1382⟩,⟨(R u49 Z2510 49),Z6070,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3420,(R (R Z6953 u24 24) u88 88),Z3420,Z3420⟩⟩,⟨⟨Z716,(R Z4656 u106 106),Z7791,Z716⟩,⟨Z1546,(R (R Z5421 u90 90) u100 100),Z1546,Z1546⟩,⟨(R Z2696 u100 100),(R (R Z6362 u24 24) u88 88),(R Z2696 u100 100),(R Z2696 u100 100)⟩,⟨Z3686,Z7097,Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4030 u72 72),Z7279,(R u65 Z31 65)⟩,⟨Z998,(R Z4880 u72 72),Z998,Z998⟩,⟨Z1931,(R Z5660 u96 96),Z1931,Z1931⟩,⟨Z2988,Z6698,Z2988,Z2988⟩⟩,⟨⟨Z247,Z4322,(R (R Z7539 u24 24) u88 88),Z247⟩,⟨Z1236,(R (R Z5159 u102 102) u107 107),Z1236,Z1236⟩,⟨(R Z2212 u44 44),(R (R Z5817 u106 106) u107 107),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u63 Z3238 63),Z6838,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),(R (R Z4518 u96 96) u102 102),Z7688,(R u79 (R u76 Z539 76) 79)⟩,⟨Z1412,(R Z5300 u107 107),Z1412,Z1412⟩,⟨(R u113 Z2536 113),Z6134,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3506,Z6994,Z3506,Z3506⟩⟩,⟨⟨(R u79 Z747 79),Z4726,Z7850,(R u79 Z747 79)⟩,⟨Z1629,(R Z5491 u106 106),Z1629,Z1629⟩,⟨(R u118 Z2783 118),Z6406,(R u118 Z2783 118),(R u118 Z2783 118)⟩,⟨Z3741,Z7125,Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4146 u96 96),Z7340,(R u65 Z64 65)⟩,⟨Z1023,(R Z5066 u106 106),Z1023,Z1023⟩,⟨Z2004,(R (R (R Z5715 u96 96) u100 100) u124 124),Z2004,Z2004⟩,⟨(R (R Z3068 u107 107) u124 124),Z6744,(R (R Z3068 u107 107) u124 124),(R (R Z3068 u107 107) u124 124)⟩⟩,⟨⟨(R Z298 u102 102),(R Z4362 u124 124),Z7571,(R Z298 u102 102)⟩,⟨Z1289,(R Z5201 u106 106),Z1289,Z1289⟩,⟨Z2341,(R (R Z5974 u24 24) u88 88),Z2341,Z2341⟩,⟨(R u63 Z3265 63),Z6870,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z4556 u100 100) u102 102),Z7717,(R u15 Z622 15)⟩,⟨Z1491,(R Z5339 u90 90),Z1491,Z1491⟩,⟨(R u118 (R u113 Z2574 113) 118),Z6194,(R u118 (R u113 Z2574 113) 118),(R u118 (R u113 Z2574 113) 118)⟩,⟨Z3591,Z7023,Z3591,Z3591⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R (R Z4773 u72 72) u96 96),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1735,(R (R Z5530 u90 90) u124 124),Z1735,Z1735⟩,⟨(R u63 Z2826 63),Z6466,(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3829,Z7162,Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4192,(R (R Z7494 u24 24) u88 88),(R u65 Z118 65)⟩,⟨Z1076,(R Z5103 u90 90),Z1076,Z1076⟩,⟨Z2036,(R (R Z5753 u100 100) u102 102),Z2036,Z2036⟩,⟨(R u127 Z3153 127),Z6768,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R Z374 u24 24),(R (R Z4413 u90 90) u124 124),Z7608,(R Z374 u24 24)⟩,⟨Z1305,Z5235,Z1305,Z1305⟩,⟨Z2368,Z6006,Z2368,Z2368⟩,⟨Z3352,Z6905,Z3352,Z3352⟩⟩,⟨⟨Z689,(R Z4602 u102 102),Z7747,Z689⟩,⟨Z1509,(R Z5379 u100 100),Z1509,Z1509⟩,⟨(R u113 Z2635 113),(R (R Z6295 u24 24) u88 88),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3639,Z7057,Z3639,Z3639⟩⟩,⟨⟨Z917,(R (R (R Z4816 u72 72) u90 90) u100 100),Z917,Z917⟩,⟨(R (R Z1813 u100 100) u107 107),(R (R (R Z5552 u90 90) u102 102) u106 106),(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,⟨(R (R Z2883 u24 24) u54 54),Z6539,(R (R Z2883 u24 24) u54 54),(R (R Z2883 u24 24) u54 54)⟩,⟨Z3868,(R (R Z7208 u24 24) u88 88),Z3868,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4002 u72 72),Z7247,(R u65 Z19 65)⟩,⟨Z972,(R (R (R Z4862 u72 72) u100 100) u107 107),Z972,Z972⟩,⟨Z1893,(R (R Z5606 u96 96) u124 124),Z1893,Z1893⟩,⟨(R u113 Z2953 113),Z6626,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u1 Z211 1),Z4282,(R (R Z7521 u24 24) u88 88),(R u1 Z211 1)⟩,⟨Z1142,(R Z5145 u96 96),Z1142,Z1142⟩,⟨(R Z2134 u106 106),(R (R (R Z5796 u102 102) u106 106) u107 107),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u118 Z3217 118),Z6817,(R u118 Z3217 118),(R u118 Z3217 118)⟩⟩,⟨⟨Z478,(R Z4478 u102 102),Z7657,Z478⟩,⟨Z1392,(R Z5274 u100 100),Z1392,Z1392⟩,⟨(R u49 Z2524 49),Z6098,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3456,Z6967,Z3456,Z3456⟩⟩,⟨⟨(R Z720 u80 80),(R Z4672 u106 106),Z7799,(R Z720 u80 80)⟩,⟨(R Z1550 u96 96),(R Z5432 u96 96),(R Z1550 u96 96),(R Z1550 u96 96)⟩,⟨Z2700,(R (R Z6370 u24 24) u88 88),Z2700,Z2700⟩,⟨Z3704,Z7106,Z3704,Z3704⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4042 u72 72) u124 124),Z7289,(R u1 Z36 1)⟩,⟨Z1005,(R (R (R Z4887 u72 72) u106 106) u124 124),Z1005,Z1005⟩,⟨Z1939,(R Z5664 u100 100),Z1939,Z1939⟩,⟨(R (R Z3012 u106 106) u124 124),(R (R Z6717 u24 24) u88 88),(R (R Z3012 u106 106) u124 124),(R (R Z3012 u106 106) u124 124)⟩⟩,⟨⟨Z262,(R Z4332 u100 100),(R (R Z7545 u24 24) u88 88),Z262⟩,⟨Z1256,Z5169,Z1256,Z1256⟩,⟨Z2301,(R (R Z5840 u106 106) u107 107),Z2301,Z2301⟩,⟨(R u127 Z3248 127),Z6842,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z555 79),(R (R Z4526 u96 96) u106 106),Z7693,(R u79 Z555 79)⟩,⟨Z1452,(R Z5313 u90 90),Z1452,Z1452⟩,⟨(R u49 Z2543 49),Z6146,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3527,Z7000,Z3527,Z3527⟩⟩,⟨⟨(R u79 Z752 79),(R Z4752 u72 72),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5510 u90 90) u96 96),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u118 Z2794 118),Z6423,(R u118 Z2794 118),(R u118 Z2794 118)⟩,⟨Z3756,Z7131,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4156 u102 102),Z7392,(R u65 Z68 65)⟩,⟨Z1037,Z5072,Z1037,Z1037⟩,⟨Z2010,(R (R (R Z5719 u96 96) u102 102) u107 107),Z2010,Z2010⟩,⟨(R Z3094 u44 44),Z6751,(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u15 Z305 15),(R (R Z4378 u90 90) u96 96),Z7581,(R u15 Z305 15)⟩,⟨Z1293,(R Z5220 u124 124),Z1293,Z1293⟩,⟨(R Z2345 u111 111),Z5982,(R Z2345 u111 111),(R Z2345 u111 111)⟩,⟨(R u63 Z3271 63),Z6882,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u79 Z646 79),(R (R Z4568 u100 100) u107 107),Z7727,(R u79 Z646 79)⟩,⟨Z1496,(R Z5352 u96 96),Z1496,Z1496⟩,⟨Z2594,Z6207,Z2594,Z2594⟩,⟨Z3604,(R (R Z7039 u24 24) u88 88),Z3604,Z3604⟩⟩,⟨⟨Z875,(R Z4781 u72 72),Z875,Z875⟩,⟨(R (R (R Z1760 u100 100) u102 102) u106 106),(R (R (R Z5535 u90 90) u96 96) u106 106),(R (R (R Z1760 u100 100) u102 102) u106 106),(R (R (R Z1760 u100 100) u102 102) u106 106)⟩,⟨(R u127 Z2841 127),Z6482,(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3842,(R (R Z7174 u24 24) u88 88),Z3842,Z3842⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4210 u96 96),(R (R Z7501 u24 24) u88 88),(R u65 Z129 65)⟩,⟨Z1093,(R (R Z5108 u90 90) u106 106),Z1093,Z1093⟩,⟨Z2043,(R (R (R Z5759 u100 100) u102 102) u124 124),Z2043,Z2043⟩,⟨(R u127 Z3164 127),(R (R Z6793 u24 24) u88 88),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R Z379 u24 24),(R Z4418 u90 90),Z7631,(R Z379 u24 24)⟩,⟨Z1341,(R Z5240 u106 106),Z1341,Z1341⟩,⟨(R u112 Z2378 112),Z6019,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3375,Z6916,Z3375,Z3375⟩⟩,⟨⟨Z693,(R Z4618 u102 102),Z7755,Z693⟩,⟨Z1513,(R Z5387 u102 102),Z1513,Z1513⟩,⟨Z2664,Z6311,Z2664,Z2664⟩,⟨Z3658,(R (R Z7083 u24 24) u88 88),Z3658,Z3658⟩⟩,⟨⟨Z934,(R (R (R Z4824 u72 72) u90 90) u124 124),Z934,Z934⟩,⟨Z1819,(R (R Z5558 u90 90) u102 102),Z1819,Z1819⟩,⟨(R u118 Z2888 118),Z6555,(R u118 Z2888 118),(R u118 Z2888 118)⟩,⟨Z3876,(R (R Z7214 u24 24) u88 88),Z3876,Z3876⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4012 u72 72) u100 100),Z7253,(R u65 Z23 65)⟩,⟨Z979,(R (R Z4868 u72 72) u102 102),Z979,Z979⟩,⟨(R Z1919 u102 102),(R (R Z5623 u102 102) u124 124),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2961,Z6643,Z2961,Z2961⟩⟩,⟨⟨(R u65 Z226 65),(R Z4290 u107 107),(R (R Z7525 u24 24) u88 88),(R u65 Z226 65)⟩,⟨Z1168,(R Z5149 u100 100),Z1168,Z1168⟩,⟨Z2144,(R (R Z5801 u102 102) u106 106),Z2144,Z2144⟩,⟨Z3222,Z6822,Z3222,Z3222⟩⟩,⟨⟨(R Z483 u12 12),Z4494,Z7667,(R Z483 u12 12)⟩,⟨Z1396,(R (R Z5283 u102 102) u124 124),Z1396,Z1396⟩,⟨(R u113 Z2528 113),(R (R Z6114 u24 24) u88 88),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3488,Z6975,Z3488,Z3488⟩⟩,⟨⟨(R u15 Z727 15),(R (R Z4688 u107 107) u124 124),Z7807,(R u15 Z727 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5455 u96 96) u102 102),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u118 (R u113 Z2732 113) 118),(R (R Z6378 u24 24) u88 88),(R u118 (R u113 Z2732 113) 118),(R u118 (R u113 Z2732 113) 118)⟩,⟨Z3718,Z7112,Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4122,(R (R Z7309 u24 24) u88 88),(R u1 Z40 1)⟩,⟨Z1012,(R (R Z4893 u72 72) u107 107),Z1012,Z1012⟩,⟨(R Z1949 u54 54),(R (R Z5674 u102 102) u107 107),(R Z1949 u54 54),(R Z1949 u54 54)⟩,⟨(R (R Z3016 u90 90) u106 106),Z6722,(R (R Z3016 u90 90) u106 106),(R (R Z3016 u90 90) u106 106)⟩⟩,⟨⟨Z270,(R Z4342 u106 106),(R (R Z7551 u24 24) u88 88),Z270⟩,⟨Z1273,(R Z5190 u124 124),Z1273,Z1273⟩,⟨Z2326,(R (R Z5860 u107 107) u124 124),Z2326,Z2326⟩,⟨(R u127 Z3253 127),Z6849,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u76 Z605 76),(R Z4534 u96 96),Z7702,(R u76 Z605 76)⟩,⟨Z1471,(R (R Z5329 u90 90) u96 96),Z1471,Z1471⟩,⟨(R u49 Z2550 49),Z6159,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3538,Z7009,Z3538,Z3538⟩⟩,⟨⟨(R u15 Z761 15),(R (R Z4759 u72 72) u102 102),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5518 u90 90),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u118 (R Z2802 u102 102) 118),Z6438,(R u118 (R Z2802 u102 102) 118),(R u118 (R Z2802 u102 102) 118)⟩,⟨Z3774,Z7139,Z3774,Z3774⟩⟩⟩,⟨⟨⟨Z87,(R Z4168 u107 107),(R (R Z7404 u24 24) u88 88),Z87⟩,⟨Z1053,(R Z5078 u100 100),Z1053,Z1053⟩,⟨(R Z2025 u111 111),(R (R Z5724 u96 96) u102 102),(R Z2025 u111 111),(R Z2025 u111 111)⟩,⟨Z3124,Z6755,Z3124,Z3124⟩⟩,⟨⟨(R u79 Z340 79),(R (R Z4386 u90 90) u102 102),Z7587,(R u79 Z340 79)⟩,⟨Z1297,(R (R Z5225 u90 90) u100 100),Z1297,Z1297⟩,⟨Z2354,Z5990,Z2354,Z2354⟩,⟨(R u127 (R u112 Z3298 112) 127),Z6890,(R u127 (R u112 Z3298 112) 127),(R u127 (R u112 Z3298 112) 127)⟩⟩,⟨⟨(R u79 Z657 79),(R (R Z4582 u100 100) u124 124),Z7735,(R u79 Z657 79)⟩,⟨Z1501,Z5362,Z1501,Z1501⟩,⟨(R u49 Z2610 49),Z6222,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3616,Z7043,Z3616,Z3616⟩⟩,⟨⟨Z889,(R (R Z4789 u72 72) u100 100),Z889,Z889⟩,⟨Z1783,(R (R (R Z5542 u90 90) u100 100) u102 102),Z1783,Z1783⟩,⟨(R u127 Z2850 127),Z6495,(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3858,Z7185,Z3858,Z3858⟩⟩⟩,⟨⟨⟨Z154,Z4234,(R (R Z7505 u24 24) u88 88),Z154⟩,⟨Z1108,(R Z5116 u96 96),Z1108,Z1108⟩,⟨(R (R (R Z2079 u72 72) u100 100) u102 102),(R (R (R Z5768 u100 100) u106 106) u107 107),(R (R (R Z2079 u72 72) u100 100) u102 102),(R (R (R Z2079 u72 72) u100 100) u102 102)⟩,⟨Z3177,(R (R Z6797 u24 24) u88 88),Z3177,Z3177⟩⟩,⟨⟨(R u1 Z426 1),(R Z4428 u96 96),Z7637,(R u1 Z426 1)⟩,⟨Z1357,(R Z5256 u124 124),Z1357,Z1357⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6042,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3393,(R (R Z6932 u24 24) u88 88),Z3393,Z3393⟩⟩,⟨⟨Z697,(R Z4628 u107 107),Z7765,Z697⟩,⟨Z1517,(R (R Z5401 u106 106) u124 124),Z1517,Z1517⟩,⟨Z2668,Z6338,Z2668,Z2668⟩,⟨Z3666,(R (R Z7087 u24 24) u88 88),Z3666,Z3666⟩⟩,⟨⟨Z948,(R (R Z4831 u72 72) u106 106),Z948,Z948⟩,⟨Z1825,(R (R Z5569 u90 90) u106 106),Z1825,Z1825⟩,⟨(R u118 Z2899 118),Z6570,(R u118 Z2899 118),(R u118 Z2899 118)⟩,⟨Z3881,Z7218,Z3881,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4020 u72 72),Z7264,(R u65 Z27 65)⟩,⟨Z986,(R (R Z4873 u72 72) u102 102),Z986,Z986⟩,⟨Z1925,(R Z5652 u124 124),Z1925,Z1925⟩,⟨Z2978,Z6663,Z2978,Z2978⟩⟩,⟨⟨(R u65 Z237 65),(R Z4306 u124 124),(R (R Z7532 u24 24) u88 88),(R u65 Z237 65)⟩,⟨(R Z1179 u88 88),(R (R Z5155 u100 100) u124 124),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2154,(R (R Z5809 u102 102) u124 124),Z2154,Z2154⟩,⟨(R u63 Z3233 63),Z6830,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u76 Z496 76),Z4510,Z7674,(R u76 Z496 76)⟩,⟨Z1403,(R (R Z5292 u106 106) u107 107),Z1403,Z1403⟩,⟨(R u113 Z2532 113),Z6122,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3495,Z6981,Z3495,Z3495⟩⟩,⟨⟨(R u15 Z732 15),(R Z4704 u124 124),Z7831,(R u15 Z732 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z5466 u100 100) u106 106),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2743 113),(R (R Z6390 u24 24) u88 88),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3733,Z7119,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4132,(R (R Z7314 u24 24) u88 88),(R u1 Z44 1)⟩,⟨(R Z1019 u88 88),Z5060,(R Z1019 u88 88),(R Z1019 u88 88)⟩,⟨Z1983,(R Z5692 u106 106),Z1983,Z1983⟩,⟨(R u63 Z3025 63),Z6731,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R Z294 u72 72),Z4350,(R (R Z7561 u24 24) u88 88),(R Z294 u72 72)⟩,⟨(R Z1283 u90 90),Z5196,(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2330,Z5959,Z2330,Z2330⟩,⟨(R u127 Z3259 127),Z6855,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R (R u76 Z612 76) u80 80),(R (R Z4546 u96 96) u124 124),Z7711,(R (R u76 Z612 76) u80 80)⟩,⟨Z1481,(R (R Z5333 u90 90) u106 106),Z1481,Z1481⟩,⟨(R u113 Z2570 113),(R (R Z6179 u24 24) u88 88),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3557,Z7015,Z3557,Z3557⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z4767 u72 72),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1712,(R (R Z5522 u90 90) u100 100),Z1712,Z1712⟩,⟨Z2806,Z6454,Z2806,Z2806⟩,⟨Z3823,Z7148,Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4184 u124 124),Z7450,(R u1 Z104 1)⟩,⟨Z1071,(R Z5086 u124 124),Z1071,Z1071⟩,⟨Z2030,(R (R (R Z5736 u96 96) u106 106) u124 124),Z2030,Z2030⟩,⟨(R u63 Z3128 63),Z6761,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z346 79),(R (R Z4396 u90 90) u106 106),Z7594,(R u79 Z346 79)⟩,⟨Z1301,(R Z5230 u90 90),Z1301,Z1301⟩,⟨Z2358,Z5998,Z2358,Z2358⟩,⟨Z3324,Z6898,Z3324,Z3324⟩⟩,⟨⟨Z669,(R Z4590 u102 102),Z7741,Z669⟩,⟨Z1505,(R (R Z5371 u96 96) u124 124),Z1505,Z1505⟩,⟨(R u113 Z2624 113),Z6255,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3620,Z7049,Z3620,Z3620⟩⟩,⟨⟨(R Z912 u90 90),(R (R Z4797 u72 72) u124 124),(R Z912 u90 90),(R Z912 u90 90)⟩,⟨Z1789,(R (R Z5546 u90 90) u100 100),Z1789,Z1789⟩,⟨Z2865,Z6522,Z2865,Z2865⟩,⟨Z3862,(R (R Z7204 u24 24) u88 88),Z3862,Z3862⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),Z4254,(R (R Z7511 u24 24) u88 88),(R Z165 u12 12)⟩,⟨(R u118 Z1112 118),(R Z5128 u100 100),(R u118 Z1112 118),(R u118 Z1112 118)⟩,⟨Z2104,(R (R Z5774 u100 100) u107 107),Z2104,Z2104⟩,⟨Z3200,(R (R Z6802 u24 24) u88 88),Z3200,Z3200⟩⟩,⟨⟨(R u65 Z441 65),Z4450,Z7643,(R u65 Z441 65)⟩,⟨Z1369,(R Z5265 u96 96),Z1369,Z1369⟩,⟨(R u112 (R u108 Z2492 108) 112),Z6054,(R u112 (R u108 Z2492 108) 112),(R u112 (R u108 Z2492 108) 112)⟩,⟨Z3412,(R (R Z6949 u24 24) u88 88),Z3412,Z3412⟩⟩,⟨⟨Z705,(R Z4644 u124 124),Z7781,Z705⟩,⟨Z1525,Z5416,Z1525,Z1525⟩,⟨Z2680,(R (R Z6354 u24 24) u88 88),Z2680,Z2680⟩,⟨Z3677,(R (R Z7092 u24 24) u88 88),Z3677,Z3677⟩⟩,⟨⟨Z952,(R (R (R Z4849 u72 72) u96 96) u100 100),Z952,Z952⟩,⟨Z1834,(R (R Z5579 u90 90) u124 124),Z1834,Z1834⟩,⟨(R u49 Z2920 49),Z6579,(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨(R Z3978 u72 72),Z7227,(R Z3978 u72 72),(R Z3978 u72 72)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z3990 u72 72),Z7241,(R u1 Z9 1)⟩,⟨Z967,(R (R (R Z4859 u72 72) u100 100) u102 102),Z967,Z967⟩,⟨Z1873,(R (R Z5599 u96 96) u102 102),Z1873,Z1873⟩,⟨(R u113 Z2946 113),Z6614,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z194,(R Z4270 u96 96),(R (R Z7516 u24 24) u88 88),Z194⟩,⟨(R Z1123 u88 88),(R (R Z5138 u96 96) u100 100),(R Z1123 u88 88),(R Z1123 u88 88)⟩,⟨(R (R Z2130 u106 106) u107 107),(R (R Z5788 u100 100) u124 124),(R (R Z2130 u106 106) u107 107),(R (R Z2130 u106 106) u107 107)⟩,⟨(R u118 Z3211 118),Z6809,(R u118 Z3211 118),(R u118 Z3211 118)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4472 u96 96),Z7649,(R u65 Z452 65)⟩,⟨Z1388,(R (R Z5270 u100 100) u106 106),Z1388,Z1388⟩,⟨(R u49 Z2511 49),Z6078,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3451,(R (R Z6955 u24 24) u88 88),Z3451,Z3451⟩⟩,⟨⟨Z717,(R Z4662 u106 106),Z7793,Z717⟩,⟨(R (R Z1547 u90 90) u96 96),(R (R Z5422 u90 90) u102 102),(R (R Z1547 u90 90) u96 96),(R (R Z1547 u90 90) u96 96)⟩,⟨(R (R Z2697 u100 100) u124 124),(R (R Z6363 u24 24) u88 88),(R (R Z2697 u100 100) u124 124),(R (R Z2697 u100 100) u124 124)⟩,⟨Z3697,Z7098,Z3697,Z3697⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4032 u72 72),Z7280,(R u65 Z32 65)⟩,⟨Z999,(R (R (R Z4883 u72 72) u106 106) u107 107),Z999,Z999⟩,⟨Z1933,(R (R Z5661 u96 96) u124 124),Z1933,Z1933⟩,⟨Z2989,Z6706,Z2989,Z2989⟩⟩,⟨⟨Z256,(R Z4326 u96 96),(R (R Z7540 u24 24) u88 88),Z256⟩,⟨Z1241,(R Z5162 u102 102),Z1241,Z1241⟩,⟨(R Z2214 u44 44),(R Z5820 u106 106),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u63 Z3239 63),Z6839,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),(R (R Z4520 u96 96) u102 102),Z7689,(R u79 (R u76 Z543 76) 79)⟩,⟨(R u76 Z1428 76),(R Z5305 u124 124),(R u76 Z1428 76),(R u76 Z1428 76)⟩,⟨(R u113 Z2537 113),Z6135,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3515,Z6995,Z3515,Z3515⟩⟩,⟨⟨(R u79 Z748 79),Z4728,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R Z1630 u24 24),(R (R Z5492 u106 106) u124 124),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u118 Z2788 118),Z6410,(R u118 Z2788 118),(R u118 Z2788 118)⟩,⟨Z3742,Z7127,Z3742,Z3742⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4148 u96 96),Z7342,(R u65 Z65 65)⟩,⟨Z1025,Z5068,Z1025,Z1025⟩,⟨Z2006,(R (R Z5716 u96 96) u100 100),Z2006,Z2006⟩,⟨Z3086,Z6747,Z3086,Z3086⟩⟩,⟨⟨(R (R Z299 u72 72) u102 102),Z4366,Z7577,(R (R Z299 u72 72) u102 102)⟩,⟨Z1290,(R Z5206 u124 124),Z1290,Z1290⟩,⟨(R Z2342 u111 111),(R (R Z5975 u24 24) u88 88),(R Z2342 u111 111),(R Z2342 u111 111)⟩,⟨(R u63 Z3266 63),Z6873,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u15 Z630 15),(R Z4558 u100 100),Z7719,(R u15 Z630 15)⟩,⟨Z1492,(R Z5341 u96 96),Z1492,Z1492⟩,⟨(R u113 Z2575 113),Z6195,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3593,Z7026,Z3593,Z3593⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R (R Z4774 u72 72) u100 100),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1736,(R Z5531 u90 90),Z1736,Z1736⟩,⟨(R u127 Z2834 127),Z6467,(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3830,Z7167,Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4198 u90 90),(R (R Z7495 u24 24) u88 88),(R u65 Z126 65)⟩,⟨Z1081,(R (R Z5104 u90 90) u96 96),Z1081,Z1081⟩,⟨Z2037,(R (R (R Z5754 u100 100) u102 102) u106 106),Z2037,Z2037⟩,⟨(R u127 Z3154 127),Z6775,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z375,(R (R Z4414 u90 90) u124 124),Z7617,Z375⟩,⟨Z1306,(R Z5236 u96 96),Z1306,Z1306⟩,⟨(R Z2369 u48 48),Z6007,(R Z2369 u48 48),(R Z2369 u48 48)⟩,⟨Z3357,Z6907,Z3357,Z3357⟩⟩,⟨⟨Z690,(R Z4604 u102 102),Z7750,Z690⟩,⟨Z1510,(R Z5381 u100 100),Z1510,Z1510⟩,⟨(R u113 Z2636 113),Z6298,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3641,(R (R Z7068 u24 24) u88 88),Z3641,Z3641⟩⟩,⟨⟨Z922,(R (R (R Z4817 u72 72) u90 90) u102 102),Z922,Z922⟩,⟨(R Z1814 u100 100),(R (R (R Z5553 u90 90) u102 102) u107 107),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R Z2884 u24 24),Z6543,(R Z2884 u24 24),(R Z2884 u24 24)⟩,⟨Z3873,(R (R Z7209 u24 24) u88 88),Z3873,Z3873⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4006 u72 72) u96 96),Z7248,(R u65 Z20 65)⟩,⟨Z973,(R (R Z4863 u72 72) u100 100),Z973,Z973⟩,⟨Z1894,(R Z5607 u96 96),Z1894,Z1894⟩,⟨(R u113 Z2955 113),Z6630,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u1 Z213 1),Z4284,(R (R Z7522 u24 24) u88 88),(R u1 Z213 1)⟩,⟨(R Z1153 u24 24),(R (R Z5146 u96 96) u124 124),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2141,(R (R Z5797 u102 102) u106 106),Z2141,Z2141⟩,⟨(R u118 Z3218 118),Z6818,(R u118 Z3218 118),(R u118 Z3218 118)⟩⟩,⟨⟨(R Z480 u12 12),Z4484,Z7659,(R Z480 u12 12)⟩,⟨Z1393,(R (R Z5275 u100 100) u124 124),Z1393,Z1393⟩,⟨(R u113 Z2525 113),Z6102,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3458,Z6971,Z3458,Z3458⟩⟩,⟨⟨(R Z721 u80 80),(R Z4676 u107 107),Z7802,(R Z721 u80 80)⟩,⟨(R Z1551 u90 90),(R Z5436 u106 106),(R Z1551 u90 90),(R Z1551 u90 90)⟩,⟨(R u49 Z2719 49),(R (R Z6371 u24 24) u88 88),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3706,Z7107,Z3706,Z3706⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4044 u72 72) u124 124),Z7291,(R u1 Z37 1)⟩,⟨Z1006,(R (R Z4888 u72 72) u106 106),Z1006,Z1006⟩,⟨Z1942,(R Z5669 u100 100),Z1942,Z1942⟩,⟨(R (R Z3013 u90 90) u124 124),Z6719,(R (R Z3013 u90 90) u124 124),(R (R Z3013 u90 90) u124 124)⟩⟩,⟨⟨Z263,(R Z4334 u102 102),(R (R Z7546 u24 24) u88 88),Z263⟩,⟨Z1257,(R Z5175 u106 106),Z1257,Z1257⟩,⟨Z2312,(R Z5844 u106 106),Z2312,Z2312⟩,⟨(R u127 Z3249 127),Z6844,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u108 (R u76 Z595 76) 108),(R (R Z4528 u96 96) u106 106),Z7694,(R u108 (R u76 Z595 76) 108)⟩,⟨Z1464,(R Z5320 u106 106),Z1464,Z1464⟩,⟨(R u49 Z2544 49),Z6147,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3528,Z7001,Z3528,Z3528⟩⟩,⟨⟨(R u79 Z754 79),(R (R Z4754 u72 72) u90 90),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5511 u90 90) u100 100),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u118 Z2797 118),Z6426,(R u118 Z2797 118),(R u118 Z2797 118)⟩,⟨Z3763,Z7133,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4158,(R (R Z7399 u24 24) u88 88),(R u65 Z69 65)⟩,⟨Z1048,(R Z5074 u90 90),Z1048,Z1048⟩,⟨Z2013,(R (R Z5720 u96 96) u102 102),Z2013,Z2013⟩,⟨(R Z3095 u44 44),Z6752,(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨(R u15 Z308 15),(R (R Z4380 u90 90) u96 96),Z7582,(R u15 Z308 15)⟩,⟨Z1294,(R Z5222 u90 90),Z1294,Z1294⟩,⟨(R Z2347 u111 111),Z5983,(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨(R u63 Z3273 63),Z6884,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u79 Z647 79),(R Z4572 u100 100),Z7729,(R u79 Z647 79)⟩,⟨Z1497,(R Z5353 u100 100),Z1497,Z1497⟩,⟨(R u49 Z2597 49),Z6210,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3613,Z7040,Z3613,Z3613⟩⟩,⟨⟨Z885,(R (R Z4782 u72 72) u124 124),Z885,Z885⟩,⟨(R (R Z1761 u100 100) u102 102),(R (R Z5539 u90 90) u96 96),(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨(R u127 Z2846 127),Z6483,(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3847,Z7176,Z3847,Z3847⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4212 u96 96),(R (R Z7502 u24 24) u88 88),(R u65 Z130 65)⟩,⟨(R (R Z1100 u24 24) u54 54),(R Z5112 u90 90),(R (R Z1100 u24 24) u54 54),(R (R Z1100 u24 24) u54 54)⟩,⟨Z2046,(R (R Z5760 u100 100) u102 102),Z2046,Z2046⟩,⟨(R u127 Z3165 127),(R (R Z6794 u24 24) u88 88),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z406,(R Z4420 u90 90),Z7633,Z406⟩,⟨Z1343,(R Z5241 u107 107),Z1343,Z1343⟩,⟨Z2384,Z6026,Z2384,Z2384⟩,⟨Z3378,(R (R Z6918 u24 24) u88 88),Z3378,Z3378⟩⟩,⟨⟨Z694,(R Z4620 u102 102),Z7756,Z694⟩,⟨Z1514,(R (R Z5388 u102 102) u124 124),Z1514,Z1514⟩,⟨Z2665,Z6314,Z2665,Z2665⟩,⟨Z3660,(R (R Z7084 u24 24) u88 88),Z3660,Z3660⟩⟩,⟨⟨Z935,(R (R Z4825 u72 72) u90 90),Z935,Z935⟩,⟨Z1821,(R (R Z5559 u90 90) u106 106),Z1821,Z1821⟩,⟨Z2891,Z6558,Z2891,Z2891⟩,⟨Z3878,Z7215,Z3878,Z3878⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4014 u72 72) u102 102),Z7254,(R u65 Z24 65)⟩,⟨Z980,(R (R (R Z4869 u72 72) u102 102) u106 106),Z980,Z980⟩,⟨(R Z1920 u102 102),(R Z5635 u106 106),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z2965,Z6650,Z2965,Z2965⟩⟩,⟨⟨(R u65 Z227 65),Z4294,(R (R Z7527 u24 24) u88 88),(R u65 Z227 65)⟩,⟨Z1174,(R (R Z5150 u100 100) u106 106),Z1174,Z1174⟩,⟨Z2145,(R (R Z5802 u102 102) u107 107),Z2145,Z2145⟩,⟨(R u118 Z3223 118),Z6826,(R u118 Z3223 118),(R u118 Z3223 118)⟩⟩,⟨⟨Z484,Z4496,Z7669,Z484⟩,⟨Z1398,(R Z5284 u102 102),Z1398,Z1398⟩,⟨(R u113 Z2529 113),(R (R Z6115 u24 24) u88 88),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3489,Z6976,Z3489,Z3489⟩⟩,⟨⟨(R u15 Z728 15),(R Z4692 u107 107),Z7812,(R u15 Z728 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5457 u96 96) u106 106),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u118 (R u113 Z2733 113) 118),(R (R Z6379 u24 24) u88 88),(R u118 (R u113 Z2733 113) 118),(R u118 (R u113 Z2733 113) 118)⟩,⟨Z3719,Z7114,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4126,(R (R Z7310 u24 24) u88 88),(R u1 Z41 1)⟩,⟨Z1016,(R (R Z4901 u72 72) u124 124),Z1016,Z1016⟩,⟨(R Z1950 u54 54),(R (R Z5678 u102 102) u124 124),(R Z1950 u54 54),(R Z1950 u54 54)⟩,⟨(R (R (R Z3017 u90 90) u106 106) u124 124),Z6723,(R (R (R Z3017 u90 90) u106 106) u124 124),(R (R (R Z3017 u90 90) u106 106) u124 124)⟩⟩,⟨⟨Z272,(R Z4344 u106 106),(R (R Z7553 u24 24) u88 88),Z272⟩,⟨Z1274,Z5191,Z1274,Z1274⟩,⟨Z2327,(R Z5861 u107 107),Z2327,Z2327⟩,⟨(R u127 Z3254 127),Z6850,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u108 (R u76 Z606 76) 108),(R Z4536 u96 96),Z7704,(R u108 (R u76 Z606 76) 108)⟩,⟨Z1478,(R (R Z5330 u90 90) u100 100),Z1478,Z1478⟩,⟨(R u49 Z2551 49),Z6166,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3540,Z7010,Z3540,Z3540⟩⟩,⟨⟨(R u15 Z766 15),(R (R Z4761 u72 72) u106 106),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5519 u90 90) u124 124),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u118 (R Z2803 u102 102) 118),Z6439,(R u118 (R Z2803 u102 102) 118),(R u118 (R Z2803 u102 102) 118)⟩,⟨Z3793,Z7141,Z3793,Z3793⟩⟩⟩,⟨⟨⟨Z88,Z4172,(R (R Z7408 u24 24) u88 88),Z88⟩,⟨Z1057,(R Z5081 u106 106),Z1057,Z1057⟩,⟨(R Z2027 u111 111),(R (R (R Z5732 u96 96) u106 106) u107 107),(R Z2027 u111 111),(R Z2027 u111 111)⟩,⟨(R u63 Z3125 63),Z6757,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u79 Z341 79),(R (R Z4388 u90 90) u102 102),Z7588,(R u79 Z341 79)⟩,⟨Z1298,(R (R Z5226 u90 90) u102 102),Z1298,Z1298⟩,⟨Z2355,Z5991,Z2355,Z2355⟩,⟨Z3317,Z6891,Z3317,Z3317⟩⟩,⟨⟨(R u79 Z658 79),(R (R Z4584 u100 100) u124 124),Z7737,(R u79 Z658 79)⟩,⟨Z1502,(R (R Z5363 u96 96) u100 100),Z1502,Z1502⟩,⟨(R u113 Z2621 113),Z6223,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3617,Z7044,Z3617,Z3617⟩⟩,⟨⟨Z902,(R (R Z4790 u72 72) u102 102),Z902,Z902⟩,⟨Z1786,(R (R Z5543 u90 90) u100 100),Z1786,Z1786⟩,⟨(R u127 Z2852 127),Z6498,(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3859,(R (R Z7188 u24 24) u88 88),Z3859,Z3859⟩⟩⟩,⟨⟨⟨Z160,Z4242,(R (R Z7506 u24 24) u88 88),Z160⟩,⟨(R u118 Z1109 118),(R Z5118 u102 102),(R u118 Z1109 118),(R u118 Z1109 118)⟩,⟨Z2083,(R (R Z5771 u100 100) u106 106),Z2083,Z2083⟩,⟨Z3196,(R (R Z6798 u24 24) u88 88),Z3196,Z3196⟩⟩,⟨⟨(R u65 Z434 65),(R Z4430 u100 100),Z7639,(R u65 Z434 65)⟩,⟨Z1361,(R (R Z5258 u96 96) u100 100),Z1361,Z1361⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R Z6046 u24 24) u88 88),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3395,(R (R Z6946 u24 24) u88 88),Z3395,Z3395⟩⟩,⟨⟨Z702,Z4632,Z7767,Z702⟩,⟨Z1518,(R Z5405 u107 107),Z1518,Z1518⟩,⟨Z2669,Z6346,Z2669,Z2669⟩,⟨Z3670,(R (R Z7088 u24 24) u88 88),Z3670,Z3670⟩⟩,⟨⟨Z949,(R (R Z4836 u72 72) u124 124),Z949,Z949⟩,⟨Z1828,(R (R (R Z5570 u90 90) u106 106) u124 124),Z1828,Z1828⟩,⟨Z2902,Z6574,Z2902,Z2902⟩,⟨Z3882,Z7220,Z3882,Z3882⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4022 u72 72) u106 106),Z7268,(R u65 Z28 65)⟩,⟨Z990,(R (R (R Z4874 u72 72) u102 102) u124 124),Z990,Z990⟩,⟨Z1926,(R (R Z5653 u96 96) u100 100),Z1926,Z1926⟩,⟨Z2981,Z6670,Z2981,Z2981⟩⟩,⟨⟨(R u65 Z238 65),Z4310,(R (R Z7535 u24 24) u88 88),(R u65 Z238 65)⟩,⟨(R Z1180 u88 88),(R Z5156 u100 100),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2155,(R (R Z5814 u102 102) u124 124),Z2155,Z2155⟩,⟨(R u63 Z3234 63),Z6832,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R (R Z510 u90 90) u106 106),Z4512,Z7677,(R (R Z510 u90 90) u106 106)⟩,⟨Z1405,(R Z5295 u106 106),Z1405,Z1405⟩,⟨(R u113 Z2533 113),Z6126,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3496,Z6991,Z3496,Z3496⟩⟩,⟨⟨(R u15 Z734 15),Z4708,Z7837,(R u15 Z734 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z5474 u102 102) u106 106),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2744 113),(R (R Z6391 u24 24) u88 88),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3735,Z7120,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4134 u90 90),(R (R Z7317 u24 24) u88 88),(R u1 Z45 1)⟩,⟨Z1020,(R Z5062 u96 96),Z1020,Z1020⟩,⟨Z1999,(R (R (R Z5708 u96 96) u100 100) u102 102),Z1999,Z1999⟩,⟨(R u63 Z3037 63),(R (R Z6734 u24 24) u88 88),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R (R Z295 u72 72) u102 102),Z4352,(R (R Z7563 u24 24) u88 88),(R (R Z295 u72 72) u102 102)⟩,⟨(R Z1285 u90 90),(R Z5197 u96 96),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2331,Z5962,Z2331,Z2331⟩,⟨(R u127 Z3261 127),Z6859,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z618,(R Z4550 u96 96),Z7712,Z618⟩,⟨Z1482,(R Z5335 u90 90),Z1482,Z1482⟩,⟨(R u113 Z2571 113),Z6182,(R u113 Z2571 113),(R u113 Z2571 113)⟩,⟨Z3572,Z7016,Z3572,Z3572⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z4768 u72 72),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1723,(R (R Z5523 u90 90) u102 102),Z1723,Z1723⟩,⟨(R u63 Z2814 63),Z6455,(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3826,Z7151,Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4186,(R (R Z7489 u24 24) u88 88),(R u65 Z115 65)⟩,⟨Z1072,Z5087,Z1072,Z1072⟩,⟨Z2031,(R (R Z5737 u96 96) u106 106),Z2031,Z2031⟩,⟨(R u63 Z3140 63),Z6763,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R Z349 u72 72),(R Z4402 u90 90),Z7596,(R Z349 u72 72)⟩,⟨Z1302,(R Z5232 u90 90),Z1302,Z1302⟩,⟨Z2365,Z5999,Z2365,Z2365⟩,⟨Z3325,Z6900,Z3325,Z3325⟩⟩,⟨⟨Z671,(R Z4592 u102 102),Z7742,Z671⟩,⟨Z1506,(R Z5372 u96 96),Z1506,Z1506⟩,⟨(R u113 Z2632 113),Z6267,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3632,Z7050,Z3632,Z3632⟩⟩,⟨⟨Z913,(R (R Z4806 u72 72) u106 106),Z913,Z913⟩,⟨Z1791,(R (R Z5548 u90 90) u100 100),Z1791,Z1791⟩,⟨(R Z2880 u54 54),Z6534,(R Z2880 u54 54),(R Z2880 u54 54)⟩,⟨Z3863,(R (R Z7205 u24 24) u88 88),Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R Z167 u12 12),Z4256,(R (R Z7512 u24 24) u88 88),(R Z167 u12 12)⟩,⟨Z1119,(R Z5129 u102 102),Z1119,Z1119⟩,⟨Z2105,(R (R Z5776 u100 100) u107 107),Z2105,Z2105⟩,⟨(R Z3201 u54 54),(R (R Z6803 u24 24) u88 88),(R Z3201 u54 54),(R Z3201 u54 54)⟩⟩,⟨⟨(R u65 Z446 65),Z4458,Z7644,(R u65 Z446 65)⟩,⟨Z1371,(R (R Z5266 u96 96) u124 124),Z1371,Z1371⟩,⟨(R u112 (R u108 Z2497 108) 112),Z6058,(R u112 (R u108 Z2497 108) 112),(R u112 (R u108 Z2497 108) 112)⟩,⟨Z3413,(R (R Z6950 u24 24) u88 88),Z3413,Z3413⟩⟩,⟨⟨Z706,Z4646,Z7783,Z706⟩,⟨Z1534,(R Z5418 u90 90),Z1534,Z1534⟩,⟨Z2686,(R (R Z6355 u24 24) u88 88),Z2686,Z2686⟩,⟨Z3680,(R (R Z7094 u24 24) u88 88),Z3680,Z3680⟩⟩,⟨⟨Z961,(R (R (R Z4850 u72 72) u96 96) u102 102),Z961,Z961⟩,⟨Z1837,(R (R Z5584 u90 90) u124 124),Z1837,Z1837⟩,⟨(R u49 Z2921 49),Z6587,(R u49 Z2921 49),(R u49 Z2921 49)⟩,⟨(R Z3980 u72 72),Z7228,(R Z3980 u72 72),(R Z3980 u72 72)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R Z3994 u72 72) u90 90),Z7244,(R u1 Z12 1)⟩,⟨Z969,(R (R Z4860 u72 72) u100 100),Z969,Z969⟩,⟨Z1874,(R (R Z5601 u96 96) u106 106),Z1874,Z1874⟩,⟨(R u113 Z2947 113),Z6615,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u1 Z200 1),(R Z4272 u96 96),(R (R Z7518 u24 24) u88 88),(R u1 Z200 1)⟩,⟨Z1129,(R (R Z5139 u96 96) u102 102),Z1129,Z1129⟩,⟨(R (R Z2131 u106 106) u107 107),(R (R Z5789 u102 102) u106 106),(R (R Z2131 u106 106) u107 107),(R (R Z2131 u106 106) u107 107)⟩,⟨(R u118 Z3212 118),Z6812,(R u118 Z3212 118),(R u118 Z3212 118)⟩⟩,⟨⟨Z455,(R Z4474 u100 100),Z7651,Z455⟩,⟨Z1389,(R (R Z5271 u100 100) u107 107),Z1389,Z1389⟩,⟨(R u49 Z2515 49),Z6086,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3452,(R (R Z6956 u24 24) u88 88),Z3452,Z3452⟩⟩,⟨⟨(R Z718 u80 80),(R Z4664 u106 106),Z7795,(R Z718 u80 80)⟩,⟨(R (R Z1548 u90 90) u96 96),(R (R Z5424 u90 90) u106 106),(R (R Z1548 u90 90) u96 96),(R (R Z1548 u90 90) u96 96)⟩,⟨(R (R Z2698 u100 100) u124 124),(R (R Z6366 u24 24) u88 88),(R (R Z2698 u100 100) u124 124),(R (R Z2698 u100 100) u124 124)⟩,⟨Z3699,Z7100,Z3699,Z3699⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4038 u72 72),Z7282,(R u65 Z34 65)⟩,⟨Z1000,(R (R Z4884 u72 72) u106 106),Z1000,Z1000⟩,⟨Z1935,(R Z5662 u96 96),Z1935,Z1935⟩,⟨Z2990,Z6713,Z2990,Z2990⟩⟩,⟨⟨Z258,(R Z4328 u96 96),(R (R Z7542 u24 24) u88 88),Z258⟩,⟨Z1247,(R (R Z5163 u102 102) u124 124),Z1247,Z1247⟩,⟨Z2295,(R Z5822 u106 106),Z2295,Z2295⟩,⟨(R u63 Z3241 63),Z6840,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),(R Z4522 u96 96),Z7690,(R u79 (R u76 Z544 76) 79)⟩,⟨(R (R (R Z1442 u90 90) u96 96) u124 124),(R Z5310 u124 124),(R (R (R Z1442 u90 90) u96 96) u124 124),(R (R (R Z1442 u90 90) u96 96) u124 124)⟩,⟨(R u113 Z2538 113),Z6139,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3517,Z6997,Z3517,Z3517⟩⟩,⟨⟨(R u79 Z749 79),(R Z4732 u124 124),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R Z1631 u24 24),(R Z5493 u106 106),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u118 Z2790 118),Z6411,(R u118 Z2790 118),(R u118 Z2790 118)⟩,⟨Z3746,Z7128,Z3746,Z3746⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4150 u100 100),Z7345,(R u65 Z66 65)⟩,⟨Z1031,Z5070,Z1031,Z1031⟩,⟨Z2007,(R (R Z5717 u96 96) u102 102),Z2007,Z2007⟩,⟨(R Z3092 u44 44),Z6748,(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨Z300,(R Z4370 u90 90),Z7578,Z300⟩,⟨Z1291,Z5207,Z1291,Z1291⟩,⟨(R Z2343 u111 111),Z5978,(R Z2343 u111 111),(R Z2343 u111 111)⟩,⟨(R u63 Z3268 63),Z6878,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4560 u100 100),Z7720,(R u15 Z634 15)⟩,⟨Z1494,(R Z5345 u106 106),Z1494,Z1494⟩,⟨(R u113 Z2576 113),Z6198,(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3594,Z7031,Z3594,Z3594⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R (R Z4775 u72 72) u102 102),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1737,(R (R (R Z5532 u90 90) u96 96) u100 100),Z1737,Z1737⟩,⟨(R u127 Z2837 127),Z6470,(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3831,Z7169,Z3831,Z3831⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4202,(R (R Z7498 u24 24) u88 88),(R u65 Z127 65)⟩,⟨Z1082,(R (R Z5105 u90 90) u100 100),Z1082,Z1082⟩,⟨Z2040,(R (R (R Z5755 u100 100) u102 102) u107 107),Z2040,Z2040⟩,⟨(R u127 Z3162 127),Z6776,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R Z377 u24 24),(R (R Z4415 u90 90) u124 124),Z7620,(R Z377 u24 24)⟩,⟨Z1307,(R Z5237 u100 100),Z1307,Z1307⟩,⟨(R Z2370 u48 48),Z6015,(R Z2370 u48 48),(R Z2370 u48 48)⟩,⟨Z3359,Z6910,Z3359,Z3359⟩⟩,⟨⟨Z691,(R Z4610 u102 102),Z7751,Z691⟩,⟨Z1511,(R Z5382 u102 102),Z1511,Z1511⟩,⟨Z2645,Z6302,Z2645,Z2645⟩,⟨Z3642,Z7071,Z3642,Z3642⟩⟩,⟨⟨Z925,(R (R (R Z4819 u72 72) u90 90) u106 106),Z925,Z925⟩,⟨(R (R Z1815 u100 100) u107 107),(R (R Z5556 u90 90) u102 102),(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,⟨(R (R Z2885 u24 24) u54 54),Z6546,(R (R Z2885 u24 24) u54 54),(R (R Z2885 u24 24) u54 54)⟩,⟨Z3874,(R (R Z7211 u24 24) u88 88),Z3874,Z3874⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4008 u72 72) u96 96),Z7249,(R u65 Z21 65)⟩,⟨Z974,(R (R Z4865 u72 72) u100 100),Z974,Z974⟩,⟨Z1897,(R (R Z5615 u100 100) u124 124),Z1897,Z1897⟩,⟨(R u113 Z2956 113),Z6631,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u65 Z221 65),(R Z4286 u106 106),(R (R Z7523 u24 24) u88 88),(R u65 Z221 65)⟩,⟨(R Z1154 u24 24),(R Z5147 u96 96),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2142,(R (R Z5799 u102 102) u106 106),Z2142,Z2142⟩,⟨(R u118 Z3220 118),Z6819,(R u118 Z3220 118),(R u118 Z3220 118)⟩⟩,⟨⟨(R Z481 u12 12),(R Z4488 u106 106),Z7660,(R Z481 u12 12)⟩,⟨Z1394,(R Z5276 u100 100),Z1394,Z1394⟩,⟨(R u113 Z2526 113),Z6107,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3460,Z6972,Z3460,Z3460⟩⟩,⟨⟨(R Z723 u80 80),(R Z4682 u107 107),Z7804,(R Z723 u80 80)⟩,⟨(R (R Z1552 u90 90) u96 96),(R Z5441 u124 124),(R (R Z1552 u90 90) u96 96),(R (R Z1552 u90 90) u96 96)⟩,⟨(R u118 (R u113 Z2727 113) 118),(R (R Z6374 u24 24) u88 88),(R u118 (R u113 Z2727 113) 118),(R u118 (R u113 Z2727 113) 118)⟩,⟨Z3708,Z7108,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4046 u72 72),(R (R Z7307 u24 24) u88 88),(R u1 Z38 1)⟩,⟨Z1010,(R (R Z4889 u72 72) u107 107),Z1010,Z1010⟩,⟨(R Z1945 u54 54),(R Z5671 u100 100),(R Z1945 u54 54),(R Z1945 u54 54)⟩,⟨(R (R (R Z3014 u90 90) u106 106) u124 124),Z6720,(R (R (R Z3014 u90 90) u106 106) u124 124),(R (R (R Z3014 u90 90) u106 106) u124 124)⟩⟩,⟨⟨Z267,Z4338,(R (R Z7548 u24 24) u88 88),Z267⟩,⟨Z1259,(R Z5177 u106 106),Z1259,Z1259⟩,⟨Z2318,(R (R Z5850 u106 106) u124 124),Z2318,Z2318⟩,⟨(R u127 Z3250 127),Z6845,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u108 (R u76 Z600 76) 108),(R (R Z4530 u96 96) u107 107),Z7696,(R u108 (R u76 Z600 76) 108)⟩,⟨Z1465,(R Z5327 u90 90),Z1465,Z1465⟩,⟨(R u49 Z2545 49),Z6155,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3531,Z7006,Z3531,Z3531⟩⟩,⟨⟨(R (R (R u79 Z757 79) u80 80) u111 111),(R (R Z4757 u72 72) u96 96),(R (R (R u79 Z757 79) u80 80) u111 111),(R (R (R u79 Z757 79) u80 80) u111 111)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5512 u90 90) u102 102),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u118 (R Z2800 u102 102) 118),Z6434,(R u118 (R Z2800 u102 102) 118),(R u118 (R Z2800 u102 102) 118)⟩,⟨Z3765,Z7134,Z3765,Z3765⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4160,(R (R Z7400 u24 24) u88 88),(R u65 Z70 65)⟩,⟨Z1051,Z5076,Z1051,Z1051⟩,⟨Z2016,(R (R Z5722 u96 96) u102 102),Z2016,Z2016⟩,⟨(R Z3096 u44 44),Z6753,(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R u15 Z309 15),(R (R Z4381 u90 90) u100 100),Z7584,(R u15 Z309 15)⟩,⟨Z1295,(R Z5223 u90 90),Z1295,Z1295⟩,⟨Z2348,Z5986,Z2348,Z2348⟩,⟨(R u127 Z3292 127),(R (R Z6887 u24 24) u88 88),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u79 Z648 79),(R Z4578 u100 100),Z7733,(R u79 Z648 79)⟩,⟨Z1499,(R Z5356 u106 106),Z1499,Z1499⟩,⟨(R u49 Z2598 49),Z6211,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3614,Z7041,Z3614,Z3614⟩⟩,⟨⟨Z887,(R (R Z4785 u72 72) u90 90),Z887,Z887⟩,⟨(R (R Z1762 u100 100) u106 106),(R (R (R Z5540 u90 90) u96 96) u124 124),(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,⟨(R u127 Z2847 127),Z6490,(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3848,Z7177,Z3848,Z3848⟩⟩⟩,⟨⟨⟨Z139,(R Z4214 u100 100),(R (R Z7503 u24 24) u88 88),Z139⟩,⟨(R (R Z1102 u24 24) u54 54),(R (R Z5113 u90 90) u124 124),(R (R Z1102 u24 24) u54 54),(R (R Z1102 u24 24) u54 54)⟩,⟨Z2049,(R (R Z5761 u100 100) u106 106),Z2049,Z2049⟩,⟨(R u127 Z3166 127),(R (R Z6795 u24 24) u88 88),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u1 Z414 1),Z4422,Z7634,(R u1 Z414 1)⟩,⟨Z1355,(R Z5245 u124 124),Z1355,Z1355⟩,⟨(R u112 Z2390 112),Z6030,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3380,Z6920,Z3380,Z3380⟩⟩,⟨⟨Z695,(R Z4622 u106 106),Z7758,Z695⟩,⟨Z1515,(R Z5389 u102 102),Z1515,Z1515⟩,⟨Z2666,Z6326,Z2666,Z2666⟩,⟨Z3661,(R (R Z7085 u24 24) u88 88),Z3661,Z3661⟩⟩,⟨⟨Z940,(R (R Z4827 u72 72) u96 96),Z940,Z940⟩,⟨Z1822,(R (R Z5564 u90 90) u124 124),Z1822,Z1822⟩,⟨(R u118 Z2896 118),Z6559,(R u118 Z2896 118),(R u118 Z2896 118)⟩,⟨Z3879,Z7216,Z3879,Z3879⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4016 u72 72) u102 102),Z7256,(R u65 Z25 65)⟩,⟨Z984,(R (R (R Z4870 u72 72) u102 102) u107 107),Z984,Z984⟩,⟨(R Z1922 u102 102),(R (R Z5636 u106 106) u124 124),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z2971,Z6658,Z2971,Z2971⟩⟩,⟨⟨(R u65 Z232 65),Z4296,(R (R Z7528 u24 24) u88 88),(R u65 Z232 65)⟩,⟨(R Z1176 u88 88),(R (R Z5151 u100 100) u107 107),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2146,(R (R (R Z5805 u102 102) u107 107) u124 124),Z2146,Z2146⟩,⟨Z3226,Z6828,Z3226,Z3226⟩⟩,⟨⟨(R Z485 u12 12),Z4502,Z7670,(R Z485 u12 12)⟩,⟨Z1399,(R Z5285 u106 106),Z1399,Z1399⟩,⟨(R u113 Z2530 113),Z6118,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3491,Z6978,Z3491,Z3491⟩⟩,⟨⟨(R u15 Z730 15),Z4698,Z7814,(R u15 Z730 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5462 u96 96) u124 124),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2738 113),(R (R Z6386 u24 24) u88 88),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3721,Z7117,Z3721,Z3721⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4128,(R (R Z7312 u24 24) u88 88),(R u1 Z42 1)⟩,⟨(R Z1017 u88 88),(R (R Z4903 u72 72) u124 124),(R Z1017 u88 88),(R Z1017 u88 88)⟩,⟨Z1977,(R Z5679 u102 102),Z1977,Z1977⟩,⟨Z3018,Z6727,Z3018,Z3018⟩⟩,⟨⟨Z281,(R Z4346 u107 107),(R (R Z7554 u24 24) u88 88),Z281⟩,⟨Z1277,(R Z5194 u90 90),Z1277,Z1277⟩,⟨Z2328,(R Z5872 u124 124),Z2328,Z2328⟩,⟨(R u127 Z3256 127),Z6852,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u108 (R u76 Z607 76) 108),(R Z4542 u96 96),Z7705,(R u108 (R u76 Z607 76) 108)⟩,⟨Z1479,(R (R Z5331 u90 90) u102 102),Z1479,Z1479⟩,⟨(R u118 (R u113 Z2568 113) 118),Z6174,(R u118 (R u113 Z2568 113) 118),(R u118 (R u113 Z2568 113) 118)⟩,⟨Z3542,Z7012,Z3542,Z3542⟩⟩,⟨⟨Z811,(R Z4765 u72 72),Z811,Z811⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5520 u90 90),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u118 (R Z2804 u102 102) 118),Z6446,(R u118 (R Z2804 u102 102) 118),(R u118 (R Z2804 u102 102) 118)⟩,⟨Z3794,Z7144,Z3794,Z3794⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4180,(R (R Z7410 u24 24) u88 88),(R u1 Z91 1)⟩,⟨Z1058,(R Z5082 u107 107),Z1058,Z1058⟩,⟨(R Z2028 u111 111),(R (R Z5733 u96 96) u106 106),(R Z2028 u111 111),(R Z2028 u111 111)⟩,⟨(R u63 Z3126 63),Z6758,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u79 Z343 79),(R Z4390 u90 90),Z7591,(R u79 Z343 79)⟩,⟨Z1299,(R (R Z5228 u90 90) u106 106),Z1299,Z1299⟩,⟨Z2356,Z5994,Z2356,Z2356⟩,⟨Z3318,Z6894,Z3318,Z3318⟩⟩,⟨⟨(R u79 Z659 79),(R Z4586 u100 100),Z7738,(R u79 Z659 79)⟩,⟨Z1503,(R (R Z5364 u96 96) u102 102),Z1503,Z1503⟩,⟨(R u113 Z2622 113),Z6230,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3618,Z7046,Z3618,Z3618⟩⟩,⟨⟨Z903,(R (R Z4792 u72 72) u106 106),Z903,Z903⟩,⟨Z1787,(R (R (R Z5544 u90 90) u100 100) u106 106),Z1787,Z1787⟩,⟨Z2855,Z6499,Z2855,Z2855⟩,⟨Z3860,(R (R Z7202 u24 24) u88 88),Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),(R Z4246 u124 124),(R (R Z7508 u24 24) u88 88),(R Z162 u12 12)⟩,⟨Z1110,(R Z5125 u124 124),Z1110,Z1110⟩,⟨Z2084,(R (R (R Z5772 u100 100) u106 106) u124 124),Z2084,Z2084⟩,⟨(R Z3198 u54 54),(R (R Z6799 u24 24) u88 88),(R Z3198 u54 54),(R Z3198 u54 54)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4434 u102 102),Z7640,(R u65 Z437 65)⟩,⟨Z1364,(R (R Z5259 u96 96) u102 102),Z1364,Z1364⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R Z6047 u24 24) u88 88),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3397,(R (R Z6947 u24 24) u88 88),Z3397,Z3397⟩⟩,⟨⟨Z703,Z4638,Z7770,Z703⟩,⟨Z1519,Z5409,Z1519,Z1519⟩,⟨Z2670,(R (R Z6350 u24 24) u88 88),Z2670,Z2670⟩,⟨Z3672,(R (R Z7089 u24 24) u88 88),Z3672,Z3672⟩⟩,⟨⟨Z950,(R (R Z4840 u72 72) u102 102),Z950,Z950⟩,⟨Z1830,(R (R Z5571 u90 90) u106 106),Z1830,Z1830⟩,⟨(R Z2910 u88 88),Z6575,(R Z2910 u88 88),(R Z2910 u88 88)⟩,⟨Z3885,Z7224,Z3885,Z3885⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z4024 u72 72) u106 106),Z7275,(R u65 Z29 65)⟩,⟨(R Z995 u24 24),(R (R Z4875 u72 72) u102 102),(R Z995 u24 24),(R Z995 u24 24)⟩,⟨Z1928,(R (R Z5654 u96 96) u102 102),Z1928,Z1928⟩,⟨Z2984,Z6690,Z2984,Z2984⟩⟩,⟨⟨(R u65 Z239 65),(R Z4314 u90 90),(R (R Z7536 u24 24) u88 88),(R u65 Z239 65)⟩,⟨Z1181,(R Z5157 u102 102),Z1181,Z1181⟩,⟨Z2156,(R Z5815 u102 102),Z2156,Z2156⟩,⟨(R u63 Z3235 63),Z6835,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z512,(R (R Z4514 u96 96) u100 100),Z7684,Z512⟩,⟨Z1407,(R (R Z5296 u106 106) u124 124),Z1407,Z1407⟩,⟨(R u113 Z2534 113),Z6130,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3498,Z6992,Z3498,Z3498⟩⟩,⟨⟨(R u15 Z735 15),(R Z4722 u124 124),Z7839,(R u15 Z735 15)⟩,⟨(R Z1627 u24 24),(R Z5481 u106 106),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u113 Z2745 113),(R (R Z6398 u24 24) u88 88),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3738,Z7121,Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4138,(R (R Z7319 u24 24) u88 88),(R u65 Z62 65)⟩,⟨(R Z1021 u88 88),(R Z5063 u100 100),(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨Z2001,(R (R (R Z5710 u96 96) u100 100) u106 106),Z2001,Z2001⟩,⟨(R u127 Z3057 127),Z6735,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R (R Z296 u72 72) u102 102),Z4358,(R (R Z7565 u24 24) u88 88),(R (R Z296 u72 72) u102 102)⟩,⟨(R Z1286 u90 90),(R Z5198 u100 100),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2339,Z5963,Z2339,Z2339⟩,⟨(R u127 (R Z3263 u111 111) 127),Z6866,(R u127 (R Z3263 u111 111) 127),(R u127 (R Z3263 u111 111) 127)⟩⟩,⟨⟨(R u15 Z620 15),(R Z4552 u96 96),Z7714,(R u15 Z620 15)⟩,⟨Z1483,(R Z5337 u90 90),Z1483,Z1483⟩,⟨(R u118 (R u113 Z2572 113) 118),Z6186,(R u118 (R u113 Z2572 113) 118),(R u118 (R u113 Z2572 113) 118)⟩,⟨Z3575,Z7018,Z3575,Z3575⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R (R Z4770 u72 72) u90 90),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1729,(R (R Z5525 u90 90) u106 106),Z1729,Z1729⟩,⟨(R u63 Z2815 63),Z6458,(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3827,Z7157,Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4188,(R (R Z7490 u24 24) u88 88),(R u65 Z116 65)⟩,⟨Z1074,(R Z5095 u106 106),Z1074,Z1074⟩,⟨Z2033,(R (R Z5750 u96 96) u124 124),Z2033,Z2033⟩,⟨(R u127 Z3151 127),(R (R Z6765 u24 24) u88 88),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z366,(R Z4404 u90 90),Z7602,Z366⟩,⟨Z1303,(R (R Z5233 u90 90) u124 124),Z1303,Z1303⟩,⟨Z2366,Z6002,Z2366,Z2366⟩,⟨Z3328,(R (R Z6903 u24 24) u88 88),Z3328,Z3328⟩⟩,⟨⟨Z682,(R (R Z4596 u102 102) u106 106),Z7744,Z682⟩,⟨Z1507,(R (R Z5373 u100 100) u102 102),Z1507,Z1507⟩,⟨(R u113 Z2633 113),Z6283,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3633,Z7052,Z3633,Z3633⟩⟩,⟨⟨(R Z914 u90 90),(R (R Z4813 u72 72) u90 90),(R Z914 u90 90),(R Z914 u90 90)⟩,⟨Z1810,(R (R (R Z5549 u90 90) u100 100) u124 124),Z1810,Z1810⟩,⟨(R (R Z2881 u24 24) u54 54),Z6535,(R (R Z2881 u24 24) u54 54),(R (R Z2881 u24 24) u54 54)⟩,⟨Z3864,(R (R Z7206 u24 24) u88 88),Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R u76 Z175 76),(R Z4258 u90 90),(R (R Z7513 u24 24) u88 88),(R u76 Z175 76)⟩,⟨(R u118 Z1120 118),Z5135,(R u118 Z1120 118),(R u118 Z1120 118)⟩,⟨Z2108,(R (R (R Z5777 u100 100) u107 107) u124 124),Z2108,Z2108⟩,⟨(R Z3202 u54 54),(R (R Z6805 u24 24) u88 88),(R Z3202 u54 54),(R Z3202 u54 54)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4462 u124 124),Z7645,(R u65 Z447 65)⟩,⟨Z1375,(R Z5267 u96 96),Z1375,Z1375⟩,⟨(R u112 (R (R Z2504 u80 80) u111 111) 112),Z6062,(R u112 (R (R Z2504 u80 80) u111 111) 112),(R u112 (R (R Z2504 u80 80) u111 111) 112)⟩,⟨Z3417,(R (R Z6951 u24 24) u88 88),Z3417,Z3417⟩⟩,⟨⟨Z714,Z4648,Z7784,Z714⟩,⟨Z1535,(R Z5419 u90 90),Z1535,Z1535⟩,⟨(R (R Z2694 u100 100) u124 124),(R (R Z6358 u24 24) u88 88),(R (R Z2694 u100 100) u124 124),(R (R Z2694 u100 100) u124 124)⟩,⟨Z3682,Z7095,Z3682,Z3682⟩⟩,⟨⟨Z964,(R (R Z4856 u72 72) u96 96),Z964,Z964⟩,⟨(R Z1843 u44 44),(R (R Z5586 u90 90) u124 124),(R Z1843 u44 44),(R Z1843 u44 44)⟩,⟨(R u49 Z2932 49),Z6590,(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨(R Z3982 u72 72),Z7231,(R Z3982 u72 72),(R Z3982 u72 72)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31333 ok31333)
