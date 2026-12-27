import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1_H3_R1_H1_R1_H3_R1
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
private def s35522 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3391773) (lf 118757188632596) (lf 57349)) (node (lf 778267) (lf 981891933365026870) (lf 778267) (lf 778267)) (node (lf 14564270277) (lf 9297996768450533867548) (lf 14564270277) (lf 14564270277)) (node (lf 1925227) (lf 16912449648) (lf 1925227) (lf 1925227))) (node (node (lf 9740205143287027277828) (lf 3293511) (lf 134153572876356) (lf 9740205143287027277828)) (node (lf 1548459) (lf 1135024764781297750) (lf 1548459) (lf 1548459)) (node (lf 63228026183699) (lf 14362001454) (lf 63228026183699) (lf 63228026183699)) (node (lf 16577880243) (lf 1004421474092253204) (lf 16577880243) (lf 16577880243))) (node (node (lf 10403094675) (lf 3539313) (lf 7969885260326791331908) (lf 10403094675)) (node (lf 135801968418967) (lf 963880277192015888) (lf 135801968418967) (lf 135801968418967)) (node (lf 51133398278219) (lf 900819985864589366) (lf 51133398278219) (lf 51133398278219)) (node (lf 1153058410315284696) (lf 122608834625592) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 119307280490633) (lf 927848735823216664) (lf 119307280490633) (lf 119307280490633)) (node (lf 11806208975238779568160) (lf 981868287690801176) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 942187) (lf 917568) (lf 942187) (lf 942187)) (node (lf 909407) (lf 81372987424776) (lf 909407) (lf 909407)))) (node (node (node (lf 1138823) (lf 3195179) (lf 108862791794726) (lf 1138823)) (node (lf 1826967) (lf 113260637044800) (lf 1826967) (lf 1826967)) (node (lf 12175328513094792527882) (lf 113260167282716) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 1941613) (lf 1826879) (lf 1941613) (lf 1941613))) (node (node (lf 10403029131) (lf 3195219) (lf 129756868477016) (lf 10403029131)) (node (lf 1466419) (lf 83565970915344) (lf 1466419) (lf 1466419)) (node (lf 65426915254355) (lf 100063074762804) (lf 65426915254355) (lf 65426915254355)) (node (lf 139104933028069) (lf 12617244732) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 10182728842672787832836) (lf 3416479) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 66524816023577) (lf 1008926169741606928) (lf 66524816023577) (lf 66524816023577)) (node (lf 9224371956382669815962) (lf 12214730806) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 16980599003) (lf 1004413780731969604) (lf 16980599003) (lf 16980599003))) (node (node (lf 10537361547) (lf 10469269532) (lf 10537361547) (lf 10537361547)) (node (lf 1459205866317692932) (lf 117657945423896) (lf 1459205866317692932) (lf 1459205866317692932)) (node (lf 1876069) (lf 7896134315027861192776) (lf 1876069) (lf 1876069)) (node (lf 9445859000902036996286) (lf 7231925392399170682888) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 9463472261) (lf 3506485) (lf 111062620389426) (lf 9463472261)) (node (lf 15100813465) (lf 13422362659) (lf 15100813465) (lf 15100813465)) (node (lf 1941701) (lf 1134992876326748188) (lf 1941701) (lf 1941701)) (node (lf 7584211051) (lf 891817738707189768) (lf 7584211051) (lf 7584211051))) (node (node (lf 10537246859) (lf 3318163) (lf 7748515314347014651954) (lf 10537246859)) (node (lf 1089973376620322978) (lf 85766202163216) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 9076798002144061472918) (lf 123151745286196) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16712130791) (lf 14967046232) (lf 16712130791) (lf 16712130791))) (node (node (lf 3691175955) (lf 119859854393379) (lf 3691175955) (lf 3691175955)) (node (lf 138001394393243) (lf 83567179055128) (lf 138001394393243) (lf 138001394393243)) (node (lf 15101304989) (lf 8043681238323460374586) (lf 15101304989) (lf 15101304989)) (node (lf 68727329235005) (lf 1062958370959122502) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 51129237020685) (lf 136352529055790) (lf 51129237020685) (lf 51129237020685)) (node (lf 118211393167559) (lf 1116976278525575192) (lf 118211393167559) (lf 118211393167559)) (node (lf 7047274567) (lf 9150593976835685220424) (lf 7047274567) (lf 7047274567)) (node (lf 3162371) (lf 8560172030501967134728) (lf 3162371) (lf 3162371)))) (node (node (node (lf 10134560903) (lf 3408193) (lf 16375513144) (lf 10134560903)) (node (lf 15503646887) (lf 14630469667) (lf 15503646887) (lf 15503646887)) (node (lf 16040714443) (lf 109955995140142) (lf 16040714443) (lf 16040714443)) (node (lf 1657395039200706664) (lf 882782499154460684) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 113259295359110) (lf 3228009) (lf 990910671452045368) (lf 113259295359110)) (node (lf 93091568025198314593337364) (lf 123151745187856) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 136904298930391) (lf 14362001460) (lf 136904298930391) (lf 136904298930391)) (node (lf 66528305946681) (lf 1004413778718703654) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 31337759301641) (lf 1597456) (lf 31337759301641) (lf 31337759301641)) (node (lf 35738221977629) (lf 1116976278525083672) (lf 35738221977629) (lf 35738221977629)) (node (lf 106390194929471084095537184) (lf 963880277192015936) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 139104664395965) (lf 1099000918718709842) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 121508719763613) (lf 117658683621428) (lf 121508719763613) (lf 121508719763613)) (node (lf 57729259986953) (lf 1008892084880834588) (lf 57729259986953) (lf 57729259986953)) (node (lf 66528037642343) (lf 9298167932724164952142) (lf 66528037642343) (lf 66528037642343)) (node (lf 3178765) (lf 118756651761676) (lf 3178765) (lf 3178765))))) (node (node (node (node (lf 548869) (lf 3359007) (lf 134150351650836) (lf 548869)) (node (lf 86441664369572614215221262) (lf 1135007172595253302) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 119310502109321) (lf 963856087936139292) (lf 119310502109321) (lf 119310502109321)) (node (lf 8255266891) (lf 9150593984532266614870) (lf 8255266891) (lf 8255266891))) (node (node (lf 10268778629) (lf 3195211) (lf 134153707094086) (lf 10268778629)) (node (lf 15906349227) (lf 1117012567442522202) (lf 15906349227) (lf 15906349227)) (node (lf 12470512453668770955282) (lf 16643981358) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 9224480056519836713138) (lf 12819152934) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 14161207443) (lf 3309941) (lf 8560280149878373056580) (lf 14161207443)) (node (lf 1107989974220161174) (lf 13825064976) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 104576584825608357357961242) (lf 981884780365217846) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 2056315) (lf 122610042732600) (lf 2056315) (lf 2056315))) (node (node (lf 972865490711134356) (lf 1008913529116033048) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 11806492703664705568800) (lf 1134990677303099416) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 1892581) (lf 117655261069376) (lf 1892581) (lf 1892581)) (node (lf 2105583) (lf 8559955857719852957704) (lf 2105583) (lf 2105583)))) (node (node (node (lf 1204363) (lf 3359023) (lf 97867943788586) (lf 1204363)) (node (lf 2214830105) (lf 548928) (lf 2214830105) (lf 2214830105)) (node (lf 15772278987) (lf 117658213859356) (lf 15772278987) (lf 15772278987)) (node (lf 1639371844329750628) (lf 122609103093823) (lf 1639371844329750628) (lf 1639371844329750628))) (node (node (lf 13624270987) (lf 3473751) (lf 134155183489116) (lf 13624270987)) (node (lf 32439150206995) (lf 900803493189845008) (lf 32439150206995) (lf 32439150206995)) (node (lf 65426781003847) (lf 900822184887795764) (lf 65426781003847) (lf 65426781003847)) (node (lf 136355885498596) (lf 14966882372) (lf 136355885498596) (lf 136355885498596))) (node (node (lf 10182836931263069331460) (lf 3359103) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 33539064487979) (lf 702645107840745496) (lf 33539064487979) (lf 33539064487979)) (node (lf 68725718605853) (lf 8265123229802647207990) (lf 68725718605853) (lf 68725718605853)) (node (lf 16846250203) (lf 1004421477313478724) (lf 16846250203) (lf 16846250203))) (node (node (lf 14698111123) (lf 981874339434151964) (lf 14698111123) (lf 14698111123)) (node (lf 15369576645) (lf 136349643374616) (lf 15369576645) (lf 15369576645)) (node (lf 7852630117) (lf 117661166649416) (lf 7852630117) (lf 7852630117)) (node (lf 8658067553) (lf 882780298319167496) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 13221601413) (lf 3506487) (lf 127555295051826) (lf 13221601413)) (node (lf 352291) (lf 981894680869027912) (lf 352291) (lf 352291)) (node (lf 1941645) (lf 4295393326) (lf 1941645) (lf 1941645)) (node (lf 7449960527) (lf 945830694914506760) (lf 7449960527) (lf 7449960527))) (node (node (lf 1155205) (lf 3473761) (lf 891816085010481208) (lf 1155205)) (node (lf 33538930286643) (lf 85769423388688) (lf 33538930286643) (lf 33538930286643)) (node (lf 66526963769431) (lf 927851479636181044) (lf 66526963769431) (lf 66526963769431)) (node (lf 16577880247) (lf 15570821224) (lf 16577880247) (lf 16577880247))) (node (node (lf 10268893319) (lf 107212584452112) (lf 10268893319) (lf 10268893319)) (node (lf 7010609527555859234970) (lf 963853888912736280) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1826911) (lf 9298086856935755857978) (lf 1826911) (lf 1826911)) (node (lf 114852675792889672658288700) (lf 1004418179181199434) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 85837127537679366701088780) (lf 4295393315) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 118211393151111) (lf 819740897712652316) (lf 118211393151111) (lf 118211393151111)) (node (lf 6912794663) (lf 9298276015816687157320) (lf 6912794663) (lf 6912794663)) (node (lf 3227907) (lf 8560262102494514708488) (lf 3227907) (lf 3227907)))) (node (node (node (lf 13355835527) (lf 3522881) (lf 115461338054716) (lf 13355835527)) (node (lf 15637733513) (lf 15033720928) (lf 15637733513) (lf 15637733513)) (node (lf 16040714383) (lf 123151745286190) (lf 16040714383) (lf 16040714383)) (node (lf 7852679219) (lf 1004421473555382284) (lf 7852679219) (lf 7852679219))) (node (node (lf 1224988445433233416) (lf 3195245) (lf 1098999263142838328) (lf 1224988445433233416)) (node (lf 1499191) (lf 12214255632) (lf 1499191) (lf 1499191)) (node (lf 136903762043033) (lf 16643981364) (lf 136903762043033) (lf 136903762043033)) (node (lf 113643491687329514818043960) (lf 1044926379995160614) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 48932092846101) (lf 138549404860432) (lf 48932092846101) (lf 48932092846101)) (node (lf 12685107357) (lf 100065759117336) (lf 12685107357) (lf 12685107357)) (node (lf 123709890961569) (lf 1117002666804314176) (lf 123709890961569) (lf 123709890961569)) (node (lf 9445872513899808129212) (lf 1044953867785855064) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 6936696433977169445004) (lf 10939662388) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 57730333745161) (lf 819740898383806492) (lf 57730333745161) (lf 57730333745161)) (node (lf 13282160193960349040712) (lf 123159664394326) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3326221) (lf 134149814779916) (lf 3326221) (lf 3326221))))) (node (node (node (node (lf 155659) (lf 3490079) (lf 8117450179329202356244) (lf 155659)) (node (lf 1564833) (lf 13087752250) (lf 1564833) (lf 1564833)) (node (lf 15638012041) (lf 1116978477548437532) (lf 15638012041) (lf 15638012041)) (node (lf 16846266603) (lf 9298276023513268551766) (lf 16846266603) (lf 16846266603))) (node (node (lf 900803497552822404) (lf 3342667) (lf 134153975529546) (lf 900803497552822404)) (node (lf 15906349197) (lf 1135030262339436640) (lf 15906349197) (lf 15906349197)) (node (lf 133605361344659) (lf 1117015860944044078) (lf 133605361344659) (lf 133605361344659)) (node (lf 66528306044981) (lf 11409285162) (lf 66528306044981) (lf 66528306044981))) (node (node (lf 7748434236364146507923) (lf 3424633) (lf 9003002018643323879512) (lf 7748434236364146507923)) (node (lf 31339772813337) (lf 14630469648) (lf 31339772813337) (lf 31339772813337)) (node (lf 138003542139035) (lf 1135007169977516086) (lf 138003542139035) (lf 138003542139035)) (node (lf 8389615675) (lf 134155384815672) (lf 8389615675) (lf 8389615675))) (node (node (lf 1269787) (lf 1134996726496591896) (lf 1269787) (lf 1269787)) (node (lf 614467) (lf 8265042148516679974936) (lf 614467) (lf 614467)) (node (lf 1876131) (lf 1135026961187029056) (lf 1876131) (lf 1876131)) (node (lf 2056431) (lf 103363220307976) (lf 2056431) (lf 2056431)))) (node (node (node (lf 7158066364012550996100) (lf 3506479) (lf 111062083518506) (lf 7158066364012550996100)) (node (lf 2214797329) (lf 123151745286179) (lf 2214797329) (lf 2214797329)) (node (lf 129207314800843) (lf 136349911810076) (lf 129207314800843) (lf 129207314800843)) (node (lf 16980484331) (lf 666607518017028104) (lf 16980484331) (lf 16980484331))) (node (node (lf 7453250302387237781643) (lf 3277145) (lf 846767993437749286) (lf 7453250302387237781643)) (node (lf 92487031301390908245950482) (lf 981868287690473488) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 119311441748167) (lf 1008908577555300404) (lf 119311441748167) (lf 119311441748167)) (node (lf 8121147507) (lf 13557555274) (lf 8121147507) (lf 8121147507))) (node (node (lf 702645114753925252) (lf 3473791) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 67623924949035) (lf 7379400274593406222360) (lf 67623924949035) (lf 67623924949035)) (node (lf 1567320846287716380) (lf 927843783054721082) (lf 1567320846287716380) (lf 1567320846287716380)) (node (lf 2072701) (lf 1099000917779185732) (lf 2072701) (lf 2072701))) (node (node (lf 8043618171440365453450) (lf 1134996726765027356) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1630279) (lf 9150548914451132366872) (lf 1630279) (lf 1630279)) (node (lf 16443580645) (lf 136352864600136) (lf 16443580645) (lf 16443580645)) (node (lf 8658034753) (lf 7231970428395444469768) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 1006706695) (lf 3326265) (lf 13153894456) (lf 1006706695)) (node (lf 1466531) (lf 963883583041880142) (lf 1466531) (lf 1466531)) (node (lf 1695823) (lf 117653515960366) (lf 1695823) (lf 1695823)) (node (lf 16040911055) (lf 990866691188293640) (lf 16040911055) (lf 16040911055))) (node (node (lf 1140973575) (lf 3162467) (lf 1062952873400696888) (lf 1140973575)) (node (lf 64325524299827) (lf 376848) (lf 64325524299827) (lf 64325524299827)) (node (lf 66526426882073) (lf 1008916274136809524) (lf 66526426882073) (lf 66526426882073)) (node (lf 9150697582724241866934) (lf 15838576735) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 14429642899) (lf 10939170832) (lf 14429642899) (lf 14429642899)) (node (lf 9224227823600260169882) (lf 819738698689445912) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 778319) (lf 136351925076026) (lf 778319) (lf 778319)) (node (lf 139105067245757) (lf 1004423676739420234) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 103914386186389) (lf 109962102112308) (lf 103914386186389) (lf 103914386186389)) (node (lf 8486466154191170060422) (lf 85769423536156) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15638257831) (lf 13825343566) (lf 15638257831) (lf 15638257831)) (node (lf 3318163) (lf 93467883945996) (lf 3318163) (lf 3318163)))) (node (node (node (lf 7305658333200028598407) (lf 3227973) (lf 129754989428796) (lf 7305658333200028598407)) (node (lf 32438747488267) (lf 917571) (lf 32438747488267) (lf 32438747488267)) (node (lf 1695945) (lf 13422362670) (lf 1695945) (lf 1695945)) (node (lf 8255332403) (lf 9932890132) (lf 8255332403) (lf 8255332403))) (node (node (lf 1204243) (lf 3342701) (lf 7969876248729490063420) (lf 1204243)) (node (lf 65424767508503) (lf 113254932676624) (lf 65424767508503) (lf 65424767508503)) (node (lf 136903761928345) (lf 1135024762163740724) (lf 136903761928345) (lf 136903761928345)) (node (lf 136905775554777) (lf 990885382885965866) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 84628054252196339615170568) (lf 878301993096364056) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 138551150198940) (lf 9150404799263056248856) (lf 138551150198940) (lf 138551150198940)) (node (lf 15101272225) (lf 981897974504865856) (lf 15101272225) (lf 15101272225)) (node (lf 1056887) (lf 1099000919121363032) (lf 1056887) (lf 1056887))) (node (node (lf 8117414155484147122316) (lf 837769597188259894) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 128106595147973) (lf 819740901605031964) (lf 128106595147973) (lf 128106595147973)) (node (lf 136904835915977) (lf 123159932829786) (lf 136904835915977) (lf 136904835915977)) (node (lf 3490065) (lf 93468420816916) (lf 3490065) (lf 3490065))))) (node (node (node (node (lf 1138821) (lf 3227943) (lf 8560280123490093989908) (lf 1138821)) (node (lf 1564827) (lf 109955995140131) (lf 1564827) (lf 1564827)) (node (lf 58829979639883) (lf 8043681221830785957916) (lf 58829979639883) (lf 58829979639883)) (node (lf 16846250187) (lf 1117015860944175200) (lf 16846250187) (lf 16846250187))) (node (node (lf 5033271307) (lf 3457359) (lf 129756465823826) (lf 5033271307)) (node (lf 11142112669538808283150) (lf 138549404860528) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 1089990970752647314) (lf 100059853537332) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 13724918087124272316468) (lf 1564728) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 29139004497941) (lf 3187075) (lf 29139004497941) (lf 29139004497941)) (node (lf 66524279136281) (lf 16912449552) (lf 66524279136281) (lf 66524279136281)) (node (lf 9224371956933029675210) (lf 9298059833138968330294) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 8255266875) (lf 1062952873400983612) (lf 8255266875) (lf 8255266875))) (node (node (lf 3959644179) (lf 89620667170844) (lf 3959644179) (lf 3959644179)) (node (lf 1663171) (lf 8043708241229526974488) (lf 1663171) (lf 1663171)) (node (lf 1990891) (lf 136347495825472) (lf 1990891) (lf 1990891)) (node (lf 2023647) (lf 118756383326216) (lf 2023647) (lf 2023647)))) (node (node (node (lf 4630585349) (lf 3227955) (lf 11945836594) (lf 4630585349)) (node (lf 6509830161) (lf 136350381572160) (lf 6509830161) (lf 6509830161)) (node (lf 1941707) (lf 981870488190664732) (lf 1941707) (lf 1941707)) (node (lf 16980484325) (lf 14966390792) (lf 16980484325) (lf 16980484325))) (node (node (lf 9887580933094851559428) (lf 3178845) (lf 846770192461004842) (lf 9887580933094851559428)) (node (lf 133603213631667) (lf 85764994203664) (lf 133603213631667) (lf 133603213631667)) (node (lf 118211661586583) (lf 113254932676660) (lf 118211661586583) (lf 118211661586583)) (node (lf 7986896951) (lf 14093639762) (lf 7986896951) (lf 7986896951))) (node (node (lf 85772108734596) (lf 100066497421366) (lf 85772108734596) (lf 85772108734596)) (node (lf 94905178124558541550600218) (lf 9150287705672744402968) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 16980353243) (lf 102262098100282) (lf 16980353243) (lf 16980353243)) (node (lf 70926889558109) (lf 972886377539240006) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 51129237069837) (lf 1335342) (lf 51129237069837) (lf 51129237069837)) (node (lf 98530627489893313900199942) (lf 9298140881439586730008) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16443547845) (lf 9150548940839411433544) (lf 16443547845) (lf 16443547845)) (node (lf 17249050873) (lf 8560136001704948105224) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 2617368583) (lf 3506491) (lf 14496235576) (lf 2617368583)) (node (lf 10846928735012479320070) (lf 113262784806990) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 12322848423038629232654) (lf 100059853537326) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 13577380161132323242088) (lf 12818939916) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 5301723143) (lf 3309923) (lf 1044942872669356088) (lf 5301723143)) (node (lf 64325255864341) (lf 4295393296) (lf 64325255864341) (lf 64325255864341)) (node (lf 66526426767385) (lf 963883575726948404) (lf 66526426767385) (lf 66526426767385)) (node (lf 66528440295481) (lf 16376389748) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 7896026202252887867526) (lf 102265520603152) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 68723839311931) (lf 10200973336) (lf 68723839311931) (lf 68723839311931)) (node (lf 1827023) (lf 1135009369001164858) (lf 1827023) (lf 1827023)) (node (lf 141304224719037) (lf 1004423677276291154) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 88521223348365) (lf 426019) (lf 88521223348365) (lf 88521223348365)) (node (lf 57729259987013) (lf 900805692213329948) (lf 57729259987013) (lf 57729259987013)) (node (lf 16577781927) (lf 8265105228598277226574) (lf 16577781927) (lf 16577781927)) (node (lf 3211529) (lf 107761535320076) (lf 3211529) (lf 3211529)))) (node (node (node (lf 40133315338245) (lf 3162439) (lf 118760409858116) (lf 40133315338245)) (node (lf 12550758539) (lf 16912769148) (lf 12550758539) (lf 12550758539)) (node (lf 15034073288) (lf 13825065006) (lf 15034073288) (lf 15034073288)) (node (lf 16846332147) (lf 882786897200971796) (lf 16846332147) (lf 16846332147))) (node (node (lf 5570224147) (lf 3441009) (lf 8707773033276978577468) (lf 5570224147)) (node (lf 93696104730989123407855638) (lf 7516717072) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1117012018962432152) (lf 138546787516468) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 136905641238745) (lf 1062954527366152242) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 119307280507029) (lf 107212584779800) (lf 119307280507029) (lf 119307280507029)) (node (lf 516151) (lf 900803493190172696) (lf 516151) (lf 516151)) (node (lf 876645) (lf 1135020364117164096) (lf 876645) (lf 876645)) (node (lf 1007727) (lf 1099005865245966440) (lf 1007727) (lf 1007727))) (node (node (lf 270351) (lf 12215148598) (lf 270351) (lf 270351)) (node (lf 13490512009) (lf 7379535384781250838556) (lf 13490512009) (lf 13490512009)) (node (lf 16712016101) (lf 15033303136) (lf 16712016101) (lf 16712016101)) (node (lf 3326229) (lf 107762072190996) (lf 3326229) (lf 3326229)))))) (node (node (node (node (node (lf 90117) (lf 3473693) (lf 120956211920916) (lf 90117)) (node (lf 188431) (lf 100066497790006) (lf 188431) (lf 188431)) (node (lf 15638012101) (lf 900805692213428252) (lf 15638012101) (lf 15638012101)) (node (lf 7315742795) (lf 138555109113976) (lf 7315742795) (lf 7315742795))) (node (node (lf 10268778631) (lf 3342663) (lf 118760544075846) (lf 10268778631)) (node (lf 1400973) (lf 1008926174237950042) (lf 1400973) (lf 1400973)) (node (lf 12470512453668972421186) (lf 14630469678) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 16846315731) (lf 990873288258060308) (lf 16846315731) (lf 16846315731))) (node (node (lf 12013707411) (lf 3539315) (lf 8117459212916736180292) (lf 12013707411)) (node (lf 135801968320663) (lf 1008916274136809488) (lf 135801968320663) (lf 135801968320663)) (node (lf 51133398278171) (lf 927841584031465526) (lf 51133398278171) (lf 51133398278171)) (node (lf 1121531563521933528) (lf 122609103093816) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 119307817394313) (lf 13087473688) (lf 119307817394313) (lf 119307817394313)) (node (lf 11806492703664705601592) (lf 1008889885857677336) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 876579) (lf 16643981376) (lf 876579) (lf 876579)) (node (lf 115457138689183988937637950) (lf 7231790284410349322248) (lf 115457138689183988937637950) (lf 115457138689183988937637950)))) (node (node (node (lf 1204359) (lf 3244331) (lf 118758396592166) (lf 1204359)) (node (lf 1564815) (lf 113254932701248) (lf 1564815) (lf 1564815)) (node (lf 12175328519691862294538) (lf 8265069172313467502620) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 68727060930667) (lf 1564767) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 11476770955) (lf 3277139) (lf 134154915053656) (lf 11476770955)) (node (lf 32439284441139) (lf 83566373568528) (lf 32439284441139) (lf 32439284441139)) (node (lf 48934106587159) (lf 1116992771199516724) (lf 48934106587159) (lf 48934106587159)) (node (lf 1135043461982863588) (lf 14966816828) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 10182836931263069331474) (lf 3441021) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 11511308765289750364184) (lf 1117015860944044048) (lf 11511308765289750364184) (lf 11511308765289750364184)) (node (lf 1810525) (lf 136351656640566) (lf 1810525) (lf 1810525)) (node (lf 16980598971) (lf 945863680263340100) (lf 16980598971) (lf 16980598971))) (node (node (lf 12550643867) (lf 10940022812) (lf 12550643867) (lf 12550643867)) (node (lf 11953940559313576148996) (lf 119856968712216) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 7315726437) (lf 8043708267617806041160) (lf 7315726437) (lf 7315726437)) (node (lf 2105473) (lf 7305712368694143107080) (lf 2105473) (lf 2105473)))) (node (node (node (lf 10000343173) (lf 3359031) (lf 115460666966066) (lf 10000343173)) (node (lf 123156108116120) (lf 13423108168) (lf 123156108116120) (lf 123156108116120)) (node (lf 1613965) (lf 9298275991627431346204) (lf 1613965) (lf 1613965)) (node (lf 7584211047) (lf 891787499385962504) (lf 7584211047) (lf 7584211047))) (node (node (lf 1155211) (lf 3375457) (lf 7969876243231931924530) (lf 1155211)) (node (lf 1089971177395601554) (lf 900805692213133328) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 9076798001593970114710) (lf 7516717108) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16712130775) (lf 14765514844) (lf 16712130775) (lf 16712130775))) (node (node (lf 5838659603) (lf 119857706909763) (lf 5838659603) (lf 5838659603)) (node (lf 102816351084699) (lf 900803493190025240) (lf 102816351084699) (lf 102816351084699)) (node (lf 139103322218653) (lf 9150485882748046737466) (lf 139103322218653) (lf 139103322218653)) (node (lf 68726792364093) (lf 1062972120894373958) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 51131384569877) (lf 100066497314868) (lf 51131384569877) (lf 51131384569877)) (node (lf 127008023060679) (lf 1134990677303492632) (lf 127008023060679) (lf 127008023060679)) (node (lf 7047274535) (lf 9298167929425630068808) (lf 7047274535) (lf 7047274535)) (node (lf 3187075) (lf 7969885227341442498568) (lf 3187075) (lf 3187075)))) (node (node (node (lf 11208302727) (lf 3440961) (lf 107764756545596) (lf 11208302727)) (node (lf 1035927981061849222) (lf 14631067738) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 13893197967) (lf 113254932676654) (lf 13893197967) (lf 13893197967)) (node (lf 1990771) (lf 909804096918732812) (lf 1990771) (lf 1990771))) (node (node (lf 9346855575561) (lf 3309929) (lf 1044953867785797688) (lf 9346855575561)) (node (lf 11363716797751741530132) (lf 7516618768) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 123709622509721) (lf 14630469684) (lf 123709622509721) (lf 123709622509721)) (node (lf 66527500640313) (lf 945847187588923430) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 48929945346057) (lf 119857706909712) (lf 48929945346057) (lf 48929945346057)) (node (lf 68723839311925) (lf 1134990677303001112) (lf 68723839311925) (lf 68723839311925)) (node (lf 12987084341976450695200) (lf 981894675969933376) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 9445872513900345131228) (lf 990910671653404760) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 103914386137229) (lf 117660831105076) (lf 103914386137229) (lf 103914386137229)) (node (lf 57730333745221) (lf 85769423585308) (lf 57730333745221) (lf 57730333745221)) (node (lf 66527500755017) (lf 1135020364117442638) (lf 66527500755017) (lf 66527500755017)) (node (lf 3195149) (lf 120955675049996) (lf 3195149) (lf 3195149))))) (node (node (node (node (lf 90119) (lf 3408159) (lf 7305757411287486660628) (lf 90119)) (node (lf 1319067) (lf 102265520652346) (lf 1319067) (lf 1319067)) (node (lf 128106595131529) (lf 981870486714056732) (lf 128106595131529) (lf 128106595131529)) (node (lf 7181262891) (lf 9298167937122211463254) (lf 7181262891) (lf 7181262891))) (node (node (lf 110511187370117) (lf 3244363) (lf 118760812511306) (lf 110511187370117)) (node (lf 1548429) (lf 1135026963804553306) (lf 1548429) (lf 1548429)) (node (lf 133605361377491) (lf 16912449582) (lf 133605361377491) (lf 133605361377491)) (node (lf 2007157) (lf 11140849702) (lf 2007157) (lf 2007157))) (node (node (lf 12013756563) (lf 3342709) (lf 8560262136579375169606) (lf 12013756563)) (node (lf 1107989974220062870) (lf 1008919572671741968) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 104576584825608357357895706) (lf 1008906378532094006) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 8389615731) (lf 127556167467064) (lf 8389615731) (lf 8389615731))) (node (node (lf 972861642219094152) (lf 107212585173016) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 1597507) (lf 109961363914776) (lf 1597507) (lf 1597507)) (node (lf 1925349) (lf 1117010363385823296) (lf 1925349) (lf 1925349)) (node (lf 2105567) (lf 93467615510536) (lf 2105567) (lf 2105567)))) (node (node (node (lf 1335435) (lf 3408175) (lf 11408965674) (lf 1335435)) (node (lf 2214830097) (lf 1597504) (lf 2214830097) (lf 2214830097)) (node (lf 13893197963) (lf 119857237147676) (lf 13893197963) (lf 13893197963)) (node (lf 1639378441600868458) (lf 122609640030271) (lf 1639378441600868458) (lf 1639378441600868458))) (node (node (lf 11476885643) (lf 3490135) (lf 129757942218856) (lf 11476885643)) (node (lf 63225878454323) (lf 927825091356721168) (lf 63225878454323) (lf 63225878454323)) (node (lf 47834326425623) (lf 927843783054671924) (lf 47834326425623) (lf 47834326425623)) (node (lf 138554908754148) (lf 13289119814) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 86321931657363) (lf 3383707) (lf 86321931657363) (lf 86321931657363)) (node (lf 33539064422427) (lf 702645108243398680) (lf 33539064422427) (lf 33539064422427)) (node (lf 68725987057693) (lf 9150593966940080570422) (lf 68725987057693) (lf 68725987057693)) (node (lf 16846250171) (lf 990899676537126980) (lf 16846250171) (lf 16846250171))) (node (node (lf 12550627467) (lf 1008895937198424092) (lf 12550627467) (lf 12550627467)) (node (lf 13490495621) (lf 138548666662936) (lf 13490495621) (lf 13490495621)) (node (lf 7315693637) (lf 119860189937736) (lf 7315693637) (lf 7315693637)) (node (lf 8658067521) (lf 891787497708126216) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 13221666949) (lf 3522871) (lf 129754318340146) (lf 13221666949)) (node (lf 417827) (lf 1008916278633300040) (lf 417827) (lf 417827)) (node (lf 15906611397) (lf 109955995041838) (lf 15906611397) (lf 15906611397)) (node (lf 7449927727) (lf 1004418174752014344) (lf 7449927727) (lf 7449927727))) (node (node (lf 1286285) (lf 3490145) (lf 945859281344233528) (lf 1286285)) (node (lf 31339638579221) (lf 1134992876326060048) (lf 31339638579221) (lf 31339638579221)) (node (lf 53332287348761) (lf 13422362676) (lf 53332287348761) (lf 53332287348761)) (node (lf 16577781975) (lf 15570108511) (lf 16577781975) (lf 16577781975))) (node (node (lf 12282175639) (lf 89620666875920) (lf 12282175639) (lf 12282175639)) (node (lf 9224227824150620029098) (lf 1008889885857529880) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 794719) (lf 119859250413626) (lf 794719) (lf 794719)) (node (lf 114852675792889672121417788) (lf 972888576562495562) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 85837127663781805736280084) (lf 10939269172) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 8486466157489772093634) (lf 837755296490569756) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 16040927463) (lf 117661569302606) (lf 16040927463) (lf 16040927463)) (node (lf 3260675) (lf 8560280116893024223240) (lf 3260675) (lf 3260675)))) (node (node (node (lf 11208417415) (lf 3547567) (lf 118759872987196) (lf 11208417415)) (node (lf 1908873) (lf 15033172035) (lf 1908873) (lf 1908873)) (node (lf 131405532717255) (lf 7516717102) (lf 131405532717255) (lf 131405532717255)) (node (lf 7986896979) (lf 990868890211549196) (lf 7986896979) (lf 7986896979))) (node (node (lf 1224996691971784716) (lf 3244397) (lf 1062977062656868408) (lf 1224996691971784716)) (node (lf 31339772796967) (lf 1116992771199516688) (lf 31339772796967) (lf 31339772796967)) (node (lf 136904298930377) (lf 16912449588) (lf 136904298930377) (lf 136904298930377)) (node (lf 113643749955258445145505848) (lf 1062940778773078054) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 48932092846089) (lf 878287699444989976) (lf 48932092846089) (lf 48932092846089)) (node (lf 16980091067) (lf 7896026202248525037592) (lf 16980091067) (lf 16980091067)) (node (lf 17248821469) (lf 1135017065582231616) (lf 17248821469) (lf 17248821469)) (node (lf 9335178535360133824700) (lf 1062968266563772504) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 8117288054694580748428) (lf 13087146036) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 12101532535098123517960) (lf 7379517370382741323804) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 13282196222757368004680) (lf 14362214486) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3375377) (lf 846753699786588172) (lf 3375377) (lf 3375377))))) (node (node (node (node (lf 286739) (lf 3522847) (lf 8560172037099036901396) (lf 286739)) (node (lf 1826977) (lf 102265521045562) (lf 1826977) (lf 1826977)) (node (lf 128107668906121) (lf 1134992876326354972) (lf 128107668906121) (lf 128107668906121)) (node (lf 15906726091) (lf 1008926170815397978) (lf 15906726091) (lf 15906726091))) (node (node (lf 1138699) (lf 3359055) (lf 118761349382226) (lf 1138699)) (node (lf 129754989936780) (lf 1135030264486920288) (lf 129754989936780) (lf 129754989936780)) (node (lf 1089990970954113218) (lf 138546787516462) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 68727329300533) (lf 14966669354) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 1220629) (lf 3449251) (lf 9003056061838852423768) (lf 1220629)) (node (lf 66524279136309) (lf 15033171984) (lf 66524279136309) (lf 66524279136309)) (node (lf 138003407855819) (lf 109963377180726) (lf 138003407855819) (lf 138003407855819)) (node (lf 8255332443) (lf 882808887433527356) (lf 8255332443) (lf 8255332443))) (node (node (lf 1946378259) (lf 1135014318682636312) (lf 1946378259) (lf 1946378259)) (node (lf 680003) (lf 9150485864056349065240) (lf 680003) (lf 680003)) (node (lf 1925351) (lf 123152819290176) (lf 1925351) (lf 1925351)) (node (lf 2056415) (lf 107761266884616) (lf 2056415) (lf 2056415)))) (node (node (node (lf 1089541) (lf 3522863) (lf 118758665027626) (lf 1089541)) (node (lf 4362346521) (lf 123156241842240) (lf 4362346521) (lf 4362346521)) (node (lf 8634058124478159274122) (lf 138548935098396) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16980484331) (lf 1004384089891045384) (lf 16980484331) (lf 16980484331))) (node (node (lf 1155085) (lf 3359067) (lf 7305757421183091310630) (lf 1155085)) (node (lf 92487031319405306755432466) (lf 1008889885857349648) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 135804250415303) (lf 102262098051124) (lf 135804250415303) (lf 135804250415303)) (node (lf 8121147479) (lf 13556768842) (lf 8121147479) (lf 8121147479))) (node (node (lf 85772108734610) (lf 3506559) (lf 85772108734610) (lf 85772108734610)) (node (lf 94902964506261946789871642) (lf 85772107743256) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 15101305051) (lf 12482773050) (lf 15101305051) (lf 15101305051)) (node (lf 68727732084845) (lf 909835982755938374) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 1286173) (lf 13086654510) (lf 1286173) (lf 1286173)) (node (lf 47834058006599) (lf 9298122867041077215256) (lf 47834058006599) (lf 47834058006599)) (node (lf 15638241477) (lf 138551887888456) (lf 15638241477) (lf 15638241477)) (node (lf 8657969249) (lf 7305757404690416893960) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 1543577607) (lf 3359035) (lf 13288128568) (lf 1543577607)) (node (lf 1368103) (lf 981897979403911246) (lf 1368103) (lf 1368103)) (node (lf 61028197556295) (lf 123151745187886) (lf 61028197556295) (lf 61028197556295)) (node (lf 131407344877774) (lf 1004423672310235144) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 3154255887) (lf 3195235) (lf 1098981670956531768) (lf 3154255887)) (node (lf 64324987412501) (lf 7516569616) (lf 64324987412501) (lf 64324987412501)) (node (lf 66526963769417) (lf 109958679560244) (lf 66526963769417) (lf 66526963769417)) (node (lf 2039929) (lf 15839518828) (lf 2039929) (lf 2039929))) (node (node (lf 12282159239) (lf 13086654480) (lf 12282159239) (lf 12282159239)) (node (lf 1548349) (lf 83567179104280) (lf 1548349) (lf 1548349)) (node (lf 1843423) (lf 138550948364346) (lf 1843423) (lf 1843423)) (node (lf 139105067180221) (lf 1062960569982378058) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 121506572230805) (lf 109955995164724) (lf 121506572230805) (lf 121506572230805)) (node (lf 8486466157489704943750) (lf 819740897712701468) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16040911047) (lf 136353267253326) (lf 16040911047) (lf 16040911047)) (node (lf 3326211) (lf 97865930522636) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1122313) (lf 3260741) (lf 134153036005436) (lf 1122313)) (node (lf 58827831894059) (lf 1597552) (lf 58827831894059) (lf 58827831894059)) (node (lf 1843407) (lf 963880277192015918) (lf 1843407) (lf 1843407)) (node (lf 7718199347) (lf 14966489108) (lf 7718199347) (lf 7718199347))) (node (node (lf 1543675923) (lf 3285391) (lf 8560172059089269456956) (lf 1543675923)) (node (lf 30239992635415) (lf 524304) (lf 30239992635415) (lf 30239992635415)) (node (lf 1117015867454570696) (lf 1008926169741606964) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 136905775456473) (lf 1062942977796333610) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 84628054252200188107210760) (lf 83567178965016) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 1564735) (lf 837753097870065688) (lf 1564735) (lf 1564735)) (node (lf 17248821409) (lf 1008919572671742016) (lf 17248821409) (lf 17248821409)) (node (lf 1056879) (lf 1062970465587028060) (lf 1056879) (lf 1056879))) (node (node (lf 8117414157133615890572) (lf 878304194132918326) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 110514274869385) (lf 9150404801462079504412) (lf 110514274869385) (lf 110514274869385)) (node (lf 16712016103) (lf 14630649946) (lf 16712016103) (lf 16712016103)) (node (lf 3522833) (lf 97866467393556) (lf 3522833) (lf 3522833))))) (node (node (node (node (lf 1204357) (lf 3309863) (lf 97867675353126) (lf 1204357)) (node (lf 1826971) (lf 109962102112320) (lf 1826971) (lf 1826971)) (node (lf 50033081278475) (lf 8265042150715703230492) (lf 50033081278475) (lf 50033081278475)) (node (lf 16846250155) (lf 1135030259722092640) (lf 16846250155) (lf 16846250155))) (node (node (lf 2885902347) (lf 3490127) (lf 134154512400466) (lf 2885902347)) (node (lf 11142328850567594852390) (lf 1135043456478969976) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 8929206034056095482002) (lf 900819985864507444) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 13724936101522781798452) (lf 1826872) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 29138736029701) (lf 3219847) (lf 29138736029701) (lf 29138736029701)) (node (lf 35737953542169) (lf 1008923970718318608) (lf 35737953542169) (lf 35737953542169)) (node (lf 8191345281055680184474) (lf 117659958689846) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 8255135803) (lf 1098983325056270396) (lf 8255135803) (lf 8255135803))) (node (node (lf 6107127827) (lf 900805692213190684) (lf 6107127827) (lf 6107127827)) (node (lf 1728707) (lf 8265069170114444247064) (lf 1728707) (lf 1728707)) (node (lf 1990851) (lf 138546787516480) (lf 1990851) (lf 1990851)) (node (lf 2023615) (lf 120955406614536) (lf 2023615) (lf 2023615)))) (node (node (node (lf 1409392645) (lf 3326259) (lf 103366038880306) (lf 1409392645)) (node (lf 6510092321) (lf 136352529055808) (lf 6510092321) (lf 6510092321)) (node (lf 1663117) (lf 1008892085954936860) (lf 1663117) (lf 1663117)) (node (lf 1941733) (lf 747672311309844488) (lf 1941733) (lf 1941733))) (node (node (lf 1206973497100812292) (lf 3244381) (lf 9002920928561263624234) (lf 1206973497100812292)) (node (lf 133602945163411) (lf 85765396856848) (lf 133602945163411) (lf 133602945163411)) (node (lf 9076798002144061571270) (lf 524340) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 7986798647) (lf 14966997074) (lf 7986798647) (lf 7986798647))) (node (node (lf 1237015) (lf 10939293760) (lf 1237015) (lf 1237015)) (node (lf 103916399648939) (lf 9297861658262689251352) (lf 103916399648939) (lf 103916399648939)) (node (lf 14832853149) (lf 1116994970222854202) (lf 14832853149) (lf 14832853149)) (node (lf 70926889492573) (lf 1004421477447696454) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 18143888187405) (lf 1597486) (lf 18143888187405) (lf 18143888187405)) (node (lf 98531217785703672605851654) (lf 1008889886931681304) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1099008067021611204) (lf 9298122893429356281928) (lf 1099008067021611204) (lf 1099008067021611204)) (node (lf 17249050849) (lf 7305793433487435923464) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 2617434119) (lf 3522875) (lf 14764703800) (lf 2617434119)) (node (lf 10847144907794593103878) (lf 1117005970372755534) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 12322920488879339945998) (lf 12214255662) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 1657386792662171752) (lf 9396019212) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 5301985295) (lf 3342691) (lf 1062957271447273528) (lf 5301985295)) (node (lf 64325524299797) (lf 109955995041808) (lf 64325524299797) (lf 64325524299797)) (node (lf 12691900407449987498056) (lf 1008919572671742004) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 70926621122665) (lf 122606687027238) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 1253401) (lf 10939269136) (lf 1253401) (lf 1253401)) (node (lf 33539064504349) (lf 963853888912785432) (lf 33539064504349) (lf 33539064504349)) (node (lf 1843297) (lf 9298276008120105762874) (lf 1843297) (lf 1843297)) (node (lf 141304224653501) (lf 1044950569250971730) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 103914654638229) (lf 1335348) (lf 103914654638229) (lf 103914654638229)) (node (lf 40136939708425) (lf 927827290380206108) (lf 40136939708425) (lf 40136939708425)) (node (lf 15503777959) (lf 8265123242996786741326) (lf 15503777959) (lf 15503777959)) (node (lf 3227913) (lf 108861046964236) (lf 3227913) (lf 3227913)))) (node (node (node (lf 40133852274697) (lf 3211591) (lf 120959433146436) (lf 40133852274697)) (node (lf 15772115115) (lf 16913031292) (lf 15772115115) (lf 15772115115)) (node (lf 1728595) (lf 1008919572671741998) (lf 1728595) (lf 1728595)) (node (lf 16443662547) (lf 891794096455729172) (lf 16443662547) (lf 16443662547))) (node (node (lf 5570256915) (lf 3457393) (lf 8560262131081817030716) (lf 5570256915)) (node (lf 93696104730989123407757334) (lf 136347495432208) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 9150593986187843141784) (lf 837769590544482358) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 141303956185305) (lf 105015977410616) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 119307280507017) (lf 900803493189935128) (lf 119307280507017) (lf 119307280507017)) (node (lf 516143) (lf 927825091357048856) (lf 516143) (lf 516143)) (node (lf 942181) (lf 14362001472) (lf 942181) (lf 942181)) (node (lf 1007711) (lf 76974940848136) (lf 1007711) (lf 1007711))) (node (node (lf 778273) (lf 13087719478) (lf 778273) (lf 778273)) (node (lf 128107668906183) (lf 102265050841116) (lf 128107668906183) (lf 128107668906183)) (node (lf 15638241481) (lf 136354475212896) (lf 15638241481) (lf 15638241481)) (node (lf 3424537) (lf 108861583835156) (lf 3424537) (lf 3424537)))))) (node (node (node (node (node (lf 155653) (lf 3490077) (lf 127553281785876) (lf 155653)) (node (lf 778263) (lf 1116992774085738550) (lf 778263) (lf 778263)) (node (lf 13490495625) (lf 927827290380304412) (lf 13490495625) (lf 13490495625)) (node (lf 7315742763) (lf 8265123247394833252438) (lf 7315742763) (lf 7315742763))) (node (node (lf 110511187370119) (lf 3424585) (lf 120959567364166) (lf 110511187370119)) (node (lf 1941675) (lf 1008926176385433690) (lf 1941675) (lf 1941675)) (node (lf 12470404365078690807826) (lf 15033172014) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 16846315699) (lf 1044916484390510612) (lf 16846315699) (lf 16846315699))) (node (node (lf 14161191059) (lf 3178869) (lf 8560181070686570725444) (lf 14161191059)) (node (lf 855784546461073558) (lf 109958679560208) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 67626206978123) (lf 12214337590) (lf 67626206978123) (lf 67626206978123)) (node (lf 1153058410315186392) (lf 122609640030264) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 720660063086346376) (lf 981874339165716504) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 96718788228421268288241696) (lf 83570400428056) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 942115) (lf 16912449600) (lf 942115) (lf 942115)) (node (lf 2105595) (lf 7305577260705321746440) (lf 2105595) (lf 2105595)))) (node (node (node (lf 1335431) (lf 3309867) (lf 120957419880486) (lf 1335431)) (node (lf 1826959) (lf 524323) (lf 1826959) (lf 1826959)) (node (lf 99740291233317385788735498) (lf 927827292662120476) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 68727060930661) (lf 122607492390962) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 13624254603) (lf 3359063) (lf 127558113624156) (lf 13624254603)) (node (lf 30240126951443) (lf 819738698689216528) (lf 30240126951443) (lf 30240126951443)) (node (lf 65426915254343) (lf 1135007169977434164) (lf 65426915254343) (lf 65426915254343)) (node (lf 1135043461982863588) (lf 13154902084) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 10182836929063844724740) (lf 3506557) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 11511308769138242404376) (lf 1135030259721961488) (lf 11511308769138242404376) (lf 11511308769138242404376)) (node (lf 68725987057755) (lf 138550679928886) (lf 68725987057755) (lf 68725987057755)) (node (lf 16846315739) (lf 1004418178778546244) (lf 16846315739) (lf 16846315739))) (node (node (lf 14698127515) (lf 10469531676) (lf 14698127515) (lf 14698127515)) (node (lf 11953940559313576148996) (lf 123155503644696) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 7852597349) (lf 8265069196502723313736) (lf 7852597349) (lf 7852597349)) (node (lf 8658067577) (lf 7969795155348894924808) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 13221568645) (lf 3408183) (lf 118759201898546) (lf 13221568645)) (node (lf 1335331) (lf 13422362691) (lf 1335331) (lf 1335331)) (node (lf 1941725) (lf 100059182432302) (lf 1941725) (lf 1941725)) (node (lf 7584211023) (lf 909801897895477256) (lf 7584211023) (lf 7584211023))) (node (node (lf 10537246853) (lf 3408225) (lf 7969885250431186681906) (lf 10537246853)) (node (lf 1089973376418857106) (lf 10469212176) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 1777753) (lf 136347495432244) (lf 1777753) (lf 1777753)) (node (lf 16712130743) (lf 14764728412) (lf 16712130743) (lf 16712130743))) (node (node (lf 5838921751) (lf 123156241842243) (lf 5838921751) (lf 5838921751)) (node (lf 138001260109995) (lf 927825091356901400) (lf 138001260109995) (lf 138001260109995)) (node (lf 16980353181) (lf 9298059835337991585850) (lf 16980353181) (lf 16980353181)) (node (lf 114852675792889672658419804) (lf 1099000917913403462) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 51131384569869) (lf 107214597963828) (lf 51131384569869) (lf 51131384569869)) (node (lf 118210990497927) (lf 9298275989428408090648) (lf 118210990497927) (lf 118210990497927)) (node (lf 7986798663) (lf 1117002666804641864) (lf 7986798663) (lf 7986798663)) (node (lf 3195139) (lf 8117459179931387346952) (lf 3195139) (lf 3195139)))) (node (node (node (lf 13355786375) (lf 3473729) (lf 108864268189756) (lf 13355786375)) (node (lf 1368201) (lf 14631329882) (lf 1368201) (lf 1368201)) (node (lf 16040714439) (lf 524334) (lf 16040714439) (lf 16040714439)) (node (lf 7986913395) (lf 1004413776973873164) (lf 7986913395) (lf 7986913395))) (node (node (lf 18143082815497) (lf 3506539) (lf 1098997064119550008) (lf 18143082815497)) (node (lf 11363716799950764785684) (lf 138546787024912) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 136903762043081) (lf 15033172020) (lf 136903762043081) (lf 136903762043081)) (node (lf 113643749955258445950943320) (lf 1004418176765280294) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 31337759285257) (lf 119859854393360) (lf 31337759285257) (lf 31337759285257)) (node (lf 68723839311901) (lf 819738699360550936) (lf 68723839311901) (lf 68723839311901)) (node (lf 12987084341976450662432) (lf 1008916274136809536) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 9445872513900345131196) (lf 1004423677678944344) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 121508719730837) (lf 119857706909748) (lf 121508719730837) (lf 121508719730837)) (node (lf 48933166948361) (lf 1134992876326256668) (lf 48933166948361) (lf 48933166948361)) (node (lf 66528037642341) (lf 9298276019115222040654) (lf 66528037642341) (lf 66528037642341)) (node (lf 3244301) (lf 127552744914956) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 155655) (lf 3440927) (lf 7748479269057321205780) (lf 155655)) (node (lf 1319063) (lf 900822190994817082) (lf 1319063) (lf 1319063)) (node (lf 15638143177) (lf 1008892084880932892) (lf 15638143177) (lf 15638143177)) (node (lf 109412288176133265261412394) (lf 1117010363386036310) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 13490004101) (lf 3260747) (lf 127556905664586) (lf 13490004101)) (node (lf 1941693) (lf 123158389456992) (lf 1941693) (lf 1941693)) (node (lf 120410953375891) (lf 117655261069358) (lf 120410953375891) (lf 120410953375891)) (node (lf 68727329415221) (lf 14966636582) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 14161240211) (lf 3252619) (lf 8560280150977884684358) (lf 14161240211)) (node (lf 9076653868811560468630) (lf 113257214492688) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 138003542139091) (lf 100063074844726) (lf 138003542139091) (lf 138003542139091)) (node (lf 8389615723) (lf 129755190755384) (lf 8389615723) (lf 8389615723))) (node (node (lf 972865490711134344) (lf 1116982327987077144) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 565315) (lf 7896107267041817853976) (lf 565315) (lf 565315)) (node (lf 1990885) (lf 1135024762163740736) (lf 1990885) (lf 1990885)) (node (lf 2105535) (lf 97865662087176) (lf 2105535) (lf 2105535)))) (node (node (node (lf 1335443) (lf 3440943) (lf 103365502009386) (lf 1335443)) (node (lf 4362346525) (lf 117658683621440) (lf 4362346525) (lf 4362346525)) (node (lf 15772377291) (lf 123155772080156) (lf 15772377291) (lf 15772377291)) (node (lf 1639378441399517284) (lf 122610042732607) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 13624369291) (lf 3178841) (lf 134155988795496) (lf 13624369291)) (node (lf 63225475784723) (lf 10200743952) (lf 63225475784723) (lf 63225475784723)) (node (lf 103367511432038939215151126) (lf 12482723892) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 138555110105316) (lf 13288333382) (lf 138555110105316) (lf 138555110105316))) (node (node (lf 86321931657349) (lf 3408255) (lf 86321931657349) (lf 86321931657349)) (node (lf 67624059232299) (lf 6715317487938654404632) (lf 67624059232299) (lf 67624059232299)) (node (lf 1567320846489067610) (lf 1116992771199991862) (lf 1567320846489067610) (lf 1567320846489067610)) (node (lf 16846119099) (lf 1044942872669577284) (lf 16846119099) (lf 16846119099))) (node (node (lf 14698111115) (lf 1116982328255512604) (lf 14698111115) (lf 14698111115)) (node (lf 15369543813) (lf 8265105198911463276568) (lf 15369543813) (lf 15369543813)) (node (lf 7852564549) (lf 123158724870216) (lf 7852564549) (lf 7852564549)) (node (lf 8658034801) (lf 972852292208754696) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 882786900221427845) (lf 3178809) (lf 134152364916786) (lf 882786900221427845)) (node (lf 1368227) (lf 1135017068199903304) (lf 1368227) (lf 1368227)) (node (lf 14832672909) (lf 113254932578350) (lf 14832672909) (lf 14832672909)) (node (lf 7449731119) (lf 972852292678778888) (lf 7449731119) (lf 7449731119))) (node (node (lf 1171471) (lf 3514795) (lf 972880879511109688) (lf 1171471)) (node (lf 64325255864371) (lf 3490037776) (lf 64325255864371) (lf 64325255864371)) (node (lf 66526426882121) (lf 963880277192015924) (lf 66526426882121) (lf 66526426882121)) (node (lf 16577781943) (lf 15571083368) (lf 16577781943) (lf 16577781943))) (node (node (lf 14429659287) (lf 107212852920336) (lf 14429659287) (lf 14429659287)) (node (lf 9224227824150620029082) (lf 1116976278525034520) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 778331) (lf 123157785346106) (lf 778331) (lf 778331)) (node (lf 139105067245805) (lf 1004421477716131914) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 85837127663781805736280076) (lf 4496818228) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 7896134315035445444742) (lf 85766202310684) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 16577798375) (lf 119860592590926) (lf 16577798375) (lf 16577798375)) (node (lf 3285391) (lf 81373255860236) (lf 3285391) (lf 3285391)))) (node (node (node (lf 13355901063) (lf 3178821) (lf 120958896275516) (lf 13355901063)) (node (lf 15570616456) (lf 15033983072) (lf 15570616456) (lf 15570616456)) (node (lf 113813078204559) (lf 136347495432238) (lf 113813078204559) (lf 113813078204559)) (node (lf 7986896947) (lf 1062926485121916940) (lf 7986896947) (lf 7986896947))) (node (node (lf 1224996691971784712) (lf 3260781) (lf 7305793462074738245692) (lf 1224996691971784712)) (node (lf 31339772698647) (lf 12482723856) (lf 31339772698647) (lf 31339772698647)) (node (lf 123709622395033) (lf 1008923970718318644) (lf 123709622395033) (lf 123709622395033)) (node (lf 113643749955257345633878072) (lf 1099000915765919782) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 84628054144109948558278664) (lf 107212584632344) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 139100906021021) (lf 8264961083723387158552) (lf 139100906021021) (lf 139100906021021)) (node (lf 15101304993) (lf 13825065024) (lf 15101304993) (lf 15101304993)) (node (lf 9445872510601273245884) (lf 1062972122102333528) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 8117414157133615939732) (lf 138549404860468) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 13490512069) (lf 100066027552796) (lf 13490512069) (lf 13490512069)) (node (lf 13282196226605860044872) (lf 136353804124246) (lf 13282196226605860044872) (lf 13282196226605860044872)) (node (lf 3440913) (lf 882782497342423052) (lf 3440913) (lf 3440913))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3162407) (lf 8117459186528457113620) (lf 77978150488493595035746308)) (node (lf 1269911) (lf 1116994973108994106) (lf 1269911) (lf 1269911)) (node (lf 8560262138234951729288) (lf 7600959364060951412764) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16040943819) (lf 9150593986731289870426) (lf 16040943819) (lf 16040943819))) (node (node (lf 1812045835) (lf 3408207) (lf 120960372670546) (lf 1812045835)) (node (lf 25841409253391) (lf 136350381572208) (lf 25841409253391) (lf 25841409253391)) (node (lf 981902380672499858) (lf 1135043453861691438) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 13724936103172250681444) (lf 12819251250) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 29138736029715) (lf 3506553) (lf 9003056064037875679324) (lf 29138736029715)) (node (lf 35737953558553) (lf 917520) (lf 35737953558553) (lf 35737953558553)) (node (lf 120410684874907) (lf 7896107283534492270646) (lf 120410684874907) (lf 120410684874907)) (node (lf 8255332411) (lf 891816086688284732) (lf 8255332411) (lf 8255332411))) (node (node (lf 3959660571) (lf 89620667072540) (lf 3959660571) (lf 3959660571)) (node (lf 1614019) (lf 9298059816646293913624) (lf 1614019) (lf 1614019)) (node (lf 1990887) (lf 1117015860944044096) (lf 1990887) (lf 1990887)) (node (lf 2056383) (lf 108860778528776) (lf 2056383) (lf 2056383)))) (node (node (node (lf 872488965) (lf 3162419) (lf 127554758180906) (lf 872488965)) (node (lf 6509830169) (lf 123151745310784) (lf 6509830169) (lf 6509830169)) (node (lf 1663173) (lf 8265105201110486532124) (lf 1663173) (lf 1663173)) (node (lf 1941739) (lf 12818907144) (lf 1941739) (lf 1941739))) (node (node (lf 15944059559947) (lf 3391835) (lf 7305793449980110340134) (lf 15944059559947)) (node (lf 92487031319406406267060242) (lf 1116976278524854288) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 119311441649815) (lf 1135009369000722484) (lf 119311441649815) (lf 119311441649815)) (node (lf 8121147447) (lf 14966931530) (lf 8121147447) (lf 8121147447))) (node (node (lf 83572884127876) (lf 3539327) (lf 83572884127876) (lf 83572884127876)) (node (lf 94905178124558541550665770) (lf 8043483061248158040088) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 139103322218715) (lf 963872580610555962) (lf 139103322218715) (lf 139103322218715)) (node (lf 68727732019293) (lf 1004413780866187334) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 15944730714125) (lf 107214597963822) (lf 15944730714125) (lf 15944730714125)) (node (lf 47834057990151) (lf 8265123213309972791320) (lf 47834057990151) (lf 47834057990151)) (node (lf 16443613413) (lf 8265105225299742343240) (lf 16443613413) (lf 16443613413)) (node (lf 8657969217) (lf 7453331357280361742344) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 2617319431) (lf 3391803) (lf 13556596792) (lf 2617319431)) (node (lf 30239724199943) (lf 1008919577168183374) (lf 30239724199943) (lf 30239724199943)) (node (lf 43435743043599) (lf 7516618798) (lf 43435743043599) (lf 43435743043599)) (node (lf 62129856946281) (lf 1044909887320743944) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 5301739535) (lf 3228003) (lf 891820483057057848) (lf 5301739535)) (node (lf 33538930286613) (lf 100059182432272) (lf 33538930286613) (lf 33538930286613)) (node (lf 53332287234073) (lf 1135017065582231604) (lf 53332287234073) (lf 53332287234073)) (node (lf 66528440393833) (lf 16376127604) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 14429642887) (lf 100066497314832) (lf 14429642887) (lf 14429642887)) (node (lf 35738222026805) (lf 900803493190074392) (lf 35738222026805) (lf 35738222026805)) (node (lf 1827035) (lf 9298122885732774887482) (lf 1827035) (lf 1827035)) (node (lf 139105067049149) (lf 1099000918181838922) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 121506572230797) (lf 109964249595956) (lf 121506572230797) (lf 121506572230797)) (node (lf 1646665) (lf 837755296490618908) (lf 1646665) (lf 1646665)) (node (lf 16040911015) (lf 138552290541646) (lf 16040911015) (lf 16040911015)) (node (lf 3350935) (lf 9395699724) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13745036271623) (lf 3293509) (lf 108864805060676) (lf 13745036271623)) (node (lf 10994736874783047434250) (lf 16644333688) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 15101190345) (lf 1117002666804314158) (lf 15101190345) (lf 15101190345)) (node (lf 111830139851395719213236274) (lf 747678908379611156) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 3422724115) (lf 3375473) (lf 7969885255928744820796) (lf 3422724115)) (node (lf 65424633258023) (lf 117653516058640) (lf 65424633258023) (lf 65424633258023)) (node (lf 1008925627905540248) (lf 123152819290164) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 141303956283625) (lf 891810589130145842) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 84628054252200188107194376) (lf 89620398735384) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 532543) (lf 102264782405656) (lf 532543) (lf 532543)) (node (lf 9445746397716005191840) (lf 113257214492736) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 1056863) (lf 1062972122370768988) (lf 1056863) (lf 1056863))) (node (node (lf 270363) (lf 100066497396790) (lf 270363) (lf 270363)) (node (lf 14564270279) (lf 9297978754052024352796) (lf 14564270279) (lf 14564270279)) (node (lf 15638257865) (lf 136354072559706) (lf 15638257865) (lf 15638257865)) (node (lf 3178773) (lf 9932570644) (lf 3178773) (lf 3178773))))) (node (node (node (node (lf 1335429) (lf 3326247) (lf 11140530214) (lf 1335429)) (node (lf 1237135) (lf 109955995164736) (lf 1237135) (lf 1237135)) (node (lf 12175328519692063694914) (lf 9150485866255372320796) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 15772246187) (lf 9298276029010826690656) (lf 15772246187) (lf 15772246187))) (node (node (lf 5033517067) (lf 3539279) (lf 120960775323736) (lf 5033517067)) (node (lf 11142328850567594852366) (lf 1135043458626453624) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 1761367) (lf 12214255668) (lf 1761367) (lf 1761367)) (node (lf 13724936103172250566708) (lf 12616982588) (lf 13724936103172250566708) (lf 13724936103172250566708))) (node (node (lf 29139004465157) (lf 3375485) (lf 29139004465157) (lf 29139004465157)) (node (lf 66524816023605) (lf 117655261069328) (lf 66524816023605) (lf 66524816023605)) (node (lf 9224371956933029675162) (lf 119858981978166) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16980599027) (lf 891820484734795844) (lf 16980599027) (lf 16980599027))) (node (node (lf 6107389979) (lf 900809546141335580) (lf 6107389979) (lf 6107389979)) (node (lf 1613893) (lf 927825093638864920) (lf 1613893) (lf 1613893)) (node (lf 1990819) (lf 1135043453861691456) (lf 1990819) (lf 1990819)) (node (lf 1958111) (lf 127552476479496) (lf 1958111) (lf 1958111)))) (node (node (node (lf 4630618117) (lf 3375413) (lf 107764085456946) (lf 4630618117)) (node (lf 10805813401) (lf 138549404860480) (lf 10805813401) (lf 10805813401)) (node (lf 14832722061) (lf 9150593952646429409308) (lf 14832722061) (lf 14832722061)) (node (lf 2072813) (lf 122604673761288) (lf 2072813) (lf 2072813))) (node (node (lf 1206980094170578948) (lf 3277149) (lf 846774590507515954) (lf 1206980094170578948)) (node (lf 133603213598867) (lf 819740897712504848) (lf 133603213598867) (lf 133603213598867)) (node (lf 8191327264458147414166) (lf 117653516058676) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 7986667575) (lf 14497079384) (lf 7986667575) (lf 7986667575))) (node (node (lf 3691192343) (lf 109962102112323) (lf 3691192343) (lf 3691192343)) (node (lf 103916399648923) (lf 83566373748760) (lf 103916399648923) (lf 103916399648923)) (node (lf 139103053766813) (lf 109963645616186) (lf 139103053766813) (lf 139103053766813)) (node (lf 68727329366109) (lf 990900776048754758) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 51129505521677) (lf 119859854393390) (lf 51129505521677) (lf 51129505521677)) (node (lf 98531217821732469624815622) (lf 9150593950447406153752) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1892455) (lf 8265123239698251857992) (lf 1892455) (lf 1892455)) (node (lf 17249018081) (lf 7969876220142187741192) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 4765048839) (lf 3350935) (lf 15570108472) (lf 4765048839)) (node (lf 10847144912192639614982) (lf 14362001443) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 12322920488879339913230) (lf 1116992771199516718) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 1657395039200723052) (lf 14966423564) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 13892706443) (lf 3178857) (lf 972886377069330488) (lf 13892706443)) (node (lf 11363464596172608782356) (lf 426000) (lf 11363464596172608782356) (lf 11363464596172608782356)) (node (lf 12691792317210438467608) (lf 113257214492724) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 66528306077785) (lf 882796792805621798) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 13745439023113) (lf 113260637044752) (lf 13745439023113) (lf 13745439023113)) (node (lf 68723570860085) (lf 1008889885857579032) (lf 68723570860085) (lf 68723570860085)) (node (lf 12987084341976450695256) (lf 927851479636181056) (lf 12987084341976450695256) (lf 12987084341976450695256)) (node (lf 141304224522429) (lf 1062964968028889170) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 121506840682645) (lf 548916) (lf 121506840682645) (lf 121506840682645)) (node (lf 57730333745223) (lf 10469408796) (lf 57730333745223) (lf 57730333745223)) (node (lf 9076870068535266164902) (lf 981897975981359182) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3293449) (lf 111060070252556) (lf 3293449) (lf 3293449)))) (node (node (node (lf 9740205138888510980100) (lf 3227975) (lf 127556503011396) (lf 9740205138888510980100)) (node (lf 15771984011) (lf 981902377450422358) (lf 15771984011) (lf 15771984011)) (node (lf 50033618214931) (lf 1117005965339246638) (lf 50033618214931) (lf 50033618214931)) (node (lf 16443662515) (lf 909808494965243924) (lf 16443662515) (lf 16443662515))) (node (node (lf 5570453523) (lf 3482023) (lf 9002983988851651575868) (lf 5570453523)) (node (lf 100617327796375) (lf 138546787123216) (lf 100617327796375) (lf 100617327796375)) (node (lf 1117015867454455960) (lf 7379535399074901999670) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 9445854497302812360920) (lf 122608163455032) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 88520954912905) (lf 900809545872900120) (lf 88520954912905) (lf 88520954912905)) (node (lf 1564859) (lf 10201071640) (lf 1564859) (lf 1564859)) (node (lf 876647) (lf 14630469696) (lf 876647) (lf 876647)) (node (lf 974959) (lf 630578718380752904) (lf 974959) (lf 974959))) (node (node (lf 221207) (lf 963870386754863158) (lf 221207) (lf 221207)) (node (lf 119310502125705) (lf 8264979100320919928860) (lf 119310502125705) (lf 119310502125705)) (node (lf 16712016073) (lf 138553498501216) (lf 16712016073) (lf 16712016073)) (node (lf 3473689) (lf 111060607123476) (lf 3473689) (lf 3473689)))))) (node (node (node (node (node (lf 286725) (lf 3522845) (lf 129752305074196) (lf 286725)) (node (lf 778255) (lf 1116999922186387510) (lf 778255) (lf 778255)) (node (lf 128107668906181) (lf 10469507100) (lf 128107668906181) (lf 128107668906181)) (node (lf 7449960523) (lf 1008923971792142422) (lf 7449960523) (lf 7449960523))) (node (node (lf 13490004103) (lf 3162443) (lf 127556637229126) (lf 13490004103)) (node (lf 12684976269) (lf 1117012565295038554) (lf 12684976269) (lf 12684976269)) (node (lf 12470512451469747699730) (lf 917550) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 16309182643) (lf 1062930883168428052) (lf 16309182643) (lf 16309182643))) (node (node (lf 12013723795) (lf 3277173) (lf 8560262135479863541828) (lf 12013723795)) (node (lf 1107989974220161190) (lf 1117002666804314128) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 51133398212635) (lf 963870381587300406) (lf 51133398212635) (lf 51133398212635)) (node (lf 1153058410180968664) (lf 118760074313784) (lf 1153058410180968664) (lf 1153058410180968664))) (node (node (lf 7969714099905612644488) (lf 981891931351760920) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 11806492703664705601568) (lf 1116976278525181976) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 106994141370981130044981282) (lf 1008923970718318656) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 2105591) (lf 8117233999950018412552) (lf 2105591) (lf 2105591)))) (node (node (node (lf 1597575) (lf 3326251) (lf 134151559610406) (lf 1597575)) (node (lf 8191210140627507527822) (lf 1335360) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 14698537163) (lf 9150512887853136592924) (lf 14698537163) (lf 14698537163)) (node (lf 13429788193594314408036) (lf 122608834625599) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 11476787339) (lf 3424599) (lf 129757136912476) (lf 11476787339)) (node (lf 63225610018867) (lf 83567178874896) (lf 63225610018867) (lf 63225610018867)) (node (lf 48934106488855) (lf 102258876825652) (lf 48934106488855) (lf 48934106488855)) (node (lf 138555110105330) (lf 13154115652) (lf 138555110105330) (lf 138555110105330))) (node (node (lf 10182836931262867980292) (lf 3539325) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 1531963) (lf 1135043453861691408) (lf 1531963) (lf 1531963)) (node (lf 53332555816989) (lf 963870383332311094) (lf 53332555816989) (lf 53332555816989)) (node (lf 16846315707) (lf 972885278027612228) (lf 16846315707) (lf 16846315707))) (node (node (lf 12550627475) (lf 13087506460) (lf 12550627475) (lf 12550627475)) (node (lf 1459221259480481796) (lf 10201464856) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 7047258181) (lf 9150512912042392404040) (lf 7047258181) (lf 7047258181)) (node (lf 8658067569) (lf 846751500763332616) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 10000375941) (lf 3424567) (lf 120958225186866) (lf 10000375941)) (node (lf 319523) (lf 13423370312) (lf 319523) (lf 319523)) (node (lf 1810573) (lf 102258474123310) (lf 1810573) (lf 1810573)) (node (lf 7584210991) (lf 1004413776705437704) (lf 7584210991) (lf 7584210991))) (node (node (lf 10537246853) (lf 3440993) (lf 882808885621522488) (lf 10537246853)) (node (lf 8929061901273685835922) (lf 1008892084880637968) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 53332287348809) (lf 138546787123252) (lf 53332287348809) (lf 53332287348809)) (node (lf 16577880279) (lf 14967079004) (lf 16577880279) (lf 16577880279))) (node (node (lf 10268893331) (lf 89620398407696) (lf 10268893331) (lf 10268893331)) (node (lf 138001260109979) (lf 10200924184) (lf 138001260109979) (lf 138001260109979)) (node (lf 1135030266232520860) (lf 113262180548666) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 114852675792889672658419772) (lf 945866978798223434) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 85835946946058649289785356) (lf 102265520603188) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 127008023109831) (lf 85765397004316) (lf 127008023109831) (lf 127008023109831)) (node (lf 7986798631) (lf 1135017065582559304) (lf 7986798631) (lf 7986798631)) (node (lf 3219847) (lf 8560181037701221892104) (lf 3219847) (lf 3219847)))) (node (node (node (lf 11208351879) (lf 3506497) (lf 111063291478076) (lf 11208351879)) (node (lf 1908903) (lf 15033172003) (lf 1908903) (lf 1908903)) (node (lf 13893165199) (lf 117653516058670) (lf 13893165199) (lf 13893165199)) (node (lf 7852679251) (lf 1004418175020449804) (lf 7852679251) (lf 7852679251))) (node (node (lf 10035172900632860393480) (lf 3178861) (lf 1044956066809086008) (lf 10035172900632860393480)) (node (lf 11363716799950966136852) (lf 100059853537296) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 119311441666201) (lf 917556) (lf 119311441666201) (lf 119311441666201)) (node (lf 113643749955258445950812216) (lf 972868785353195558) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 48929945329673) (lf 123156241842192) (lf 48929945329673) (lf 48929945329673)) (node (lf 68723570810909) (lf 7379517368183718068248) (lf 68723570810909) (lf 68723570810909)) (node (lf 15101305049) (lf 109958679560256) (lf 15101305049) (lf 15101305049)) (node (lf 9445872513900345000124) (lf 1044953873624399960) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 121508719730829) (lf 123158389325876) (lf 121508719730829) (lf 121508719730829)) (node (lf 57729259970569) (lf 6863008536317934354460) (lf 57729259970569) (lf 57729259970569)) (node (lf 66528037642313) (lf 119861129461846) (lf 66528037642313) (lf 66528037642313)) (node (lf 3293453) (lf 129751768203276) (lf 3293453) (lf 3293453))))) (node (node (node (node (lf 286727) (lf 3473695) (lf 7305793440084505690132) (lf 286727)) (node (lf 1319055) (lf 12483584058) (lf 1319055) (lf 1319055)) (node (lf 14564270217) (lf 85769423683612) (lf 14564270217) (lf 14564270217)) (node (lf 16040960235) (lf 1135024762163953750) (lf 16040960235) (lf 16040960235))) (node (node (lf 13490135177) (lf 3293515) (lf 129755928952906) (lf 13490135177)) (node (lf 1941645) (lf 1117015865977405536) (lf 1941645) (lf 1941645)) (node (lf 133605092909203) (lf 1135024762163740718) (lf 133605092909203) (lf 133605092909203)) (node (lf 68727597867061) (lf 12819185706) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 14161436819) (lf 3375481) (lf 8560280160873489334360) (lf 14161436819)) (node (lf 35737953558581) (lf 14362001424) (lf 35737953558581) (lf 35737953558581)) (node (lf 121510733439131) (lf 1116992771199598646) (lf 121510733439131) (lf 121510733439131)) (node (lf 8389615707) (lf 134153237332024) (lf 8389615707) (lf 8389615707))) (node (node (lf 972865490711117960) (lf 1116999920173121560) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 581699) (lf 8043681219631762702360) (lf 581699) (lf 581699)) (node (lf 1876163) (lf 1008926169741606976) (lf 1876163) (lf 1876163)) (node (lf 2056439) (lf 9127264264) (lf 2056439) (lf 2056439)))) (node (node (node (lf 1597587) (lf 3457327) (lf 107763548586026) (lf 1597587)) (node (lf 6509830173) (lf 119857706909760) (lf 6509830173) (lf 6509830173)) (node (lf 14698504331) (lf 10469900316) (lf 14698504331) (lf 14698504331)) (node (lf 1639378441600868452) (lf 1004379691844468744) (lf 1639378441600868452) (lf 1639378441600868452))) (node (node (lf 13624500363) (lf 3211609) (lf 134156257230956) (lf 13624500363)) (node (lf 63225878437907) (lf 963853888912556048) (lf 63225878437907) (lf 63225878437907)) (node (lf 103367511432038939215052822) (lf 963872580610506804) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 2023543) (lf 14966898758) (lf 2023543) (lf 2023543))) (node (node (lf 702645114753925252) (lf 3441023) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 32439015923739) (lf 702645109048705048) (lf 32439015923739) (lf 32439015923739)) (node (lf 1567305453124927516) (lf 900822184887844922) (lf 1567305453124927516) (lf 1567305453124927516)) (node (lf 9298289549712696230074) (lf 1062957271447494724) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 14698373275) (lf 1116999920441557020) (lf 14698373275) (lf 14698373275)) (node (lf 1026930679425286276) (lf 963853890657894424) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 15906709733) (lf 13422690376) (lf 15906709733) (lf 15906709733)) (node (lf 8658034785) (lf 1044909887320424456) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 1105927) (lf 3309881) (lf 12616958008) (lf 1105927)) (node (lf 1400995) (lf 13826023502) (lf 1400995) (lf 1400995)) (node (lf 1062970471896088716) (lf 426030) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 16040943823) (lf 1004421473286946824) (lf 16040943823) (lf 16040943823))) (node (node (lf 1140973579) (lf 3539297) (lf 1044938474622779448) (lf 1140973579)) (node (lf 33538661834773) (lf 4295344144) (lf 33538661834773) (lf 33538661834773)) (node (lf 48934106505241) (lf 981894675969933364) (lf 48934106505241) (lf 48934106505241)) (node (lf 16577650871) (lf 15839256684) (lf 16577650871) (lf 16577650871))) (node (node (lf 12282159251) (lf 13086605328) (lf 12282159251) (lf 12282159251)) (node (lf 9224227824150619963546) (lf 1134990677302951960) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 778327) (lf 12483166266) (lf 778327) (lf 778327)) (node (lf 139105067245789) (lf 990902975072010314) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 86322065875085) (lf 109955995041827) (lf 86322065875085) (lf 86322065875085)) (node (lf 8486430125394151096454) (lf 10469359644) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15638257863) (lf 123159127523406) (lf 15638257863) (lf 15638257863)) (node (lf 3293443) (lf 7305577262904345001996) (lf 3293443) (lf 3293443)))) (node (node (node (lf 13356032135) (lf 3195205) (lf 127555966140476) (lf 13356032135)) (node (lf 1400875) (lf 1335408) (lf 1400875) (lf 1400875)) (node (lf 8781650092016033906830) (lf 927851479636181038) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 8255332435) (lf 12819005460) (lf 8255332435) (lf 8255332435))) (node (node (lf 1224996691971768328) (lf 3309933) (lf 7453367414664683094076) (lf 1224996691971768328)) (node (lf 65424767508519) (lf 109955995140112) (lf 65424767508519) (lf 65424767508519)) (node (lf 136904298930329) (lf 117655261069364) (lf 136904298930329) (lf 136904298930329)) (node (lf 136905775554793) (lf 891806191083634730) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 84628054252200188107210772) (lf 107212584681496) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 16980091037) (lf 819738702581776408) (lf 16980091037) (lf 16980091037)) (node (lf 17248821465) (lf 963883575726948416) (lf 17248821465) (lf 17248821465)) (node (lf 1056891) (lf 1098997069152944216) (lf 1056891) (lf 1056891))) (node (node (lf 8117414157133615939724) (lf 138551552344116) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 119310502125765) (lf 8264961085922410414108) (lf 119310502125765) (lf 119310502125765)) (node (lf 13282196226605860028488) (lf 138552827412566) (lf 13282196226605860028488) (lf 13282196226605860028488)) (node (lf 3457297) (lf 91269397528596) (lf 3457297) (lf 3457297))))) (node (node (node (node (lf 1106053) (lf 3211559) (lf 8560181044298291658772) (lf 1106053)) (node (lf 1269903) (lf 1135009371618508858) (lf 1269903) (lf 1269903)) (node (lf 1663051) (lf 109961632350236) (lf 1663051) (lf 1663051)) (node (lf 16040943787) (lf 1135026961187209306) (lf 16040943787) (lf 16040943787))) (node (node (lf 2885787659) (lf 3440975) (lf 127557442535506) (lf 2885787659)) (node (lf 61026049810471) (lf 136352529055856) (lf 61026049810471) (lf 61026049810471)) (node (lf 1089988771729391762) (lf 837769590141796404) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 13724936103172250681396) (lf 14966734898) (lf 13724936103172250681396) (lf 13724936103172250681396))) (node (node (lf 29139004465171) (lf 3539321) (lf 29139004465171) (lf 29139004465171)) (node (lf 66524816023607) (lf 16643981328) (lf 66524816023607) (lf 66524816023607)) (node (lf 138003407790235) (lf 9150485880549023481910) (lf 138003407790235) (lf 138003407790235)) (node (lf 8255266907) (lf 1004418178241675324) (lf 8255266907) (lf 8255266907))) (node (node (lf 6107144219) (lf 819744752848519196) (lf 6107144219) (lf 6107144219)) (node (lf 1630403) (lf 113259898847256) (lf 1630403) (lf 1630403)) (node (lf 1892515) (lf 1135030259721961536) (lf 1892515) (lf 1892515)) (node (lf 2023663) (lf 111059801817096) (lf 2023663) (lf 2023663)))) (node (node (node (lf 1409359877) (lf 3195187) (lf 134151828045866) (lf 1409359877)) (node (lf 4362346513) (lf 10939662400) (lf 4362346513) (lf 4362346513)) (node (lf 1810635) (lf 963856089681149980) (lf 1810635) (lf 1810635)) (node (lf 16980484325) (lf 9127583752) (lf 16980484325) (lf 16980484325))) (node (node (lf 15944059559941) (lf 3490139) (lf 7969885243834116915238) (lf 15944059559941)) (node (lf 102816619585683) (lf 1134990677302771728) (lf 102816619585683) (lf 102816619585683)) (node (lf 135804116164807) (lf 109955995140148) (lf 135804116164807) (lf 135804116164807)) (node (lf 7986896983) (lf 14094426194) (lf 7986896983) (lf 7986896983))) (node (node (lf 85771907383428) (lf 107214597963811) (lf 85771907383428) (lf 85771907383428)) (node (lf 94905178124558541550665754) (lf 8264843990133075312664) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 123709890977949) (lf 1008908577555349562) (lf 123709890977949) (lf 123709890977949)) (node (lf 68727732019261) (lf 1004418178912763974) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 33537051025421) (lf 113262784528430) (lf 33537051025421) (lf 33537051025421)) (node (lf 98531217821735768226848834) (lf 981868289167409176) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 15906676933) (lf 963880278936961096) (lf 15906676933) (lf 15906676933)) (node (lf 8657838145) (lf 7969840191345168711688) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 4764803079) (lf 3440955) (lf 14093533240) (lf 4764803079)) (node (lf 56628540203047) (lf 1008919579315667022) (lf 56628540203047) (lf 56628540203047)) (node (lf 12322920488879339946054) (lf 138546787024942) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 70926084186217) (lf 1062924286098661384) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 5301723147) (lf 3260771) (lf 972885277557686328) (lf 5301723147)) (node (lf 64325524332597) (lf 102258474123280) (lf 64325524332597) (lf 64325524332597)) (node (lf 66526963769369) (lf 13825065012) (lf 66526963769369) (lf 66526963769369)) (node (lf 66528440295513) (lf 16375513183) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 14429905047) (lf 107214597963792) (lf 14429905047) (lf 14429905047)) (node (lf 35738222026781) (lf 927825091356950552) (lf 35738222026781) (lf 35738222026781)) (node (lf 1827031) (lf 9298167921729048674362) (lf 1827031) (lf 1827031)) (node (lf 141304224719069) (lf 1004421478253002834) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 121508719730843) (lf 113260637044788) (lf 121508719730843) (lf 121508719730843)) (node (lf 48933166964805) (lf 85766202359836) (lf 48933166964805) (lf 48933166964805)) (node (lf 16577781959) (lf 8043744299713359953998) (lf 16577781959) (lf 16577781959)) (node (lf 3178761) (lf 103363488743436) (lf 3178761) (lf 3178761)))) (node (node (node (lf 13745036271621) (lf 3342661) (lf 111063828348996) (lf 13745036271621)) (node (lf 10994736881380117200906) (lf 16644595832) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 1843401) (lf 1135017065582231598) (lf 1843401) (lf 1843401)) (node (lf 16577896691) (lf 122605479067668) (lf 16577896691) (lf 16577896691))) (node (node (lf 5570207763) (lf 3408241) (lf 8560181066288524214332) (lf 5570207763)) (node (lf 65424633159703) (lf 123151745286160) (lf 65424633159703) (lf 65424633159703)) (node (lf 1117015867454570648) (lf 1135030259721961524) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 141303956283609) (lf 1004418177570586674) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 84122774184073) (lf 83567380529176) (lf 84122774184073) (lf 84122774184073)) (node (lf 516155) (lf 9297996766251510611992) (lf 516155) (lf 516155)) (node (lf 843877) (lf 1117005965339246656) (lf 843877) (lf 843877)) (node (lf 1007735) (lf 1062977062656868447) (lf 1007735) (lf 1007735))) (node (node (lf 270359) (lf 107214598045750) (lf 270359) (lf 270359)) (node (lf 15638012103) (lf 837755296893321244) (lf 15638012103) (lf 15638012103)) (node (lf 136904835899593) (lf 138553095848026) (lf 136904835899593) (lf 136904835899593)) (node (lf 3293461) (lf 103364025614356) (lf 3293461) (lf 3293461))))) (node (node (node (node (lf 1597573) (lf 3162411) (lf 103365233573926) (lf 1597573)) (node (lf 1564823) (lf 113254932676643) (lf 1564823) (lf 1564823)) (node (lf 12175256455500754599946) (lf 9298059818845317169180) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 9224444023324234301610) (lf 1135043453861691504) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 9597722763) (lf 3162451) (lf 127557845188696) (lf 9597722763)) (node (lf 11142328850567594819598) (lf 702645106632753168) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 48934106587207) (lf 1008906378532012084) (lf 48934106587207) (lf 48934106587207)) (node (lf 139104933028083) (lf 12819333180) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 83417800140907063963435012) (lf 3391869) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 66524279119897) (lf 1135024762163740688) (lf 66524279119897) (lf 66524279119897)) (node (lf 9224371956933029609626) (lf 123157516910646) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 16980599019) (lf 909834883244310596) (lf 16980599019) (lf 16980599019))) (node (node (lf 10537361555) (lf 927831143905607708) (lf 10537361555) (lf 10537361555)) (node (lf 1459221259681833026) (lf 9298086838244058185752) (lf 1459221259681833026) (lf 1459221259681833026)) (node (lf 8929278100447367282850) (lf 113263120072776) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 1958079) (lf 134149546344456) (lf 1958079) (lf 1958079)))) (node (node (node (lf 4630683653) (lf 3424565) (lf 108863597101106) (lf 4630683653)) (node (lf 15100813469) (lf 927851485340483656) (lf 15100813469) (lf 15100813469)) (node (lf 1810629) (lf 9298167905236374257692) (lf 1810629) (lf 1810629)) (node (lf 1957999) (lf 882780300131205128) (lf 1957999) (lf 1957999))) (node (node (lf 10537246859) (lf 3342685) (lf 7305793456577180106802) (lf 10537246859)) (node (lf 837769598262853778) (lf 837755296490422288) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 9076798002144061571222) (lf 119852807749684) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16712130803) (lf 14496292952) (lf 16712130803) (lf 16712130803))) (node (node (lf 5838675991) (lf 113260637044803) (lf 5838675991) (lf 5838675991)) (node (lf 138001394393267) (lf 819738698689396760) (lf 138001394393267) (lf 138001394393267)) (node (lf 16980386013) (lf 7896107285733515526202) (lf 16980386013) (lf 16980386013)) (node (lf 68727329366077) (lf 1004423676470984774) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 33537050976269) (lf 123158389325870) (lf 33537050976269) (lf 33537050976269)) (node (lf 98531217821735768159698950) (lf 9298167903037351002136) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7986815079) (lf 1008916275210747976) (lf 7986815079) (lf 7986815079)) (node (lf 141304157634784) (lf 8117450172732132589576) (lf 141304157634784) (lf 141304157634784)))) (node (node (node (lf 9597689991) (lf 3375425) (lf 15838576696) (lf 9597689991)) (node (lf 12282290311) (lf 14362894422) (lf 12282290311) (lf 12282290311)) (node (lf 13893198023) (lf 12482723886) (lf 13893198023) (lf 13893198023)) (node (lf 1657395039200723048) (lf 122604942196748) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 13892706439) (lf 3211625) (lf 1044943972181000248) (lf 13892706439)) (node (lf 11363716799950966136882) (lf 117653515960336) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 12691900403601495359512) (lf 1135020364117164084) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 66528306077753) (lf 909818390569893926) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 31337759301653) (lf 1335312) (lf 31337759301653) (lf 31337759301653)) (node (lf 68723570860061) (lf 83570400329752) (lf 68723570860061) (lf 68723570860061)) (node (lf 12986944728738600517664) (lf 13422362688) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 139104664527037) (lf 1062972121699680338) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 121506840682637) (lf 1597492) (lf 121506840682637) (lf 121506840682637)) (node (lf 48933166964745) (lf 963856087936040988) (lf 48933166964745) (lf 48933166964745)) (node (lf 1908841) (lf 9150593980134220103758) (lf 1908841) (lf 1908841)) (node (lf 3326217) (lf 115458116829196) (lf 3326217) (lf 3326217)))) (node (node (node (lf 9740205143286557491204) (lf 3260743) (lf 129755526299716) (lf 9740205143286557491204)) (node (lf 1053944578863022218) (lf 981902379597906006) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 63227757748243) (lf 1135020364117164078) (lf 63227757748243) (lf 63227757748243)) (node (lf 16577880275) (lf 972858889748545556) (lf 16577880275) (lf 16577880275))) (node (node (lf 10134659219) (lf 3506545) (lf 9003056046445689634876) (lf 10134659219)) (node (lf 135801968418983) (lf 13422362640) (lf 135801968418983) (lf 135801968418983)) (node (lf 1794139) (lf 837769593765707830) (lf 1794139) (lf 1794139)) (node (lf 1153058410315284712) (lf 122608700391480) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 119307817394325) (lf 927831143637172248) (lf 119307817394325) (lf 119307817394325)) (node (lf 1564855) (lf 963853888912883736) (lf 1564855) (lf 1564855)) (node (lf 942183) (lf 15033172032) (lf 942183) (lf 942183)) (node (lf 974943) (lf 7305541231908302716936) (lf 974943) (lf 974943))) (node (node (lf 221199) (lf 981884785264377910) (lf 221199) (lf 221199)) (node (lf 128106595147913) (lf 837755300114546716) (lf 128106595147913) (lf 128106595147913)) (node (lf 1117020816129425608) (lf 16643981424) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3490073) (lf 115458653700116) (lf 3490073) (lf 3490073)))))))
set_option maxRecDepth 524288 in
private def p35522 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xeba903c5570aa613ca902c37f02960c12901c8c71223244c48852018f0e1e3c3b151ff871a00fc09288190749125e3438496a3fb068405f81e8a3f7155c36583c30981125e0878496a3f3152c3db856123360e1a8fbc55309da09043dd8574869b0df41a651f5841608540c2482790ba209a8f9c213044206128f8d1e9047a08540f651ef820a12628f6c5570aa613da8f5c5550aae124a2ecc5d90baa1e82158c24b056147a611e81849aa330c46a883571b05479e1cd8105092d4796391834ca3c70e6c24b51e18b82015c2f5807f22e7238c3eec8c10fb920a68b98828a3bf034c14f47d58b8e19b417a858704ba1f5446d434f86fa0d3a8eec37d0e460d3a8edc1a303dd47662d385ea89bf127c26f510b8492025c13b5107882a11941e95101a216441c1f09100a3af44c420a510b87ce0f6c88551d589b236d28e9c4d10996133c6e04cc587ce169c1d24ca3812e45625b0c46108652d465b28b5116c232641908ca296c30c5418c8cc496a32d945b08b51062e2d4a8e8c78f0f0a1c128e7c7a70e9147360a684bea2b30e4430591592389472e01e83a6a393082c10a8186a38f0df433c867d06954716124809d04ed0e9e2d583a68f8716ac302838d0492025c01e87c290eb230443a48a9841608540c647f791821fda411c7610d4d206643b87f990ba1fe23f7c54f1126226449588fd0fd622a407581f7095d050611c87b30a96191c1bd80d3064e230c464892b11fa202441489290fde23ec8e1829f01d603b432e865f04de170c02a8097006a18142d18277104a208c460890d0f9e235440c80150b0e09740a086b904121e0c0c88709069d470e323837b01a60a728e0c65d11ef247c49088f6a37f1eac1c251bd8a961ecc2b151bba3521ee43d04835923220d20c7d07f0b5242020c5c18b041a063a8dcc10f09350be61bc82f8a36f1f64437519986ea46621d1c039074546d62658baa857700c489b82bb061146ce42f91b1925620a20e4c54b0ac607248d7c8c5235b248440051ab829a06328d4c71f0e3a167a8d3c6150ca546960ff80eaa3471c8429e8768a343065c285519f8c8e197a8cec54b047646642b1919b90ce232e46688caa33308ec1c451978e36067419b51958aaa0df439687a0a3271a1c08782c283e719dc2cf86c10d5107c60f8820b03e5461e2c391870c5946462e4805d07791f6648d87d88e0f1a3c6d947038e0e1e1c381518f8e7a18b28c6c87910d9462e2c7858907f20f3a8c4c587230f239c48c88d0a30b0e341d351838c0a18a28c0c23d031145fe1d1862d22f721c4475c90d11d51a6e39f869a903f45ec40f47c384ee207c3e1886d074d45f63678157061145e60509178910f221c8bdc91910d945e60108019013e45dc048439f871a0e7a8bbc17d02ee089a8b7c5ad007e0e9a8b1c6850e5a0b128afc6cf02ae12fa8a7c22f04121584404892b1185450605e912f910e24643f049058dde1bd43d0488f8dd622063ff88cd122904e6390851c826704e400d81328c5f1bcc37d87a08c5718bc2bc862a902b180c31647d1872a101c1d7476d8b3e194c33c87a080f3040407f8226800f001c03c844300f200e48b1476b8bd645bc40a4079807200d48a7400781a6035403c8443000d00263b587850ed9001e01c80090006457c3028007104a1f44447843b22812076128912e8fab1f5440e47c79036189e460888080f301e406a8039006a00cc0048003000245247ec83950c4e3fa42dc89048c4f00d401c8fd92292168c00480030c4e1f1a8a9d153103d45d63c1865f125245ce49588f4a2e3246444348798f8621e28b7c91911b945b63028603206145ae48c881ea2c70a3c83f5161805204da482c3af086a0fb47ee8fdb0c0610842e083bb10f7459444447c7806a00e47ec83950066002400184351fba180c21088890f8e21ec8b591611fb5189e21a843f1fba3f8c30184210e7a221c3e188dd11ce24148b186270afe178434a515b8c0a456a003c0070006181413a48a3829a089a428c7d510a11f363e688a2a2d7002400085c1077545a62f588df8f8e237a8b3c5eb0afe1a528b2c7c710f5458e2d085b90bd63fa436f8fd4a2c30fb41d7515f850640ba8aec395075d456e473862ca2b310848a58824a29300e401a803322923f647f29157872a100c1d751558c5a221c8a9c91911cd45463d3865e902f246c40b5141884245028a7cfd908823f9a8a6c103026d452e3e8888e9043205c48d8820a2933f642d98fe4a28f246440a5145902a246442648399072450e4868822a283110c83b513f820a04da89ec8c9227723f43f7513982a20554018513782a6053c01841478292051c01851358e42069428e4d0f81a603b21c3c375070d2dc6053827e8d5b040c16146a78d5a16343534b6596e2343c18f831316c9343e5b88d0f06222e1a5b8c31d061e0c6c5b85133962e2c4c2648b0ea2630f4423883d2a25f040c33e82c2a25b083410a81eea257068c15c8348a25308f40a5818ca24f1e343c581d303ba089a892c20f042e07ba7e1c3d907ce0f8c7e15123849a165415c8262a23f447c891912520e5447e88f82d705924132892c2cd2075448e88f904ea243040c018859b0589447e83082d120714476033806b044d446e023813687430e341d05119a232446c01a8fcca2373e0488cc03700763dea88bc23b0709) (ReplayFast.packedGroup 6 0x4ace2dc915c9147155c45152b18f564abe1c3874b255b241c43052ab825a04ac01852a99136236a953c8a7095d4a9627191aaa54701ec07652a1817a17ac46f87e2a53f08ec929529d84760d4c9295243a486197294dc64724f54a6646f88e8a4f71ed493d47ed8ff61fb294bd13d0ac94a568d887eaa52708740c25291848215d2947c3850ffe05ca946d13706154a2e06d845ca51308b42959252a50f1cb429041938326072a942c14b06114a0e20b924f8c8a493a940c0d508ba0f8432f527f81a649f61c3925b01d549ee93092450cb949e60ce871b0671200e0e6880301d549de0ce850aa4eb052c18551e1a3c2158a8d2d1a5039949ce3d5838688af191422b5271834a147a937c64508b549b62ed83d0a4d7065c294870f0a1549a6213851ea4cf10ac058526591fe197a931c4270ee706bc396851e8cc31e5c260465b8cc21dcc32d5261845a497e3da8386a4bb03b492dc7f110cd49663db8386a4af105c2275255919620c2929c7b7070e49468cd8562a49f035422d524da27603b2925c8fb0cbd4926390851ea48f19141d9845ca48b21a44805243a47e15923ffc7ff10cd49062b1923f919623fa91ed14f01d948ee44987eaa473193414f523781da48d68a7865e900744ec40152338f9a21ca918c70f0a11486e10e818ca3c31d2c8efc907118946fe91691a1a27a03b2413c8271025467646b88c2a31f017c0308226a2ff1f3c40851678412236a8acc0eb0cba453e3f98900a26316b490d512b87821302890c0d501d9445e08786870589331600b8023026d2d863a485a90e9505061be8140926b0e645b042bb86fe0aea499c54b229d24c61c6917e925f16948b347d5848e1f52496c3e123c1072611781c8925716a48c7492986ea4672490c2512241247e01c8cc4923702748ac491986f6477a489c375237d0e9e1c683a687470e341d1490d8a9a46821c4c37507110a761bd829c84ef092413b4275849209d2212c391084923f611b8d0e8ac7152c2b148cd86fe44aa1dbc38f076d0ef61c783bc85f70de417d425d848e097212dc24704b509661238258853f0dec14f429986f60a62210c39108410cd61bb833485370dec14d42b584960ad2159c24b056523061ba9116870b0dd41c2438386ea0e0a1c0c375070122de1cb913090d700fc1d044878726121a1dcc38f07710eee1c783ba877f0e3c1df44838726120a242c3930909142e2a6850a88b7154422d480d90d62032434c86b10d1216e435885a909721ac425483390d620ca3f9c86b0fe508264668208900b2334402489b919a226a42ec8cd116d1fc646687f08fff23343ff401590ba00523f4c85d0fd11f7e42e87de9077217441d47cf91821f3a3f3c8c10fcd23ee47e88fa913323f444c482f91fa20ba41fc913107d229e48988a6910b244c44249079242247a45ac92111692156490885491af24ac46b47d392561f4a459c92b1165229649588a4912724ac44948539256214a421c92b108523ce4798906917b23cc45e48b191e622c245dc90d1175222e486888a8fcb24343f248af923622ba468c91911a11f0648c87c0913f246444f478392621e0a481c9350f052396496878291b724cc3c148d9925e1e0a46bc9290f0519d648186748c1b2394306458791ae161a46ac8d50b0d234e469858691a323442c3481391b6161a408c8d90b0d08264088208901f203c104480d90260822404c80d04111f4e4048208802b1f4c00a47cf8f9e00523e5c7cb00291f263e480148f8b1f1400a47c18f820052400c22f0a96158c4628921100206540e5891f0e221d24461892b10a60b4c19b522f88be10ca199c37706650cde1bb833686730ddc19c45098a9a1422256c54f095912be2a784ae88b3154422c44578aa2115a22ec55108b9107e1c8841e88470e44211441d87221072244c393091115862a585608abb152c2ae455f8a96157a907c23b241d48261be9208875f0e541d741398aaa04e28e6c557239947961be91e4a3df0e6c8f7522d847246f28ccc7b72331471630591c4a3731a1c8dc516f871a45ba8c5c0652315458e1289162a32f0ddc8cb5191871e4642915c5b30fa144d629e913488df156423745198aaa1462219c39908651ab612886ac860f0dfc183430b86fe0c2a186c37f0619124e1cd849286a30df41a8434b86fa0d2a1a4c37d0691098e126826296e3093c5b842bf84a20afa161c2510585126e1cd849a892b0e6c24a43d1872e0f42261c557098513062ab84c0897f155c25f430586fe0c12184c37f06110b1e12882c68583094416042c584a20b1213fc24f04fd0f4e1cb83d2879f0e5c1e743cb872e0f2a1e6c397079912661cd84988977155c25d44bd8aae12f22bac5530ae914862aa85208a3b155428e451b8aaa146a28fc5550a3d484e1cb9212a41b139c90651eb873647aa8afc55722bd464e1289192a2fb0dfc8be522983ca04ca913c16f244b231c3fdc9130ff5202e4058208a44707441135221807e0e9290fc5950d4922ae46688aa908f244c423521d834607a290dc699074a21d4484521981ea47fa90bc7f712114856031806f0829484e03785db07a50e961c683a4a4230dfc362814b0611483e2a587b70ac1125e1cd8496a41b05348fd520b845a0d5c0ca81ca900f08bc46781cb10d6201a8fcc23b23f14826391834a8acb152c2b243af808a)) (q (ReplayFast.packedGroup 6 0x4f6ca1783bd287a1b4c371815b0642127475e8d0108ee13daa26c67b23c51f462d887d0a89700e471a54499a020c646b454478b3209faa22c6f90bfd510e07a80f728833a549f88eb6a87f00e41d291b700f9209e3058827238950f601c887710de1f7c46f807f06324762720c3d907ce3902a1dcec90b4e3a92404c847101150e61328e88a86f03f43e0543586fa0dfc08182c6a867010c0c0840f01212206440816ea8634f1c4148918a85f015c03f542d8dbe33a2a15c5990d49508e75294231ede3b247558e9507b23a641be82cd05960b2476a8e6f1d3e1d7c1b881b303c60a2472c8e8f007a0e9498993e6a853005c0118134a84f1d7c355542580ae059403f542386fa0dfca10c2c1057e1654a0fc02304c502ee04b80baa83b0df4a0dc61d015e09faa0cc8ab11b54c6698c85eaa82f1814468541584ce3a22a09c7f7024d50463058420a81f0ef42bf848690ff1f3443f540d8b4a1b74496540b8aa2036c1045409a2ca1f127bccaa5062e2a9a7b7c37f1ecf176c03782629e173c2c7bc8f6f0dbe3d9a7bcc6e30dc23de2785cf071e161b74787537f81324dfc05e5407a5e2072aa02c16b00fd500e24f8deca80317041db53ff80ca0f429fec09d0c16108a9fdc09901794fe62dc8405075d4fde0328090a7eb1fc407653f38cf61a8a9f8c37d06fe4fbe0878687058d48ae025922aa7db20cc4815217824a485c34c53eb8cfa0b029f4c35719694f9e04b80bca7cb181488553e387ca0e925f2c67b25ed2f565eb8bd506b22f929f0c3e10b82015c1de53df8b720eba9eec6ff0e0a4f3c13653db87b217048ec53d98962479a9ebc5cf07a14f5633980fd090d4f4e0828134a7a305ac5ac53cf8b724f3620483aea797326c5aa8315196d102e20585b3075d4f2633d91eea78f191c32e44ad89a212b29e2c36312254f0e1bb871111ad4f06107821726854efe9df8cb706b232a29dfc35d06c634ba9dec359028a1af4151830f05f2244c421885ea7771ed493ec23724f94ee64348902a76f123c26152cb8d0a4b2a9dac7110e954ece120814d0aea4ec63c384c0a75f1acc26686e4a75b177c9928414a59f036c967533783fe03b295bc5250e1e1ea411792b706ce4cda9d5c3e323b14ea602a8039274f01fc8db83a0a74b06bc396851ca7471ef438053a18f7a4e4a92dd25b07114e7e0ca939d8e220cda9cdc36b23b94e6629f87bb0c7a0dac3b453978d9a0c329cac7a90a4a158a9c9c23f0ae94e463db9380a5df08e49775381847215928eac6bd028a0bea256c13f0d6612b2472c84710ad215642a88e49c23135c2658e10a3a7191432e4cff8a5237f267eccfd0bce33fa704c4d11bd12eb67048bbd172213345d64e09a3a647547044db9a7022ea25d8cbb11b714e3e26a84d316712ec626a8bb0a71b191446b538b82ae130a9c4c52516754e1e38791e09b734e1c6dc84d717194e1e26484cb17252ec626984c717614e1635986e6821304340848226a70713546d8538189a62e2a9bfc52908454df611983630f560c6c1c2537b86fa068c113537983460d3a9bbc1a5085a147a973c07b25cd4b8689192e0a4cf068406e9266a6630514998537591ae217c1c35373a67a447a9b8c04b02694dbe19c936d90aa2182985d30b07494b661b692d8a4b308ec92c52778e3649da9b5c1a323c94da61878aeaa6cf19f496b53658cfa1aa29b1c18104d94d862a1823f23b54d7e11b91c30f6a46c442f8388a5bb235c96e51a584561fc440291a4a6bb44f4075535b8f9a122296fd2df01d54b6e115811900f64b6c0ba534fa69e06a415f53598b6a1a929abc05504b94d5603d8172a69f464c9a782c0a6a7046411481caa6a308bc95b5321a642072a9a7c6850a394d363c7916306114d2e0218090829f053c1825349913223229a3c0cb06d2476a9a2c3050d920b129a1c0cb03d14d061519196a67f0a8c19b533d82060afa99dc15709814ce60a684c0a66f477c3a4533585f2212c4814c7d81aa034c63e51e18f524782999c39b0732146a998c6bd05f14cbe1669196a65b10bc0d6851ea65744ec0dc80e6a5cb19143f587f1112623fc972532981224a9e011812e912f4a9c44b5327901a2272992c07301d94c8e91d80eca643201442c482b90aa20aa98fc7fb10114c7602a85c322fd20062958800a6370a84184531991be234a962c45d08b617049628422a62f066419b531581764c4e3f48876a62309dc02a930f8f9e20920c9c11703254c3644587c8a61717ac984c8df10dd4c1e3ca8768a60b010c09a53038e5609ec1a752cd86fa4b32980c043231e00c297fc7fb10c60e22934c72124d14bf60a58188a5f7069429b81eea5f3162c2cc86a8a5db09e497652f78b621aa297ac8b511894bce1c381cd25e3201443352ef81aa03aa976c2b700614bae414865ca5d3067c0d08030a5cf04f40b952e588ba0f7432f52e38cf6479a970c2fd05854b7e89d880e912b22d444a52dd91ea197296dc7ed01d94b660d191dca5af16e435452d58f0e1e3c3b448f18fd223c2969c27f05254b4636387a0a59f193422d52cd8e4e0d34965c6810f414b26326829ca58f219c4658564a58b452c40852c3807a02f2960d1b123854afe30d827ea57b1cac1a752bb8e4214d43b4515981a6191c8ac527386ca49ca95cc0d301d54ade29592b58f52158a944c3652511) (q (ReplayFast.packedGroup 6 0x4614436887311e6126c6fa8dfb0a4a149c34a8e031862198c33486670ece0db4a798ef68937169c2ab8555073646e4082849b0cc61a5439e87410b4e0e3475a8ed31d2e3a8c12588d10c160a2474944a98f161e6420086ff240d12067668e73090212a4763460d8aa6155c0c0840f09e912a6059844f1d6a02648f584a90a023c942d3803d230a21dc3f480bd036607142948f170ebe5362254ceb5013247ac3068f250b4e00f48c288770fd212a405e460d9d5215642aa8dcd0aa637c4059844f0b6a188475a80990d16084c10d85490b4e00f48c2886d10ee21cc8b8889f0fd222f4a1c94f70b02182424480f901f612a46158531017207bc39887a901aa08e41a987470d56249433e8e25041112a605994fb089d128e22d889b0c1912068f58ecd0f261e2c2a985570aaa16e4025915d07aa1104200840507da12047a48f4d1ea23cd424f8de91bce149429394c1296e30a2240d1eb0902128c7af8f571c963cdc2d1803500ae1704254887d11060ef2254c88b0951220e3ed88e1295213442f544a98fca3a22251c0990aa6155c2a485550ab214046f88dcd14c2379c5888df30472035432287b30952389c7a18f3b08ba180c25184a1113a2264a1c880d0f06223407d866f26b512a61c88549093e12a47168f6d0aca168c30188c31126235c33792c4890302641c891eb0aae3d947ac8f751ca63cfc2d18603006a015c2e0849f077a220c43e86271116108c52e881109020052a7dc5530aaa37c4295863d1bed53e69e791f329dd53de280946ca9eb19f4a79c10305894c4e9f39313074d53c6a5c807c877701742e483ba8f971f343e554ef8aa6155c20084f49c13135c70454ed836604caa75c887074d45068a08422a9d321dc3f480bca9cf23bc43a83a6a9cb1cf46fb54e38b7250560259414a9c3155c2ac806507e60f32a6fc0b30426086c2aa8113038207ac2808c2aa9bb151c0d980bca9b7166424d4125824a21daa6cc5530aaa30cc6fb85271bf9535e1a88370a9ab23bc43a91caa9a715542ac861d815e187421954d18cfa0b12255c7610a8d1156398854681b312ac254845508a6459a06bc0d701b21f02a67c8f30d2953362ab855529414e26081813497734e24a668bb50a562ee2a66c5270a522efaa65c5530aaa2e8c5d28527166553265d285251755531e33e86aaa593036c96454c584ca0c2a1fec3fd293d530ea578562a983155c6f754bf90320482a5ec4dd115f22bc43754bb81ee199c8bf54b98fca1f6aa5bc36f0ed152d63da8645046e52ce9258388a9631ecc91694afa47e197aa56c7e50f91215638d8855268152ae3da8382a497492c43254a98aa6156403f83d508f14ab611d87b70e1e14941b193c5255a1d22a53c4cd09a637a2733ce67294b155c2aa94a2a3d719ec8f554a3820a1252a50c39b2371527e03283cca93b1eec2a19392a93730cca4cc5251855525e39681af069d4abe3d5870f255d51962d59464a4db01bc9365389966a4e2459b5495a61217a2a49c3e30b4e3902a1cc099287152467c682d31f01523e2c08488a91b173c1e7548b81ee070428093e70912227c3f05489890e00341de54878e421462a42c4fd0d8613d2a41c0990c061082a40c5c107c2015c1dd547f8b864d5aa3ec5c107c217aa092c7f902494e2e367938aa2ab0264301915508414d861b69360a8f709e40d58348a8df0df40f2946ea8f3060427e4c3d89b230f2a3bc7b70ac551d63d883850d361b9aa39d2730fa6217a979c22d25e551c643991849e1b0bac786546d81fa51b2a37c76106e151b63398488922f16d4355469b90d2245a148c2910d363a62476c8f311d94fde02093f690270acc41d8812a8d71ec4373891710d20e22a34c7b1071150ae2c5942aa8270df41bf8c9719320d5c5e9469b9d2a3964a0982c90d35504e68482eb06fe3272148d46b05223962484c35f1a651a6e1458e9e85234fc4752837d06fe0afc99e82c101e200a473785950cc616642c6867d04fe3b54747869b28260dc40f3829112123b0c39e8ecea8273b547528e6f0e6224261488ecf0c0a51a41c68d09048e242440886950b92170c3698eab1d9232d61fb85fe8d373b5475b8ea51cde3a7c65a869b051e3b3a65ac7950f1a0a3c3b2469b807e0df416d873f0d3632d4663890906ae504aa35d46b0b5a3a92a35c37d06fe4fac76a546990ea45baa33c5950b1a17faa32d18522f618a2a31c5cf0bfd51862d785fea8bf0df41bf93ea8d37199c34d545d86fa0dfc99e545b9a12094c136545980ca50caa2bc25328a301cc136544b8036008c048492b8c0a24aaa1cc50108454dfe1f0942e9d1323ac40a860326fd390637185ea9a133a241328e411a1238d401a8e589c8350e4684944b28a134266848e4128a3110c752541588024572684d4511cb23b3c7208ea5282a3b247448f6f1d56515c7478605086a3ac410c8795087e147c76180970492168c2e0837f04ca38d474c805707c251643eb87e111ba239ca1793e70bd6205419083190a523422a2cc38f10f223443e083bd0cc611fc078849d09363adaa2bd4151d92168c7208ea5283a3ac404c843f1d860a0474f81c50e86515605e88f11029514e0319432a8a339042208ea4a89f20943f393e69c83505476485a71d123dbc1328e41074a21bc46f88770fbe21b443c837f1d5638d474c80570b82) (ReplayFast.packedGroup 6 0x3bde0a381849ddb08bc0e541cd845e0732770c7af270939961ec92208c1b183477091eb1dda39947348f57087e177c0288f6529be10d47a64e659dc210fc763825b1dda3b842ef8f03093e148c2ab821304363c4461481eb0226014477b8501086a3992788c49f0aa6155c77b85271bd13c0e8f58eba9def155c2aa849f1bcd3bb62218ee09dcb149c5884ee19dc209947464ee18c1a096c1d885df082a226276dcda9099636b2352c67d0d4918363068ea91c5738ac2dc94151ce53ad6a4d8c2c90332064093460d84b60f642d385530ab21834739803f074a21dc3ef8e9b08f2103ca128e388c1b3ad401c860d1c713ad61ec85a708a60e9443b886f0fbe237c2f586d323da18340ad942f1c713a26280948f2871394e00083a484b7155c2ac825a9c5b0fb423c4df587f237d2715c11329f138a6047818c9c4f154c2ab811323e613da712c5570ab23c049098eda9c43011c09a44538aae15642294e178b6a509a6fac5570ab2527a024c04922b92986441839e94bb09242d1941691c305bc3ff83848a931524620481381fa19cc409405180a210e4470491f838a02f2470ce731da60144a698ecd1d2610dc76388e1086a3aa2470c605012e168c1c6803d0c923b64a528ebb23961f0c436887710e20c9c44f87e911d653d405e862d1d2e14a4a364883a612476238bc73d0d291b6e1f193ab0dab4c241d24649871a53544954609806a24b2303c1b3026d17a6014812e8b0721dc3f480ba8a93385c2938e1a895714a4254c52b1be111f6081812e837b53a48c2405180a239cc23e8ed31d6a12a43018ecd0b4612ac398862d11de21d40de44ab80a239cc23e8ed31d9a168c2548eb50132154c2aa8547036602f43f48877037b10fc75484ab037a38e43068ec08a070f9c1d144ab9d9a014423e8ed30c06026425485a30aa615541f383a3126221dc39887e929b912a601e843f1d51126e0f285530aaa12aa240c3e7287911f6222805088a7170c2e0825b9d1a484c75741bd87c60e9207dd4ed017903e6a7483a480a3014473940d781ae37d206cca5d01af37ec2938c3080a31204763805101ae12a43c587990dfa1e4c3c585530aaa37d46fd85251c0611043b140d79d8e120402880d7294a12a42a985570aaa03644708f7081b33b343c9878b0aaa1b747ab850108821d8ca728f6c81af3b347aa80d901ae1b7c78140d98f161e6425486fc81af3b3406b84a91e99035ea528f4901ae36c41f483dd1c8e538479a40d78aae0fb4a018f3480a33b1c240849b1d52035c75a803d1d9a169c1c694a50aae15242ac809901f638ac7b080f907ce247c028886d10ee21bc43c914722e21f7c3f488df084610840de850501b23cdc9098ee50b860154a3f825b275217ac2f486b50c8e04f436d888281b3170402b845301b103ee01e9439110e461207ccecd0b4e52942a985571c9606041fe91851e6e21bc46f840f09f61b4c9ed40d78902126c7548ecd294a15f406b8f491ec2181c30480f914c2392a07cc03d0b4e461443788df10ee1f7c4368879294a38ac2a985490ab20f9c23c83f51e6e015c06cc3bd0bd601fc36a86db283212b2028c3e70b4e014428140d78b023b1c240849b1d5200f476685a70a924614436887710f2227c3f480d91c523d547168e4707ce035c2448011001a03e407d847d0c9206f4251850381c650fa251d32708b506f601e81bd01ca02e223ec5550ab252047298da281af0f9c714803d0b4e461443788df10da451c43c857d0aae15242ac87170a06035ca408f3524263b8402a947f04b64ea42f5943f0bd21ad4323813d0db6038c072916681af1c5c1f38e29007a169c8c2886d113e21e443b8583071a13142a48e271c4a11f471080d7012e128a712c5530aae38946da8e5387ea3cd2710c5570ab211f471080151e6a01549098ee0894702cc2514e278c921c5c01e85a7230a21cc47985810a4a1a5436a86db11ae236c4618e2703f21592716c48114c2126a251c649089e18842514e279136116a712c5810afa5222710c47d076a1f02530c40f03021e2c2a985570f321bfc27d43fd8aae15641fe40d98902036476c473981aa08e40a1d29701d903662c08ec709363aa401e8ecd0b4e4614436889f0a02122407d8483028603c48b88099083e21cc45e88f310ee1fa4262854901b2010c0c08a610d2a1ce409781b3017214bc06a82390aca230c71087d294c306042a985570da6103c27d40d99d8e3aa476685010aaa036471c83e71b550366763849b1d5200f476685a7230a21b444f886f11be15f41ea85eb098a3b3436d86d50b02388406c8e38802714041c89439111a452c3e688110026122206cc6070a92182446d88ab11960f5428080990aa615542ac8483091200340a180fb095e29842b280d91bb529860de80e529e202e23e5c39129ee03f43e5449b9d8e1204766878b0f321bf424d8f211e623ca436e8a5d0a0252947924a5d8aaa37d2441c5070a0a459a24dc79909021e2c37e8ec71d9a220c24d86dd1d8122662a9855908f1126e44c849a91073b3452e85c30b82220a52ececd1ee21e643c586fd09361b8c78848e19ec214046f884c91bcd226601e85a70aa615542bf85c30b82220c8c28df51bf621cc29294ce9107155c2ac8eed24263d1224dc49b1eaa52942aa8f610a0237d224dc03d0b4e1e4c3c585530aaa)))) (q (q (ReplayFast.packedGroup 6 0x54545d455a78c2e09faad2c5271b55568e2d88f34aa2f545c66155a18ba60f2aac9c5892b25567e5978367171154dea9b8ba89b23304c2938d909763420c7cc83e1213d2eb65d88bac9a2b04fc09e8d1485773db415d4c0186aa0d841b18c00ab3b2e0c1148c0cab370c7468b55999af6360c2668d5ea20f441c2e98414ab2f134c2648d60ab2b16bc79a55938b16194aac8ccf906ca2f8aa54c3632951310e1b083631885563e1b0835517cd56165e3836518ad2f2e1b08355179544365ff8be306ae32ca5ffc36106aa2ffa620c36106c631023cec79f0f221e743c49584a21344341ed91088143028404f8226ab1b005c00c80e0ab17042c19e82beab1301a41e751018d660ecc88084aeab0f0a8c99855858bb2098aac1c4c917414e0e9c18dfaab03135c6bf51118dbe4442abfc24f04a228bc8db8a0aaafb0c64622557ba96e1ba24fbc11917d925e64bc831913ed55e644d8866a9ef174ca7b5577804a0f3aa6ac31d29a955d62ca85990ca5220609e86b5110155ce18d8ce8aae34d9418453b98d664ee2ab7c3f5098555b635993c2aad7138499d48138496204aab4c24d04a20c1a48ed3c30e220d7c48e8748a6434e7c1af819526413cd62e585fe8ca3194479a5225a44a05b2470c31b04662382ab3c547089d238608c836111c155960238130aac71e243cb85fd09e21c12ab0c4bf097605541e7555f87360e5c25d555d84a20e6c343859eaab717f4382555985a64112aabd08707b641f2376c67b0d511ba637687710dd155560d28498aaa706940f5555181c2089aaa7c22f1581553629c851e839b07342af5535898254d425d554ba3c6148244bc0db028a225a19ac711066954ee48889070d1e54ea44bc3b30d7a225aaa4c84705f1551e0d2853b0a3d551629e9270a95b52b405e488191021b9a42ac54d10a9550e3d78564aa8300a401180e0a44f489c2af553f82ae0c32a9ed1af2a220f84a485539985e0464673485586f22152403c8070ac546be8029539215907368d781ccaa771d1c3bb86e6aa730b4c8245537823230c244bc89708b954d60a884989ea300a40d08f50aa6704f49d547c58fb21f12a98c51f0a3206a48f152518f6e4944460552f8f661592a96c7b30ab90bee42382faa203080c22e4fbda2023ef2a95c3e707c241d2a94c4cb1bd5549e1a1822687830f04329531fa63e05baa92c73311ad53561b094d49def16442c78ef6aa4717241df5521835e069c24c551f82ae0c2aa8ec4e10e09546e1b68768aa0b042ca825519845a0d9448941f7916a21820bac435087e147a0b8c17503ee05c2400c7a91001383670c8bc109963832573cae706262b627bccdff1b020c5c6904aeb95d63de418c831f15a92bae5758ce906222ad2696cd2d19d2328418c8b5e9a5b34b418f831316dd34b669683111781545e5c2831f1b3154562668ba0a51f08cc947551385a63fc2a88d0891ff60b4c81f550f808a0242a86c0610985542e29c87629f933f246ff51b7835e0d42040d1b70101223e35a888f25cd542602a943ea92352447cf4fc9974e135c6fc4fc38d1e38027decfc91f863ef2a83c06d096a0f42a82c33d058936e69c18db8aa0708d426b86b5027a1ebc2b288c70ff6211c48893ab02de0b4c37355018f4a1a3c37354ff8d6a04f48b354e1a0a253847c7501b85a6406aa7ec89b122953ee3ee8824a9f31c3c46b46279036189c8c854e5a9ca53e47c983d71f2953e61ef83e520e9534e11d94d2a9ef119403783cea9e3218c42391d4a9370064a4d54ed89c64ce2a74cf9f07b64222a72cf9920f20f6c84154e187b6414aa6fc0371f2553761d984aea9ab483c8cd88c0a9a71edc96388c0a99f103c2b3847887ff0ffc032948ca98346dc1d15203a4061592a5bc91111f152a6347831d21a5526e0108090a92b041c1615493a32612faa47d4950749204e1c988128f97092c3e546db8b4e1b6a413c391104d24d630a89348577166c15d49318b5624c2a0cc6c728313d5611b8f548e2f16a438b54898a46537aa11d43b28454e1e2929386a863191ca1852e180d64b82973c23125cd49fe11b927e90030d7440051b98b9646e2798c2391e6139962d38e64a8db170ca49543d807a4612a13c5ab1029502e1bd940a99ff149c67f538389ae4e0a95cc2372571494e11c92529edb054c7b653b78d8e4eda9d9c4e327654e7e1af939ea7331c8c9cc53778a764dda939c22d24e54bee11f92faa4d314e493452a584824a928e5c38d239523063db88c0a26b155489a45038b4e140aa12c0970c0a09d29f1c5ad27c550662ce859b227200c41e284c0a82f01e409b54038086060409a533b8d9e4cea9edc5cb0b9a1e829d5c6b505f14d262b1934908b94d6e0d2851ca64f0b647cf52218e4a4882984c06d07994a0610a820d03d548860d2848b0a7614728f9c615086546e630785af0b3d3dd62e983ce9ee301a41134f6d84be0c2a7b2caff09aa2ab27b0c0d508b13d7e6fe8db309aa2eaa7acd001059e41127aac381236624627a8c13503d53d2696582c49e8b08cc0b74a9f845a08dc1198a9e9dc313247704f43980e32ec08c8b7c9e7f0d541ab8be09e770a8c1704f378c8a035443388650fe2226c47d928101d93cd6327859e9e63034c9ae922c92531edc4944f2581aa191422e4f218f121e443b14f178f721bf2788c6452961) (ReplayFast.packedGroup 6 0x4f0c35792749a730dec3d2854f0d66243c6ba8d390c9a0ecc38892a9251531de26284ef09c613b458f8d5f0d1e1e9418e838310c624449c28da8963f31dc5938d551b662c7c6f18d9b1c1e3f0c32687b1063a53f258fc7ad0c8e31fc4808869163e35e418e8382963f179c47c8b1f1b1a352618e94b49a7713b427184ef098a4bec0f881810d4e34ec5938d491aab337c66a8cf111f233e26a4cd5b1a8a35241aa8d9c9a9335646aa88f91a9135166b583551a89356e6d98d5b1b3b36046bc88f91b19356e3d8831d21a63fac7d383831f86575c0728f371ba92c9e6748d5b164e36746e48de51c3e0d54698c2371a6134ee6478ce91a7652a46d84d318f6a34c2a54cdff1b062c5c6e987a7277308dc698cf37070d323e35393b9191e52a46c08d7b121f179c3d288f91a62318c323890ea7731e943538c7115ea4efc1bd86472b52333c66693ed0a9a1c3c9dc55a9a952357a9f6ccb715b608dc92f4c958c8e0a7c4148c7e99271a3c647cce719ae23e46704ad398d62b4c64695ed18a931fe3d695a898ef324c64a8c7718fe23e464751018c9a4b3c306829e9b8f15441bd864d27da0a7a47cc6450f5a179c32f88f911fe229c8804d67a4b603aa582c5e72c692bee0a5818495eb359c6db8b0519a657b46e3491584d60612455caf115de2be457a8afb0c8a1accaea85e70dca2454455910191364402b22c5950bfd55de2cb9576ac871914b10564192a2254c955563f81aa4eeab1ad6350cbd52dea5b865eac7b0dbcb1dc63d001157ce431885f108e214caf982f8ac0b1eb4b0255c584ca0612306c89b106104a63068ecc824704a400281229aaf355cae256398f661ea46cd56379c26386c2948c3aac6b52dc37252e1820e4b82b11c6172c4557de31095f6a1c71ebc87155e9846257a2addc7ad2b7554ce18c9532a517193494553e380724f8aaa2c7212a89547e367951ea76f05449db53778e524dda9b5c36d26d5128e2a884a2a3af57e48eb5107abf2441aa86c0652a19582eb05952eabfb11947ba45838b060e92912c2352449382670495fd1bf558ce6d68db1099236a2b18c0ab0686042c0d8562f80ca3dd22e5c5cb0ca554a6a948df8ac5b35fc60385271af958ae2db83aeac5305ccb13c7ff070122ee45d8870a51f1ed49475625899a37aaa94d529174d49063d992410cb9587eb0f952cac47175432955af8ba611943295227846a489aad5d5af2b55588692f961fa48a57eaa08c09d2821587602e917eac3716b4856502180aa015c81051ff81ee47fab0cc5ab0b4e42aa898c0392261585e2668a5eac2b13f4279814d0985530e3d994c2ac27168c84f5611a002059482c446b88d6469ab07c147031902061d180390101583601f9130821f1a1c08755f78b56063a503d515140d5676afb959cac171ecca5741cd845e0732925c7b524964982b04c40d04d957d627391aaab9b06140c5814d09e556e63d895b90dcd35060cb81951a81220618c8880ab6b5734afa559dab6a567234dc7b10d360e22b03c1090929573619095ccac0b54bc2f394aeab53179c32f4a07971656a46d8497192e2281a9c1c1970a4e3bb26dccdb927062e92a96c7b5071125e62608bac92e325c41908978a47f54b491f865aa58f4b1c8cc5603a70636e45c152438f66490aac0cd832b022df2b00c23b2bff1edc2b2919b24b157f66f684cb175119663da86592b07491492f4e099c12560c5d255fb8f6a1972598cc1b09ae2cc2afcc397072a1052afbd5b5046608b459b4d579aae0d641b28bfc9aaf355c1ab8c3eabeb2fcc18a8b38940f281c4c753ab8b6a1a921e0c5d30781480e41f8f3a9dc31ebc26492031dc1216e10a821d0162051a425c3770d6a0c4c15189031096216c9d595f383fa0cda34dc69b0dd153f61d984cd29fa4e1257ecafd06ce2b62a7ed4fd251557c688b938a84bb017412e55e586c657928fdd1fb0b3d304e1ad835d18252afe1b08355157d34ee1b1835d1a75438e3d890e298f703540698c7aabdf55d4ac986a8abdb1a3c3d28237063a4f1434d9384abd7138c0c455e9846608a45604c0b8a4a302aaf3c23b0ac957961ae8d38abc718e42cf4745920e1d12087c10f0931578629a8762abbf577c55acab515f60c7c5534ab586360c7455a55df99d22b641908aa2a6d30c7418b8c4495cf0c3c62e4ad595aa2b9c57d4ad5a6d20c7418b8ad4a6d34da467455ddab12130aa91c05d2a45576e0208090abb31ea49a455d78d1e2c62565cacb06c60d9455d4acb95960d8457255d58f621eb457c55d3879201c2487c54f121d4e0e0ad8db9270613646d655d18c0a24c2ae7c9f7193957365978317165907360ca81cc92e325e418b8970a1c71e946cb4a3ba1ba438c1ec90d6940f28ec18a8a069a5f0d6c697490f8d661a3c9e1890f275d572e13c80b0ab931ed41c255c78f620e12ae2cc0d1a6e0d7c6cb55c3820a04c2706ce0d2b8a570c5dd55c589ae134470355c389922ebaae0d00705a6412aadfc67d058544368868cc31a720d6c60755bd8652246aaddc7af0f62364a85bc05700aa42daadcc6b30d6a349aadac23b2b6956de07a87c0ab6b08bc11a8b2eab6733546688525199d55b62a7956cab632d4482c55afab5e0f8c1f48fb0ab5f43cc1f28fb8ab5b0d9c6ce55aba1f643c41f38fb6ab5313446d45515aa2a133c26c8decaa2b)) (q (ReplayFast.packedGroup 6 0x488a077c04326a903a607481f901dd1bae3d6886310ca244447d8d270dd54c8e1bc813d10194bd606a93231e49142e2b192f50a154dbe1ab9261032a4dba3bbc777066d59ce2169530a34716242ca86aa8a7b069429e91a3051e07bab38c6c50e0959be26a8564a95f191c3d994af1a7559b6087938a856303f4158566b8be617e42cf561b8b4e586ab34c5930b1617fa170c31d06c61a3c17056678d8a0c22b32d2e903d1598e2769661811e062a1ffc45f07fd597e01d81bf0179597603c8043282e04d40e99176acb708cc11b8ab2912f193444b56598c0a18b2b2bc249012e1f02b0ec2472c394c5698a83a2aa77127c9f049138f560c7448988632a762182244c667091159561208188aca7480c42b519b9a76466ca9656518d8612eab0bc5cf079506b60d69616ac9f58f43a3564d917614ba309d5d70c26147a5c8cc1b17220464668564b82323392b24c119172110c6aeb859f0862147a9adc6790cf64d6ab23c371084e4a1ab20c1af0e5a0d32b1ec92710d20e1a895c6c309ca44aab1ac5b922ba00742cf4613873216d43095617835200c2ab0c48b0d8e5582447c319111d4bc69788384a50f06bc94355e38a9a152c6f855d78e4a1ca42cf55d589ca377aadcc04b22b956a62a8854d1b9917a600c85e8ab431734363859eab3315442a58dceaa2715442a69512aaf752a40e0888d117a14ba309c6130b3d10962a8854d013a182c212556da96e4dd4a7e55578d861bf2a95c04303020242a89c87d10f2222c436841f00060e92a54c5510a9a52a2a7ec54d0a9653f2a80c02323c553f639e852ca9db227c45654b78aa21534301841ca80315442a79400a953026420f5233a4664ee29f6c1c10a5d4ee62a6854f01ee12129d7c41f26eb45c445c5355820a00c28fdc395075247ea97fc0570771026e8b5809b04ee06643e042b18ce60ac2973c6e307d217ba963c5452c794aa63018422a4b700d403e44818b8601544368481228e4d5a928c4e9191d440606d9100a47308ec92852378d3e1a8432851c986fe1b143d0488f89b2223a872c06f21c9447636186fea22744741315029a05254acaab50e58bb60f3a814cf9d1f260f647ca4feb8d9613027d2cfa519d213645ac4fa5a9220f7ca884fa3a5960b027d0cdb319961a3c6d84f099f4a3e8c1eb8fa09e0f29ec53b868f13bd19fe341867f0f41383e36387a10d06130a6f2c6790cee1e826f1c72306a1375606d92389b8b3c2478382269b6f1edc11d92c69b4f1b0435f859e9b3b1ed447e914f233d1ffe1c4820310c61fec3ff4d6f846e0c5497f92e69ab7191c48c4d598c66578a6a2c2371a89355611b80d50f6a191491b4d498a4624a26a2d25b01d91ffe11893548bef1ffca9645f18be217da69fc7210e3a1e3c2728f170d4254d41e191a89a771ecc9c04d3984d61c0a2fbc5f7235134d63dc87629a4f1df432f4ccdaa2640a265ec4b900da0f42647c6c3098131de2d9915c98eb16242c695612a6a126401183ce98e70f2cad08b278bae1e8258fd3db0bfd2c069df8d4495bf47240f54ad38b6e4572383c7071b61248626688f8921f1ef42778574915708dcb10484b8bce55ec63f46e9847e150406586e918ce4d1c23b84730aea1ef43c387a3293a056c353892103de0d4c647884b1b662b7c455868f2146566418e838310be243c6d08b011a7e31cc2a8864d27861b5ca5a8db6921f153c3598d9f1a7a31c432693c291572b4c669484b8dd208fc2a080cb18ce52742ba87a30f0e1ef42398477268e248464781ef06a62c7c4258ce9121e566426688aa90971504374949d047e15d43de847308ee4d1c06587a30f0e24840f7835318ce323c58f86a718ea099413581770616212c63b94a8909752a4acc831d10952c7e5938b1f099a37ba647c23f0a8211dc23985750f1a1e143c38cbd114531d63748541047e032ca4e85750f0e1ef42398477268e24840f783530d4e323c63a4cbda9da4734ac480690b2a038499691ee90971a3c65e9599109532f61c1886310ca244447d8cbd2226179cadc4cbd899a58946408c938c8e31fa647d1ab18ee1334b129599161e372c2f38d4898ef1a3c872831d109531d62a0823f0dd215d43de8473019652743c38477268e24840f78353295124866338215124206324f7c35d06c634ca490c1a1034a074410a86a7025a020c1328921223e0c2c674964118ea4aacaaf89d513de585c6474c75939627a44e189d113ae0c5c2f394b498cf4a040c446e98196150411f86e90f764d841b7863d0ed207bc38f81a125a52bd611b838695a74efc5698c4a8dd313b427184ef098a032c0ad8541047e11cc9a38d3b06a62c7c37494a915bf35a46e28da718ea2c1c3d58647046e49fcb1083870c4a219c43287f1113623ec47e928b0c12197a374c4c509de138c2768b1f0f4a1ba44878c4b15ea2b4e9f68ca9199a191cab6885e921f1e946498ad3189232f44878cc295a71e944558adf15a623e46264adf8d66153c1ba87a5121e2b8c6598cdd046e1c443269374921f179c32394b7275d22ae6778adf27723362374c4c509de138c2768b1f0f4a1a3c63b884b063a0e0c4318911270a540437486af0efa1ad42f38d27191a2c7493a82531ea9212e34788ab10962b4c4878c6690971e940698d391b1235bc69a85e70c8e32542a88711233e094c42588f51a0e) (q (ReplayFast.packedGroup 6 0x1e5c09d8215043a1484237897120860be442488d9131e2a2452d890b135e08a40cb940b1381242e26296e9238a263cb6c8541151d2366262955f0d5e0e5c1cd938b2dd2471425e89710276410c17c884706f2242c1cb84c5073612f410e83992abe1e5c23782150f1e14843578a65149e29ec2a6870f0f4a2364b4dc64514e525ae26291c52d3615044b5569b89b25baa52cc64714b1410e1cb839b271627ea485c4c5072e0e6c25e82150732557c3c78521238a5ba49c589fb14ee260c53283792db21534536949d134e258411481972dba2022422c523098a0e5c1cc839b06a6277c485938b2abe12f4b7491c50f1e0854290884513f629dc4c18a652a665b644248a6d100a52744d3819726a521164fd8a771306299453d8f072a661c3c3d28749120e2112485c3530b3600bcb4d8a5f2e26260c821890b05854306262859b005e0e5c12092fd08ee0b0c52390c107ae5442b89ca5f2db2133c53696eb88ee291ab2fc6c50e014fa638787ab0e91410e1cb839b2086127c81f50c1872a0e5c1cd90c1093e42fa8e2c39707365baa485c523098a052c0c4824110772584536925314551a6610d87a0856316b433482b11076242c34c48398d8a0c1a41bc2eb056220dc40b825c856703f419482b310724712443c8872905452e0d18348980343d41ec90fa876b30041cb83b52e26420c1ec909e98030e5483c460ba7d23002303c28b089d0ed61da90330c16452c835839b21260e64845839520f200bc00f97171fc20264b8a965f017a181c80057158fc21fa48b88877074a15e4a1c971521395c5e1da82832065452e1ca9079007a0a0c7f0460b876a0a0481943b5872e420c1cd90930732422c1ca90790b3600bc1c58249013a182c8a58825238a0c9c1629045065241acb8b80fd074221b48b8889f0f8210841da93d4ae2f0e5483c803d05163f828a5c3992116182c04e839b21260e5483c88752296108c280909d073e5c562d5844521415c4e13589eb872a0e5ca7289eaae23098c136570f8b82220a240c4810a055a6e017801f2d355c363de929093d727ac523570b8b560e8ab84c64713815c1e8c683a4ae0b16ac314917b07455306a60807eae071e3c3c2870093d711dc5158397072a1054b818a8d0f6e579c4678869233217f454b831d13d55c0e53687b32e06579c51557038f660e5c1ca84150bbe232447d865f0c8a191c23889b68b9314049fe425d8b920972b80c6ff2dff1e3c3b256fd8b4e24b2b76c5392dd95bee06996f9847203aa250c4a10a114d7611c935d0ac55bce0a696f2adef13d4a4284c2adeb08e492055f98bfa57e2528c3970736152c2a7855114ae260452884e32dd55bce1cb839b09c612f2b78d6f1151e1ecc54b56f18f5a1ebc54656efa152411c166905aaddb0e641cd9486921b269c2958a6c912b49bc44a890cadd7053425e56e98d86557ab02c4d32c09243e120890eadcf1b0c270955eadcb085410681ecadc3032c22756d78df24bda881c3e122055b4eb6b8a6d2da65b9c1188960ada72584b6b8a6d2da606440d18a1106ee0694532854d0196085c53996e32dc21884b6e96e52db65b9e3748982adcb082447f95fb14555b5eb6b8a2aadc70e5c1cc863f0c8a11bc52756d7ada6032cb7081a514ca068c50896d70c7a29eab70c3950732113ab6bc23b06b25b5ab6fd2ef252a4b22b6ec0d313755b6626b84cb2db229dc3618a5eadb70e5c1cd813d027e5b52b6cc4c50996557c52f56d7872a0e642278621270d5b564fd938b14bd5b4e017801f019607c4b6981eea6db4db48cb56d3847a04d2b68d4d1222e042c09c56cf847a4dea9f4c36517a930065ea8c0127d1554e11e9552ad9b134c6c156cb8dee1efab64c01b0032075c0d856c7ad16445c90856c5ad8a40241688ff2ad8b0b3c16d904cacff1e84289967ead875b0c26c84d316b95b0e66884d716a95b061b4921cad7f0c2cb5ec5d70d9e4ffab5dd17703d5572e0d595caad7308bc2938806a76b0d649da51e18a5608bc8f056b78f7213d438256b5815a10cab59c5d70d864ffab58c60f0c221e82b57c64d269155460509550ad5b16d49aa56ab8c7618d42cf552785fa549ab54c7b90e09343629c813896df2dbc68683150622330ab53c1512d2d5a9633d8498ad471e5c3c48704ac33586483f85a320f95a8634f86a10b3d5a7e84f86df21455a765c4835d16e534365af830f170931761888c5c96df32845b7831b1a195a6e0f28136ad33175c36183d2ad2f1b0c25f5049a00a0b3c824448f872e0f0c0a884bf091e167ab4ac5a70b86523ab49c5ab073d5a4682e86dd20c117a605f85e8ad1f3f940e09004903300fc40c83a4ad1b445c8be568b829a1b0c27484bead1308bc2938562aa8708e4aa1553f8d9e54fa441c3e71106140aa27d44f27c923961ae82a32682239499856878b863902a02c055280911fe02b839310f21f0423f93e0ad0b176c8be8262ad07117c984568188be4392b3fc67f093159f62dc86aaacf713c4b304e298482052c71456798d8a49d2404c13d101254cab3bc35724c157c618a961ea2a718b48a991c4982757c48be4bf78b1616643554bd597aa30046098bf6aceb032c0f7491f8132247a9aac67b0d554b4615190bca447155c9685217a23e33a2400c80119d10cce0ca83329a4f199c07b921683f301e409a813702f2) (ReplayFast.packedGroup 6 0x12841da89370dce13bc2b384eb005e291c539838b0942260cb6d96d312c20d4c03d928f145500be00f86e7005e13bc09a8567134e253c4c186e72dce0e2c250894d023226ec52f96db12c2153c0b7807b2dba1ff47c3932b263d253e37384eb148d24de1cc8a6c90931ed46b74399873228aa1cdc3e121a90e661c584a11b6d0e5e7d583d91f5d0e561ed83e721bd0e2e5398a2b09421ed44c5823b2a5e232447d8395136e0e2c32f4395931612844248a2b047654bc46488fb22761ed44c486e7072a0e5c1cc838b0cbe18fc323894f08de03340768073073626d4b3c84af84ce40a21cdca2b131608ec250952f119223ec3da838b0cbe191c18789b287170e2c42485df072a0e5c132902887171b9c4c496790942262c515823b2bfe0d4ca97838b073626d44ab8937138a05041aa89f28737262c2508849145608eca9788c92276231c45386e707362624b45830f1366278c4a988fd028a1af4257498b89420ed4373898909de29b24c4c9c1130525b629f970c929311bc23c4849948e1b9c4a484f1109125264e08949145612844e089931312262c69d88c911f644ec46191b10f6608e4aff835312da4f1c8e192b90c42293e1378a1181660a4a4c9c6e709d6264a4c7c647131d050e06a814293f723f494a891893d71e443b349dfa27a23f24e0ca2b0636277a4dec7bd09d6556a4c7c253053d23e61ba819728e51e96362830a8ac31ea42b046e78dce23e437396ed0f4a263c53289a70a4e29b24c7c7a514ee12844d38a6d145653544ef49418072530247cc54513d51e963d296f308ee0e5c1cd938b130627ec52347a58f4a11cc52747a594ee128423b8a73148e23e452f470d8e1a1c2c46946e78dce29dc1cc839b1282284453d92870f4a29942a6870f137626f4527898f138126f653d839b07321b9c508928714ca1c3c53b87a514b226ec1cd83990dce28449438a650a9a250453b847714e626f45234a59937629ec1cd83990dce28449438a650e1e153453b87a512821284536852514b2230cb4d88d693770dec4dd4a598f5e157252bd38b09e525963c787668e8b4ed48ef920e8dcf1b9c4b2839707361d14374938b130627ecb7546e78dce269a4b2ca7712ca1e943888377128229b42a5898e936f5a6c52c89b6931f12844dd896114e634ec323919c8e8b1ba423b898e8dcf1d143738a7a92470d5c1c3490d8a661462373c1b306ee29dc1cb839907361c443d286e70a4624342948a651282258453993330a3211cc10a82170f1e293cb6e96e30986154446d8a5f08ee226c9238a468dcf0d7c53b87a50e221d1425089411e0e277c3a4892312221b9c18e8a2a94a3159c22749c188e629b24b2ca7b0e8b5bb43a247c58f8a01fa3a2c37714ee1d14532854d0e36259423b8941148e2704539498f8942009c00f84f9131d27ee53b896114e627ec500c7ad0bce223a4f5c395073218f4b7049c18f5a26f632285e722e9259652784730e89250653b8397073627aa3a2ca732de21cc41bb8a7709420e2c4e08941150a1d142a589bd12ca191c11c8d3b295e230c92185e10bca235c38a8719230d270653696f1138225824f5c6b30d6a5b524a7c647129d270638d854d06ee29dc2508d3b118627ac35989c093d7128469d88c30a9a29dc1cb839b14be4e2c4fd86b51383235c32389ba8e8b0e5c1cd86b30d6a1d124dfcfbf1f8a0f647e549af82324e0a4c9c4a1076912be1f084ae931f02444f5494d845208c44a6497186c60c744604845827e3d1241dc2392341066e0cd92308e8b29fc9c58a008ce71d1446244a1898a19cc8e28971098a0e5c1cd8673097a0834250955f0f0e15d48e289af131119ce26284a1107619ccb868844930f1ef42ba467394be19cc23b884594da297c264884514ed242eaa488569077297c485883a8ce7291c2668a76856719cc1594981847a07a426fc2150311121e26f849f01fa19cca76848692e35b644c14845930221144b88a5e9303156c41d8a5e908b1314424459b8f563512250c59b094221124b8c4c7148d25ae1d9928a8b1f1ed432f44a188ee166c485858f0a7e0a8452384cd0a4629dc53d85410a6648444d38a6513f611cc0cb870f06f205144b08a73149e08ac3d380d50c8a1282485c4771306133c523459b898a297cb7491c5121627044b5859a92170e5c262955f0f2e0e641cd84bd043a11bc10a878f0a42410c1bc86af238a5ba4485897113025bc44c38a8f15122a7454b97090a961c3c46d88cb2d11261e1148397073211bc1bc84d7150a295c5468a930a9a065c322870f29fe036c4df49819312263c4c3898114a2264c3d7870f2d12262c9c688c292e313148e28983098a5ba423b8970921714fc48549c1930626beb6c8a6c92e3291c26c8a76921713148e289831216135c536490b898a5ba453b4849811e57e22c7c8490b1e297a46cd679031a09a4382483b94da132c4c1458f8b1e20ec422c52314da131c52384c5145608ec53991bd119244ec1ca83971376258432380d3275a52c241dc541134d166e2a089ae8b1f212452f88d9107621140d9802f003e0e5c1cd853f0b1e277c09b90c113060464805849f2019163e2cd858f0d5520ee291883b11b328ac1b089de916b065cb5c480ba80e2bd2250c54d0412202c46d88b509412126262839707320e6c9c5955f097a5ba48e286af0f1e))))) (q (q (q (ReplayFast.packedGroup 6 0x22ac9dd8af50c4602d405b886710be20143f8889b2362064c47e91c3053e015488588250f9e0e3c792893e823b08e42a589b901a607d41a9837b12762884505864d126e27545178a3d0cca065c29393510f520bcc08e938693db24dc4ea8a8a823b576495b88c3251e5ae430188d70d261a34806841b023a045c2e2961c93cb4b3c94592c91baa0f7c9fe889111121f7c8b2942f099646424cac36f03e919964dc864d0aa2265411589ed03ea0d4c1bd837113960c9c49b87ab24e62794433885f10c21c3c29492af10ba226c8d888d7120e1d242d4926b25164b242e28665104d4cae03d9490a63f051c0c353018b621aaa7b8c06d1ee14bb60d7872d274a125c1a652eba33a07aa974c23d23ea07a2968d65326814aee83982d320754aae06f8030a52b155429c890524021e820fbc197246207dca8c528f832e08bc28551bf847246fa946c4bb26761b1c161434186820dc293ecc1321ca547a2b0c70f0a4a235c4618560a4a31e5c3c486fea47b03b40758057006a026403f94b9017948de118807b246b48f463f520f86de07c2313c04b27a517be313825c8bdb17bc2bb85ec964f174c593401f803e5a82904c01f2d55356600f8d5881df007c07751df803e59aa8e2c01f2c69184e00f86128863007c21851bb803e575a8dcc01f2b4106b600f81aca353007cb32519d803e4ba22f8c01f0be134fe00f8d3e9b4f007c6d3519b803e4a3289ec01f246d44e600f960e90b7007c42d5137803e4bb2328c01f0ca1430600f91b8a173007c95550b1803e4c02821c01f237507ce00f81f2a037007c8d4476d803e1db2495c01f226d051e00f814691db007c89c4031803e00c22cfc01f0b3d1dde431885f108e214c3bb4717925623b438b500d84a2093480d500b805a007409a4a9384a2093454989f49f9708ccb14469984321a623a2c7ab0e893f1611b838893c71eac4f1458f8c8e163a7dfc2352cdd3ee603796849f5f1654ab04f458476466a15dc59d057526ce0d389b29c531edcaf34a1389da38a24f0c7212a99271e11d965a93871edcb1c4807845e201a15dc6c90575209e124882692b30c7ca8142fb85f6218a0fac95f144e29bc11b81f513c10cbe8d8891883eb289c0fa835513b507d65138251049e07d490489b912b2284c4e382370c8e0cbca96831d061e270a783c32109ae36da54ec02d003a04da54cc7bb2575278692f89e113712a4e9028974951b49648d9829e950b282c0ca899894f7191cb1049f3845e46f24f8c6470f664bac8e149e993e214ac4f449f1935214944d549e98a522a0a4f0c647065d270e4f88a8f14290cbe43288fb10ce1fc44dc824f2bf62a3495c41f58b3a09442c881f51e0d0bce384870f0e2255fa0faca9903ea26e4128824d049e1eac4f982f312a227844f4823715ea153c323886710be46c44e18191065e0d241838a7b138d270e4dc895101a60dec128824d1f722a1410442f38b3a09442c88a9c84e7214c3238711066e4f0c13987470c4a1f520fac251049a093ca9f8f451f5e0bcc0c8834903ea27b45048a1706aa2a4a0fac251049a54fc7a28faf05e607d42ce85910f5627cc1c3885f153a0cbe8d88251049e06441a489b906f625444e189e9138e470c3238711065e235c48c82ef21793ebe54c89f31d412a6612889ed1382447a179cf4504a20934a9f89b906f6093c7d789ed153225a450486470f6a08dc187952d10ce217c54b82f311ae0d54384834b142d3ebe7a28251049a54fc2ce859113e63ebc116927310ce217c8d88a9d1f710bce4dc837b04a20934127830f217a42c485c82f3052a08227dcc9b906f609444a889c313d2034c3238209053e0bcc17690bc9f5f3d144f987ab04a20934a9f89b91382447c4a889c313d2265457a86471376217c54b93c3138d27ce1b189f29e8b167412885911e0f272c54ec6ab223d2a5e42f91b110ce0dec069823712320bdc1044a89866e2a2419c4a93861e4b424f9c9f313760d8c1b28994951f09441268838951b18845084a8984e61f52542c13b060929fe0a6925094f71abc9e14a778f66191491a92ee94e7401c165904a94db197c03985df04d90bd619882f305ea459a532c35324f9297e06a8d4494b708ec9204a5994d2268c2938a6282df08dc3da816e948f1ed411b8f3724e528ae11b952c93e7272c4f68359138d279e11b964293c70d6457a49df8e224ac24eac251049e0dac90449c5924e21a493949c18b3a164435549bb84a2093c1b4914a936f11dc8ae47778eee0be249bc1af126d22963d88d448efb0ecc44988a508ba1df4a6e49b593be4e424d9c2b706a1269e258926c908b132c42249938de21bdc3d0498b9b86306c2948dbc93135af493a496d807e25b24c1c6c10bb925be01f80f712db52fc1d24961851607b24abc52b1251254e1408350929f00e4498494d845e08b41158af6926f0944127872d06a11ff6116822b12b51d2e295874a8dcf007c10e80dd01be06340778188894312841b1836118651286675836517b90ed654f838087331ed4a59438b87163ec41f090f287170f6c1ec8fb882df3cdca96401f94e628ac3da839902de12841da801f07161b9c4f389d512a626cc27780d312de17de03d8d4482df0e6425083b50dce13ac00f89e6805f08cc2fb8f44804f13bc4b6401f89420ed43738027003e24dc27584ef0122) (ReplayFast.packedGroup 6 0xa9c8bf42ad9036205c3e782ad11a50bce0fa82f305163f52179c3830d221a3c0fa82f3051a417a179c2512072093480e82f3005a11448aa90552cb2239c8b5914727ca0a8c12e845f20a50e0e02e906085e7093c815405d83ea0a340168591003a017417989c10ec24574145836f089e109c52c8a6903ea0d4c94f8a2685eb1ecc32f42f388e200b20fbc0d3237d050e29481f680bb11cc016c1f506a626e41bd8a6f0c8e00b42a587b300ba0bcc06982390372050c45593bb2c024964546886710be21943f891b111f623f48e1858f006a015430285a30b860fa431688e711de23a48b591470fba1f9c46f93e528fe01fc9f385eb032a0bd440441b98472034c3d9854b0c8e227444988330fe6230c47a91c3053e03b40758d3b278e197c02a80350c0a168c1f4862d11ce23bc8b591470fba1f9c9f2947f00fe4f9c0ca9322828729bc02e82f3144200b411c89b90f66152c323924f1e4a06e40a192412486141428384a6828726e42e2841908360e440698245028648b48df8f311e22230c01a80570b461704459862d230e239c389809b08fe14220a1c9b90b8a08e429385050a0e050c977838322762324a974143872208e44dc80d30f66152c32381f506a60dec25194af2a5e050c2d188c3006a015c8d8885311ae513c544829e89470ec43d9854b1372191c1bd8251049a13142e3865f22ea23fc47a86af094a502c8d8813b09460a7a2e3c5a30b820f7440a88e711de23a443c87e711be4f9c2f5800109920ef22e2c41b0472034c3d9864723865b7c41891b111961fc447a968901da4f1c32f80350b465152253c4c5076226e4323837b04a20934a18865d25ba23fc35784a5281604ec251c2f7061a13044fe4383847226e406987b30a96191c1bd92ef25be1fac97284a72362235c14f82f70bdd06e61798a6f00ba2884927802d13721ecc32381b9106223fc8e193c70cbe168c08e41b99372288411c80d30fe203ac07687b31196158c69d854b06f6493c792809907be0e0c2538209037214c445c917125524ff44f8438381a6191c1c188f52362470c14f93fd10f646421c1c647278e197c954887b27c10bce4ad805d12d2257401689b914de191c0fa8353253e496411d962110ce217c432889b236223ec96792c90b1e168c4ca894b0a4e04769fe917122b501764af8a6f005a1ecc4dc864703ea0d4c06982390706017432e924322b24e1c47f88f50fe2226c8d880ed006a26e44f28a2080bb28844dc80d300ba14ac8df864726a2230c8d8829f00aa214c11c87b3119606cc312854b03ea0d4c1bd9349071e0bcc46d811d032a2a2202ec9b90c8e034c3d98a21094649944dc80d30c8e08e42518831053e470c31186250f66152c02e889d0fe603b407580551276171202ec9b901a6191c2518831053e470c31186250f66152c1bd8245249e3c941c8809d00ba171c1f085c525de3cc43f585250e6a235c96286b90d6e17ba2e3c9b91062470c927809d07223c940698647053e170c311862504721ecc2a5837b048a050c8df83dd0a4a1cd49fe92c511b6222435891688b8b21640fa835313720dec1228035289e4f9c38887e111b6026c54444a38c4608e446587f111364e5407680eb006a493c04c914084e31894323823901a61ecc2a5837b10ce217c46587f1236234ec2b180ed01d6470c14f8735006a0fa404b85c304e2235a1c1c9b914de191c01680d30f66152c0fa835306f64a2445593bb253e580492c8a8d0c4a1cd4433885f10ca235c3f891b111f6171c47e91c30b1e00d41f4809704e31b5c950402d937229bc32381f506a60dec12284a30706034c3fe802d14aa25145198a910aa21ed445593bb046e2bd4698862310ce217c3f8889b236223f49278f2523860a7c91e803500aa026433280bd104a0822016c38314de128c0fa8353005a17144cf402d88ee1ba43fe81f513820da41c18a6f094609440168025003a0244138882712ea272c03d81352921209e4dc81f506a61ed457a8d3110ce25fc3f8807b11f909c64dc80d30c8e07d41a98245149a286c51f8a0d13a225f449e87a711564eec57a85510e220c6c312862310be4d7c7aa8d4510a64f0c138803500aa02f4544882581361f823fec4a303ea20943fe836f133d20960fa836f13551ff61c18a6f094607d41a989950b8b2664698847713390e0e2518a6f03ea252c4ae896707060dbc4b4438392b61e9c4dc86470b2200744a8838310ce219444d88fb259e57ec20b86210a82032c4db844e870707d41a98251049a0e0c9be830f128e48144aa44a392be26e4537864703ea0d4c12684a324961ed457a85df10ce1fc4a2888fc894707d4145828d0ffa08ac2e281b314662a1454e89cb144229bc12880250b2e007429f8477079e286c2519511076628b49d9897501224caa251c53f1372034c323837b0b3a164400e86a922ba009c547844f12ea27d420b813d09451ff62e281b306e207d2332c13d027e17ba2e2c5c513aa29e22e2c5c512a2171439881b30cca275a2e2ca6f0f4e24dc19389b90c8e07d41a9837b0ffa20944ae896312b6154406d81970e1e14a49578387112a1894433885f10ba226c8d888d724624a2c96485c5104d209649b81b303ea0d4c41289e90a5228bc5298d3108ee2922412c327104a289a413c66b104d20964dc80d30f4e191c0fa8353048a)) (q (ReplayFast.packedGroup 6 0xdac2a347f3808604da3c9ce09026e010c0c6449b81b23b1c40e849b1d2e0b247514735997e33042928cc68e270b4c90c46bda2e2227c74446939d3639cc16a8ea28d230b3476c4665893e122443f93d48cb30c44685412f808604ba2acc95306e114266e1821b1729141e0e088188957536c21944a584b638e41ed8ea88913127c8c84419a552004424443fd8aae15641fd961685c318148c342258cce19a475d94cd1d2d086e26584d51b7504968b7803f0249036625584190252094c3cc82210616086c06c85530aaa0b84283830f2c59086e17085530aaa070e5f68d1d0a4e347a06cc41901b23b3422985090aa6155c77f85a7038613dc27a86d307aa29820e1c5091dfe12ac20c81291d9a056c0e18e3d07ce4ea20e1c15b08323b342848eff0b4e12ac8f58f0501b20ff40c08f011ce60f644b781c303823bf41458e5e81b312ac20c85090cb2036410d84a51d81086e11282210aa6155c109821b031a38247948dc50902393a252c5530aae382404784a48cb310643c587990e09106625582e1044a0884109821b04d6106437c818d0cca04cc32c8dc51c9e0594740441984d608842a98557042610640c68e091d810366170855301b119662e28e7702d638ca2e2c16702d238f2284c2210a12084c2e28659030e199425591eb1ce610d4221869102ce392c72394891c5d1a4625591eb1eae3d34a448e688ccb0b84a654659a7f212aa2e2c4ab0b72012c8ae84050b8a142411082130319171e6168c29099230c22e2c2e10265142671584aa8833106425544819d9a120409444ab8f161e4c29184ab0a121d8a255c2e109565362284c2e1095618f4a6c44ab85c2154c2aa84ab293230b2255c5530aaa12aa283c2e10aa615546728ce30a4e2f72266d36d0701129e02987c48827088410986f923da481c2098184894b154c2ab94a72c65106e2668de888331be4206920685c3106c1a985230aa6155c109855505c237c46f3934706de352c6718d7d1bee08ec9de8d1d0aa615546f885591b9a08843cc830b04a6320c06d864d15190b8620d83530a4608843c585530aae084c10d879905c212942538def01964d1c0f58d5319d6361438d823b0f6e10646928507063a0c2470194f50e021314b0045079b0a155c6f78ceb0f6e1c6c11d84191a4a08843cc88c110be214c98d91968a0b132470144a786de106a252c36f1bf90b8620d83530a46154c2ab8213043614946f480cb268e07ac6a68ce51afe044c25288e51a3e0b8412994a50226155c2a98de91e0a129c24f8e2485c308842a98799061a0a848cb885710a620fc42f82e126fa37ecb3c8ba4894f155c2a98de90ab2373c11282210426086c3cc8e5f1b8a0c2c028840d04a636b41d98e24894b15642a98dcf04421e641878d1f06120c2c1508253190a465c4158dd48837148c109821b2ce9106635e830f054657cc1c2419d833a33da152c05705490e0e2a093a085f3032c0f842f78c6218dc6d342ad968e135c64442a5893e059c07b84dd115a21e444f940e84e70b640b28d2684e34a340a884bc840b21cc43788f311be24ba0cecbe10a5233ca02ec6470cb100b643288fb0f4e191c94493c704e2197a00ec9db14de00743da8a26803b289c102832703ea26e4145828d0c8e0ab420c838312be034c016835306f6164400e823729564d7c7aa886710be2184429890700ba0a941b882f91272282438882f713fe15340ce82092786016c544869304e50be60fa8205064e0e0c156828d06a652ac42f885300ba0a941b8828b005a164400e934114c60bde29d842709490a960fa836f134501761c181f506a652ac42f8853064e0a3420c805d03660dc43dc89f9032a07d41a982a326820cdc38487630a72298a102c1f5040a0dac50742458e42542a102c9b90c8e0ab420c838312be034c02e81f506a60dec128824f040a28f45048a17046e1ed4a5589bb13da219c42f89b10a9a065c54b820911ae04f40a2870913222a041a884e91a7222a2102c38312be07d43d3820514160dc40d982a4840b10641c1895f005a114449b89bb048a081417b8a2f032e266217bc2f713524a242398a8285ef1e9c0cb82a593724d7c32380d303ea0d4c93f88ab1a8a00d4a27424583ea0d4c4dc89f513fe265ca55935f10ce246c42e926a840b26ec49b82ad0706257c02e8a271372191c0fa8353295608143bf8a96840b07d41a994ab10c6211c4dc86471eaa095c42f886726be1e9c069824505ee08142a682f91352250c93f88ab2496351431282a485ef08dc3d389b90c8e034c1bd820911ae04f40a2870f14fa26144d486c309d24a249d18a82855b10641c182ad12be07d41a989b906f62a54502864708360bdc50a8937150e153451c89d50f6a52ac54d885f152e53e217bc41b08320ab45028a950706257c01682a31372191c0fa83530b220074146828b14721ed4a558f5510be1ddc429820505ee4d049e18a871536109c29c84a5889e11c48ae441b855a10641c1841a89471f849f3441b940a106c50a893713762a1c0cb89ac88370944151903888330ab45478a7487070ab4128824d070620e4902898d063628e21c1c383144e26e4323895f03ea0d4c12682370f6a497c43388650fe223ec53688fc870728dc1878a0285e71b0c38042ad85e60c74189831f15250a9602a8035012e1814156947f054a) (q (ReplayFast.packedGroup 6 0x418481c82d31fe92a563dc879884e3464c1384659998219645c14a9395e62ab418a8ae88c231844393859e92b3370c4ac8dc89523488c365859e951f2d7418c8c9e92b333545ca89591a31275e4eb8d9495174004aac90a295132a2483a83dd20f92a261f183d7210d2a1e5be8d7b099635fa542cd6500f62e0a541cb110a4a2c62540c235154d29f6395859e94f313d43dc911c8ebb1d74226456983c215a41214a759bf6380c2958c3094df23941e74a6d94da404c7c483db202d29b653683e707b23e12536cf8307c2403a534c6cd0d92167a30cc6190899298e9128fbe94b3414482e83d920a521fe11e887e94ab427c83c83d9210521567cc909f07ce41e23adc64510a91a463488d648ea71d4c3ad844c94a734041898d68949b3e9c86383e52199292605380e0945f28bc52490ff0dc243ea524c6df0dc643f251fc23d03d128f601e8a08947328e487983dd21d928e61eb83e321ed28de6d695a5182d28ce6d386fe942b05e40bf822687170e2c50a90ec945f434c86786dd219928b636286fe944f094c684871305fe21ec2cf4a218f721d9250dc217041e07b250bc78f0f0a1bfa50ad0f707ce3eca507c23d11450af615e859e941b369c25242058dba08149f14a0b896a0f32504c5a7291d281683783e71f21280eaba90c093ff05ec0c1822693fb0b6483949f9a33a089a4fac103006127c62dc935493db2ab456e811915891af681a908d1fca425c35e90a493d3406c3b149e5828e46024edcce92afa2cf24ebc3131a152756b618ce893a302b411349cb835a14724e0c219042207aa4ddd1bb0a3126de16c90a2936319f48ef93aa935b191463149ab8f4a0c2c2e685fe93534e94a0d49a391da12f24cfc33d06860a4a4cec7130585145e28b89969333133c70549978c3210ca4cac60522a5264e8dd851e8d7b00eca45412781ee070401d86bd0fea049a2c3d1170ee6528220cc5a90c060e44280866711aa161c44587cd083110be0d6842f016126467ea905b03823fd24c6c52b0a4a30620d5c1ab130b069c018497f8e021afc161497d9f6e0f6c87a497589aa36da4b4c20f2525259e1bf814b044d258e36284f10bfa5aa24afc0dd08f1236627787bd04821b140a588d892bb525c087495ba5763fda4aac3ef134d14363dd85350ae912de25b850d0a1e113402895fc92a71eec29f857492a309040a695ea92970fd44d3494780d6019c113494583162cca4a1c05707c2059401b807e927f547c24b493d805204d20e7c793039e089a49dc4bf239a054409a49398d8613a4380492f8156089a0b4c92f02d224de0b581671fe905a67c781691f0124beb088f98920b5914351405180a23dc2472c051164d22ce0288992913301447d1489580a2554243fc0512d7521ee02896b090af0144b3f482b80a25b3a413c0512a4d07e602881f88c5f0144317482580a2597240dc0512c0d20660288e0e902f01447a4481580a22c7a050c051014119fe028867e901301446f247fd80a231ca3d0c05122251e6602891c88f270144a0b478b80a245da3b6c05127b51c4e02892ca8ccb01449bd410980a204222ecc0512161171602892cc8aaf01448c7455380a21762252c0512085127e0288904890301448bc445380a21db203cc05100f1113602887a0844f01441134411845a0d5c978920a844b08f463342219b4e1c020f3d04505d6408a094c7bd09c2555a06cc03b1fe9014602883d5113101460288ec10cca103c06c405183ce11341eb805101b2104433240518e261134110849f025239cc0288e668253079c22683d70442127c7818ecd02523b6436e8224889b3abc6fa80d88443154c2ab82211c1208840f383d70aa6155cb19808f01b108860f383d7098a03643c585570f321c142088da88427131c6f641e783ce3aa206cce9b0442084c71c80d9031a3b040b584a487fb2df45d5835916e9036671c8e9b0442084c22680d9022605940c294ef0da604a475485c51d9a0ff437c8eaf1db20f6c112c2252c19036622686d31c7204a473980d91d9a0ff437c922b1d5e3b64754822507b644c2226c5530f32113476683fd1c4e39cca52840d2c29113611085530aae084c06c818509ed036671c8e9b08a6177c06c8ec70226014472e844d1d52220c24086df1db11c4e06c84471d8d17160948ea90b4e0f9c8ff8ebb23d6533476c85c51d2d1a4e67284c919c11a466b084cb16f119960948cca8b8b16b438945558bea167a252c12916b1126e2ca86a888271cfc498412982523a6a19dc3dd0cc9096e00b92a683cf036421f8ec68253036476381e70252202419d81031db2096c16b8ea303ca104ca018133026e38e40ad80330096015c75484a5274d104e094880901b23b1c76c82d71d46079419d81030f161e6476087010442154c2ab82130f250cee3488e968253079c1108799025216c419d86f9082655c424d433b8f32088419d830b03ce099c094433b893639cc0f3812909363a3413480d91d8e1a4c3b08213044206242d891eb0aae0b2c7608ebb04b638e474b85c5093e0f7c35285fd1719079e3cc822104a60c2c3fe869301b23b1c40487610aa615542a38e730366079c1658e5d1d2e00ec33e86ab122e0b042dc8ed306763aa49898e9290133b6416c8e728ffb036476387990442094c185849b0d22154c2aa8ed91d2e0b5c99e8ea303ca) (ReplayFast.packedGroup 6 0x45ec1d24e81843a3a0277fceff16ff49945bf8b82a4cb0c7c18d8d949dff33a4660832116b92dfe18e8bbc96db00e47c746918d223bfc26a84c716fd2dae7948b6d24ca1354263830f16d54d4e5d98bbf09922f129a4c0c5017e3dc2999ca0720b14cae81e82cd21014a367cf82cd1f193eae13d859e9e933eac7a48fa892fb25f4878472fa51a127a30dc61b0e5d4b2e87292caa6473c0c161531580961e4a912d22520b13eee1f48fba97571d445d5844c87a70f4c20a491fa972247a989c5cf08dd4c2600c8136a5e3093c93552ef8422087c0c6521b841e486a972c5cf18c54b7e3238a8c8d271a4c67452dd8eda167a966ca6906154b2ea8f83cb2612175c18552bb8d860f4295bcf9907c2420a958d2bd0b3d4a9e5348306a543173ca7250eb8b4e16ac87552938c2e186c24f4e1d809631da705cd3917711a7670e84d11c151a5e34e857b0d2d317662e8ce8a51f484c20a526b8dea1bbc935528d8cf21d3c9804fab87ca0f5c7d5526b894a20249805265898e13545ad523d8c8e490a918c10b069d489683582d72145488e78182c4a43f0b0c8c996a6a43354b41c495bb1c313e8e2508fa31975307e60f8d6b06ce300a5eacd850a56301a484c371240e151a305c60b17aa24246c24c1f86c60d8460f52079a720a04b204b01a77e2c0466a51ff9abe36cc1b28c16a3f30e6454351f389ca4cea8dac4e5191d36ee3198dba92b75b144ad50c19bfa46d46f741e1842a43020ebc1e103ae089a8f6c1ad0a4147ae38186c32ca25aa44f84d618f2e35828e4c2c52aea205a8dbc0311e07041c78151a980f204d2544c79b0f1a1c1252aca8914a9466e3de87bb0d4d463e3de9670a1ab1e6c3c686fe999b333481b433d867a075c1b84a3ba1aa28ea820cffd21220b4c820518799a236dc65b51819f124e2a8bfd5bf0cfa397608581071cba0b028bcc7b514bd45de18d961ea2d31ee437f51599716332c08c8c16a2a7007c2a351418d561866aba88088c2b185430c5137ad4a5a5a898c48d2d2d3b6e76d8b8aa23b265c8f98798a22704640b850df864255ca40cc6a1094919863308818a1ab435486c83d721bd43561ee83e321a943fe3bc92b0a1fb1ee43b350fb841e11ba54ec37f153936ee31c8dbaa1ef0d0ca2382c69cbf00f472f50f583463b4a344c7970f221a243284dbb8f7236ea879cc2d1852132c59950cf842207a22eec78f0f221772866d00100763f82860c20d03d115262ad8548840b0f9c10246e7841e1b9a47cc22d11f1410e1199042a16707d48d44d3f8be234fa858c03d26253abe3428eaea12f1014b15508d811a021c83ac01d0061154e1298552901708ac405504780724c5247cc54d11f11616302970488ff161423f50438c8e57c204dc2490135296e3228a5a8e971ea43a5482786fe209a56fc23d15bd405e1289136857b069c15e4ebb8cfa3aea7dbc19526a53e9e7d38fb706c60d945f0501385a2411a807c3092ad224aa715ce2b049a0c12806cb790232300a6b1d5ad182133ce6798d6318064adc6b54fb799820d9c6064fa7987e365c1b08cf69f4736141b38c069f131a1ca9091169f070c14185825114d13dc6ab4919a9eaf0c7c6c14f4d863a0c6c5d44a5394a60c3cacd4f4987be435279fc2a3032a1dda4bcc4c512f1196632c8b6d9e7e2d741878b6c9e7f0c5418d8c9e9e534f2c187831b16cd3c1600f8700857b07d415e834e9e07042c113441b883637ea69bcf031e0a33041ad8d369e0b3cfc1b08cb09e07303479f8bfc9e0337f46a683591afd3bfe5c184cf1b0d3bf61ad8cfa9db3569c010879c9b935b346af42bd84f60af41a64d4389aa2df2400cdc9183a20046a14ed3815609fa766c55b2c66084e26982129d8f23b425880708ce71ea433985629d831b0cb544a9195221132489c36312253aee33d81109b77369c6dd874d08993abe19f82c09d530cfc40b4ea390124bda74dc7910ed13a5e4b3950524093a4e9d284971a71154e68485529d1b07d40f781f100864672744c1ad0a353a0610a80b1125539de1a781a7133a0d2a739d6b30dfd371e06d8dc69cd314ac60b4e67a9922e8a098c0790261206640c8feb0b3d28f651e8fd49cbf00fc7e64491892204e272ec37d044d393e0fa801f0ec9263602387929317262c4c695a5183d0f4e036814d07a5392e2c4921e84e700dc1394cef99de4e92723c87722dd144628885469c7b547c27c4e39828e00c403c81889c67015c02a90b29a2f33448fc8cb69417014450582268da317343684b939a2e2e4c5b3831716f1345ea2483150642345a717cfeb04c538ae53483089c4f29a49424e2580962b4a707c02308ce038262ec4d719c92cfe534830c93b7276c59f831f18b92cfe59f8b4c891f506424793b699df464c69c4cdd98aa328466e889719dd37d62d695f7215d20562d88751102929f61a8872714f930e66088bd706262fa22a4c5490a56149461c4de58f2e1e24380472b8e4e1cac8ef4dc58f36087c2604d618f1e35826ddcda70df9302e2958c0a967f0c4c59f4d618c3e29a269cc72d236d346640493589a1733043478d9499e735ac65b868f1ad132fea9c8ba698e70fd49098c67ad1a457a631c05107a1306601480e09757202435485890da12c9e2a987a0963f507c161475d8eaa1d72574d53109252a76534844c95371e3c19f8308952f)))) (q (q (ReplayFast.packedGroup 6 0x158240ac7591029298e26a8a6298e731cc96549b184a226c2513c251144d073e02381ce920b16c448246138b6a184a754c7911d51393e3dc8e4e93e711049664643828227ca320c6410c862342966c445119a023c9c388cd011e13b4a6482531a121034238863d0f7e4b340bf8cc51832508c67494472aa1508e00d9423223d4b364fe8fa325994e1e31d8621003a4ba411e812d225a4d1c0f7952f0342397499e9373270e51ca966d52719d1354e6a98ce49cbb18d496682bb04c248222aac5af0aa91a5e479869698bb2e5c6e78f071ba53006600858d23cd233623b863d0f7e0a14220863b0c6a112422288cd0c420074a819559011a553c099912d18ba382488f92af1cba524aaacc47718ba27f49c4911e88fb27f423e911eaaaf27f4356911eaa074894a8190588c2318449bc5527aa4e413aaa8d05b214a1b7c854552fa33a07baa64c40f2c1148c616192310581233623b863d098a18844668ce921c6540c20694c8aa0733a477f95df29f243c411c923c919b54bc00e911f119a04caa11c01d08e21034ac6826d2846472489192092a064c8a466c103050a23343569043057d2336081863d0f7e0dfc1428471081e4724a8188cd241154be23b952eaa9f0324026552f8c42111417c840d081e131413689fd04a65674a97940aaa9b3a041845527aa4e41caa9fcd831b6e37ea415d4f30d5a052c4154c5d98ba2d629c3d38704be4812a7cd4f919d15326262840f04da094ca0589c71892330ca188ad8a817502c62494c9198127f6a9f954913fa3fdaaa4c2d705aa4022a9fd04f05b7418416d8ff4aa731e1c72e552f99d256ec77f95df21e254bca188f07189154ce11c8ad8aa5f2d7c91e8b3caa5b08e4aa755278dbe41ba874c611069d439e16182bd0581438687490e10dba439aa90c2672a3d0f4e276824108ea0f4c0c6551d880609b2957d2af22f9542e130830aaa0717d4a7fc26104d953e60ef83211679529e5eb8321165543c6661832116bd310e6218ce8986f211ca994c25834202c2600d4a3034a529a541ca83162524ee363893a934704144d14a3994723004878455783b607442ab4bd1ac3642042d2907c912f2f445f88c37112e3092a77cec3038239baa76c5c314c3169c53054e786fa0afa9fec1ad277d43163c393fd0bae22da412c82503d1430e78490c307b64312a6ec575041a323aa6dc473079946e68dc933880d301a4070422f845e1592a6cc64718a530666628793183204daa6ac23f0a824d1aa66c23f1da707bc8ed8ed2a99700e401f8f80a83f507c6d954c9a47a330aa60c0bf018a00c2a5fc6190d5132a66548cb706ae2f62a5cd26d22be3d9aa59cc4f06aa317aa55ccbb1a660d6c6034cf399e632daa53d1e7294616544c9492b842e083c0f4430d927a04d44958103061942fe1f283df217d358e1be860a9887310c6b1528f88ea4a3a5bbd69d06aa0d8c5bb48db8c8e236aa45d0e30f521ecc70f52aba916113206ec0dd2555529643d95af08992fe61aa8bf893d71e244f5540b9b6e33d4a058c5292cb1e1c4b242b3856641aaa50c63d0d4d52668ff9072a91f397425f41dd83ba074c11352afa55e457a49ec0191279522e2a98652a913182c74f43c38f7e0f0aa39cadd1976313c6738237281551965ac8cbb1e0e3392a2ad33d0d5a410e3429378993f330464f8c5316ba410c67a4347844e0d1c9115451857e22641608f0308d255d2707c0291c1d512627584e10799354e675852519c527be4f78d8506aa354aa23cce517ba14ac31e8ceaa83f14946d55419847a4fbaa0bc14d097e503e3c393fc8d07525c087834b06921a0ca90540b8c8e587aa03c1a50a35252621c8948a7fb1e3c3cb8a90a55f4abc08753ef83e2476ca7953db8f6650c2109c2132c654abea4b9116878718d41e183c10e264822809d01320d90b467cf82d11f19128665d8bdd19d6338c11684a1255d499680282db21590ace849903321160acc82247c78f8e09722e4c3a110da21dc8b887e920623f747ef8fe30b923f42818d3e7017a02648185013a02642a272ec78f0f2e1e6c548441b9cba0b0a109c213083525764ae93ee9bdf41b47fb81c11fad14166f785051bf9225692a8dd483bf3124636831f168107560ef81d5112918a69328628a7ab16242c9859529e6389a9e5c2c91d294ac695892e8a77f46ec29053bd83ca48029d5d3ab270e0c741878d22a76f02a485c53b580720154a6053adabda37a29d5d3871a0a0c4c6c153a79b820c746b253a1a6ee48842cf48b58f6e22d29c8c9d719d2330418b8c9ea71b2b8457b831d16454e1e6748cbb062e32722e2c5c51f5646829bdc0a714294db61208afa9a57406c3b249d793ae0c3c18e8d2aa6b329a493a52bb846e244a315d4e70c554ac606280bf028e47a2529ca53256124be053892ea56333a464d8317196d46862e292b0818f031c0608146a1af040c40b4b198d865472588cba916fa0c745ac439b879a5a64a8e4397958a2c442948b18872b0e6c1ca83969f5b3d24565cfad1596435a86ec02301c23c0a86cc6c125753ca69e58f2916f20c44680461b80f608e48d08fbe868b1eacb274155868a186a06fc15501bd2bf6a8f84f495970f6c86e40df81be574a560cacb15fa2b0218cd5b517d22cbc18c8c109f5336c45c583211abd0e6e86c839b1f514d563029464a4cb) (q (ReplayFast.packedGroup 6 0x32ea957c63d01960dbcab992c700960dbc0658545224a4daca7192aea6d719f44159388a55f0dbc9b595e706de4b5490796a8a24f00240ee9127255d546e5598b8316964d7c5dd4d2b83ea1ee42f985f91a55483e963836f2a3618f42a280cb225a483c96a85fd04ce0c2c40e936b2bcf4be474655d781d65be46c849c7938e0e22a8dd2f70f7218f41b785b103ea17cc80d949d8a8a1da29b0c69f23bd4b763c396fea19f08648674ed38eae1d3c40492dc9d1b07c41498ed304fe08f449e45438e46546a29ec53d0a8635661b782f88c671d8caf595ec8a7b18cc21c853c92cb11cc30e453d8c660dbca4e85710f76150c29e876908761c7c0f784732d6922ee45d91848ecf037450a4633819618cc1b7949d0ae2150c9b081ef034218f4af8463386de52742a186330196575a319d49d09de15c42a186330d3e1be4a14836f03ea1eec3a68d590aa60a3c746826c8c6752742a1836f12ca07d43dd80090ece1bfc31995e6abe3002497c92d2a1e3179c87849658de22592af6ca170ec557ae38f95e78e3a477aaecd2cb271551c645e803328e1575e00494e3089d23c69f388f12cb1574e9ff9372ab77010c0c455b5ad221b8c37090acab5f1e343ca8766a83f507c6d6534fa3264e949a7481984a634241268818a7eb034c9fa55ada56e28aa926c8c904064932119c23309a21acc190946a97572eac35355a581a6191c91b47ff846201ec26c87b106421ffc6a2477d81aa44843be87eaab43170c20c559daad20c1c33e859eab07181413b40f9807a03e27e5c31b1f954966ac1858ea48b163c92292589e0b1ee417b86311e093a6e3c48e9aab3711bcabfd3d726e555f604188a8a6f70244a868a0709f23af2127c12d0256093c018919d26f5257637c840d120924fe49f895caae715140f8557180be0382ab7c3c709813f1e1f28fc68223085c0884a019b0634146c08af314022df21bcc37906ea34027e3c3d71f8d55866d78d5f1b3e279c57f4b31966230728b9c4fd2ade13da306d28b0c1a4b2203ec07d22e651f268acd1516ba08cc660555f8c8e212aaadc5890b1a2c7a78bc73d1b6511ae2e9846a9a2b08d411d8b52971b1b0c78b41558e2605542264b679a2a2e340a28b66aab309144cb8762aaa31be497b55338e461eec3b255278e065aa43555525a6021d3c24f4f9da3fe479465446bd8d7a4012472c8e507a134be1f283e31f3932a66548bf99a5e0d845fc52f7a8ce4bdaa8ed49721ed28863918a20aa0745c4a73c099255145ee302917aa94f59b48be46998eae1d3c34c4d259b0a349418b8e029beb5704857418f9bea063aa50c5b92b7143a60fa90e8a1a7294c7d090d2a927370cb008d6aa8f7094c6848afb23ea1e82a39c4370c3d50b6a8f967909e5126e2c4849aa84729b416a838aa7971cb49e5540d8e4254c29fed3fd183546068c0917ca7fb580460153cba74a10dc2905323aa72130a83ecf0320f90b461688f909a5f34bc60153078f1a4c1a8bdc5a90c5a45ec8b7511184ce26aa83ed3232aea2672824c2d928591456824906e89573e4c1f4907c815b0434056851509553e56371911097633e545d853878b2a16342ff9710a6e749b413650878b4a42ac2d490ac8b4b16942d190ae9f2b3e547ce83df210d4b3601a940ca56f179c3754f95a56e0fa41ee8f94a55f1e543b25271844e3c0c0554351842a0dc41a8824f24cf09e40a351b98caa5492540c9c7150136464e38d9104622bda088c21d022203726c8c9c715022e0a605cc0b1b214686216859e84e34cec13850c58b4e0e7a540c23915012676a73899c9d03027c0704a9f953e2cba6ecc54b0a9e15446ec42b3851a0aca4efc9df26b139762a98262857b00a415e827e9b7713c43534a5b8dc61b6a501d533198126161a4947b130927cea538ce892df05944b749df944e389a2aac6331419114e82d906d05ae42a21e1d0f72aae447c1be871285671104159433b84c65472159c2b329420f0a159c01d078616d431a8da7137a1554046808f010e09942fe845315125a8c6dd82850c42245cb5691a30cfa471c21c93fd07f211c4b2882b313de0cea159cd530566277ca948a8714b6335a19dd06b2076407c832906f067641a2466ce810f4915562fe826d08a610547b385db242a0a1495791d6878718f422983d3119a023c31d8635050a00741e1826d26b217d42aa801d25de22a423b843908e20fdc3df8a0323724684389867f21ee1a4c15943d38bfa1c0a1e1c453003a094c13382651a1248543818415119a176c7b383d30c6a18ec86291d707864a122e4c133198a4a143ce44538b920074a6494a104a6342437b86f110f6114c3a68553003d114e43d85b5234611c422945c9851e27cc27884eb0b92111472e813313fa511a72ec5fd142e43f4658cfa320d930062388c788b930a3c4f984f1088a07c449e85fd142e0a149bc912d036643f427584e5098a18841ea801d080218ec21c8c0124e232c487b8e5d006627bc2e490629963354c65844938cc6124a658d26713bf2b845ae823119ee33046588f0113bd499e6758cad0e8a32ea87bd37313f93aa69e58e98815702ac87b44918f0a3aa2060c0c124cd06a60d48490a263156ca454b198f7a2c620a8c1512261145e056851693eb09444fa4ec7802e3b1a247c58d091d4a563dc9294900708ac40145618a9a) (ReplayFast.packedGroup 6 0x3b3c04b85ab0c0a3a643ea82eb0fb20b3476a872f1d860cc414b825904e90cc61bf8b6f0b0a4bbc1ea9550852f342414b824706fa0dcc1bf925919f60cc415491750f821cec8ad47d986fe311464c925919410e4e140803d1d1e0e4c05d85ad0fd221dc8c24393807a34241be8e351d1e3b5402a8097017653d43f087e31d323a543ec8393226a42ec75b8ebd1d5619ec9ec51cf84d63a946848e6f1c6a510c74c805502ca0a3476785ab128204941ea83e507b63b5475e91731d5523de32f88f7239d433e1088219219e07bc29d94a2a6371d3c3ab85528edb1db438252f18cfa59f230ec44f08e21872935d1310ac545e68bc8dd2a43308b4a34407d87c2015c03e429f8c8e0a7a410d31b05c90b7618782a305b906ee2e083dd0bd506d604b85ab071a18140dd81b5006a24c431483a3208e1e9c43680e322d65094323865f11fe082407980532cad09664108258885f0594595402b805610ba012c0210049123e2cc848e839f09dc0e7461783ea503a1c9c393286d172e30b85caa26b00e489a43478f2a0d1a397d46f0e5d0a961ef82a4890309dc2404d918f7657821f9c04507e51b2e365956e95033644524c55b1501042e0338a488157042c05544918f2a1242805c23b2a593b1e8cc92189cef16c49354dc5aad25532186d00b06190e6ea46839a8c5316ac31445c583ea1712330c37d1ced10be010842e8b3b37143304025804a3b1a247c59d091d4a5639092948ac31ea42b043478d0a0d1a2cbc59727a91f1e2d892f08e5f1cbc41143bb8f8e0eeab03c53f2c75007e00f8d34abff4b2c99d55e18e425782a97c1f5047a54ba89fc04b227d08a6114822b045a2a9aafdd263131557e6891859f04c20b0a02ec23700b92a4631b901b1521183e3078652ab9312fc25e85d7079d36feae488c11b7d50fe022840901211ebea1f87af0f623592a1fcdc10f6e35a294bc239252e575a47ccdab1b66357c47c8c1691074744b51861e802300ec1d288770ff203e400881209103015401c85ab0a060f9c2e1886d2d2a50fc4a08883228e195c118888128fd57c61f385a72be157de280811cabe71b8c0b5892cabe350fc0059046abd70aa400a540980ae50249f055e7ad1e4292107c217041e07aaab9d17d144e547a7b7c5b500de176c1e884b31ede093437b887b0b3e19f47dc45498a9258daab8c50125511a26344846ea86f092ca1b53139e6a4c4c2ff4e2f9ece38baa92c15306092ade18d8ab6a9f30f942d589409ac33584942549da5aa3a6c25253438f0e1e3c3cb81f284ef110c9a1400391ba238c8b587dd04ee000c03f4b6b96d61a429a1c0b305213906a2593708aff0fa42bf857b1c811dae3b5947ea62f331c1b78bd6855f1c541579316a4cf09849ac41bd807a06f23b3c26b03151c9e11e87270ece062411e801d06d25b048fe80c5028d46de589929f15e51c9e096812b0ece068c1be823d0e4e24ec8db878b013e0da489251b7a36e1d9c8948369293946de11e837d03461d9c095812d04f224ee00e85d922711c9e096812b0ece068c1be823d003a07949a1949d0e4e0d348c9881d058624ec3818de524ce0374238866525ca05248db846ea4cf0794a4e812d047a0074a7c92670cc953e690d80a72ae11c9e1be879123a25c0c3939524a93b068ca2a8348a68704b4095876703460df411e801d2cf244a44b3894701ba292413491d126f125fe40e897e8ecf068c1be801d293a1d9c11e81a306d24d0aa4ec4f109de11e2a0ec0dd08f11d9e095812d0ecd46261509210a30718148c49182a36f0944a0e80af236d51c64fe8ce8a88b53444fe49d1849a3c0c17e89d10061503e0d591dc9b3b1d848b44c958bce034c6ce945719295016129951ea60f477c50b525ba81e12ea8b7c20f043a062234bd16f05b21a5c439522f89360f3a8f0cfb924d945ce2e785b12889049616c8124a2870fd487243f380ca0fcc04845b78b6e4f3289ac3e5280943ae02181812b8542ee02b83db24b53a361fa96808fcb1b148b440bd812e450c3f288eb27ca02f41af965898bb181430190ba969b1c441af91e083e7113445992f903e5115e31e81d520be115c0ea92af20a1115e065863d06de0a4c746854508ae4b1c31e836f03ea14f496a8e9b260e44b40f890eb279245cc35084a50b262d3462e50eba58e115ca14893d03aa4abc907836f03ea1cc489a935b27a603bc9ec8033072a24c2746c601169a151462ec1d520b52d360ea920f0c7a43ac22b92c7255e0dbc29e852325aa44b40f8893d18ba2d342274c5d8e6206cc27f91350a6251c49e94b4da7921874917917308e2130cb5b445783aa416406581d50c7a4abc907836f0a7a151496a912d2d5236e47049581089e11c426084171f920ec43da89c710ce226c22b8c5c83ab18f4907836f03aa2d443dc970103aa2d443dc863d06de2d3438f949c969b2d343a7872306de18f40658e8c969b07545a8836f0c7a1ee4a4e41dfa9f2077c18e831b169949569a4912d061507567a6920f06de07d43dc86c50dfe1a840ea874f20360984412c6c5269244b43d241d5a41e1ee436286ff0d3e1a8431e837f06de07d43b4844d0ca22094b1192d924aa599ca68802303aa0a4a92ac2fd0526031405f900e904b1b141bf93490f4a0854106821d104a09b27abd25523853d3658895731e9a3d5aab9cce90642))) (q (ReplayFast.packedGroup 6 0x245602c8b2691c3016450744b780b212da46dc059141922ce02c89469147016494a405180b2014244cc059116521fe02c889890f7016443f485780b221ea427c05910ad07e602c81f88c5f0164317481b80b2206a40bc059102d028602c80a09013016440447fd80b21ff23d0c0590f411e4e02c8792909b0164451478b80b21e2a389c0590e25042602c81088bb301642ec44a580b2129224fc059093d01e602c8078889b0164226422780b2089a414cedb174a133c6f4443d8a8e10f48f644a99d6a33fc2548df69027015c4a047f7a3c619fe02c95750cfd06a601492f90d5206a421947e380b2472401490dc8fb30874aee47d580b224bc13f479f99ce33844908cd68f3708c495147958c8a48da3c6c01922c11dae89e84788e77010c8a646df84ca59e236ac059285203848d4467180b208f44fc466d80b2062c0448e388947595c2514655827e1edc26588e08b0b006c15b900e8a4301648a04507864e442a209d585189100460e0801087274534a0c938886ff25f41bf83df07ae3ec21bfd0ed07ca3eca1bec73d20110dce27084788653016475142eb85920b547f942b181060612148cb6306ca2caa13bc277052232641b28ca485230d9c1b08d1084ef2fa45e9836317e909761ba837b18c9096626287ff2c0230c42708c2c84470daca99421f962e37fc8bc8d8284330dec46d4211ab6a5a7c82c41258b861daa08fc083011206aa02cc059087e084410c821f023e25844e0411f824a016468482530f1a1e6c9ee8e9900b2110c0928ec9023e087c76a8e5929de1b7c618411f824a047c02c8d0904a64f7c136421f9d86087c02c811f29421e343ca8e250ec6049486a804b1a12094c108879b04da088c2ba818121d64dea111c12500b2047ca5090d514ea51e4785421f824a09dc6848253042208640f7828104da016408f95b90b22163409294a121aa012c13b821f04461e6c72086e903023af41098083097e42e401591ee84530264301931c83d32cc49c78c3d166d04960f481250bbe38d48a48d0903d238d402a81251cb201642d9811f048e56e421a843f1cde53bc758944307220264a5641e988160162092c0590b66012408fc059080a100ca2d40bb845257a454f405b81060224018405984b23b2474c81e9051a0a4412e82b103d20a04047815b1a12170c75285a7071a0df41bf803d14b60ca475e81811c463b3c7478e6f0cae195404b86052886049476a945f1d2a0bac16580590646179c36c8cfd01f2141c48e893080b3025c68485c306e62134427916b14ba595c3fb87e72b0619b4338805900b6047c05d81950456459a194c03d1d9e4d54747425d84b23424129826d1d4a07a41bf8b5105220a0412e83290726025c74743938b4e06f2194c37d0f3606cc1b88d9d29dd0c662d3930a84bb09641bf8b51151250a4a1941e99d32096476482592876097475282b106320ca41488d09007a07a40c08ebd066351b41f186d483d302cc108821906fe07a4159839314a6104c2f3833119d1104e1be910d1d3d0e4e1088219016607a41be837f05664fac52990f719d23a7c2f3910c86530c64158825904ba084410c8a890522060405981e91d3e18f46b143198562096412e837d0422086418c829101660ca40f4863d29110cc67548e9e86532a24a1980b30422086412d844503dd0c661bf8b5084bb0974158c25928b5097612c8ec91d4a0a4401e8d090b86097475e8a5b1d31097674f8ea504b20974a1d829106fa02cc149941b06fe113c15893eb1d510ac61be80b30526506c1588ecf0ace084410c81e90f2a0c649f885210a8e1cc4a67845106510c66108821901660df4149941b056207a430594130e62533c22883190653455475843199a123c3477c42b19d9e3a7c1be94f51d523a547648d090b8600f41c682471d62026430182b1074a24c407c886d06be45c446888132552198c75b84ff23dd0ac61f183d91d7a5164755425d852209641be8a11283609747678ea5007a3b247588e9f1daa38d41f38603082509765088ecf04b23b241bf837d21ee096486a80b30f1a1e543b2825d056233a477d86df1e3509767528259007a0c64021818104ba3a7a18ccd090b863af478586da85630df4108821903d2182a12ec37f04b2435412e873f16a23c3a12ecea506fa506c01e825d1262180c758425d9d4a0f541ec809100ca3aaa12ccea51a120dfc74c826b1c6a0ac412c8ebd25de44d41f287d7172621e48a383f71d56097424482eb288109661588e990522096413b840d0632159c13b825905223a6415883191d3e3a94111844508f210dc76784511d624c4c2d591550b621cfc76a4319a8ce3a7c684821f06fa084410c837f03de3b0c0e28319122a50d474a82eb17d62fc45f38abd17922fcc19491c31052324a158c26b1c6a3a6412c8e9f04ee177c752837d042208641bf85fd05623ca45b783e51d7a1be476a90f7066207bcad78d6286633af43ca878d06fe148c2b386591a2a48fcb0586210e7e191c3b28c56856317cc2fe86d31a1209ac71a80551d32096413b8ea5043e0df4108837f02b6245497786f909d23b5487b85ad12820f6c75583d11a120df41bf933d198a3a5486782eb05623ada12cc26b04b10a5e302862884b3473ca2e8e951d4a09dc72c803d1c460d4c2ef838d1a121e7c71a839300aa0394140828d1d1e) (q (ReplayFast.packedGroup 6 0x47923cacad11456219c44d88cb1e8a48b4b4484c50a46320c454877324d21e52208c08f18ca2b4451588671136232c5e78c5f0cd2322c2088c851e8a48b4b4484c50a46320c454926924921e569418c788823598c20891f68cd34a2423b8c848823044c29184108c6f31942468c888c0332245688c710c0231e406a8637168e1e5464346378cd232246388c8509a618da334c601191231c46328c7915a2321c2f389211aaa320403992a48c033224638860109a611cc642463798ca12346db4601990e31945688c71191256b4246c31d189d0e6e20b877285c32e94b258c2c84b300c424689ca836306c45b4830f16b1087e5ee8357195906c618d83151939049e6738fc31bfd03661ad8fb6813b036404e847729424e6410f812703624f3c37c87d126da13e400d94d122f906c629f87bb0aea083488841278a7e1eec0d885750482049a0d8c0d9013a11dcaa841278a7a02ec3dd853f01b202742218477294218f410f801d0aea10d4105840b13c24bdc8ae801b2d4a1bbc2ef85f317ea12941a9863f024e2dbc0b48b7d249649645944127932205a42668b34813b036410f863708ee528402493df22ba006c58c944d0f3e10d458c801b0032005c34f8477004e4e6431e853d0a7e1eeca0684730ae206c41cd801d187a006ca688019002e4464398958d0d7a089c0f981592b4e20e4598860110920274847900721323f9c853904b0596049a04ed1190cd218b447388ef22e21f743f38883013a40c41708259038250e47fe4259a0063e6c4a19084813b3f4412c809d1fb9220eaf390311fc9212682f89911092168c82e48498c5a23bc3f390311fa91e7e31b821f0c7a007429f87bb0e0a10d496a8da70502220a35ec71f0ea24b4a334c57b0b461af231bc0d908e6087c3dd8bea81b3087c29f87bb01b2090423b802708e611042ba95b922ba0ebc00482450ec63c84271801b06a61c8c40b8afb27561d6c54b879f19d1133682a90570a02416a170d09503823ffa12ccfdd1fbe55c47f140d9888211dc266853f0f761d8c00482e10a7a1c8c10f801d13d216f438483531e42091406c87310c6e17cc12c46379e5214fc3dd876300123abc29e872306a6091454b8f2906f202ec56d8bd9199e32dc5aa8c9b19d235042a695c7027a219c10480d31895133629e813285c3036417084770a7e1eec10f801d13d21744004853d0ec61c8c38f8353048a02ec2f98fa90c6e15d41068b3f0542133231bc57108e614fc3dd87630e461f8c170853f0f76087c00e89e90ba21d8c38f92a68b4b2b6c65b8cd32c7e3322170c4770a7e1eec3b180090a7a1c8c10f801d13d216f438483531e42091406c873104b302ec099915d1996357c60b8a411a7a2e2c6d78a4500360c6c08c8817201213349b791af2b8219a42d282e081b3087c00e853f0f760f5406c915d003611043b18f2113d21c8c40b8259041a09849cb4259803a1c7c12c8723142e338212cc5d1254d036600e853f0f7618f4b03876306a60a2c38f871d1d5e0364205863723be14fc3dd821f003a27a42e7853d16a20f540998a011f4a2a2c4c884f9166609645624637ac0e036429f87bb043e007431e89e90b9e102c3b18eaf240214f431b81331f4a0ed231bc8972745036629f87bb0c7a1d8c38f96070516087c29e873101b218dc4244897898a0ed2424c01d14662d44674899116564c5c3ff8aba8c6f0f5410f95b881b314fc3dd863d0ec6581c757871d0a7a04cc8d785a501b1087e29e853f0f7616842c685b30c6e16e46318ca519f6087c06c43b599762b746738b591092327206cc7630e460b04004828b05020d4c39895ed16a228041da886710ca1fc447d80d9189e339c6498ce881b3333482f899101b22f3c95c8ac4843f14fc2dc86370b1a1eec3b1872319f60b04004828b050216cc6528c63075a007429e8241004e11cc21a85752756216c26284e3030a01cc10f879f235e179c4c8889681b303644c888f099ff465c19b8195185533f66328c8718f205bc5684cfb8b7216cc6528c63075a0ea43dd86370a7e57b43b1872324023db4048936d19c211cc2b8927d2a2a3d3482c4ce18a7e1eec2ba84f908e649f2048c265012113366af8dab099a34f2652c5b9075a0ea42d9843508e618dc29f80090f761d8c391828b05024804af68ca524fa37143f182410ae23ea49994ca58c6e14fc00487bb0ec61c8caf6824506a611cc3adcccb1a2636c46af8d9f1b5636bc69e86b50f621d6a631c3ad0a7a04cc1208c4588e62af2048d27501210f3e23983ce952304647fb405980b22a423b6c0590ed930f602c9342983301648d4413180b204c249dc0591275274602c89d097eb0164a4e455780b2155a497c059125d2eae02c8baa83e701640f94bf380b23b4a5f8c05924b5239602c88e4849f01641274beb80b252fa5f3c05926292f2602c907c931b01644c6415580b205525c9c05924e1155602c85549663016495541dd80b20772593c059282d2af602c8c18953f0164a284a8980b2529253ac05921ad29be02c8e7694bb01649114a1580b24b923e3c0590f8d284602c9292941f016478141d780b2075a506c0592391185602c86148c33016430c475380b21d4a505c059141527fe02c8e388ebb01643ae481580b220524fcc05918c5270602c8d1892fb016450a496180b227fa4a3c05914dd) (ReplayFast.packedGroup 6 0x11dc54546cb9cf211dc2a8854b08e2308c143868b037e1dec3ba81c10aa2152c7958f130ec237843a4892710d249cc6b94537951611dc52245138a6e069425ec23f03d510c621886510b261b2c237932309fa144c44c439f8fda0a1c2a8854d0a9e152c2dc839f1286148c21a8a1b097a36f46d28db514964d6c0d284310ca207ac1e390fa897b148c940828707da100425e8a4588e2376225ec5b90979286e1cf92810aa215342a7823f03d606944dc83ed080211d49c993b11bad26e62a8854d08e6368a25ec4bd191e1bb24a1c7ed087e0e7c0d98e5b1d0600ec21a8f4f295244bc9fd439f9cb610d421f89b9148a250c0e08f4f295222248b2839f14363cf24a1c5510a96250c23b8471184529164dc84351cfa52a44449165073e39ec50dc3ed151526e614389b927f238c24dcc43f086a0a1c9fc89b8928715442a58c1508e6306a3f6ce5b0fda22ee1438ea707da52823f6c7ed1d5922be520839f115d1fb67538287294210d420184050fda21f444594a91d651fb6a00839f1ca91d061f185a707491b7620695508b5b21f444594b68a5b0fe4545442587b226bc7324287850e1fb44a184251cda3b5c21f84351cd655b4731442588860a1a1cfc5510a9e4bfa143ca1b0dba0e7c01c8a45128610ec1438f7314663d3a143ced70b5a461443988bd10da45c44a1854d0a9622ec2968f530e82109478c82871de51b7676b89431e5e286c795956d1e3e1fb421d8e60873f286c3f689431dae0e7c7308f2f1e5655b421d8f1e873f286c76289431dae0e7c01f88bb1da10e7e1cf89431dae3b4475f8e711c6e53f4a19945311720194745887914823ab21cfc9431da23b5c2d694fd0dba22e445e917110e652dc1cf83d71d9638dc75983ff1d5922ee2d688ba948b3b5c2d687ed128639b473588bb917653f2519d4eb296d286e3f684471cb51fb65198ed71436291421b85a90fda3aca545c5510a9636b42398d9e948b00f42d49185148a21ca519ca8b1d4e10fc21a8a331e9d2a2e76b8a1b15163a9a54ac4731b992a2e21f855129062234522c8bd29fa3b12520c5510a9e548a519ca1b1dae1cf42d48ea7086a15448aa8eb2940302642a8854d275e280250dc9431da102b67a0855107fe117c72b83e51b3d0146258845f079a3764056857100a106ee43c88dd037522be76e82691c7d1b762a7854b0dba0f8c26d88af218928062a6854b27d926e62a6854b1c8a55ec72847ed8fda52a24d7d18d2801250e1478ed7051a0a1422284411cb63a9c7488ea11d8a16b4451c097038a06f244bc4e10f7a0bca441c3d92801212601e85ab074921162a8854f00ae0f6c1dc47eda2e221b4a1e44b789c6473499c82410f7a12dc48747e780f61e6c3f6816c854f0a9c38593348fbb13542638ba080d701ac12f8b928fa353a484047ad943612323cfc48d23e91e564f78cbb195a0d646754669945655e47924655847a00748fe931e8c6f08dc6b34601803a04b40bb8670891b007404480830ce10b767de82dd07c63f1a16ec2dd07be0f747e042dd9f764412156c0510799088e1118b47055a319418d8c4e82e701ec11888c711921fec89d817304061e6a156cc6515a2088c5a382310c020e0443387f1055a0b74638807b2242123216ec477055b313c1118b4715a232144ba8c71046218041c0886711362014431883f055a26e4159863718be19543ca8c8105ba322c3dc836f1a7e35243b442dd84462d1c568897518e21e5464082b3046218041c088671136218c41f80cb24a6148c2928c830cd2055c9408c5b02260b723cac223168e180426596008cd34ddc1568ad1137213949108c8f225647ec1d88c79089e105c7b0465598be088c5a382ad15a226e45e781330caa04644d780d919023fdc64185230d860dc439087b91a6a1134345913d1e7631e462d8c871e4a0ec48f94637990a088c5a386010c6e2f3c09981191fee0dac4ab8c8a8c6f088c5a38ad1190a25d463882310c020e04433889b10c61fec1b480cb1a92088c5a382ad15a207c48968113108a32042728c8f2256321c1d88f2518f118061118c4f06c20d8c5e7845719150e268ef91d08447321c1c48c8504461ba45e74223855a09042778c65044631c430089531915180656883651a6212362398c7887132b44632838918b612347a2830f189d12361118c7118ca0ab44dc84c5098e320453f968b0d86313c1878cfd12520f243738411179e4a242938c8b19061ee431e96a9048a44f44514411829a08f433895bb23550e2615688d9190a319464382ad24221b141118c7107122f3c39394b32d8e58042638c8087132b4462782ad06c24a2469892532c02322c63c85230a4e13143dc8c830e02498cb684223855a13c404785fd2ac64744632822318b6284c8948a95190a2f3c9448c8a8447321c63287b515a208dc15684f107a61a2cb3d8113189e0c3c11183890e4e218c62f94b324050ab63008c0115a2321c3348c8508220ab45a3823d18ca1804644808f091a28ac7a28929296a218c26285230dba20fc0659129268e2b7c62d8c5f0226313ca598f3a855b2b446438c6502b6322419082ac882331946438ad10c6e10440ad82ad8cd232141568f448cd311dc3004411968e321c31b860119121eb4111cc65179e104411186691915088e04782b306d61e5464284ed1426598c11188a9103a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x8061008f2e800b10941c9800500a23c8c1ec83db1eb6392410382691eba3b8c520887d111652dc21d8f4688c310ec028442587261094753443180a2112421d8f2f296e3c7a212c42507ff169c1ff8882884b3b2c2068a8a87ff0144a89843b1d6500160288443000a3a9a1efca411dba1544796948104ca38fa1c9c44300a102b65208edd015a50044578f2c815b0f7c1ee8e3f04d23cb2002c5510a9a153c1c983d707fe1214241800501590ffe2a8854f11421f348b28873076e0ee42bb8e5287270e4c4368879113e2114520888327720ffa1c9c54d0a9e0e4c2428483000a15ec8c24393914245944228a410726220c1ffc1fb110629041ff826b1d0a514c77443ff908a38da1c9c8a122ca29044228287084a07ec1c98e551c7616c420686f9074317442ff4393807e109445091651d9629041348207074e3baa103c44900a107ee7268ee704d23da2056c00d0af65c1c1dc4051886210dc21881fb040e01440568e7f07260f8c1eb83e51d0a39ec1ff8e30872711841d089b9072511860fd80ad0862081c72d84611d0a10e474391cb10da21e428686131cf5143614381fb015a118474285b107420144218845f2aee585c2e78faf2341118610381fb015a014473f83a107c62a2a056c3a1072601440fd82071cb61e042a88473015a144c5458c211ada14346e840ad872611cc1d080ad00a210c41038e5b0f0215442a689651b4635c46ee84610a1b06fc0e0924b07c63d8a230c2071cb6472c43988bd0a9a152c29790b11de10efe18a85f6874311dc1c940ad815a0e8421c84308743014472d8207007a15342a58f731ed63ddc230964d0e8102b60288431040e15342a584391ee63dac230852f117a21cc43583d7015901462188e5b040e00f42a6854b1d8a0efc28681c10a5e22e445e889f10e64ee48e583a107aa10e42188f4100a23d72286c4c5086207ec10382870d1639ec1fa968108721d1c73a8e871c6222048b98e84877f396c103843103f614341df8e8508723a1c8e586cb10d90efe72d82070aa215342a7854b038214bc45c88bf117a21e43f48873287a15dc1df800b25851d1e20783930ade10c4143845f00ca57f48c59449128e2024ad487210d451b2e43c8613908a290471882691ce9143610385a71cb600f41ec89af074910c672d843103f61b2a218c3930a660e4c2a8854d15290e4e2a6854b1be2396c143868b0ef61dd42a584310a4610dc2228539072637f428681bf0e92249c43492731afd0e4e1c9854b185914360fd8e5b040e00f473e8a331d0d11860fd84611cb510c621884272b31118674381c11ee510c61c98207073a0a1c345877b0eea152c22787730c4218f46ab843108c2386c6c989c50e8d11863c0927b050e1a2c3c0877b0eea152c6cb91c10e8d10c63c0854b158e30ec4558c0c872707ec2188445072510c62a6854b086214ec6f84431ab32007423881fb040e0e74143854d0eea152c940844f08c6117c2138a01085236f47098b2108621304647933b2a72385469485b10bce223c16e848d176910c62a695990a96109c70984711b7a280422f846308c207ec94082870d161e043bf8775098a10c40cf850d160a3852286c6c30dee213c2614431898a1534acc854b164211c46de877511c22ed46c78d6f294e34a21c9c28d03e108061ec8f7683f714341c9895d0226081c1ce82870d161dec10081fb0eea152c50d867b23ce2b7c5858471003a10c4309844f0a461fb41a9880b0e922494493880510d2072c1c38c0c901708043ba854b187e2c944058d96965313a409947ed8a1a286c4ae8207073a0a1c1c9867b23ce2c2c238801d08622b7c2a58fa71d41184e1438a1b15be5ab2218c1050cf614ec0d28ad1089e16d43f68613225a44941e3843096170e4cacc4adf8a1a2574103839d0a7218f42274ad191c204b406e4a1b92ba1434103839d050e286ca438519089e19e448b4a1b8a1a257494383930a9614ec616850d0a72148c1c98113050e1a2c3bd820103f61dd42a58a1b039646b44028861124a1d2470d92611b2d286e286853b0a720e4c2a58d568a1b578c1c9c2870aa215342a78a1b048211cc1c993c91bae5a2c27189530d4d0e4e23b8287143609041c9867b23ce138c25b850d0d4d292e497829287270a1c4ae8a1b08e62b4429a8a4b07252b4628c83930f1e138c8e64a4b8d4e12de36184b6943715442a68473143614cc6e64a1b88e62574103839d050e15442a6854f089e286c3af87ed233604cc3539407272613846eb4a1b88e615442a68dcd25f604ca4aeca1b08e6286c21b82870aa2153c55d8a4b12ba04cc9d98dca92bb0a1c21b8a1b1576292c8cd8207073a15442a7853d27261ba435384e109d625746d0934b20512aee66286e92851292e8cd8a4b0d4e243ca2493930265292e29e8133121e47dc9174a1b8aa2152c50d8dce948b4e2c8a1915e9437109caf14a018a9a153c2a58dd9084e38121c9c5510a9e372a1b6d4f50cfa45341c9938906da1c9c3534943a6d645323f6c67b1c2d081e75384351d4e0a1c10383d52942396c21f86cb9d6639c45008ec48a6f2394259844c873f5acc3824207951611c44a18e5b0fda0e7c54585370d9639e4143868b0efe15442a681fb040e1dd42a58ddb161614ec0f8955306a62e6c6b98af510ce1fc4076816702ca3c9ca3a95d49287) (ReplayFast.packedGroup 6 0x13fc95493750a611e7e20293df0166102c84b82691866305c90091691862179c6174783a7f21e04132840b20c210fc21a905720b6417480e9055048e56823c0d09720bd1dfe00e85890b26499a0ddc1bb2a751df6377861500091dee01e80391ef51dd67c793271f011d7ea8f82612ae51d1e26993808e8332e45bd83111a051cd600e82068d9718f496a46bd8e9e1d5c226469984be5492319c7b904fa0bca309c13f046201ec3be45d98e56474226fc20b09bd16b624b951f232515ee0268485026515de4be81308aa31eec94843b5876a332a0cec19d2c021cd212dc25b2695153e15982928a9b012c33e914d0a8a59f22a5c43508dd144634c85108a87400c16c90a88a5f1d74103452daca219eca9a45138f6218da255cd2f095514369ef870289bb017c23744d79e1242fc86144b9818a0132214c4c308ce1f62180c42d137501ae033806a84a309044b341f3aa1a576a0d4c11906c23fda09cc029056e09fa053c0a7051619f41b582c10ec204e43af844f08e206a209cc67d0ec21d643af875104a204e435084290f3219441b582c50352006c8ae8606827310a433e95050ec212e49b28497027216e42d884d7076e0bfc18081f30eb21d441b7836b29ea0b1401188e509b60624120821314aa28dc84e44dba89609b226bc75f014e0a2c25c867d2a0a1d8424b813906d60b140148935089d12e60f9915f06d6445a0f9c75f03e512164be8961009907ce0f9842986d64faa0f9c1f30d42029c1458761089e19f4a82842924d211c4239845f021e295a214c0a705161d84227836b03531d843ac867d058a5b440d441f3814e0a2c3b0844f0eb21d4433e8251090a07cc21484790ae20dac3f141f3814e0a2c3b0844f0cfa1d643a8825103e512163b0828b014e113c33e87590ea2094424281f385864d3c014893503e51216053828b0ec211c4227867d0d5219f4a8287610eb2139424b813903520daca6840a78eb219f41b582c10ea216e405387990d51029e33e836b058a006c16085b90eb2029c12886510fc645743548963013a090a219cb39165e0c7459541a9805210cc88e858b035110a632884291539029e1b780a729ea151417c40a783464b6424285b108ae19f4128823d0972040c415812d014e27d42ec806704d912e61418a3e890b09f49b2448381a64a5a13ec63d06de09f21d3c0191ea109f63dc827d0a8a150a13ec0cb04fa0e9c22b892b091a4ba213ec0cb03ea1a8422b8293047a04ac09684830de2369c96a827d03a624ea241c457047a032c149920f0f721a7c350952702f224bcad386bd089911868f896e50f590a9e26584d71b15000600082a68433000410c41b5800206d2224c001237110c60009166884b000448e441f80024f0a20ec001101d0826000820887ff00043e943f7800220321efc0010f050f5e00089028773000446b43b78eb21d4422643a783c21d849404393ab2e3592194c49f06510a1e4fa900e84d308f40f59281042e1e7a103c7b90c6508069de92dc83f701849a541e3825a19c20ecc14b0ce103c62338982814703743748478814336b47348db2813f57241e640519602452c8ff40058b6220242cf4001800a3afc00081d907f645cc143400180023ab40028ebf040e0fd407880a1013e01442a8854d0a9e3b2c75c83e7014639c40238d9f148636a46d583c908be3a22078c09f00e6001475f894b04d902961f792b2813f38dc0028ebf0002027c756805100ca10eca1984491ce200fc7598a331da1027e143809f014a4f3c75340a5800201441438e43014a38fa04fc005050e3c9c2dc809e814748cc281409f800a00040288f3901463c9a002c09f000a00fc07883e50a9e152c0b384dd116221cc1d285ab00a20a3c76840f19c6e09ac02881d901e2056c7658005013e00fc2a7854b07c652f43a041d980023ab204fc00100a2027c050cea700a202941434005800201441438005014239e473d80a58b72028e1f680488143001445d800100a2027e2218f1c800b00040288287000a19ec738804723ce07640fd80a30142027c0a684b91e2a078cae140a380a2011c00e8105157600c204fc051050e19ec8f380470002154404f80a50146250c05084b91dea3bbcade8f3283f7090411f95c283b30144082820103f6076488d4207888e0142100c051003a041402380dd2b3107ee02881fb042a073a0fdc051050e19ec8f3801d008e089c42685e911d900160028e7081e30fe49fb40ad8b62173c65a4005815a00042a7854b1d963ab475c83f70b9e09ac71b803907ca03c426e84db02b61b4c00294610f9a3b4443983a681e315342a788ad1162227c43984830af60e92056c00107c602b42968eac815b38dc1f185a70a9e152c01c83a510da21cc44f88b109ba056c002c0510a9a153c75c848501e23882000c0011d9602b400283d707fd00160028ebe815b000400283931e5a3c9c1ee940110fa222c2184001800a0e4c0008f27086222248b280ac8003014421d8207000a000443e888b03f60f5c7b594b71e9507ee43c886d03f621f444585510a9a544c2bc841c83f75a4c7a9400180a210ec2ef80050aa215342a78845148207ec1eb83b9076e002c0008577074a21b48b8841f1c8a09a476f4005850e001433d96d7084a01441ef828f072608021efc4610726143478f85ad07bd143621283d91d95)) (q (ReplayFast.packedGroup 6 0x467c62b46999966467c623410da23e354c8364025847a00740968215091a068489c919d034a068c0e88e2502561ba47c4810d092a1a642ca84e9004a12c4a3082530c4225244f58b4716023c041ca89c315aa295ca188f78968f0e2c8694b0b87c64162521c815120915362c68b0a86b70d6c2a6476d8ba2290a309c4cf0c250ac60a482b08d8f1b043b642dbaa920b6a015c0190055123e363848e9373397c4dc480d8f6a20322c2c0290b091bb62dc86ec8c3318642cf4b43a6f2068c3428348849b0934afc46318492460a2e4c7970b9101663188058967f0e3ca0441af835e4f2a59cc3531f39112632b8448930b16c45f948558f7257b2308c1f50c2118e60fa89848aab18e42aa44ab8956215259ac99d05fe1f32592c2cd05b23fca165d009209a0b2c54b4b21851a27f24c1c98309d20f32585c5990cfa389a500cfd514023fa2582d0ff2c4117162e28085810a22a2358c6b107712ade8d98af4955f0d8c0168386952b062c205870294930b6480343318b4e0cc24c7cd6906c2307240cc81922d1207e1d2881f27c9221e83190711fae419c44383a481b7344c6af830f199500ce111804b008604b454a8b0501b61ecc52481d5155e00cc55b80d3154a2274565898f01d92ade5568b2115e52abe5248d85155e2adc5724aaf8f66156c069889d03722b2c2628f5f01da17f420a816b08e20ec47928b9e9557034c44e40338066034c56e836315e500ce021812d160a036c3d98acb149200cc57980ed113a263e0b58b7c913b52bc69d85df131e230a019c043025a2c1406d87b3159629240d9803306c62b741ac83632df603b49e88d3b247a230ca2792c081b7011c021812d152a2c140ea8b0b0f6a036c44e80d315962a94555879b155e0d4c23b8a9d953a2c02557cb0b0086011c0968a95160a036c0ea889d154a2aac18d8ce495570d4c1fe8a9d177e0d8c5ae4aa581a608dc3da8af524b2217c2ef898fa362263c136489d846e1ed444e8b3d16962d3c1b1847708e62bd45a18f371689227618d8c530706220423b8473098a314462586131899036e585812d01b62b3418d8aa081b72c2c0968a95160a006c5908aa315660c3c3de823f0a82220423b8473154a4d1c5578aa9141a2aac41c896b01b6094c44e8833053d2c8618d8adc96172bcc58584771afd2c2e111812d16fa034c023804b008604b454a8b0503aa006c5858acb0f4e3612585c23101a603b43cd8a851e521ef411f854108e64d1c6ae8a0d1072599c129912d22020a3492b4acb8c8e1fac3f891b111fe2b2c14f4b059b022b9e5d3831b19cd2b7ea8b90df16be0c745e04acb84a609b42ef865e953b08fc2a091da952b04b47a64a8ba40a1b24a794a75a99250b252bca5726d22b9c6744a5798b231241898c6c94871b0498d916894830a04a664a3f8a36146410a934c94672ce418d8c109013202448b4a2d8f7a28b250dd26d05b928061668fd2894b1b142fc84a490171e3c54d8a7506111dee94f8ae119ea202c62945b78ef63e4c01a8fd88b23007409445018f720bdc22641fb82ee07ea204c26b24a109a62c485950d82549a094c5f314dd007e72f89b9087e286c866812909de397c4dc9119279e102c50b8435279a163427495310b6e16442c58589003e102413484a888133f8c01d90028253446472f89b91436433421a8531279a4f3c2058a1724a216342048a33287e512c03080630f4a04a4574953105860ed4b779041140214040d88d7c825304a423c4a3389ba50fa2dbce5f1372446450d85b72199286e72f89b92232102c50d84c51cbe26e428691189437397c4dc84052231240e00e890308f128067ff803b1fbd271647e8c4c93733f6401d8ff8935f170418c49818d8a3dc24aecbad09f6416233fc67f09310426aa0810892871eacb1e93e886bb1c44151835d066d15360ca933e86db15341b64935945e1c0ca38492f880a01145699071087e24bc9ef89fd081624d450b804522ba162c2c48ad31c9e41cc836873d19d524d69ef9073125e3fdc49a90490a6124d6205906e925f01149ef840b125e4ca40c08a2f0e0604dc0819216925f032c0228e41010610fca97492b9fee413c165903a89bb019426e491d93fe10ae23c842b08dd240e06e854a91af062c0fa89810082279207dc0350f8a1f040ad87e101f508a601a85a30451107620e882f053922fe0a59494917b07d49e08670810b021404581aa8263083410e912d026122ee09991591fe922e627e8db920b122c60998f431fe907f6805894d1819057e0fe815f1dd922be27291eb0829205e3c3878f0f2e4de440b48ab91562b2a456c5b322ad22ae1ea93d71e91228618e8ce6913f0d4cb00488f86ae5802441c43508292206270838290fb4b3c111486b807e537a427ccd115c2314c67b8cf516ba034c8a8914f0f35211642688451582104c7d394af2b212116b00884517c208ac570484d95b2330c62494af19812116b008c5324b233d2415d28123d1203e5d984c7177d20363d887ab1c3d202e11b92588fdb1274971409f88ce027a3ecd003209242a2086c10d2aa91f4e15f904305851f36226833f102d1eb63d0826c8f3f023c454472b8e5618ba3c1c0d301da48ec96745318a62110c7ea4531887e425c82f84350f0610149ef90610166102c82e905b1322415439e8099075e16343cf944b0932) (q (ReplayFast.packedGroup 6 0x7940c080af223e09b403581d283cb0094393823d02f202bc06f8bf70faa074e065829281bf007406f40dd804a02bc00e80dd19d6037e13e916905ee080206ec1d301ba131406f96011975074e01287270e621e5206ec0df0e62009439380af0dd206cc38191d10d1653d406e921103a607640f28ad7188e48b406986471e62230c8df96f5236200d4a27829c83cb1ea4388835915b2280c4e689c91932312491680d30c8e3cc433988c3237e188c31291b1083e00d414e86bb0d7202f446a41d999860d6465941d383a61c4494f8ca683a71ea43a489251196074c501856283a7249c434823b070d0376095812d0dd208f406e40df8dd2339206ec5231aa60694996893a817f1e84abe8262804b009406080df017e0bec0e984c503ca076412786cb197613146db86e921c61314129812b025a007418b83df01ba1234111857919ad0f7e0bc84c5025a1ba411e801d12fa19c433281a504be325c6a98744849f0764374802503ca438c0e98179098a02fc129812b025a007467b8cc70c0203746db867104be34920ecc02503b23614374802503a613140f281d90a0a37f20ecc1d90182037c0e984c50d9507660f2823d01821ba401280df05f6074c26283df2bea1084374802503ca438c0e980bf098a037c060812b025a08f400e855d04ba088c6bd8af327561acc11c825f03b2467485c824f01ba02a46b695430c9a230c1dc8561083e1c246be8d332a96448c69c43df8d320f7c2108d5e8d3335ac6e18505863a36da210c23b12250f7e6b292bb1605079606f8db105660792035c23d00d6093a0f2cce903a602fc06580250d4e1ba420084710f7e07941ef854f04be093a1efc2932c460f0a0f2c0cb025a08f400e81e503a207e422788b3276d074e0e980c1015e04b411e801d031a46ac2108415019610d421f885b050244b217dc0bf04a60304374823d07be141434c9129031a46ac82c813b0d2644cc3c582390dca37b46bd8d1b12e21ad417d46e58992360c3728d228f1735fc68f8de9046e1b96a7893c48d33141406f80c1098a1a64365c6e9047a36b46728dfb1afe2c4cafa93ac8d33131428283df01be030411e8db70abb2bcc65d8d831abe08e434795f51dc235ea282c0251b0a00943748dfd01820094374823d0aba13148d585048abb36dc1efc02507be1572300ccdf15ca15e462b455d99d6380c18e8d8487bf02fc9d580c12252131401286e907be522c2ae8ce91b060d8cb00455d803a04ac096825f03b203742ae8d6d098a094c1118af30af322549c0455d863a335c24684c504a64e0446191b11baa088a1efc01d025604b49d580bf04be076406e825301be030401286e9047a4e342ae8ce919a2336c6608c5321c657d43268dd506ea33b48d8882f0d66217c1ef873715e91576374855d271a009406080df017e094c9d5912904be093c00e90b9012604ac09681d901ba02a406686a7047a4e9cafa85791bbe36546488dd506c61eac55b4579a1c60c7451a8a3118d235cc6c386b30af218946c9457998ba131432689191b8e20b4418870f0e16244444d92c50dc915766858ce5063a37ea246cadd162e0c745794279806a23c20e9c0c1015e08f40e995f504f1074e05f81d3025a08f40a585db003a01bc8ce87a0817f030405f41d3825604b400e806f03a6484a210c0df01821ba427982132252294c82c40df818202bc1ea80df04f3068c13641e388be113a0d1d26d029a078a06fc3d501821ba406f84f3042644a40f740df87aa037cadc858b0b1204b456980c1015e09b411e80cb04f21e840e881a103464b4a13cc14d0256007412f94a721724d3429d932c81bf0304057826d07aa04ac374823d003a037c1ca817909e64eac12f8c13294e4e2c85c824f0d064d340f2932c83c704ac096801d00de43940e9c0dd03c5037e1ea91ab14350306374808f003a020c85c895f0c010096095812d0dd20074012808f010650743004025804a02fe057826c804b009489480c1025604b4374801d285a13cc12f919d049e2b4496c927c804b04ac09686e9003a02fc13c84f3004a037c568847881bf13cc00e919d01be11e2012c6e909e63d9c210821703a607440d286cb2c2a4f24012800888433d9c0bc823d003a25f445987a1217216242c9859501524c8caa291ee84f302fc374823d2356084c0f7d3ab20b102fe05780bf04da03060658179047a0acc1b7854f049e019c459912725f243d205fc0af04da4abc7b38414815f483c057823d011e57d4060921b115204ac096893b22521ba404985fd07aa177c15980bf051207bc99e841b06d209e45a141ef836607ba144d05915aa4e4452b94af1ef107be353869327562804456818f01f24142086c6472961030620680af821a04b463b812b0dd208f400e8479019603741138147018202bc0f781e50512113a0f7c6e9021a08f406581ef088a0074095812d08f203744b38227028e030405795cb15a228544be8149123a3b64049878b08a2483c63b81b302b616dc3ca837f110e15e4835848d084222443f493fb1fad12367da90f921de38cca7c410da41e085c10a848d034204b411e801d021a157489c410d842e085424681a5034607440e9812b0dd208f4133818d285a554415f810c8abb06940d181d12aa213143748267285a43dc6a985df1e02270c426855d119223ec34c835919f2) (ReplayFast.packedGroup 6 0xd4c22d43ab962a360411b81d51c021eac0a88ba70dd237e407385230ac6232489d8025047a2bec095932483db13d482c415199ce36040a88daf162a01ec0ea859b1c0107560a88daf0a7a1ca46fc8dff09a636046ff88a11b6d05460a88ba7047a00943748df903da38046c081d52c020d4c1d58d4f25b20a0c90e41ed9b0205445d3802503da59ec6ff41ed962a05445d386e91bf208e407385230f52158c467886912e2339a0a8c15108ee37e20a8c55b02b63604673831b1e0e36dc6ff81512a51039e6c086e91bf21edc012823d162a039c1e284591be637440d2955301aa07b40598a6488b3039c70086e91bf21edc012823d162a0f146f992632aa6353c059835909810f167008b1504724e5429288c3118a233c429890710d24d1c67387951a9e4f1499793e887570d5467340599b02039c6178dff0f622c5411180d30c7a08dc24589291b6e18dc8cc85230a4e131426480b310ce37cc6f587f11136016412c844e81cf1514073425988e2374420b887c80b32c542388dd101aa48340a6801d07560ea49d091bb185e4cb412c852b091a0f14700842d00b10e167148df886530ca458a823723ee243c2a88daf09c637ac28480b30c7a0274239848b089e37441c2841701aa0ecc433889b08b1142658a8329098349fc111448b914237fa194c7b70f6237e44878dfe81cf00946ac40598a72521c245920d13c2085439084c10f0e1e5c02c876306524b5c2278415016601cc073442184723efc9268a62882304cc65f8ff482a304b45d384e50bfa3b0470084210d16474458c8df919ce4df41b1831b10ce4ab491c889b08e237cc2918dd1162a0544aa3932d082e42347b083b1115d0756262855b08222e9c0ea8fc92a52142413e85fd17191046262801d004a192c041808f22de10443948ecc8c970094262818a8c63065418d822d06c204f41518777070a1dbc3b8890b06b517365738a71029659e4111825304ca099c06988d91bf21edc2e68e010ce230bc939836519ce217c4308a8d2362241c3bc864b0c620a62338c02523d118c6295874b0e922d8434686308b9b2364b3c82610d8a007440c87e512c61daa22dcd81003a2dbc37481a30cf237e403984c51369028e0518af2846b08d426a960a814736042ef85cd1afe19c420184711ada191406a8f1114ee0bd429180b311fe226c22d8417014519c63388b7d0b9a35fc6c085df04d6215c603802503161314417485784d619c45be85cd08f236042ef8223036635fc0698647113a52c4262962d0a5622a49348d848ce317346af8d811afe177c42b45cd9b02177c23b84731abe35b432280d50b9a2df433886130f3635ec3f587f109c2224c47f8f2522a20ec46c28c8f041a254a2e6c241110e36144a9802709c617346c1488781aa19142ef915111fe226c1359247254a35ea42bc4d5105f52bc111480f8ede1de432f45099bf225d46d7421b843614221d3c3a70da9086e407821b13311fe6012914c8c4f189c012913e879b12c41e6478b83560d3a18cc5c306311d161b38a9087e316cc1f894628e6f1dd43e882d91ff60f6c7fc472984fa00742a2872906de43f2394c71f0e3a4c1a392c025047a0ac4974808921651be63dc8d2b2e011b9609989ed1fe918ce3dc84e914fe5a2c31989391d8219ec35081290ca258bc7ba8cc503151b2e1b591e48b370c6c095859a8d7756cc68b409f998a1e4c09b8105013d1ad69ff88a913f1048e3fc812281830a340604699804a062a33cc025047a47f446b40c1856618f448286f50b62148423982b30c7a241437a86f90be61bbc42b85b103ea477c14291c704ce567413586791362110434c80c10d5e2a243ca837e8d5f3ca4028904e8d33182c544837f0142111483643518ec245fc1a8410d8a46043233fc0250fe5089601282248ce708b429394768b1f11dc2c7464d864235b22c7c4730b1e01ccaef82230c8e4eac06986710c9a50144fd46719b06357c91b8b7c8c9b19345d48ded1ba6184c6d8464d86422e2c5d08921172d163e9d5858f15fe2c5c23992cb161219c44908b0e8b1f11cc9d5864d046e01cc3da812b01da44ec432925f0fe223fc3f588932362088c323858f053e470c9e385a304a649d435782190e6e0cb44ca924f1ba631fc6cf467189c64cea326caf30c9a195606a86548c9b2bcc3748c07045601cc326865588e635b2326cd831abe191491a460181a62b2c95c45dd8f6a034c56596fa8b9b24846bd457990ce2a943f893248ac346c4527829c8abb16d42904557a29a00949c445058b320ae413f43898e4a1ca41c4412fa8964d2c2ab812e891f34b47069058891b0eac24791fa8843139438143df869e177487443cd87960f342ca95008617173ca3042fb8b9a518217bc4e7092d0b2e5898ee515890ad60819371004a04da128c70319d1093e15a82e484032a5c59282ca83f32a3c6744109821219fa0f2c8a9243609420ecc91926220a720d1c025256104b6012967a8257034c11140dfabca076206ec02913450306012823d030e195406281e0815f4d1493a40a38566113a035ca8b0615009611e80af004a01ac13487270e0653d490880bf018209b2035c0af004a037c39386d302b60604278806b1c4a0a3c13681a3051a16dc8148b0120c641bc7c896fd20c901ae035802509e208f400e812b025a028c0fc406b81ba)))) (q (q (ReplayFast.packedGroup 6 0x6645be81c71786492c59d41c78f56250c1c38bb715623cdc5cc4199972a2e3c4a18b78830f1b741c1412b800604ac2f980c10b622fdc0a1c1f50a7e2fd2095c5f30dea16c40fa84730c3103760698fc50c6e158442f40958dba1d9c13580dd0be6025400e8a6e812b061c095809501ba11940a14187830e037453f92e30b6204ac04a82670be659e440e86dd11520074012828314fa0a2c21d8143277e44f423984a90a8e182c836418781ba04ac04a85f30dba007490d86f50efa11bc0a1c479088e243a06ec12b0b62025400e86dd2cd23cd41358905243626142a8847908764c4a04ac5b1025602542e786dd0bfe09ac0c5802501ba5a2c662957e81bb1b742d880950256173c2ff826b0316099cb3c881d01820094454801d0cf64f2497191df0712037450885590525025636e87670256061c0a180952b45050e095818704ce00742d8819926b220740a14199acd21c7c24f4143830e09ac06086dd243622a4095801d26c2261440a85510285061e13586dd115200940958267120a59e40c38791103a15641a685f3018216c41498a1104fe0af498441878dba09ac0c589050be6030437a94a1003a1df43e382930e5e113a0a1d1e508564b4a095c151028617f40958025003a1b742d885df17ca061c060826b0bea406c9b292f923ca389c593819905260af498492d28333486c012898d04820a2434993ab0b8e413c1b094aa830f04ac01286dd115204043f941518bfa16c40a1875908e22faa0a1c5fd0d4d04ae36e9660824f1d5c353411ba54e2d4208bc237045a2b2208ac86b1ff103ee8cd8bea81cf19ec30a91de812b00749b081290c9e009c23c4079826605fc03c400380061ca400340039afe2c4c0018d4d1bfa278c42f885310ce1fc47808007046e339404a823d004a039c07d8d1f06ba4d040c88df10a7607aa07dd21102960a84338939d00e64cda073c0cb000d02565d280e71afe000c7808dfd000e06cc6a68b1300b233945338a6b0256278c42f885310ce1fc43888237277603b43cd803500ea045415480fb0946025419c4115a73a0cd40cc84a281cf33946bf8b13000635346fe89e310be214c43387f11e02001c0d9823714d6016406580e70236045408b82d3273a0cd40ff93bb01da01d425141178636278c430890710c620fc38887b50e92148c94082df05420a8cb338d1e81cf0c6c7fa4007800635346bf8059185a59dc42f885319ca001c6fe8371024e039c5d2400780b200746bf80031a9a30b4b3b8863108e217c4298ce5022e347c00382a124222e94099831b0285001e6168b1300b2000c6a68d37000e18f43dc801d1afe59dc431884710ce217c429886511f6339408b8d1f016a226c0ca8a6714d60cdc8cb87090ef21c5438c8df10f32091489e8dcf18f649ec40785a32589045e0ca8631061e0d745d29587022e37f2003cce51afe59dc42f885310ce20144318847032a2c4c11b801d038e04645d281271bfa001c68f830f2b0e045e06e8de8800f59dc42f885319ca219c4028195046e071c08c8ba5022e1fc45338a6b24220a8419b83330e32001a0a2d13d076d049e0ca939f06ba0a8409340078f6a4eec93f80e9019e034413a8007261d049e9088d1e800733946bf800302b60c6c0938c2d0266050e08c8ff4824f049c1598059162635fc3da800302b6339418d89c710be46c411191c304de0da40e94003824e01641118ba50e4e30b41ea83271afe2c4c11b86d30c8e33941b0929b24be4964433885f0b461fc48d8800311fa049448c4003846e49642d180d30c8e1ed4187935f1a8a3d54302825704aa000c2f5412780b235fc589822319ca034c6d687b5024e2e9418d85f6824f1c9c616836124c2219c3f888fd00e62a92073c1330e8901666c0805909162c54673830f0b9a348202ccb1500b237ac0c38dff02a2219c46581270256039a093cdf909920e12073c1871bfe0544431884710ce01646f5814306ea2c540738c2f0456049cb128daf142634840a2933104120a840ca81971a9e481c6f94127830e37fc0a8886312221ec40a180591bd6039c617938519ce049c1b0853f0651061e0a180591bd62c540738c2f0456339c1b0818703aa59ec278896307a61e7c40e8d210d9605146a78f3f070107560738c2f19ce0d8402c8deb1b5e07546fc84c729a507560c380270285061e673814300b237ac0738c2f003a38040c395191bf2218c120890f11b213bc3de88471a424754ac382531a9e176436381d51b5e1ad4117843f04d63eb2117c43f1475075604785fd04d9016602c814381ce104202cc0e7185e007402c968b0d8611ec06e8e01030e050c6fc8df3137a12da0c3ce0101ce255c61740dd89d23b042fe863280b32c540738c2f045637fc3d8815110ce232c44d8059041609046fc80dd1be6255c11785631c02134c29187211b5e096428f40dd830e37e202ccdff02a2219c0738c2f01ba37e402c89571c0101666ff87b1119637e40738c2f045e134c02c8dae830f232c0738673185d0376271818701ba36bc04791aa81bb039c271801d07aa46ac271814d011219fc04f80dc830f37fc0a8886711961ec40c389511bf1061e0a68b1503aa061c04787471b5d075658a84c5270105460739219185d039e0a88ba70dd237e458a8d81046e075470087ab01ce148c2b188cf10d20eac1118af51f8a) (q (ReplayFast.packedGroup 6 0x43c22580b0821f10d436e907320e216a49158ff70b66101c4978f91006a02cc83380f5072202643019069021e17fc12c83f10b7a407c81082472975043e36e90730da609cc82740f5a0e2419c7eb809901ea520c954810f08a213fc837840718ee006c24c849506e6519a07ac24b1fae419c04c80351112222c8b2815101ea40ec24b849d096241949f0906f04ce16b2125c05500ae407c4aa906482a3419c1c887c9048e092c80f903b12aa125c832849d27c2099c837410f8c0602641c885a3006a520c954845109fe054408790652076015c2e0824b01ea1f3c59f8811093a124a282c60301320e4401a91712872520c954906908a213fc0a8810f20ca40ec02b824b2b6d02c66f781f11fee01cc82781650882418c4a28ff7209e059428286dd20e627f40584505a09e0594039906f140a169c282896c8a4b37bc0f88ff700e613140b38944836b025c2d581b501f1143e04c80f7261a50e2286c4b1294613d4287897c8a13294423c4505801a2502128ca2f04a1010600e804105061e2a26ed445059d13269a481e089831a1cb0a44bb90521f7476d44a3933a0802248c4170f05123620b878328ae4402245c6290afa282215ac04b05691076116892284d308dc069826887af0dec20e43d1a4da0f442eb927485db034c1eb843110660bb448c447f927a1b5223dc01d175a526c476859c88cb0094415445b8b82170c85a4459937e44241f391028877040c59a44338b2a098435643cd81a6035463743ab8efe277a1d3cfb924250e868be8e2709f50e26146911e859f24ac1758ff5059e40e219dc025074d09a62bc8af4846b00c40bf8235040f012c018823d229a48440be817f080609a4662833a806300c4b3d8207009600c40968792840f00c4278808f243500c61039211087e243c23c8435006208d4adc922b030216241c482170f590e26915818109d25284928937308dd08d6a50804b115a1c0a018c3a1087e243c21a8479040e08d401893cf075500c62748031030a0524abf4031840e10fc4878479086a08d4908801d08de1e243c883890dba00c49594389887e243c21a8479040e08d4237879109d200741e683ab0d1247d428f881a846b13a421f801d12d201149e693cf081604442c68388840f08d410343d38ec63abc0044207840e0f4c54a92fd22fd0f4e103843f121e007427484f108f210d41e992b30b7219f49fc80170ca2566a1e9c435087e243c2788479088213a424b8443040e283c1d58433087620ac1e9443b8012124469a4433a2c614621e9c43f121e12a4103843f121e13c423c83ab086a13a4262818507a6177c42284218a86416a1e9c90f08f20524928846f116e165445f43cd887e243c2788479075647d427485890b660eb44fc925108563bda1d5c43509d24f3420592510b1211bc26e88b6840f10fc487916f042e10d427484970a36110c107801f0882087400e815b0da606149e693cf0a62168410384a90a860eaa1e2cfa7158226d420943aba152425469390028063005c00c801b00610e860c5840b0a190e2650b8ae88413065410443858eba075c2a3414faa3e125c0a791e2870700f42c1436da2b23fda1aec99f044d0ce61b8860b1fed0cde4ae84fb24da0b747d44335a01a32da199d64918350ca61b58a20863f04cc1708ff4862b31cc7b342df80a247fc58092e10cc90b4e1ca9186824721241d18f7c8163048c723403b92be02c201bc0371f0a00d47e74037806e00ec7bf42bd8be61c0a154d3531c221a72151d18f0d8a02549d1428980f6108213ac04b06d9066e30185c1071e168c4688057071e45c43e0847f03364aa212cc5b3074109568dd89ca846b012c3fc422f8f0a15620fac5051f560b120f5cb5f0e4a2f8a0f3c6dd031507564008dc083a70dc43058a38838f0f9482c419994e6417a0a8c3ef079900c672e8031008a09b20a1ccf529b2213a07dd045059a428a073c0e717ae2cac18a8bd281cf039c597830f1659039e18d831117d103064f98433063e28ca056c0f50f8902562d880e7012a050c0fa80ad0dba1aa497c867b17e1025606081510b62039c04a8e0908ea03ea0c3c7b50c0103060a8840301820f540a1826b01ce02b42d882670dba41648358f99216e41e484190a10b56061c0b48940830f408c9b2904503ce0b2441b85ef0fda424a0a8c0e725ed050e0738151148504ae1048831053d04a69f986a30cee12fa08dc6a52856046a073c059003a17cc2fe80c10b6204a4073867b260219440a1847881cf039c36e801d025217cc13385fd01821bbc37a80950b62177c09584790a42050e0a1853f0516074a095c63f0c9e1194239959d09762a040958f29046a1962095d1f920b1039e02c80e70ab602540958a810bbe025455086470bfa3d94b05412b81ce09ac06080950bbe088c3d9864701a60bd456588f52df646c405991c304de0a4c1a9924516f9039e04a812b01ce0d4c1358bbb17062acc5528b4a81cf0a2c0c385f30dde1bd404a86dd0b62177c239801d0332261c10581d3038e0e244c980e70a39071e1a9868b038e2e145c48b2f17022dec3d3870f0a52191447b41c78176071a0e9c01d01821bbc37a9361013a185422741c786a6071c02c87ab070e219447d925922a219145a241c7978649645a74199830e11cc1a985fd012a1a2c2ef85230ec214cc2c8863f0176) (ReplayFast.packedGroup 6 0x18f431d8635051a03c4222816504d6099438187bf00ca2c8417c893513aa33a48ff905921e22112032c1fb00864d2c7c1806516a211ec82c416581e211141478225051a18ec31a826b04ca1c0c2f7816502f718f41468285288e5474254416588a607fc67440f1888a03c2088c6210446000c91e805881e30a340bd80f1022254aa078c0f10c7a131417c816502f627f417c82850c7a13140399497033905ee078863d098a0a340bd934b05f206b448b419d833a0f145608fa70826302c0fb8cc2833b067483642c79502188430a82cf193e502c5b79243247a1de42098c49068a315a0d6c285238e05960b2833882f718f4078806100ca109448b41118222102402f80651291044627e80f18c7a1584b5680830302022431e85612d96167c0bd828d117a0994b3c84e9050a060c135862101e225840d68547095219bc25040f18b6a044433e8583058e150407842c7842e0ab4aa083df058d0446088855c8b3f18f4353856181060a3431e8181011205ec45e844516420a34a238cb08a5b20ec69d41ffa1c23e5488a86e1221d07260e481ff26b913ee84082d91ff10eae1d5875f09f5120e2ed894b0b3e12a2126c0210052093222dd60115e510be0099062800f1bc437b84f109d61314099845b0a4610bc0038bf72346151c19c84710ca64652003c6f1081a3674003445b89d613c420683f5081e1004369845b0a5a001c15986d309d613c420683f5081e100422d852d0de205141db826d0baa469c303442f950227b41708f430446157c3db88c92c0236dc241913b05aa06fc21788fc8a5b04cc26286ab02ca19ec19c81af095240548088f872e1e406222dc4f1026613ac26286a102ca400c27881330d42131427586f702ca0ce42c586f10952498c3968b31299105964f682e11e86088c71488c92c0236dc89d82d511fa0594148403791de23a443a88df0bd6170422d80370749001e278827d08ee090c099840f081a13143dc8471000e22642968445088e09b4b1182928a5b0acc3b4400784fa1c8c29682cf000e2f74656888f197514b639187b90fc5147e36191b50ac2139410a8d350a3e14b2343c4012ded19fe06582428cef062c11a841487ef0dec06983f68ce700944fa90750202535a337d00320b60b548364207a3fe081a336c237158d037632380dc822b532c08a466b9e8652ac7fb42739952081a00ec01d04e5051600e8144875700741d543a1803a0e8212ac01d04a907d600e81f48237007408d405b803a016a042c01d0109153600e854c8a03007428044a5803a12922e2c01d0b89176600e85d8844300741104667803a1caa297c01d0a5d0c0600e83008ca30074a604005803a00120d1c01d0345193600e866c887b007421e411f803a047a0d5c01d0355192e00e8d608c8300749914633803a3c12318c01d13d1044600e81108c3300744664615803a4a9a300c01d23d917fe00e89ca8aab00742aa45f7803a2c9a2f8c01d291d031e00e80c68bdf00749ac45e3803a4efa2e6c01d22a5171e00e89fe8b7b007497545a7803a29a22cfc01d1375167600e89e48b37007446d4591803a1b9a2c1c01d241103be00e80ee8aff00748ef41ad803a06b22bcc01d0be1158600e8d3e8aa300746d34545803a44e22a1c01d10b5150600e86508a4b007480d4147803a051a282c01d11d913fe00e859e861b1b1418644b1812a1c120f6c4bb03d9125615a911e8927150445d44619ba619345cb420986ee08220a8c151112d115682c8e0908ee281a225d4a10a6111264d48964884b19ecb7b442380e6088c02c800303ee46da198c03f0661101e4978a3886e71094498436d84ca41bc4979063203e0f8c2e1904f0dc6298213ac445130d093e08280430cfe4f4a00acf91209e41bc7fb892f20c600fc1988014801f02649fd81b30c0621b4438917111d6108ca1384ff08a900367c885df073a56ac0ad85a31282015480f818b0bbe056c1ce95ab007a212443b87df285e413c2d18941009e0034007808110de237c428886d106a0e34089906b1d3a41942bf86e314b64b9c2ed82630c8215f42df865705d20c941918af51262218c42f883f083e112412742738346115a12cc91504d9092e2d19070840f04cc1b64151812a2c62098d2f90d4e479413f4121888240a2087c09504d903de53c84fc81eb06c45be8d05062232ea05cc66b0cde0ee2058c7bd1ce501260128460802b099480f4013802611048384013802a004c835892f1f2201247fb804b294231dc83783e9087e41cc31080f520d9012600a804920e6044c21f844320da07c46f780b0809302e42dc80490226004c835892f1f22148c29240f580123c5a05cc43f20d9005621f892f1f22110c201801320d60fb4832805720da188405c804b110611dc83380f520e628bc004873d1c06081c098801481eb3f5c04c892f1f2200d413a903b0c4e1f2c83440b9925e3e4422180130a4a41aa058c6210d161cf40048c32802b323c86040138026110c7eb4013816241bc4978f91088210d4200843f20e2419c83685a30c060054a0a94e30b1a41cc004873d1b660f8483293d920d250e4333888d002623cc2f18694802b1104838843520ce180c04c8391087e41b4200892f1f2200d40598ff703e237bc07a850520d21f843fa80f7287202e4090889100f601d44cd8014816348ac059892f1f22))) (q (ReplayFast.packedGroup 6 0x44206fc445051a32c401181ad03d60054146863b01be09b422284390882511c50b89fd223e114c594858709061464814898a81bf07ac31a863b0aa20a3400a81ad004613142ef826701be031c93a884502f6111422940df83d618d4146863b04ce15fc01186fb0bbe154414281ad0c422a0406f89fd223e111421c893f0e261a1422985190c7e050cb168bb922ee15220a1d25528a9037e1468285004613143108143108a21347148b432c02232447d865b01be33e20f5c47300a1078614687bd004613bc262826724a228b41e183b4835b01442398015021e11140118f6f050a01442da81ad0a820a348e386dd298e0784146828f002a008cb5680c7225a5bda0f0c441051a00542e482cf288e1164580906c835b008c37b880882cb119427e40c7804a08f40c280c7051a0782094d5df0dc903ee0bf81db04850146146828f0566014407d844503e218ec31e94c713fa04867d1805c81f71114028802302060acc23c85710ade18ec31a80fb026604844ce95750d5904862f782610c1e289a07dd1db141901961ca88ba80bb332c02c8add19ae34c465d405180a20174310863d00b22b7466b8cbb13ce3e8ca6a879480bb0e2401180510ade18f42ae4051856611e2011c2b300ba01942d780f100460054133805128c23cd418582fb060e2524066821d24363fac4bc895d091e03ec0fc8aeb113a276a028c0f1057a160c02880650b5e017407897031bca14041428267004620e400a86210b32088414687a3223e0d2c220812115c22b5c5718acd15b22b9411d835914f5048601180f1223e01741478621024233e462a8cb319ea330c65080d3169a0efc0f54121804603c488f80650bbe188432d890110d2048462b8c4713c63122090c62100ca177c32d88ff0fe2034c3cd81210c1619e41fe41218c4250c432380650bbe196c47a802301e2447c5268aa51932331c65382ef083d014602e80f12e0637942808285002a008c02c828d223e014456d8cb7154a312a02ec0f100ba4e8c36086bf0b05017602e802300ca0acc13382fb060e09ac1858285051a18f409081290f0a0d2c2208fad06fe2d440d1860a80bb03c403282b300460a3488f82850bbe188402c8cb718962b6c0ff805c8243019431e80230566099c17d8307051a0a141058241047e0d245a8860b209d0196159806481f703ec82c4065851a059401180f104a20a140d680650c7a09b402891e1024106b60b28285004603c4128844103fe06b40f781e504da3d9c16e41ff8c7a01420f7c165050a008c0788251035a022437480830c7218f430541ad81e21c0c0b28ce9035a416426c8b5315462d7c64a8b3c835b33a40ef95df15be3254ad28b5282cb03c4011838881e318f435380952d4603c4011828502ca0acc1468015021e3d9c220894905ba486c3574165ad461ef440440f1804645f42da82b30c6a1854715926d041a087435382b304ea0254b518948804703c48c9802305860afcadf868103fe06b415993a304ce059414281ef051a085422084bf24da085c105826511520b7416f8b51209d05960d681ff01e2008c161859502ca090405f41ad856603c401195bf058607fc1338703002a0afc11281ad115207be2c6859503dd08960ff80f11ece09c20ffc0f100460b0c340858d0b2a56fc15f9193044a07fc16387030c66177c14682850c2243a41598215097e0cdc5b5922510890cde0788023058616542c681ff050a0afc14682250566464c34090e9042a12fc0f642c783fe03c401182c30b2a56fc16342b9802a0ae2163c2b300ca0ae6a30826c83ff0894078802305861a042c685952b7e0afc8c982b327465184142828d21d2085425f81fe82cb03c401182c32b7e1a049d182b30b1a16648c989530f7608342f88164844b03c401182c30d0216342cc85952b7e0afc8c985f7044a0acc9d1824128c21ad4136811f0b1a0a1414683de844b03c401182c3057e16342ca82b3002a22a40f7c285051a43a20d6cb5112b9008e081810701e207bc15981ad0316008c13194210f3a38bc2ca85d1050a18f414692310f0a17644e081ff8e0605920f7c2b300362b4c0818107056606b40f7826d020e040c15981ad004603c48c981ff1f5a0c2cb4b93d683ff040c08382b3035a062c07880f483df0acc0818107035a062c0b48b8a835b0054b2a944a833b26dc80040f1856603c40d6819d231e15cc23995ff02ca0794374814b0e7606220d6c19d231e111423992912bfe05920cec2a328c21dfc185827102cb3d349994129888a15d2078c0f10c6a18ec2d3812904ce26aca8f9275042a083410e8a1502ca37944a441658c4225745d68adf1dfe077c540923c825318f431d8635051a03c400a8703025209842c1955d0572457ca5c8441066e0b7433c8b01145e0752094c01504d903c600a80950cfa53fc2c14015802a03c4044863b0c6a04a42a88065012a0a3c14284390a86059426f803b00b63aeca934165802a03c41468089050a020c0328165103a18e433c863d0c1602541b6906a82cb04a436f80148253005431d8635025209942f7412981e207bc10980f1002a18f4032863b029a04a200ad44b260a0a3400a844505f10056032944b050a0a3431d863d04ca1a9c078809523a20594a68868b0c6a01cc3058015058d059631d86350aa2471c1a5834f0b060b0c10a950a80cb) (q (ReplayFast.packedGroup 6 0x364487803715e635b45be80d300a21fac4498143076205146af86131af61384a6e414588ee0362028caf30f3611dc6af403784fa02e429180d9121e047401b8aad06361b9201bc27d0172148c06c890f017604cc350869f0a8201440d487b90ed20d4c0a2822300b21ed41c3885f236218fc48c82532386034c43387f10a461b4c398809d14f649649dd88fd0bbe168c05981c100e65964227846b14da00da0a2c0d90d421a7c2a0805103521ee405c85230ed20d4c02c827d184234c416f40d98d421a7c2a0805103521ee405c85230ed20d4c02c82230c7e1e5c13e87310076000c3d980d9028a0e1c53d9259158a219c42f85a301a64eec3f891b101da09e414e414586a65804262924b0bbe549a06cc69f0d42016400187b30172148c111854100a209f43988af32c5a35b40dc924f1e4a105c1d8940d14fe147c7a18b7d0512357a05cc69f0d42016411185410c7e09f43698731028a02e401d8003253e46dc0dc81f7296249046b6924f1e4a168c301947d253218b205cc307028a1a7c35080590446150405c8af31ada08ac06980d901d6200c3f58195032e224c6998d7d249e14d41cd40d98d3e1a8405c8af30a8235b4183822b04460144059802716fa14fc23b809d1abe113c03d849081730c1c0a2869f0d420164111854104fa08b4930886710be20148d880b916124b241378027026627b47fb81cb2416029c0c88de315d902e618381450d3e1a8402c926110ce2014111825d0a8218fc08e868b01724e640138d4701b22e5a05cd26110be46c48e182491232034c1168867100a064c44d87f110d21ed44f3963f2242493c792924b0c0a02dc05a839104522cfc0ec86b70e2a0aac05c8674860f051434f86a100b2150413e8ac5180e30849298d31185a0b7e23b8c16828b0164111811d04fa0d4c0a28ac513422694603823705a61ed40a09399185905060a08562828b0d4c02c8223023a09f41b08a25295628a457993990c86000a08ec1a90d3e1a8413e87b917ba32ec08e835306ae32b413d854100a21da42919399028909ee3cc844d0cc209ec2a8414599ca27744ec8add0446190c02c411d997609f45ee822d15ba06a434f86a10f721cc416f80df19ca016492992610a46149c433885f10ca1da4671889b236223ec180844d028a18fc66b962105ea088c92785a3023a470a180c6c32ce6154216fc477058711cc02e41a984fa1d3c3a887230e9a1c840d48bdd15ba32b46718cbb06ae0b7c672890f02662d6402c8ff70f6a0b0c43387f110ba0c040e08477199601ec074430186ae065497992770166105c04e844e85bf06a465d827d17ba1c8c65683570e42338c56e82c78a4e494a0d4c72304fa06a416994aa847735fc6be9383180d06a613e823b007606a4429885f10b2232c39080590006497c579962d245908ee0d4885310be1c8c3a8874f04fa243c05d82df00b20b4c92f41a98e421c8c3a8874f0e1209f411d81a9121e04cc16f82d31fee0bbc67f82a1058d0bc64fb8b68858f243c09982ce84771c8c3a8827d04760b1c16fc1330cd50b1e13e823b0d42149439087230ea21c243c782d302663fdc1778cff058e0b7cae78b6885df2dd408c8bfa85bf0a84130830684771c84391870904fa08eca558d331afa0b1c8cb91891a0906a66bf8df11a9a34dc6169341232e347c1509211026606a45d242c786b64d04615423b8f1e1ee425884c51c52233c43488c3236209f43db96011b6e0b1c161421f8996131c24e823b0f6e087c1c38863108e4a7c29180df0f721da405382ef24220b7c68980db2b0e34f2177d29f0a4608ec3db838710ce226c34f827d1666149c5d19531082e109c43e8b9685bf037c10f929f0a461ee43b480a7093a08ec3db838710c6211c13e921105e2149c16f8d4b05de347216fc69f05be54c2178cbfb17da0bbe187958685bf1ee4350842d0aa2558c226421f84fa087c13e82d386aa0d845fd42c7957e0c3cac786c524ea2f2c1298d5b17fd0b0e5ee841d19590af611e86e92b9902be0a580ae83ff1e440ff41fd876e07f20fcd16f03f10ae65428af6851f281421741ef8f0a07ba142c0cb223509d6012859c803b0dbc00e41278dee049a0bdc58b02f5094627889828453091c114424d91560b72000c6b9000108c611887e6844b040c4bf420b850629020ffc78f0a2107f63a9852e83f30ac432641ef8f22202a0f5d28d1f1d075610e8428835b169cace41a18be612920bdc5930601059657f8dad1e8a357a0a1c223251635b2095c95f085504461bd82ef05e204aa06fc63d005500ee4a6803a818f4a84255403ba01619b40fe402b856600560f5863b0c6a0a3414780c70f7e00540288023088a11040b2803b0d4e09b4015801701be1e5c2a094f70f3a13041d040df802a09b41298023098a0eac1e18f6702860b4a01dc1eb0c7618d414680c70f7e008c26285df0dba565442283ab078500ae01580c7088a110435380de805707ac22084390c7618d4142828f018e1efc01181110b2a519c15c825302860aec1d083ab12be00ec015824d29ee06840f5828d002a031c01184c50d4e182c1c594930d7641cc34781d48287188452b8f7915aa4f6c9c8411183d618ec31a80c70f7e0144011854107564eaa06fcbd1051e0a14146905120b640ac7ea88a3209d031e0f580150046131406f80c71502) (ReplayFast.packedGroup 6 0x53411d4021802e00840418544817b217c42988670fe223f495c80bd25350246b3c814b0d8a063497e806300860242017c32109a204fc11984ad297600ba121c6dd040108ee89b8896846300d4af940db9abe036c18d9679171508b6278818a81cb212443888eb10ee1fa4436916b0b5219241c193e527ce596407293208453046407c421f9ffe3fc47fe95f7200d080eb7782b50841039e01280e683fb10bc840873f20fd07b652490ae83c302a407041d986d2090a0b3c26322464a12056c1670159073618d90588397417c0dc8a3d0afa18a20e4c5e709b21baa0e1c03b0d322a020dcc03d1fa906c60cb9050835318042a34197886a3e3c205840508960994298843f032e4174830905b203a415412385c30832189c82b41978f023e3a0c9c1b301f10646327861e82e7093426b8095059a1f420b8c0370e0505b635a85cf0bae1c120afc5f30d821c1208ec4e3252103de2fe8676817b181404b803500fe1f143eb87db22d6234405e82af2b0503c61b4964081d315641a640e782fe2af2045c05901162df2067cb33174a2e8c1638b7c811734c45cb402787aa009c04584ef019e131406c83532c02000a045c0270116039c2ef86f30e5203641a98b3316fa0164925863f03f9039e01380e70ace1ee401b86ff0d8249442aa920081cf009c04583d501b20d4c01b811d019e521407b85df01ce148c3ae863f01d2492c5dd40e987aa033c94e80d881cf037c068c0370e69009e01b80230f725c0c3b180d10a461c043628027048a1ca401d80d906a6016400191bd24a6230c6be8cbb1a0a214c1b593411a65034601b87b90e021b14b818de505e60f5407380f503d9022e07480d107aa022c239800281171ee401b80230116480469a86fd0e3a1c7c2bf40e98e5257a407484e101e2057c604813f098a056c7a1823101a62f320afc4c500f61ca406c835302be219c3f8879b11fa080c7e58bc682bf0e0492f831b17c503c607480d906a603c41ea82c281e303a42b383d509c2131406c8353006e0464078815f06221954118813b027e341c3d281e10e69057e06c8353098a03a4078865525b503c603d8fcb0636080c96d40e9898a01ec1ea87292bd203641a9811d01e2033c18d96272225039e01b87b90a7e14043b140d181ce156c1ea80d906a61354b0080cf0e5257a482c80df09aa01ec01b86d30e62034439a87030a46177c2af88c7110a0fac34b90a281cf156c1ea80d906a61354b0080cf0e5200dc3dc8c0f09aa056c69d81732cbe039a068c0df01b20d4c01b87350a46157c46388c50ff646b40af816c819f35fc08e8729007603c426280df01b20d4c0b8819100b2065469d87b30a5a230c46288c90e7203440678853235a44ec0a280e91afa02dc293871b0a1649e40c9839128220924986419181be00dc0c8417180b2037c01b873501be00dc0b88191865234ca0b8c523098a34ec46188530f66047407880df01b20d4c1bb8195039a038c499813b028a35f48cb93410542599c6824145806e1ee4122411d8e52301c08e84c5113e036208ec729007603c406c835318363034563811d0e5203641a981451086217c92f8c3a828b1ca4078803702e20c3c0a241718e5213a461a80d906d62ff407880372b0e05165f786c5285a099c8b4411d898a2cdc03d831b0702218c3fd82e102e103c606f80370e6a0364078875d0d821d5431780df006e0a0421f85bb28e6166a078c4c501be03641a980371e42148c07885df24a103c63bd884c81bb00dc3dc87630af2215206cc03701be1be205cc7b501b9022e29f847880a32e145c18aa7168225cc4bb8b730f66050201bc6a104fa1ee40d4811d006e022c3b08051017209eca55405181161d8402886a103521ee401b844d113203c4360849f0f32047434f827d01b2439c16740d98d821b0c0a290d120b241bc29186d3022604cc11291e7198a056c21f90bd2196036486384872192436402c80030cae48e48db83f9180e00340e4414581ea10fc0a28cc501b2036c04791d681b30f5406c414581ea062cb3d808301b603664728a388117014435081a90f7200dc226889901e21b0c360849f0f32047434f827d0ed20d4c04580f501b2062cb3d808301b623941d78a5481b303d408991e7198a064406c962d061e070a06cc0d9061e347c68e88b517d903665798d7f047646b4462922d00b1022e0d48037113203c43dc876906a609f402886a1089a1b0c3608799023a1a7c345905901b2022c08991e7198a06440a28d7d1a0a4b441b58d32828b1a840d4803711321ee422686c104fa04743cc86c300a203c43b4905901b2022c34f91e7198a06441a981452472000a0c8c51d04aa010c454414584fa04740d487b9006e11343618051113203c43b490590322000c1b5821e811709f408e81a90f7200dc3cc844d0d86014444c80f10ed2416406c849f0d42051404541919bd2379c2938c288117062c36186c120b6064400b808b008a436451d8a368323062cb3d8a3722ba4ffc51d414583521ee401b844d0d3e1a8418040d986a604cc458831f21e63fd4460811905e2218c5d088472b0e0dac1774051835200dc44c87b9089a1b0c24f879904fa014429f890f026606c47fa8477013a11cc8ac87fd147502e613d82d280a306a43dc80370f3209f401380f5116100de34f86a10f72150411180b90a46))))) (q (q (q (ReplayFast.packedGroup 6 0x1466a802f19d22b7402c823702b61ba44878bd923fe148c9398b0510ce18943f8889b234a11cc05b8cc90c8a0354890845d125a492a017cadd00b208dc05e80050222051407889cf1992191406a802f02b61ba45ec91ff24e6492c4f385a510ce02dc05a87f110ba226c890926f08ba50bc3eb9171033614a4a73402f95ba04440788cc901aa016432289cf13a6051436987b5046e0dd47d48b551456297c1cc86692c3e144c431886710be01dc03a85e50bc2188c453889b24de026401793e122ca1c3435888d281e304443698add00b202f400287ff01e22d5c0b78d3112422d441a9829107fa2d6caec8157047e547c341810b0cc903c60888059017a1ba40788add017a001466b816f1a620c5c13b40f1817a1ba402c814515ba179c088823701e2051c4908bdb06ca4964626414795ba33645238bde828b04443698add00b202f40028db319be1ffc0b7892116c634940788cf0828353545804129a9aa0ff2088c473017903c612084e322be4a94aff8c670042164404481ab12cd02f656e8cbb19ca08e402c87b3044602f46759289005a2f7457a8a2b06a61e5408885231aa60be407880330aad02f602c82230c8e339411c812919d25194b028ccb011e02f400e8bdc817b04a4674946500b2088c3238ce504725814665808f13b2277465d87b3028a02f41ab8cad028e07140a04147811e177205ec6470472581478380d32c02497c7c89259151a015437185e10bca02f49af4145844601646728647047204a4674960519763c1c06989d913ba0d4c1b5960124be496465688670dc617842f2820926be229402980bc825332ec67280d90e520d4c5ee925319ca037c944852719d605146714125a3a20254b814111a37a230c8d888cb119e191c92094c30f663cc40fb91c3123200d4a27832b065a0fdc10c811102c21b64191914528fd047629d81a503e2146c313844e822f191c11b87b5070e29ec92c885f0b4604941974109acc2023c0a5877f00d649d43c3879704da177c2fd925906a61712061c35301b23e9c3938f00815350a49a5409d807e3e3a042c08523c9009e65f89ed1e8602e411140058a7e027431e80271532017405480050ae211cc23b853d0526030c0648109157a0ac483a8e81141e0b3c66541098152027431e80271532017414980c90186051c05987bb023a581c0028571098a1a2c96a847301b214f40848abd056257140c290751d0249d4507858f059e3372084c109022e360caaf89ad1095045e3da81172abe4adcad692191571045e58b8c7d0c6d042608481171bfe51a4a3588670d661fc464692b9163904266358d8915f235d46cc80d312d60ecc35987ee8153009cb0380050ae218f496a87bb153211cc23b80d909f202a406180c90a0a04a408481f3021d04a68728109098502a604e863d004e2a64149805d92ca0a0c22740058f7615d41069291004e18f43b4871d0e3e4b5474d8a992732581c2398477013a036429e805d09fe00141398c75140e0f2cad894c505b90176013960701b2126a013c28d004d00a68ac9000804f1eec0148027121e0474239805d2bde01945d5405d8052009c0328473013a47dc3dd929104820d4c29e87631b220f4c145844f132e145c00c80a90aee080402e4065a40a49d4053920080c700dc42a402781a23d3429e835308ee11cc05d81330dca104445888bb1fea0e043da80271e6e09340e48b96805311dc09483530f7614f403187631b221cd4391871d013a11cc87282c104ce09941458281089e5564014878d09324eac11d806480c702740948037102a08cc3dd87510aa614f40ef825500c601bc1ca88bb048251ea12ac1290f761d4472e424daa6e33a211dd1f5072a34346f1875a84671eec3a885530a7a331413141df825200dc9d541298f7604a41068157029615d40ef80d109f1077e3dd8129041a15d4206840101ba11d4181826103be57bc1db41df8f7616ec318412982520c24053809d0f76098431882670b7504a636786cd0d8a480412983530a7a097c11985b10b7208ec1268255025202ec0ef8adf01a6191c48c883123621fc442f80ed24be01cc7a18477116e29b47d44255849a0904ae2424d8d9e097c11992010b7216c41a987bb0a7a04cc94884ed03020f4481480590446091657f8aa51abd08ee90082330b7216c42d0825f0d9e0d4c11d87bb0a7a1cc4099878d04824a44276818108e60f4407081cf072a0a042db81f983f20e94828423b8d8a14f4132936d025210444588aa5044508ce90086c50d921aa20fcc87111d640acb2c905e8223191c069837b02220bb20dbc0b3036e153c13783d683a72a945c34193a00a0b64856409384d6417201fc0730362024c7fa803f081e0acc1ea905f0b560e94436886f10f2237c047826504d6407482e85c323b21b4c1fc90532322127422a409387aa01cc0d8808f03265a4c4368879010e16ac207905907f2414c04982652039024e2449057012617a407741938566417a049c04300e606c482b8fd501de570c049819282e72c5c0b98d82831b10fc16e4173846e49741c0413f848213bc3de88d91b66057c010813f254a1ad401882dd031608940b98cea827f090427786e9011204fc62281f8827f090427787bd02be00a409f86b50062243c3748db3031a45bc22384372b9609ac0e9418d8dd21e3209fc4ef096e) (ReplayFast.packedGroup 6 0x15c83282c9207d019e21782c92079018e2008015830200bc00a804b2b7248ac95982b5046a01242c4911f04da085c0bc802500ce45f40f78559000a13ca00ac01504ce044400a8025198a035427780df02b216ec09b80f100c61db43f2826281e303c405081c881e30a2c02380f08393037c3c6802f06e2072414990f7020610cc0fa4137802a035427780df0222056450b84e9004a0ca405081c90206155c88d899f026e25f20e4c02f223e2424b774137842e56340748497026d056627780df09d20094662878d0de200dc97191a304c6484414394f5008e267c4be958d026f037c0d784632acd035600a8025198a04dc0a086a7093613cc13194a701aa304a09bc11100b2131409b8159000a0dac2798c1303534eac0b24159802a04dc14685bb05022f440128cc50f1a04440bc8fa120c20dc49d5815903de13cc3df89b30ce645f48c08b35224625f42a0958c82b304447d08281004a33143c68015030205e40ad802f06e24eac3bf81ef0ce6056417f81eb034a059e4a08057211105660b392852a0a05644be4137822200940d48005026d06a6012816f0206446c3c68111002a037c2dd829303524b74b0a843303ea464a0d4c025026f3e84a4c41058b6e0412088c181095e00560c0802f022200548148095026d00560c0826d035204440c0817f28ce1ab4a1680150392155a088c11126c602540bc819f0352519c35692750f0e1e3c17d81f906d61d920fcc11126c606a4a3386ad012a05fc01291ff285a3e842ab90730393056474b41a9a6c605e40cf8103004a59e433380df22361ab44cf957508d225f20cfc06b267904460c0826d012a06040ad802f03d6447c0d2828d031e04420c6c4672b1104de0f581a507b604da0acc4732b1904de3e894e1059a40fa088d02112810416b0c81f8801f003c1d140c98a12282c28b894680ef09fc95f95a70c5e59a202ec3f503350126012817f17cd00f623992ca801f21dc3f4803d001d008602481e100ee04a41368021005e062c02e868b098a0f54952814d0ce200ec136804920521a9c25994f72d021af410c948701924534337962d01ae0c740ac869a80bb0f549528479029a19c406f826d009202640b7817f020640a409b911b096653dc233848504320d1c22687bf0a7258c4149402187aa13cc50d401587aa001400a8105052601741ea85330ace15ac2398241000a4a94454802103ca0ab49c3818d120a172c368815502dd017608282930092113c02e941b254a4bb2082c105088e0442082c077020a0a12088c24100ee0124088804708e61ba455e4111889e112414940778dd200140f0807702220a3a024c0f303c2004c02480050dd21a9c088c02f188649942f38c41181e0d9c6cd40498026044421f80df001201247d1411187aa03cc00981e1022200bc26285b90d5219f428a82eb02b30724a9f41118b724d9401786ed25f23d642fb821281e70f5402594a101e3155c0b7408b81be11e422f819b079206a203ec02f0d4e064c82e40718802159c2b78571073a001427784e100fa08cc0388c772566457405d84730b1a022c02c8fa32ac2088c53d80f2811713bc01780051f4610bc1b8808b2a7a541419f8a2d04b1022e8ac80f1200501f622185710ade1104200807109de08cc00f84e10da600bc00280170032006c2398435075a148407087f7011605645e4822712b6090c8d78df529225444a9e83410b4601f45b383cd121a23e2045c5670ade110420084ef000a08cc038801b075a11cc29084e10fee10d40178a3f0406051c3ba82db072e03c403d808a81e336cc8ac837c80e313bc11985670ae2110cb6084bd033e01c427782330ade00bc0028473075a1484506820080e3159c22184bd033e083c0f89281080215bc959915d022211ccac980f100e108ce2b38571088604cc02584730675086606f819a841b350c6af42099b1a131c6d9415d81a614b2079caf316fa35ec3098d6c81c7038c1ff815d01e6129a0f9c43f082907b67ab8d3a80a32a04a8d8db700a1078e976861c83c3025404c41df89d6463a0e4c5e700b10356002853901a9069699590508337078c23c416fa23e00ba0b0c07709f9055e017812f2896051ca688198828f07b482f40d581aa1dca0a2c5232bf5050600284ef0d4d04fe428832482530b3c0174121840200ba088c23f0b79042e037846d03c103c60178b3504010356213847880cf019c13140bd81b20264a4b92bd0b9a12a4337409993fa00ba03bc0050d4d00be65d802f08ee02f2017cadd017a001402c807701aa1ba4239802f16ae04a4698402f817a00bc67480d5110211cc04c807715ba03c41ac810b0c265354657410b817a535465540f1817a2b7402c80770f6a01ec2398d3115ea219c3f889c481ab044405e80050241026605e8005013211cc66f409995ba01640178ce900ee02f4002813f16c6026403d87b5046e0354698861325ea0efc67883b12ad609da04cc0bd15ba0014239888119be184c678407780ee04446644077817a001402c87b515ba08dc32280d500ee197c47f89010fe221a40758af501660d4c54e91fe80ef01dc5aa89cf13a602f40028cd5005e01643da8add01322bd40a091fe8133035432287b5046e0dd4433885f10ca1fc444d88fb224211748e980750b82189431193190bd61c2c46e83b910f21adc1de4077817a)) (q (ReplayFast.packedGroup 6 0x76c238847e827700141179290826f59f401b92d682630dc49d284a8824f012c481411f88e6291208ec4c50dba0292085c0fb082a176c90a844f23ae042c90f8c6703b2274207dc151251d03ce2388d6c81df269c93685db2a0e12cc0ea82270ae2066c41184e90ad103a6376803713e1028677f87b30a5a09a4ac04043851603640048125090205f40128043010609ac07785c700822af4305847308ce10f420380a120d9039e021802f0106016c4fa81010262447a048c26b02fa07ec00480df02e247440488703103a039c14980e102fa009400480430106016c2e38bf7020203a45b840e7804a156408f837081c72dbc549815d0cb103862408a4a81ab148c21140cf8b1e016205bc6230c4a095c98c40b5a8460e5203fc52b016a0d7c03f40b58f66034c1bd852b26a201fc0fb935d1186065405b80b501c6201a03fc64701a65bd40fb8f31245a188c01a88c323620a7c14e8055221653ec03f40c98d8a3db42c28650808f037c30b8047052502ae82c80091fe9029601792250012026203bc235045901b60819455102e495200dc403012a10fc03b806d1bca387409080990816062c13385b3005e1dd400d87a52a3e1b1410e815327ae4e8c2a5847880370d4c6f2934f22ba03d400d9059133a0afc49b87bd06d2033c55640779c3a01b4017807700f3067482c40779c3a102c090806d07e209c40c58a0680db387436e81210886099c205802f01be026488c8775028e0a0421a843f22da080c2d6806d0b521cf410f862d05b2239c26690552a063f52036d009204e3fa4848909b048e01541c8850e80d303643dc836b10fd018e2fe80951bca5c0c13585df2a42068415187990f4600bc0318a8100d201b426a9059136e582c18d82890c8e2b3a036c06d06361a4415c8f9880db41647c784cf00f62c6a034c0691c0e364c26781cc80d3135482c89b706360a2457c406380c62eec5d78b8500d22f0a031caad00c62efc5c18b4b06c609a2031caad00c62d3c5a08b4900d30d8c263960080c72a048cf94af12021a4410d886906c6497a011c05915de31846b28691295d0066135802f012a02640049225005617f406c8db300460174794815b004a5a2c8ff957f1f22013c00c405d8bfa099c13595210f4a01b4abf404981e600ae01582d721020f947cf402b9f220f942174019831e25040fe4015a1c620348988d94801f0a64964829b01a6191c5864009802a00ac00780190266002427a84b503ba119c23c4019805600640128cc5001206342e985db0b9e01242338250809313cc1e3847880570fd4004401980120fd423c8025198a0024afe800f001214344be802502fe1e4c66280df0056006409381ff0a6d00ae06a96470a8d00660bf8025131a25f43c9807902f200bc149911f068602ac0cf94f30b2e163400c400f801e002400a80df07ea017423c8467019604cc0bf898c802b00241fa8009002a009455d893d0ae215bc002802b001e032c2398069019100560048abb0266138ca6d400f80120fbcadc8589001e2aec1e7400f887e00241f78441056a012c052844328b200bc21a8e2d08ce012460c813301f64b1c08e82d12026507c541807b1ccd00260048133001e0da40e881db06de002400a8063021e025435391a329ea22cc49e86d30de20384131406380c600249b880ff0c4e08cc3434063801e0da40d98009002a0a349148281051600bc089818f0b6e018c8308077054253cc331905b2056039c09b90db1fda1a3c478413781ce1c5c86d40e79f1e16dc82f94e101ca3f5203bca01034a06f404b902a80c700240198557026a03fc07a96671e9901465558efe802b103c097400f805e018c88f8103280600bc031911f02060024089800f01ce099c00a8137127a155c019815900a2519c27c951f2aad0146017911f0056099c0888077064e16b41378523098a159cb7b813b00a2489c001415984ce532209bc02f00c6447c0818009001e00ac0738267002a044414182b501e244b409b955721ee464c2cc858d0c82078c27a4137820600ac133811101e20024a90882509ed044614987d3102e4d22078c23f0506082c2cc93ee81cf00bc031911f04da10cc15a8103001200ac2dd80e708fa559400c829281cf00bc031911f056a00ac2dd826d0866040c06582930aae006600b801903ea098a031c009012a04cc49e942908ae1a9c8d186d30de250cc087826301c20a1c15a803300c5038680780330096018e7c7905d20a65c3c8284015801204ca007c01d0265002600494c90029002600a800f04a6018c27682b3030213140048067889e105c2388066801300540078009004a33143c684ed08e2039c070897d01aa0cf448440d586d614e4b64406780b2088c8808b091556373a007c17f002a0094662878d02f2073c23880e08013005403180250f1a139c276818102b600bc1338067223e0bdc159961905260f5401780d5001e114c00484a903c605ec969400f886e003c84081671f3d003e16b842f1f22419c838800f1fad0356b0c83d51f1e03c421b80d51fa903c622781e32835019e0c0801500c6009466282b302fe0a4c13384f109da05e46dd92f909361f5413180670aae209c238958c80cf0accb0c83d502b600bc94292d5086e044403380f11fa9044604e8f9105923e32078d61900ce0356828905f001e4152033c0671282) (q (ReplayFast.packedGroup 6 0x343c32f865d006a01cc0b586e3010a1d0c5e2400f85660074005802708ae003c056c4c501431a9c052400f804e032c159803f08ee070c82c801d00160a4c137822304da094c238800f2362217c7639580804f0acc00580271e9a00fa013c2b3005e002c05d801d04da088c1298027156a030456f80d30c8e0a7c41891b111961fc447a80eb01da02cc149826f08e211dc230805116fe18343d9856305ea08c40e2824a804f0acc00e800b0266009c7fa4085a0de3e44217907120d63f5c01c95f109161b8c0e940399f2205ac835400b803a00e420781a309da1314005815b07aa09b4111802f0012014c052896923ea0b3cb0c81151b764be424d867d0e622c7c12f80850506477405082d51a6e44347c08ff915560202050d071085e57448164085805e0024167840f0a9e15ec03bc139202e137203ac02f06260c7477e8c3880d300bc621831304ed00e6034801d0cf2002c0ad83d52c32023c3cf826d082a088c9d582e903ca01d40598283007201dc9cd8471062901de01780151886182c5608fa7063a525c0698c0b26b900e68378f91085e41c4835902d00721b8cb85829710ee02040c3813e80eb00bc047826d082a0ec412982230cf2153c137860d001a11c40078831113601d46bb8361184d01d618e8142801b41bc2179071001a3f5a034c01d0cf2598402580690d4e155c97c80850f1a110c9694069892a00ba005c00b080200fc0ad813c80a70024262802f014a4d9c167400b803a01a401f841504463e3c0ad83d5209e417482f826d2c3241447b38b6d0102140c245894103ca034c43b86470cae002c02981c315961fa407581b7258501a60ad801d209e41742218fd5007e3e3c01a83ed086a10fc829905520b6247c9bf401d803a00fc0348223011a023c132840f0e060a04145807306a6101403a807710721e9430c810729a20da42078703107219f40b886d307aa053c0d78437095205ea03bca8115262dbc32c80d30f6646fc134852308e2113c246874080eb0074034803f03be023c07a4069803a00fc0398353011e088c23b8067abbe034c0508ade803b01d400e800900ce03746ce80370f2e1b14034812080cf01d4398828b05020074004911900ee1314002822300ce014203bc3d520be40ac302840112624142033c26d04a6056c03b84012c32056c1118009098a00bc002835307aa02b43b08066815b13ec3ba805901022aac5528d7e80ef100409e401d80ea0074140828b000a0d4c0b8807704da094c11180ad15be577c77f80510c8e034c5469580815b1cc41ea8f8f20be40ac7ea82490c0a025c01a893120a20fb40998f8f20a6015c1c78fd5006a41640b48ff5034a02b4053903880ef01d40b8836b05020a2c398815b031609b403b80fd082a48549d585db18ce22da07ec17103160fb402588830aae0ea432593aa80ef0f547c7905f20563f541248605006a025c498905107da012c31390530aae415c1c78057207203f43e2407580ea01dc11184eb01f7131404dc35302b101de03b841504da48542ed8f67013603ec099836918ce475a07dc09b00ea5a8c092828b00ee09b420a8f670f321e8c07d81c304460ec4381835307aa05a40268aad08e20e9c18a867d06d2042c2918119154a25dc5c18b8912e601fc5974119955a034c5ce96af1775026e03a96a3024a00bc03b826d082a3d9c3cc87a30d8a03ec0e1822307621c0c345835307aa056c0c586990296044c4108841107e226c431928b070e11c46b98a2315e235d46bc8c05143e01fa03bc075051600bc23b822300ee026c025814681370fb445787030b7201dc369835302d22ab408c94c70136584c0cc411982d22ab488c83ed06a6026c84f8f99125a420a04dca87154a54a203ac281051600bc1a983d508ee01d426284012c32088c04d8051205602ac7ea813d20a2025c114405195be0144aef409bac320024262801507aa056c6dd813d0eea13ec02c808104d22aac6bf407588ee0a04145802f06a6046411181bd0d4e0f54136825303860054108813100ea2b7caef8eff06365604555407584220dec2db96191f1e417482f902b20b23f548289061012e18140b1838d0396048c10290470db61ccc323886d00ea034c2df809b086106f6145811904da10547b3822300de11dc3df801506a6062c34c88a906e2052c54d85590876441c1e0846b2856113c10885231b064a7c70c8269164504661f68477051600bc1a9811904da094c11181bd0d4e189c8438211026206ec56f8b652bbe3bfc18d8aab26760a9a0ddcf8f20ba416482981bb20ad06f61a9816902621a9c1084131955a034c5de8bc125be2e1a08cc15b03161a643538627210e084408c8523026106967c7905d20b23f5483092cd20a5068611181598006056402c413dac320f541fa813c82a73e3c82c8ff520ae0a940a99052833f4eac09ecf8f20a6204c828411983e63e6c7f190a50c12421205bc0090ace07c2016c059172200b455681191585000602c864706f21e9c19a8b791432340450e9007200a3fbc09e8001016d0676145800506e20a043538fa1064e42bc8409037103e3fa209dc009087e04ea0cac37119de262a0c6c6a901b21aaa0bfc2e113da32fc7a28f4282f7429483d94ed204905e685587c32069059e1ae8a5c8173016456180b918050566555845a82a70fb48f041478266) (ReplayFast.packedGroup 6 0x940c0817702fa0224041826b06e206ac00e873b0275007604f8a54802f009400a818102ee05f4089808904ca088c041800704d601cc01780df003a0084070805b01ce27d408080170692003403a8d508043088c1a98281002d00760c08177060a49d4b5f806b056e1e5c0938a54802f005c00e905d07c606c200ec9d71ef22b543d984d304d2360a00bc0ab204640cc4eb8f7915aa0a542964015805e005c00480150036025400e80b9004201260249224804300bc00b8009002a006c00e94e5000e22a405780250446099c06f83530516066c2918020809b422c8198ca31fc10086004801b29ca02e466293d72a3e275c7bc8ad5253e5b34555401d802a006c00380df012a063c00b80091152056c00e81e5015e067a00ec015000e099c04a9467005e005c004801d2aae4894a8f8212803b005c0128007002a00ec3d7822300b2191c2ef83530cbe496447f8d65119637242b24015802e0024003801509562ec431394b904d9005600b8009000e037c0ad826d002a001412081e5003a392c05f4015800e0164111864704da094c0178017001222a40128113004202cc60f8bf91672263c8ee82a1042209bc345829b105a20fc17193a7002a0c746e44021802e001c017800904461ebc1a9808704225284140828b04da009406f86a70936331439880a704c645f408282130029005e003802f02b6062c26280c1002e006c0f0809528ce088c133828b024222fc0268671004201bc2d684f3285a0b04757836b011501be39b94e080431dd400a901d2752414200bc18b005e001c062826d002e014c05a89a70041005e062826d044603044b491f50316001c01780df051613cc0a680172052066c03789a70bb612cc07795fd1d1a16ec2f18384802f001c15e91f501ba035c95992d7002e15349c340d788f249a421f82032c5a0b2c02c8c9501ad0376353837102420cfc21f81750952080a062c0c103161314003802f00b2088c0b2801580b24e9c00a8aab160d005602c93a7063a0052060c18b12d2001c0a0824126da04840c2841b02924e1a05dc0590c8e4964a618d6481733e3c0e3905081671ebc837904f20d61b8c04340af84824a9450a40a3a0ba3e3c1f09052813b091402c408fa0be023c830401d9b6600749d5905f20c210fc047c73d20b5023613691e11761021e02c8d6904d22c1a02ac3d920c9012e056904e807f06a402c401dac3209b47b39029033d003e11180071fea3f540df80b8800713142778003001e58045ea8422802b2aac577400da0ba2c2c0d8400bad062952003c00b04d6001a005c0150016001c1598095003a05bc1338103001a0a0c0889564801b00bc00a80070bfa0acc00d800b012a00740528267044600345b2816f020617ec2fa8293127a07d2006c16f0542063c1ea809d20be413c828901d20c200345b695090e7e4f8c069862b129e21b443986470afa1604302914711e60a7434a9357186e20b200ec007012a002c04c40158016001c08e88a9002a056c00d82b3012a063c0b781030bf6099c006801d015e4c0c2f7401d800e17f49d5401583ce0262005c007012a002c0898353000e17f400d85df05660a04145802f04ce088c00e803f15be00540028a8124b2012a00ac0070bfa2d94a90822308ee2ad456f8b7f002a0142025d58100a100fe2db818f07aa027482f905120c23f548158123203a0e3412487c301ca025c43b80552bd5007615980070036063c133815b001a002c00485fd044601649d581e503860424051400d87aa027482893b52039002e0038095005e001c2fe801b0bbe0acc0c7877505020a2c133822306f6002c27d800d299205a4588400d87aa056cb30894107f64082005c3d5013a3fd482f9051205606d47ea400780160034003803f011a099400e830d01e9007600382b3007e002c0178265081e007406c800d07aa04a405682d5200e40148008fef0b465a1c47188750096021c7fc88491f9a023c07a4087881e1c0c06c92f080970f5401782b3000e00fc00e840f0016099405682d5200a401c2d18fef20025a1c47188750e0604a433e8087024a0364025860b1ff201044248fcc815b41ac7fb906f085e0cc480f404b800e0acc005840f0e06007406c967c800f002c159801d01b200341ea822304da001c0048703015a24f48d1942904c61b14143804b018a00cc20a8293013a41748288fd5076209bc0e595f10c1a4d7c07940ad800e00340994013a0ba417c2d181ba800f0acc136800b003a03641ea8099025219f4017801309ca04dc5fb91a3092e586458f825f000e06cc25c808500ee0a4c047c0c913dd01de03b8128810b413c7c88ff7085e25bc8344007803a001c04c4013805e0acc00e8099025219f413682230016036400686d3024a05a45568013010a2ddc9bc967d082a485425c90171ecd004e0b483d5209e3e44837842f0026140c20a887710de3d9c42888df05d20c9408b85ec810b567c1b183611675009e06c800f82b201640018aab15810036005800f09e20acc0b88703025a049400e808f0f3e03dc0878f67242253d41a782831f460032007d67b0017009c159800b08ae0074056800e802b00545409581155e0aa2007c0270196009c00782230566002c22b801d07aa0a4c1378477150200540178ab515be2dfc0698647238607b441891b111961fc447a926b2bae)))) (q (q (ReplayFast.packedGroup 6 0x4004802804507c63fe2005c00100060994262800728960024052812915fa56fa000c02f06a601cc1118003000e000403388b88003000c003812f05160994135944b0da6007c005800106d2003c794883900225344381400f84ca01cc0d8809306324072000c00b0da6000c003812f06a609941358a8101be088c00781711b66005c79480011fea00b46df4017aa3e12ec014400b8006001c140828b04ca01cc06f82230016131400781b306d2055c00880e303623f54858902a8023000c0038afc801f1314001800704ca01cc111800f15fa038a007c17f0155002e1328007000609aca258073001a1c0c005836929a220e407a400b800e000c135870302e201cc006828105160994a2580df04460dc4193800b0d8a3db4a8f950f0021002e5b78659152656fc4e180d30c36382c0fb40038006003c01780070016005c00287bd048213bc37482a3183e057c092818b115208943d0855901b6413a00bc00b0446003c00b84c5003a068c013401d801e005c262800b0136088a00bc00b000e000c02c82230c8e003c01780df02b61a640c58113002e03646d98c1f1f2241c42178625010225049da8919009e015c80f882d20ca099ca5c8f67107e176c86c8703197a1a2c41040178016070c1118003001e001c06f8353002e05c406885df0a4602ea00bc28106a6002c007818b0226070c4548699024a088c001802f000e156415080150e06177c13380bb2cf2148c0ca401580b2191c345810f05ca094c41e883f2362218c48c925f15dd002e001800f005e001c132826b0112005cb3c800b000a0904277890f0dd20624092870322de307c1a8804a8017003c1328003005e001c00584c500b2036c0b2400b802e09ac1328003001e00bc0038171001619e460f804a8017005c8b784df001e09ac0b8812504ca59e4005968b11c2464c2ac400b800e003c001826b02e21c0c00b93df22de5a8c04486d3001600540958274802b09ac132837108f211bc0a2843702f5002e003800f04d605c438191a32ba5000e007800700061ef412084ef02a205b40188a5504d65392001c00f000e088c00584c5001213a400180fb023a029409480d904da2fdc8d1867d24da47148144003801e002c0178009098a09940c196790006029409480d90dee1bc48d195bf22fe4fac8c981a72a821c9c05e8469035e0552001c00f0016060c13296790112020c017800906a60a2c00a800301aa16f200ac7b906d600dc54f820080070d4c007800b0006088a005c223001e001c01780df002a01cc132826b011259e40b88703001a005c0058679009604a401d80c3158209dc16a867d1a1e0c3c8009007243e44ec104874311924ad2005d16f09be003c003828b0502007411e887b04ea23840eb80310016309200ec00f05160a0426f870302e259e409280df0ab20dc433e8327243e1c0c00393df0023001c52a949f002240cc85090790f863f82008c451003a117c008401d87c605e47f24017801e001c0218090802b003c0178007031608d425580b929ca025423c845108be0124007818b046a12ac04a8de50bf2031c34c812501be0a2c140861f0b360dc4193804d00220f947cb8f7b19463e2a008d02f123641da007c00f000a001c00b8015005e00440a08707019e4182008c017000e00bc00780050dd2307c00a826504d60074827804b00224eaa00ec0150112020c00786e90482001400b8073000e037c145828106e20c9c0d5801d22de259c9d5905f03623f543e1902a803b1ba400282651b66016403980df00224eac82f81b10c4a0e740dc819c80231ba439d9204801f003c2628017000e0054132942d007d003e00b8007002a09ac039802f01be020c1118265003a00440598679183e2fe44c78723004201040074011803a001c00b80590446191c3d7801504ca09ac039802f01be056c1a9828b0502021c108868b0042417482c81b120561b5c0cb905f0c0a3fd4b0c89b91faa004485883730f85008602c93ab274e0c74a8f8aef0726057200ec223002a020c00b800704d600bc06f817d02ee009400e80b301c2307c5fc80e7008d0076012803b002a05dc0898017000e1ebc04482650446020c1358073005e037c1a9828b0502021c108868b104652841279619003a06c47ea82e720560e0c9fa8840803b009406f93ab274e0c740f780650bfe33ca00bc01504d601cc01780830446022400b801d000a09043748021028201f404c837103562584066814105b601cc02c85e7019e05ca010c4df22de00344b380691ef22b54692864701a61e9c1348c39045648d46c1401d802e00541328223000e09ac039802f003a13140c1805b02520264029942d004245fcadf8e0f14b1016e00e84c5002a0994111800700e600bc02d8197285a008202dc28b003a131400b801504ca088c003826b00e600bc06f8a750042296402d88230335016e100847908ce562c4b0402193ae3de40ae8ad4803b005c00a8265000e09ac039802f001a007404c80ad05aa400480283e327be3fe200ec01500e6001c135800d002e0994111802f06a60a2c00e802113ae3de456a87b301a609a4b66852c80434814a8f9367042601e200ec073001a037c52a8989003a148c0cd401d93ae3de40fb8ad4802f00540448083000e00bc06f817d02ee005c002801d01c227d4353911e803b001c00a8017000a) (q (ReplayFast.packedGroup 5 0xa0400c809500de005c010c03d16c9002e008802f0012001c06f8001000605440058095023a01bc140805d01ea005a008c4c50002001400880a100220994003800300e600bc00480df00020a2c140802103623f54815905f0ace264485840219c7a2d92008c00704d600bc004800102a2008452c802300220b548028ff907b23fea011c0010ace054400380032936099400480df05160a0401192810f4a03d2011c5670f7a00141b88e9308e6113c88e80f48043001405891a327fd007e3de839e803b078400cc26d205211cc8724017a0a23fd4815905f20c245ec00ac567011d0046217805520dd002e136926d205100060018007001600047d488b88003002c00082230006001c01780150022006c029826d176252e431380e90131004600884ab0172025401580508023131408e805100210056017800b0002088c001800706a60a2c00a801b04da094c27e8bb1011a52e49b38627042205a4098401581be13f425594e50172177c0cd8adf16fe043455a40119f1e41741f39050801700041118003000e002c00880d9002a01646d98017005e0d8c6b28aef041a2aaa00bd04f0072007a00ac011001600041118003000e00bc00e8013002a006c04a82670506539405c911f127e0062008c00b0002000c54080df0446001c1a9828b0502004400a8f29003e417c7c78fd5205605a401a8605002e177c00d809520a241844a7873d0175005e369826d0e063d9ca508016802b037c00985df0036539405c819b0cb22a4c0868b6e802709b47b38bb080230d4c005800100062a041118007003a0164008800b0002001c001822306a600bc00e801f02d2044c09286d31502037c13681710e06005415091e12cce45f410a80ff25c6156400980330269007e02c8aa9154a2de200ec06304da1c0c5d884ab01d252e2005c0010446000c262802f0012002c08e80a5025209b433e801d2ab6063200ec4c5014a0024094867d026e1bc408e826d01b2037c7b6801d003e12e406584c5014a00241498bf700ed007e0038db300b22a0460f93fd085e3fdc3a2838d06662aa44bd807e803b002409482fd098a029433e8137023a036406f800720524394a7b846717ee553c44c8077068e19fc1494017a0523ca4828905d135e414a008c5df2a424964011400b80020d4c26281a08003088c001800700e609ac13280010022002c017801712ba413c82c800d2a3e580c1b1836112b2115c0f4401795be2dfc55a8b6501a6547c5d6852c80230004003800329360994135944b01b2002c381802f002e04a402580112b7e307c36284c90f49005e00380a8802301cc00687030252012cadf82d51302) (ReplayFast.packedGroup 4 0x53443e683692b2645642288ffb07763fba009c0df000a36cc5c58d5f06360046249808e801b413c82d874320bd002e00082230006001c005801b005e0044009800d176209b4a5c862701d201e416d877507d2007c82e400d800e000c000800b005e0044009801b00e60994a87800d16ca549400c812f04b610fc078806c8033000c00080050016001c008801304ca006c039800d003a006404c401d8b72046a00cc003000e512c132800b2a1e000401780110026006c039800d16ca5494022949b05760b14030805f07e6037c145936706d2059c1088079032628cc2b683dd0fb23f6c0e08ffa8027006c151870327be004a008c00b0032014c005801b000600040178019003a09b400286a70012001c1118353003e0044051401f8eea2b7c55a81930bce2a9403d8b86803b002400286a70402110c00380df073a01cca4d80452a1e06c402f806116ca0aec2b88166803300bc005801b002f000400180070f7a054400b826d24da01c200bc00928960994a4d8045279e10244c084a280232554936811f1ecd002e0008003000e00bc00580110956539405c8021012a001c06f80010f7a0a8c0a881251bca17e4b0b83c30442117c1408190802301cc135800d14aa007c010400b800e00040048011003a002c008802f0012001c06f80010006))) (q (ReplayFast.packedGroup 3 0x1ef40af86d320a206c400d80730e06574c07481ba801f025c42480f910da06cc8b5850706e100260038003098a003c0528161000e037c007811d098a029400481290cfa04dcb0c800b0002001400181510de2125ca638207016e004cadf955b09b5004e0d980071eda576c0648b010109003e00380df000200140058db30006003c3538fa90029003e007801b002e00ba007c2810516001c06f800b0006003c7d490511faa40ac82f80970b5603e40d988ba801f00bc004828b1372000400383530016088c00180130de202740008151000e025400291a32ba62fdc3de86d30016000ca258265001e3ca41748839035a) (q (ReplayFast.packedGroup 2 0x3ea482f86250c4600242ad828b05023f54815800f20a206c400d807304da0044a5080e926ce054a008c0df000a00446d940138012001c06f8001000a002c6d9800305463ca4009800d89260032009c007000200240a8800300160a8c7948059000a36cc06f905f0c4a004c311828b05023f54007902a8027) (ReplayFast.packedGroup 1 0x18007000200140058db301be004c7d4800d000e002c02c8001000a36cc06f80030026)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35522 : (runProg 6 (evenMask 217) (s35522,get4 s35522 0) p35522).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1_H3_R1_H1_R1_H3_R1.H1 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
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
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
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
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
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
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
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
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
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
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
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
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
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
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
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
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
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
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2520 := (m.upC 48 0 [52, 16] (by decide))
  have Z2522 := (m.upC 48 0 [56, 16] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2529 := (m.upC 48 1 [49, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2533 := (m.upC 48 1 [50, 16] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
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
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2983 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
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
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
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
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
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
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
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
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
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
  have Z3922 := (m.poolC true [26] [16, 32] 0 1 (by decide))
  have Z3923 := (m.poolC true [26] [16, 32] 1 0 (by decide))
  have Z3931 := (m.poolC true [31] [16, 32] 1 0 (by decide))
  have Z3935 := (m.poolC true [35] [16, 32] 1 0 (by decide))
  have Z3943 := (m.poolC true [38] [16, 32] 1 0 (by decide))
  have Z3954 := (m.poolC true [44] [16, 32] 0 1 (by decide))
  have Z3955 := (m.poolC true [44] [16, 32] 1 0 (by decide))
  have Z3959 := (m.poolC true [47] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4081 := (m.poolC true [11, 35] [16] 0 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4149 := (m.poolC true [13, 35] [16] 0 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4161 := (m.poolC true [13, 41] [16] 0 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4377 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4381 := (m.poolC true [25, 35] [16] 0 0 (by decide))
  have Z4382 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4383 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4393 := (m.poolC true [25, 41] [16] 0 0 (by decide))
  have Z4394 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4395 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4521 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4537 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4561 := (m.poolC true [35, 41] [16] 0 0 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4653 := (m.poolC true [41, 44] [16] 0 0 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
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
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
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
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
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
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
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
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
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
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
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
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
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
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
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
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5887 := (m.poolC false [17] [30, 46] 1 0 (by decide))
  have Z5902 := (m.poolC false [24] [30, 46] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [30, 46] 0 1 (by decide))
  have Z5930 := (m.poolC false [40] [30, 46] 0 1 (by decide))
  have Z5934 := (m.poolC false [43] [30, 46] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6171 := (m.poolC false [17, 18] [46] 0 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6175 := (m.poolC false [17, 20] [46] 0 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6189 := (m.poolC false [17, 29] [30] 0 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6191 := (m.poolC false [17, 29] [46] 0 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6263 := (m.poolC false [18, 36] [46] 0 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6271 := (m.poolC false [18, 40] [46] 0 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6275 := (m.poolC false [18, 43] [46] 0 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6315 := (m.poolC false [20, 34] [46] 0 0 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6415 := (m.poolC false [24, 34] [46] 0 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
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
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  intro h18 h42 h82 h84 h86 h88 h90 h92 h102 h104 h106
  have u18 := negOk (f:=f) (i:=18) (fun eq => h18 ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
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
  have u20 := (R u84 Z970 84)
  have u22 := (R u86 Z1076 86)
  have u24 := (R u88 Z1182 88)
  have u87 := (R u88 (R u86 (R u84 Z1209 84) 86) 88)
  have u96 := (R u88 (R u86 (R u84 Z1219 84) 86) 88)
  have u72 := (R u88 (R u86 (R u84 Z1220 84) 86) 88)
  have u120 := (R u88 (R u86 (R u84 Z1221 84) 86) 88)
  have u38 := (R u102 Z1924 102)
  have u40 := (R u104 Z2030 104)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s35522 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3452,(R (R Z7048 u18 18) u82 82),(R u1 Z3 1)⟩,⟨(R u15 Z734 15),Z4452,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u104 Z1855 104),Z5137,(R u104 Z1855 104),(R u104 Z1855 104)⟩,⟨Z2700,(R (R (R Z5851 u42 42) u106 106) u120 120),Z2700,Z2700⟩⟩,⟨⟨(R Z167 u20 20),Z3649,(R (R Z7256 u18 18) u82 82),(R Z167 u20 20)⟩,⟨(R u88 (R u86 Z1104 86) 88),Z4690,(R u88 (R u86 Z1104 86) 88),(R u88 (R u86 Z1104 86) 88)⟩,⟨Z2102,(R (R (R Z5488 u42 42) u87 87) u106 106),Z2102,Z2102⟩,⟨(R u113 Z2953 113),Z6152,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u65 Z437 65),Z3832,Z7736,(R u65 Z437 65)⟩,⟨Z1383,(R Z4862 u72 72),Z1383,Z1383⟩,⟨Z2300,(R Z5598 u96 96),Z2300,Z2300⟩,⟨(R Z3120 u92 92),(R Z6460 u92 92),(R Z3120 u92 92),(R Z3120 u92 92)⟩⟩,⟨⟨Z606,Z4092,Z606,Z606⟩,⟨(R Z1627 u24 24),(R Z5007 u96 96),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u49 Z2518 49),(R (R (R (R Z5735 u42 42) u96 96) u106 106) u120 120),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u63 Z3244 63),(R (R Z6731 u18 18) u82 82),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3519,(R (R Z7179 u18 18) u82 82),(R u65 Z24 65)⟩,⟨(R u79 Z753 79),(R Z4522 u96 96),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R Z1894 u38 38),(R (R Z5165 u42 42) u106 106),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z2753,(R (R Z5886 u18 18) u82 82),Z2753,Z2753⟩⟩,⟨⟨(R u65 Z225 65),Z3699,(R (R Z7285 u18 18) u82 82),(R u65 Z225 65)⟩,⟨Z1235,(R (R Z4736 u72 72) u87 87),Z1235,Z1235⟩,⟨Z2192,(R (R Z5518 u90 90) u120 120),Z2192,Z2192⟩,⟨Z3002,(R (R Z6191 u18 18) u82 82),Z3002,Z3002⟩⟩,⟨⟨(R Z481 u42 42),Z3875,(R Z481 u42 42),(R Z481 u42 42)⟩,⟨Z1413,(R Z4894 u72 72),Z1413,Z1413⟩,⟨Z2347,(R (R (R Z5635 u42 42) u106 106) u120 120),Z2347,Z2347⟩,⟨(R u127 Z3153 127),Z6540,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 Z646 79),(R (R Z4161 u42 42) u106 106),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R (R Z1734 u38 38) u42 42),(R (R Z5036 u42 42) u106 106),(R (R Z1734 u38 38) u42 42),(R (R Z1734 u38 38) u42 42)⟩,⟨Z2541,Z5762,Z2541,Z2541⟩,⟨(R u127 Z3263 127),Z6808,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3569,(R (R Z7219 u18 18) u82 82),(R u65 Z62 65)⟩,⟨(R u79 Z791 79),(R (R Z4561 u42 42) u106 106),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨(R u104 (R u102 Z1962 102) 104),(R Z5191 u120 120),(R u104 (R u102 Z1962 102) 104),(R u104 (R u102 Z1962 102) 104)⟩,⟨(R u63 Z2808 63),Z5994,(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R u102 Z282 102),Z3756,Z7591,(R u102 Z282 102)⟩,⟨(R Z1283 u90 90),(R (R Z4757 u72 72) u96 96),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2240,(R (R Z5538 u90 90) u96 96),Z2240,Z2240⟩,⟨(R u127 Z3049 127),(R (R Z6216 u18 18) u82 82),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u15 Z524 15),Z3954,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1483,(R (R Z4955 u87 87) u96 96),Z1483,Z1483⟩,⟨(R u102 Z2389 102),Z5667,(R u102 Z2389 102),(R u102 Z2389 102)⟩,⟨Z3196,Z6595,Z3196,Z3196⟩⟩,⟨⟨Z689,(R Z4364 u87 87),Z689,Z689⟩,⟨Z1796,(R Z5054 u120 120),Z1796,Z1796⟩,⟨(R u49 Z2597 49),Z5784,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3317,Z6845,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3615,(R (R (R Z7237 u18 18) u82 82) u92 92),(R u65 Z116 65)⟩,⟨(R u84 Z952 84),(R (R Z4653 u42 42) u106 106),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u104 Z2006 104),(R (R Z5454 u87 87) u96 96),(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R (R Z2885 u24 24) u40 40),Z6063,(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨(R (R Z349 u72 72) u87 87),Z3795,(R Z7678 u92 92),(R (R Z349 u72 72) u87 87)⟩,⟨Z1311,(R (R Z4822 u72 72) u90 90),Z1311,Z1311⟩,⟨Z2274,(R (R (R Z5566 u42 42) u90 90) u106 106),Z2274,Z2274⟩,⟨Z3087,Z6264,Z3087,Z3087⟩⟩,⟨⟨Z573,(R (R (R Z4024 u42 42) u72 72) u106 106),Z573,Z573⟩,⟨Z1512,(R Z4977 u90 90),Z1512,Z1512⟩,⟨Z2477,(R Z5711 u96 96),Z2477,Z2477⟩,⟨Z3222,Z6672,Z3222,Z3222⟩⟩,⟨⟨Z713,(R Z4398 u90 90),Z713,Z713⟩,⟨Z1828,(R Z5111 u90 90),Z1828,Z1828⟩,⟨Z2652,Z5834,Z2652,Z2652⟩,⟨Z3372,(R (R Z6912 u18 18) u82 82),Z3372,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3460,(R (R Z7052 u18 18) u82 82),(R u1 Z7 1)⟩,⟨(R u15 Z741 15),Z4466,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1859,(R Z5142 u96 96),Z1859,Z1859⟩,⟨(R u49 Z2717 49),Z5858,(R u49 Z2717 49),(R u49 Z2717 49)⟩⟩,⟨⟨(R u84 Z181 84),Z3663,(R (R Z7264 u18 18) u82 82),(R u84 Z181 84)⟩,⟨(R u86 Z1111 86),Z4704,(R u86 Z1111 86),(R u86 Z1111 86)⟩,⟨(R Z2108 u42 42),(R (R (R Z5492 u42 42) u87 87) u106 106),(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨Z2961,(R (R Z6170 u18 18) u82 82),Z2961,Z2961⟩⟩,⟨⟨(R u65 Z447 65),Z3848,Z7763,(R u65 Z447 65)⟩,⟨(R Z1390 u92 92),(R (R (R Z4876 u42 42) u72 72) u106 106),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2318,(R Z5603 u96 96),Z2318,Z2318⟩,⟨Z3124,(R Z6476 u92 92),Z3124,Z3124⟩⟩,⟨⟨(R Z614 u92 92),Z4108,(R Z614 u92 92),(R Z614 u92 92)⟩,⟨(R Z1631 u24 24),(R Z5011 u96 96),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u113 Z2525 113),(R (R Z5740 u96 96) u120 120),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3250 127),Z6745,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3536,(R (R Z7189 u18 18) u82 82),(R u65 Z28 65)⟩,⟨(R u15 Z759 15),(R (R (R Z4527 u42 42) u96 96) u106 106),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u102 Z1900 102),(R (R Z5172 u42 42) u106 106),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R (R Z2776 u22 22) u38 38),Z5922,(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩⟩,⟨⟨(R u65 Z233 65),Z3721,(R (R Z7289 u18 18) u82 82),(R u65 Z233 65)⟩,⟨Z1241,(R Z4741 u72 72),Z1241,Z1241⟩,⟨Z2203,(R Z5522 u90 90),Z2203,Z2203⟩,⟨(R (R Z3015 u90 90) u106 106),(R (R Z6196 u18 18) u82 82),(R (R Z3015 u90 90) u106 106),(R (R Z3015 u90 90) u106 106)⟩⟩,⟨⟨(R Z485 u42 42),Z3880,(R Z485 u42 42),(R Z485 u42 42)⟩,⟨Z1452,(R Z4906 u87 87),Z1452,Z1452⟩,⟨Z2358,Z5643,Z2358,Z2358⟩,⟨(R u127 Z3164 127),Z6552,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z657 79),Z4170,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u102 Z1750 102),(R (R Z5040 u42 42) u106 106),(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨(R u49 Z2546 49),(R (R Z5768 u42 42) u106 106),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u63 Z3267 63),(R Z6819 u92 92),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3578,(R (R Z7224 u18 18) u82 82),(R u65 Z68 65)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4570,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u104 (R u102 Z1966 102) 104),(R (R (R Z5420 u87 87) u90 90) u96 96),(R u104 (R u102 Z1966 102) 104),(R u104 (R u102 Z1966 102) 104)⟩,⟨(R u63 Z2820 63),Z6007,(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨(R u102 (R u86 Z292 86) 102),Z3761,(R Z7634 u92 92),(R u102 (R u86 Z292 86) 102)⟩,⟨Z1289,(R (R Z4765 u72 72) u120 120),Z1289,Z1289⟩,⟨Z2248,(R Z5543 u90 90),Z2248,Z2248⟩,⟨(R u127 Z3057 127),(R (R Z6222 u18 18) u82 82),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u79 Z543 79),(R Z3976 u72 72),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1494,(R Z4960 u87 87),Z1494,Z1494⟩,⟨Z2401,Z5686,Z2401,Z2401⟩,⟨Z3200,Z6608,Z3200,Z3200⟩⟩,⟨⟨Z693,(R (R Z4377 u90 90) u96 96),Z693,Z693⟩,⟨Z1809,(R Z5089 u87 87),Z1809,Z1809⟩,⟨(R u49 Z2610 49),Z5788,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3321,Z6875,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3619,(R (R Z7242 u18 18) u82 82),(R u65 Z127 65)⟩,⟨(R u84 Z1006 84),(R (R Z4658 u42 42) u106 106),(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨(R u104 Z2013 104),(R (R Z5460 u87 87) u96 96),(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨(R u49 Z2921 49),Z6084,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z3811,(R Z7684 u92 92),(R (R Z376 u24 24) u40 40)⟩,⟨Z1341,(R (R (R Z4831 u42 42) u72 72) u106 106),Z1341,Z1341⟩,⟨Z2278,(R (R (R Z5570 u42 42) u90 90) u106 106),Z2278,Z2278⟩,⟨Z3095,Z6283,Z3095,Z3095⟩⟩,⟨⟨Z581,(R Z4046 u72 72),Z581,Z581⟩,⟨(R u86 Z1534 86),(R (R Z4984 u42 42) u106 106),(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨Z2493,(R Z5715 u96 96),Z2493,Z2493⟩,⟨Z3227,Z6679,Z3227,Z3227⟩⟩,⟨⟨Z718,(R (R Z4410 u90 90) u120 120),Z718,Z718⟩,⟨Z1838,(R Z5116 u96 96),Z1838,Z1838⟩,⟨(R Z2670 u20 20),(R (R Z5839 u42 42) u106 106),(R Z2670 u20 20),(R Z2670 u20 20)⟩,⟨Z3380,(R (R Z6916 u18 18) u82 82),Z3380,Z3380⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3465,Z7133,(R u1 Z12 1)⟩,⟨(R u79 Z745 79),(R (R Z4488 u42 42) u106 106),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u104 Z1863 104),(R Z5146 u96 96),(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨(R u113 Z2731 113),Z5862,(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R Z189 u72 72),Z3670,(R (R Z7271 u18 18) u82 82),(R Z189 u72 72)⟩,⟨(R u86 Z1122 86),Z4718,(R u86 Z1122 86),(R u86 Z1122 86)⟩,⟨Z2128,(R Z5504 u87 87),Z2128,Z2128⟩,⟨Z2980,(R (R Z6175 u18 18) u82 82),Z2980,Z2980⟩⟩,⟨⟨Z455,Z3860,Z7845,Z455⟩,⟨Z1397,(R (R (R Z4884 u42 42) u72 72) u106 106),Z1397,Z1397⟩,⟨Z2331,(R Z5607 u96 96),Z2331,Z2331⟩,⟨(R u63 Z3128 63),(R Z6492 u92 92),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z618,Z4118,Z618,Z618⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5017,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2529 113),(R Z5746 u96 96),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u127 Z3254 127),(R (R Z6753 u18 18) u82 82),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3542,(R (R Z7194 u18 18) u82 82),(R u65 Z34 65)⟩,⟨(R u15 Z763 15),(R Z4537 u96 96),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1911,(R (R Z5176 u42 42) u106 106),Z1911,Z1911⟩,⟨(R u102 Z2787 102),Z5959,(R u102 Z2787 102),(R u102 Z2787 102)⟩⟩,⟨⟨Z244,Z3729,(R Z7332 u92 92),Z244⟩,⟨Z1259,(R Z4746 u72 72),Z1259,Z1259⟩,⟨Z2217,(R Z5528 u90 90),Z2217,Z2217⟩,⟨(R u63 Z3019 63),(R (R Z6202 u18 18) u82 82),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R Z507 u106 106),Z3884,(R Z507 u106 106),(R Z507 u106 106)⟩,⟨Z1465,Z4911,Z1465,Z1465⟩,⟨(R (R Z2373 u38 38) u42 42),(R Z5655 u96 96),(R (R Z2373 u38 38) u42 42),(R (R Z2373 u38 38) u42 42)⟩,⟨Z3177,Z6568,Z3177,Z3177⟩⟩,⟨⟨Z669,Z4186,Z669,Z669⟩,⟨Z1765,Z5045,Z1765,Z1765⟩,⟨(R u113 Z2569 113),(R (R Z5772 u42 42) u106 106),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨(R u63 Z3271 63),Z6829,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3587,(R (R (R Z7228 u18 18) u82 82) u92 92),(R u1 Z89 1)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4628,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1977,(R (R Z5425 u87 87) u90 90),Z1977,Z1977⟩,⟨(R u127 Z2849 127),Z6015,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u15 Z305 15),Z3765,(R Z7641 u92 92),(R u15 Z305 15)⟩,⟨Z1295,(R (R (R (R Z4806 u42 42) u72 72) u87 87) u106 106),Z1295,Z1295⟩,⟨Z2252,(R Z5547 u90 90),Z2252,Z2252⟩,⟨Z3068,(R (R Z6227 u18 18) u82 82),Z3068,Z3068⟩⟩,⟨⟨(R u79 Z551 79),(R (R Z3994 u72 72) u90 90),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1499,(R Z4966 u90 90),Z1499,Z1499⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R Z5691 u42 42) u106 106),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3210,Z6616,Z3210,Z3210⟩⟩,⟨⟨Z703,(R Z4382 u90 90),Z703,Z703⟩,⟨Z1815,(R (R Z5099 u87 87) u120 120),Z1815,Z1815⟩,⟨(R u113 Z2624 113),(R (R (R Z5820 u42 42) u106 106) u120 120),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3326,(R (R Z6902 u18 18) u82 82),Z3326,Z3326⟩⟩⟩,⟨⟨⟨Z139,Z3635,(R (R Z7246 u18 18) u82 82),Z139⟩,⟨Z1037,(R (R (R Z4663 u42 42) u106 106) u120 120),Z1037,Z1037⟩,⟨(R u104 (R u102 Z2057 102) 104),(R (R (R Z5466 u42 42) u87 87) u106 106),(R u104 (R u102 Z2057 102) 104),(R u104 (R u102 Z2057 102) 104)⟩,⟨(R u49 Z2930 49),(R (R Z6103 u18 18) u82 82),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨Z406,Z3817,Z7692,Z406⟩,⟨Z1351,(R (R Z4851 u72 72) u96 96),Z1351,Z1351⟩,⟨Z2288,(R Z5576 u90 90),Z2288,Z2288⟩,⟨Z3100,Z6335,Z3100,Z3100⟩⟩,⟨⟨Z589,Z4072,Z589,Z589⟩,⟨(R (R Z1549 u90 90) u96 96),Z4989,(R (R Z1549 u90 90) u96 96),(R (R Z1549 u90 90) u96 96)⟩,⟨(R u104 Z2498 104),(R Z5727 u96 96),(R u104 Z2498 104),(R u104 Z2498 104)⟩,⟨(R u63 Z3233 63),Z6688,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z722,Z4422,Z722,Z722⟩,⟨Z1847,(R Z5124 u120 120),Z1847,Z1847⟩,⟨Z2681,(R (R Z5843 u42 42) u106 106),Z2681,Z2681⟩,⟨Z3397,(R (R Z7038 u18 18) u82 82),Z3397,Z3397⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3501,Z7167,(R u65 Z20 65)⟩,⟨(R u79 Z749 79),(R Z4513 u96 96),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1885,Z5152,Z1885,Z1885⟩,⟨(R u113 Z2743 113),(R Z5869 u120 120),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u1 Z201 1),Z3684,(R (R Z7281 u18 18) u82 82),(R u1 Z201 1)⟩,⟨(R Z1150 u24 24),(R Z4726 u120 120),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨(R Z2134 u106 106),(R (R Z5510 u90 90) u96 96),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R Z2989 u42 42),(R (R (R Z6186 u18 18) u82 82) u92 92),(R Z2989 u42 42),(R Z2989 u42 42)⟩⟩,⟨⟨Z471,Z3866,Z471,Z471⟩,⟨Z1404,(R (R (R Z4888 u42 42) u72 72) u106 106),Z1404,Z1404⟩,⟨Z2342,Z5616,Z2342,Z2342⟩,⟨(R u63 Z3139 63),Z6527,(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨(R u15 Z630 15),(R Z4146 u96 96),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5031,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2534 113),(R (R Z5750 u96 96) u120 120),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u127 Z3258 127),(R (R Z6759 u18 18) u82 82),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3557,(R (R (R Z7215 u18 18) u82 82) u92 92),(R u1 Z39 1)⟩,⟨(R u15 Z767 15),(R Z4546 u96 96),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u104 (R u102 Z1953 102) 104),(R Z5184 u120 120),(R u104 (R u102 Z1953 102) 104),(R u104 (R u102 Z1953 102) 104)⟩,⟨(R u86 Z2797 86),(R (R Z5964 u18 18) u82 82),(R u86 Z2797 86),(R u86 Z2797 86)⟩⟩,⟨⟨(R Z269 u38 38),Z3742,(R Z7423 u92 92),(R Z269 u38 38)⟩,⟨Z1274,(R (R Z4753 u72 72) u87 87),Z1274,Z1274⟩,⟨Z2230,(R (R Z5534 u90 90) u96 96),Z2230,Z2230⟩,⟨(R u63 Z3031 63),(R (R Z6211 u18 18) u82 82),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R (R Z511 u90 90) u106 106),Z3923,(R (R Z511 u90 90) u106 106),(R (R Z511 u90 90) u106 106)⟩,⟨Z1471,Z4919,Z1471,Z1471⟩,⟨(R u102 Z2382 102),(R (R Z5660 u96 96) u120 120),(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨Z3189,Z6583,Z3189,Z3189⟩⟩,⟨⟨Z680,(R (R (R Z4342 u42 42) u87 87) u106 106),Z680,Z680⟩,⟨Z1787,Z5050,Z1787,Z1787⟩,⟨(R u113 Z2575 113),Z5777,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨(R u127 Z3291 127),Z6836,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3595,(R (R (R Z7233 u18 18) u82 82) u92 92),(R u1 Z100 1)⟩,⟨(R Z938 u20 20),(R Z4640 u120 120),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R Z1999 u40 40),(R (R Z5432 u87 87) u96 96),(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨(R Z2881 u24 24),(R (R Z6034 u18 18) u82 82),(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R u15 Z318 15),Z3773,(R Z7649 u92 92),(R u15 Z318 15)⟩,⟨Z1304,(R (R (R Z4815 u72 72) u90 90) u96 96),Z1304,Z1304⟩,⟨Z2262,(R Z5560 u90 90),Z2262,Z2262⟩,⟨Z3080,(R (R Z6232 u18 18) u82 82),Z3080,Z3080⟩⟩,⟨⟨Z562,(R Z4002 u72 72),Z562,Z562⟩,⟨Z1504,(R (R (R Z4972 u42 42) u90 90) u106 106),Z1504,Z1504⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z5706 u120 120),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3216,Z6660,Z3216,Z3216⟩⟩,⟨⟨Z708,(R (R (R Z4393 u42 42) u90 90) u106 106),Z708,Z708⟩,⟨Z1821,(R Z5105 u90 90),Z1821,Z1821⟩,⟨(R u113 Z2635 113),Z5824,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3352,(R (R Z6907 u18 18) u82 82),Z3352,Z3352⟩⟩⟩,⟨⟨⟨Z154,Z3642,(R (R Z7252 u18 18) u82 82),Z154⟩,⟨(R u86 Z1057 86),(R (R Z4670 u42 42) u106 106),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨(R (R u104 (R Z2081 u72 72) 104) u120 120),(R (R (R Z5481 u42 42) u87 87) u106 106),(R (R u104 (R Z2081 u72 72) 104) u120 120),(R (R u104 (R Z2081 u72 72) 104) u120 120)⟩,⟨(R u113 Z2943 113),Z6131,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u1 Z421 1),Z3828,Z7710,(R u1 Z421 1)⟩,⟨Z1364,(R (R (R Z4856 u72 72) u96 96) u120 120),Z1364,Z1364⟩,⟨(R Z2292 u106 106),(R (R Z5585 u90 90) u120 120),(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨Z3111,Z6442,Z3111,Z3111⟩⟩,⟨⟨Z595,(R Z4080 u96 96),Z595,Z595⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5002 u96 96),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2510 49),(R Z5731 u96 96),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u63 Z3238 63),Z6706,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u15 Z728 15),(R (R Z4442 u42 42) u106 106),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u104 Z1851 104),Z5128,(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R u84 Z2688 84),(R (R (R Z5847 u42 42) u106 106) u120 120),(R u84 Z2688 84),(R u84 Z2688 84)⟩,⟨Z3420,(R (R Z7043 u18 18) u82 82),Z3420,Z3420⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3455,(R (R Z7049 u18 18) u82 82),(R u1 Z4 1)⟩,⟨(R u15 Z735 15),(R Z4458 u120 120),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u104 Z1856 104),(R Z5138 u96 96),(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨(R u49 Z2706 49),(R (R Z5852 u42 42) u106 106),(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u84 Z175 84),Z3651,(R (R Z7260 u18 18) u82 82),(R u84 Z175 84)⟩,⟨(R u88 (R u86 Z1105 86) 88),Z4694,(R u88 (R u86 Z1105 86) 88),(R u88 (R u86 Z1105 86) 88)⟩,⟨(R Z2104 u42 42),(R (R (R Z5489 u42 42) u87 87) u106 106),(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R u113 Z2955 113),Z6155,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u65 Z440 65),Z3841,Z7737,(R u65 Z440 65)⟩,⟨Z1387,(R Z4864 u72 72),Z1387,Z1387⟩,⟨Z2302,(R Z5600 u96 96),Z2302,Z2302⟩,⟨(R Z3121 u92 92),(R Z6464 u92 92),(R Z3121 u92 92),(R Z3121 u92 92)⟩⟩,⟨⟨Z609,(R (R Z4096 u42 42) u106 106),Z609,Z609⟩,⟨(R Z1628 u24 24),(R Z5008 u96 96),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u49 Z2520 49),(R (R (R Z5736 u42 42) u96 96) u106 106),(R u49 Z2520 49),(R u49 Z2520 49)⟩,⟨(R u63 Z3247 63),Z6738,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3521,(R (R Z7183 u18 18) u82 82),(R u65 Z25 65)⟩,⟨(R u79 Z754 79),(R Z4523 u96 96),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R Z1896 u38 38),Z5168,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨Z2755,(R (R Z5887 u18 18) u82 82),Z2755,Z2755⟩⟩,⟨⟨(R u65 Z226 65),Z3703,(R (R Z7286 u18 18) u82 82),(R u65 Z226 65)⟩,⟨Z1236,(R (R Z4737 u72 72) u90 90),Z1236,Z1236⟩,⟨Z2193,(R Z5519 u90 90),Z2193,Z2193⟩,⟨(R Z3012 u106 106),(R (R Z6192 u18 18) u82 82),(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨(R Z482 u42 42),Z3876,(R Z482 u42 42),(R Z482 u42 42)⟩,⟨(R Z1418 u20 20),(R Z4899 u72 72),(R Z1418 u20 20),(R Z1418 u20 20)⟩,⟨Z2348,(R (R Z5636 u42 42) u106 106),Z2348,Z2348⟩,⟨(R u127 Z3154 127),Z6547,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 Z647 79),(R (R Z4162 u42 42) u106 106),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R Z1735 u38 38),(R (R Z5037 u42 42) u106 106),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u49 Z2542 49),Z5763,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3264,Z6809,Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3572,(R (R Z7221 u18 18) u82 82),(R u65 Z63 65)⟩,⟨(R (R Z810 u72 72) u96 96),(R (R Z4562 u42 42) u106 106),(R (R Z810 u72 72) u96 96),(R (R Z810 u72 72) u96 96)⟩,⟨(R u104 (R u102 Z1963 102) 104),Z5192,(R u104 (R u102 Z1963 102) 104),(R u104 (R u102 Z1963 102) 104)⟩,⟨(R u63 Z2811 63),Z5995,(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R u102 (R u86 Z283 86) 102),Z3758,Z7592,(R u102 (R u86 Z283 86) 102)⟩,⟨(R Z1285 u90 90),(R Z4758 u72 72),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2241,(R (R (R Z5539 u90 90) u96 96) u120 120),Z2241,Z2241⟩,⟨(R u127 Z3050 127),(R (R Z6218 u18 18) u82 82),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u15 Z525 15),Z3955,(R u15 Z525 15),(R u15 Z525 15)⟩,⟨Z1490,(R Z4956 u87 87),Z1490,Z1490⟩,⟨Z2390,Z5670,Z2390,Z2390⟩,⟨Z3197,Z6596,Z3197,Z3197⟩⟩,⟨⟨Z690,(R Z4370 u90 90),Z690,Z690⟩,⟨Z1799,(R Z5055 u120 120),Z1799,Z1799⟩,⟨(R u49 Z2598 49),Z5785,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3318,Z6851,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3616,(R (R Z7238 u18 18) u82 82),(R u65 Z117 65)⟩,⟨(R Z969 u87 87),(R (R Z4654 u42 42) u106 106),(R Z969 u87 87),(R Z969 u87 87)⟩,⟨(R u104 Z2007 104),(R (R Z5456 u87 87) u96 96),(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨Z2912,Z6071,Z2912,Z2912⟩⟩,⟨⟨Z354,Z3799,(R Z7679 u92 92),Z354⟩,⟨(R Z1312 u18 18),(R (R (R Z4823 u72 72) u90 90) u120 120),(R Z1312 u18 18),(R Z1312 u18 18)⟩,⟨Z2275,(R (R (R Z5567 u42 42) u90 90) u106 106),Z2275,Z2275⟩,⟨Z3091,Z6271,Z3091,Z3091⟩⟩,⟨⟨Z574,(R Z4030 u72 72),Z574,Z574⟩,⟨Z1513,(R Z4978 u90 90),Z1513,Z1513⟩,⟨(R Z2478 u40 40),(R Z5712 u96 96),(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨Z3224,Z6675,Z3224,Z3224⟩⟩,⟨⟨Z714,(R Z4400 u90 90),Z714,Z714⟩,⟨Z1832,(R (R Z5112 u90 90) u120 120),Z1832,Z1832⟩,⟨Z2655,(R Z5836 u120 120),Z2655,Z2655⟩,⟨Z3373,(R (R Z6913 u18 18) u82 82),Z3373,Z3373⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3462,Z7119,(R u1 Z8 1)⟩,⟨(R u79 Z742 79),(R Z4470 u96 96),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1860,(R Z5143 u96 96),Z1860,Z1860⟩,⟨(R u49 Z2719 49),Z5859,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨Z182,Z3665,(R (R Z7267 u18 18) u82 82),Z182⟩,⟨(R u88 (R u86 Z1116 86) 88),Z4706,(R u88 (R u86 Z1116 86) 88),(R u88 (R u86 Z1116 86) 88)⟩,⟨Z2121,(R (R (R Z5493 u42 42) u87 87) u106 106),Z2121,Z2121⟩,⟨Z2965,(R (R Z6171 u18 18) u82 82),Z2965,Z2965⟩⟩,⟨⟨(R u65 Z449 65),Z3849,Z7788,(R u65 Z449 65)⟩,⟨(R Z1392 u92 92),(R Z4879 u72 72),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨Z2319,(R Z5604 u96 96),Z2319,Z2319⟩,⟨(R u63 Z3125 63),(R Z6482 u92 92),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R Z615 u92 92),(R Z4112 u120 120),(R Z615 u92 92),(R Z615 u92 92)⟩,⟨Z1659,(R (R Z5014 u42 42) u106 106),Z1659,Z1659⟩,⟨(R u113 Z2526 113),(R Z5741 u96 96),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3251 127),(R (R Z6749 u18 18) u82 82),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3538,(R (R (R Z7190 u18 18) u82 82) u92 92),(R u65 Z29 65)⟩,⟨(R u15 Z760 15),(R (R (R Z4528 u42 42) u96 96) u106 106),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u102 Z1901 102),(R (R Z5173 u42 42) u106 106),(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R (R Z2777 u22 22) u38 38),Z5930,(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩⟩,⟨⟨(R u65 Z237 65),Z3722,(R (R Z7290 u18 18) u82 82),(R u65 Z237 65)⟩,⟨Z1242,(R Z4743 u72 72),Z1242,Z1242⟩,⟨Z2204,(R Z5524 u90 90),Z2204,Z2204⟩,⟨(R (R Z3016 u90 90) u106 106),(R (R Z6198 u18 18) u82 82),(R (R Z3016 u90 90) u106 106),(R (R Z3016 u90 90) u106 106)⟩⟩,⟨⟨Z486,Z3881,Z486,Z486⟩,⟨Z1455,(R Z4907 u90 90),Z1455,Z1455⟩,⟨Z2364,Z5648,Z2364,Z2364⟩,⟨(R u127 Z3165 127),Z6555,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z658 79),Z4174,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u102 Z1751 102),(R (R Z5041 u42 42) u106 106),(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨(R u49 Z2547 49),(R (R Z5769 u42 42) u106 106),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨(R u63 Z3268 63),(R Z6820 u92 92),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3579,(R (R Z7225 u18 18) u82 82),(R u65 Z70 65)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4574,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u102 Z1967 102),(R (R Z5421 u87 87) u90 90),(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨(R u63 Z2824 63),Z6008,(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R u102 (R u86 Z293 86) 102),Z3762,(R Z7637 u92 92),(R u102 (R u86 Z293 86) 102)⟩,⟨Z1291,(R Z4767 u72 72),Z1291,Z1291⟩,⟨Z2249,(R (R (R Z5544 u42 42) u90 90) u106 106),Z2249,Z2249⟩,⟨(R u127 Z3061 127),(R (R Z6223 u18 18) u82 82),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u79 Z544 79),(R Z3978 u72 72),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1495,(R Z4962 u87 87),Z1495,Z1495⟩,⟨(R u63 (R u15 Z2411 15) 63),(R (R Z5688 u42 42) u106 106),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3201,Z6611,Z3201,Z3201⟩⟩,⟨⟨Z694,(R (R Z4378 u90 90) u96 96),Z694,Z694⟩,⟨Z1812,(R Z5090 u87 87),Z1812,Z1812⟩,⟨(R u113 Z2621 113),(R (R Z5817 u42 42) u106 106),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3323,Z6878,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3620,(R (R Z7243 u18 18) u82 82),(R u65 Z128 65)⟩,⟨(R u88 (R u84 Z1015 84) 88),(R (R Z4659 u42 42) u106 106),(R u88 (R u84 Z1015 84) 88),(R u88 (R u84 Z1015 84) 88)⟩,⟨Z2015,(R (R (R Z5461 u87 87) u96 96) u120 120),Z2015,Z2015⟩,⟨(R u49 Z2926 49),Z6087,(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z3813,(R Z7685 u92 92),(R (R Z377 u24 24) u40 40)⟩,⟨Z1343,(R Z4836 u72 72),Z1343,Z1343⟩,⟨Z2285,(R (R (R Z5571 u42 42) u90 90) u106 106),Z2285,Z2285⟩,⟨Z3096,Z6287,Z3096,Z3096⟩⟩,⟨⟨Z585,Z4052,Z585,Z585⟩,⟨(R u86 Z1535 86),Z4985,(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R u104 Z2494 104),(R Z5716 u96 96),(R u104 Z2494 104),(R u104 Z2494 104)⟩,⟨Z3228,Z6683,Z3228,Z3228⟩⟩,⟨⟨Z719,(R (R Z4412 u90 90) u120 120),Z719,Z719⟩,⟨(R Z1844 u40 40),Z5117,(R Z1844 u40 40),(R Z1844 u40 40)⟩,⟨(R Z2671 u20 20),(R (R (R Z5840 u42 42) u106 106) u120 120),(R Z2671 u20 20),(R Z2671 u20 20)⟩,⟨Z3392,(R Z6971 u92 92),Z3392,Z3392⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3467,Z7134,(R u1 Z15 1)⟩,⟨(R u79 Z746 79),(R Z4502 u120 120),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1864,(R Z5147 u96 96),Z1864,Z1864⟩,⟨(R u113 Z2732 113),(R Z5863 u120 120),(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨Z194,Z3680,(R (R Z7278 u18 18) u82 82),Z194⟩,⟨(R u86 (R Z1127 u82 82) 86),Z4720,(R u86 (R Z1127 u82 82) 86),(R u86 (R Z1127 u82 82) 86)⟩,⟨(R Z2130 u106 106),(R (R Z5507 u87 87) u120 120),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨Z2983,(R (R Z6176 u18 18) u82 82),Z2983,Z2983⟩⟩,⟨⟨Z459,Z3861,Z7847,Z459⟩,⟨Z1398,(R (R (R Z4885 u42 42) u72 72) u106 106),Z1398,Z1398⟩,⟨Z2338,(R (R Z5610 u42 42) u106 106),Z2338,Z2338⟩,⟨(R u63 Z3136 63),Z6495,(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R u15 Z619 15),Z4120,(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5019,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2530 113),(R (R Z5747 u96 96) u120 120),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3255 127),(R (R Z6754 u18 18) u82 82),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨Z35,Z3543,(R (R Z7197 u18 18) u82 82),Z35⟩,⟨(R u15 Z764 15),(R Z4538 u96 96),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1923,(R (R Z5177 u42 42) u106 106),Z1923,Z1923⟩,⟨(R u86 Z2788 86),Z5960,(R u86 Z2788 86),(R u86 Z2788 86)⟩⟩,⟨⟨Z247,Z3733,Z7344,Z247⟩,⟨Z1260,(R Z4747 u72 72),Z1260,Z1260⟩,⟨Z2223,(R (R Z5529 u90 90) u120 120),Z2223,Z2223⟩,⟨(R u63 Z3024 63),(R (R Z6203 u18 18) u82 82),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R (R Z508 u90 90) u106 106),Z3885,(R (R Z508 u90 90) u106 106),(R (R Z508 u90 90) u106 106)⟩,⟨Z1468,(R (R Z4914 u42 42) u106 106),Z1468,Z1468⟩,⟨(R u102 Z2376 102),(R (R (R Z5656 u42 42) u96 96) u106 106),(R u102 Z2376 102),(R u102 Z2376 102)⟩,⟨Z3182,Z6571,Z3182,Z3182⟩⟩,⟨⟨Z671,(R (R Z4316 u87 87) u90 90),Z671,Z671⟩,⟨Z1770,Z5046,Z1770,Z1770⟩,⟨(R u113 Z2570 113),(R (R Z5773 u42 42) u106 106),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨(R u63 Z3272 63),Z6830,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3589,(R (R (R Z7229 u18 18) u82 82) u92 92),(R u1 Z90 1)⟩,⟨Z917,Z4630,Z917,Z917⟩,⟨Z1989,(R (R Z5427 u87 87) u90 90),Z1989,Z1989⟩,⟨(R (R Z2855 u87 87) u120 120),Z6016,(R (R Z2855 u87 87) u120 120),(R (R Z2855 u87 87) u120 120)⟩⟩,⟨⟨(R u15 Z308 15),Z3767,(R Z7642 u92 92),(R u15 Z308 15)⟩,⟨Z1298,(R (R (R Z4810 u72 72) u87 87) u120 120),Z1298,Z1298⟩,⟨Z2259,(R (R Z5548 u90 90) u120 120),Z2259,Z2259⟩,⟨Z3071,(R (R Z6228 u18 18) u82 82),Z3071,Z3071⟩⟩,⟨⟨(R u79 Z555 79),(R (R Z3996 u72 72) u90 90),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1500,(R (R Z4968 u90 90) u96 96),Z1500,Z1500⟩,⟨(R u127 (R u79 Z2437 79) 127),(R (R Z5692 u42 42) u106 106),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3212,Z6623,Z3212,Z3212⟩⟩,⟨⟨Z704,(R Z4383 u90 90),Z704,Z704⟩,⟨Z1817,(R Z5102 u90 90),Z1817,Z1817⟩,⟨(R u113 Z2632 113),(R (R Z5821 u42 42) u106 106),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3327,(R (R Z6904 u18 18) u82 82),Z3327,Z3327⟩⟩⟩,⟨⟨⟨Z141,Z3637,(R (R Z7247 u18 18) u82 82),Z141⟩,⟨Z1038,(R (R (R Z4664 u42 42) u106 106) u120 120),Z1038,Z1038⟩,⟨(R u104 (R u102 Z2058 102) 104),(R Z5467 u87 87),(R u104 (R u102 Z2058 102) 104),(R u104 (R u102 Z2058 102) 104)⟩,⟨(R u49 Z2932 49),(R (R Z6104 u18 18) u82 82),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u1 Z408 1),Z3823,Z7694,(R u1 Z408 1)⟩,⟨Z1355,(R (R (R (R Z4852 u42 42) u72 72) u96 96) u106 106),Z1355,Z1355⟩,⟨(R Z2289 u106 106),(R Z5577 u90 90),(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨Z3105,Z6343,Z3105,Z3105⟩⟩,⟨⟨Z590,(R Z4077 u96 96),Z590,Z590⟩,⟨Z1553,(R Z4991 u96 96),Z1553,Z1553⟩,⟨(R u104 Z2500 104),(R Z5728 u96 96),(R u104 Z2500 104),(R u104 Z2500 104)⟩,⟨(R u63 Z3234 63),Z6695,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z723,Z4424,Z723,Z723⟩,⟨Z1848,Z5125,Z1848,Z1848⟩,⟨(R u84 Z2682 84),(R (R (R Z5844 u42 42) u106 106) u120 120),(R u84 Z2682 84),(R u84 Z2682 84)⟩,⟨Z3399,(R (R Z7040 u18 18) u82 82),Z3399,Z3399⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3505,(R (R Z7175 u18 18) u82 82),(R u65 Z21 65)⟩,⟨(R u79 Z750 79),(R Z4514 u96 96),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1886,Z5153,Z1886,Z1886⟩,⟨(R u113 Z2744 113),(R Z5870 u120 120),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u1 Z211 1),Z3686,(R (R Z7282 u18 18) u82 82),(R u1 Z211 1)⟩,⟨(R Z1151 u24 24),Z4730,(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨Z2135,(R Z5511 u90 90),Z2135,Z2135⟩,⟨(R Z2990 u42 42),(R (R (R Z6188 u18 18) u82 82) u92 92),(R Z2990 u42 42),(R Z2990 u42 42)⟩⟩,⟨⟨Z473,Z3868,Z473,Z473⟩,⟨Z1406,(R Z4890 u72 72),Z1406,Z1406⟩,⟨Z2343,(R (R Z5632 u42 42) u106 106),Z2343,Z2343⟩,⟨(R u63 Z3140 63),Z6530,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u15 Z631 15),Z4149,(R u15 Z631 15),(R u15 Z631 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5032,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2537 113),(R (R Z5751 u96 96) u120 120),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u127 Z3259 127),(R (R Z6760 u18 18) u82 82),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3561,(R (R Z7216 u18 18) u82 82),(R u1 Z40 1)⟩,⟨(R u15 Z768 15),(R Z4548 u96 96),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u104 (R u102 Z1954 102) 104),(R Z5187 u120 120),(R u104 (R u102 Z1954 102) 104),(R u104 (R u102 Z1954 102) 104)⟩,⟨(R u102 (R u86 Z2798 86) 102),Z5967,(R u102 (R u86 Z2798 86) 102),(R u102 (R u86 Z2798 86) 102)⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),Z3745,Z7467,(R (R Z270 u22 22) u38 38)⟩,⟨Z1277,(R (R Z4754 u72 72) u90 90),Z1277,Z1277⟩,⟨Z2236,(R (R (R (R Z5535 u42 42) u90 90) u96 96) u106 106),Z2236,Z2236⟩,⟨(R u63 Z3036 63),(R (R Z6212 u18 18) u82 82),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨Z512,(R Z3931 u96 96),Z512,Z512⟩,⟨Z1478,Z4920,Z1478,Z1478⟩,⟨(R u102 Z2383 102),(R Z5661 u96 96),(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨Z3191,Z6584,Z3191,Z3191⟩⟩,⟨⟨Z682,(R (R (R Z4344 u42 42) u87 87) u106 106),Z682,Z682⟩,⟨Z1788,(R Z5051 u120 120),Z1788,Z1788⟩,⟨(R Z2593 u82 82),Z5778,(R Z2593 u82 82),(R Z2593 u82 82)⟩,⟨(R u127 Z3293 127),Z6839,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3596,(R (R (R Z7234 u18 18) u82 82) u92 92),(R u1 Z102 1)⟩,⟨(R Z940 u20 20),Z4644,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R Z2001 u40 40),(R (R (R Z5436 u42 42) u87 87) u106 106),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R (R Z2882 u24 24) u40 40),(R (R Z6035 u18 18) u82 82),(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩⟩,⟨⟨(R u15 Z320 15),Z3774,(R Z7650 u92 92),(R u15 Z320 15)⟩,⟨Z1307,(R (R Z4816 u72 72) u90 90),Z1307,Z1307⟩,⟨(R Z2263 u42 42),(R Z5562 u90 90),(R Z2263 u42 42),(R Z2263 u42 42)⟩,⟨Z3082,(R Z6248 u92 92),Z3082,Z3082⟩⟩,⟨⟨Z565,(R (R Z4006 u72 72) u96 96),Z565,Z565⟩,⟨Z1506,(R Z4973 u90 90),Z1506,Z1506⟩,⟨Z2454,Z5707,Z2454,Z2454⟩,⟨Z3218,Z6663,Z3218,Z3218⟩⟩,⟨⟨Z709,(R (R (R Z4394 u42 42) u90 90) u106 106),Z709,Z709⟩,⟨Z1822,(R Z5107 u90 90),Z1822,Z1822⟩,⟨(R u113 Z2636 113),Z5828,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3353,(R (R Z6908 u18 18) u82 82),Z3353,Z3353⟩⟩⟩,⟨⟨⟨Z159,Z3644,(R (R Z7253 u18 18) u82 82),Z159⟩,⟨(R u86 Z1058 86),(R (R Z4672 u42 42) u106 106),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨Z2083,(R Z5484 u87 87),Z2083,Z2083⟩,⟨(R u113 Z2946 113),Z6135,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u1 Z424 1),Z3829,Z7724,(R u1 Z424 1)⟩,⟨Z1366,(R (R Z4857 u72 72) u96 96),Z1366,Z1366⟩,⟨Z2293,(R Z5587 u96 96),Z2293,Z2293⟩,⟨Z3114,(R Z6450 u92 92),Z3114,Z3114⟩⟩,⟨⟨Z600,Z4081,Z600,Z600⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5004 u96 96),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2511 49),(R (R (R Z5732 u42 42) u96 96) u106 106),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u63 Z3239 63),(R (R Z6714 u18 18) u82 82),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u15 Z730 15),(R (R Z4444 u42 42) u106 106),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1852,(R (R Z5131 u42 42) u106 106),Z1852,Z1852⟩,⟨(R u84 Z2689 84),(R (R Z5848 u42 42) u106 106),(R u84 Z2689 84),(R u84 Z2689 84)⟩,⟨Z3434,(R (R Z7044 u18 18) u82 82),Z3434,Z3434⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3456,(R (R Z7050 u18 18) u82 82),(R u1 Z5 1)⟩,⟨(R u15 Z737 15),Z4462,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R u104 Z1857 104),(R Z5140 u96 96),(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R u49 Z2707 49),Z5853,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨Z176,Z3654,(R (R Z7261 u18 18) u82 82),Z176⟩,⟨(R u88 (R u86 Z1106 86) 88),Z4696,(R u88 (R u86 Z1106 86) 88),(R u88 (R u86 Z1106 86) 88)⟩,⟨(R Z2105 u42 42),(R (R (R Z5490 u42 42) u87 87) u106 106),(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u113 Z2956 113),Z6159,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u65 Z441 65),Z3842,Z7738,(R u65 Z441 65)⟩,⟨(R Z1388 u92 92),(R (R Z4865 u72 72) u120 120),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2303,(R (R (R Z5601 u42 42) u96 96) u106 106),Z2303,Z2303⟩,⟨(R Z3122 u92 92),(R Z6472 u92 92),(R Z3122 u92 92),(R Z3122 u92 92)⟩⟩,⟨⟨(R Z612 u92 92),Z4102,(R Z612 u92 92),(R Z612 u92 92)⟩,⟨Z1629,(R (R Z5009 u96 96) u120 120),Z1629,Z1629⟩,⟨(R u49 Z2522 49),(R (R (R Z5737 u42 42) u96 96) u106 106),(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨(R u127 Z3248 127),Z6739,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3524,(R (R Z7184 u18 18) u82 82),(R u65 Z26 65)⟩,⟨(R u79 Z755 79),(R (R (R Z4525 u42 42) u96 96) u106 106),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1897,(R Z5169 u120 120),Z1897,Z1897⟩,⟨Z2764,Z5902,Z2764,Z2764⟩⟩,⟨⟨(R u65 Z227 65),Z3716,(R (R Z7287 u18 18) u82 82),(R u65 Z227 65)⟩,⟨Z1238,(R Z4738 u72 72),Z1238,Z1238⟩,⟨Z2197,(R Z5520 u90 90),Z2197,Z2197⟩,⟨(R Z3013 u90 90),(R (R Z6194 u18 18) u82 82),(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨(R Z483 u42 42),Z3878,(R Z483 u42 42),(R Z483 u42 42)⟩,⟨(R Z1419 u20 20),(R Z4900 u72 72),(R Z1419 u20 20),(R Z1419 u20 20)⟩,⟨Z2351,(R (R Z5637 u42 42) u106 106),Z2351,Z2351⟩,⟨(R u127 Z3162 127),Z6548,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z648 79),(R (R Z4163 u42 42) u106 106),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R Z1736 u42 42),(R (R Z5038 u42 42) u106 106),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u49 Z2543 49),Z5764,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u63 Z3265 63),Z6813,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3574,(R (R Z7222 u18 18) u82 82),(R u65 Z65 65)⟩,⟨Z811,(R (R Z4563 u42 42) u106 106),Z811,Z811⟩,⟨(R u104 (R u102 Z1964 102) 104),(R (R Z5418 u87 87) u90 90),(R u104 (R u102 Z1964 102) 104),(R u104 (R u102 Z1964 102) 104)⟩,⟨(R u63 Z2814 63),Z5999,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u86 Z290 86),Z3759,Z7600,(R u86 Z290 86)⟩,⟨(R Z1286 u90 90),(R (R (R Z4761 u42 42) u72 72) u106 106),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2242,(R (R Z5540 u90 90) u96 96),Z2242,Z2242⟩,⟨(R u127 Z3051 127),(R (R Z6219 u18 18) u82 82),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u15 Z531 15),Z3959,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1491,(R Z4958 u87 87),Z1491,Z1491⟩,⟨(R u102 Z2394 102),Z5671,(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨Z3198,Z6600,Z3198,Z3198⟩⟩,⟨⟨Z691,(R Z4372 u90 90),Z691,Z691⟩,⟨Z1800,Z5056,Z1800,Z1800⟩,⟨(R u49 Z2608 49),(R Z5786 u120 120),(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3319,Z6852,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3617,(R (R Z7239 u18 18) u82 82),(R u65 Z118 65)⟩,⟨(R u88 (R u84 Z1002 84) 88),(R (R Z4656 u42 42) u106 106),(R u88 (R u84 Z1002 84) 88),(R u88 (R u84 Z1002 84) 88)⟩,⟨(R u104 Z2009 104),(R (R (R (R Z5457 u42 42) u87 87) u96 96) u106 106),(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u49 Z2914 49),Z6072,(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨Z364,Z3808,(R Z7681 u92 92),Z364⟩,⟨(R Z1313 u18 18),(R (R Z4825 u72 72) u90 90),(R Z1313 u18 18),(R Z1313 u18 18)⟩,⟨Z2276,(R (R (R Z5568 u42 42) u90 90) u106 106),Z2276,Z2276⟩,⟨Z3092,Z6272,Z3092,Z3092⟩⟩,⟨⟨Z579,(R Z4032 u72 72),Z579,Z579⟩,⟨Z1516,(R Z4980 u96 96),Z1516,Z1516⟩,⟨(R Z2479 u40 40),(R Z5713 u96 96),(R Z2479 u40 40),(R Z2479 u40 40)⟩,⟨Z3225,Z6676,Z3225,Z3225⟩⟩,⟨⟨Z716,(R Z4402 u90 90),Z716,Z716⟩,⟨Z1833,(R Z5114 u90 90),Z1833,Z1833⟩,⟨Z2658,Z5837,Z2658,Z2658⟩,⟨Z3375,(R (R Z6914 u18 18) u82 82),Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3463,Z7122,(R u1 Z9 1)⟩,⟨(R u79 Z743 79),Z4474,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u104 Z1861 104),(R Z5144 u96 96),(R u104 Z1861 104),(R u104 Z1861 104)⟩,⟨Z2724,(R Z5860 u120 120),Z2724,Z2724⟩⟩,⟨⟨(R u84 Z183 84),Z3666,(R (R Z7269 u18 18) u82 82),(R u84 Z183 84)⟩,⟨(R u88 (R u86 Z1117 86) 88),(R Z4712 u120 120),(R u88 (R u86 Z1117 86) 88),(R u88 (R u86 Z1117 86) 88)⟩,⟨Z2122,(R (R Z5496 u87 87) u120 120),Z2122,Z2122⟩,⟨Z2972,(R (R Z6172 u18 18) u82 82),Z2972,Z2972⟩⟩,⟨⟨(R u65 Z450 65),Z3854,Z7791,(R u65 Z450 65)⟩,⟨Z1393,(R (R Z4880 u72 72) u120 120),Z1393,Z1393⟩,⟨Z2327,(R (R Z5605 u96 96) u120 120),Z2327,Z2327⟩,⟨(R u63 Z3126 63),(R Z6486 u92 92),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R Z616 u92 92),Z4114,(R Z616 u92 92),(R Z616 u92 92)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5015,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2527 113),(R Z5742 u96 96),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3252 127),(R (R Z6751 u18 18) u82 82),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3539,(R (R Z7191 u18 18) u82 82),(R u65 Z31 65)⟩,⟨(R u15 Z761 15),(R Z4530 u96 96),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u102 Z1905 102),(R (R Z5174 u42 42) u106 106),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R (R Z2778 u22 22) u38 38),Z5934,(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩⟩,⟨⟨(R u65 Z238 65),Z3725,(R (R Z7291 u18 18) u82 82),(R u65 Z238 65)⟩,⟨Z1245,(R (R (R Z4744 u42 42) u72 72) u106 106),Z1245,Z1245⟩,⟨Z2212,(R (R (R Z5525 u42 42) u90 90) u106 106),Z2212,Z2212⟩,⟨(R (R Z3017 u90 90) u106 106),(R (R Z6199 u18 18) u82 82),(R (R Z3017 u90 90) u106 106),(R (R Z3017 u90 90) u106 106)⟩⟩,⟨⟨Z496,Z3882,Z496,Z496⟩,⟨Z1456,Z4908,Z1456,Z1456⟩,⟨(R (R Z2369 u38 38) u42 42),(R Z5650 u120 120),(R (R Z2369 u38 38) u42 42),(R (R Z2369 u38 38) u42 42)⟩,⟨(R u127 Z3166 127),Z6559,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z659 79),Z4182,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u102 Z1757 102),Z5043,(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨(R u49 Z2549 49),(R (R Z5770 u42 42) u106 106),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨(R u63 Z3269 63),(R Z6824 u92 92),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3581,(R (R Z7226 u18 18) u82 82),(R Z87 u82 82)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4586,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u102 Z1968 102),(R (R Z5423 u87 87) u90 90),(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R u63 Z2826 63),Z6011,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨Z300,Z3763,(R Z7638 u92 92),Z300⟩,⟨Z1292,(R (R (R Z4799 u72 72) u87 87) u90 90),Z1292,Z1292⟩,⟨Z2250,(R Z5545 u90 90),Z2250,Z2250⟩,⟨(R u127 Z3062 127),(R (R Z6224 u18 18) u82 82),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 Z545 79),(R Z3980 u72 72),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨Z1496,(R Z4964 u87 87),Z1496,Z1496⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R Z5689 u42 42) u106 106),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3208,Z6612,Z3208,Z3208⟩⟩,⟨⟨Z695,(R (R Z4379 u90 90) u96 96),Z695,Z695⟩,⟨Z1813,(R (R Z5091 u87 87) u96 96),Z1813,Z1813⟩,⟨(R u113 Z2622 113),(R (R Z5818 u42 42) u106 106),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3324,(R (R Z6884 u18 18) u82 82),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3632,(R (R Z7244 u18 18) u82 82),(R u65 Z129 65)⟩,⟨(R (R u84 (R Z1020 u82 82) 84) u92 92),(R (R Z4660 u42 42) u106 106),(R (R u84 (R Z1020 u82 82) 84) u92 92),(R (R u84 (R Z1020 u82 82) 84) u92 92)⟩,⟨Z2016,(R (R Z5462 u87 87) u96 96),Z2016,Z2016⟩,⟨(R u49 Z2927 49),Z6095,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z3814,Z7688,(R (R Z378 u24 24) u40 40)⟩,⟨Z1349,(R (R (R Z4842 u42 42) u72 72) u106 106),Z1349,Z1349⟩,⟨Z2286,(R Z5573 u90 90),Z2286,Z2286⟩,⟨Z3097,Z6292,Z3097,Z3097⟩⟩,⟨⟨Z587,(R Z4064 u87 87),Z587,Z587⟩,⟨Z1536,Z4987,Z1536,Z1536⟩,⟨(R u104 Z2495 104),(R (R (R Z5725 u42 42) u96 96) u106 106),(R u104 Z2495 104),(R u104 Z2495 104)⟩,⟨Z3229,Z6684,Z3229,Z3229⟩⟩,⟨⟨Z720,(R Z4418 u90 90),Z720,Z720⟩,⟨(R u104 Z1845 104),(R (R Z5120 u42 42) u106 106),(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R Z2672 u20 20),(R (R Z5841 u42 42) u106 106),(R Z2672 u20 20),(R Z2672 u20 20)⟩,⟨Z3394,(R Z6972 u92 92),Z3394,Z3394⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3498,Z7141,(R u1 Z18 1)⟩,⟨(R u79 Z747 79),Z4506,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1868,Z5149,Z1868,Z1868⟩,⟨(R u113 Z2738 113),Z5864,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u1 Z199 1),Z3682,(R (R Z7279 u18 18) u82 82),(R u1 Z199 1)⟩,⟨Z1141,(R Z4722 u120 120),Z1141,Z1141⟩,⟨(R Z2131 u106 106),(R Z5508 u87 87),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R Z2986 u42 42),(R (R Z6182 u18 18) u82 82),(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨Z462,Z3863,Z7850,Z462⟩,⟨Z1400,(R (R (R (R Z4886 u42 42) u72 72) u106 106) u120 120),Z1400,Z1400⟩,⟨Z2339,Z5611,Z2339,Z2339⟩,⟨(R u63 Z3137 63),Z6499,(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4134 u90 90),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5020,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2531 113),(R Z5748 u96 96),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 Z3256 127),(R (R Z6755 u18 18) u82 82),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3553,(R (R Z7199 u18 18) u82 82),(R u1 Z36 1)⟩,⟨(R u15 Z765 15),(R Z4539 u96 96),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u104 (R u102 Z1951 102) 104),Z5179,(R u104 (R u102 Z1951 102) 104),(R u104 (R u102 Z1951 102) 104)⟩,⟨(R u102 (R u86 Z2789 86) 102),(R (R Z5962 u18 18) u82 82),(R u102 (R u86 Z2789 86) 102),(R u102 (R u86 Z2789 86) 102)⟩⟩,⟨⟨Z249,Z3735,Z7353,Z249⟩,⟨Z1261,(R Z4749 u72 72),Z1261,Z1261⟩,⟨Z2224,(R Z5531 u90 90),Z2224,Z2224⟩,⟨(R u63 Z3025 63),(R (R Z6204 u18 18) u82 82),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R (R Z509 u90 90) u106 106),Z3886,(R (R Z509 u90 90) u106 106),(R (R Z509 u90 90) u106 106)⟩,⟨Z1469,Z4916,Z1469,Z1469⟩,⟨Z2377,(R Z5657 u96 96),Z2377,Z2377⟩,⟨Z3185,Z6572,Z3185,Z3185⟩⟩,⟨⟨Z676,(R Z4320 u87 87),Z676,Z676⟩,⟨Z1783,Z5047,Z1783,Z1783⟩,⟨(R u113 Z2572 113),Z5775,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨(R u63 Z3273 63),Z6831,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3591,(R (R (R Z7230 u18 18) u82 82) u92 92),(R u1 Z91 1)⟩,⟨Z934,Z4634,Z934,Z934⟩,⟨Z1990,(R (R (R Z5428 u87 87) u90 90) u120 120),Z1990,Z1990⟩,⟨Z2860,Z6019,Z2860,Z2860⟩⟩,⟨⟨(R u15 Z309 15),Z3769,(R Z7643 u92 92),(R u15 Z309 15)⟩,⟨Z1300,(R (R Z4813 u72 72) u90 90),Z1300,Z1300⟩,⟨Z2260,(R Z5550 u90 90),Z2260,Z2260⟩,⟨Z3073,(R (R Z6230 u18 18) u82 82),Z3073,Z3073⟩⟩,⟨⟨(R u79 Z556 79),(R Z3998 u72 72),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1501,(R Z4969 u90 90),Z1501,Z1501⟩,⟨(R u127 (R u79 Z2443 79) 127),Z5697,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3213,Z6628,Z3213,Z3213⟩⟩,⟨⟨Z706,(R Z4384 u90 90),Z706,Z706⟩,⟨Z1818,(R Z5103 u90 90),Z1818,Z1818⟩,⟨(R u113 Z2633 113),(R (R Z5822 u42 42) u106 106),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3328,(R (R (R Z6905 u18 18) u82 82) u92 92),Z3328,Z3328⟩⟩⟩,⟨⟨⟨Z146,Z3639,(R (R Z7248 u18 18) u82 82),Z146⟩,⟨(R Z1046 u22 22),(R (R Z4666 u42 42) u106 106),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R u104 Z2061 104),(R Z5471 u87 87),(R u104 Z2061 104),(R u104 Z2061 104)⟩,⟨Z2935,Z6107,Z2935,Z2935⟩⟩,⟨⟨(R u1 Z414 1),Z3826,Z7700,(R u1 Z414 1)⟩,⟨Z1356,(R (R Z4853 u72 72) u96 96),Z1356,Z1356⟩,⟨(R Z2290 u106 106),(R (R Z5581 u90 90) u120 120),(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨Z3108,Z6415,Z3108,Z3108⟩⟩,⟨⟨Z591,(R Z4078 u96 96),Z591,Z591⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z4995 u42 42) u106 106),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2503,(R (R Z5729 u96 96) u120 120),Z2503,Z2503⟩,⟨(R u63 Z3235 63),Z6696,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u15 Z726 15),(R Z4426 u96 96),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u104 Z1849 104),Z5126,(R u104 Z1849 104),(R u104 Z1849 104)⟩,⟨(R u84 Z2683 84),(R (R Z5845 u42 42) u106 106),(R u84 Z2683 84),(R u84 Z2683 84)⟩,⟨Z3412,(R (R (R Z7041 u18 18) u82 82) u92 92),Z3412,Z3412⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3506,(R (R (R Z7176 u18 18) u82 82) u92 92),(R u65 Z22 65)⟩,⟨(R u79 Z751 79),(R Z4515 u96 96),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R Z1892 u38 38),Z5155,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u113 Z2745 113),Z5871,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u1 Z213 1),Z3688,(R (R Z7283 u18 18) u82 82),(R u1 Z213 1)⟩,⟨(R Z1153 u24 24),Z4732,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2189,(R (R (R Z5514 u42 42) u90 90) u106 106),Z2189,Z2189⟩,⟨(R Z2991 u42 42),(R (R Z6189 u18 18) u82 82),(R Z2991 u42 42),(R Z2991 u42 42)⟩⟩,⟨⟨Z476,Z3873,Z476,Z476⟩,⟨Z1407,(R (R Z4891 u72 72) u120 120),Z1407,Z1407⟩,⟨Z2344,(R (R Z5633 u42 42) u106 106),Z2344,Z2344⟩,⟨(R u127 Z3151 127),Z6535,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u15 Z634 15),Z4150,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1712,(R Z5033 u120 120),Z1712,Z1712⟩,⟨(R u113 Z2538 113),(R Z5752 u96 96),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u127 Z3260 127),(R (R Z6761 u18 18) u82 82),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3563,(R (R Z7217 u18 18) u82 82),(R u1 Z42 1)⟩,⟨(R u79 Z785 79),(R Z4550 u96 96),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R u102 Z1959 102),Z5188,(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R u102 (R u86 Z2799 86) 102),(R Z5984 u92 92),(R u102 (R u86 Z2799 86) 102),(R u102 (R u86 Z2799 86) 102)⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),Z3746,(R Z7567 u92 92),(R (R Z272 u22 22) u38 38)⟩,⟨Z1280,(R Z4755 u72 72),Z1280,Z1280⟩,⟨Z2237,(R (R Z5536 u90 90) u96 96),Z2237,Z2237⟩,⟨(R u63 Z3037 63),(R (R Z6214 u18 18) u82 82),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u15 Z518 15),Z3935,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1479,(R (R Z4952 u87 87) u90 90),Z1479,Z1479⟩,⟨Z2384,(R (R Z5665 u42 42) u106 106),Z2384,Z2384⟩,⟨Z3194,Z6587,Z3194,Z3194⟩⟩,⟨⟨Z686,(R Z4352 u87 87),Z686,Z686⟩,⟨Z1789,Z5052,Z1789,Z1789⟩,⟨Z2594,Z5779,Z2594,Z2594⟩,⟨(R u127 Z3296 127),Z6843,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3613,(R (R (R Z7235 u18 18) u82 82) u92 92),(R u1 Z104 1)⟩,⟨(R Z941 u20 20),(R (R Z4649 u42 42) u106 106),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R Z2002 u40 40),(R Z5441 u87 87),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R (R Z2883 u24 24) u40 40),(R (R Z6036 u18 18) u82 82),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨(R u79 Z341 79),Z3793,(R Z7655 u92 92),(R u79 Z341 79)⟩,⟨(R Z1309 u18 18),(R (R (R (R Z4819 u42 42) u72 72) u90 90) u106 106),(R Z1309 u18 18),(R Z1309 u18 18)⟩,⟨(R Z2264 u42 42),(R (R Z5563 u90 90) u120 120),(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨Z3085,Z6255,Z3085,Z3085⟩⟩,⟨⟨Z567,(R Z4018 u72 72),Z567,Z567⟩,⟨Z1507,(R Z4975 u90 90),Z1507,Z1507⟩,⟨(R Z2475 u40 40),(R Z5709 u96 96),(R Z2475 u40 40),(R Z2475 u40 40)⟩,⟨Z3219,Z6667,Z3219,Z3219⟩⟩,⟨⟨Z710,(R (R (R Z4395 u42 42) u90 90) u106 106),Z710,Z710⟩,⟨Z1826,(R (R (R Z5108 u42 42) u90 90) u106 106),Z1826,Z1826⟩,⟨Z2645,(R Z5829 u120 120),Z2645,Z2645⟩,⟨Z3357,(R (R Z6909 u18 18) u82 82),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3645,(R (R Z7254 u18 18) u82 82),(R Z164 u20 20)⟩,⟨(R u86 Z1059 86),Z4674,(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨Z2096,(R Z5486 u87 87),Z2096,Z2096⟩,⟨(R u113 Z2947 113),Z6139,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u1 Z426 1),Z3830,Z7726,(R u1 Z426 1)⟩,⟨Z1381,(R (R Z4858 u72 72) u96 96),Z1381,Z1381⟩,⟨(R Z2294 u106 106),Z5588,(R Z2294 u106 106),(R Z2294 u106 106)⟩,⟨Z3118,(R Z6452 u92 92),Z3118,Z3118⟩⟩,⟨⟨Z602,Z4082,Z602,Z602⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R (R Z5005 u42 42) u96 96) u106 106),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2514 49),(R (R (R Z5733 u42 42) u96 96) u106 106),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u63 Z3241 63),(R Z6719 u92 92),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u15 Z731 15),Z4446,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1853,Z5134,Z1853,Z1853⟩,⟨(R u84 Z2693 84),(R (R Z5849 u42 42) u106 106),(R u84 Z2693 84),(R u84 Z2693 84)⟩,⟨Z3436,(R (R Z7045 u18 18) u82 82),Z3436,Z3436⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3458,(R (R Z7051 u18 18) u82 82),(R u1 Z6 1)⟩,⟨(R u15 Z739 15),Z4464,(R u15 Z739 15),(R u15 Z739 15)⟩,⟨Z1858,(R (R (R Z5141 u42 42) u96 96) u106 106),Z1858,Z1858⟩,⟨(R u49 Z2712 49),(R Z5857 u120 120),(R u49 Z2712 49),(R u49 Z2712 49)⟩⟩,⟨⟨(R u84 Z177 84),Z3661,(R (R Z7262 u18 18) u82 82),(R u84 Z177 84)⟩,⟨(R u86 Z1110 86),Z4702,(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨(R Z2107 u42 42),(R (R (R (R Z5491 u42 42) u87 87) u106 106) u120 120),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u113 Z2958 113),Z6163,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u65 Z446 65),Z3847,Z7760,(R u65 Z446 65)⟩,⟨(R Z1389 u92 92),(R Z4866 u72 72),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2304,(R Z5602 u96 96),Z2304,Z2304⟩,⟨(R Z3123 u92 92),(R Z6474 u92 92),(R Z3123 u92 92),(R Z3123 u92 92)⟩⟩,⟨⟨Z613,Z4104,Z613,Z613⟩,⟨(R Z1630 u24 24),(R Z5010 u96 96),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u49 Z2524 49),(R Z5739 u96 96),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3249 127),Z6744,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3525,(R (R Z7187 u18 18) u82 82),(R u65 Z27 65)⟩,⟨(R u79 Z757 79),(R (R (R Z4526 u42 42) u96 96) u106 106),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u102 Z1899 102),Z5170,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R Z2774 u38 38),Z5918,(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨(R u65 Z232 65),Z3719,(R (R Z7288 u18 18) u82 82),(R u65 Z232 65)⟩,⟨Z1239,(R (R Z4740 u72 72) u96 96),Z1239,Z1239⟩,⟨Z2198,(R (R Z5521 u90 90) u96 96),Z2198,Z2198⟩,⟨(R (R Z3014 u90 90) u106 106),(R (R Z6195 u18 18) u82 82),(R (R Z3014 u90 90) u106 106),(R (R Z3014 u90 90) u106 106)⟩⟩,⟨⟨(R Z484 u42 42),Z3879,(R Z484 u42 42),(R Z484 u42 42)⟩,⟨Z1447,(R Z4903 u72 72),Z1447,Z1447⟩,⟨Z2352,(R Z5640 u120 120),Z2352,Z2352⟩,⟨(R u127 Z3163 127),Z6551,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z656 79),(R (R Z4164 u42 42) u106 106),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R (R Z1737 u38 38) u42 42),(R (R (R Z5039 u42 42) u106 106) u120 120),(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨(R u49 Z2544 49),Z5766,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u63 Z3266 63),(R Z6818 u92 92),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3575,(R (R Z7223 u18 18) u82 82),(R u65 Z66 65)⟩,⟨(R u49 (R u1 Z827 1) 49),(R (R Z4564 u42 42) u106 106),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u104 (R u102 Z1965 102) 104),(R (R Z5419 u87 87) u90 90),(R u104 (R u102 Z1965 102) 104),(R u104 (R u102 Z1965 102) 104)⟩,⟨(R u63 Z2815 63),Z6000,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u102 Z291 102),Z3760,(R Z7633 u92 92),(R u102 Z291 102)⟩,⟨Z1287,(R Z4764 u72 72),Z1287,Z1287⟩,⟨Z2247,(R (R Z5541 u90 90) u96 96),Z2247,Z2247⟩,⟨(R u127 Z3056 127),(R (R Z6220 u18 18) u82 82),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u79 Z539 79),(R Z3974 u72 72),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1492,(R (R (R Z4959 u42 42) u87 87) u106 106),Z1492,Z1492⟩,⟨(R Z2397 u106 106),(R (R Z5680 u42 42) u106 106),(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨Z3199,Z6607,Z3199,Z3199⟩⟩,⟨⟨Z692,(R Z4374 u90 90),Z692,Z692⟩,⟨Z1808,(R (R Z5088 u87 87) u90 90),Z1808,Z1808⟩,⟨(R u49 Z2609 49),(R Z5787 u120 120),(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3320,Z6853,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3618,(R (R Z7240 u18 18) u82 82),(R u65 Z126 65)⟩,⟨(R u88 (R u84 Z1003 84) 88),(R (R Z4657 u42 42) u106 106),(R u88 (R u84 Z1003 84) 88),(R u88 (R u84 Z1003 84) 88)⟩,⟨(R u104 Z2010 104),(R (R Z5458 u87 87) u96 96),(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u49 Z2920 49),Z6080,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R Z375 u40 40),Z3810,(R Z7682 u92 92),(R Z375 u40 40)⟩,⟨(R Z1314 u18 18),(R (R Z4827 u72 72) u96 96),(R Z1314 u18 18),(R Z1314 u18 18)⟩,⟨Z2277,(R (R (R (R Z5569 u42 42) u90 90) u106 106) u120 120),Z2277,Z2277⟩,⟨Z3094,Z6275,Z3094,Z3094⟩⟩,⟨⟨Z580,(R Z4034 u72 72),Z580,Z580⟩,⟨Z1519,Z4981,Z1519,Z1519⟩,⟨(R u104 Z2491 104),(R (R Z5714 u96 96) u120 120),(R u104 Z2491 104),(R u104 Z2491 104)⟩,⟨Z3226,Z6678,Z3226,Z3226⟩⟩,⟨⟨Z717,(R Z4408 u90 90),Z717,Z717⟩,⟨Z1834,Z5115,Z1834,Z1834⟩,⟨Z2664,(R (R Z5838 u42 42) u106 106),Z2664,Z2664⟩,⟨Z3378,(R (R Z6915 u18 18) u82 82),Z3378,Z3378⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3464,Z7128,(R u1 Z10 1)⟩,⟨(R u79 Z744 79),(R (R Z4486 u42 42) u106 106),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u104 Z1862 104),(R (R Z5145 u96 96) u120 120),(R u104 Z1862 104),(R u104 Z1862 104)⟩,⟨(R u113 Z2727 113),(R Z5861 u120 120),(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R u84 Z187 84),Z3668,(R (R Z7270 u18 18) u82 82),(R u84 Z187 84)⟩,⟨(R u88 (R u86 Z1118 86) 88),Z4716,(R u88 (R u86 Z1118 86) 88),(R u88 (R u86 Z1118 86) 88)⟩,⟨Z2125,(R Z5498 u87 87),Z2125,Z2125⟩,⟨Z2978,(R (R Z6174 u18 18) u82 82),Z2978,Z2978⟩⟩,⟨⟨(R u65 Z452 65),Z3858,Z7843,(R u65 Z452 65)⟩,⟨Z1395,(R (R (R Z4883 u42 42) u72 72) u106 106),Z1395,Z1395⟩,⟨Z2328,(R Z5606 u96 96),Z2328,Z2328⟩,⟨(R u63 Z3127 63),(R Z6490 u92 92),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R Z617 u92 92),Z4116,(R Z617 u92 92),(R Z617 u92 92)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5016,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2528 113),(R Z5743 u96 96),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 Z3253 127),(R (R (R Z6752 u18 18) u82 82) u92 92),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3540,(R (R Z7192 u18 18) u82 82),(R u65 Z32 65)⟩,⟨(R u15 Z762 15),(R Z4534 u96 96),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u102 Z1906 102),(R (R (R Z5175 u42 42) u106 106) u120 120),(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R (R Z2779 u22 22) u38 38),Z5956,(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩⟩,⟨⟨(R u65 Z239 65),Z3726,(R (R Z7292 u18 18) u82 82),(R u65 Z239 65)⟩,⟨Z1254,(R Z4745 u72 72),Z1254,Z1254⟩,⟨Z2214,(R Z5526 u90 90),Z2214,Z2214⟩,⟨Z3018,(R (R Z6200 u18 18) u82 82),Z3018,Z3018⟩⟩,⟨⟨(R Z506 u90 90),Z3883,(R Z506 u90 90),(R Z506 u90 90)⟩,⟨Z1464,(R Z4910 u96 96),Z1464,Z1464⟩,⟨(R (R Z2370 u38 38) u42 42),(R Z5653 u96 96),(R (R Z2370 u38 38) u42 42),(R (R Z2370 u38 38) u42 42)⟩,⟨Z3175,Z6563,Z3175,Z3175⟩⟩,⟨⟨(R u79 Z660 79),Z4184,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R Z1762 u106 106),(R Z5044 u120 120),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u113 Z2568 113),(R (R (R Z5771 u42 42) u106 106) u120 120),(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨(R u63 Z3270 63),(R Z6826 u92 92),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨Z88,Z3586,(R (R (R Z7227 u18 18) u82 82) u92 92),Z88⟩,⟨(R u113 (R u65 Z856 65) 113),(R (R Z4624 u42 42) u106 106),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u102 Z1975 102),(R (R (R (R Z5424 u42 42) u87 87) u90 90) u106 106),(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R u127 Z2846 127),Z6012,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u15 Z302 15),Z3764,(R Z7640 u92 92),(R u15 Z302 15)⟩,⟨Z1294,(R (R (R Z4802 u72 72) u87 87) u96 96),Z1294,Z1294⟩,⟨Z2251,(R Z5546 u90 90),Z2251,Z2251⟩,⟨(R u127 Z3063 127),(R (R Z6226 u18 18) u82 82),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z3992 u72 72) u87 87),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1497,(R Z4965 u87 87),Z1497,Z1497⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R (R Z5690 u42 42) u106 106) u120 120),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3209,Z6615,Z3209,Z3209⟩⟩,⟨⟨Z702,(R Z4381 u90 90),Z702,Z702⟩,⟨Z1814,(R (R (R Z5095 u42 42) u87 87) u106 106),Z1814,Z1814⟩,⟨(R u113 Z2623 113),(R (R Z5819 u42 42) u106 106),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3325,Z6892,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3633,(R (R Z7245 u18 18) u82 82),(R u65 Z130 65)⟩,⟨Z1023,(R (R (R Z4662 u42 42) u106 106) u120 120),Z1023,Z1023⟩,⟨Z2029,(R Z5465 u87 87),Z2029,Z2029⟩,⟨(R u49 Z2929 49),(R (R Z6102 u18 18) u82 82),(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z3816,Z7689,(R (R Z379 u24 24) u40 40)⟩,⟨Z1350,(R (R Z4849 u72 72) u96 96),Z1350,Z1350⟩,⟨Z2287,(R (R Z5574 u90 90) u120 120),Z2287,Z2287⟩,⟨Z3099,Z6315,Z3099,Z3099⟩⟩,⟨⟨Z588,(R Z4068 u90 90),Z588,Z588⟩,⟨(R u86 Z1546 86),(R Z4988 u120 120),(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨(R u104 Z2497 104),(R Z5726 u96 96),(R u104 Z2497 104),(R u104 Z2497 104)⟩,⟨(R u63 Z3232 63),Z6686,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z721,(R Z4420 u90 90),Z721,Z721⟩,⟨Z1846,Z5123,Z1846,Z1846⟩,⟨(R Z2673 u20 20),(R (R Z5842 u42 42) u106 106),(R Z2673 u20 20),(R Z2673 u20 20)⟩,⟨Z3395,(R (R Z7037 u18 18) u82 82),Z3395,Z3395⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3500,Z7142,(R u65 Z19 65)⟩,⟨(R u79 Z748 79),Z4510,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1871,(R (R Z5150 u42 42) u106 106),Z1871,Z1871⟩,⟨(R u113 Z2739 113),(R Z5867 u120 120),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3683,(R (R Z7280 u18 18) u82 82),(R u1 Z200 1)⟩,⟨Z1142,(R Z4724 u120 120),Z1142,Z1142⟩,⟨(R Z2133 u106 106),(R Z5509 u90 90),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R Z2988 u42 42),(R (R Z6184 u18 18) u82 82),(R Z2988 u42 42),(R Z2988 u42 42)⟩⟩,⟨⟨Z465,Z3864,Z465,Z465⟩,⟨Z1401,(R (R (R Z4887 u42 42) u72 72) u106 106),Z1401,Z1401⟩,⟨Z2341,Z5615,Z2341,Z2341⟩,⟨(R u63 Z3138 63),Z6512,(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨(R u15 Z622 15),Z4138,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5029 u42 42) u106 106),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2533 113),(R Z5749 u96 96),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u127 Z3257 127),(R (R Z6756 u18 18) u82 82),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3555,(R (R Z7201 u18 18) u82 82),(R u1 Z37 1)⟩,⟨(R u15 Z766 15),(R (R Z4542 u96 96) u120 120),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u104 (R u102 Z1952 102) 104),(R Z5180 u120 120),(R u104 (R u102 Z1952 102) 104),(R u104 (R u102 Z1952 102) 104)⟩,⟨(R u102 Z2796 102),(R (R Z5963 u18 18) u82 82),(R u102 Z2796 102),(R u102 Z2796 102)⟩⟩,⟨⟨Z258,Z3739,Z7365,Z258⟩,⟨Z1273,(R Z4750 u72 72),Z1273,Z1273⟩,⟨Z2229,(R (R Z5532 u90 90) u96 96),Z2229,Z2229⟩,⟨(R u63 Z3030 63),(R (R Z6210 u18 18) u82 82),(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨(R (R Z510 u90 90) u106 106),Z3922,(R (R Z510 u90 90) u106 106),(R (R Z510 u90 90) u106 106)⟩,⟨Z1470,Z4917,Z1470,Z1470⟩,⟨Z2378,(R Z5659 u96 96),Z2378,Z2378⟩,⟨Z3186,Z6580,Z3186,Z3186⟩⟩,⟨⟨Z679,(R Z4340 u87 87),Z679,Z679⟩,⟨Z1786,(R Z5048 u120 120),Z1786,Z1786⟩,⟨(R u113 Z2573 113),(R Z5776 u120 120),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨(R u63 Z3274 63),Z6834,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3593,(R (R (R Z7232 u18 18) u82 82) u92 92),(R u1 Z92 1)⟩,⟨Z935,Z4636,Z935,Z935⟩,⟨(R Z1998 u40 40),(R (R Z5430 u87 87) u90 90),(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨Z2870,Z6023,Z2870,Z2870⟩⟩,⟨⟨(R u15 Z315 15),Z3771,(R Z7647 u92 92),(R u15 Z315 15)⟩,⟨Z1301,(R (R Z4814 u72 72) u90 90),Z1301,Z1301⟩,⟨Z2261,(R (R (R Z5559 u42 42) u90 90) u106 106),Z2261,Z2261⟩,⟨Z3079,(R (R Z6231 u18 18) u82 82),Z3079,Z3079⟩⟩,⟨⟨(R u79 Z557 79),(R Z4000 u72 72),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1503,(R Z4971 u90 90),Z1503,Z1503⟩,⟨(R u127 (R u79 Z2446 79) 127),Z5704,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3215,Z6656,Z3215,Z3215⟩⟩,⟨⟨Z707,(R Z4390 u90 90),Z707,Z707⟩,⟨Z1820,(R (R Z5104 u90 90) u96 96),Z1820,Z1820⟩,⟨(R u113 Z2634 113),Z5823,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3351,(R (R Z6906 u18 18) u82 82),Z3351,Z3351⟩⟩⟩,⟨⟨⟨Z152,Z3641,(R (R Z7249 u18 18) u82 82),Z152⟩,⟨(R Z1048 u22 22),(R (R Z4668 u42 42) u106 106),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R u104 (R u102 Z2067 102) 104),(R Z5472 u87 87),(R u104 (R u102 Z2067 102) 104),(R u104 (R u102 Z2067 102) 104)⟩,⟨(R u113 Z2940 113),(R Z6124 u92 92),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u1 Z415 1),Z3827,Z7702,(R u1 Z415 1)⟩,⟨Z1361,(R (R Z4855 u72 72) u96 96),Z1361,Z1361⟩,⟨(R Z2291 u106 106),(R Z5583 u90 90),(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨Z3109,Z6428,Z3109,Z3109⟩⟩,⟨⟨Z593,(R Z4079 u96 96),Z593,Z593⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5001,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2509 49),(R Z5730 u96 96),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u63 Z3237 63),Z6703,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u15 Z727 15),(R Z4428 u96 96),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u104 Z1850 104),(R Z5127 u96 96),(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨Z2687,(R (R Z5846 u42 42) u106 106),Z2687,Z2687⟩,⟨Z3418,(R (R Z7042 u18 18) u82 82),Z3418,Z3418⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3517,(R (R Z7177 u18 18) u82 82),(R u65 Z23 65)⟩,⟨(R u79 Z752 79),(R Z4521 u96 96),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R Z1893 u38 38),Z5156,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨Z2750,(R Z5872 u120 120),Z2750,Z2750⟩⟩,⟨⟨(R u65 Z221 65),Z3697,(R (R Z7284 u18 18) u82 82),(R u65 Z221 65)⟩,⟨(R Z1154 u24 24),(R Z4733 u72 72),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2191,(R Z5517 u90 90),Z2191,Z2191⟩,⟨Z2992,(R (R Z6190 u18 18) u82 82),Z2992,Z2992⟩⟩,⟨⟨Z480,Z3874,Z480,Z480⟩,⟨Z1410,(R Z4893 u72 72),Z1410,Z1410⟩,⟨Z2345,(R (R Z5634 u42 42) u106 106),Z2345,Z2345⟩,⟨(R u127 Z3152 127),Z6539,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 Z645 79),Z4158,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R (R Z1733 u38 38) u42 42),Z5035,(R (R Z1733 u38 38) u42 42),(R (R Z1733 u38 38) u42 42)⟩,⟨(R u113 Z2540 113),(R (R Z5761 u42 42) u106 106),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u127 Z3261 127),(R (R Z6763 u18 18) u82 82),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3566,(R (R Z7218 u18 18) u82 82),(R u1 Z44 1)⟩,⟨(R u79 Z788 79),Z4558,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u104 (R u102 Z1961 102) 104),Z5189,(R u104 (R u102 Z1961 102) 104),(R u104 (R u102 Z1961 102) 104)⟩,⟨Z2806,Z5991,Z2806,Z2806⟩⟩,⟨⟨(R u86 Z281 86),Z3749,Z7588,(R u86 Z281 86)⟩,⟨(R Z1282 u90 90),(R Z4756 u72 72),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2238,(R (R Z5537 u90 90) u96 96),Z2238,Z2238⟩,⟨(R u127 Z3045 127),(R (R Z6215 u18 18) u82 82),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u15 Z519 15),Z3943,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1480,(R Z4953 u87 87),Z1480,Z1480⟩,⟨(R u102 Z2388 102),Z5666,(R u102 Z2388 102),(R u102 Z2388 102)⟩,⟨Z3195,Z6588,Z3195,Z3195⟩⟩,⟨⟨Z688,(R Z4356 u87 87),Z688,Z688⟩,⟨Z1791,Z5053,Z1791,Z1791⟩,⟨(R u49 Z2596 49),(R Z5783 u120 120),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨(R (R Z3316 u96 96) u120 120),Z6844,(R (R Z3316 u96 96) u120 120),(R (R Z3316 u96 96) u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3614,(R (R (R Z7236 u18 18) u82 82) u92 92),(R u65 Z115 65)⟩,⟨(R u84 Z951 84),(R (R Z4652 u42 42) u106 106),(R u84 Z951 84),(R u84 Z951 84)⟩,⟨(R u104 Z2004 104),(R (R (R Z5447 u42 42) u87 87) u106 106),(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R (R Z2884 u24 24) u40 40),(R Z6056 u92 92),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨(R u79 Z344 79),Z3794,(R Z7657 u92 92),(R u79 Z344 79)⟩,⟨(R Z1310 u18 18),(R (R Z4820 u72 72) u90 90),(R Z1310 u18 18),(R Z1310 u18 18)⟩,⟨(R Z2266 u42 42),(R Z5565 u90 90),(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨Z3086,Z6263,Z3086,Z3086⟩⟩,⟨⟨Z568,(R (R (R Z4022 u42 42) u72 72) u106 106),Z568,Z568⟩,⟨Z1510,(R (R Z4976 u90 90) u120 120),Z1510,Z1510⟩,⟨(R Z2476 u40 40),(R (R (R Z5710 u42 42) u96 96) u106 106),(R Z2476 u40 40),(R Z2476 u40 40)⟩,⟨Z3221,Z6668,Z3221,Z3221⟩⟩,⟨⟨Z712,(R (R (R Z4396 u42 42) u90 90) u106 106),Z712,Z712⟩,⟨Z1827,(R Z5109 u90 90),Z1827,Z1827⟩,⟨Z2647,Z5833,Z2647,Z2647⟩,⟨Z3359,(R (R Z6911 u18 18) u82 82),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3647,(R (R Z7255 u18 18) u82 82),(R Z165 u20 20)⟩,⟨(R Z1075 u87 87),Z4676,(R Z1075 u87 87),(R Z1075 u87 87)⟩,⟨Z2099,(R Z5487 u87 87),Z2099,Z2099⟩,⟨(R u113 Z2952 113),Z6151,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u65 Z434 65),Z3831,Z7731,(R u65 Z434 65)⟩,⟨Z1382,(R (R (R Z4861 u42 42) u72 72) u106 106),Z1382,Z1382⟩,⟨Z2295,(R Z5595 u120 120),Z2295,Z2295⟩,⟨(R Z3119 u92 92),(R Z6456 u92 92),(R Z3119 u92 92),(R Z3119 u92 92)⟩⟩,⟨⟨Z604,Z4090,Z604,Z604⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5006 u96 96),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2515 49),(R (R (R Z5734 u42 42) u96 96) u106 106),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u63 Z3242 63),Z6722,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u15 Z732 15),Z4450,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1854,(R Z5135 u120 120),Z1854,Z1854⟩,⟨(R Z2694 u120 120),(R (R (R Z5850 u42 42) u106 106) u120 120),(R Z2694 u120 120),(R Z2694 u120 120)⟩,⟨Z3437,(R (R Z7047 u18 18) u82 82),Z3437,Z3437⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35522 ok35522)
