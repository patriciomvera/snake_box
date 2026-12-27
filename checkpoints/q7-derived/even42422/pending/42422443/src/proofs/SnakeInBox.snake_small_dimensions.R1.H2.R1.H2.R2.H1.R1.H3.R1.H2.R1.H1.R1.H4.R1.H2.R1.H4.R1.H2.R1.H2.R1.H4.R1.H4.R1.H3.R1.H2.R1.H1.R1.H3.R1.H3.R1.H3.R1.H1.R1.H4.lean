import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1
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
private def s31036 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3293443) (lf 90117) (lf 90117)) (node (lf 1269911) (lf 7084252369413516525592) (lf 1269911) (lf 1269911)) (node (lf 1736836) (lf 1044957718224109576) (lf 1736836) (lf 1736836)) (node (lf 16040911015) (lf 7305676342096147333132) (lf 16040911015) (lf 16040911015))) (node (node (lf 83572548509828) (lf 3408193) (lf 83572548509828) (lf 83572548509828)) (node (lf 7046832165) (lf 7822284264148849655836) (lf 7046832165) (lf 7046832165)) (node (lf 8781650092566125265038) (lf 945860936248999974) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 62129856946225) (lf 9002947938064399990804) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 936836693155217544) (lf 3482023) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 12416606357) (lf 14227767372) (lf 12416606357) (lf 12416606357)) (node (lf 1745045) (lf 1062977062656868447) (lf 1745045) (lf 1745045)) (node (lf 8121147507) (lf 9003001990056021557284) (lf 8121147507) (lf 8121147507))) (node (node (lf 12416393367) (lf 16107462768) (lf 12416393367) (lf 12416393367)) (node (lf 33539064422427) (lf 1135012667535917120) (lf 33539064422427) (lf 33539064422427)) (node (lf 121510733455517) (lf 909801896485978120) (lf 121510733455517) (lf 121510733455517)) (node (lf 139105067245789) (lf 990907372917112880) (lf 139105067245789) (lf 139105067245789)))) (node (node (node (lf 729663413244969092) (lf 3277077) (lf 729663413244969092) (lf 729663413244969092)) (node (lf 6509830169) (lf 131951596797976) (lf 6509830169) (lf 6509830169)) (node (lf 126458200121478) (lf 1044912086343999500) (lf 126458200121478) (lf 126458200121478)) (node (lf 136355080093924) (lf 8560181039900245147660) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 15944059559941) (lf 3342667) (lf 15944059559941) (lf 15944059559941)) (node (lf 837765199679471754) (lf 9298122869240100470812) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 62128917192781) (lf 127556167467056) (lf 62128917192781) (lf 62128917192781)) (node (lf 9445818464107210014928) (lf 765702099828031524) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 1220629) (lf 3416479) (lf 1220629) (lf 1220629)) (node (lf 846777896962130068) (lf 131955757547606) (lf 846777896962130068) (lf 846777896962130068)) (node (lf 16711852185) (lf 8559919828922833928200) (lf 16711852185) (lf 16711852185)) (node (lf 9150697582724241866934) (lf 8707691956389057855526) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 14698127515) (lf 1080977171206242382) (lf 14698127515) (lf 14698127515)) (node (lf 9224227824150619963546) (lf 131948912312396) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1827023) (lf 8707691939896383438856) (lf 1827023) (lf 1827023)) (node (lf 9445872513900345000124) (lf 8117504239017405317170) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 1220741) (lf 3178789) (lf 1220741) (lf 1220741)) (node (lf 1351843) (lf 1134990677303197720) (lf 1351843) (lf 1351843)) (node (lf 99740291233316286277107722) (lf 945837291984273428) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 1941613) (lf 7674584206371291693076) (lf 1941613) (lf 1941613))) (node (node (lf 5301739535) (lf 3424599) (lf 5301739535) (lf 5301739535)) (node (lf 131403384971407) (lf 131953073193006) (lf 131403384971407) (lf 131403384971407)) (node (lf 63227757764691) (lf 1062958370959122502) (lf 63227757764691) (lf 63227757764691)) (node (lf 16443662547) (lf 8707664933691781955620) (lf 16443662547) (lf 16443662547))) (node (node (lf 10268876933) (lf 864780748316999696) (lf 10268876933) (lf 10268876933)) (node (lf 100617327796375) (lf 95663954690094) (lf 100617327796375) (lf 100617327796375)) (node (lf 8191345281055680184474) (lf 9002677715489687502856) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 16712114361) (lf 6936777505910978658346) (lf 16712114361) (lf 16712114361))) (node (node (lf 85837127537679366701088780) (lf 102264245534736) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 139101174472861) (lf 1135023662652194900) (lf 139101174472861) (lf 139101174472861)) (node (lf 1925351) (lf 8117504215927661133832) (lf 1925351) (lf 1925351)) (node (lf 2056439) (lf 8560280145480326545468) (lf 2056439) (lf 2056439)))) (node (node (node (lf 13355901063) (lf 3162419) (lf 13355901063) (lf 13355901063)) (node (lf 1035927981531652258) (lf 105563585773596) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 59928820162573) (lf 936838888822538276) (lf 59928820162573) (lf 59928820162573)) (node (lf 7584211023) (lf 1044916484390125588) (lf 7584211023) (lf 7584211023))) (node (node (lf 44533509398537) (lf 3473761) (lf 44533509398537) (lf 44533509398537)) (node (lf 62126769446929) (lf 116560715481146) (lf 62126769446929) (lf 62126769446929)) (node (lf 51132995624981) (lf 1044957723055947856) (lf 51132995624981) (lf 51132995624981)) (node (lf 13724936103172250566740) (lf 7674755351953225105444) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 14429659287) (lf 11677491246) (lf 14429659287) (lf 14429659287)) (node (lf 66524816023577) (lf 864793389479493690) (lf 66524816023577) (lf 66524816023577)) (node (lf 68725987057749) (lf 6789149491433807593480) (lf 68725987057749) (lf 68725987057749)) (node (lf 16846315739) (lf 990895278289027120) (lf 16846315739) (lf 16846315739))) (node (node (lf 8117414157133615939732) (lf 864770299735310352) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 96718788228421268288241712) (lf 1004384089891045384) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 1908965) (lf 6789068428839538032652) (lf 1908965) (lf 1908965)) (node (lf 8658034753) (lf 9002956978249003581520) (lf 8658034753) (lf 8658034753))))) (node (node (node (node (lf 155659) (lf 3457287) (lf 155659) (lf 155659)) (node (lf 1237135) (lf 702645111196188696) (lf 1237135) (lf 1237135)) (node (lf 1630279) (lf 1098983321566609416) (lf 1630279) (lf 1630279)) (node (lf 9076870068535266164902) (lf 846753699786522636) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 9597722763) (lf 3522881) (lf 9597722763) (lf 9597722763)) (node (lf 3825606665) (lf 954848888547278876) (lf 3825606665) (lf 3825606665)) (node (lf 53331750412365) (lf 1044926379995160614) (lf 53331750412365) (lf 53331750412365)) (node (lf 62129722499121) (lf 8707854076080038838292) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 5570224147) (lf 3277173) (lf 5570224147) (lf 5570224147)) (node (lf 16443220147) (lf 16643981388) (lf 16443220147) (lf 16443220147)) (node (lf 134705007206549) (lf 1099008059235991647) (lf 134705007206549) (lf 134705007206549)) (node (lf 7986798679) (lf 765703199339659302) (lf 7986798679) (lf 7986798679))) (node (node (lf 101715631349897) (lf 864791194952532022) (lf 101715631349897) (lf 101715631349897)) (node (lf 94902964506261946789871642) (lf 113256140750924) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 121510666338460) (lf 1044909887320358920) (lf 121510666338460) (lf 121510666338460)) (node (lf 141304224719085) (lf 1044956066809086000) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 2483101701) (lf 3375385) (lf 2483101701) (lf 2483101701)) (node (lf 10805813401) (lf 8043600154838469885976) (lf 10805813401) (lf 10805813401)) (node (lf 7047012361) (lf 1098955282677751820) (lf 7047012361) (lf 7047012361)) (node (lf 7315742795) (lf 8560226075896518934540) (lf 7315742795) (lf 7315742795))) (node (node (lf 9887797105876965343236) (lf 3440975) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 8633913991695749628042) (lf 1134992876326617116) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 7583965201) (lf 1044957721042681906) (lf 7583965201) (lf 7583965201)) (node (lf 1153054011731804368) (lf 828752495148138532) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 10182728842672787832836) (lf 3359103) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 1098981675118133396) (lf 131956025983066) (lf 1098981675118133396) (lf 1098981675118133396)) (node (lf 136353804877976) (lf 6272559592575707807752) (lf 136353804877976) (lf 136353804877976)) (node (lf 13872528070710259515496) (lf 8560199068592405823526) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 14698111115) (lf 138549404860512) (lf 14698111115) (lf 14698111115)) (node (lf 68723839311931) (lf 1135043453861691468) (lf 68723839311931) (lf 68723839311931)) (node (lf 106390194929471084095471648) (lf 8707709954294892953608) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 1056891) (lf 8560280139982768406578) (lf 1056891) (lf 1056891)))) (node (node (node (lf 4764803079) (lf 3326245) (lf 4764803079) (lf 4764803079)) (node (lf 1351717) (lf 954846690329395224) (lf 1351717) (lf 1351717)) (node (lf 119860593516682) (lf 1044916484390510612) (lf 119860593516682) (lf 119860593516682)) (node (lf 13429734148749317144652) (lf 8707601874500905631764) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 9731956871) (lf 3490139) (lf 9731956871) (lf 9731956871)) (node (lf 1071961176664260750) (lf 105565330604086) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 102158438020455122562727954) (lf 1004417079669555274) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16846315731) (lf 8560118002699601379364) (lf 16846315731) (lf 16846315731))) (node (node (lf 7822122132367603810436) (lf 1080953530431176720) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 9076653869361651925142) (lf 8855392014166615818286) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1810525) (lf 6567779555349635563528) (lf 1810525) (lf 1810525)) (node (lf 16712016057) (lf 846774590507466800) (lf 16712016057) (lf 16712016057))) (node (node (lf 121506572230805) (lf 116557896908816) (lf 121506572230805) (lf 121506572230805)) (node (lf 532543) (lf 1117012562409160794) (lf 532543) (lf 532543)) (node (lf 1925283) (lf 8117513223126915891208) (lf 1925283) (lf 1925283)) (node (lf 2023663) (lf 8560280150977884684358) (lf 2023663) (lf 2023663)))) (node (node (node (lf 1677795335) (lf 3359031) (lf 1677795335) (lf 1677795335)) (node (lf 3288653861) (lf 117658213859356) (lf 3288653861) (lf 3288653861)) (node (lf 100949364644900102929465358) (lf 1044940127917113380) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16175194347) (lf 7453286327881157722132) (lf 16175194347) (lf 16175194347))) (node (node (lf 82209907429036952849072136) (lf 3162467) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 11289668611578869858322) (lf 136351925076026) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 1745107) (lf 990907373118521426) (lf 1745107) (lf 1745107)) (node (lf 139104664576213) (lf 9002920925262728740900) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 14429642887) (lf 12483584058) (lf 14429642887) (lf 14429642887)) (node (lf 16711622839) (lf 1135009369001033786) (lf 16711622839) (lf 16711622839)) (node (lf 68725987057693) (lf 8560036922513145774088) (lf 68725987057693) (lf 68725987057693)) (node (lf 16846119099) (lf 990900775847247920) (lf 16846119099) (lf 16846119099))) (node (node (lf 270359) (lf 981863889644388368) (lf 270359) (lf 270359)) (node (lf 106115557171361) (lf 860278797419986952) (lf 106115557171361) (lf 106115557171361)) (node (lf 15906676901) (lf 6789140486433576091660) (lf 15906676901) (lf 15906676901)) (node (lf 17249050873) (lf 9003074071839315427408) (lf 17249050873) (lf 17249050873))))) (node (node (node (node (lf 1204357) (lf 3293453) (lf 1204357) (lf 1204357)) (node (lf 8191210140627507527822) (lf 102264782405656) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 5839052807) (lf 738667311078342668) (lf 5839052807) (lf 5839052807)) (node (lf 8121098345) (lf 990868890009862156) (lf 8121098345) (lf 8121098345))) (node (node (lf 11476787339) (lf 3342663) (lf 11476787339) (lf 11476787339)) (node (lf 10920940896786177097736) (lf 1080949679992700956) (lf 10920940896786177097736) (lf 10920940896786177097736)) (node (lf 7583965263) (lf 1044928579018416170) (lf 7583965263) (lf 7583965263)) (node (lf 111225898279995991730552880) (lf 6789149506826970382372) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 10403094675) (lf 3375481) (lf 10403094675) (lf 10403094675)) (node (lf 12685090981) (lf 131955220676686) (lf 12685090981) (lf 12685090981)) (node (lf 12618104422856248573974) (lf 6272523563778688778248) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 16712130791) (lf 846767993437683750) (lf 16712130791) (lf 16712130791))) (node (node (lf 6789122479188201341064) (lf 105564055797824) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 103916399648923) (lf 1135023662652096588) (lf 103916399648923) (lf 103916399648923)) (node (lf 138553297895580) (lf 7674647250169005228040) (lf 138553297895580) (lf 138553297895580)) (node (lf 141304224653501) (lf 1099008059235991600) (lf 141304224653501) (lf 141304224653501)))) (node (node (node (lf 9463472261) (lf 3391773) (lf 9463472261) (lf 9463472261)) (node (lf 12953329817) (lf 8043618169236979400728) (lf 12953329817) (lf 12953329817)) (node (lf 1477237857751449608) (lf 81370236190740) (lf 1477237857751449608) (lf 1477237857751449608)) (node (lf 16846266603) (lf 9003001976861882023948) (lf 16846266603) (lf 16846266603))) (node (node (lf 702640716170477700) (lf 3260753) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 25841409253391) (lf 102266258800686) (lf 25841409253391) (lf 25841409253391)) (node (lf 16107839694) (lf 1044957721713770556) (lf 16107839694) (lf 16107839694)) (node (lf 7852679219) (lf 945846087204601892) (lf 7852679219) (lf 7852679219))) (node (node (lf 10182981046451145187332) (lf 3473791) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 93696104730989123407855654) (lf 16643981408) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 51133398278219) (lf 6936642379230459625480) (lf 51133398278219) (lf 51133398278219)) (node (lf 13872528070710125199416) (lf 9003056034351061729318) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 15944730714125) (lf 85771570872336) (lf 15944730714125) (lf 15944730714125)) (node (lf 12953559227) (lf 1117005965339394126) (lf 12953559227) (lf 12953559227)) (node (lf 942183) (lf 8560181037701221892104) (lf 942183) (lf 942183)) (node (lf 974959) (lf 8560136028093227171896) (lf 974959) (lf 974959)))) (node (node (node (lf 79187223900077411688054791) (lf 3244331) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (node (lf 1368103) (lf 9298140881439586730008) (lf 1368103) (lf 1368103)) (node (lf 51132727140427) (lf 1098959680724262932) (lf 51132727140427) (lf 51132727140427)) (node (lf 139104396091627) (lf 765693303735009300) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 13892706443) (lf 3244381) (lf 13892706443) (lf 13892706443)) (node (lf 3288719377) (lf 117659958689846) (lf 3288719377) (lf 3288719377)) (node (lf 133605361361107) (lf 1044946171204460618) (lf 133605361361107) (lf 133605361361107)) (node (lf 2007157) (lf 7674692301558441803812) (lf 2007157) (lf 2007157))) (node (node (lf 3691192343) (lf 819744752580083736) (lf 3691192343) (lf 3691192343)) (node (lf 4362543159) (lf 7084387493895012302902) (lf 4362543159) (lf 4362543159)) (node (lf 53332555816989) (lf 7453223270889304653832) (lf 53332555816989) (lf 53332555816989)) (node (lf 8389615723) (lf 1044932977064558640) (lf 8389615723) (lf 8389615723))) (node (node (lf 121506840682645) (lf 131951059927056) (lf 121506840682645) (lf 121506840682645)) (node (lf 1581247) (lf 105012756471820) (lf 1581247) (lf 1581247)) (node (lf 7315726437) (lf 8560280116893024223240) (lf 7315726437) (lf 7315726437)) (node (lf 9445859000902036996286) (lf 8117513259410799607882) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 204809) (lf 3359035) (lf 204809) (lf 204809)) (node (lf 3825606695) (lf 136349911810076) (lf 3825606695) (lf 3825606695)) (node (lf 114912858300559) (lf 1098968476817285156) (lf 114912858300559) (lf 114912858300559)) (node (lf 16040943823) (lf 6936804515414115024916) (lf 16040943823) (lf 16040943823))) (node (node (lf 88520417976457) (lf 3342691) (lf 88520417976457) (lf 88520417976457)) (node (lf 12282388627) (lf 116561118134336) (lf 12282388627) (lf 12282388627)) (node (lf 134705007206611) (lf 1062972121699680338) (lf 134705007206611) (lf 134705007206611)) (node (lf 16980582645) (lf 8707800041680603316260) (lf 16980582645) (lf 16980582645))) (node (node (lf 31337759285257) (lf 622627) (lf 31337759285257) (lf 31337759285257)) (node (lf 12953526425) (lf 105559559340096) (lf 12953526425) (lf 12953526425)) (node (lf 68725718491165) (lf 6567806576947399835656) (lf 68725718491165) (lf 68725718491165)) (node (lf 70926889558077) (lf 990902974870536240) (lf 70926889558077) (lf 70926889558077))) (node (node (lf 188431) (lf 1134986279256686608) (lf 188431) (lf 188431)) (node (lf 9445602264933595545760) (lf 891787499385962504) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 7047274567) (lf 7748371178268217606156) (lf 7047274567) (lf 7047274567)) (node (lf 17249018049) (lf 8707908153360427843666) (lf 17249018049) (lf 17249018049))))) (node (node (node (node (lf 1335431) (lf 3490065) (lf 1335431) (lf 1335431)) (node (lf 4362346525) (lf 116558433779736) (lf 4362346525) (lf 4362346525)) (node (lf 118211393151111) (lf 936825694683004940) (lf 118211393151111) (lf 118211393151111)) (node (lf 136905372803301) (lf 6936804511016068513804) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 13624500363) (lf 3162443) (lf 13624500363) (lf 13624500363)) (node (lf 10994736874783047434250) (lf 954848889352650780) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 62127843434513) (lf 108864469516336) (lf 62127843434513) (lf 62127843434513)) (node (lf 141303419347177) (lf 8117315080136474017828) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 12013756563) (lf 3539321) (lf 12013756563) (lf 12013756563)) (node (lf 16443187365) (lf 14227865684) (lf 16443187365) (lf 16443187365)) (node (lf 9076798001593970114710) (lf 7453115184498247565320) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16577880247) (lf 6936777503711955402790) (lf 16577880247) (lf 16577880247))) (node (node (lf 6107389979) (lf 116553870311459) (lf 6107389979) (lf 6107389979)) (node (lf 138001260044443) (lf 119853210615884) (lf 138001260044443) (lf 138001260044443)) (node (lf 778327) (lf 7674674271766769500168) (lf 778327) (lf 778327)) (node (lf 139104664395965) (lf 7748542335944778924082) (lf 139104664395965) (lf 139104664395965)))) (node (node (node (lf 10000375941) (lf 3440927) (lf 10000375941) (lf 10000375941)) (node (lf 303139) (lf 9298023787849274884120) (lf 303139) (lf 303139)) (node (lf 50032947060747) (lf 909808494965243924) (lf 50032947060747) (lf 50032947060747)) (node (lf 16040943787) (lf 738671705970737172) (lf 16040943787) (lf 16040943787))) (node (node (lf 85771370446980) (lf 3277139) (lf 85771370446980) (lf 85771370446980)) (node (lf 91277957943850287122137102) (lf 116559910174766) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 131955422773392) (lf 945864779774967878) (lf 131955422773392) (lf 131955422773392)) (node (lf 8255332403) (lf 1098968476816900132) (lf 8255332403) (lf 8255332403))) (node (node (lf 10537312403) (lf 734170311808974864) (lf 10537312403) (lf 10537312403)) (node (lf 101717107957911) (lf 138555109113976) (lf 101717107957911) (lf 101717107957911)) (node (lf 138003542139091) (lf 7748299118475156291592) (lf 138003542139091) (lf 138003542139091)) (node (lf 16712130745) (lf 936842186350526506) (lf 16712130745) (lf 16712130745))) (node (node (lf 51129237020685) (lf 702640713149677584) (lf 51129237020685) (lf 51129237020685)) (node (lf 16980091067) (lf 8855419056655101018196) (lf 16980091067) (lf 16980091067)) (node (lf 1892581) (lf 8117477194329896861704) (lf 1892581) (lf 1892581)) (node (lf 2105591) (lf 8707854095871248138296) (lf 2105591) (lf 2105591)))) (node (node (node (lf 13355786375) (lf 3359023) (lf 13355786375) (lf 13355786375)) (node (lf 100617059360903) (lf 9298275989428408090648) (lf 100617059360903) (lf 100617059360903)) (node (lf 51132458688525) (lf 90166329212964) (lf 51132458688525) (lf 51132458688525)) (node (lf 138554573168874) (lf 891794094777827348) (lf 138554573168874) (lf 138554573168874))) (node (node (lf 1187857) (lf 3318163) (lf 1187857) (lf 1187857)) (node (lf 62125695688721) (lf 136351656640566) (lf 62125695688721) (lf 62125695688721)) (node (lf 1089988771796639890) (lf 1098989367538212938) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 112434676557187077582389332) (lf 8707709969688055742500) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 84023517546404981246148614) (lf 864780749122306076) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 8120639543) (lf 864791189114060854) (lf 8120639543) (lf 8120639543)) (node (lf 68725718605901) (lf 8560027915313891016712) (lf 68725718605901) (lf 68725718605901)) (node (lf 16980599027) (lf 1044936275599491120) (lf 16980599027) (lf 16980599027))) (node (node (lf 121508719730837) (lf 819734303461523472) (lf 121508719730837) (lf 121508719730837)) (node (lf 1581121) (lf 127556167467103) (lf 1581121) (lf 1581121)) (node (lf 7315693605) (lf 9003056017858387312648) (lf 7315693605) (lf 7315693605)) (node (lf 8658067553) (lf 8707908148962381332554) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 684626317392527492) (lf 3178813) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 7046897703) (lf 8855256896282189807644) (lf 7046897703) (lf 7046897703)) (node (lf 113813078204559) (lf 860288695038050342) (lf 113813078204559) (lf 113813078204559)) (node (lf 16040714415) (lf 8560199058696801173524) (lf 16040714415) (lf 16040714415))) (node (node (lf 720655664502898824) (lf 3342701) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 133603213631667) (lf 131954281152576) (lf 133603213631667) (lf 133603213631667)) (node (lf 1810645) (lf 1044957723861254236) (lf 1810645) (lf 1810645)) (node (lf 16980549861) (lf 8707809048879858073636) (lf 16980549861) (lf 16980549861))) (node (node (lf 10330428900450345598984) (lf 14362632278) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 1116998273120780440) (lf 8855365002464456196160) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 105181121531399715726917660) (lf 801715503818473480) (lf 105181121531399715726917660) (lf 105181121531399715726917660)) (node (lf 68726792364093) (lf 945870276460675120) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 1319063) (lf 1080943082923098128) (lf 1319063) (lf 1319063)) (node (lf 614467) (lf 990866690986729480) (lf 614467) (lf 614467)) (node (lf 16577798375) (lf 9002749775282748817420) (lf 16577798375) (lf 16577798375)) (node (lf 3187075) (lf 9003074085033454960744) (lf 3187075) (lf 3187075)))))) (node (node (node (node (node (lf 155653) (lf 3318163) (lf 155653) (lf 155653)) (node (lf 1269903) (lf 702645109854011416) (lf 1269903) (lf 1269903)) (node (lf 1867908) (lf 1062924286098661384) (lf 1867908) (lf 1867908)) (node (lf 16577781959) (lf 8560054939110678544396) (lf 16577781959) (lf 16577781959))) (node (node (lf 2885787659) (lf 3440961) (lf 2885787659) (lf 2885787659)) (node (lf 3825508361) (lf 864776896805077020) (lf 3825508361) (lf 3825508361)) (node (lf 8781650092016033906830) (lf 945847187588923430) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 70926084186217) (lf 8117513229723985657876) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 1543675923) (lf 3506545) (lf 1543675923) (lf 1543675923)) (node (lf 16443187379) (lf 14630469708) (lf 16443187379) (lf 16443187379)) (node (lf 16443416725) (lf 1062977070374420584) (lf 16443416725) (lf 16443416725)) (node (lf 8121147495) (lf 8707908128071660404772) (lf 8121147495) (lf 8121147495))) (node (node (lf 101715094446217) (lf 16107044931) (lf 101715094446217) (lf 101715094446217)) (node (lf 67624059232299) (lf 9298239982621621616704) (lf 67624059232299) (lf 67624059232299)) (node (lf 139103053766813) (lf 936823494652854280) (lf 139103053766813) (lf 139103053766813)) (node (lf 139105067180253) (lf 1044950569250865200) (lf 139105067180253) (lf 139105067180253)))) (node (node (node (lf 1089541) (lf 3293461) (lf 1089541) (lf 1089541)) (node (lf 4362346513) (lf 136349643374616) (lf 4362346513) (lf 4362346513)) (node (lf 1035945575865442438) (lf 1044957718492545036) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 136355549880550) (lf 7748542315054057996300) (lf 136355549880550) (lf 136355549880550))) (node (node (lf 42333143965709) (lf 3391821) (lf 42333143965709) (lf 42333143965709)) (node (lf 1053944579064422562) (lf 981870487116922908) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 53331750395921) (lf 127550328922160) (lf 53331750395921) (lf 53331750395921)) (node (lf 1153054011731837160) (lf 8560054952304818077732) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 15944596496403) (lf 3441021) (lf 15944596496403) (lf 15944596496403)) (node (lf 1098981675520901284) (lf 136353804124246) (lf 1098981675520901284) (lf 1098981675520901284)) (node (lf 16644751572) (lf 8707493781512778776584) (lf 16644751572) (lf 16644751572)) (node (lf 2039929) (lf 7453331373773036159014) (lf 2039929) (lf 2039929))) (node (node (lf 12550627475) (lf 117658683703382) (lf 12550627475) (lf 12550627475)) (node (lf 9224227823600260169882) (lf 136347495694412) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 12987084341976450695248) (lf 9002839845076273135624) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 9445872513899808129212) (lf 9002947954557074407474) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 1351813) (lf 3227941) (lf 1351813) (lf 1351813)) (node (lf 1368227) (lf 927825092565123096) (lf 1368227) (lf 1368227)) (node (lf 99740291233317385788735498) (lf 1004418175557320724) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 68727060930637) (lf 7748371182666264117268) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 3154239495) (lf 3539287) (lf 3154239495) (lf 3154239495)) (node (lf 131403384938639) (lf 136351119769646) (lf 131403384938639) (lf 131403384938639)) (node (lf 102158438020456222141603906) (lf 1062972120894373958) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16443662515) (lf 6936804524210208047140) (lf 16443662515) (lf 16443662515))) (node (node (lf 117108257235077) (lf 89619861962768) (lf 117108257235077) (lf 117108257235077)) (node (lf 135801968418983) (lf 1080959575597350958) (lf 135801968418983) (lf 135801968418983)) (node (lf 9224371956933029675162) (lf 6125057697579801018376) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 17249018089) (lf 8117369126630537445418) (lf 17249018089) (lf 17249018089))) (node (node (lf 85837127663781805736280084) (lf 105562780467216) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 16980091037) (lf 981902372954128470) (lf 16980091037) (lf 16980091037)) (node (lf 1990887) (lf 8560226073697495678984) (lf 1990887) (lf 1990887)) (node (lf 2056431) (lf 8707908141265799938108) (lf 2056431) (lf 2056431)))) (node (node (node (lf 13356032135) (lf 3227955) (lf 13356032135) (lf 13356032135)) (node (lf 1035923583015338118) (lf 10469605404) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 59929625468941) (lf 945846088077295652) (lf 59929625468941) (lf 59929625468941)) (node (lf 7584210991) (lf 1062930883168043028) (lf 7584210991) (lf 7584210991))) (node (node (lf 82208726765350394861289480) (lf 3490145) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 11216124835161333678096) (lf 117660227125306) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 64327135158293) (lf 1062963868517261392) (lf 64327135158293) (lf 64327135158293)) (node (lf 139104933028083) (lf 7748542328248197529636) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 12282159251) (lf 12214255651) (lf 12282159251) (lf 12282159251)) (node (lf 8120639513) (lf 1135009369000869946) (lf 8120639513) (lf 8120639513)) (node (lf 53332555767837) (lf 6936723444023752441864) (lf 53332555767837) (lf 53332555767837)) (node (lf 16846315707) (lf 1044938474622779440) (lf 16846315707) (lf 16846315707))) (node (node (lf 8117414157133615939724) (lf 9298023783451228373008) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 96718788228421268288241696) (lf 738665109907603464) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 15638241445) (lf 8559955859918876213260) (lf 15638241445) (lf 15638241445)) (node (lf 8657969249) (lf 8560280156475442823248) (lf 8657969249) (lf 8657969249))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3178765) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1826967) (lf 9297861658262689251352) (lf 1826967) (lf 1826967)) (node (lf 5839118407) (lf 1098953083654496264) (lf 5839118407) (lf 5839118407)) (node (lf 1908841) (lf 909804095509233676) (lf 1908841) (lf 1908841))) (node (node (lf 10403029131) (lf 3547567) (lf 10403029131) (lf 10403029131)) (node (lf 7046897713) (lf 963856087936237596) (lf 7046897713) (lf 7046897713)) (node (lf 62127843434573) (lf 1062954526560845862) (lf 62127843434573) (lf 62127843434573)) (node (lf 62129454063665) (lf 8707908119275567382548) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 5570256915) (lf 3309941) (lf 5570256915) (lf 5570256915)) (node (lf 12013838485) (lf 16912449612) (lf 12013838485) (lf 12013838485)) (node (lf 16443416725) (lf 5460866824533992112136) (lf 16443416725) (lf 16443416725)) (node (lf 7986798647) (lf 6936741474914936373286) (lf 7986798647) (lf 7986798647))) (node (node (lf 10805780617) (lf 1135007172595253302) (lf 10805780617) (lf 10805780617)) (node (lf 94905178124558541550665754) (lf 1135020364117164108) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1135028616763703452) (lf 1062924286098276360) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 141304224719069) (lf 1062970465587003440) (lf 141304224719069) (lf 141304224719069)))) (node (node (node (lf 1409392645) (lf 3424537) (lf 1409392645) (lf 1409392645)) (node (lf 10805813393) (lf 819738701508034584) (lf 10805813393) (lf 10805813393)) (node (lf 7047094281) (lf 860278798225293332) (lf 7047094281) (lf 7047094281)) (node (lf 7315742763) (lf 8117513225325939146764) (lf 7315742763) (lf 7315742763))) (node (node (lf 9887797112474035109892) (lf 3457359) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 1433647) (lf 9150666010240467468316) (lf 1433647) (lf 1433647)) (node (lf 62128917192721) (lf 1044940129259290680) (lf 62128917192721) (lf 62128917192721)) (node (lf 1153054011597586640) (lf 846766893926055972) (lf 1153054011597586640) (lf 1153054011597586640))) (node (node (lf 10182981046451145187346) (lf 3383707) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 1098981675520786580) (lf 136354072559706) (lf 1098981675520786580) (lf 1098981675520786580)) (node (lf 16644751512) (lf 666607514862911496) (lf 16644751512) (lf 16644751512)) (node (lf 13872528070710259515448) (lf 8560226090190170095654) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 14698373275) (lf 83572547584016) (lf 14698373275) (lf 14698373275)) (node (lf 68723570860061) (lf 954876377143345230) (lf 68723570860061) (lf 68723570860061)) (node (lf 12987084341976450596896) (lf 9002857859474782650376) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 1056887) (lf 9003001997752602951730) (lf 1056887) (lf 1056887)))) (node (node (node (lf 4764852231) (lf 3424553) (lf 4764852231) (lf 4764852231)) (node (lf 1315106069256880132) (lf 9298113859841822457880) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 128656686538890) (lf 1044957719029415956) (lf 128656686538890) (lf 128656686538890)) (node (lf 13429788193594314408012) (lf 9002749779680795328532) (lf 13429788193594314408012) (lf 13429788193594314408012))) (node (node (lf 11745239183) (lf 3539291) (lf 11745239183) (lf 11745239183)) (node (lf 1071961176664227982) (lf 12214435894) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 102158438020456222074355730) (lf 945866978798223434) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16846315699) (lf 8707691955289546227748) (lf 16846315699) (lf 16846315699))) (node (node (lf 1237015) (lf 10200834072) (lf 1237015) (lf 1237015)) (node (lf 9076653869361651826838) (lf 9150539919346505515054) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 53332555817045) (lf 6789140484234552836104) (lf 53332555817045) (lf 53332555817045)) (node (lf 9445854497302812360888) (lf 936846584397054000) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 103914386186381) (lf 117657408552976) (lf 103914386186381) (lf 103914386186381)) (node (lf 516155) (lf 1135026961187078234) (lf 516155) (lf 516155)) (node (lf 1990819) (lf 8560235080896750436360) (lf 1990819) (lf 1990819)) (node (lf 2023647) (lf 8707908146763358076998) (lf 2023647) (lf 2023647)))) (node (node (node (lf 1677860873) (lf 3424567) (lf 1677860873) (lf 1677860873)) (node (lf 3825524773) (lf 119857237147676) (lf 3825524773) (lf 3825524773)) (node (lf 100949364644900102929432590) (lf 1044925280483532836) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16175194343) (lf 7674647256766074994708) (lf 16175194343) (lf 16175194343))) (node (node (lf 79724190736521) (lf 3228003) (lf 79724190736521) (lf 79724190736521)) (node (lf 11289920813158002606098) (lf 138550948364346) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 16443416787) (lf 1044950569250971730) (lf 16443416787) (lf 16443416787)) (node (lf 16980549875) (lf 7748569349845961801764) (lf 16980549875) (lf 16980549875))) (node (node (lf 14429905047) (lf 12885426211) (lf 14429905047) (lf 14429905047)) (node (lf 106115288719513) (lf 9150666026733141884986) (lf 106115288719513) (lf 106115288719513)) (node (lf 68725718556749) (lf 8707610875103090622472) (lf 68725718556749) (lf 68725718556749)) (node (lf 9298289549712696230074) (lf 1062958370958917680) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 270351) (lf 79171280273424) (lf 270351) (lf 270351)) (node (lf 141300197728441) (lf 105012487651336) (lf 141300197728441) (lf 141300197728441)) (node (lf 2007269) (lf 6936714439023520940044) (lf 2007269) (lf 2007269)) (node (lf 17249050865) (lf 8560280157574954451026) (lf 17249050865) (lf 17249050865))))) (node (node (node (node (lf 1335429) (lf 3326221) (lf 1335429) (lf 1335429)) (node (lf 1318945) (lf 105563317338136) (lf 1318945) (lf 1318945)) (node (lf 56630687883271) (lf 860278797688422412) (lf 56630687883271) (lf 56630687883271)) (node (lf 925801) (lf 1044912086343614476) (lf 925801) (lf 925801))) (node (node (lf 13624270987) (lf 3424585) (lf 13624270987) (lf 13624270987)) (node (lf 10920940896786848202760) (lf 1116978477548535836) (lf 10920940896786848202760) (lf 10920940896786848202760)) (node (lf 5436465169) (lf 1098971775352168490) (lf 5436465169) (lf 5436465169)) (node (lf 132507192107241) (lf 6936723459416915230756) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 14161191059) (lf 3424633) (lf 14161191059) (lf 14161191059)) (node (lf 12685090965) (lf 136353267253326) (lf 12685090965) (lf 12685090965)) (node (lf 14430134471) (lf 630578717843881992) (lf 14430134471) (lf 14430134471)) (node (lf 16712130775) (lf 936839987327270950) (lf 16712130775) (lf 16712130775))) (node (node (lf 1269787) (lf 1116998271643877440) (lf 1269787) (lf 1269787)) (node (lf 103916399583387) (lf 981902372551442508) (lf 103916399583387) (lf 103916399583387)) (node (lf 1826911) (lf 7748434226463977652232) (lf 1826911) (lf 1826911)) (node (lf 141304224522429) (lf 7453376416366379712562) (lf 141304224522429) (lf 141304224522429)))) (node (node (node (lf 10000343173) (lf 3490077) (lf 10000343173) (lf 10000343173)) (node (lf 12953329809) (lf 8043645190834743672856) (lf 12953329809) (lf 12953329809)) (node (lf 180326886932488) (lf 1004403881905946644) (lf 180326886932488) (lf 180326886932488)) (node (lf 15906726091) (lf 8707908114877520871436) (lf 15906726091) (lf 15906726091))) (node (node (lf 702640716170477700) (lf 3162451) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 61026049810471) (lf 105564793733166) (lf 61026049810471) (lf 61026049810471)) (node (lf 14027440272) (lf 1098981670956818492) (lf 14027440272) (lf 14027440272)) (node (lf 7986896979) (lf 990882084149395492) (lf 7986896979) (lf 7986896979))) (node (node (lf 86321931657363) (lf 3506559) (lf 86321931657363) (lf 86321931657363)) (node (lf 93696104730989123407855638) (lf 16912449632) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 104576584825608357357961242) (lf 7305577260705321746440) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 136905775554793) (lf 801734195516145706) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 33537051025429) (lf 6862891436130552741904) (lf 33537051025429) (lf 33537051025429)) (node (lf 106115557187741) (lf 1135020364117311566) (lf 106115557187741) (lf 106115557187741)) (node (lf 942187) (lf 8707754990291166740488) (lf 942187) (lf 942187)) (node (lf 974943) (lf 8707709980683172020280) (lf 974943) (lf 974943)))) (node (node (node (lf 9597689991) (lf 3260715) (lf 9597689991) (lf 9597689991)) (node (lf 3691372583) (lf 1080947480969609240) (lf 3691372583) (lf 3691372583)) (node (lf 59928820162635) (lf 1099000914557960212) (lf 59928820162635) (lf 59928820162635)) (node (lf 139104396091621) (lf 801722100888240148) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 11745222791) (lf 3277149) (lf 11745222791) (lf 11745222791)) (node (lf 7583703087) (lf 119858981978166) (lf 7583703087) (lf 7583703087)) (node (lf 133605361377491) (lf 1044957722653294666) (lf 133605361377491) (lf 133605361377491)) (node (lf 68727597867123) (lf 7748479277853414228004) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 5838675991) (lf 864780748853870616) (lf 5838675991) (lf 5838675991)) (node (lf 35737953558553) (lf 837769591349788726) (lf 35737953558553) (lf 35737953558553)) (node (lf 51133398294605) (lf 7674584199774221926408) (lf 51133398294605) (lf 51133398294605)) (node (lf 8389615707) (lf 1062947375842476080) (lf 8389615707) (lf 8389615707))) (node (node (lf 103914654638221) (lf 136349106503696) (lf 103914654638221) (lf 103914654638221)) (node (lf 1564859) (lf 105014501302310) (lf 1564859) (lf 1564859)) (node (lf 7852597349) (lf 8707854069482969071624) (lf 7852597349) (lf 7852597349)) (node (lf 2105473) (lf 8560235117180634153034) (lf 2105473) (lf 2105473)))) (node (node (node (lf 84122371432583) (lf 3391803) (lf 84122371432583) (lf 84122371432583)) (node (lf 3288653833) (lf 138548935098396) (lf 3288653833) (lf 3288653833)) (node (lf 131405666967751) (lf 860280998456541222) (lf 131405666967751) (lf 131405666967751)) (node (lf 16040943791) (lf 8117396136133673811988) (lf 16040943791) (lf 16040943791))) (node (node (lf 114908697043081) (lf 3178861) (lf 114908697043081) (lf 114908697043081)) (node (lf 16308953267) (lf 117660629778496) (lf 16308953267) (lf 16308953267)) (node (lf 121510330785941) (lf 1098993765584724050) (lf 121510330785941) (lf 121510330785941)) (node (lf 16712114405) (lf 9002947946860493013028) (lf 16712114405) (lf 16712114405))) (node (node (lf 10330320810210796666888) (lf 1335372) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 16711688377) (lf 1080969471202000960) (lf 16711688377) (lf 16711688377)) (node (lf 105181121531399715726983244) (lf 8117333079141820743688) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (node (lf 68727329366109) (lf 1044946171204288560) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 778263) (lf 7896134284241535614992) (lf 778263) (lf 778263)) (node (lf 1153027620231151776) (lf 909801897895477256) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 7047274535) (lf 8117306059743079727116) (lf 7047274535) (lf 7047274535)) (node (lf 17248952513) (lf 9003056058540317540434) (lf 17248952513) (lf 17248952513))))) (node (node (node (node (lf 1204363) (lf 3522833) (lf 1204363) (lf 1204363)) (node (lf 6509830173) (lf 117657945423896) (lf 6509830173) (lf 6509830173)) (node (lf 126458200178887) (lf 1004417075508805644) (lf 126458200178887) (lf 126458200178887)) (node (lf 1117024664621465828) (lf 7674674273965792755724) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 1155085) (lf 3244363) (lf 1155085) (lf 1155085)) (node (lf 10994736881380117200906) (lf 9298113862040845713436) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 6510223437) (lf 114362027737136) (lf 6510223437) (lf 6510223437)) (node (lf 132507057856721) (lf 8560036937906308562980) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 14161240211) (lf 3187075) (lf 14161240211) (lf 14161240211)) (node (lf 16443187349) (lf 131955623329876) (lf 16443187349) (lf 16443187349)) (node (lf 16711868629) (lf 7674476113383164837896) (lf 16711868629) (lf 16711868629)) (node (lf 16577781975) (lf 7674674288259443916838) (lf 16577781975) (lf 16577781975))) (node (node (lf 10537361555) (lf 10939531340) (lf 10537361555) (lf 10537361555)) (node (lf 7010609527555859234970) (lf 1080983764853276748) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 778319) (lf 7748461248061741924360) (lf 778319) (lf 778319)) (node (lf 139104127525053) (lf 8117477217419641045042) (lf 139104127525053) (lf 139104127525053)))) (node (node (node (lf 11074117765) (lf 3473695) (lf 11074117765) (lf 11074117765)) (node (lf 319523) (lf 954846689524023320) (lf 319523) (lf 319523)) (node (lf 99740291233317385855918146) (lf 1004413777510744084) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 16846250187) (lf 6936714443421567451156) (lf 16846250187) (lf 16846250187))) (node (node (lf 85771571798148) (lf 3293523) (lf 85771571798148) (lf 85771571798148)) (node (lf 91277957943849737030778894) (lf 117659421818926) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 16107839632) (lf 990900776048754758) (lf 16107839632) (lf 16107839632)) (node (lf 7718199347) (lf 7748434241857140441124) (lf 7718199347) (lf 7718199347))) (node (node (lf 86321931657349) (lf 734172510832263184) (lf 86321931657349) (lf 86321931657349)) (node (lf 135802102669491) (lf 7822257252446690033710) (lf 135802102669491) (lf 135802102669491)) (node (lf 138003542139083) (lf 8117233999950018412552) (lf 138003542139083) (lf 138003542139083)) (node (lf 141303956283625) (lf 945849385739485226) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 51131384569877) (lf 9297861653864642740240) (lf 51131384569877) (lf 51131384569877)) (node (lf 139100906021021) (lf 9150566961834990714964) (lf 139100906021021) (lf 139100906021021)) (node (lf 1925349) (lf 8560199052099731406856) (lf 1925349) (lf 1925349)) (node (lf 2105583) (lf 8707908139066776682552) (lf 2105583) (lf 2105583)))) (node (node (node (lf 11208351879) (lf 3506479) (lf 11208351879) (lf 11208351879)) (node (lf 127005875364007) (lf 95667980976156) (lf 127005875364007) (lf 127005875364007)) (node (lf 59928551710733) (lf 860288694903832612) (lf 59928551710733) (lf 59928551710733)) (node (lf 138554371817700) (lf 909808493555744788) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 26939175837705) (lf 3375457) (lf 26939175837705) (lf 26939175837705)) (node (lf 4362477585) (lf 138550679928886) (lf 4362477585) (lf 4362477585)) (node (lf 1089990970819895442) (lf 945870277333106768) (lf 1089990970819895442) (lf 1089990970819895442)) (node (lf 13724936103172250681428) (lf 8117459195324550135844) (lf 13724936103172250681428) (lf 13724936103172250681428))) (node (node (lf 10268893331) (lf 981870486713819164) (lf 10268893331) (lf 10268893331)) (node (lf 66524279136281) (lf 9150449851752004452406) (lf 66524279136281) (lf 66524279136281)) (node (lf 51133398229021) (lf 8707601867903835865096) (lf 51133398229021) (lf 51133398229021)) (node (lf 16980599019) (lf 891816085010481200) (lf 16980599019) (lf 16980599019))) (node (node (lf 121508719730829) (lf 7084387473004291375120) (lf 121508719730829) (lf 121508719730829)) (node (lf 35738222010417) (lf 630578720997998600) (lf 35738222010417) (lf 35738222010417)) (node (lf 7852564517) (lf 9003074032256896827400) (lf 7852564517) (lf 7852564517)) (node (lf 8658067521) (lf 9003056054142271029322) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 79174032212100) (lf 3277117) (lf 79174032212100) (lf 79174032212100)) (node (lf 7046750217) (lf 837755299040804892) (lf 7046750217) (lf 7046750217)) (node (lf 8781650092566125297862) (lf 860290894061338662) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 8855513644349823500462) (lf 7748569341049868779540) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 936828446616682632) (lf 3285391) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 8929061901273685835922) (lf 136352327729216) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 16443482325) (lf 1062970465587028060) (lf 16443482325) (lf 16443482325)) (node (lf 16980549845) (lf 9002956954059747770404) (lf 16980549845) (lf 16980549845))) (node (node (lf 10330428900450345582600) (lf 14631067738) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 1531963) (lf 954868680561950784) (lf 1531963) (lf 1531963)) (node (lf 105181121517887267174711324) (lf 828737101985349640) (lf 105181121517887267174711324) (lf 105181121517887267174711324)) (node (lf 114852675792889672658288700) (lf 1044949469739221040) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1319055) (lf 1116971880478933008) (lf 1319055) (lf 1319055)) (node (lf 680003) (lf 990866691188293640) (lf 680003) (lf 680003)) (node (lf 15638257863) (lf 747674507178983436) (lf 15638257863) (lf 15638257863)) (lf 3227907))))) (node (node (node (node (node (lf 286725) (lf 3326211) (lf 286725) (lf 286725)) (node (lf 1564827) (lf 7600761203478323494936) (lf 1564827) (lf 1564827)) (node (lf 15302557828) (lf 1062972116733624328) (lf 15302557828) (lf 15302557828)) (node (lf 16577781927) (lf 801717702841729036) (lf 16577781927) (lf 16577781927))) (node (node (lf 5033271307) (lf 3473729) (lf 5033271307) (lf 5033271307)) (node (lf 7046897701) (lf 9298023790048298139676) (lf 7046897701) (lf 7046897701)) (node (lf 1712209) (lf 990896932522786854) (lf 1712209) (lf 1712209)) (node (lf 62129722695761) (lf 8560235087493820203028) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 3422724115) (lf 3539313) (lf 3422724115) (lf 3422724115)) (node (lf 12685041829) (lf 786508) (lf 12685041829) (lf 12685041829)) (node (lf 16443482325) (lf 1099005860212703327) (lf 16443482325) (lf 16443482325)) (node (lf 8121147479) (lf 9003056033251550101540) (lf 8121147479) (lf 8121147479))) (node (node (lf 10268876937) (lf 16644333688) (lf 10268876937) (lf 10268876937)) (node (lf 32439015923739) (lf 963883575726948428) (lf 32439015923739) (lf 32439015923739)) (node (lf 139103053717661) (lf 945830694041813000) (lf 139103053717661) (lf 139103053717661)) (node (lf 139105067180221) (lf 1062964968028782640) (lf 139105067180221) (lf 139105067180221)))) (node (node (node (lf 872488965) (lf 3326229) (lf 872488965) (lf 872488965)) (node (lf 6509830161) (lf 138548666662936) (lf 6509830161) (lf 6509830161)) (node (lf 7047094343) (lf 1062926485121916940) (lf 7047094343) (lf 7047094343)) (node (lf 136355549880548) (lf 8560199054298754662412) (lf 136355549880548) (lf 136355549880548))) (node (node (lf 9887580933094851559428) (lf 3359055) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 1053937981793255562) (lf 9298140883638609985564) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 7584096337) (lf 134148203995184) (lf 7584096337) (lf 7584096337)) (node (lf 1085498367919587536) (lf 8707628904894762926116) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 15944596496389) (lf 3506557) (lf 15944596496389) (lf 15944596496389)) (node (lf 1098981675520901268) (lf 138552827412566) (lf 1098981675520901268) (lf 1098981675520901268)) (node (lf 14363033752) (lf 9002641686692668473352) (lf 14363033752) (lf 14363033752)) (node (lf 66528440393785) (lf 8560136018197622521894) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 14698111123) (lf 1135026963804553306) (lf 14698111123) (lf 14698111123)) (node (lf 1548349) (lf 138546787385420) (lf 1548349) (lf 1548349)) (node (lf 12986944728738600452128) (lf 8117414143935113560072) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 9335178535360133824700) (lf 8117513246216660074546) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 1105927) (lf 3260709) (lf 1105927) (lf 1105927)) (node (lf 1400995) (lf 9298086838244058185752) (lf 1400995) (lf 1400995)) (node (lf 129207314800843) (lf 990873288258060308) (lf 129207314800843) (lf 129207314800843)) (node (lf 110016824881924623630630988) (lf 8117306064141126238228) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 5301985295) (lf 3359067) (lf 5301985295) (lf 5301985295)) (node (lf 855780147877691534) (lf 138550143057966) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 102157552558725185994768402) (lf 1098987168514957382) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16577880275) (lf 7674674287159932289060) (lf 16577880275) (lf 16577880275))) (node (node (lf 14295441557) (lf 927831143100301328) (lf 14295441557) (lf 14295441557)) (node (lf 7010591510958326464662) (lf 1116988373153185838) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9224371956933029609626) (lf 6272631650169745866760) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 141303956185273) (lf 7453331375972059414570) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 85837127663781805736280076) (lf 9664299024) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1135012671898730652) (lf 1080981565830070358) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 1892515) (lf 8707800026287440527368) (lf 1892515) (lf 1892515)) (node (lf 2056415) (lf 9003056046445689634876) (lf 2056415) (lf 2056415)))) (node (node (node (lf 7305658333200028598407) (lf 3277107) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1035927981061849222) (lf 113260167282716) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 100344827939109294114947084) (lf 990882084351082532) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7449927727) (lf 1098959680723877908) (lf 7449927727) (lf 7449927727))) (node (node (lf 82209907356971112272592904) (lf 3514795) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 1466419) (lf 12483035194) (lf 1466419) (lf 1466419)) (node (lf 64327672045589) (lf 1062972121565462608) (lf 64327672045589) (lf 64327672045589)) (node (lf 136905641320661) (lf 8117477209723059650596) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 14429642899) (lf 12215148598) (lf 14429642899) (lf 14429642899)) (node (lf 12953526455) (lf 9298122885732774887482) (lf 12953526455) (lf 12953526455)) (node (lf 68725987057741) (lf 7674593206973476683784) (lf 68725987057741) (lf 68725987057741)) (node (lf 16846250203) (lf 1062952873400696880) (lf 16846250203) (lf 16846250203))) (node (node (lf 8117414155484147122316) (lf 927820693310636048) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 96718788228421268288176160) (lf 860277697908342792) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 16443613413) (lf 6125057699778824273932) (lf 16443613413) (lf 16443613413)) (node (lf 8657969217) (lf 9003002014245277368400) (lf 8657969217) (lf 8657969217))))) (node (node (node (node (lf 1106053) (lf 3244301) (lf 1106053) (lf 1106053)) (node (lf 1564815) (lf 95667712540696) (lf 1564815) (lf 1564815)) (node (lf 5302181895) (lf 1099000913752653832) (lf 5302181895) (lf 5302181895)) (node (lf 8121032807) (lf 936825693676109836) (lf 8121032807) (lf 8121032807))) (node (node (lf 11476770955) (lf 3162439) (lf 11476770955) (lf 11476770955)) (node (lf 7046832137) (lf 981870486714155036) (lf 7046832137) (lf 7046832137)) (node (lf 44535523155985) (lf 1098983323579875366) (lf 44535523155985) (lf 44535523155985)) (node (lf 111225898279995991999184976) (lf 9003056024455457079316) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 5570453523) (lf 3342709) (lf 5570453523) (lf 5570453523)) (node (lf 16443138213) (lf 116562057658446) (lf 16443138213) (lf 16443138213)) (node (lf 1761367) (lf 6051162634893771505672) (lf 1761367) (lf 1761367)) (node (lf 7986667575) (lf 801731996492890150) (lf 7986667575) (lf 7986667575))) (node (node (lf 12416458905) (lf 105564055633984) (lf 12416458905) (lf 12416458905)) (node (lf 94905178124558541550600218) (lf 981901273039798348) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 138553297944732) (lf 1098953083654111240) (lf 138553297944732) (lf 138553297944732)) (node (lf 141304224719037) (lf 1062977062656868400) (lf 141304224719037) (lf 141304224719037)))) (node (node (node (lf 2483134469) (lf 3490073) (lf 2483134469) (lf 2483134469)) (node (lf 12953329821) (lf 9150404799263056248856) (lf 12953329821) (lf 12953329821)) (node (lf 180325276237832) (lf 1004393986301149204) (lf 180325276237832) (lf 180325276237832)) (node (lf 7181262891) (lf 8560235083095773691916) (lf 7181262891) (lf 7181262891))) (node (node (lf 86321394720907) (lf 3490127) (lf 86321394720907) (lf 86321394720907)) (node (lf 26941189349415) (lf 9298275991627431346204) (lf 26941189349415) (lf 26941189349415)) (node (lf 101553901350691461298487312) (lf 1044957721445335096) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 1990771) (lf 909817289648767012) (lf 1990771) (lf 1990771))) (node (node (lf 10182981044251920580612) (lf 3408255) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 1499191) (lf 138553095848026) (lf 1499191) (lf 1499191)) (node (lf 16644735128) (lf 6567707497755597504520) (lf 16644735128) (lf 16644735128)) (node (lf 13872496543863466164280) (lf 8560280133385698639910) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 8043618171440365453450) (lf 7084234350616960499728) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 68723839311901) (lf 963883576398102606) (lf 68723839311901) (lf 68723839311901)) (node (lf 876645) (lf 7453376393276635529224) (lf 876645) (lf 876645)) (node (lf 1056863) (lf 9003056040948131495986) (lf 1056863) (lf 1056863)))) (node (node (node (lf 4764917767) (lf 3506473) (lf 4764917767) (lf 4764917767)) (node (lf 15369281669) (lf 981868288093667352) (lf 15369281669) (lf 15369281669)) (node (lf 128657491845258) (lf 1062930883168428052) (lf 128657491845258) (lf 128657491845258)) (node (lf 13429788191944845590604) (lf 747678905225494548) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 13892722831) (lf 3178845) (lf 13892722831) (lf 13892722831)) (node (lf 8781505959233624260750) (lf 113261912113206) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 120410953392339) (lf 1004418179181199434) (lf 120410953392339) (lf 120410953392339)) (node (lf 16309182643) (lf 9002839860469435924516) (lf 16309182643) (lf 16309182643))) (node (node (lf 1677910035) (lf 10939990040) (lf 1677910035) (lf 1677910035)) (node (lf 9076653868811560468630) (lf 1080959575597514798) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 53332555817037) (lf 6936714436824497684488) (lf 53332555817037) (lf 53332555817037)) (node (lf 2056315) (lf 945853783786012720) (lf 2056315) (lf 2056315))) (node (node (lf 121506572230797) (lf 119856431841296) (lf 121506572230797) (lf 121506572230797)) (node (lf 516151) (lf 1135043453861691488) (lf 516151) (lf 516151)) (node (lf 1089999768121016482) (lf 8707809033486695284744) (lf 1089999768121016482) (lf 1089999768121016482)) (node (lf 1958111) (lf 7748569370736682729546) (lf 1958111) (lf 1958111)))) (node (node (node (lf 1677860873) (lf 3506487) (lf 1677860873) (lf 1677860873)) (node (lf 2617548809) (lf 10469769244) (lf 2617548809) (lf 2617548809)) (node (lf 114912858300615) (lf 1044957720103157796) (lf 114912858300615) (lf 114912858300615)) (node (lf 16175194319) (lf 8117369114535909539860) (lf 16175194319) (lf 16175194319))) (node (node (lf 114908697059469) (lf 3260771) (lf 114908697059469) (lf 114908697059469)) (node (lf 11289920815357025861650) (lf 12885524544) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 14295916693) (lf 1044957723190165586) (lf 14295916693) (lf 14295916693)) (node (lf 16443662549) (lf 8117504231320823922724) (lf 16443662549) (lf 16443662549))) (node (node (lf 7896026202252887867526) (lf 12886237248) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 136902151184567) (lf 9298276008120105762874) (lf 136902151184567) (lf 136902151184567)) (node (lf 51132995575837) (lf 9002758780282980319240) (lf 51132995575837) (lf 51132995575837)) (node (lf 2072701) (lf 936859778536783920) (lf 2072701) (lf 2072701))) (node (node (lf 778273) (lf 1080943082922934288) (lf 778273) (lf 778273)) (node (lf 869299194305118368) (lf 74773166424072) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 16443547813) (lf 7453223273088327909388) (lf 16443547813) (lf 16443547813)) (node (lf 17249050817) (lf 8707854110164899299410) (lf 17249050817) (lf 17249050817))))) (node (node (node (node (lf 1138823) (lf 3375377) (lf 1138823) (lf 1138823)) (node (lf 2214830105) (lf 10201169944) (lf 2214830105) (lf 2214830105)) (node (lf 98531217821735768159698950) (lf 1004403881369075724) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 991337) (lf 1062926485121531916) (lf 991337) (lf 991337))) (node (node (lf 11476885643) (lf 3457353) (lf 11476885643) (lf 11476885643)) (node (lf 1400875) (lf 1134992876326453276) (lf 1400875) (lf 1400875)) (node (lf 62128917192783) (lf 105015708942384) (lf 62128917192783) (lf 62128917192783)) (node (lf 132507192107217) (lf 7674593222366639472676) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 12013723795) (lf 3449251) (lf 12013723795) (lf 12013723795)) (node (lf 16443220153) (lf 138552290541646) (lf 16443220153) (lf 16443220153)) (node (lf 16577650887) (lf 6789032397843495747592) (lf 16577650887) (lf 16577650887)) (node (lf 16712130743) (lf 1044926379994775590) (lf 16712130743) (lf 16712130743))) (node (node (lf 3959660571) (lf 1135012670153392192) (lf 3959660571) (lf 3959660571)) (node (lf 138001394393259) (lf 117654187327564) (lf 138001394393259) (lf 138001394393259)) (node (lf 794719) (lf 8117369107938839773192) (lf 794719) (lf 794719)) (node (lf 139104664527069) (lf 7748524321546269409330) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 11074084997) (lf 3522845) (lf 11074084997) (lf 11074084997)) (node (lf 864779649611399312) (lf 864774697781821464) (lf 864779649611399312) (lf 864779649611399312)) (node (lf 1663051) (lf 891794096455729172) (lf 1663051) (lf 1663051)) (node (lf 15906726059) (lf 9003056020057410568204) (lf 15906726059) (lf 15906726059))) (node (node (lf 79174300680324) (lf 3195219) (lf 79174300680324) (lf 79174300680324)) (node (lf 61026049810447) (lf 11677564974) (lf 61026049810447) (lf 61026049810447)) (node (lf 131955422773392) (lf 909835982755938374) (lf 131955422773392) (lf 131955422773392)) (node (lf 7986896947) (lf 1044925280483147812) (lf 7986896947) (lf 7986896947))) (node (node (lf 10268876947) (lf 3539327) (lf 10268876947) (lf 10268876947)) (node (lf 93696104730989123407757334) (lf 136355548954736) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 104576584825608357357895706) (lf 7453151213295266594824) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16712130793) (lf 828755793683021866) (lf 16712130793) (lf 16712130793))) (node (node (lf 18143888187405) (lf 7084252365015470014480) (lf 18143888187405) (lf 18143888187405)) (node (lf 139101174472891) (lf 963886874932985940) (lf 139101174472891) (lf 139101174472891)) (node (lf 876611) (lf 9002902895471056437256) (lf 876611) (lf 876611)) (node (lf 115457138689183988937637950) (lf 7674737348549831868472) (lf 115457138689183988937637950) (lf 115457138689183988937637950)))) (node (node (node (lf 10134560903) (lf 3309867) (lf 10134560903) (lf 10134560903)) (node (lf 56628540203047) (lf 1116976278525444120) (lf 56628540203047) (lf 56628540203047)) (node (lf 44535388921869) (lf 860278799299035172) (lf 44535388921869) (lf 44535388921869)) (node (lf 1135039063399416036) (lf 828743699055116308) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 13892706439) (lf 3293533) (lf 13892706439) (lf 13892706439)) (node (lf 35737416622097) (lf 12214599734) (lf 35737416622097) (lf 35737416622097)) (node (lf 1089990970954121427) (lf 1062960569982378058) (lf 1089990970954121427) (lf 1089990970954121427)) (node (lf 68727597867109) (lf 8117414159328276348964) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 5838659591) (lf 1116982327987077144) (lf 5838659591) (lf 5838659591)) (node (lf 66524816023607) (lf 7822257256844736544822) (lf 66524816023607) (lf 66524816023607)) (node (lf 68725718605909) (lf 7748371176069194350600) (lf 68725718605909) (lf 68725718605909)) (node (lf 8389615675) (lf 846777889042399280) (lf 8389615675) (lf 8389615675))) (node (node (lf 121506840682637) (lf 138548129792016) (lf 121506840682637) (lf 121506840682637)) (node (lf 1564855) (lf 115461539487826) (lf 1564855) (lf 1564855)) (node (lf 7047258149) (lf 9003001974662858768392) (lf 7047258149) (lf 7047258149)) (node (lf 8658067577) (lf 9002956974950468698186) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 84122371432581) (lf 3506491) (lf 84122371432581) (lf 84122371432581)) (node (lf 7046832167) (lf 6863008536317934354460) (lf 7046832167) (lf 7046832167)) (node (lf 114912858267791) (lf 105014500917286) (lf 114912858267791) (lf 114912858267791)) (node (lf 16040911055) (lf 9002839851673342902292) (lf 16040911055) (lf 16040911055))) (node (node (lf 114909770817677) (lf 3244397) (lf 114909770817677) (lf 114909770817677)) (node (lf 12550824083) (lf 119859653066816) (lf 12550824083) (lf 12550824083)) (node (lf 14295916693) (lf 1099000918718709842) (lf 14295916693) (lf 14295916693)) (node (lf 16712114389) (lf 8117513238520078680100) (lf 16712114389) (lf 16712114389))) (node (node (lf 10330428900450345598996) (lf 13825761358) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 16711622809) (lf 1116998268757835840) (lf 16711622809) (lf 16711622809)) (node (lf 105180088500219139439820828) (lf 8707628889501600137224) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (node (lf 68727329366077) (lf 1062960569982206000) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 86441664369572614215221262) (lf 927820694518611984) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1153027620231119008) (lf 936823495659749384) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 6912794663) (lf 8560027917512914272268) (lf 6912794663) (lf 6912794663)) (node (lf 1157563659344281792) (lf 8707908158857985982556) (lf 1157563659344281792) (lf 1157563659344281792))))) (node (node (node (node (lf 1335435) (lf 3178773) (lf 1335435) (lf 1335435)) (node (lf 2214797329) (lf 119856968712216) (lf 2214797329) (lf 2214797329)) (node (lf 117661570228358) (lf 945832893937762316) (lf 117661570228358) (lf 117661570228358)) (node (lf 1117024664621465828) (lf 8117396131735627300876) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 15944059559947) (lf 3260747) (lf 15944059559947) (lf 15944059559947)) (node (lf 102816082649227) (lf 8043744272225569259548) (lf 102816082649227) (lf 102816082649227)) (node (lf 7583965261) (lf 115455096930352) (lf 7583965261) (lf 7583965261)) (node (lf 141303419347153) (lf 8707610890496253411364) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 14161436819) (lf 3219847) (lf 14161436819) (lf 14161436819)) (node (lf 16443220133) (lf 136353669906516) (lf 16443220133) (lf 16443220133)) (node (lf 14430150809) (lf 7748263089678137262088) (lf 14430150809) (lf 14430150809)) (node (lf 16577781943) (lf 8117396146029278461990) (lf 16577781943) (lf 16577781943))) (node (node (lf 10537361547) (lf 138549404860492) (lf 10537361547) (lf 10537361547)) (node (lf 9224227824150620029098) (lf 1117012562409111628) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1827035) (lf 8117396129536604045320) (lf 1827035) (lf 1827035)) (node (lf 9445872513900345131228) (lf 8560199075189475590194) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 1155205) (lf 3490079) (lf 1155205) (lf 1155205)) (node (lf 352291) (lf 981868287690899480) (lf 352291) (lf 352291)) (node (lf 99739700883462732043010058) (lf 936830092729516052) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16846250155) (lf 7305649324896429572116) (lf 16846250155) (lf 16846250155))) (node (node (lf 1171471) (lf 3342675) (lf 1171471) (lf 1171471)) (node (lf 96218744414351) (lf 119858445107246) (lf 96218744414351) (lf 96218744414351)) (node (lf 1728595) (lf 1044943972181205062) (lf 1728595) (lf 1728595)) (node (lf 16577896691) (lf 8117369123332002562084) (lf 16577896691) (lf 16577896691))) (node (node (lf 10537345173) (lf 10939924496) (lf 10537345173) (lf 10537345173)) (node (lf 101717107859607) (lf 864786791067549742) (lf 101717107859607) (lf 101717107859607)) (node (lf 138003407790235) (lf 8559955857719852957704) (lf 138003407790235) (lf 138003407790235)) (node (lf 16712114409) (lf 990885382684278826) (lf 16712114409) (lf 16712114409))) (node (node (lf 51131384569869) (lf 95667175669776) (lf 51131384569869) (lf 51131384569869)) (node (lf 12953559197) (lf 9298140914424935563348) (lf 12953559197) (lf 12953559197)) (node (lf 1990885) (lf 9002920909869565952008) (lf 1990885) (lf 1990885)) (node (lf 2105567) (lf 9003056044246666379320) (lf 2105567) (lf 2105567)))) (node (node (node (lf 13355835527) (lf 3522863) (lf 13355835527) (lf 13355835527)) (node (lf 127005875298439) (lf 100066027552796) (lf 127005875298439) (lf 127005875298439)) (node (lf 59929625501773) (lf 891802892548751396) (lf 59929625501773) (lf 59929625501773)) (node (lf 138554573168868) (lf 936830091722620948) (lf 138554573168868) (lf 138554573168868))) (node (node (lf 44531361882121) (lf 3408225) (lf 44531361882121) (lf 44531361882121)) (node (lf 7583834161) (lf 105565599039546) (lf 7583834161) (lf 7583834161)) (node (lf 1744981) (lf 990906273606893648) (lf 1744981) (lf 1744981)) (node (lf 13724918087124272316500) (lf 8560181053094384680996) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 10268893319) (lf 1134996726765027356) (lf 10268893319) (lf 10268893319)) (node (lf 4362543129) (lf 1116992771199696950) (lf 4362543129) (lf 4362543129)) (node (lf 68725718605853) (lf 9002749773083725561864) (lf 68725718605853) (lf 68725718605853)) (node (lf 16980599003) (lf 909830483788398640) (lf 16980599003) (lf 16980599003))) (node (node (lf 6936696433977169445004) (lf 9297996761853464100880) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 70922862567473) (lf 666607515869544456) (lf 70922862567473) (lf 70922862567473)) (node (lf 15906709733) (lf 6051198665889813790732) (lf 15906709733) (lf 15906709733)) (node (lf 8658034801) (lf 8117513262709334491216) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 83572078723204) (lf 3350935) (lf 83572078723204) (lf 83572078723204)) (node (lf 3825606693) (lf 9297996768450533867548) (lf 3825606693) (lf 3825606693)) (node (lf 8191291231262545068174) (lf 891817740720455718) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1974385) (lf 8117504222524730900500) (lf 1974385) (lf 1974385))) (node (node (lf 936836693155233932) (lf 3441009) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 12685090995) (lf 138551351017536) (lf 12685090995) (lf 12685090995)) (node (lf 14832803989) (lf 1098999263142862940) (lf 14832803989) (lf 14832803989)) (node (lf 9298276040563618513108) (lf 8560280132286187012132) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 101715094462601) (lf 1335392) (lf 101715094462601) (lf 101715094462601)) (node (lf 33539064487979) (lf 9150539929242110165056) (lf 33539064487979) (lf 33539064487979)) (node (lf 105181121531399715324264476) (lf 846751500763267080) (lf 105181121531399715324264476) (lf 105181121531399715324264476)) (node (lf 114852675792889672121417788) (lf 1062963868517138480) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 1564833) (lf 1134986279256850448) (lf 1564833) (lf 1564833)) (node (lf 15369674885) (lf 1004423672310235144) (lf 15369674885) (lf 15369674885)) (node (lf 15638257831) (lf 8560036924712169029644) (lf 15638257831) (lf 15638257831)) (lf 3260675))))) (node (node (node (node (node (lf 90119) (lf 3408135) (lf 90119) (lf 90119)) (node (lf 1826971) (lf 8043483061248158040088) (lf 1826971) (lf 1826971)) (node (lf 15302557828) (lf 1098953083654234120) (lf 15302557828) (lf 15302557828)) (node (lf 15503777959) (lf 828739301008605196) (lf 15503777959) (lf 15503777959))) (node (node (lf 5033517067) (lf 3506497) (lf 5033517067) (lf 5033517067)) (node (lf 7046733833) (lf 927827290380402716) (lf 7046733833) (lf 7046733833)) (node (lf 5436465229) (lf 1044940128051331110) (lf 5436465229) (lf 5436465229)) (node (lf 62129722695729) (lf 8560280123490093989908) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 5570207763) (lf 3178869) (lf 5570207763) (lf 5570207763)) (node (lf 12685041813) (lf 16107044940) (lf 12685041813) (lf 12685041813)) (node (lf 14832803989) (lf 1099005867393450088) (lf 14832803989) (lf 14832803989)) (node (lf 8121147447) (lf 9003074047650059616292) (lf 8121147447) (lf 8121147447))) (node (node (lf 12416393365) (lf 16912769148) (lf 12416393365) (lf 12416393365)) (node (lf 67623924949035) (lf 981897974504865868) (lf 67623924949035) (lf 67623924949035)) (node (lf 138553297944788) (lf 990866690986606600) (lf 138553297944788) (lf 138553297944788)) (node (lf 139105067049149) (lf 1098993765584617520) (lf 139105067049149) (lf 139105067049149)))) (node (node (node (lf 1409359877) (lf 3277079) (lf 1409359877) (lf 1409359877)) (node (lf 6510092321) (lf 7084369463003828371480) (lf 6510092321) (lf 6510092321)) (node (lf 5436399625) (lf 1062972117002059788) (lf 5436399625) (lf 5436399625)) (node (lf 1925227) (lf 7748569336651822268428) (lf 1925227) (lf 1925227))) (node (node (lf 81000833945388945089052676) (lf 3408207) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1053944578863022218) (lf 1116978477548699676) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 6510223377) (lf 936846585403932722) (lf 6510223377) (lf 6510223377)) (node (lf 1153054011731837136) (lf 801730896981262372) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 46731190542357) (lf 3539325) (lf 46731190542357) (lf 46731190542357)) (node (lf 1098979476094877844) (lf 14630518874) (lf 1098979476094877844) (lf 1098979476094877844)) (node (lf 136353804877976) (lf 6051198663690790535176) (lf 136353804877976) (lf 136353804877976)) (node (lf 66528306077753) (lf 8117459196424061763622) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 12550627467) (lf 131952334995552) (lf 12550627467) (lf 12550627467)) (node (lf 35738222026781) (lf 1135039055815114828) (lf 35738222026781) (lf 35738222026781)) (node (lf 12987084341976450695200) (lf 8560136001704948105224) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 9445872510601273245884) (lf 8560235103986494619698) (lf 9445872510601273245884) (lf 9445872510601273245884)))) (node (node (node (lf 2617319431) (lf 3309861) (lf 2617319431) (lf 2617319431)) (node (lf 1466531) (lf 8043735262827291246616) (lf 1466531) (lf 1466531)) (node (lf 128657491869899) (lf 1004423673115541524) (lf 128657491869899) (lf 128657491869899)) (node (lf 13429788193594314408036) (lf 8560027921910960783380) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 9731956875) (lf 3391835) (lf 9731956875) (lf 9731956875)) (node (lf 1071961176664260774) (lf 102266795671606) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 102158438002440724053245970) (lf 936859779543466058) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16577880243) (lf 7748461263454904713252) (lf 16577880243) (lf 16577880243))) (node (node (lf 14295474325) (lf 89619862126608) (lf 14295474325) (lf 14295474325)) (node (lf 9076653869361651925158) (lf 8855364992568851546158) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 9224371956382669815962) (lf 738665108900970504) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 17249018041) (lf 828760191729549360) (lf 17249018041) (lf 17249018041))) (node (node (lf 86322065875085) (lf 113259361976336) (lf 86322065875085) (lf 86322065875085)) (node (lf 1564735) (lf 1135024762163822678) (lf 1564735) (lf 1564735)) (node (lf 1990891) (lf 9002947931467330224136) (lf 1990891) (lf 1990891)) (node (lf 2056383) (lf 8560235114981610897478) (lf 2056383) (lf 2056383)))) (node (node (node (lf 1122313) (lf 3326259) (lf 1122313) (lf 1122313)) (node (lf 8486322024707295297670) (lf 116558702215196) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1695823) (lf 1004423674189283364) (lf 1695823) (lf 1695823)) (node (lf 7449731119) (lf 7305712375291212873748) (lf 7449731119) (lf 7449731119))) (node (node (lf 82209907429036952849072140) (lf 3539297) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 32439284424723) (lf 131953878499386) (lf 32439284424723) (lf 32439284424723)) (node (lf 14832804051) (lf 1098992666073096272) (lf 14832804051) (lf 14832804051)) (node (lf 16712114419) (lf 8560199067492894195748) (lf 16712114419) (lf 16712114419))) (node (node (lf 12282159239) (lf 12214362166) (lf 12282159239) (lf 12282159239)) (node (lf 12416639129) (lf 1080966172667281466) (lf 12416639129) (lf 12416639129)) (node (lf 53332555702301) (lf 8117315064743311228936) (lf 53332555702301) (lf 53332555702301)) (node (lf 16846250171) (lf 1098981670956531760) (lf 16846250171) (lf 16846250171))) (node (node (lf 8117414157133615890572) (lf 963849490866470928) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 96718788228421268019740704) (lf 738665112055087112) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 1941733) (lf 738667307924226060) (lf 1941733) (lf 1941733)) (node (lf 8657838145) (lf 8707908152260916215888) (lf 8657838145) (lf 8657838145))))) (node (node (node (node (lf 1138821) (lf 3260685) (lf 1138821) (lf 1138821)) (node (lf 1826959) (lf 100065759117336) (lf 1826959) (lf 1826959)) (node (lf 6912925767) (lf 666609717040283660) (lf 6912925767) (lf 6912925767)) (node (lf 8121098345) (lf 945832893065068556) (lf 8121098345) (lf 8121098345))) (node (node (lf 13624254603) (lf 3260743) (lf 13624254603) (lf 13624254603)) (node (lf 7046897673) (lf 85768350040092) (lf 7046897673) (lf 7046897673)) (node (lf 6510223439) (lf 936842187357421610) (lf 6510223439) (lf 6510223439)) (node (lf 111225898279995991998988336) (lf 747687701318516772) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 10134659219) (lf 3252619) (lf 10134659219) (lf 10134659219)) (node (lf 16443138197) (lf 13825212494) (lf 16443138197) (lf 16443138197)) (node (lf 12618104422856248672278) (lf 6124949611188743929864) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16712130803) (lf 828753594659766310) (lf 16712130803) (lf 16712130803))) (node (node (lf 12416393353) (lf 963875884313002048) (lf 12416393353) (lf 12416393353)) (node (lf 103916399648939) (lf 116554675683404) (lf 103916399648939) (lf 103916399648939)) (node (lf 1135028616763703452) (lf 7453286321284087955464) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 141304224653533) (lf 1099005860212703280) (lf 141304224653533) (lf 141304224653533)))) (node (node (node (lf 2483200005) (lf 3375389) (lf 2483200005) (lf 2483200005)) (node (lf 10805780625) (lf 9297978751853001097240) (lf 10805780625) (lf 10805780625)) (node (lf 180326886850568) (lf 1004396185324437524) (lf 180326886850568) (lf 180326886850568)) (node (lf 16040960235) (lf 8560280119092047478796) (lf 16040960235) (lf 16040960235))) (node (node (lf 86321394720901) (lf 3211601) (lf 86321394720901) (lf 86321394720901)) (node (lf 26941189316623) (lf 100067235512366) (lf 26941189316623) (lf 26941189316623)) (node (lf 132505178595473) (lf 936852082962071612) (lf 132505178595473) (lf 132505178595473)) (node (lf 7852679251) (lf 936838887815643172) (lf 7852679251) (lf 7852679251))) (node (node (lf 10182981046450943836164) (lf 3441023) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 93694038668630720082395158) (lf 16107044960) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1794139) (lf 6789068426640514777096) (lf 1794139) (lf 1794139)) (node (lf 13872528070710259417144) (lf 8707908129171172032550) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 1286173) (lf 684626314640162832) (lf 1286173) (lf 1286173)) (node (lf 1423205656064114716) (lf 8855401038958056620110) (lf 1423205656064114716) (lf 1423205656064114716)) (node (lf 942181) (lf 8117459179931387346952) (lf 942181) (lf 942181)) (node (lf 1007735) (lf 8117414170323392626744) (lf 1007735) (lf 1007735)))) (node (node (node (lf 4765048839) (lf 3162411) (lf 4765048839) (lf 4765048839)) (node (lf 125355399856260) (lf 9150566928849641881624) (lf 125355399856260) (lf 125355399856260)) (node (lf 1053962173398212746) (lf 1062972117538930708) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 13429788193594314358860) (lf 9002758786880050085908) (lf 13429788193594314358860) (lf 13429788193594314358860))) (node (node (lf 11745222795) (lf 3195229) (lf 11745222795) (lf 11745222795)) (node (lf 4362477615) (lf 116560447045686) (lf 4362477615) (lf 4362477615)) (node (lf 133605092925651) (lf 990902975072010314) (lf 133605092925651) (lf 133605092925651)) (node (lf 9224480056519836713138) (lf 7453331372673524531236) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1677910023) (lf 10201096216) (lf 1677910023) (lf 1677910023)) (node (lf 1515577) (lf 9298239972726016966702) (lf 1515577) (lf 1515577)) (node (lf 68725987057755) (lf 7305649318299359805448) (lf 68725987057755) (lf 68725987057755)) (node (lf 8389615731) (lf 990889780730806320) (lf 8389615731) (lf 8389615731))) (node (node (lf 121508719730843) (lf 9664462864) (lf 121508719730843) (lf 121508719730843)) (node (lf 516143) (lf 9298276037806919712880) (lf 516143) (lf 516143)) (node (lf 1876069) (lf 9002956938666584981512) (lf 1876069) (lf 1876069)) (node (lf 1958079) (lf 8560226109981379395658) (lf 1958079) (lf 1958079)))) (node (node (node (lf 139273) (lf 3522871) (lf 139273) (lf 139273)) (node (lf 7046750245) (lf 131951865233436) (lf 7046750245) (lf 7046750245)) (node (lf 131405666967755) (lf 1062939679261450276) (lf 131405666967755) (lf 131405666967755)) (node (lf 16175194287) (lf 8560090972305744085012) (lf 16175194287) (lf 16175194287))) (node (node (lf 114908697059465) (lf 3309923) (lf 114908697059465) (lf 114908697059465)) (node (lf 12550856883) (lf 113262583201856) (lf 12550856883) (lf 12550856883)) (node (lf 14832804051) (lf 1062964968028889170) (lf 14832804051) (lf 14832804051)) (node (lf 139104933028069) (lf 8560226089090658467876) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 1253401) (lf 12885450816) (lf 1253401) (lf 1253401)) (node (lf 136901614297241) (lf 981890277923455040) (lf 136901614297241) (lf 136901614297241)) (node (lf 68725718556701) (lf 765686706665242632) (lf 68725718556701) (lf 68725718556701)) (node (lf 68727732084797) (lf 945866977925742640) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 221207) (lf 1116971880478769168) (lf 221207) (lf 221207)) (node (lf 1153027620231151800) (lf 860288693024784392) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1876133) (lf 7674584201973245181964) (lf 1876133) (lf 1876133)) (node (lf 17249018097) (lf 9003002015344788996178) (lf 17249018097) (lf 17249018097))))) (node (node (node (node (lf 1204359) (lf 3457297) (lf 1204359) (lf 1204359)) (node (lf 2214830097) (lf 113259898847256) (lf 2214830097) (lf 2214830097)) (node (lf 127008023109831) (lf 1004413776973873164) (lf 127008023109831) (lf 127008023109831)) (node (lf 136905372803303) (lf 1098955282677366796) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 13624369291) (lf 3490121) (lf 13624369291) (lf 13624369291)) (node (lf 32438747488267) (lf 8043708243428550230044) (lf 32438747488267) (lf 32438747488267)) (node (lf 53331750412305) (lf 103360468844592) (lf 53331750412305) (lf 53331750412305)) (node (lf 132507192074449) (lf 7748380198661611896868) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 14161207443) (lf 3506553) (lf 14161207443) (lf 14161207443)) (node (lf 12416491669) (lf 117661971955796) (lf 12416491669) (lf 12416491669)) (node (lf 14430036119) (lf 6936606350433440595976) (lf 14430036119) (lf 14430036119)) (node (lf 16577880279) (lf 1098969576328527910) (lf 16577880279) (lf 16577880279))) (node (node (lf 6107144219) (lf 113260637044812) (lf 6107144219) (lf 6107144219)) (node (lf 138001260109995) (lf 1080981565829988428) (lf 138001260109995) (lf 138001260109995)) (node (lf 778331) (lf 9002812823478508863496) (lf 778331) (lf 778331)) (node (lf 139104664527037) (lf 8117459203021131530290) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 1122437) (lf 3359007) (lf 1122437) (lf 1122437)) (node (lf 1335331) (lf 9150449835259330035736) (lf 1335331) (lf 1335331)) (node (lf 50033081294923) (lf 1004411578487455764) (lf 50033081294923) (lf 50033081294923)) (node (lf 16040943819) (lf 9003074034455920082956) (lf 16040943819) (lf 16040943819))) (node (node (lf 85771571798154) (lf 3227987) (lf 85771571798154) (lf 85771571798154)) (node (lf 91276186993368266130636814) (lf 113261375242286) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 131955422773392) (lf 936857580520210502) (lf 131955422773392) (lf 131955422773392)) (node (lf 8255332435) (lf 1062939679261065252) (lf 8255332435) (lf 8255332435))) (node (node (lf 117108257235091) (lf 1335363) (lf 117108257235091) (lf 117108257235091)) (node (lf 101717107957927) (lf 138554572243056) (lf 101717107957927) (lf 101717107957927)) (node (lf 121510733439179) (lf 7674512142180183867400) (lf 121510733439179) (lf 121510733439179)) (node (lf 136905775456441) (lf 846770192460939306) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 33537050976269) (lf 702640711807500304) (lf 33537050976269) (lf 33537050976269)) (node (lf 12685107357) (lf 981901273442500692) (lf 12685107357) (lf 12685107357)) (node (lf 106994141370981130044981282) (lf 7748542312855034740744) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 2105595) (lf 8560226100085774745656) (lf 2105595) (lf 2105595)))) (node (node (node (lf 11208302727) (lf 3326251) (lf 11208302727) (lf 11208302727)) (node (lf 56628003266567) (lf 1134990677303361560) (lf 56628003266567) (lf 56628003266567)) (node (lf 59929625469003) (lf 105014366699556) (lf 59929625469003) (lf 59929625469003)) (node (lf 131957302051044) (lf 846758097833033748) (lf 131957302051044) (lf 131957302051044))) (node (node (lf 13892968591) (lf 3342685) (lf 13892968591) (lf 13892968591)) (node (lf 62126769446959) (lf 131953610063926) (lf 62126769446959) (lf 62126769446959)) (node (lf 981902380739747986) (lf 1062972121162809418) (lf 981902380739747986) (lf 981902380739747986)) (node (lf 68727597867093) (lf 8560136017098110894116) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 5838921751) (lf 10940022812) (lf 5838921751) (lf 5838921751)) (node (lf 3825655833) (lf 8855274924974350483510) (lf 3825655833) (lf 3825655833)) (node (lf 51133398294557) (lf 8117306057544056471560) (lf 51133398294557) (lf 51133398294557)) (node (lf 8255135803) (lf 936849882931986480) (lf 8255135803) (lf 8255135803))) (node (node (lf 121508719763613) (lf 783705506442493968) (lf 121508719763613) (lf 121508719763613)) (node (lf 1564847) (lf 120959097626716) (lf 1564847) (lf 1564847)) (node (lf 7852630117) (lf 8707908112678497615880) (lf 7852630117) (lf 7852630117)) (node (lf 8658067569) (lf 8560280153176907939914) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 684626317392527492) (lf 3522875) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 3825524745) (lf 819740899189112860) (lf 3825524745) (lf 3825524745)) (node (lf 131405532717255) (lf 860285396503117862) (lf 131405532717255) (lf 131405532717255)) (node (lf 16040911023) (lf 8560136008302017871892) (lf 16040911023) (lf 16040911023))) (node (node (lf 114909770817673) (lf 3260781) (lf 114909770817673) (lf 114909770817673)) (node (lf 16308986035) (lf 12885688384) (lf 16308986035) (lf 16308986035)) (node (lf 134704470319253) (lf 1044956066809110620) (lf 134704470319253) (lf 134704470319253)) (node (lf 139104664461525) (lf 8560235096289913225252) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 10330428896601853558792) (lf 14228414548) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 136902151184537) (lf 1135012667535753280) (lf 136902151184537) (lf 136902151184537)) (node (lf 105181121531399715726983196) (lf 9002776794681489833992) (lf 105181121531399715726983196) (lf 105181121531399715726983196)) (node (lf 68727329235005) (lf 1098989367538040880) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 1319067) (lf 963849491537641488) (lf 1319067) (lf 1319067)) (node (lf 581699) (lf 945830694914506760) (lf 581699) (lf 581699)) (node (lf 16040927463) (lf 8707601870102859120652) (lf 16040927463) (lf 16040927463)) (node (lf 3162371) (lf 9003056064037875679324) (lf 3162371) (lf 3162371))))) (node (node (node (node (lf 1335443) (lf 3227925) (lf 1335443) (lf 1335443)) (node (lf 4362346521) (lf 10201333784) (lf 4362346521) (lf 4362346521)) (node (lf 126457663250566) (lf 990868890211549196) (lf 126457663250566) (lf 126457663250566)) (node (lf 131957033582820) (lf 8560117989505461846028) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 42333143932939) (lf 3293515) (lf 42333143932939) (lf 42333143932939)) (node (lf 129205167055019) (lf 963856088607408156) (lf 129205167055019) (lf 129205167055019)) (node (lf 5436448785) (lf 122610311200816) (lf 5436448785) (lf 5436448785)) (node (lf 141303419314385) (lf 9002758795676143108132) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 7748434236364146507923) (lf 3391869) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 16443220117) (lf 14362083414) (lf 16443220117) (lf 16443220117)) (node (lf 16711868569) (lf 8117197971152999383048) (lf 16711868569) (lf 16711868569)) (node (lf 16577650871) (lf 8560118003799113007142) (lf 16577650871) (lf 16577650871))) (node (node (lf 12550643867) (lf 113260637192270) (lf 12550643867) (lf 12550643867)) (node (lf 9224227824150620029082) (lf 1135026961187029068) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1827031) (lf 8560117987306438590472) (lf 1827031) (lf 1827031)) (node (lf 9445872513900345131196) (lf 7748569357542543196210) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 11074183301) (lf 3522847) (lf 11074183301) (lf 11074183301)) (node (lf 417827) (lf 83569326784536) (lf 417827) (lf 417827)) (node (lf 99740291179273090748661770) (lf 1004417076045676564) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 15772246187) (lf 7453223277486374420500) (lf 15772246187) (lf 15772246187))) (node (node (lf 3154255887) (lf 3359063) (lf 3154255887) (lf 3154255887)) (node (lf 131403384971431) (lf 11677728814) (lf 131403384971431) (lf 131403384971431)) (node (lf 50033618231379) (lf 1044957722384859206) (lf 50033618231379) (lf 50033618231379)) (node (lf 16846332147) (lf 8560090981101837107236) (lf 16846332147) (lf 16846332147))) (node (node (lf 117108525703317) (lf 9664225296) (lf 117108525703317) (lf 117108525703317)) (node (lf 135802102669479) (lf 864786792409727022) (lf 135802102669479) (lf 135802102669479)) (node (lf 9224371956933029675210) (lf 8707529810309797806088) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 136905641238713) (lf 1062942977795948586) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 85835946946058649289785356) (lf 100065222246416) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 16980123837) (lf 1080980466318442580) (lf 16980123837) (lf 16980123837)) (node (lf 1876131) (lf 7748569334452799012872) (lf 1876131) (lf 1876131)) (node (lf 2105535) (lf 9002956967253887303740) (lf 2105535) (lf 2105535)))) (node (node (node (lf 11208417415) (lf 3244337) (lf 11208417415) (lf 11208417415)) (node (lf 819750800901554310) (lf 102265050841116) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 51132727140365) (lf 909817291058266148) (lf 51132727140365) (lf 51132727140365)) (node (lf 1957999) (lf 990873288056373268) (lf 1957999) (lf 1957999))) (node (node (lf 44533509398541) (lf 3440993) (lf 44533509398541) (lf 44533509398541)) (node (lf 7583703057) (lf 12482871354) (lf 7583703057) (lf 7583703057)) (node (lf 64327672045651) (lf 1044949469739343952) (lf 64327672045651) (lf 64327672045651)) (node (lf 13724936101522781798484) (lf 9002902910864219226148) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 12282175639) (lf 11678277678) (lf 12282175639) (lf 12282175639)) (node (lf 8120705081) (lf 1080963973644025910) (lf 8120705081) (lf 8120705081)) (node (lf 53332555767885) (lf 747672308155727880) (lf 53332555767885) (lf 53332555767885)) (node (lf 16980598971) (lf 945859281344233520) (lf 16980598971) (lf 16980598971))) (node (node (lf 8117288054694580748428) (lf 864770298393133072) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 96716463925156082222497824) (lf 666607518017028104) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 16443580645) (lf 666609713886167052) (lf 16443580645) (lf 16443580645)) (node (lf 8658034785) (lf 8560235120479169036368) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 83572548509830) (lf 3375425) (lf 83572548509830) (lf 83572548509830)) (node (lf 3288637449) (lf 864776895462899740) (lf 3288637449) (lf 3288637449)) (node (lf 8781650092566125297806) (lf 909832139229970470) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 62129856946281) (lf 8707800032884510294036) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 936836693155233928) (lf 3457393) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 12416606373) (lf 13825065036) (lf 12416606373) (lf 12416606373)) (node (lf 2007253) (lf 1062977062656868415) (lf 2007253) (lf 2007253)) (node (lf 2023543) (lf 8707854084876131860516) (lf 2023543) (lf 2023543))) (node (node (lf 10268893321) (lf 16107044899) (lf 10268893321) (lf 10268893321)) (node (lf 33539064487963) (lf 1080969471202164800) (lf 33539064487963) (lf 33539064487963)) (node (lf 139103053766869) (lf 891787497708060680) (lf 139103053766869) (lf 139103053766869)) (node (lf 139105067245805) (lf 1098992666072973360) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 1826977) (lf 85772107743256) (lf 1826977) (lf 1826977)) (node (lf 1867988) (lf 1044909887320743944) (lf 1867988) (lf 1867988)) (node (lf 16040911047) (lf 765688905688498188) (lf 16040911047) (lf 16040911047)) (lf 3285391))))))
set_option maxRecDepth 524288 in
private def p31036 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xf441f743f187a20fc21f6c3d107d9151e2ce85468a8716742a145418b3a15022a2c59d0a8944861b79120a28717a484d50cd848a433285bc22d216d41361ea904ca28300f444f464b8486192a285c0410a1544fe33786a8a27b041417590a5025d20c607f805b04c502f62ca85a711ba248441883cb032a40fc0e280bd013603e289dc1752273237c415c91510550b2612f82650c020b2289bc2c501a6032c03b484b922a212a435c91510d544d602d8210a26719bc3515131845e03fa897c19f03b944b611683f2a25708c41f951299046242a203c5e7080d449e32886530b990b0e3e882c30421108e031860708454496123875f0eb20bea891c0d3019e0082890c3d50e2a057c1a4511f8b2a1f9c2d34e5f9cbe3d840db8e10a22f1f9c2b1812721f6424c88b511d8eba160c3d0511b87ae032c8165119848217f4850800d04c9445e10c83a7032a070a88ac1a9018e0842889c5dd0c4144463ef856321f6086c47381c3106b222c41a50f5844e43d2887c1990eae12fc299510d845e0642885c75f073916ae2ca85aaa21300dc20251078b3e148a882c5fd0c41440e33586690b9944061ea815f068943fe39490fd91be244e48a8912a1f7165410d85630b4d289e1b1835906be289a68bcd1721f606ec0de8d0aa1f734ec0db8d1ea1f317f430e4d179a62345c0dc8da4a17f17bc85f50f78f721f043ce4a2d96b628b2879d0f314e143d62ca87e70b4e41dc1f250f395f60e9c574439f87a60e7a878c1f70402064242bc62b010616dc14c88f110fa215a5adc35d06ae2d6a51bc1ff04160642516ca2d06a228da877d0e3045208040f050eda1ca439a875c59f0a4d43a617d8021053a069c1d050e780ae099226ac59d0b3e1352872c6050c021f42175c23f05d5438e1148190a1c3044c26c50df8ebe0e7a835c7eb20d543763f683f0a1b700cc0c2807ca1b30d2c0af816700f9435e2fd841ea1ab090c2fe8260a1a70f4411883bf07e1434605f82b887430f4c1d050cf87a61d7c1d050cd8c7e026415342cb87ae0b2a865c3d1045a0fb2864c2c7218f19dc33985cc9c0f08f4041829a81c303846bd80dd1c0d038606f80e11a2943165cd8ba70a9e2e8280ec3f90c5a4074861c23d010e0a6a860c107005e138c82090390259208e46c8822904b21f441250bf808602ea85ed0bd09ca13846e750bd9b92138c6ea50bb8b7616f43b550118c0e404285cc0cb01f942de1e090b58fda0fca859c7db07c542c62ca87e3095616a2857c23307e542b62eb802920a142ae2eb87750c9942a62ec862b047a020c1258299214f213c42050a590c22072851d08f0fd21f423a2c7370e8a1f42430c91b10c104065828643166503ee08081fb01f50cce1e68332a143178c05d5073879241ca84fc337202142762f1909b807602ea84cc08f0891425e2cf81650042066c10848599256216284ace3904da3932849c8dd21232484418508f8eb642363ac85cca117298c844c5511605421e1199085819603fa127ceaf1e2609b46c140bb8482093a05bc0b7001e02ea131c24304c5420e047844aa023090c80843f587a21fc41b683f4a1030f441fa507f8cc60b4c348447f8b42035c23f507d811e113283dc76109a2150a83cc595044e41cc2d49077910e238e47288e2a0eb0f341a89073844e0f9a838c039021e0082837c75703320e2a836c3d30ece41ae33487d0a0d3010420141e7819608cc07c41e583ca07dc0f350558b6e4154326506783460082832c66f0d4d418e3af87d0a0c31fac3ce505f91ea210a82ec8bf125620a282dc77308c6193282cc02508c2037405450578b72107a82ac8f3123623a2829c77309ca1b7a125c239005a092a828c239049523d648788f4a09f1dd436f504d8e3e05ac1a4504b8cfa12d2824c00f0805411e2de8406a08b1a6434987d0a087138c083812ea083176c125503f843607d42d388371256236a81ec3fb0d5e041c264503b825e40e6422882191f62082399c7330e761f4281bc1530e0a40d60bc90338e5e40c641688e5122d40be33686a6a05b19bc1654743879a054438383350e5e1aae434892b122102063ae854280ff0204006807e8c9f1cd43a187d08c9717f419e805f04c916b632785ad0c951a9635287bb0d5540ae31484570c99044631f80990895043e088810f042140a62f085e71e05409e430891b120d11fe33c847ea04b0f5c16447a78b4219e424147a58f4a1edc3d3502382be40861b381909133168423f488d923622623fcc7f91119001600280032041213e48d884e9173058410847ff8ffe22e2810c37d0d620bb2432c7ff10c9407e2808400a03b10fc4018854a037193444c891b11e5142e2f5850a913f1784201450b8a161012162c3d70589200e401889ea033140420250178bde17846fa486390c621464878850902f238432ec901102d05960b281690041196632e85bb0cb1058e0b381630041056e0ae815b00410fce1e883f2a02b1d740d08542a0271a9c2ee86a8a023018c132500f876608b41f943e587920f92806c1f90402078a805c19d03421132804c7bf0f6e067c1cf5005a00a401e24e84a509222e22802c9f51742129c4f649f58936127c24389f4a0071efc3de900180b6017c1084fff807a101a7fecffd1ffe00940148ddc9fff3ff4693802d1a153ff6013802b005e34327fdc22707c5) (ReplayFast.packedGroup 6 0x1ff21c6c195071947d60cd819d00410e361d5838ca3e705440bc50b5846642d2453c8c7114d47c6309806f1035433e0cf90cea3df16ac8f6d13902f547ae3dc87c10f4547a6055864d23cf204c47c51e58e2e1f428f1c43723c3199c23446c78d8e1f428efc22d23bb1fcc1f951db80b201e28ecc84120a1475e0ca83a7038947561d687db07c9474e10b91cf23a30eac38540e7817e0b5407351cf8ad21f642d451cd8fda44aa83fc8e111fe197446d885905be02fc331907f123609ec07451cb8f860e828e4c195071b1d541c651c78c6a0a8a8e2c5eb0809470e11387e70b5522e62cf88b8a3831fcc35451bf87ca1df48dec8fb110122563059132827722544704133827604cc01051bb918214428dcc06d01d146de47185a2a36b089403691b38b5644e40bc51b1807a10028d7c2c5059619cc15351ad902e16aa8d5c209032146a63ab84370a69469e1f191a5a2c205e28d1c16306954686062846aa33f094419a519d88163fee38681570a211c2e3aa8195079615a43ec821b0b2a236c46e8871212223ec1c6838b038607143be877b1ff6020c31586b1020a028c32488f3109e218441e829905d61c2c33288e8a33708bc07c492782be0d22482c9050d1d20d63be8835124d038e13680e2a333057c1a5519780ae098a88ad1150b5146562fe8262a327179c1ff5191831e01fa8c7c66d019a1aa48099153090146360d08544a317181c2105189832e15743a98534a30f08a409f81dea2c7458c3475181843246028c2d1792307221c47185aaa3031f941f2517f9032221a8bec59f099a40528bdc0cb204945e63f383e4a2ef424c0e25175819645628b9c7e707ca45c683b85a8a2df23fc348515d8fce45728b6c08f017145ae0e290930b5145a63ae8544a2cf1984205846a920b2224482516586ba0b6c1ef5163a2b616aa8b0c82d110d457e2058430a2bb0d74445515b91c6240a8acc66f2049455e33c9024a2ab17f487351538bf618828a8c5e107fd206e074881b0d21453e3a98532a22b1df4887c8fb11b943b613d8eb4a1d3221c471911ea1b308b484050d180a6015410850c9900220e2860c2312101206e40d8904a16719b42405079802a01da83ac0c101d141ae3ec905b8ad2452a829cd2709c63572820c66f058d40fe1c6887790ee239a80ec87107152136471884c9ff71dec2eb877c817b086c05e4a2d848e43a2161c3d70585215e11e8856944f165481f42c984860b2249ac3d521b124ce1eb90c89263090c87645a78fbe169a497c5d720a524b62ed904e9257175c82d4929879241e23a1c35b0e8524862ce9114923f165c887475b8eb641aa48ec0872039246e1e790d0922b289c516490f879242ca480c23921812396017904091b3176c82848c98fce41d2174c23f05d10f9e1e483e6853708f414d4299847a0a62221c3f9088516a62ca85a8866b0f3419a42b9879e0ae215bc3cf056d10fe1fc843e86630f34198432f879a0cba15dc3cf05750bb611f82ec91170f247fd43e387920f8a1f0c3c907c10f7e1e483de898f0fec263441587ee1052261c3fb0985132e1fd84ca898b0fec26245358b2e14d2234c59b08d1209e44588269113222c4444877911621da437c88b10dd2176445885c9037222c40d41f591ca07d2419c8e5106522b647288ac912f2394464481991ca206243ec8e5112d20b6472882c801721f4005484990fa2122409c87d1025219e43e88669003236440048d591b22352408c8d9102122ee46c88ba900b240440248ff920223fa455c901115522564808894918324544604893922a224a47dc921123d231e49088c6914724844514873924221ca474c92b11d1201e4958806918b24ac46248bf925622fa452c92b114921c6495887090d324ac434415991f60562484c8fb1211234e47d88d290f723ec43d48d1921e234244dc90f1135217e487885e901b243c40648af923a22ba41ec91b10791fde48d87f69167246c45947b592621ed2478c9350f6923be49687b491db24cc3da48eb925e1ed2474c9290f6916de47685b6907f23ac2db483d91d216da41dc8f10b6d20e647785b683eb20f40fa4837907607d2413c83f03e9202641c81f4900f20dc0fa4159904e0562028c80700a1201640480508017201400548019002002a3fec7fd00151fee3fd800a8fef1fdc005514d8082141c202438987960e221c5c3cb07150e361e5838c8a67165c299450f8b32143a288c5990a2111ae2cd846a887b0fe421e444187f2110221dc3f9087513261fd84c8a29716542d345a38b2a168a2d2c5950b49447e113911ea2170f4c88540818b3a020286ec3d121b9439e12190e6a1bf0f4c86f50d386e2434a84fc607213d42c611290b0a0e71f9c83950c38c5a430a85cc233217145262ec824aa28f016482b506f879641ba83dc59d20f540b61eb902ca28b00f420150198bc24062814c5ef205140562c19014a03f010480f42c787ae0b1a166c3d70599120e2d084828543091415042a5848a0a92151c245054514fe2ce853e88fb168423e447b8b4211ea240c5a109010d1e1ea834686970f541a5434d87aa0d321d1c3d307450e761e9839c87370f4c1cd426584860992130c24304c1099e1218266854f0914153425f8486097a28cc59f0a310d161ea834486930f541a4500f87a6403a17dc24705f50aa612282a887df)) (q (ReplayFast.packedGroup 6 0x23493f829501360d3c84083ed0fe21fcc1d283bd07620a9c2dd8635213643e453e925115562dac2b491c9032a189253eca7d051609f47814a7d9d6e0a147c6483595d220d45384a758466032c927808d24fe0afc1228a7d14ea42041f687b907620a9c2e0927b028600f49404a7794ee2d4c764827f1eb12d4e14682871d5129de6bd8d9f0502352a53ac72314f229f405e87d9044208cc065924f011a49fc1288295069e0d9453b8a7507622d9253cd24f011a491a53bc22102a249c443688e3105a16ac0bc848500ce421a53aca7514ee2d4c53c83ab16ad2d4e3088b6c94ef2d4c1d58a7696db1f642b284a10c86452c46f88e1122623fc5b6872e94eb2f3c30891dd14ee29d42b284a10c861d5488a51dd8fb215a48a588df11b62374489887111f61cbc8e487af16a6190c3be4bcf8fb229e45ab8569239221dc8a54b6584660fcc3de87b723ba032c927808d24fe0d941a78a7d017a1f641108251249a0f445e7800d006200ec13290870b8217f424285ab11be21ac9388ad704421f642d588e111fe237c489882b02de1844398872f16ca1ec42c8858d0d1a1a44911877504fe3b5a5e7d24f011a29f405c4b658e621cbc5b28b6d8f621a325b2c7750ee63f0253ec0bd0fb2088411980cb249e023493f825107a202bc1de90cb07e647741a783650f6e1ef45509087090a16ac46f886b122649c456b83890336067c0e382a70b76171c84d82fb06521b44308873087131ef43db9003042209949029256817b08cc065924f011a49fc128924d07a20e2405e80af077a432c1f9836506e61edc3de8aa114f92d8e2d5927110df21bc4734aa1848a015c87380210b82066c1539205042129f693c90868713493c046924d04661f4c3f187df21020dcc9238bce817b088411980cb249e023493f82bf04a20a54122809b249a0f4493e83f506ca050c84083ed0f721edc3de83a50762433415385bb213641c49408031210e12141c48349209a0c9c0a582010da216ac46f891314fa2d9455080bd0a9215145524aa196c62a825b2cb6516c70d8c9334a7d955a2ea45b6856701790e261d2822105ca0d0410881930b56236c46e887121220e245b18a7d0ace0712940c16300420bc41a4527f85961eec1f983b1235d49f6927808d048a032c119927d07e61edc3dd82cb24fe421c018805721ce00842e082a703460bd41cf527f846649f41f987f1249a49e62429278a4fb493c04680cb076246bc15385c124f7099400680b8a4f32ce411085ab11be21ac9388adaa0e302341229070a4ef023405c410182022cba93ac15b249145de10d81970aa245dc8a5527386b6496281fca1113fe28940ca821b239e1d5481f527186b605443838334a40b091414e9205073d49be30a8742a4db1d0c56a526b82d61462505c54f141549a61108178a4cf1c14395525f82a2054c568525982a2494a92bc5c1054d046e0cd81dc822f046c08b8210a49f079c06592570f760b2c02b87f30466493c85c925924be0ec486692670962120c303851d0841499e06582cb24cb015c93052638c2610c2845c4cd0a552a9684585650ace15345525261806e01f292fc1e70196495c3dd87f30f7a1edc119924f21720f441f6836524bd488e91181ab0422052c0bc5223a19a0a9c00d80951242488c2a3525f81960b2c87385c30b82404402b925f053a4984108839f022a00dc51652618356113492e525fa19a497624184b0a4b7051c0ee525983ce495c3f882330196493c92c90cd07620fb41b8852ca4b342e40f380cb24ae1eec16580570fe61fc43de8233249e09141e88523096214b40b0848306e201d41089011209a02541788020953715942b3855f1535495e11980cb03ce493c1f9908107620dc41b292570596015c87385c1054e003c03e525781960afc8d79255801e005403e52538fbe46ce11091b2a4a3190c584524fa04a0b143dd867721020d9487352478fe647dc1d882a70b8216ec31a9246a49b0efc85a42c986ca0b24925c00d002a02e2924c3710321491e3109132a48b067c1db81dca4870f4c0cf8210a483067c1d0521b8f6e1d8c3b390130b99485e03691f294b329642a78a4ea2f319e406b8480a19f055c90d4ba38776433a4fdc22722f127be4f789fb093e2e8a4f7c49b094e27ba312d2170389188e31185b90c4948fe21084828287034c12c82ca826f04dc0a18020a47b08948d6d1ad01d148ee01880b0a4731f0c2a152218cf2488291bc06d02f112d606b84b4a46b18f4153523389763df2918c21b0942473a917c2d90d1d48b6416886c954f48b45538571174548b62b48565152522ae45588e0a457054c0fa52298ac20884887d14b221e1dea913c86f11e144563ec9114a44b448c1655223899a05b2910c0d70595487e0cf81e0a43b07c4074521b8e1a0cca90ac47f219a455a8ddd21502f122a68dd88a8a43306941085217906621d241ac1950eaa20d40e2521590562022023c0470be64322909c3cb10e2201c1c5814b05ca0d228abc0d722ad46963ed91a507cd484601e8406a41f443c8a5520d840603fa905c03708014826415888307cd481e24280faa3db086c09391ed21f545ce1139172a40b0454010520383560e7a900c8c111bd47fe1f281c523fb20cc44351fb917e236c2d551f980ae00828fbc7f3215d425e0579096829b053c0a682eb10ca) (ReplayFast.packedGroup 6 0x144c35ac059084113c691782a8878f021405542e98bd60ffa154d289217e31540179019190a48144208847108a21844118909025e04b493f9283191a0aa463d879925190aa6609928920323214902884110c2211448490bf18aa00bc4238823025e04b493f9283191a4a3c64582a9108623d45408bd307a60f1c1eb83a7075a191c3f28b5518f20c0c63b82e90d761ae435a815119020cd4278886b1676198c4754b55a51240646429205108221844228909217e31540178847104604bc096927f2506323454083d307aa0d4c27d8b5498274a2480c8c85240a21044308845121242fc62a802f108e208c097812d24fe4a0c646929318f606dc63a8c12a5272a0418a830918f231dc1a982eaa5072a0410c92830dbe1b741d687db06c231ec1f18c7911060bf44358c7724e20baa947d019190a1e54946d289217e31540179019190a48144238823025e06bc27d8590a4ff42fc62a9019190a173c2ed85051919481685f8c55005e41442e792232409406685f8c55047249fc64688e524fe323494190bf18aa176c944802f108e21144118909203149fe923920597d242fc9028c54a03304bc36f876d252d31d62f5928c96a30eac56e482d90da20b40ba4a819502321c85f8c7518a92a0680c90bf18aa04845a885db0bb232346459293252a4a3c54081fd040a077c01e927e95030f4427f8a80a52b42fc62a8b510bb632342e79019252a4a5c64285058a0a0ffa94bc1af07a60f440dd83c518f54a5685f8c550bb2322c2ed8c8d0f2a1e5c64281bb18f54a4e26e8b510b9e0ffa945c3c314c12d469458b51191a13742ef83fea5172d4464690bf18aa40640179051108e208c944812f25164a3e27d83d115e14a362828ffea517406464281b925154a0e358928318ed4a26083810519024a2463b4b51a17e315480c802f20a22114484884710462104430928d16a231dc08286b105d64a4494786dea52313748a8528fa17e3154017860b0dba04b43ea874296a342fc62a9019005e41444228909108e208c30583d307aa0f4417e9283251231ec640904309c6240436f86dd0ee20eac3a18b50a51b1b4485f8c552032048463c8327251232044808171250a2fa2945d14118254a261e983d5023a1b3417d52878c661952942c5e124454a0e1e983d50d5a1abc17d811d190140666158c7380824062154c62b055231ca406c80d015149fe2ee8402a4fb0004001829b10c60bb2478c5e12299217642e88f0a4f712bc07f527987a60f5c9285275808649b62f78404a38f0f4c1eb91c698ff1dd459b42a987a60f5c31386290552026463f52578c56381a406c80d1085494604682a098fb144c2148c7ca49f17ac88450e18a264382924c5fb0841491e2f584ff221148be26e83fea44700dc2014c75850231d2902c27f18e947862f09108a3bb0f541eb805704bd4726331922ea2ff12bc859510f87961d5447450f990d221fa838c24504860b1a363c6cb0d8d40fe3aa877ca00717ac8a247298e0a1ca26cfd0fd0e612f3e06291e0973b1ee43e486a296db08c41f64b6b83561da42a14b658fb2443a5a9c0c701920082595c19d03362aae03a807300412a868bf83e694fb06543aa838a94f3089425385aa8c4b1c340ab833485930eac57340bd84660f44065924f017a409416287bb07e642041de82c8871315a40e2424d82a606fe382850e817b06fc05e8233065e29e49268100837f08cc1978a79017a2cbc119832f14f2032c927808d24fe09140df837121020fb43dc83b1054e17042dd86350c4a426c87c8834837f02f4119832f1662493c119808d019649fc0df824d0fae0e241b280bd04a218449364389817a08cc1978a790196493c046927f048a42041f687b907622cc415385c10b76189484d90f906c629da126c0bd249a2cca0dfca1f017b08cc0df8371065e02f4926824d071229f45124a7585ca1b441944389837e0dc4119832f14f202f4510424d837e0dc4119832f017a29e45108389035e08cc065924f011a49fc0df836520220dc419780bd14f2493453a8659049a18445114a758bfa49ea126c1af011a29d407984650172093484d4a759fce45e424a8a16871306fc1b2837104660cbc05e8a790196493c046927f249a0e241f983bd13fd0e261f58a2504660f444ff87bd0f6e023406580af0cb20e24550819f054e288c2dd909b21f229d45108a7d8c86285253ac4650c222882232cf8d1bae09fc78141bfa49e09140468233019649fc84087b907da0ec415385c10c4a421c242832f14f216ec87c909b077a0e943de87d3017a0afc14a809b249a29dc81f8465001a050c80192750326048453a821b037e424c2d54a7594e20d6452e48a385063ad241aca7d14ed11961e8907108ca0992312c03100ae4a04873446582be4922197c3730fe2420205ecb6516a629e43128a75017a1f6411082330196493c046927f057e094404d8b3514e215a441a83b107e60fb43db836520222b640a88b090ad248c425088df11ba21ac4518465086a120c1978b1305ca10dc1cf81ab165520d6555883496cb2d4c53c8a75017a08cc065924f011a49fc92683d1015e0ef4865865907e60d943db87bd07122a840cf81cd054e16ec87c8b090aca3e2c7fa828d1ba52d5e2a78b9c96a729e453a80bd24a22cd2555cae9075629c2312ca75017a088411980cb249e))) (q (q (ReplayFast.packedGroup 6 0x10442d985b10d66130435b84cb1b8e1a0c6de844d089614ec236846f08ce36d420a8007009a012c05281af036a06c42c881f50eda19fa052c129014a05bc06c864d0975132e23086850c9110468a4884311ea210445981071902371c2088dbd089a14bc265850d084210946da4c81a292210c47a88471022208c42088b3111a302460681070d0636f4226844b0a7611bc29784cb0a1a148c292816f025206bc2c887e90fa21ce46d148ed801a008c2db84e3107223b42718ede91db003401185b709c2138c41c88ed1e0e3c042e78c811c423ba271ec28d1d713886710842b1de53206314845b1902202c409888d11f2163c208864908ce3bcc33e84b09903116c0428c7b20b202ac06c8ef3035e12cc2c884670eda406a476c00d004616dc271828710711a0e314845b0b1e31ec64086488cff191c341867f11d9321634389d090733c1441c8dd898f7021422d80a8907309fc7c745b78b6e391c69e827f1cc11936296864d0fde1f422dbc5b71a4e0a04695460d831a060410845b78b9e16e441c860d050e38fc2158e41257a16da4ccc58703421642401c5870b2206842a3464d8a5a1c4c292460d90060a1c72584df1c8a1834450888d102623cc22d8629010a1934055876d035e1642306c58f08ce107c2dbc4291c79104631486851909002e011800f001a16dc00584110c1a20e61438ddc8c1b1834401c2871c9118362e785b907f610ac1438e4b1c821abc2148e3d083e108495e84670a1a38fc314845b0b1e266444e880312121ffc41c84c30c1a14bc29886d91c8a1db42c3458f810a18a463d44118b76173c69f8d271a82342c35791491082211c42288b31022242436f86dd125a1db43b987271a6234ec69782fd1a5a4ad4297844d0b1e34d40d7808508b602aa005c5bb0b9e16e4011800f001a041c00586af1db64b1c6ad8d0d082222f44598825120e356c35790430dbe24bc0d7876d0b22355a208c3fb098e1324286852f084211346a78d510be20214314845b13321044864504f847222f47d6c84911c93b6e7d682870d5e041c2e785b9209e208c45d9043035e06e42148edaa09f242c357904b8c2a1b727f4d04f036e242c41190429db7131c264850d0a5e10842c48eda9f970cdc1324fc58ebe1e7a7d6c28d050e379a005c00b1a4a3b7e1438df88017002c78382871bb5365e2158fe88017041c2dd85cf0046003c0058d5d2292210442388431166208c47a812f035e06e46ea8edf1b2e4ad4297844d0b1e36f43b6862908b6193276fc1071aba45244238823025e06dc6d582fd1b470a146d1400b885616e4011800d050e3bcc005845b1dd2388695e84291dbd002e2158ef3020e0fec4cc84291dbe107c23684671dd20214314843f114220940058069025931ee22d843e8b6f173c96085b71ff23c1471a8dd9229231ec08380232292211c411812d025e05bc0b881b71f7a3f14292850d098e1aec17e8fac8b6f041c2dd85cf0b72008c007800d0b6e3c0c6eb8e3325961abc0838023001e003426384c90a1a14bc210844d1f963f640248085258916de35781070b76173c2dc83fb2586405c69082392596131c264850d0a5e10842268e211c4a103c29187230c52412c2db52cb917a2094038812ca58b08e4357810707f61fdc005881d120e22f409686dd098e05bc96252c3a58e356435781072586131c45e88b3104a241c82186df125e06bc3b685911df94b0e96386af020e0fec28684211dba01249658999081e4b0c264852f089a3b9c042862921914b0e45e88b3104a241c09686dd02de4b0a965c10708b63b9c226852f0a4a13240b792c9917a209409652c78d5e041c11c890111ca05bc42088451166242426386dd258b1434961c7230a514b067458e8d1c8e378c3579149108a242436e92c10e46143429152c18d5e452442088451166242426186df0a5e1db43b985871d0d4afe37c879ea4d71c7c93552bd8b7616e4236841f002a112a80dc0850c52116c80d843ea573043417692b920a14aee017837d020a0a6c429884f10ca210417685af20a14ae64308840a56f4754403887ea3ff08648ff52b5821a1aec26452b38c66196a958c88912314abe48488f690cf0bb4433883aa55b0eb457552ab8036004405a52a9802a02d2609c03118254a962de92a4a54f006c05c52a58b861882951c7230a554a362ee928ca09f138c357904ea543063c03c529f8022005c03e529d81b201ea94dc62b12554a662988440a0bf417c324527d86fa49f294bc72306f14a563bc8c2aa52718cc947c5dd0d36195a946c69b0c35027e04f87f6a5130d6c1b08ac8a507003405d4c7787a60f541eb82a318ee0a8293fc86b101148162dc85c10cad47f6019818500f1412e48486dca057170432d4c8588a61922154c2a9190a0f5c1ea85b904c14066315883c991b00342014c8b8b82112a643c53115193216154840307aa0f5c006825e9903119c06c904a98fb132463dc8bb108d1f1e3e3820509d213e42a14c798c0e018c1334c778b8200541334c558c6641f2615c5d920a2417c81542a98552407c6154c1380f22fa600a80b297a70104283840096ab21044238843111a204447a843f015212643244b3ba3fa070a540c513084113c6236811085530aa426e8a81191a138c6409291190e13c42de8401241600445f48c7d09b12a062f584f08d73) (ReplayFast.packedGroup 6 0x82c3e5859d07860c241de834910aa29345148a3314a20d542b08a4f0dea291a42ac59d10aa295c51a8a2b0aaa0d5452486f514a921562a7854b147228bc52583550dea296241dc3c30f4120168a1832a891b201441d848c90a320fc351483b907620fe10781ff0bce488c8a280f890771f343de86a2907316742d08447089220de2dd9048891b168424684b319c112362cf85a1091a27dc4f3848913e512362cf85a1091a125c2518b84891b167c2d08bad091a2e5240fc73121fa168a402c81f0b3e168441b8bad172a122c4024837903e12942d08804903f167c2d08bc5175e2e5c244880589623382400c77d07cd1fee3f184ab21621fe68ad86908efb45bc4424727a37a1dea384c41d08361ade00685b9080513062cf859d09811a0e36084d48cab07742c444c18226135a220c59d0b42103e3198446871716743cd858684af016420e41b596162c142a78b0283631f6c3a991be82ab159439590fd2295043611883772101042e031918a81bf16542b086d70b4e43f439540c38772437a054ca0714162822028c7eb20c5012e08286b1025a429417640438c9a1304028804b008600dc0208d27020e1abc26e8023001e030c6a8844d0a5e132445e88250151030e02180370082349c26e802302a902a682181b9103d012e02884c10c9a02a4061804b0bb61abc26e80370046003c8a48d331082211c42181b9111a22cc40888f5099214bc22684f91b72116c3418b551b81012e01180a90982176c32684dd0186104411c86af006e0fec47289011082211c42288b31046242426484c720861b7c36e859702a606d40d881b90faa1d4c382877d1246249446088970a2214d40428801009607d427c8bf8818702a426085db00a21abc32684dd006e0104011800f20a2210445984c90a5e113469a8531021502a602884c10c9a010401b81070bb61abc26e802320a2211448486df01521ddc08540a989ba1abc2ed8023008200dc0839051108a242436f876d0dba211c4088009000e030c69787271a7a13e469d87731a7e195434d8d2b1a6e117c06f80a88187010401b8107021a34b417e8d3080a31304326803700860104011862700a2030c0838d271a6a2364420888d0cca042e27c8d3a8187193426080510d5e137401b80430082008c00680c31a4e34d411c85db010a47642e0862707f622cc41e87f7098e143420988388187130432680370086030c12b838b1f5a0e2c2ed8043006e030c12b86270d5e13741fd88bd1076131c207800d0b821434210805109ba00dc0118dad0882042a1c5c043006e014431386af1aa20e2c45b889b103e1996042845925310e2e26e803700861324298881e84af08e411e8d5b0c6a3512061c05109ba00dc0218023018608e412b40c38bae189c35783fb0716030c41e438b8046014426e80370086210447282579aa20556220881e8187008c02885c10d5e137401b800d07f622cc263850d0842030c3fb84131b5a3204085c4f91b5d030e042840f1b59014631386af09ba00dc0218041004600341fd86330c7e1fe4172810b1a4e356c6a281070bae08f40418fe90d6e381c14c80c300a220f2061c043006e23cc41b405187f622cc3fb84c9098e05540618257082641bc439805082171fe41728023008200dc26e863f0c66189c35783fb0472176c3849051020e042c420884517be2f7469f8d29109e20f4484892d2152381c36f86dd0cca1d543ea870311de21cc1c547f9806e01043fc8709021a041c696470989ba176c0068023006e1abc319863f20a2211448486dd0dbe1f5442188f50472189c1fd8841107a22cc2e084c9098e165c286875308421fec495870909f235ca384c7090472020c85487f7079e19940aa80c304ae104c40287b48ff735d46d9808308261fda3fcc00d00460104021803709ba18fc31986270d5e2f9c6938be31ab635146a481070bae08f404187f9070a1adc14c87fb11ea20de495881f89f2355a3fdc1070d5e0fec45b881f107e1fec263904302aa030c12b8413036a20da35bc5c10c4e0fec42a88511176200441f84c70a1a104c35b47f985da218c92b46b78842353a260c037004601046a081070086357432684dd0982376c6da8d32898300dc6d18dbd0086357411c80411a82041c6038c0b0c9a137400380230026003c1fd84bd0c6611342978e21109e22cc26484c50b6616bc35684110b9a36ac3fc8d770106381c14c87f7018635b40aa8dd90982211c411812f036a06c40fa88750d6d38863268037008235040838023103a13746da812e9b4700dc0208d410c9a13740118da30883021408381b908b214c4097881d111a22cc2208dc78b66132235bc6b70d760e2a6dac1b91b4713e46ea4d6d8bfa17ec6b6804f1b692d56042862916a93036606812e906f201441b4d33a0764522640c4e30d5e041c0dc8531208630362648c099166207241cc4211a65192625e85490c911fe631a867f16d60a9a359c38f054d19fe3cd85b68c9b001c1ff46498a7e14c422c8b8c8b6f18d432d45b18c6a0ee4153453b8c6a195a265c71b0b9913062ea9050882306dc81d9050814b18cc225404d8c7e1132003c03d006e010c0208023001e003425e85b90b9e16ec2f585e707fa178400585b709c6041c41c88ed1bb642f48298c0b181a34946038c092292210442388430ff22234411881111ea)) (q (ReplayFast.packedGroup 6 0x1eec3e1879c924308bc4908aab148b167490c410d8fe20432520c22d07e128ee0ad81909473086c0e14a3784360712519c21923ad28c63ef9266924700bc4914a2f8fbe08848fd824c9457167c2ce85670aa22e4a514c59f0b3a2a2c54e854d153d24062a78a40825b168409648bb917e2442431c7df22ed19962988dc70cc91e6e2f58ffe8d0716e491145f3806a02ea2c5c18f24c9140e0dd8777124513f62e385bd0cb513ae04682a4889f1d040c3850321d508f611e85d120311106275868283b3076422081d9117601a427e858b03b2113c617879b188e17cc2e8886309fe314a431c4630c5608f43b984e918860fec431458b8b16076236cc7730db1218e357905489fb01a40ec84fd189d162e280879a89fb218c6618429180a140448044c1896230fa0ecc4c1084613f40ec858a8cab13f42c54509807e49b2246c88d0b1d07660ec85090ca907660ec859d0a121232505c70711d1281e31a82a68e13089c3f390e907cd108e211885100d2109461f442380d230dc2d0859f084630b427d827b17c113065038c47098230ea2f9c59f0b4217cc2f88c2d084630da260c4590b3e16742d084c1188614c43848c371726102c5c347098b3e16843844a078aae14042c549f3905205e2492c497018248f23ccc05700f9101e02084068b171ef43e589250f31155e27f850b0b15092e2ce85570495256e2988b029203167c0c285248d1f456c347458ba49e162c3cc424b8ac62e62054c5d5049501a603489010152167c0b786f50a55195663a81ff040e1674285865492471abc4429042825b03cc259406980d22144670406980d2248c611845508c204b2491c0690b3a168484c8cd308a224ac67c406980d224ac67c890109d233b44288ce10b3a168484c8cd30a62248a495c03d09f2101c49548518f9a1ef42d084b310a212c2491c59d0b422e1c2478b9880d301a427d8cbf184602a40b7859f03fe081c2ce85a10a4a13e4274850119f233b462581df0372248c6698531152e102c54e49238b3a168422385bb244501a60348cd30f3613e467c8c2303fe081c2808c4b03be06e42cf85a1150e2a2c431840b197d01a66118c01004a248c68380a902de07fc103859d07f202144f98cf90f3213a42808ced1896077c3578531020e06e44ad84c900d228163ff87fc93e702a40b7859f09f21492491c4dd120302a40b787998b3e14921c5c2210fbe452c175d0fd0e5d04b61758cd2815304b4669838b0c5219042ce80a91a0e175c48089231256308c042920b0b0e162460080250f3124ae3e287bd0b3a161c2c481db0f3d24960c3874b220d248e48084c119da02a4683838b0c8204b466987c50f7a167467c879d09be14c43b98bbc9203130467680a91a0e04b4669838b0c821f143de859d09f233e43ce84570a621dcc5cf48558c52115c298843a898313a42ce859f098102a62f580a909fe4424285858b946e1d0488344fb8b3e168412b44d78b7240aa26ac5e72289130626b84d50022411a1c5cd030bce0e2c8a28c228717340c1c584ff098217940968cd319f2116404d859f03fe081c2ce84050a16004462581df09ae06e46438cec89831e5427d858a8717340c2608cf90716179c8a6438b89f2026c0ff82070b3a16241c581dc901f179c324c4f907fd1306683812d19a6021422c86490982312c0dc80ab101e208442a46498056312c260c12d1a0e1304676850109be334c3e28648898313d42604855805606e42728130825b16742d0812d2132308a3ccc76d1a0606bc42a91e88b1716742c3444f8b3a168404c863f089d04b6096901f189512363cc858a825b04b4175c4411a0504b6090812d05d6123445dc4f90f351236683864101361f143de81ff040e33e40ef879d08c61dcc54a42eb89fe1e6a096c1b919f206bc2ce84f90b1102a62ce80a9025a1db427c8586825b0bac09680a9091a1f143de859d0b12161c42a8a3d147612fc67684d50d8221861e1879e90ab16742c385891a061f143de879b19a6116c61181db18ea1e7a3cdc59d0b421124223800f0b76101236ec9130e5d04b680f859d0b421104669812d14a2291421b8a40825b110466980a90f3604b490882eb89f202a2096ccb1189607fc103859d0b42308c0ee81b71406281c21b8a0481530bac67c859d025a02a442a81ff040e1b7418d81e08dbb0bac18a885485d70bac6258d0719f2167409680a910aa051c18984c1196233b43bb84df14950bae6838cf90b3a04b405481af10aa07fc103812109ca078417e8311077a32a463681050d6200bc2ed8129103a208c430890b05d61b74196929690eb167c95148638b3e16742d0841b083a170400a844e8f2f154451e412d90aa33e43e287bd10ea04b443187a0825b1db417e879706260c446548d07189631b408286b109ca176c017812d110b44a436f48758f8a1ef4439c7a3062a1e7242accf90f7a215443987c50f420f0c43a859d110a281c2b38a3c910b15442a68a0290eb16745048a4d0ab628fa439ccf910e621d452b8559147d21d62a7854d148121ce67c859d149a29442b28a3c90ab33e42ce885510c602a60548873149a15a452848738aa2157452b48638b3e1bec4394855995a33e43e2820b0f7a167c0ff82070f96218c65883f103c2051c1878349073e2154439c6f10a4d21562ce8855146628c41d48a5090c7) (ReplayFast.packedGroup 6 0xac14c8ee6a077368c1b18ecb0d0e188c76450298f761f2437985e10e953afe16e8aef08162bca6d5d15f027704ec2d54d458bde072418a82fd1b560ec41b9836506e2351416982df141a02f44d54d458c4616ec2e787c30f9a1eec823893120521a243438eef1e0a3afc74d8d4524c21ac476e801500fe0b4c1fb85f5054e03cc75188571be940a681d9028a08f411c34380711ab1411e814828d1ab536ae2f78dad1b56411c7814919922224644348889066a07a41f150479c4219e434484b11ddd36ae6d586870f861f343dd8369051a356c498903b84ea3a72815c7df0f694066385905aa02b0f8c7f4c6dd11053f2e10f82d89f770b7c4d54fb385ba284a7d8c2dd15913eb611387b49e43086c3da4edf8412056c76dc08d05893b3689d85aa9d87102c2884ec185be274a710c2dd05a62aca694c22705b133fe1af836315f243045104c7f9c4231ee10480f88bdb421c07f83db819a19ea19cd11f20ee222a16cc7e72306222a15fc233210107460e882d905ae270a0e8cab305c226f20e4c7bb057e072419c83ef0f8617b40e88af918f60f6c76485df0f3e31fc7664c7b9dae177c76187bb07de2be4144835d1a9a28840c2832a83a317840e847b585d616aa0e8c7b50f760ce41f787c31d920f6c0e892bf15f9074676483db0f760fbc0e8429985be31ec13882d310163a6c4278d2905323a8a3dac7bb06721f0c76b85df0f3e33fc3dd83ef0f6917b63dd83ef0f861f242f685e30f3e1d2c7608af9166e2cd476d83db0eea3ef276dc5e306be3ec2760c7bb07de3b0219cc5eb06713a7e16f89b09c4316ec2dc87cf0b1603e452a80cb0cf50ce63e187bb0f3e17bc19c8e2087430e842d54a2d8e0e1cba1d0c8df0e0e1b7219cc7bb07422cdc164877506722be41f98231046628844e8806b00fe357219cc5bd0f9e1f0c3e683ad05b60b3c53789d1158249040cf822b019634a4108839f1d3e0ce408a830104e607746ae80af21a228b21d0c7c30f7633fc3ba8edb07e644b411881f7046602dc03f8df91aba036c67c8273074234a474f4edb8f763b063da8cfe9c4317bc2f08ed69b6b016486b4d778cf212c267fc34105ba42bc57e47b58c861dba3b8c2df05ba270a3b7c2dd15d91c9687e85aa86830b7c4ea41d18c862bb20e4c2bf1aee38846da87251d963c1c1ed87bb07de1f0c3cf87cd0f922be457e877706560c8c14482d304e23bfc6ad8ab31d3a24c4177834115ba0eac53081d103920b0a392c5e30f760fbc3e1879f1f760f6c3e487bb0e963fe467f8d010cbe2be457e8afb0ee21dbc39282d30f6a2acc47f86790d1a3a9657b849515dd38862ef85ed1e05381e383868d0e5e244c47e4dc781960b126dac2bf0bde36b47814db391c223fc3464dad8e92188a6bbcfc30bc63b6215fc2bf1aee1a1c6d685ed0f760a2c761860b0f861f3413a8a771d2224c42dd87bb0df20b241778d269b5f0b545604dad8d0e1eec30587c90e96185459a4d77857e35dc1458eca9aef182c3e487bb0bda1d2c3e1879f07de35dc6d68daf04ea0a2c7904daf8f8634a41d081a703460a2c1468da1006a47e26d6c2c91b5718446d1c2dd15f535de1458fb29aeb032c6b9c22b01fd35b604680b49a0f296c16b8a608b1707dc10180f8857f17bc15f868704ea0a342dd858b0bd61f0c3e687bb0f3e2cdc16487751d3e35746838d268b173a4c2c58d4c857f17bc76c87c30f760afa6a7c22b03b9352602c841e9a071d5491342bf84ea0a3474e8d03057e1bbc3cf4d4588e6451a694c5bb0b7234a215fc5bb0b72356c02b91971f960afc6938ec11d4a0df4573861115d1340e2dd85b90f76356c02b91971f960afc6938ec11d4a0b24681837d05ba2b7269ec12f001202aa699c22b01f134be16d8af8990b036c6424d2d91d2244439542c9966e2b9c16483a9225a2be2694c2bf04c600541524d278f860e741cf82bf012a0a92683c3371261340e1f9912d05920b7c1198cf9936227041d589d4859329bc1648b3699db1aec95c4ce1805a34ca669c22123dd330e3e1921a8a07138428146d98bae1b62208c02d0821037e3ea80de8713086c1c44cbf8fb248a2658c21d242d32b625391b4926347744984cab85a224f2028c3d300a132a61df928a990f03148f14c81833246a2073c22301cd31b6248916698a708748b245a78b2a169a625c7df0e8524ae63a892a849715b41254851a282214253ec3ab14f9311e27690e0988708648ea4c3f8436473a472c23911c9222e3f3888a987700d48504c37819a45fa617c7ed21a530b62ce9014984707dc10180fc980f25d4247897c980b0b3c4b64c01807a45b2491c4e312452fe653b827d0516356214cc0830c560a625f5c53708992f8e8d782a097c317dc2fc87d0975f16045d743338e0e0cca5eec08d011240925dec5a9115611aa5d7c4cd174306842a14b9780e20d5c9344b938f921f0c3679102970b08040fc81de93f317fc20f49f580ba08424f2c9f513ca27ac2498b8893cb129c24789e493db27e425384a5093627b24fccb8513f212744f54b858952127c5d04b5594ee2a7614488a3851e228a54bc36904c12a2e18082fd03c12966154826f04d632aa52bc2a904da09a45f5415da1ca09940ae913494ab1684066821094a3090c303908e949f234445b4a4b8ce21732494c7e71251292604682a6948f)))) (q (q (q (ReplayFast.packedGroup 6 0x2be4167827d050209fc560867901960d041648b2e8d1b08641d6890e89170b740ae827f050205ec0be8e210cf2032c577876f091603f46bb8e208917122c109822b14c22bdc2b387e30b5217b646f889308650d0625880fa85931f9c1138b11091e0b24510822f00e627e41a08dab16410b2624787e7044e16ec3dd87c923660b640a58151074a2b5c6cf82c905de349c1a643418b7a1f3c3e687c902c2248428c851d022e136a161c0bd0cf505f63dd82c302f60afc0ae826905020d043dd82c302f608cc1f983a501360b4c34683c1076a05f452d8abf156a2ac43f1821b0942159c0ca916a82fb08cc33c817d096217b2346c2d305860574140817b0cbe45bc05e8a5b158a2afc55a87d70c8648c42508db282fb1eec11983f302fa0afa161c2c302ba0a0413e817b0d1a2be459782cf044e1f9c56086791622207c6cf83a522ee46a240fcaf9059e2b0433c8b1104d209f459b918b074a222c44388e3234e032c2dc87cf0f9a08ac05680af0396076c108915d160e42e42b28f1c8d1b0a0404d82dd1c422bdc33c87e315de125440f83a50d1a28dc8bbc0cb0b721f3c3e6822b015a02bc0e583bb042245748bb481f85ba0a0413e881f0d190b0e0ae828104fa05ec8bf91b515f22cbc16782270fce2b0433c8b111b3e0e9416191a987c629bc44388e323521f0c3dd85490ac61e7437b8b1a9b3f1f0c3dd879f0f461b443778549166a367c2d351b581360b747108af70cf21f8c5778495103e0e941618a3794c2086c3b785670b5223748488a37032a0ee456e481f9c4219e457784950fc61f0c3dd879f0f461b443778549103e368a8bfc15d04d209f40bd917f15f22cbc59b82cf044e1f9c56086791622462c1d283e3110e238c16191a794de469c61f42c38b720b0a8c5c2cf158219e458887e7044e2cdc8c58a6f075a15a41f1888711c646a62d491a789122c1a8c5c2cf158219e458880cb0fce089c59b87cd0f7608ac05680af22ba2c1c56b84890aca16a446f88e710d62224312888b16420b240b29242a2ff0a0416e8af70d1b2bf4710867915de12543f1865f0ede190c2b2868d236e240a8bbd0b9235d45be3dd8233077a0fca161c0cb045602b40e583b7058646ba8b3c75311d545763e787cd02c6490c10891af0336096401050a98f861eec95f417b82ba05ec69786790ee208e43dd89d1162242a41f79081165e08b424b8a6f074a27444c183b1077e2b9c59b870b187d42a60bd826905021dc41a0c37106e60d945108b3515ae312c597417b9a5e19e415587710f760b7c4e3915d1d3e05ec1f79081139e084c24a83a507620efc4e08341032a1d542b48c3f222a236c46e887121220e34854838882f70b7c134828106e20dcc1b28fbb1d8226fc62589ce82ef05ec0f48176a2cb07bc0e1515d8ee21eec8adc3bd22590b0e3e187cd0f761f2476582c29a5f42c44e882d115811dc63b88d2f13a1453620f80d3058944d676d80630cf227e2894c3b1054d441e296852b09ce146287cc38f064d43a614582711d3542e602f8264a0f30a241388d42a0ef0edc05c43db8b7616e485c83db01f940ce10f91a6a05313e420043e9811e02d20bec03101960fa483c817ca03306ac1d14edb80c6098a6accd4304ea35625bccb79091e2dfa765c05f20ed3a8e3839033196133fe0678eda8a2f1f8410f8eca853322fc76141c980c2145c210415d8bde0a640ae81c885e30ec41df8ae720322cda0e4c7bb20522cd467f8b350c461854764415d82ba0a640e490e90c460a640e485ef02ba43a459a82f10f861f343dd91911d460dac56b89310c2a02f474d825315813a8e0e485ef053205748c890e9166a0bc42dd85b90c2a02f456091971d360ab47519255054943a61b982f195f20b6c16789d105e22b026d6c64b04210b6610f848f05b10bc6178818f0f920de417e803700fa015c02a834c85e3032c3e187cd0f760bc40c4836f00ea24c40be42f195f2288410f8067069e0e941b48ad702a205e44158b2f110645720aec2990bde07241788dad02b9434e3ef8edf844216aa0aec3e906e62cd476f8a2106d6434c63f85b90c2a3564139815d1d35434e59a90d313a12fa60068be8a1a718540378d589dbf434c59a42f185322be46d681c905320b3c56082db13a2032c2f783a50b721f3c3e682f1166a434c5108367045e31fc01e815d1a8a3b7c10850e189123f2a869c0710c2a3562178c34f06d20dd456b8a2100e2087c0a88d5902f209d4414882b10d2220c19a87ab07c505763e787c30f9a1eec0ae82f104c942c616982df137942be1698a0ca14b0b4c5578abf210f05448d945ed8b7616e42f642f1801a35120bec7cf0f9a371c843807d02fa084404a82f0a10f1f3c3e6801505e2434283cc7c30f9a1eec498805706d601f2178c2f11b8d41de19e8264a0c713e48d8505988e6018c20f4d458116072c05c42f1872646ba14cc5ef0f76351414c9081057e08c41784835801e41e2178c07f0bc20bc441a86870512356282ac40b15dd414e0b5852a95572aac57d504795da40ee16b8ab49d9749c487c83e29c8f13a49354aab85ae2b0a178cecb0d0e3b2214cce210cf20b7457785ef1a8a40a46d186110ee240ec7d9822f0f861f343dd87c90c463b24781849106b20a241388eef1f62356474d815f124e0bc40c280f315560b0c7238df5012e) (ReplayFast.packedGroup 6 0x321a8d3d30b02ba19b41d0848526122c963e1865f0f922c2c59c8b33162a1f7c11085ab11be236c46088a5234e321c8d08bcf164a2cb42048435099a151c1008518a61b05445cb530b82ba19bc6ce83a1260d4c260ae92c50a594c1e9268ac4a5d70314454c1571151483e0068015045602e27e5d20f207d350e1b08fca9153102c38688a8962714ac975852c8743350c1d0815d0cda19bc58992fb0c324bc4963c6a50bd219bc2dc8f2b232e4b1a589cd43074236740ae866d0cde16e411988311626285c5118a1f0c32123c35285e91e552c4e0ae8d9d0f760afc1d092c5069e19b45898b3100e21f6424791b302a20d9456c5303897a49aa6a1c15d0cde350c9819305a4e6284a981c15d0cde0e846a192fb0d2e12143dd87c900e24be43ec82210b56237c41586f30e960d3c1b4817902a24c0656492ff859e2aba97ec4eb054a024407c52fb95f60b3c56152f9957e0b3c57b4d4382ba36743dd91f7057e0c440ae866f074236743dd82bf0b724be450a8a23143e15941b687d904c2283c0ae866f141a094c34b8e9b0cda285c24285a311be224c4608433233a0a0450d8d430a36482a97cc15d074212146ce87bb057e0d3c962836516622b6403892f782a24bd26b4c28104d235a297ac7d9236506d63b681b50ab2159459352f195fe2c3c2438b0495ff126c57f52e789d214623d7c3ad14d90e861d087aea0bb2bbc2438aec8f5f0574336866f20ba1eba795d2e71e55486e12987552435417693992e520ba4ba61678abea5cb0b3c966d2e9156949ce1678a0ca0bb089c3e192d911be21ac16792e28f5f057433687d50742284c57b8aef06c60884038905d0c2a123c57985ab24e6494c3da88df11b62b240f787af1126244c462843105861024578926b097a133457a854f0a650e862f38d9d02ba19b433787bb057e4bc4352860b07424b943ea92cd0aca08848a588df1126126c97743a1869e1f5450b8a1f091e4b041b289ff141e086c1d052e582ba36743dd82bf25ca47da57fc48f15fd4b96337866d25c94b3655f836525994bc63dd8d9d057e05748fb866d0cde121497292f1069e1f5450f85650c2a168c46f8913145a4bce1b28a0ea5e31f549788abf06ca1854966d2cd15a94bc63ea85650b46237c44992ef80e24bb630a843282ab1f542b2822116ca1ebc0aa52e58faa2bfc55a8b05142a03141e792e4a5d713349354f2b9dde09a47954831a32e20c2974cab709122afa973c28104ea3a52972d2c107620d945318adf159615a40ca8151144d3a6e146827304fe3a6a65fc22101be1b5c3d78cbea5c72acc1b08fcb074a0ea41d68ab114b6067c1cf82e505de46dc55752e1874a42a28c6c58323194b7e4e389c50912273a96ec66d09654b6e25986a4a5b31f7c2d552d7892e128c57f52d5a27616926cec15d0cde3674969d2cf25a3270c16789bca59f0b6c1688ab2a5970bbc82652c382d60d326cec07f02ba19b4337865f25824b1495a80b725724a8c96589c700e236744ea8653258536764de80c506c6367495f52cd84a61d0a965c66f05a201ac55a849f0146185468d86971a41367610a905d13961f542b491ed091e2ef44e49273081236744df52c58c324b126cec36524d6139c6ce52c78bba17a434a91a8a58b1bcc92752c3877e42a2960c3bd23bd4afe4e782d1157d4ae64d582d114194ad64e982d115854a8e4d882d114b54a664ea82d1158943061b890c0a52f055c2874cff99fe46ba945c1511056244c0bc828d145949b60359272a49f1eec3e483730e9548c61b6874aa453424c8a5521b879a1c3491386249c0f054470352198fb215848a5521786ba087c0b787bb0f922cbc3f3848f05b2422c0a581ef02a2054c56b8b2124d6485c1b4874aa42f12f459785ab11b6231446f8913074a1f0c3dd87c9166a14b488386150e6213343d087b516522cdc3d787770a6547ee93491b310521eac14c48a9915211aa8fcc151211547be1158a54a0bb054c8d3905d02f147a659b8a6f23c715a41d68338a3b316143d051d7831e1d2a8eac3551459473e7948abf0cf2124458751a782a6469a8dfc2ef018546a68d4828d0502354a8dec201069946de0a88332a36b0b9419951a99dde09fc6e1415d8bce05728b8c7e722e2222a8bfc7df22fd469e20587050a21462e43f888aa2ff08845b151778fc616aa6d7c7e30b4505f63ee817c8593183c16441d183a227446d78af8a2df388457c82cf158145762478d28a14b1c1c1ad872e9e53128424a8f29208d05762df815ca1171f9c8d94f298cf22bfa78ec70702a240d2703c7e3094a46ca701cdd71b76116c6904e01a11614b251dc5bf147536ce57b82d7157d10562fa84149b5713e480f84e91d0e041c7f54d9f89f23f226bbc7df1a4f05e4818872a9a2305ac1a548179a2238042148e0285931f743a142c38dae1cc20bec60f1c0d05ee11285ab01cb205c072415d82ba05ec0be82c30591207e3dd83db86e60afa161c269050208cc63f806707b612143dd82bf0b7616e416180bd0cf6465c2378b07165e207c1a7836d06ee2b5c5108151146f2e5c8d988290f56122e4348334858709a4140823318fe019c1ed84850f760afc2dc82d3058619e42378abf156a465c3f1848b103f188c7978dfd08b63ca2245c34f06da0ddc85290ae858716ec2dc82c2859305f40bd815d0916)) (q (ReplayFast.packedGroup 6 0x42ba275c7c3076e490427581dc82fb07ac33e916f02fa207c858425595aa2b3c65f8ada82fb07ac98f817d15562d6c4778db30e0e1f740f5867d02061f0c3dd822104aa4ca43a78d071e524b6446f891307861cac36893228e9f07ac12a932902a21f7433e8103219e4c9437d932f074a0ee49938195208e08840a883cd0fba12842b38b631a86289c1578ab284ab08842ca870702a20f343ee81eb0f86197c79492d91d9a2d8c46f88db047621ac489910f11d20ccc971872b0e9e1d4408282d704aa1b544b78866a65b183c39748ef955e0b5c564417d83d64c6c858924d0f7642c415f834f263e07ac32f88ef266e4cb4321849d02f94cde1698aaea66b067c1db933385de0e7a998c243048e0d1a275c63909d543f687e872ca65f1f0c3dd9322a65b0b4c55a532b842a452c46f88dd105642448b2d16502e923be1698ac490c31f0c3dd8860918f231c477532995fa0b5c562532795ba0b5c558531fa16207ac3dd931ea64b2ae416b8af0a6471e7c990c62f0cad4c7e33e916f263b0d9415f531b85a62b0a858c1eb2161292e33a8a4aa62f089c3f383550b56473c46f52d194de0eb459b52cf8faa1b5c39541738ac6049c2d2913902e5499e2688ba09d870f0c3d1415782ae3b0a061c19f0185485e3dd865f201e42dc508910f1449473e489850f0da2499a76ec3190f3d3afe3e187c9099e1bb43674db189a214fa5add28916b51ff612386cd0b9919de4a685cc8ce726142e6446b92ea173217cc9770b9907ae33781030ffa1dc490b81eb15f22cbc7dd866f218e19e458886770c3e1eec32f87c9091e1f9c11382f91642102c2d588df11b62304452919d08d62b5c0f88ec30e0a4b4459a42f9844e1f9c33c866f1622123c7dd90c70f92058428f8b350c2a0d7c3da870705f22b5a2f9c1cd017107ae33992170cde040c33b861f0ffa1eec3e482dd03d62bec1ba92ce83d719e43fe82dd15de2bdc30982ab239e19bc08186770c3e4c5c20d8af31d7e07ac13e82891dba17cc6d8531985e60d220f5c7050fc61ed439781eb122e22b463653178ffa0b7457b87e30c260aac8e786730cde1dc490b822f01961f3c3e6816111724c5c7d883590e0e28b43da891103d2086c4348a61066a490c0ce8251235d4c5e90b81610cde1ff43b887c905f30be493586cd262b0d9c49352d186de4484361874a8ce719bc3fe87711f7619cc33b81030b99485e33781030cee187c3fe87711f764b445108af9242e431a982c03100f9485e337835d00e219e458887c9165e123c3f391b3029605440a98ad716420be428c86c1242d4b463fe8fb30556473c16e861300e22bdc11085ed8bda45da967c6e70e950be633986770cf21f2489a841f1b8e0d3400a82f9054d143e38681570f861f24460886b0a1d493e17989268dbb1c140a982210b5646cc46f828d0db944ee11092d92516237a867c221024e44ec87d47fda5c202f43fe4ec1890e2c1a3fec66f0ffa01c403f8ec1020619dc30f8679200a12e46e190cf0c2a1034372924ea19f19bc3fe807100fe19e480284b9020619dc30f8dc30a5a0a2c1b98d989f7709141218dc68a1f143c86784bd05ca1b3a398c5ab11be21ac489862504ea28b2396c7310f561cb2760c66f0ce619dc0818bf905be26048634bf9927a173257fc7050e5d28e61d883ee8ffb3eec510440d9d822cd216ccbf9051229da161c2cf1571040e0ae8103260a19bc97c410382064c1416c815d0cde4bec30c87bb0f921bcc1ba874a82b3147c579410382ba19b457f87df260a0b640ae866f0b721f2496792d1045e185408182cf06be089c3da87070e0a2abc55d815f06ce34448cb82630322003400a805b027a02e407c410382ba19bc982866d05b218543ef859502de1f0c3dd865f15662bbc4b5896f079e03141618afd0ca61be48548ca90f3a0e941dc821b0a922b742d58bbd032a237c46d88dd081a102c4038913114a42445e78a39038a040c042802b0ffa05641ac8a2c85874c140ae866d15de19bc55982d90fbe197c1618af12622168c46d88a52342102c989c51d15e54c462b28aec858718543ef85610b46237c449891305860a24976530f87521d5436b877aa6134b7435252cda59a123c1678aeea60b0b64970c7bb21814b7e2478acca5af0b444e252c78abe158c5314f218fbe3c82962c48f14c9367616889c887434b5c96f42d985b205746ce83a1144a19bc92693049767024415242d982ba2ecc16c866d059e2bdc577848f05b205743378bb325c2186496286530f861eec2ef879f0f3a152497d8363059e19b4963857f261d4b8616c815d258a194c5d9866d0cde1f0c3dd86a5090a4b8437b879d0a9215fc97c82cf044216945778aed26122bd2987d2fb059e4c2e57b8aef15da2bd411092d9261322ac64352e182ba4b1432986a5090a0b645d987c30f761f2429686ef0f3e1e743a58549069e0b3c963caf715e201c411085a511be20ac0bb812719510b660ae8bb3258a194c336866f15660d7455b8abf25c20b62962c15d0cde0e845d991a6964b2c2c58a84871649469e56282cf15f92ece1d0815d0cda469c5d986190d4a194c58592c5258d2ece6ce924d07420574336930917162ecc2438ba49717126c2478b8aa6134c2c1d0815d0cda2c96592852ca58b2ccc2448b14a34f05749628d9d249a469a453cc81114e) (ReplayFast.packedGroup 6 0xe941d387a10a9215fc8a588df11b620ac4358913114a11ac0a88707145a05d4199872b0ba6041417690270dbd11ae5578acd15962b4c2448c86836719ac3368669079211ac56781512206257c4ab8c07018a06ca17cc66d07921f7c11085950f861eec17c86eb0a1e0e943d085492296162446f88e710d613cc3678a5f14ba296c5328151066603141bf88268d9f0e9c56388ef15c113ce17b920285f319ac33482f9159e0544867895722050abe1e487df044216540be81eb02062b045378ad71556054437d932f074a0ee4445851715ce21fc1578195100d13ae3ef822115f22984385880911be2bb42b3914a89a305f40f581030f861eec3e491e909a213ac336874f0df6440c17986cf1b660e943d0879f09e61a541948a27a13602ec01a80fa8e9f1f7c11087c30f761f2428783a51646440c37582f30f421b3c2a484bd2296162446f84d31182093458b8ae3222e29a2287c66d06c20ce49638b0d21c22c02275c1eb22dd13463ef87c30f922acc57c8a6122061bac17986cf097a134457884eb21f60d3c46f904d1182093457944d18cda2bbc268848f261513ae53087c30f762bc409390cf0ac6054c9958af3074a134c2c487a0879b1b746a141b584aa07ac97c825502fa040c3e182210a5a06d41b0928915f22bf479493350e9d06d6296825505e205f40f58a2f079a08ac0a384eb231619b459281eb0456051c275810302fa143c32f81b50fbe16544b289690e0e0ea46d841b582fa07ac115814709d6462c33681030a1e440c0da83a9158e4bc40a88221262e4b64571894f929e237a275c19f09d5143e3ef822115f22bf44049311144d06d63e19103067206d42a49266879b28bc296825502fa07ac0818ecd0cda143c56d8afd14e62b1458a83cd02a20314823450f8fbe165432f91b50792478c52e895702a21c1c881850f05ca0bdc1998d0314bd143e4ab91030dda197c75f8b9314d21344287916714d546d63ef822114c220242b48a26945f14b412a817d03d61f0c51793352316469c0f591e90f864cd41108103236a1d3a8f4cc0512bd46d63e1933503d6040c3e4910305e61bb436784d1036a0ea41678ab0836b06d419c474f8fbe165432f896d26222b74881914b05e6236c75f874ea3172be459b8ae707520ce42b28b06964b2c9456250b186920d1c0b38262945f14b412a817d03d63b3451791a6a08f4bc40d94a2f8cda040c3e187c91e52478c4ab910305e61bb475f86cf14d212f49628a2e9e531f7c11087c30f9225b453091030ad20bcc376914b1d7e1b3c46f8af3097a23041264ecda3d22be26d9d2f11a8536c6887918a96c7067c1db8b629a0f341c06f87071592478c52e474f8e9e2bca161c2c315e1341e57891e314cd2c8e33487c305de2c765b1839d15d3069c152425585e2493412a49c7942a159c24485a911b622946438bcf143a10d42bf8db084ab09545118a1f0fbe1654081817d1442253488181eb141a1eec178823307e60afc1a7865f144a271c507870715d23ca417e8ebf1422486c50d4ae99446287c3ef85951432037c967821b1222485c4ff425585e20954574924d16712ba612a89c715b205445988595020605f459a8985220607ac56187bb05e208cc1f982bf069e197c3ec8d07163a3ca417e8ebf15d2486c5914d078fb2433c9608a7084ab0bc40be81eb0206095459789c7249a2b543368b0f0b3625f48818abf0f7608cc1f982bf069e197c59987d51a0e3ca417e8ebf15ca486c58f4d9d841203fa683c7d515aa1c1c32f8b19259e244488783b115c92ae676d926a84ab1eec178823307e60afc0be89c71572095436ec66d25e109560be82f10f760afc11983f3138e2ae43ef83a5069e493417e825522761f7c0818acf0dba3afc5684acf92ca440a12ac7df2276095255cc7df04420d3c56b924d077a2cdc53785692516289e46f914a938f1eec98e82f0937b082407e4963930e1732178c1eb05e24b4a4a7c86b236a3afa4a5d1e313a906ce3ef82210b2a4b646948ecd11b606cc403480990d625b4564910302a2473c1998af305ca3afa385caf111de2b22178c1eb256a07ac95f817d02061eec3ef880921020fbc109822d074a0bc451089ab1296253c4ff866d1e520efc50b8a11144a125c38585aa85e320243dd83ef074a420411682130fbe16540be81eb02061f2417889d1137a26c433683cf1e520efc4e389c113aa03140ca87550ad2452c51388db02a2484c4df42f18a5a20243dd83ef074a420411681f904261f7c0be810305e219b455c835b159e29744b18967159a3ca41df8497158e341c56d4acf8fbe2b3c1784d078e164b62567c7c926622b3a55cc17d0fbe1eec1f79081042608b417881f903d6040c3e492a3197e2ae4567d31922050bc61d2897f13060bc453748098f76456c29681eb159e4a8c110834f0fbe16540f581031a5e19b41b28f29157226f44df89c1138e36cc1e78151032a03144044ab9820607ac69782210fbe367494c83bf1572341a794c7bb07622d8c710c1f707e536ce94589be9b3b1f7c11085691a0f452c46f82d125162aba65fc2d112bd2d8e3e1839f048e0bdc8814acf83d64ae255cc7c30f7615242b387a10dd225cc8814aab96362b5c477c151219d219e6ce8ab88ea30584291417d83d605f4710474f8e0a443a0bec1eb216205f43dd82bf06e2))) (q (q (ReplayFast.packedGroup 6 0x7e463d41678192059c032467b8b7219ea376c1f91b391ba651a821515051b967528b788cf716ec33d46cf8ae215745cc46c38dee291a356c63708951aae06684b08be71f3c3e685a381160224108450f831e420202ec05d083d13ce04585f289d703e4065916e89a70254108446b828204f405c4435838e02e21d0c1f724190e26100834885f31f542b2914a85e70d842b3833885e307e44de42eb86c206fa15dc56325a9052e0a5834c855f159c8b542998ad248a41c441eb80fa00c407e41b58c1628b20d9d0cf03de049c888417da5b21c1417541739d3e29ba0abc1eb02fa05cc08682f90cda4b4c08186690cd610d497c92cd0cbe06cc0ab822f0cd61eec3e4815f22420d2c36188310d2e1d2a0d9c17302fa07ac17c836f021a19b432f92cd02af147c23582bb25fe0b3c11387e70e1a2adc2d5920102ad05ce0d9817303d61eec0da82bf25f106d60d981eb055e4be20d9c17305f219b40be81eb0f76197c0d981b5141a49cc50b8a130a360afc1b68a1b05e2283a0dac2f90cd619b4334817d03d6040c3dd865f0f9206d415f92cd086a1b9428d874b08d6106c34b807105320d7417982ba8533054c7da908b20a906d60be82f90cda07ac1a781b5259a146c235815300e246cc934908b0f5620a414c8aee836b0d3c0be836d05f219b40be81eb25e20e840da825302a201c451b41b580e206d21d0c66d25be2b34038851b24be47ec56841b382e605f40f587bb036649cc1ed8a12836705cc17c866b0cd207ac08187bb0f9206cc15f84d307420d5c98043a183d60be43358261020619a421a866d259a05f43dd87c90dce1d2c34b80711e360e8412982cf1591134e85887fd0a4a2ae468841b385f219b40f5834f03660abc966807107420b3c564815104a628da1d0cab323f22aba157c37302f906d655792f7260d06ce1b4817c82e707ac95f82f903d64ae4336817d03660abc0a8817310ce146c0da870d172e0d5c4148869117e0cd48ce8253156d05ce0f582af02a2088496982f90cda1eec03883a109a605cc1a790d92545134e11092d300e20e8497a8173253242dc95141b383d60be40d992d30cd605f43e4836d05e70bcc85844d19aca09fc74a42f983d60be4268916e881717fc82c42f7891e102c17b85aa89a3207c0be42f983d634ba0bec1eb02fa0be497d42bb95de123c15d42f79156468212ac019083d05f617b866d05f207ac97c92cd02fa1344269417d84aa14740be44d383d611ac335866d0cd2040c32f82bb086a4c5c97f44d182fa1f240f582f90cd64b4c2688075031e465c49a44d182fa057c0f582f904aa4b4c11781452041133e8a280fa88d72bcc1678aba85e3031424788a885871aac51642bb95662bbc57992eb15910abe55782d1137d095617c825503d64bea12ac2f903d64be40be82f705f20b0c0f58103055e09541aa81eb0f9211ac1e692fe84ab040c0f5817d05ee0be416182af04aa0bc415d810303d62d8c11383c90fbe165433687c30f76197c97f870701be469c1e186eb223a1e8497285490b46236c47482cf15621d5c55e42bb85f211ac17b4255820607ac157822705e2341c12a846b05760b3c52d8ab10ac60e9c19c446b8cd619a40f58103086b47a42e642558cd619a44b18a730ac60ce41d283a704aa2baa178c1eb02061f248f483cd22050abe33586690f9225b42e683cd15920d643e4896d0cd619a42e683cd15921c1c55983cf0cda2bbc3ef85950f861eec32f843516c62b741788afd07861bac88e87a115ea15241578aec85e31b5c17844358f9225b433586690b9a0f345648707156619b457780c5079e1f7c2ca865f14c2086c2b190fb1a0e237c46d8afd239e23a415d8af315ba05843ab8af509a61464204848f17790f361b3924e8667089424b85aa858707ac16142f9a5c205f217bc17d03d61eec860916e85e31f545598add15920f3c3aa87071a590bb696b8ab485770ee412a42af8b3632043ab88c684ab19a43e182f7163906fe093821f075a15bc4878883110e20ac4199164836b272c1688aba836719ac33481eb02062fe465f910282fb05f40f581030f861eec32f825503662884506894d1446287c509866d2206089c50b82af037e27fc0da87df0b2a0f3c512848f0b56236c45291a10812102c50d84cf175e49ac50e8a0f0ea6282a0dfc66d142e284c11387df129a440c3e181bf138e28920dfca13044e1f7c4a691030f9215a48f1914b069e0d5446f86ed141e230417993191d7e06fa157c66d142e287c5098227144628343e18a19055e0aec5128a150abe12242d388db114a2f3c6438435231a287215dca13044e1f7c2b085a711ba23ec9878b6314210abe50c866d142e031450f87df129a440c50987c913fe43ec2b188df11820abc51286eb05760ce41a78355141e0bcc98c904d037f2e4c0a58a1b097a06fa15dc6eb13fe1f0c3dd83a5074e1e8450884f30b110abe3ef90fb11ba23ec46d88590ac6284c3e1865f0f92478c987834f06aa284417b8a0f068e0d24128820105760a541d141b384aa07ac0d992fa836b1614374883a836709540f592f9036a1f0c3dd81b3078614b437d91d8836708840da825505e205f40f5810309a22d6c27582af0cda0be40d982ed14ba2994531815109124c5c96c894f14d10bb635686fb09ba19b43ef82210eda07ac3e187bb079a) (ReplayFast.packedGroup 6 0x3346b948cf915e233a586c3b724811c2e6bb8b0d050a09e4747441b88361c2c70dc6030fa137f608582cb0cf21c2a6f2d0710042448c02b82ca979f09a413e8f1e859b090c16643e584460f92567cfdb1fee14c47f9485b8fba2b3a15cc667179e216c15c485d8b360f3c333885d057136ce0af8190825340e409442558b8a09526d8c5c300b935de7ac8d771d5136be02c807a9b4f3fa41f34d1180821002520c3bd06e2290255cc7c30f6e1a8a482c227157122b630c8617211d216e456885a82631f9448283e0825704c4001812a943706e40de8e56904f286c4134b838fc61f645c14c7f82b624825bac22f027a2cac0ee49238bb6248a575c69515d52d761ad91b6879b1c641e64b598eba463258ec71f1a212b4e3038eda91db137447644a9895247c20a6c151029921ce569887316e92b4e1a8835f16b921ce1ac8b5882bb31fc0ae87c30f7621cc2fb8ad30f3a13e48f04ad38df22c7253dcad322ed21ce63f815d0f861eec439807514f52c3678a826b1d6929ee92390290f3921ce4398a7b18fe1f0c3dd8a53161a14b26cec93506960bc601882f095d31a4c5744d7784de3c3a6b5c0f30d4921ce0ae8c7f10e6359601b90289ab3212c44144cf9e56133a683c013003201f265fc05913f1321e01a8a968593094c1644b43859e2d0a63fc15d17f3179c9114b9782f245841ef44ed80ae13b259fc55b0ace2eda004c1b9025e0024053431f863e3d8a54bc5e90175133e7578f7b04de3c4a18fceab04de3c420aeca97099e05745a68a7b167e0c7c37b8b97203e44325cbca7b09f214b254bc15d0cde2a5c1b38601099e2cfc6ac8b4d0d992a5e267815d152e2d3634b80fa967f1a5407d4a9782ba133c64386950dee21cc6ac86cd0cde19ac3e49135152e441a571c2ff06991a3e3f1868f1b5d2aae65f8bf9050e09b479646018c020982451cae3059e0b745a647fd8fc62aaa366cb97167d1a46274840482bb42fc57587fd0d9a29ec2fb861f02ba1f0c3dd86f10f3e0ee41d2860b0f3a218463d84cf18fe08bc34846cd8ffa188c0ab88a2863f1f0c3dd87a30f3a1bec18f86cc8ffb133c6b28aeb1a0e0dcc0ab8c870e9221cc1a787fc9acb493464381570c46341c5758873069e133c3fec76d090a15243fe86131d6a384c25885d908ce11bc80d8f729a0f055c68387491ac9341e6438aeb099e188c0ab8d8b1f1a10a46838f6a9ad30c0c1a64d67845e03e406592fc9acb2bac6b1cd4d08c935663e187bb06223b7215dc21b024e0aea6a6cd8b050e3ada5c9cb931e5e3c0c1368dd697272e4c6ad826f1ad52e4e1438b92945f28bc57b4d2d80e205e2683c4730681340e5188af8997f359c6ab826f1ba1321e26780fa990337d41368dfc98f708cc1df90dc809f013c8644c4b9a1e09bc6904c079bea09ec6f24bf99dfa09ec74c4bbd9dea39142718f00972f3a6c6b48d5896cf2d9c1bc4b939d3a09ec7814b7f86be0d645644b798506357a5b4c32b16cf0cdc1944b638bb63e42276c60104c5044e2768112967f2d846c48b3f1a8d2d865b090ed1d1d2d86143826d1e29228e53b88a316bf36241428d4696b700449534b3f850e09bc6af4b258d5e1b7a591cb231b4e35341378d6296472c8c76b827b1d252c8e13682871e492c763788620962f3c3c6bd826d1d512c566af8d4704d635ea529c6fb14a5133e26787c30f76400c8d88b0d89f21e72267caeb0d2a194c2674aeb8bce4c82574c5f70bba187a571cb7f05a62cfa529c6f10a5928ce296852302c21462504c7c30f761e7c85486eb22051ff657c8929165d1ea6338907d0ff91b36296822f0ea10476366811c8efb401c7608b108d23152432f869121ea29b43be86e921ea29b457281950f9203ec376809b0f5228cc8ff82e521221f941a4888114a60f7a374ca090dd121ce3e187bb10e52b4e3f187f88d23152437486908efb12143be8b2e8d232bdc57c87e32296238447f84a50d211ea650490f514da2b940ca87a88efb1f943be9180905f15445c647518ea206423d4d1ff038a1ea43f2882f203a2d9a568c52d0e9f4b9c29546e98e9e1ba2396c7e10e5a0f9a518ca3114dd2b3e3078690959b176c0dc8922957b1c1c1984abb8bba195a529cb5f06a6294a55cd18320e52ade3f1916295571a3c2d24a83844e29f63f39184945f28bc5364a7b8f761f2451bc6f10e9528c61d38ae6945f0e9c5724a1da2162ba486f4a098e9e087c10c8a089437286c1d483ad14f5286e5b483a7155121de17d8328871b30fc43b838c941722244454a01890a1a92392c7df0e4a28c24f1c9b313c50abe11282ae93b71b5c2b08b64855f028c157472da5621cb206dce1b01b636624e3c14703c926f653e8877136b1f5482d49b3936626d41d589da93670ea41d689b292c715c44f5494f844a4b62072c0e50b5105f63ef817c823b047426d48c78e0e231a487c13d21c50e261778389073d1f3e38383550f9d1056027841491df00c403c48bf844a22fa463c7e11f5922fe3ef84a70f6922a620c806482f71f7c03684a7195a07c40bd42f3875a0bca433d08103f20d2a345c68b189510c62b48fca827704ec218483b844235da419c7e107c5209e5418b6107562e0240fc55116dd044e089814890131bec3d047fd819a11f23e7c7e120291d5e06480648e9f089c10d822114011c2e2ff841a8def)) (q (ReplayFast.packedGroup 6 0x16fc32d4b3d96862cf41698b72968740ec5a1499b93360c8a30ec5c50b7e187264fc5b90841319e2e085bb0c3530960ad8b2b04210b3612282cc983f17848a94911a2061a8a055c02b036e02aa3dac21f044626ba245c367233107a63ef861506b2094c51687b5122207a42454bfd86a2094c7874a1b9436377c0dd8e0897b32a245c88569171d013e11d804e80d301a485f8c6680d32f645fe928500d12f6613f8c9e80d301a41408c9e97af128482a4bbf820e138c35784c89763179c9434bad8fe61a8a5b2cad301ae018a466c56904362d920d4c555123d06960d481a480f3233427f807896d7144c5b54bab84660fb221dc43b090107b630a81ec950316445b54a4383561da41cf49a386ee08c41f8499b8b7e172c37e48cd85d201e23d6c5bd07fd1c5e2c987d111321c5c22285cc834b0694010476186b63a8a28cd22301f510ee104851881bb080c2a3407980f248bc21d85970b2a1eb406e8bb70a3a146c52681ed179103763d6843b0b36165406e8bab0a3a146c52181ed17610376242807901ba1eb42ca88cd113203343b08947093e266a466c0dd0f5a1f0c46684cd09f214fa466c66d0b2a2efc24e8b8e8f5b16642ca848501ba166c5d687ad113203344fb849f17291eb62cc85950b362eb43368bc5093a2e523b0c47b1132144c20b82030a8e164e3b087650b990ff6336889881bb0ff421d807921da2a0421d83fd19ee01e406e859508be164c67584e9206a2e3a2c9c59b0b2a2a0421d83fd19ee117c5c48597173211144cd8bd90f5a01e406e8593214e42c21fec7ad00f2165424288cd250a45041fe83ff0a3a28fc03680fb13d523363d680791346117422f914111992f462ed84df0eee2c92466c593184a2f442018633001e004c46649a38f5a2a0403c859317ae45042018c1f001e004c2308cfb0c66233605288cd08991eb682590e10b2e16542cc8bc3088a268c5ca8a81087601e424287ad093e27dc87185cd0bf633dc22f90eda28a3082871c5c320f61ad41d050e18b3216542cd8bac83db01c40f650c9819a120281ac4e518921ece020840483db0d8c0f647ad8b3616642ca8b95175a127424f8bc5186e27da0f9c097089907b63d981ed03e61eb481a50b1919a34020a4c013003e0522841c5f90e2e1732825c07907fd32f62cb8595164d02ce01e808f016515d645781b9113a234c2ba4bff850e3192540c0790c91233e2cd8597010e18b422148cd8cae196c33687eb0eba1f4423cc717099510ee03c842b07fb100c8a2922307fe2f6c0218bf080f303742dc85e10bce01e4680842508563304601803700b21ad4905851d00f901e603c85e10b7a0ff46758007214e40a467b43fd89d21004905801117fe13642138513197901e62e78425085601e423c85b9150213741fe84e91996114c21d9029113a420c67448b18876233425640798d0a10ac21285b900f2233c54083fd17e222c42748cb89163137402c86b509d2307423090291162412c841c8d309592fc62748bf695031004905800d17e22a045fb504b8a2633a2467c5cf08f3001c825840080f310ac21285cf2362412c2dd91b109d21374841803d205216e45fb8ce91972117402c86b508f2072425688cf00f1412e26e86af181222cc483904aa153140462250a788ba291264ecc4719dd017623c805c98a321248a448af8b36165c45744ad8b2e16542564c098b2e166435784c294ab30248214a4f81e22952522c5970b321abc26f8a45149e130a5ead29f029129162cb85950ee6137c2b948b589c6413c26244ad8ee615ca03ccbd50b7e165c2ca8031011e008425680790a3a062c5228bb6895b166c2ca80d9095a1a2464e40dd81ba22d42f38d0908c21174614906319f922d606e83ff228a13e4614845f19f910ee2cd85970c5210ea457c0850879037680f8c51214e302c21584271a0a33142f085fb0806003401e84211852144c06e8cf3115e4a4426248af8bc2166c2ca88b5115e12b433e861b0a364542853d01f18a200dc7b58d09080616e42f08d05084a1a1466280590d6a144c67990a70ffe22c2853c4c509ba1002458c59b0b2a22c494e84aca11706e42ba44c58b2e166408384c4a0b710f4466c88d1199101e2808406a0b31fb41f74511a2ee480428850558fc616a2823c7750bae191a15cc0c5057140e61139170a04f00d402b807aa0431b8c3778a4aa03b0f5438a87d0809b0264026501582c224848984fe9895e032c816806380c63fa2803c3c30f49400630c86170b991c4e389874a8207040c8094267a002099a7f4c607083d3f2e85390509e5b19bc8168f2d058d3ed62e085bb0c4136b66d6902c9f5b0054067826520591b267c58f7108b63842362c6c90d8a1f427c8c3952469343e1348d0e9ed7179c2014f2f89de464a796c0cf054d3ca686b85fb00ba018c8164f258bfa099235fc6bf0d7a1f4278ac7ef20c93b76382932c8e1f1c4438785cc9d3f0f9c0f8888310563a7a76dc7f106e6436276bc7ef224e1c3c371874a9d9b12ec90a4aa184462a8240dc22301821f94330849910353b061ba86229d7f0dbc8cc4aa1954203a2752c7f1057d3a7e10e92369d3b1fb41b98a369aef1f8c6bb4e958fd21e726bbc225095616aa6b9c36120e51ae611584af019a03f46b984af019a30dc33688990fd61a9c3548c550bf61ae46164d73895e) (q (ReplayFast.packedGroup 6 0x143a216c6c509b509c62fd911284ab12bc35241eb80b24982087c6030e3e1ad205dc05924c2263455f898d03d60954066810f00ea08bc56984fb00ce10247cf83d10176257c25286e514b630941de80ad16e902ee569810f1f3e26340f58075137a185421680bb0b7249341b886b5169e2eac13886d70a3a2d224c6c10f15a63e7c16981eb021e01d44de8ad30c2a10b405d85b906e21ad458e8ad706b2094c78f47bf86d644020f4c70703d107ae08781eb166a07ac98d46e584361f8c307813a821f1b94087442d831e2f3a087cb47021e08bc4de8ad30d4a1aa48e087bf04aa033463680fd011e31548a18c7f1322263424d84ce84ab016420f85b904ae1474884410f87b2043c12a8b3d137a07ac0338409168e1aa42428b41044e1f9c16786fd16890956974842d021e089c3f382549b3b0ea481f4255968e26f4354848500ce102412a442d87b2019c20488a30fce10b237ec6150275043e1ec8ad3021e3e7a216c3d91146126c11382558b56237c449842c82c3033425780fc821f26f408786e50d49043e0f589bd021e1fac11780590d3a03f406684d7083d043e3f587bf00ea08bc27d80eb1ad6043c0568b431849043e6b5914301d61fac3df8075045e13ec02c8d9d18da095412b841f02c222e42dc85c30b4600840878119031e147437e83269b3b01d48b64c7f80ea31fa4dec1eb15a6016431185fb1b6a3ed45a386b50c42033463684af0b7e404c3e987b90f7e1fac3f989bd260a405483e49bd819a03f4109822b045e469c7d38d9d0be20d3c17282ef1f4a2bec5308af7137a2b727d3d1a7122a3e9457d8a13156640d45644fa5859e3af652d91e3157d2d061678b40997f2ad41698b068e2f15a410d911483d71c5c0f580f7065e45ba5e7cbcf21d23af238bc1eb0dcb12bc8a3922283d713ec02c81eb0fde2d1c35490130d4e17ec6da86b5019a31b428f8633260a495468380fd03fa1c5c22641eb80b21b94066916f021a08cc0f546e580b22b4c6da82570a3e01f401a90e10dca133a5a3c66d197d1b96451848f0dca12941678b468c5f18bc31887d09f3f3e7c8b74fa382a20d6c9344fa1823200827c9cf9307e53e7e3b88f9d82ae363a736c66f1cd93e6e86385cd0c6a4092356c62f0c6a45ea088d2210d5a04427cbcf9107d61f427cac1a10ed5044608882c68ddf1b0426d46e38dc61bbc2e64f31a442044218ec7ed1f8909c6188831d1e6209c47de40918c6a02427c9c1fb05953d0e1de90ca9d9314342634ebd979e3a4413a8ec89cdf1a940ab865b1cdb1fac3544e6b95da0b6c4e24bcf85022f3a734cbdd0171399e3dc87c90d51024650382a301220b2a6c7c0cb05951936326840098db033433684af113122ae0608c6d115635da645c4a522ee237c44984a524c531f60af90b891db055c35147ad80de01c44d545f18e3e4b0a283c211069203dc0c4807e847b1864387409f84ca435402d9024800f118c04f8007047a3442003c463000e027c73791631cd908f683485070bc23ea204fc00708b6118c04f8d8f203e13e4736409f8852001c230845b08c6027c11e800b1f422f4c735423d9cce2f4c7cb409f9f362f4c734400ba57a11b4201800d001e322c20f400788c6116c23080070016003c04f840309f21eb47d0409f800e13e40038463013e13fc7d5409f88c6002c22d8f9b01323d0c1fb8007013e3e4c2f785e11d7a3ea447285f1108208f43578c7c813f118c00384dd009242fc75e809f18f9002e00384e91f3a002c003846311d9002e7ca800b009242fc00384dd08c613fc27c8fab013e3af2005c00708c6002c27c8f968017002c2dd8403001a118c22d80070b82107c23684f91f353e76003846108c613e47d04f99917a131a7cac00b0b76001c23184f91f27488c6ca400b800e13e4231800b000e31f62748fa48017001c26e84bd020e31f427f90bf001531f627c800691db13e47d247ad9f364af47cb409f820e0fec015823911ca338404f88408017116c2318f9b1d7a3eac7d2844d0d5e23942978c7c800f001c0088400800f1eb48a9806724ea0484230845b08c6190404d88ed1f2a458c7c983ff05d210040058f9f000e3e627cac8ed0f5a454c090845b08c6026c03392750c8245847c9860b07fe0ba4200800b1f4923b63d6915300ce49d4090845b08c6190404d8f931f2a3e948b0860b11d93e568a9812108c2116c320809b22c63e741ff85eb000e3e8c2718f9e800f4af420080071f4e10a47ca4f9d80ce49d47cc88ed87fe0ba447684009f2713642898f9322c2364c7ce91638bc219228b0d1511f513e4e2148f971b263e4a8a9c45b08c6363a6c9c53709b5363e1ff920b080216ec6ca8d8f001e001c5f58d929d7f1c5475f513582a249fc5ae41c5832a0eac0e244198cda106424049a38fe2268a893c35323e5143e118850ea223167c8f24f478d8e0bea1c8c39105f53cd679a8f4706fa3d5287dc22b03c1303608384110b5e303287ac2a917ca09cc62b50ed8fb6065c2ae91fe8e5f09dc13d872ea1c71fcc1f742af89460aba870c233065d42c63f982bea14f180486a86a889a70a8404884d2a0ab0b6c1af9072a0970d9458e4d7b84d609b46bd4b7996f23c3a81dc7d5206b094c9374ea389ae1882149c611052538260bb821f2411377e3e484ed06952ff6319844c96e70b3c5fe4b438b92) (ReplayFast.packedGroup 6 0x1aee35d927d19d906c6166893904a6090c1208e93048e0914785839b033e0e743a681ab06f612641668c0512da25ec4ab83510aba08648768727036200b42ed8fcb24ad12661238245093247dc4c887bf130e1f5c4cd839d0e9a1bd24cdc9910932261c3eb87bf23ee25a43aa86f5859a094c33183cf0486052437a861d130a2534308870724e2322491347bf8f7e24e64af89648f7f259416689910cc60f3c12382430be21efc4c3894d12d225e43eb87550b3224e44c2870511d6244c308836315fd24e612382431271264624c91f71301257e1238243048a0e741cd87c123790fc60fc83f092730db41a347bf848e090c3df449992be004c00c807b0b7e171449c89a30c4212624afc97d130e1f641668cab059a24f405f8225094e46b24aac7d90b55252600c82410486004c8958eab1e2201dc40dc26d1af90b364af8243048a371c16641499db6052237ac24704820dc46178ab713350526123824106e6268c19083230dea052225bd101068e255224cc24104861b32166c49912be0b3440d84b6928f091c1228f4b06fa3ce240dc243048a410224cc95f04860914820849889570f0c217449992be0b347dd84ab103612644a484971341206e2df85c50482090c30f84ce8957257c7dd82cd0482090c1228013133e269c4a382df0932093c7578f13099e019c89b826f0c3a043440d89908933257c16684991cbe251a24cc95f059a12ac24c899e9d2f04f41904e5f892a2512710c3a912d136d630988009897255c1d389688a5317c4294493980de01c449c48b99172312c6864daf87520f92166c0d70cf20b323a9c55d0ea5356637d83c1185e05221d1c2470482051419341ab83560e8a53ac7e1154126d63f382db1541217e10d89b4873f1f043dc83b110be0e7a516c7df14591cae3838151105621ac489817516ba1cac0908a749987033493d4c818d2a1a7435f4c7f91ca00bc09447278fb61c9c1f047678fde1d24354427b84f63a5a2fac7630ece4002027c5f5009d286e50d8e5e98db086c10c821713c10e8e12382450ed20e8a4a0c219042e250262ac21b0ace128c05180e4981b06dc6064c2582d61c7c8834c0786f20c448fb48018fca2002437c86f0c4924163f38904897f1c3425f4a378fd228da5d5c7f107de0c141cb4b759af62de21e4c3c9032e4ada5b5c71506952d9638383550e5526f63aa8227137922fe38388be897f12fc94b4b4f82ba1a8a45fc61506b222fa5a4c3bf0f41199e89c85a685f3088417c42f78cce0bda5a2c48f22bd2d061af91e2967b0edc90f4b3b85de0c9255bc14506e20c824edcb3b07c91dee13682691af11d4e3a987db0ef5249e10387d0868f1c541a342998fb20a62453c7c10f3d1c2e5e7870a8cc3153445344fb8df61e921d9c3b309f512a616f80c10cc212a245dc33f04c922e660382871901217e0fb83f0909b0efc82c43c1845a0f0486e47fd8cc22ada3d3c1fb22b11e3e3f683b51c42437a301c20103f20782287c66d08f5141e06b87a689f74024896442f845204f40f043e386da0fba1cbc36d0e2a0d240fc83f485c716e42e18617122104e60cd813903c1095e3828361049a22ec3954255845a0ef40f042138942190c3fe4189a0224882087d0f9065502ee05d878f168e095c1eb84fb00ce10240c4860300c6404408783970fa21f4c3f787f304aa1a7c90a92cb0176095c0c486030f1e2d1c0318927109a0f5c27d9011021e0e5c3e887ef0812019c3e987f30502095434f91050b9e2d940b587eb0a1e48544ed8c2300b241c428388b900fa008c0b0821304fa19f4155909f073e0e94828884310be0b8c1f18883112610ba4edc27d00fe26344ea89c3139e478c4d8498d8452490a12ac50f04aa1a944e984851386276c4e7484d8f1e2d1c3018b6500c62cf405d83d709f6404408783970fa21a7c44c87ef242a3ed430587f30fd61f4c12b850720e22634493825100b2019c204884d1172058411582131682287c5988a6d15ee2ccc1b1868d1ab20a425a0cb412296237c4258291069e4b2a5a0c54916d61132426c06700fe0dac287884d13aa273c2b28e6a8a1f0b6c57d850f15ed2136305806713a6270c4e7835f223e21341484397a022043c5a385070c7a0e5a59ec78f0c06018c0c4805904aa27e601b807a8c07062405d878f2442446c6da92da872f2d1c283825720e20f5c27d83968a0f41045b29024872f2d94303901102d626341538cc3072e0e64283418981761e3c5a384fb0312170430186071e5a014426b438f94c20b6c4d841898176095c3c78b4720e20f5c27d80591a92488406b9157202218d4087816b131a0a9c4fc838f07260d24108818924c1249e9109011021e455c06b825720e201649828031124d27e605d8d4922ae18d49109011021e095c06b878f168e41c44c682a713f218d496582a693f33524910909f168e41c402c818f23224c147f48c2319860e7a4edc2270df90dae11887f306d642024dec3a913b5095e085922104ad263602c800f24aa249e45c8dae8f1f07ac02c80bb0f1e488412180d702164044087915711720d9c9658ecc8f1f02ec02c841f00c627e42e0878f058e033c065877106e244a45b648b987ae08bc03a88b9031e02547d089268f1f48844fc82ca8dcb1e3c3c187d08d8b08cc1fa450f844a129c37e40bb817601fc69792d30fe6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x15444b682d522e5257611b895c835725a40d5897a92bb00141d88968846f18744a9893d12ba25f411b8957126e474a4aec97d12ba172c0024953800a0ef44a9897d12bb00141d28a8312d9254e166895d12a624f24aec3bd0009254e16a896c92a301844fa49498fda1bec5a44947a3ea077a49dc3b123ed24e604c863f05490eee0cf83bb21f524a611490f103b9249e06a8020885f0f0c0d08583085d246e0578d4e9233492c07c48eb815a02bc0ad48e9876e2cea23fcad308fe018a21ac6330bce17ec201800d001e107c210844d08ee420c2c990450fa2186c3f48bb0807300e421a43558eba1e7a0a4c7e102920d543838918886b022c21a48d98f921eec3a542138aca084a39dc5fd0486177c39d87330d7e232e31e85cc913317f430f45ff8bfe386a43fc7df044201c437e45ad8ee616b2432c24104861b34385818f0482090c68386cc8cef0c5400245cb877e261a2e2c5cb0b7e17242e2896510ca19da1a3c24704860da41a34865848e090c1b3910090b3087c5cb4279855231a413c8c5a90a71f0c3544205840a249a3ebc5bf0b8a1882159c21b05650a6610d8298847f1f7c11f47bf8fb636ba3a9c3ad0ea51ed63ed8d9c8f630eb487647a984d235ea3bdc7dd1db91cae0338b5487c71fc41f1472794ae43d220cc0d508310e4608c83908d7300b446c467389fe0ba2330c2270f6918b63f38b828c3b32ac1664535980a0b3228bc08d1f2113de03c8c3c896f01e45fa448980f2337a218c07919b90f8603c8ca6870f01e4647438380f231821c0c07918310dfe03c8ce286a701e4663433180f2336a191c07919cd0b5e03c8cb6856f0aac1669122801300ac00442b586ae4a2a072c22501c90ace3ec8430847f0d6c89d414d847e0532158c7a9219106ce3ef81b2855b15b459f41f59d362d820d8c35b1961052e1a9851682931f848ea40e796ea3a3c75482771a8d007e1de896c800b007c0738149000a0b340a586b912fa25cc49e82250946477c4b682d514f9052e00281490b9200742258b5901ce0b34121824512e625d44bd84371e8a3c8c1568f5c803f052c0a4898103ea039c0d8896d12fa27ec44388e3044e00142df85c90cae25cc5eb855f0a9a25dc4bd917d029200142e5801f185a160c0d084d90f4a13dc87d41b18c5a052a073c973029200140d8897d01ce128424489810d7225d20fac149000a0b3416b90b712d906c61238245000a442c4b482cd0562039c0a4824105660ad41be81f501e642dc4b682d7036235bc1368ea083eb00142e485bf056219f432b8149002607d215ac5c90b7e0ac433e8657000a052400982b503eb07d42c28404856b0acc1588247048a0014885896901ce0524166824101e642dc4b682d71d4e1dec0d842b3848e0914002910b12d20ac40a482cd216e251c16b896c8563039c0a48247048a001488582cd003a17244b489810d7225f44ba844b12e62d64330897a83eb079428587a48327033444c40e7927a07d433982cd05a2039c0c982b11311064e1598247048617c41b380e703ea263c2cc8193059a24f405f8673079e0064009895300ee087403581532376091c122838106fe35c2159c1f501ce064c49e82cd05a219cc12382451e69064e0a4824704820d3c0c98e9712a5064e1a7824704860d5c1b18989068e264a073c2470486039c1a7835d06be12dc1a78149048e09040c9832081cf19cc49e82cd05a202fc0a58241048625f48398883110e21fc435881910b20acc15a892901ce26d42a4809b00ce0adc3668149201a001412382430d3647ac1a68964856f24f416682d1128e19ca15ac4a712790ace16880bf04a60adc48d837d0f620cc2158c253036107d600290b70291052e0a580190482090c009870b25421b320a5c247000a090430e86f10e920c8a0a4c535048e0914002910b059a090c393896912ae25f40ca821b02920f84788838705660ac40fa8965029625b43f690b5129107d612982cc829316544ab821b048e0914002910b12d2065416683cf0482312c1be838312da30bc0a4894d130a1f7c0fa834f06ca2594383872b226a0ad447541f5800a091c12083231ab20c820a5c595059a0f3c12382430fce27ec443887f03ea052c4744727859a0014393893d216a3012393c2d1059914d600282cd003a004c29a90b5127a02c46558957048a37fc37ac0a312e514d61238245000a442c166896d180a14d2339c247048a001488589688c5b42d4002453598963cda24cc7db07ca310c49d43e1859a091c12182451e823d241568f18873b01e46574005893200144b641b1848e090c1228f0906fa3c32002c2cd059e001424c85cb048e09042df85c904861714122898712d20e743ed8f11192e3aac79b8253056609ac4b283e10be2221c43f89790362443c10f87050cee3afc339439d9c4225b20d8c2cd079e091c12182451e223cdc7a4825305660ac41c28965221e07d40a5c6ff0295064e1ae8351027a2542002c499059a091c12281ab073a0e6c4af874d0326067c0d88995131626944ae82cf06a2001431685350ab62672316c8cb111241cc4d440058362257c4c5837b059a094c24c8995059e091c1208243048a2dcc7888e8f1e123c34861862d010e4aec429884f1c9a2194420831b000a3c5a0d8c247048a0e6c0cf81b112ad001600288d8836312640d883ad12d9) (ReplayFast.packedGroup 6 0x22344598664841f0df435d412d8ac2152c5964101855a2c1409682e70b3a0ab4080838902a61104125837b0a921f1410787bd03fe252437d87a1074a0e7c3f3835d206634a40338485092e0f0407f89e8878304b41bd87c508821ef42a4824b0df61e841d2859d055a25241cf82e702020e241ae8d29092e12143f381532066019c10781ff0aa203fc4db439f903e29fa1c4c797140504b608082ad0f7a1674096834f07120e7c86c835d0aa50e26080854903fe081c1e0412d820215240ff8207025a0e241e0c48707910e26156854903fe081c2ce85a1093215740a38edb03c2154c1d283c11a5109560a38254825b21d4080c2ad0a92081c2ce838907e20e242a481ff040e04fc0f08101025a12ac1d282ad0b3a154c2608d288abb2d5c5d4455396de153c5bb44c1855a16742d0905d07832e2c2a7915d170d04b63de8a40820304042a4820b03fe081c1a7812d078242c424c813f230e064424ac031016a111e00a807a825b0ab42a482070b3a04b41f8c4ab07e104b61a78101055a152410581ff040e04fc8c38191025a14841a787cd04161ef43e588730d52404c882834a87130e24156824b0a422a4c24a844706be29fa24ac389055a152412584410f8a12544a48a7e892b110412585490f8a1ef424a83a5101112568ae837a82030ab40808b04888f1104223824a820304041c4c2ad0b3a4222080c101071212540a38499855a16741f88b99174a15545c744958712040409e81010712121e2a487c50f7a0f0c0a387a10de243aa1f8c3f10ac2152c5cf43f19722153c5c6439f920228f21c4c2ad14c50406156854903fe081c08081df14c6152410381ff0202077c1cf859d055a0dec1c483f10b4206e42588c1a88830ab42ce8441174a2e642ae8a8e8883114454a854f15190fc62a4820703fe04040ef837b055a16742d08441073f0ab45824101855a2c1426a810107e20e7c156859d0b420dec220c38909810fc63e287bd0a923b0a080c4d5073e0404627439f855a2c142a484d5073e11042ce82ad07e111462a88569173d11063e287bd08821e721cfc4d50b3a168484c85490f8a1ef41cf848708a2335a243c4d5073e121c156859d12b5121e2a487c50f7a33c4228c1010df61e72223c7c50a922522080c2ad0b3a04041f8cb030a9e2c2a1cfc4d5055a16741f8839f0f3633c415685490f8a1ef43ce8cf50ee613945c843f18b3a168484c82ad199a1384580439f8a6213845c64389892a2a442a88b9a84970ab42ce824b0712158c4174389951a152c544437b855a16742d08b871712154454342ad86f620e41cf82ad0b4212c422c845109aa306a1bdc83906f621441c4439f855a168425883891992135422f8c16870b179c32b42ad8f9a1ef415686a3055a1f343de839f0d510ab61c285a10b3a0ab4223914106f6305c34d845f19910e162d0859d055a111c2288459070a0fc434d914106f50fc63e687bd07e10e1622c84510f9a1ef435185a109aa0e1460d43c987860782156c7cd0f7a0f24156845108b20fc61ef8c1a855b0ab431983c91992117c60b87cd0f7a0f7e8a086a8879f003495443c9855a0e7e2d08385907e12ca156c7bd055a0e141bd43898712117422b8cc88713335c2288ce4870b16ec2e485c7228224421bdc37b184e116466b437b88c6115c60b42ad8b7616742d090490891092e2ce824b15322a3c2a98aa28497167412582ad171d0b9e5158a2884f310041ff800d20ad08de52c827883571f6465641978e1a4a5a074c3a90671038e1b2839f07120d243db83f081630dcc63d40a19062483c13140798aca40e203bc6f30dce1732025c21f0fc23c7200fc34f2162245200ec4e922a1006600c82cd127a0b4405f801d046e119c00283a5048e091449b898712d206ac1db83b10b2e255c4a6896d0f6215740cb87db09320f24051809d0142276c4438881112e23ec8c4914f0ea6247427186af1e6605340254019859a24f4168801d000a0904121837b003e06bc1e2801900ce01ac24385c506e2094c5ba8e8e80330b3449e82d1003e004c0d78005003a0dec1e28019048601e41298d5f00ee0dc40868f0f06b2261203cc2cd127a0b4400f8013035e001400e837b078a006412082430b8a25940b7836500ee2c5200fc079003e255a03cc93d00f20b34168806700d602c412985c481630014123824104863c347478b790cee0c4c05885c480f3001400e837b07b20f14166893d05a2091c00c82410486004c03c8f0d1d1e357c03b816f027a17147268b7305ce19dc63f8f1680f30b3449e82d100320904009825300f2351c071807680f30b34129893d04460b4400283a5048e0064122801304d60f7c44380e300ee35bc6bc838500f1038e0b785c481633c5c72682e718fd007600e80050786255a00ec005077e250449e876d0b96206400e81af002602c430e82cd0482090c05f86f501c501e616680bf10320f3c123824304a609b42e2896501d217c403c922b12f1038e6f380e31bf5172e30e8887127a00141d285cb18a60f7c1a885c4929b088c10b89588b9700142e5896c803f007c0024945848e090c4b291011299250e0a88858890f01ac4a642d58976120211bc23705aa124c24f899685ab251411b8487128508de11b893d12fa089416687e320fe45da11bc93d046e254c4ae897d12ae06ac00283a5059a)) (q (ReplayFast.packedGroup 6 0x36941438fc0960306940f94aff8652491417d4a9d953a3e22571c2ef26292ade1058a76953b361c2148f688e371c6c3044a938a8a151c27384d89523063c3854a8d8e1e1d4a544c5dd1d452a1e5718c0694fb114c7124a59984a14aa520c7991481295e2228830839b0734803498b878a0bf44c54a41a4aa058c1a64a2b80b24c12151c63d0545013e1fb804e945318f415c4a03a0e64ac451649fb86d20d1c03b44378e6a1fbc12292790ea6168431e8a48820310dc08040778fde0b8c5ce86a30e9619a403b49f58bd6100a4f4c01504bd276e38f816b06960bfc2f848378b724a0a35bc2610d6e097a150c2a3106e0a824dac30506220d22390c5f90e41068e04a82a7054a068c3378de4935b3eb415149a98fd61e7a133c3a104a20aa41158d7504cd269e7b18f5b085235f24d2c6510ca6423c4b649a38f0a18c432d49a18fd60574354499f8bb22d8a003ce05000e3d4a416c151105a49c24cec5dd0cb50b2e104864b0595266e3f88311214242041d88bab001e07ec88c91ae932f0a9c79685fd1f59265625d917893271f7c87f8a788793185c3a983c9078908362ee8fb50c42083432d499196a644c2133c5fd04cd263e17783c48ec7023483b925085cf0f4c15c82e70ec524c607580f100622cac0568930931b02b484b498b8ed240624c4c7eb0d45261e2ae80b8830f06340c381de930b0594295497b8fd62d3a429c7b710a519563f8865492f3017c12f497792e615740d649758456077a3c9c4e924e91e1e3c3879292e703d40768210826b07ec09a902292db1c6415c496986d201dc3a5496587ae0b1c812805b12a5257e02d826490eb005443a4881815e22021a6c34b05fa0d324aec71506d228da4adc7e90aa5256638f852a92a71104132485f90be0ad446f4951a40209324a6c33f05711d8e3b185cc90eb003443a44cba222132a2dbc5e70b6d250611089ac927b14943f487128f271e4c15c49378bfe107a38cc71d0e321732498c15b042124ae31d82b8912b0244163476b8c6a1732345c68b22fd1b2e3c2879105710c9639c8747057101a6850803f0bc6001488291190bfa24ac03487ef0e2a154c44a83250ea618f42c986cb0ed524ae8828369223124762f486ad0cb524563378a97001e321c8a185e90d5a196c8bd858b21be281a44ac005211e2252487c5cb0cb5240611481dc910b221409748eda11a196a46cc70f0e9523362e585c50cb520d62c58d4e8c0b22543e08a368b3b1d7c44a40a5812e0292255c66f04a20aa400286511cda1fac41a832509561734302825b00a2167245dc6051175232e3f588ec912f094415484ab0686172c2e648958de21fa43cf488184ca47d40b1821090eb005c6f248739f6a0a9a428cd5b1de210ac7814847840607ec0f0483f8f821edc3a5483983aa073410848358bca196c3e6c6530fd618343bf87cc905f179c32d48238e1e0f2240fd0d703b2067c925481d804e140a40cc5b90b8239ba408cecb04c61264925480d846603f2404c835031705fc0c582108fa301dc46c40b58aba02d23e6c4410b991f2e8fa82108f8b1f146fb85d11be91f162ea85d91c651d167c58f751c2a1d147c247bd8f7a211a106c785098107f60fe820d01f91ef60158823102234f23d8c1ad04211cfe39f862106f217e46b4479d9d8a3d5c1348f1a8f371fcc86047979d7e18842fc848a8ecb0e64153475b8b2615123a9c3d30bea0ae23a2c107037200ac125881d025d081e0428206834f069c833473b8a321a948a0928501f5146626a85e70a311cce25291c28e1b129c48246f583f646aa373c6ff0f72225481542b78fbe089403786fc8283482c6e84135826a050415b4445845e032c10840dd888a1d9406e84828dcb0d9c48740e385de0ec407146c78a3a309235fc29d034e472c81246bb8bce3e6a317c2490c5e09fc1408dd880bf017c02d82108cef00ac0dc90428ccb1f7c85290311f45168e33787f307a208cc8fb90b10196446c2d182110b123b2c5d685b90b8211043c2865a8b4745d485891f70cde1fcc1e88393012a168c50382a722661cdc7da46558e2a48c2327c75507562332317ceb91f1e0a1c6c644498896112431d85428c3b0f441cb85530956232a034c0690e7517fe03485fe886b01a421a460d80d232022e5c0690c5d10b6034842c8b9301a44c645c580d21b922d1c0691f2d1686034864e8b3f01a430644d380d2134a2cec0691e8d16260348dac8abb01a42d1455780d21afa20dc0690835099e03482668aa701a480e44c180d22f82028c06900a112ae03486c6893301a4921411780d2045a243c06921a1113e034875a888301a4872442380d224c21f8c0690e890f2603490a2878301a4399438980d24112173c06920d90ae603487d0842301a4108420b869e2a7416c8b5e83b301a44a8841e8203094c15c40698aae076408080690f7a167c3e584f90a4614948f091d6840f4524016880c83ff170c2de861e83b3040403484f90b3e14940ec834f020201a4105859d121e16220ecc1d9020201a40ff82e70846113c32a41ff8712040403484f90242040403481ff040e16742c38589078607720ecc1ff0416076409081910b3e0f0429241d9986631cc080806903b224ac60a43c1820213e40344389820224ac034437b89f21932173c10100d213e42cf87490a450ab600682628497) (ReplayFast.packedGroup 6 0x47d2080c00713f6001c38a87ef07aa172c26b8b4312d1001e00381010fae3ed40aa852b0a5a45042f08c1f0dee420c3a74155a50a001a025c42315b1007e5988a1f15aa2ccc81d8abe800f0404025800702ae007c3f991f7057e168c5d68311077e0f6c5fc86cc803f284c5648afb15ee2cec30a8664800f040400f804b07921fcc8fb82bf0466168c1d28311077e058449d83bd05fa0f6c36681f51456121407980c507e2108c5078ad9159629744b38adb158e4bd43ef815517f2001c2b2932b024a0e3414b86d30299108e0f48a2325ee2ce21f8cac50fb22f921edc60104c2135c5d643c986f22bec30a8f58818b2cc456a8b33161e2afc57287070faa0314129875510b904063f783db02010bce29c858682030404242804b14262b2457b835702a22cec98691b310521eac434833504a2094c88d8ab282031fbc51581010e920afa080ca2b151a446c0258a1315662b241ab825316761d249428d6081fb05a44c6404b97aa03f408082f3090a12bc1f8860b0d363ed402582cf079245d488d8997220a1d7c2ef89a9074a34a4512404b97aa24142478ad500962cc21f8c10105e612141ec837901fa1fac5ea83f1059e232c1e491752236108c53b8a97001e16c454b80110ca6446c48a830b0955108e92a84230ebe281a1f8c9051eb20f7630a8b3085e70f64080837901fa1fac5ea82f30c160f741678103220a446c5618aaf141a012e038804a87bb03f41ec810106f21fac5ea8f57231e4bc2179c7eb1cda429c171410181fa2f541ec82f3090a0f74080869707e20b3c29a83c9115a0f5c2d043f1992a24142d0897d11590f763a4810181fa0f640ae82f3090a25ec329865102020b3c29a870f00a20f248ba8a07001e3daa1e4cbd517ca1f9c55f410181fa194432986f102ba0bcc25784850fd62f541ec848f120a087c4be8ad50e1e0544038805110b205e41d28a2f105220ac88e8869110604041f3911b0f56467a179ca8d05e618645138bd50e921e7488d83c9059e2afc24d83dc87932a341798bd501fa1d2439a86190c2e3254396844f1a0e057441142f3934203f65ea83d901fa0f245c386bb090a12bc37483f1086e16ac69488df17062ec415a8acb14ba0bcc56d472d81f6427458b46bb87b20f241bc80fd17aa0fc439b86bb22361cb47929155249603ea396d11b0e5a1a9235dc2cf07b21aea39bc3f101fa0f6437483c9170e0de45ea8f5707ce2874384472d923a29dc40c90e68d77469c5618b4114b50fc61e480fd0f5e28921e4c0fd17aa0f643f783c9090a12bc21b81570fb6446c1f886bb0c32323479243ad875a34a235dd11b0d46135c48e90e714ed0fc68ba83d70a6a055c3f786bb0e6e1d4c39683f08d77032c0ab86a309ae13f435d47db859e2f541ec91a70fb62f9221bcbd5091e2e5c482807112850f26546911b01fa2f541ec8437151a222c1718bd50e7a1cd430c8a270f3a03f458b8d0707920e945b7851b16aa0caa1e4cc950c321fbc1ec8f550dba0f22546c7ef0486429c8ba866f1e2a1ab489f9013151a265a445c749145510de1678ebd234d0f7655a8b7315950b8e1ee86a481fb0b8c5c383d906f2222c1d2822b17aa03f42428b8d02ae0b3c5f291750196446c5f0852d04ce44147f480cb173a10dc699909b14ed10de11580f310ea436c92d81e50402441a133c5b90b763eb485c8499054d03f6115816105c62e1c5ea92f1171a0b3c5f280cb223635d45f080fd04ce35aa1eec70b0bd2289a171c7ef11160e940028bd517ae12145c6815707ba0b3c5f291750196446c5f082e32266439c21b8d3297c3135c5f04be5957e2abc5068071210d2f8611591750196446c7d690b90932281a5c6cbd5171a241410f8ad5166601c40a891a497af08ac5ea816114561864513874904ce4bc43ce4267a2aa099a515c5190d4905860b08c371456330a445c88b17ab0d741a88a0e944b287c5988ad502960944129911b157d222e5ea888b1a520ce450ec8831056126c50e8a2497ab287c56a8b3302a21f6c0389032943b4c34565472d8c7a265a10cc3a504321cb41e9835f21e60bbc50e472d844e1c242a4872c843328bc5368b3100a208641af87e10c2a1bfc6d34bb194e20eb459c4b9f874e4ab25cdc75f13511cb61d287a30f4a1d7c368872d21e52e5e3d78b8306ba24125c8c9051661123e50f8a17091e24125b7cb8306ba1ebc0388b6e971b287c512870897171f0c3d14a25944a159450a4b898e2218125bfc90516fd1ebe3d78b3296ff287c5bf8b32970f1f843ed8b3896df41cc441882b0e121f9c7048b6f24d12dfe1d687db075229b47048b7f15c92e0e51283ad13fd2dfe090924496f3179c32d84030eba003c5fe4b6f82a606ec5344b63807a13ca5b0c50109fe2da2541c18f03d509de5828a8315d909b61e9814884d70aa4136827704d62f921e9cb7f15f60d4456c41a787a6069a136c2a917de09b462d4b5f8a561c7c5684b598e3218225abcb5715f60d745114b5786be0d8c5094b5580662f52388ced70e2228da3e8c6690cd61f425a7c2a908812d262f88ad324d5052659f8af7157e2b5459882530c2a052259fc90515922bec0f48ab282032c1455f8ad5161e04045934b3b80e2284a4a1c94315a915562aa8b26965b1edc3e186a092ef03d45ad8976962b208c88941a780fa069c0c54b039daa))) (q (q (ReplayFast.packedGroup 6 0xbc606431fa6624a0218bc00514110c2e16d8904837f06fc2b58aa885ff03140df8a9885c7272416d8af0859f2ec457d42b3864e0e44195426d801e111a0d6d305253e06b4243426b8d2e1a7c102426797022dc42b58b7a84332ddc2b48a7e826700140998900841b151c2a284ef0b21082e9578646840f366413f8ec4839b0a047db4119823208420dfc56d0ae22f020b3cba5151e06fc5c7413788b6081a062ca9b0189045e08b842c818b2f642b085631529025613f8efc811b15942b38a8480ef03dc077821080bf132c15c403f84a20aa402b83a100bd00e61d582b2800f001c1178095018a023401f826b00ee17f40e68db3018e00e42c540c798fa08bc02f844504c501de04a808d000e031401f826b216201dc1178cc302de02841e9832d128a057c1a58db3163a1ee43e0841b02ce148c09b80c70aba466a050c2ad1d52352c1398e90811b031403b8095000e08bc05082510bfa192c15481cd067e44149528fb52226177c106869f0d2e0ae41059175019616246b3808d0ec9082e12882a90bfa08bc8ca80c900be466c408924b04163e52106c251055208bc1d08a56839b031403b8095000e08bc79290d5001a00540649175233602e413391048143001c1b380a082ab1fac3d141499d56206c78840a1a2360d3c062860b00ee001c11780951986055484e90a1062e0c4407d8b4d0b161e6c17f800f1236121434f869b1f6a0a94185839b063e0b3c0a4821901410556003879b018a1cec34b869f090a01dc7da87d7039a0254393911b069e182c003822f19860c2c18f82cf041a0b8c0768349069a08043ab815504da2cfc10c81f4869b1c9c2cf4349a54a17ec86b881f0c42076400b85df007221da171c07722361cec2428007045e02541a7830b018a182c18f82cf039a162c171431f957e2b0c4638aae85c70834171915122c613ea185cac915662bec0f48af685c70d3c106915124b609b459f81f4841b0d3c1d28148839b0254062869b01f61a4c03b86990e4e1bb4003822f0aba0e840e641f58f5e2bda0e6d113098217e47da85dd041a11ac4ce88cd0efe43ec1948b5b2249031604a8007045e03140fa8ab7039a0b8c5ce815f1b660c2c1a442e3812a001c11782e722ea19bc065919b21362f7401d82e285cf098441b825e83eb001c1b380c5000e08bc04a81f522ea19bc065919b17ba00f48a282e384ce02e20fac0c504a20aa4003822f012a09844bc85b9228a162a062c09505e1028659f80c480ef01dc30b81f5012a001c63e80a118e6443203bc1f50486025400380a1156e01dc0e6d143039907d600382e303e900fe84e90a10dee00fa171c52122a10ab65ba87a904fe09f46b041f5800e1fbc04a86cd04820dd43e880950d9a001c18f86a3039b1bdc54b803f807e443204ad2850129068e45685a081430dd40034095814207348ee8243000e01d403981a302be07d48ba80cb088a025449081a7165606b45038119173a0d220fac1cd0d06465a0d1c1cd000e05fc8ee800700ea01cc132825f0b8245d40d18444839b4a1405080bba17e1c2a050c18f000f02ec0ae82ad014202ec00383d5039a0b8c07a81f50d363ed488285fd0bbe082c131917514922564028420b801a017c2798d450f4907d615682e301da03d40e6824303ea02ec3f5800707aa1a8c32991430ca2269438c820b14ee110412e8051067a1d740aa897685c702840fa80070dee0b9c0fa86f7055a12bc0e680630486028405d87eb000e1a8c32986510e322b420e6c2ad014207d405d87eb000e0f54171831f0d3614ac38f816b057201444b9875d12ee294c0e6431f8d46450c36642e3800e02840fa86f705ce07d405d87eb0142001c35186cd0ca619441208719150e0d2a156c0bb02ba02ec3f581f507be03ea0fac0bb02ba02ec94287eb17f21a8a05dc0bb03ea1a5434b82ad05e2102c17142f1a17e1b320fac2ad0dda028400382e703e90ab6050800701761f245a382ac82c31b0419440bb8176450405d80a102c2001c37b82e7983e2d7a14bc0ad015e00820b0d2850177058414b84af00c602ec171c0a1173a001c156c52b0a5a05ac3a740bb852e12bc0b080a10176001c26b82ad041629dc19e82e2855b24741568a9685c7018c5af4297817607d635284d501f5058605080bb000e1b344ed852a82034c4457e40bba4ca028408080f301ee1214033800702c247dc5ab82970e3a18240fa840901760c7c5bf8a1315ee21fc57d42978202058494f9255014203bc07980f7095e001c1ea8d490a5614b45898a590be205ac4e382ef0f6107d66839255006a058c543893482c302840038161173a414c1a641618142001c643870b0a560bf42f841018d4a135c3528853000e49540808161232e1e648ba86ad00620a9c611933282c31a9464382e3099e4bc45418c368203001c7338865006e2902050c0a102ba001c38a83d50142113c08086170c320d1c41140a18202185c30c80070e2a1fbc05086970aa6058412182e703ea45d431e9049054d07d608081610c3232348ca416182c2001c08086190e2a1d241a591450ded0586942810081431fbc003810102c2185c83281f501f60284080800703ea1bb43a48b6a83eb001c08081610fde1a9c832871524aa341c276874906960bc48d141618c321c543f783d5121d0406003895d0201055607c8211015e) (ReplayFast.packedGroup 6 0x6fc0884675954e2ab42b38bcc8c730f543d14347868e1e72220c6510f3109ce2208272882f19d420b431d876a0c72160c63905811dae122876a8f5f0064003898080d331dc03447ab845622023d4cae916291cfe2ef873e8c3b1fc430e47a38fd626923cec71512d11e6612187cc8edf091c44b4765800a2e223abc74f037a06ec6f041ad835a2cba3a9cab3120a2afa3a7ce711f5e06e470c47458ab629b239dca13120a287a39bc11b15fd1b3e95580b717460bea2cfcf3112710b061608bb283e707cc2cf8bfc84e71b3c13943a793c626cc4ee83a713751cd668d80431b7d1cb6008804110ed0cee1ea833b0b951c764918f788dcb1b9427284df1cf51c6e02b89f88c03404428386008dfb34ac73084291cb11ba63728fdd09c639f2372ce811fc213847f246e18baa104220ec18f003d0fae1f587f4873f34a41cf416982d214aa162d1570589034e6fe80d301ae1072162c2c500c616e48a64273974a156c5e5426984e609a46a9462f81da49722c8c62f1e0a38f46ae4219851a0a046ab404da2ae01342834133933204cc2c8408d811a08621a0d15706810b168ab8063081636c416246db840607ec0ee46c9a3521b067578f7b050e360a35fceb31f120a1c6c3460195a6097c300805b09051aee12989d68d5b034449346a7890203445fe4417882e1c6a294c52906f11a5e0d0854085ff0bfc5ec41f38c6607ca341c367003d19ee76a8e3b037237aa0b0c11d02c2136a338cd0d051e37d2025c04b0b21192e00387eb0b8d191e4e780a314d918f69108f2883b311d40ec46378bc60c9a18bc7eb062e1a9a304c49b093e273a2f8c1570d4d171e98486a28b632bf44828b32892f29b44d8849714c905a60b480d5115116be93c8a291491168e4e18905139d024e049844c8b3f024c1084589842e26ba2b8c5d920be41422b6c27d0512354a20dc66f08351416006842089e717843d944ed8c262cd2243cd1300863612235c007096511568ac919488a7345470f82871bd110968e883de855b2c241b18a1481cf3abc6c182831ead028607380a1055a41e206dc0e101b63d5a1f9c3b121c5027e2fe809e864b0ec405e925083f3045417d41d78dc216bc36d41cf8bd614120d6c90515f1059e89287a08223059c51f4055840207e2025c1d7039e084200fc07f000e012c02a801e8097007c025930500b201fc0798c9b193210949428ca080ab0f44088804a803f42fc025928500621e64385801f009601fc0789305090e491c02c80f300aa03ac01887992496418c26a8007039612640d091450f4a33fc15890bb0cf60c92088c1112609007e00f804b00fe03c4982848716c6015402c92550a5a13a456887b90f820fcc8ad83b1180214fc0d6401f80fe001c02580f1260a121c02a805901d603cc018879924aa044427980b91a8a12640d08cff0562135480187a516ae2d7c9788b3f003d11460038f9d22dd108e0e981cb04210b3616682d313010fc61b1835715b104668578a20822b045408c432f97d6171c6c941eb83d61132159c7e90e9507ae31b892a83d3055c8bd916e839b0a2c13e8eee81ef431c6ef40bb839a3b1203ec7f10e2a114203bcc671575019e1ea87150b95012e235806703d600dc03f804b248e482c2808d0724aa4a7c85f922300fa1e645a985bb0b7a01540f4848501ee0fc491080bb22de11341e8924d065e01dc58982b3069e108a1f8c1e908d612c20f4c03700fa341c03f929f009611ac2768111a2de055c43a40bb82ae120a025c07f17f200dc0f580bb0096491c905902909d214046839255253e42fc911807d0f3213742b68b530b7616f402a844d08961f1c088846f00ee14f41928b6b056504466118454809701fc5fc803703d602ec0338453090a4984911920b24aa42fc3cc80550b7616f42f584dd203e40a4274856d022211343e3807716be2b4480582b30dfe43dc1a7801f07e2012c30a81e91e4229722b6c6c90ada118c22b8e0a8adb1d14731445380fe2fe401b81eb0176308c229920b1a0e495494f9223205213a45a985bb0892113422ad2390901114e2b6845308aa3852229c46108a6382a2b6ce0d1eda116c7be445588aa3dd229cc3d512d914de2a989648593290c0264189831245e205dc2c9017607ac01b807d00fe01547528537057d02ee01b8799059202ec03e805516d611ac03385470a7115ae8ab90cd0a0d02ee164846b006e1e6431180ba8a8f2f54564835714251516195898f064d0b261648369069e11ac0338539942a2c1c5658e0716090b2603f82c903d600dc03e805516be0de411983f30a6f1ee456844ed96a62032164c4ed08d614dc1b28acb1612285455a82c9160d14de01b807d00aa07ac5af8378809f1ac408280830c56013a276c07f017a0de401b84ec89f702f424744eda53e49541e48de50f922902267c9c505be2c1a265c5dd0c3e170455d4423803e0fc421182d315ad12be52584808957184c537448f8ede2c1a235c00700fd11461b6886683f307e40ee444787923e6a222c63316f10ade25382b68883159c22844378fc22d92216c3651755095e3f08256883741c4912440b879224ca1efc21b20d5037633880dc819f033c35f43db82be1b921e4cfbb0031006e29b84ef0b76113400d85bd09b50e6e3298651000e00642e6439184a22d3a1a6c7df0df90d0600383408693)) (q (ReplayFast.packedGroup 6 0x89417b83c58a3e29a203fca6d078a29b4003866d079e05bc4d88a65018208940ab865f00da41d440a865d114a238423485a514c602dc259845900fe346a1e7c0070cda125a1e2ca6f0fc6055c32f846f1dbe184c3fc421394e6084c531439f94da0e6e1cd8a6282e70e6c321867d02e61db433e865924650e6e25084a3072729bc00389b086771f7c3ec8b388653007c07d40ff807e007c07f43278442199c0ba43258bf612ba18cc03f003d0c463dd8b8a85eb001c96e407b803e00fc03d42a18dae43f490c426188d612c20aec25f02ba0aa41288bf905e105760ae825f8d36132a12cc011002e01ea0aed19102b9059e0b38328836306c4123d22d16b9057612383cf02ba179418c84bb09661a74306874104b21bec220839b082e148a12cc65b0b9622ec366424782ba1d042f2831b062a006412c8a530df61e543c4877f06e2148c12386950ca2017a12cc15d0976183434e85e50632135c32d84b30ed6172c8ab80f90d99091e0f28771143612ac6c4806f1361057625d82f1203e006434a869d0bce3dac85f800d1176172c15c882f134629443af875902ba1cb2106cf511af20a1c753404d809a27a422642079b92010c68f415d86521a5434e8b6906761f34417410180da1cea07cc33f04c103d66f38d13050e384a030c0f5020220d40808061217e03e208ac25919fd018607a80ad01da02bc0808005045600fc003837922b602f43db87bb022a2c341d9849905ea24e40b280610c5d045607a803f06f2040405e80ad01da02bc002822b022a0b9c12380af000a0c9c87d41158652045417d85c304c21b32080c0f504560ef418883c3007e0de40ae84eb074a12141a780071a66032c080415d81da081c2114137a17e0ca207ad0bf01ea02f41b282330192097c36640f581ea00fc1bc80f996d21b32064c0c9123103d609b83b901ea0a8409b83b901ea433401f83bf06f2057418883a5090a0d3c6c7833f0f0e13442c59169000e036406380f90be612941cf40f5826e0efc0ae831122f603d437b803f06f20c443668ad3067e2b4207ac03f06f200f407a8987040f0cf43664137840e04dc11980bd064a0ec437b84d2826f001c1f58311007e03641bc83c507260e5428b853d127213b410681bf0b1a3acc7c58f71026e384229ec0070962488433c894c8a2f055c4a68f9e840f0c441038365017a1adc366420783d2262c10381bf0d7d13b601e876289a300f473444a5894a11642318fd8894b389422b8e3288df129453741ad993e100a0b6c1ad02d909de37286e8835b126c24e8b2e82db2c142528b0680c301840b64131801a3daa080c75304ee06b433185b10c860404347813115ed0406098810115ed0f565c88afa87471f0c28b917a87334b4457c432782d247d2134c0070ef9091e01f8985107105a601f800702d212c2120cb5115f908de01f852c845f00fc0038a21165e2cd46a18af8840b1eec3e1879e83fb2bc43848b18823f09a426840b98bfe108204bc46f012e047c102403f817200fc90541e9800e07a20d3c0070c4502e605c803f236105fe0bf85630ac229ca0c8c205073216ba0c3d2c9207905fe599856f14d9047e29e844c81df2c7475f8522818f185427640b9845e01ce00380b901f500fe117803f018e01cc120817f023e23ac077417f80e601d62f7922280e7031c03980ad015e04fc01f822f228245142df8a3b046e24c2039c22f007e031c077807500e604fc27f84f90746251a077c13f023e13e45c240c7a17e14040c3817f018e03ac03a8073007e13fc11783a3064e069c911898716b616f41ea82fa818f061c942803f244642fc2dc80ef184607f4063870a81df061c07792230b7e16e485f8007250a01d4039803f0a3a069c35a84b10ad6098c3854187830e08bc01f811f000e148431186ed180213e410084e90a82135400391450b72072431786c302ae06fc54e4187845e00fc37b811f8a02064201fc18f007e04fc1178187023e091c47584f9228a16f40cd82031515066e2e482fd03c2066c1b382fa823f00fc0c3813f09fe06042749145217e16fc3a28329015e072c08f89908e8b00fc0c390bf030204fc27f80ed06521c9c2114187807e13e42c581868ba7174478185d71e0917462ea85d30ba23c1a355c99f1d6e174475a45f3964e1d14582420f8c56083a07cce2f1dfa3fd409b8fd681731aac07c403f800e3b041b3818f0302147411790bf01721b341179085007e097a05cd0bf017203e436680c90196097a275c00709d502e6600803d000e451407685b9017212c492585f3247d15f60dc857c8f8f0ed48e646618cc21f1a3edc6610fb608744f046ad8412047c3564589842a162235dc6bb13b11f6e33087c714691f5e4ef870913d5040669481008fa32cbc59a8a2124b22b5a0eac0b703aa02d23e6c6530ca22d6431c47c7844a25023d1c7a314291e764df89d30f3a26aa3d8c5871332200c2898a928f472c24565917f16091e768bf89ce8f3345644af82c684f709ec6aa41838306007a33ac9c1139e270c4ea89bd13a515b65628a5b156200e455f45659c5e347c1438df2840f262c2c640e781ce07362b68206817715640e680ba8ab33dec75782851ead0bfe5538675175109ce2b4856713e1099e4dc89b70aca26ea0dfc273154a2a3c554855915450446383822701bd031617f80c504ce) (ReplayFast.packedGroup 6 0x12ae25584afa17e3b9a255d1b1007a400c7ed902909d23f5c7e987730952156c49144a9a09e2efa207c40f08c229f2207c40f1c51032e06588308527087c14944a5806e476a251c6610fb5127610d8588885b001c216449784861eaa249c22b13190916122861c89230d6c416447d8d52057435140ef868603ba237c56b04c111ae69080f504fe37d2234c4df1a7111065de84411c96138477d444189be1394721442d8bce14ea211c7570e9e38740db8e72854718d412285dd0d26471c3d481850bfa1d7c44a82a280ef1d2403b441b8bce4aca194c03f06510f9e014802f1a6d040608085a2874f0e9c253882687b34884303917884b309646a08e65217e09fc72543ab8bfa0eaa12cc2591c964a1474683d900ae09bc72742599cca4a1474682590846007a12cce65000e409c01a801f04b2106c1f34423807e0a2c3b883711ce9105e01a8157003e0f9c43a807a87d300c41f4440f88b63f3a0cbc1e5032d0ede10181fb03bd0b062dc8262825b04b42aa8b328197032c07f419f827a067a0f0c0d322f1077623d82c108f9067e0cf8229076e078483181dc87e700fc0f143eb8c660e1207cc7c10f720e4407c43e7807e4b4c3cd8d2e87cb1f841af82db1b4d0e26353840e847b18c447641858d32177400380190712130411e862082271a0c87340338066061408943e380ae0f6601b807a878b00c403d43ab8e92444a0ecc1b900f9074e0e981d908450e7e22892d28737017c05c438f8fda1fac3b8437786ca0fb455b90810f7226d21b5c37307e50d563aa83ab0e2d0c4e3f586a0840b08144c4430ba1fa434a17bc7b9114d005e00c8011002e4aac4a342e18bc2441216ac3ff080216e4282424f8bc2226207ec00501fa40320f1c01f156d06ae3f99132832f286c03e417383be0c4c0f1411f823e093a06bc4d7122102c6128922080fb29b41cf807f14de01f44ff80b10f362982058c0d714ba01f44ff803f136208940588a7312aa239c44488c907b201f44ff803f071d035e03e89ff007e26c411280b114e62554473888901ae065c5388715071e05ca0cbc0d714c201f44ff803f136208940588a7312aa239c444905481af01f44ff807f06d629ba058c07f14de01f44ff80b101ae0dac53040d7816201f44ff803f1362470c18588db06be23140d58a70816301f44ff803f136229746178a6106a20c2a03fc07f14e201f44ff803f136208948bb88df112601bc976407f80fa27fc01f89b1044a45dc473888911b6231446f88c105ee29740588a6105c2148403f8a730f7e297c1e28a67032e12fc25e8a8114d501fe03e89ff007e26c4112917711ce22243f180b114c20b841f283a511b6231447082f714ba19f42908a6711fe237c460807f0fd21bc428f8a691ff612fc2048a6b06aa19048e487fd14b6299406b82d4816301f44ff8c2f00fa27fc01f80b114e50bde03e89ff0e2a06ac086807d13fe00fc4d88a6105c205ca0d5c07d13fe01fc4ad85210ebe1d745338a5f14d6152c48f83c482e7298403e89ff007e26c453987bf15c6297a058c17314c501f617b8a6d016229cc3ec816f000e26c41cf839b14e20ddc0358edf0356421c46d838f14ba21c41b6807c83571f640d581f124790dde53680b114e61f641cf839b14e20d3c76f88db10e2001c4d8816f06ee0d5c5308a5d00fb038c52f807f0fde154c4ab801f07c610b403e8397074a2adc2fe82e50c32164c8378a6a87370e7c00389b114da02c4539839b14d2054c1e7c06b06c64bd21cdc39f000e26c453680b114e61f6411085ab11b62314035836324da4bd452e81ef0e4602c45398a6d02de0adc204926b097a38045358aa5229d02c6536839b00e202c453890d30727237c44992ec816302c41c9851b14d10e4e4ab82f714da0e6c00389b106ee298405883930442084c41588df0b4a15241b98ca9129222b43b2439385ee01fc4ab835714ba2574456895a85ef01c4536839b044229bc30985ec820b1ac40828884816329b405889b1073e0bdc530837786ba0c2a17bc0b1073e29b4533822100fe255c17b8a7107260f3c52e837726190f3e3f68553115a25721c9c9b100d629b41108a6f0fc635dc645907f0952102452d899514c90dde41588df0b4a157c53142f7816226c453687ed07b249b452e8ca906ca0fba058c16f0a5a29b41cd80b114da001c53787e31dbe239c444822114c20a4e16e835d07cd084e0a98d2c82ff087403687e106c23a7c550407f94da05fc537866d14ca001c4d8807f14e2055c3ef806f124905fe0bf807f14e2055c32f885b1206238c10989b11aee29b2109c07f14e2183c0bf81570cbe00fc4ff821314c2087c1b08800842705fc0ab807f14e2197c42d88fd1226183c3ee803f13fe429452e884b00e20d8c149877b04a2412c534407f80fe05fe0bf8a650cda29bc24e8a6282ff124c248839280ff29b44ab807f13fe0bdc2a4821314de0ddc0bf852114cd0dde33586690f861eec3718e950ca61a4c1ba88d8842701fc4ff803f136208940ab87bb0cbe1f244ab8377042629ec305874b0a3e408453488ab14c90dde03f89ff007e26c411281570cbe0d3c1bb8db514c1084e03f89ff0cbe00fc4d8822502ae084a17bc07f13fe00fc4d881570cbe0bdc53786130ff50bde03f89ff05ee1f9c0868a6085ef01fc4ff803f136219b4532866f14b6)))) (q (q (q (ReplayFast.packedGroup 6 0x193417491512416005c2de84db08820f14096840f850e3faa161cabd0faa0b0a05ac0310169066e0cd8136825300bc0949050829f00fc00c847500b2053a0bcc13f1a2101fe036821d11be2384415865d02f207c403f412b844604aa11bc237000e2c6c3f2803f14320a4c44388e30e662c621fac36f1a6508de11b83f521c22bc211bc723046d0fd65be80bd16950f2677a81b91c850f1685e825908d234ea137cc6d00f908360dc81050419091e123926883f309bc0fc43c184de47ba1d3c26f1011074e13781d2873709bc1cd418584de061207ec26f01f902e613780b880c309bc03041d584de07520f9c26f03e5012e137804a874709bc41c41eb84de07aa1b7c26f0925045e137811686d709bc365405f84de017a1b0c26f0f0d0d5e1378986861f09bc24b430984de25ca0c5c26f03150c1e137893685db09bc4bc42c784de10d215cc26f0b890ace1378a4e855b09bc2ae429184de155a136c26f0981084613783c0838b09bc15c41b384de0842099c26f0fd61d7426040d78ad2086c61f9093038901fe10e91b880d304341378715079a3afc890836f007e0064148807f0fde04cc06b9027061a1bd43a586192002428488185cb001a01a422a40d79d7e04cc1488b690de61bc403f87ef079a00fc00c873d01ae0a44890807f1d7e04cc5b4873d0fde00fc00c83cd0de6440c3b7891082671c541b7807f0fde1484890830f09e61d2a03fc2911d7e0dbc01f807f00ae04cc2fe8c3b036647f419541b38de6187a099c71506de28dc75f807f00ae0ab401f82910a4247f41e2826d0266065a03fc2ad007e3afc148871515c60dbc1ed851f021606cc51b807f134d06ce1278ebe80ff0e9c0fa8d03036601fa156c03f0ee10a461379121060e1c540af89b506120f341b7803f00320a441ed854505660ab42279000855b0dbc75f912106121c540af89b5060e0a441ed8545049e0aca148cebf007e1c6a120c2db05ba27540038b36845b087c89341b3973e09020d5c26f0b41024616387eb00a2024489941a396ba10dc17286d1026d06261b08832829f09bc11487ca805b00b417684fb099d048e1c686d301c31c0c42b40c98c46063a016c2ed03121fcc0d1908103f640b40d585fd0c1609448718007045a02dc1d2879b003e19f4064872312e227141568a15160a01f406d806b01c21f7c66990d30616494c94681b30246368468a88df029e212c016829083570bb40c487f3034642040fd902d04a24564871879b003e19bc0648723079244cc3548ab70c6a12142f483bf09ae1e8c11e8538834706243f982ed0cde001c23e860b03121e6c00380c9138a2854582806b0cca0d945654189800e39aa064c1a31cd603245858b09021a068c0d582ed06d619bc30c86170312091450a87ad160a2b2c1ab92f6848b19bc1fa82450f4d062624289e522ae09140c4436b899e068e58481ab03460d563a48ea48347001c247408d811a2dc2064c1a3000e03220d1cb0903560bb4267826f079219bc0d141ab96120e8c0d5800709f60bb20d5c2ed02ae39ac58584cf03564704320848506aa4b0403e4355960a0d541b58ade87470bb41e481570192001c3f586a30ca2194c7358b090e1e3a72064c1571612133c13787e905da00fc6c7801f160e0b7457690b70466079c85a86c501920e8c4a942ed997e001c17643af8c822802178c78b1b0e1e346be850b1a5606ec37d807d0bd63ffc0f2429b85e2007c14d8a9080f700dc03d429b80ea0bc205ac26f0169063e178801f031e2f3c20b82f080030df42ec87790c560ebc43c887b109e211414d800120a107768bc893903b90f5e1eb8e77081e4a14698440fa17e38ec13f8e5687f327c42538ba487cb2e6c43943d79cae42fc1408e3a805b00b44728ce10ae2210404e85b50fed04ae30a83e4801306e44128813001201ac09543d18bb217547c642f585ea12ea154c7b30b7a311a137c3d707a242fc1548c5704de3284942872687a30aa412883d1073d02ae22d80aa85930b24866403b807649da055c629010a42ac8f380aa830f041c0c343e78d6244f21f1c2230e0e0f920dbc1bb036e38c2197c1b700f9082e2eb820b0dbd01ee02c807a804f0f9c72080271aa50116022832f244634aa197c045065e398485f8e39212a0a0c88287491ca901162f785e11c720114730432f808a42fc71c42a5a0fa482c27480f301662e8455c84ba808b0a1c1378d2b07c6393200dc08708c2118c022832f054a0fe40058fe31fbe006c1ff43f99f92083c7e3432f88c2118c022864d054b0a940058d9e854b13e47f14087810e42fc6fa420f803613bc202800f00220cba0d6c5d9041d021e04382a48007000c82840878492021c905846a810f13fc71a88e5010e13a47164087908a2424357892f09f238ba022c4ab08b606b42078045095e18a404382a5a03e378a043c4f90c92482c0e790290c9a09842dd85bd1c6a003c0088e2d08ce136c26c88e50a5e144c4208507111a110c04382a5102d06b68318045895e176411c84ab08b6115c31483f91c5e00f48d8901f09ba13a427f8dab1d0e3fac7fb802f11ca12a43578841087220f445987f7098e01142868413035a3f22257c4ab08ae12bc85f8efc823b16142c1811c895f12ac22d9063202e1922255c4af095638942318fd709f2482c6dd827f1ee512ae255901f1cf1) (ReplayFast.packedGroup 6 0x1dcc02088b718be02ce46880b3035e15da04cc02b01e646c42749063009200940828cef013233a2082c02f0b2e0fac0c381af02de304a04cc02b236213a48a285bb20c645040248025008222d41528cca810700942cb8bf109522f9a020c457116100ce26e91b0805700940088381007a00ac27b84010b2e45142f78383095209fa015c5010c9a07b4198401180220094024837f00820cc40418431005613dc27a80330a120e0a015c4e504720d4c3b984630b2a15f446988f725360e1c04c863f11aa242c0dc802b0bae24bc08285b307c242ac359839c8067118c01984f709ca075e0dc87bd11c900ce020833109ea00cc15482d680670104198877318e600cc2448429096d020e008802500920dfc041838300820cc4107832306a5020e008802500920dfc020833109ce49d2020c04106f610c2020c4631489004602083f7217e075c008808309d2105a041c083082a01020f6c4f51a2100462a4820f09de45441ff920b080233442de8bf30022136421485130789075e1fb8083008200940eb8ccb181222f445b884911a20f6c6678bd3217e30e44728c5e83af0fdc0418041004a165c2cc8595001642fc1c281ed080a075c5ca8463048633a463284a92151090e2cc85950b0215fc21a41d784c2037420290bf03ae302445e88b7109223441ed84f90a0231944728c4483af147428d8cb903ae320c121843719d617842fe84790b26186c27c826b0a8510de214801f17ed10168a8920b0c9a33ac2028bf683db165c2cc859503da2f0a1c2d0bf1122223c42487ff11a630241ed838519d223945e98c4083db165c2ca8bb70a362f2428e81ed149910d65e38a9f0c86028c5e2800713ed10562318595082a2e3a1fbc083004a0fdc02044158b2e16642ca8b95099a2e621fbc45b0b36163c44e88d3095a1ffc604859507ee33a4191879318c90fde27c8b8e8647166c179c58f18a222820ebc59b0b321052041c08309ba010493a83f70eda105c32491512052359432685bd00220c8c17988412292318c0eb843485e735942cd888d0b1e2fcc6658cd108520bcc3d883c48647002c1078cb919d610a419144178b3631948a48841111a163c21b43f789ba020c01280410bae166c1fb8417203610de667800b22a2482c65d8cf708522fea20bc64922a2083c8148d650b7a004426c8513082d10d66358c5d08522f9a20bc5d70b36406c6688cb508522fca1fbc041004a175c04184dd203e166c1fb84e319d245448148d6519d6406c19184139996002c202c42919710fde3268c408107137401284e5008200943b985d70b36101480f8c3500160fda019c4630b2e165401981af0af2020c8a44405a03e45449058c4908522f7a1fbd01b187101060248025008213741fb8cfb09ca407c62643f7809219248a890291aca19342de8d010022300c67784d90a2610a46604041809216642ca83f71982002c66a804119f613e45da864d0a2633ba020c085009200942cd859708b208e421e8c4d113a010428087ff080a30242de8c9c87ef01241fb8d01004a105c67d901f189a00ac0dc83eb19de13a49058412882f3594209c429180508e6042859b0b2e08e21fbc04918e617846268649005633ec0dc83f68473116482d823887ef01246398c4d004a007467783eb94aa30221edc46309590f1665a820f19750e1662f8c65041e318a11cc5970b2a116484541d78a261362024c04909aa00942f383eb0826075c1a9848907b6458c21841d7804a13541f5804907ee104c57590bf03ae31ac34d8239251d075e47285e70b36165c420888d03ae1a6c6518cd1078a0214313844283af21144848841111a464c26e85e7070a196429d876d03ae1c8c6338cd1119e3242209c38104be30821fbc5e720d213dc12f8c4887d7179c02484d5080e0fac61c8c0f07ee11643248c4487ef00b461843eb89aa01248c984dd217e179c91185970b2a203c1f58413050e317c1fb8c648827165c2ca8bf317f60fde22c857487d730441f4c28717b50f6e2cb859508b222bc44e87ff11a60f6c27b84e521150f6e3d984f509ba302419840498c6601241f58bf9088a42fc25b8383030a0a1c2444049809218cc9478ca317f22fb485f828718b101260248633078a4a3c01285990b2a001c34e8653163e2ccc1ed8b190a36147459881ed143d0f6e36b8b3102ba1c4a1e2c1570b32165432b865b0cfa1a743d78cbd0eba017c58f432380862fda174c4e9183909fe2748330847318c40d58c668107212446b402584fe342401284d5185101260248595097619640ab917b249a228a024c42d097500961ed827f1a120ba466c841318160c8c0128c9309e2331421492931a090096041823905d233642098c0b004a09fc6848323080e464c005825909ba33141fb8049078a13140838a0485d309fc6848597080e179c8c990bf04b2137463882e908b233f47978cf3098a0d2445b8cb3113619fc1f4441384fe2fe468443e9919e324a13fc27f07b742fc63843c589d233ca13fc3c504fe32921e2cc0b078a30a4652802d08c6359467e43c5878a33648318cfd08ae0ba21e2c32301e60fa2174c02d194902fe1e985a30ea60f5403780bf14ea2b240bcc8bf15ed005e26e83ff002e49d40bc82e9241616f41e1822907b61cda189c485062627b2096cb2d20c1005e26e858724ea08a401f817907fe)) (q (ReplayFast.packedGroup 6 0xc7c02b834a80ab0f0c09e80010452005c01080050f2a180c05a90ee8003005c01086fb2422008418180c306ce10bc09e822902de005c37d86f1078642fc002876d035e01543f5878b071e180c4238139055a058400090cd14922f8c2e08c672022439c178809901de38e47598ead1d6a13842988bbb0c222ee2077c3d101ee1bf204cceb11f0a3e047b78029185501560108303018610bc09e822902de005c37d83c3217e001485b81af00aa0c448f58847022e16bc04c800181de04147588f5f1f0a3d340008f3a820b04640828e391d563a8408a8ea68233398c7b28f531e7e0456270837d15c104162ec80f71ca60f5c0008e5081ef041c09440ef9d663e047c58f3d1ec206b47a74055802e31d4010401780421bec37c86f10dd60f0c85f8005003242dc07e8229027a10bc480912f03ca1b6c0ce878b0f0201541a78017013221cc041401783ca152400b81fc80ab04f4114912f00aa046c494832105f603dc07781c481fb294c01040118022443a079c011100d02b60bf8af681331dc48ac92d280e70b6c4e740359b66057c01881d4804301cc04c83c3000a006405680f3027a08a448081e5026e24a4195811b033a161408e8035190e008417b860500b228ca079c0f3028e01cc056893d0a5903ce03983c3016342fc19540ad81320f0c639916303c901ce00290b700e6051c09e8301015a057405880770d260eac3b38528816302b4002815d216e02c43b88e6d25a502c603980ad000a05740c190bf0d8202c43f586dd08f902c600289ec815b01cc0c1813d069e0f0c00290b710c202b418982050ee21cec2d1806b0976360a056c07311e2401a039c099078607942c280ad00e645441024073815a0f0c04c81e5217e00143c1815d0ca206143f583c3026e079408e80050eda06bc35481570cda279403940ad878604dc04c81e5023a42fc00290b70eda06bc3b889ed097601ce7578e5d0e3a3dfa002c073015e02b41e180fd000a02c440287a481631bec8e24005815a0f0c115813901fa041487d81a1077601cc0028297016203b401f90b706f2045407986fb06061bbc5a4852681e701cc85b80b1015a03f41e18005045604e414b803f020a42fc0798b6702d1041685f87e90de20da40b340fd80e60f0c05881c7061208ac05680ed01fa051c08240ad816201cc0ed8585015e001405680ed07460594082c03f0a4901ce115803f003e01ca058c0b10651033611e81aa8163400c04cd1b109aa1614803408b84d2033407f405f8fbe26ac110815106b6017c04588df0b4e152404c89d5216e01f48678551139227343ae89488133169c2a4870701be0f7c2a789c900fa27340d0825481171c1c1ad81510fbe20ac435891324d21cbc19a405f86b605443ef8221138602644ea80b100be20ac4898105045a05d4852807d037610ac6a1405f938602644ea8119139a1d740588549065a1c8c11080191106237c6b981892386055c1d28485011605543f586510ca607143d086a900be1af43904119938602c42a689c4820b0d6c0a8882b10d6244c0ba81210786068a058c35b02a20ce488f8327074a237c09080b081331c1c1ad822101be478c4e4807d028e02644e6854f0672447c1d288df016321ac48981a281330d6c8f1807d04421c1c06f89c9034216040588543175e026425e89cb12a2447a058c35b02a21f7c110876913820ea46a1903308561f3a04cd1e300fa16040d08543175e12f44e58257049a1ddc50588c2811727440e8900501621a2a041c1570ee20e3c23e4049869e055c02480830116273c15d815313961c7c1b289c3222e0eb44e089d500a21dc2045c04906ca001c0418127042a01240d7834f06d202cc15d85630b4a07bc46f88dd11ce20ac848888902ee070c045862d059e0e64149828d05422bf2045c083069e001c02480b3057607bc10a8563024e0da42d288dd2122070c1d2916f08a2096c19f81e9085a022c04c87a481672cbc16e8af6813315240418127042a0d3c2d288df105601c40bb408ba2de0b3409381af069e055c368831b0dd61be42e6908f053e07148798d03145e1e2c18585630d0e3a22041c04901060d94044c03f000e3ecc510408386ce26aa024c34f02ae020c024821b0ac602244d589bf06e21dc44e183ad0fce09042d487eb11be0dd423e8913036a274a044c007007e288408c82dd017a284a041c34f02de007c04189cf000e2cbc16e82d315ee02f455f4083824e085415d856303de05442d289bf11ba001c8488ad703820b74169809b1592079c5574049939e00fc50f40418bbe0a442e640338396074a015c0f3005603cc00c80330062056c91d814f04c100ce02c88ee8057022404583a6804b177c34f821104da1882008c673002200ac012927522a2482c60883e918410096008802b05d20044015901f181e00942cb90bf09523042015c03300564504024802520c646c485f84e9010602640598ceb19de33a40208412816704140598bff19ed04160248c6f050e3402059c025005622d40208c6b18be10a40058c5c8133020c0159063203e45040248025189a31246228041085230e40058c34810700ac8d884e920c6407c02480250b2e16540418bdf189a310462280f318121dcc02088b7016630e2041c02b236242fc04180f3013246c427490bf20c6012401285970b2a318c6378c651812) (ReplayFast.packedGroup 6 0xaf40a1825b061e00ec0f14035804a001c8b78157007e007c2758bdd090a0aac22881e9057a03f406c83790286096c19e833f203e0c3c0d9806100fa064402487f50df608da018c03f003e0ca41d091bf14910096012806705c24b4c910826100690096012838f0ee24b4c29a81570d46194432980310c72096c38c80908063019c012808307a61dc41c781570d4600c40c7813104c900c61c781570d4600c4000807d031e0e443c28783080e108a033c025071e1dc429a8157016a1a8c23e8710804b019c1718771004a00d4969853502ae146c06984ff00d201cc0d585f508dd01ce3f786a3107e16dc29b40698fde1d2423e4067813a01cc04e87e7044e00d424285ab11ce222446f882b0ee200943f7853502ae043416d856100ce02ec4df80690aa626ac2fa835d01d2270205dc351261a1a3407489ab00fa067c4e040678fce089c01a84850b56239c444856105b6237447d88df10561dc43f781570d46019c32080bb0f6a0d444e0868d00fa067c4d587ad045902760128035090a2bf44e18af70fb208942b085a911be20ac449886b00de0274564930d1426037c14582750c4a056206fc485086502764e1806f044a1f6401a84850ac216a446d88c50ee21fbc29a81570aa61d34033860b0c32185c2fa813b0b262b742048af503520664299930315e5019e0ab87710fde4b4c0c786a304b6019c1a34025813a2bdc04e8afd004a2bec4e182252432237c4498035090a037c14582890865037e4e182250c2a0a8204ec2db020a0094086809d01de1c144e58b870dae26ac06f82eb00fa0d7c01a84850ee2055c039867506164cd4965860b0f6e11f2077c35f006a1214967891710fa1eb497640df85b626ac10f801f020a0d7c1bc80bb022e054438382511a4e0a343a1409d820a0d7c0868025013a02ec0888072813b01cc082835f05b6043401282270cea037c37f8ae2804b009404e835f0209027604e80ef004a0b8c082810d05b6043c28e89ca821f0b6c01a848500e6089c1d6872500fa34a43688147022903be0128b87006a12141e980bb01de041416d89cb00e6089c39840ef8226027205dc2db137d009604e82e315f62bf43ea802513862bdc112813f006a1214969806f0c2a0d3445f8409159216ac46f889312261474579817d0e522d141a786d115de23a42b5402595ee00d4242807d15fa30fc46f891304de2bec3ea89c312d625bc04e82e30ee219f430a88bf159203bc0af834f017605142128add05de2b8c01283450dfe409c4c986d10a89009657187c105de051457d8615006a1dc4969853502ae045c09a851d04b64564579829f0e5217343688025021e17a45ce40ef82fa4c4a04ec2e3003e2d5c077807d04de046457e8a13138601ac57d87d512d625bc01a84850ee219f430a8761206e2b245798af71e4221fc8d98cd302f6474c2b487010812049404e8add0d8e05341778d94823301f45ab8035090a0b6c4ea83ad00e503be3d68b5705c600d42428105021a1f5408c89c301de2bdc1c985aa82331f5430a8035090a0b6c4d5821f1e3a26fc0a380731a520c2c3688115874a0ea409b82ef138104361208afc820b274c16d8afa81cb0f644f24035806a182401640bb96ae0f341e940358ee2055c0828767021a1dc4969803520ca444c05d84d6806b00d43b884a3021a1a641c787d3020a0de4196841d217e0d3c305811f066e039416d824100e626ac4e983ad054234a4185807d05c60e94368814716cd03962518afb15fa25bc4e18af714260a841e7806b061607c46a98dc51b22334c358877301ca00bc1f3809d029900d6082834f021a182c3b880350be20e3c08a8afb15fa270c57b822502fa0a840898af2822b0b6c120807313a6089c0be82a11396044e28e82e2820b04349428104821b0434061c01f018504363b880350d4903f621681e8819b31cc37a40358ee24b4c0ab8019006a39b405a80bb8ca60a8c88292a5081500d601a80bb018742fc8d440bb89fa135c3b892d302ae17743b58447026a1e6201ac4d702ae006401a85dd019a188201acc8709ae3cac08980ba802b043400f80fd002a0a6c01a80c306e62ada061d0110fe20b9c1b98a390ad500d600a810d003e19541b68397061a0b6200ac373022a0d5425d86170c320bd400c80fd021a007c3f881190186045c86a82630e2a005401a40c38fe20fbc30b861901fa091406191568233185c30c810d003e42fc0509011048a2b4a08ac11503f60d5400c80fd021a007c3f88749023207fc4f681cd0bc60c9430f41198cda40bc1fe82c7090104563f88749210103f608a80fc822f42fc05040c39f5a030a07ec10d003e1fc41b982bf07de03f469787ad200a07346cc828b1336370a08ac00704c2043400f81570ece2794082d0bf039903f615f84b8809b013430040f7a4960b048a240ef844608745094025804a18dc88240c39f2206aa05ac8ad0355000e2ed86af17a214c4483890d1166212400184c880b7099414d403580b6097401a8482813326b4153405380a6120a02ac05f137d00d60e2859303d500c60038001016d0086125880b078d005e133827312c627f2002c00709163cb41cf80be800303f400b80210df61bc437583c3217e0014114813d00020c8402a8099006a1b3c6b680310ea1026609e8229078647ac3018847167a43bc15681f90062))) (q (q (ReplayFast.packedGroup 6 0x3ed460f92850f3600940d391410062279408f40318bee4a1423d848101a2077410181fb0dea05cc2268133131500162f086210bf244143cb8fb5004a069c242869f04da00443cd80bf000a0e548204025a28200c40088025028a13ca018c03122820044407803598e6065a018c1a722821784311867d250a42fc00891050f5a36346c58d471afa344c8a4884311ea411c314862b1b02167c6b74025a2c6065a00ac457005900460128015006a19f40188d2f0556103401282df139e184416f8011137e0d6402f8a2d06e230bc48b8f4313aa238c1ef807c802324fc3ee836500ce038c7a189d5138233e403e819507be193c01c829911b61b4c36a86810d1201040084031806a009401f823300760fb463d8031215e0b4c561861106c62b144b08abf074a0ef41d8807d156215b40ca82990ad2193c34485d702460e2a020c0e1071900ee01f8035004a02f4857803b04a20b4c55f8ac30d16012201dc0350cfa032201ac025006a0ec401280150f5e00d401d8b3500822b5c0288b6d20b2432c59b806900f9014601280150f5e00d401d8b3500822b5c0288b3700aa0ecc03e837100d32cbc10d87df10be288202ac7af006a00ec0288b37004a005459a804115ae0d641728623018e063c12882c280a31ebc01a803b00822b5c0128b2f002a2cd43c787c7216a0b9451081b100bd010601280e3006900ee012879b000e005401d8a231356287c07188bf141d00ee01287f3000e00540ab803b13a62cc4168806b01c60ec456183f115b2438c7c9805102a211f42fe809f053e444c02091b3063a0cea01dc0250f36001c01d89cf01c6015201dc0250fe6001c0ab82d100d600ec55f80e307622abc87186650c1611f201dc06b004a1fcc807807d0f36007c003801500a200ec30580b700e201e2028c0250fe6001c0ab84850be21aa40729112807700943cd801f0fe600540ab803b02061aa485f9105023d00ee01287f3000e00540ab803b076a1e3c028875f21c63e4c067834312ca11f40ae830307c900ee012803b166608fc0718ada807701ac1b18025002a00943f9800702ae0ec4871847d004a038c0ab87f307623e4c808825121c61f54003879b201e01f424e801f0d360b2c7928be90e862b5466986e70242441c68b4035804a00d403e92c1004a00d403e803b00d22744039834f002a2cd41b8836514422b5c035870702a220ec5974073869e000459b8015166a1b4436b8b1b028e0dc41b283bd14422b5c09b806b02a22cbc172824680d3000459b8025002a2cd401f8a21005a02f41b28ac115ae094c9388b2f10da238c17c403b806a01f47a18024806b00d40d780b7006a009400a803b0f3601cc51189ab1422287c95c81950fbe01a450b80c10666237c489802d055e31541d2828d0512438c51692f280d301a42b54073806a00ec012879b093a007c0d7801502ae1eb403991c1031e1214128802d00f2028c32389d30f3a1f7c2b3887f06c618548f690371ba210244e486c7139501e66908281217e3432039c0250f361eb400f801500f200b4051852b00e60d3c13e83f121c641341828d0c80e7009400a8fb5004a1e6c00f81571a2a0d9485f80731a1e343203cc025002a182c3cd87ad093a274c4e7805f06c61f7c4df903713960b8482540738bfa026404f4071814600b2024c365155d00ee01a8ae700760124510406988120ada024c025046227444c1897f165e0124840838f084a2cda024c371004900ee01a89d1042e2b9c0ca8025002a1034697816f06c601ac00f8049242a036c58880c115ce0f2c01d80f313e501265738d2f004a055c2428049204a0a540b78b2f0fa20e3459b806786ca2132024c4b51a5d00d60038035165d00ee0a8836515ad00d60038ae7004a08cc01a809b00761214045403b800e035c9268b36806b001c01f8a21004a005400f82330dee03ec242803b0c460dda018c0bd004b14d40128007007e11440f480fd22de007c12882bd0556019c01880b3006a2be41ae804915ce01a403e8a31222e34a411b84850a3607843be4069800e00046ba8b37090a00b41d4807880930884003829d009201f40008d75045634cc0578499166e12140b1816512aa2b5c4378b208093001c8f18b370772167201ac2dd15ee019c012800722de055c11087e3006a12148bb88df105601240348ac9028601cc012800722de0aac11b806708a207a415e803f003e14d4292807107ea47b403e40738062019c28d821315e501a69868066809300c4012803f003e03f414582890a8e01246eb895d021a190c0164049804a1144003824e806b00941948031007e007c0248073213a1d240734031804a001c059803500620126250802c8063009401f801f000e45bc01a84851aea01f40598067044211441288af9166a1f840188ad7056a052c24888df0376447a018c025000e02cc01f8b57003e45bc01a84851aea01f457c91e3166e2cd4194809b074211440f482bd01fe14d412d808300620ce443185bb0c7e15243ad8b28806b0094003806722de1144024825b00d208bc04180cb0c4600d2041c00703ee08ac1cc91bf1a0501ce012803f018501a6012800700ce02cc6d1822122ee237c44992ef00cf02240124049804a001c059845104a200ec6d1917f1f6100ee56b823f166900d601a8025000e45bc0ab803f003e13ac5ee845103d2) (ReplayFast.packedGroup 6 0x3ff428e80270076011c04284590a62002412c8021020e06e434b824b147a202c03680a6801314c422c80850d5e002426188b7113610f423392f104c239fa023c2871fb100ee33980030036193426e85010a1a01ec85f80410066009c005803b08be0a1c7f340279a7e009c6ed403b8016193426e803b1b2e3fe201dc02d1cc60026357810700123e62019cdf71c923c1c013c1070d5e131c45e88250ced008671b81d904b1006e00a8003217e3bfc7f6864d00823fd414382851ba610747dc40158a2613a416a400380f600ec85f8673000646c41ff84010c9a34448a885b9001a1084289801b002a00840388e2c804342fc68891b10c82193400a827908ce0bcc010800b1b7e3f7c07d86a5190a3de2010c0111edd006e33990bf0076000c8d8864d22a209e423383ff0b72100400684210a26006c28a81c90b9e009c6f88eeb001611d42398ee300423bd43b9901a804f19cc85f803b000646c4326827908ce0ffc2dc8401001a10842898515039234440138e2705e63f3402e84770042389c034827701123f72013c003236219348a8827908ce0ffc2dc8401001a1084289800b004e0bcc0458fd2804f01cc716402186c2012a00dcefb1fe60a1c6e740159be23bec7218eeb1da6002c0558ee2800700ec85f867309f2000c00a8ef31e02002c7748457005a3ae200ad0bf007613e4001801500a218a40208efd09d2008435784dd1d661a1c00d8ed50eea082a00dc4f9217e000c01d8eed04c211cc23a8041003645142dc803d0c8200a200ac003008200ec85f8015001646a47574015800600ec85f80271d5e00547704027803600f48a285b9004e0104320826108ea11cc014402789d213e400d8003004245142e7850109ba00ec85f8409004e098423380331aa238fc40e8ece804f009c72085031da1008601d90bf1dea3bac0058ee308ae00b47584003803645142dc803d008200ec320802104c211d4239800300533514014403388ae01e2014c1c900660c240d98be9084212ec5d6851d0469000e33985010052000c09b40298ce6140405840038ce600ec26e84e90a0213e4020801b228a008400585cf217e00a4024804700c60f5c5e88003121a34d442490ac80c700bc281909f1645011e0058259008e3f6c1438dbc808f115c01680471ecd012626e80910d5e2c0c496890d109242b44728d3a805300a47f582871b9100a601482591faa3efc023c02f252900a63b980291b6e34e40178c2a80531dcc014828718563f4a010d0bf0d91006e02084f90a0200ec85f86730036012401080471fc63bb41438dc0808f011c7148def050e346a023c02d1efe3abc3b9802d159a3972010c049003642fc2808ffd008213e426e803b0ce6002c1308467008e018c04c8259020e06e4010802d1eed026601684dd0812175c3b980791d5a2b3472d40638c8242fc20487c500c637b403c8df880c700b485f8e170c821f14204807900c6389203cc7730d5e18a42988855113a223448487ff11a623cc36c84c9098615cc2bd86450e0a042410d8510808f3ff42b283fb0c8201e42e98efd1c8a355c7808ee5020e1abc31480850b1e22743ff84c70a1a042c74c823b008d02466ea82871fed01e68a48841111a163c7eb82871b71012627c850109d200ec85f8673009238ac7418fef1fba3bd4472800b04c221047e88467091901262048673217e1374274850109f20104024801b007601cc03c808900163b8c045c2871b6d022673d8eeb03ae3f8203cc673007613742748501081242fc27c8041009201e4041ceeb050e36fa03cc67309ba13a4280801b081242fc27c8041009201cc04286290c8217447fe80791df60f243b9826108ce10fc450888d102623cc05380d9097619f43224079805a0a1c6c24073a17e37c4038c2871a3901a6034845708c6388c0058e2680d338ac7ee845b00163f4200dd0bf008200ec03484090036115c23180631bda002c6f7406391720a1c0318d1b08da3462034d0bf0812010400d84f90076159422d8051050e37040058db880a33bb40058ee4807700ec020805100d101ae4f384a7172901a61d789ec80cf129428e805e80a3014403d920680bf488c2dc86b480a300ec020805109f242fc03d805580221afa028d1450b9e014401d80410a021374339845d005a01547308f8f020e1dcc3578b250536241c08588b31d91015622e803d0076010427c86410ce61a1402f8055174e0004523829b1cd203da02fc68508ba00b48a285b9039216fc01e803b00821904339876d0ee628042158d8d00b235244f690c5034a0aca02ac485000e04b41fc40518076010427c84e9090a1904028805500be00b422e8feb0856372202fcf830856361202ad1450b7207242df85bb007a13e4274867300b21ad46a4851d094a03ac159836f034a2c040c98a4702ae06fc7c04051807613e427480511c5611740168e0e80a342fc01d84e908c200b47588461005a00ec27484f91f02102433990bf00761374274850109f20104024842b0d0a11840168f870b5a23e403d884911ca34e2024cef7003638b47428feb03ae3fca020c5e10bf6227c310800d0a36492201dc401001a0ffc2dc84210a2642fc90591b122a21934339803b00820a1c14084868083102400d802d1f0500ee6aa842b1ded00e600086588063252c4e1400589f200142f08621220a)) (q (ReplayFast.packedGroup 6 0xa6017802880630c642169205068204c41314029885a492c9028077053600e41314025806a00c40148011000a004c20e8025000e1eb46be8d8b016e344c2308b0b0ce61dd46c6403580621d245444031802200143a48025000e0c5c3498047057202dc01a4029802200140098749030206340188317000e19440c282710eba07cc0144031804a1e6c003804900220014009841d217e0d3c1b390d5029201f40fa84a70061009601d8011000a004c00389e50e92477c02483790a5605ac20c91950e7e0092024c005009218f484f847f05920b12024c01122f2001c4f28012805727b401540478bf2444a020c671050a0a0c690403da43a494a01dc01106ce0dd41b8834f007e00ec01e8041139e274c50189be80831c3459883e315a900f64e18ac902f22bea01dc011007e18544f783d48073455c130400b890a002a019c03f06f100b60438e32801300245fc8005217e00b4003815d156d00b600485e7217e19242038003000200145fc80330b1625d403e802d0dfa2a740dc80f4806712ec004c02d0026179c00483fe805f001c01c402b8976004a014c48513da143c4f24027894e01fc53c4021a17e0dcc01f8233000e0d9405e801f0c461b3463c82ed01f20804568401b890a002200bc0110025005602c80528027004c6c190bf1d5e0a0c7ab86c9023e1d241704013883a4a1403a8558800b45042f090692446100c85f83ff0026001c339801d0022121c3d685210009004e2f08013113242fc91180a080271d2400981a70975004e2f090692282004c0e783150022065a009c749004a17843a486210d3e09b420182fd000e17ec882825f0046003c85f922320d245040088f9100261eb46a38d8b1a56344c6c68d5f1afe35e46b7899f009d004e2f083ff217e41a4002400b801245448c986a513d90026978800b002213e428084e909fe000c33691790902080c06a801301ba41ec2a187c10876002410185430f82020400081fb03be0824003801900064a1444f919520022b44066848b069e1e6c00a82ff002e127c046806b0e0a04aa00ac207002a01bc24d84270d763c9a00ac06f0fad004e001800b0cda120428780930b8216ec31d801303561882009c00b0006143c33683890d49002e000832913d9002635288530a7e150c10190b3014900060008319092a00060009141217e2ada000d063002a002401e89f5002600043ae84d51d2a002c1d08c0122d1004e00a8013003646c413084e9004200240768201000600f48a285bf002a069403285bb00161ce43a38369012e1802010cc010a81006e0098015007a002485f803f069e450400183a1003613a434885b90536032c11980c50d7e086404a81408037150c2a087c3011e43242244013802a002485f91410342006c37683c10025006e0048015034245048a283090b723b2c14d4015a282000c00a9145001609842dd8369009a0a6a00ac0090006450485f82b100274bc4364400b801200f44fa9141203e3dac0304009a36213a4831901f2282000c00480b7228a16ec26a90bf007a002c0e580191572171c3528ba10f76098483e848305fa1ab2004d1450b7a1354831901f217e00f44fa9141000602dc301800900162e742e387ef15a1002e25d89ed0d91002642386030452066a001c009228a16e40e485bf236200f4001805900be019c07880eb06de0d5a001c00b0012135400d8003217e214423282811a99002e0058009228a16e42e791b109aa418c01e801b203e000c85f86730056098423a84730052004c00a8ed91f860a1c6d44015802a3a2c72482871a7d005600a8eff103a356a00ac02f0a063fd41438dd28027376c78382871ff1002e00a80030012135400540098006005400484f90c9a464c005c0111f09002600d90bf0012179c5fc8403001a002c00980210b6e0b145698aaa802700242f38403001a002c00980218f221e1405c83070a2a0dac33693208027002c00485e70806004c006901f002a268c010865909fa135c29f91030842107c28a81c5037e1a741db83fc804318cc2f38403001e112c23b8013001a268c20d87910735002e00580090bce100c00790bf203e2fe47fe919309ba006c00a86730042009c019803b0bb62f44281890d10921ae468582871bc500ee12c81b7020e04bc410884500760d24054852f17fa2b3a01dcd25050e38d2019c00917f2464c00d90bf16462d84808402783ca009c33d807c804f009c6ee81bd00f9009e0dd807c804307942f38403217e464c26e8207004237cc76a832f1c890086581802104b23fdc71881070dc100862ed8021020e10441438e2e80430a1c743400b802a002c33990bf1dea00245fc85e70806081c00d840e8017002c00a90bf1be200245fc8d1d00360a1c716400b801242fc80f8bf91ffa006c00a802108be11640198083232613745fc901f002a42fc339800b004e36da019cfdf00163f4a010c01b002a00b47c18021050e00b400a90bf1d61009e143828f1df6390c1e4827b1d8e404484f832d07ce3aea010c02d0012179c2018bf9002a19cc24340098036005400180091fe2008403d8dcc804342fc1438ef8803701048a84009800642fc32680410012042c02f8b9280131934020850109ba006c00190bf0ce6143403d8033001238cc1438d22801319cc85f8003002a006c32684dd0a020104286807b0066) (q (ReplayFast.packedGroup 4 0x5c00083dd00220cec30a801d004e288a000c001001200d4016401796122c1400c8a1500fe253a002c005002e006c8a8400da50a0032003c0090d45000e00180068017000c005401f80061eb200ec00313a5006600189c4802b000c01540138012192c1df802520b1001e25183d50b461cec08080ad21a6238432e803c8007001c008800302da004a007d2f104c2005a006d20b0036005c00382f504c2003400a89f8801b482c00d801704c2488c2dd8037000e0064238801f03162c0402b829a8007003c010803f001a14b40018032801b42fc0008319203e3ff4007867300520014008800d003a065c6b185910d5603d402282fd0ee61394106401d86320152006c3692052192400685b900b5003e85f800507e50026339800917f20004014802f001e001485f91931ed613a401880431b9635541428d9a801f00245fc80010bce464c20184e90e69002685f800900521caa004c039080e0024000802922a200748b1889f217e001426e801b001e008c7798eeb1d8a37bc7208eed02e211640c38ee10a5e2ff201ccbf90052092401c9151000a006c07340398052092439540358002380c6eb84631ba213e4107864d1b9500c60208452805300bc008801300520572017c5e700360ffa001c52b0006391a014c0070a3200a4018825f0535) (ReplayFast.packedGroup 1 0x4400a8005000242fc0068ab68003003c336800500021fbc0034001800a0d3c0068011001600ec00f80030026)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31036 : (runProg 6 (evenMask 217) (s31036,get4 s31036 0) p31036).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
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
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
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
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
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
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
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
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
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
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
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
  have Z2189 := (m.sepC 42 (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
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
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2519 := (m.upC 48 0 [52, 32] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2529 := (m.upC 48 1 [49, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2533 := (m.upC 48 1 [50, 16] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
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
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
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
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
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
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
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
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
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
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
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
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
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
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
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
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3342 := (m.bitC 2 1 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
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
  have Z3911 := (m.poolC true [21] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3987 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4057 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4059 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4169 := (m.poolC true [13, 44] [16] 0 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4255 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4261 := (m.poolC true [21, 26] [16] 0 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4263 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4269 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4271 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4277 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4301 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4303 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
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
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5891 := (m.poolC false [18] [30, 46] 1 0 (by decide))
  have Z5931 := (m.poolC false [40] [30, 46] 1 0 (by decide))
  have Z5939 := (m.poolC false [45] [30, 46] 1 0 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5957 := (m.poolC false [3, 9] [30] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5961 := (m.poolC false [3, 17] [30] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6013 := (m.poolC false [3, 45] [30] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6025 := (m.poolC false [3, 57] [30] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6271 := (m.poolC false [18, 40] [46] 0 0 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6359 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6701 := (m.poolC false [51, 53] [30] 0 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [18, 34, 45] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [20, 23, 40] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [20, 24, 45] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [23, 24, 40] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [23, 36, 40] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [24, 36, 45] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [24, 40, 45] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h20 h22 h36 h84 h86 h88 h90 h98 h100 h102 h108 h112
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u26 := (R u90 Z1288 90)
  have u34 := (R u98 Z1712 98)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u97 := (R u113 (R u98 (R u65 Z1695 65) 98) 113)
  have good : Claims4 f s31036 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3325,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u79 Z747 79),Z4910,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R (R (R u98 (R Z1760 u97 97) 98) u100 100) u102 102),Z6020,(R (R (R u98 (R Z1760 u97 97) 98) u100 100) u102 102),(R (R (R u98 (R Z1760 u97 97) 98) u100 100) u102 102)⟩,⟨(R u113 Z2633 113),Z6937,(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨(R (R Z193 u84 84) u100 100),Z3615,(R (R Z193 u84 84) u100 100),(R (R Z193 u84 84) u100 100)⟩,⟨(R u20 Z983 20),Z5141,(R u20 Z983 20),(R u20 Z983 20)⟩,⟨Z2028,Z6270,Z2028,Z2028⟩,⟨Z2863,Z7157,Z2863,Z2863⟩⟩,⟨⟨(R Z405 u88 88),Z3830,(R Z405 u88 88),(R Z405 u88 88)⟩,⟨(R u90 Z1317 90),(R (R (R Z5383 u22 22) u86 86) u102 102),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨(R u108 (R u98 Z2177 98) 108),Z6703,(R u108 (R u98 Z2177 98) 108),(R u108 (R u98 Z2177 98) 108)⟩,⟨(R u63 Z3019 63),Z7289,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u108 Z601 108),(R (R Z4302 u22 22) u86 86),(R u108 Z601 108),(R u108 Z601 108)⟩,⟨Z1455,(R Z5749 u112 112),Z1455,Z1455⟩,⟨Z2381,(R Z6798 u88 88),Z2381,Z2381⟩,⟨Z3209,(R Z7553 u88 88),Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u97 97),Z3417,(R (R u65 Z34 65) u97 97),(R (R u65 Z34 65) u97 97)⟩,⟨(R u15 Z765 15),(R (R Z4949 u22 22) u86 86),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R (R Z1815 u97 97) u100 100),Z6091,(R (R Z1815 u97 97) u100 100),(R (R Z1815 u97 97) u100 100)⟩,⟨(R (R Z2697 u84 84) u100 100),Z7006,(R (R Z2697 u84 84) u100 100),(R (R Z2697 u84 84) u100 100)⟩⟩,⟨⟨Z258,Z3670,Z258,Z258⟩,⟨(R Z1070 u86 86),Z5182,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2044,(R Z6390 u88 88),Z2044,Z2044⟩,⟨Z2906,(R Z7188 u88 88),Z2906,Z2906⟩⟩,⟨⟨Z459,Z3875,Z459,Z459⟩,⟨(R u90 Z1335 90),(R (R Z5405 u22 22) u86 86),(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨(R u108 Z2284 108),Z6728,(R u108 Z2284 108),(R u108 Z2284 108)⟩,⟨Z3068,Z7341,Z3068,Z3068⟩⟩,⟨⟨(R u79 Z648 79),Z4638,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1497,(R (R Z5811 u102 102) u112 112),Z1497,Z1497⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6827,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3226,Z7614,Z3226,Z3226⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),Z3488,(R u98 (R u65 Z70 65) 98),(R u98 (R u65 Z70 65) 98)⟩,⟨(R u113 (R u65 Z847 65) 113),(R Z5028 u102 102),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z1896,Z6147,Z1896,Z1896⟩,⟨Z2753,Z7046,Z2753,Z2753⟩⟩,⟨⟨(R u15 Z309 15),Z3719,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1171,(R (R Z5324 u22 22) u86 86),Z1171,Z1171⟩,⟨Z2086,Z6595,Z2086,Z2086⟩,⟨(R u113 Z2946 113),Z7225,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u90 Z499 90),Z4006,(R u90 Z499 90),(R u90 Z499 90)⟩,⟨Z1381,(R (R Z5477 u102 102) u112 112),Z1381,Z1381⟩,⟨Z2343,Z6747,Z2343,Z2343⟩,⟨(R u108 Z3113 108),Z7412,(R u108 Z3113 108),(R u108 Z3113 108)⟩⟩,⟨⟨Z693,(R (R Z4787 u22 22) u86 86),Z693,Z693⟩,⟨Z1542,(R Z5849 u112 112),Z1542,Z1542⟩,⟨(R u113 Z2530 113),Z6865,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3253 127),Z7727,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3553,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z965 u84 84),(R (R Z5077 u22 22) u86 86),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨Z1940,Z6207,Z1940,Z1940⟩,⟨(R u63 Z2814 63),(R Z7092 u88 88),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨Z372,Z3761,Z372,Z372⟩,⟨Z1202,(R (R Z5356 u22 22) u86 86),Z1202,Z1202⟩,⟨Z2143,Z6644,Z2143,Z2143⟩,⟨(R Z2991 u26 26),Z7265,(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨(R u79 Z545 79),(R (R Z4255 u22 22) u86 86),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨Z1413,(R Z5659 u112 112),Z1413,Z1413⟩,⟨Z2360,Z6767,Z2360,Z2360⟩,⟨(R u127 Z3162 127),(R Z7518 u88 88),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z720,(R Z4855 u112 112),Z720,Z720⟩,⟨Z1628,Z5960,Z1628,Z1628⟩,⟨(R u113 (R u98 Z2570 98) 113),Z6889,(R u113 (R u98 Z2570 98) 113),(R u113 (R u98 Z2570 98) 113)⟩,⟨(R u63 Z3271 63),Z7822,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3345,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u79 Z751 79),(R Z4917 u112 112),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1765,Z6026,Z1765,Z1765⟩,⟨Z2645,(R Z6948 u88 88),Z2645,Z2645⟩⟩,⟨⟨(R u65 Z221 65),Z3619,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u20 Z987 20),(R Z5158 u102 102),(R u20 Z987 20),(R u20 Z987 20)⟩,⟨Z2032,Z6283,Z2032,Z2032⟩,⟨Z2875,Z7168,Z2875,Z2875⟩⟩,⟨⟨(R u1 Z421 1),Z3847,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨(R u90 Z1321 90),(R (R (R Z5388 u22 22) u86 86) u102 102),(R u90 Z1321 90),(R u90 Z1321 90)⟩,⟨Z2181,Z6711,Z2181,Z2181⟩,⟨(R u63 Z3035 63),(R Z7293 u88 88),(R u63 Z3035 63),(R u63 Z3035 63)⟩⟩,⟨⟨Z608,Z4426,Z608,Z608⟩,⟨Z1468,(R (R Z5792 u102 102) u112 112),Z1468,Z1468⟩,⟨(R (R Z2396 u102 102) u112 112),(R Z6803 u88 88),(R (R Z2396 u102 102) u112 112),(R (R Z2396 u102 102) u112 112)⟩,⟨Z3214,(R Z7561 u88 88),Z3214,Z3214⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3432,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u79 Z785 79),Z4986,(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R u36 Z1828 36),Z6099,(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨(R u49 Z2706 49),Z7019,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R Z270 u22 22),Z3683,(R Z270 u22 22),(R Z270 u22 22)⟩,⟨Z1075,(R Z5189 u112 112),Z1075,Z1075⟩,⟨(R u36 Z2049 36),Z6440,(R u36 Z2049 36),(R u36 Z2049 36)⟩,⟨(R Z2910 u88 88),(R Z7203 u88 88),(R Z2910 u88 88),(R Z2910 u88 88)⟩⟩,⟨⟨(R Z480 u26 26),Z3880,(R Z480 u26 26),(R Z480 u26 26)⟩,⟨(R u90 Z1339 90),(R (R Z5409 u22 22) u86 86),(R u90 Z1339 90),(R u90 Z1339 90)⟩,⟨(R u108 (R Z2292 u100 100) 108),Z6733,(R u108 (R Z2292 u100 100) 108),(R u108 (R Z2292 u100 100) 108)⟩,⟨(R Z3092 u44 44),Z7374,(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨(R u79 Z659 79),(R Z4718 u112 112),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1504,(R Z5816 u102 102),Z1504,Z1504⟩,⟨Z2478,Z6837,Z2478,Z2478⟩,⟨(R u63 Z3232 63),Z7627,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3496,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z864,(R Z5038 u112 112),Z864,Z864⟩,⟨(R (R Z1919 u97 97) u102 102),Z6159,(R (R Z1919 u97 97) u102 102),(R (R Z1919 u97 97) u102 102)⟩,⟨(R Z2776 u22 22),Z7051,(R Z2776 u22 22),(R Z2776 u22 22)⟩⟩,⟨⟨(R u79 Z331 79),Z3739,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R Z1179 u88 88),(R (R Z5341 u22 22) u86 86),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2108,Z6604,Z2108,Z2108⟩,⟨(R u113 Z2955 113),Z7235,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z507,Z4038,Z507,Z507⟩,⟨Z1390,Z5491,Z1390,Z1390⟩,⟨Z2348,Z6751,Z2348,Z2348⟩,⟨(R u108 Z3117 108),(R Z7490 u88 88),(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨Z704,(R (R Z4792 u22 22) u86 86),Z704,Z704⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5864 u112 112),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2536 113),Z6870,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u127 Z3257 127),Z7791,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u36 Z150 36),Z3572,(R u36 Z150 36),(R u36 Z150 36)⟩,⟨(R u20 Z971 20),(R (R Z5082 u22 22) u86 86),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨Z2001,Z6222,Z2001,Z2001⟩,⟨(R u127 Z2834 127),Z7099,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨Z378,Z3765,Z378,Z378⟩,⟨(R Z1256 u26 26),(R (R Z5361 u22 22) u86 86),(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨(R u108 (R u98 Z2164 98) 108),Z6659,(R u108 (R u98 Z2164 98) 108),(R u108 (R u98 Z2164 98) 108)⟩,⟨Z2997,Z7271,Z2997,Z2997⟩⟩,⟨⟨(R u79 Z556 79),(R (R Z4266 u22 22) u86 86),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u90 Z1424 90),(R Z5704 u112 112),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨Z2364,Z6776,Z2364,Z2364⟩,⟨(R u127 Z3166 127),(R Z7535 u88 88),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u15 Z727 15),(R Z4871 u102 102),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1644,Z5966,Z1644,Z1644⟩,⟨(R u113 Z2574 113),Z6905,(R u113 Z2574 113),(R u113 Z2574 113)⟩,⟨(R u127 Z3291 127),Z7832,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3378,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u79 Z757 79),(R (R Z4940 u22 22) u86 86),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u36 Z1774 36),Z6035,(R u36 Z1774 36),(R u36 Z1774 36)⟩,⟨(R u20 Z2665 20),(R Z6955 u88 88),(R u20 Z2665 20),(R u20 Z2665 20)⟩⟩,⟨⟨(R u65 Z232 65),Z3651,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u20 Z994 20),(R Z5162 u102 102),(R u20 Z994 20),(R u20 Z994 20)⟩,⟨(R u36 Z2036 36),Z6339,(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨Z2884,Z7176,Z2884,Z2884⟩⟩,⟨⟨(R u65 Z437 65),Z3858,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u90 Z1325 90),(R (R Z5394 u22 22) u86 86),(R u90 Z1325 90),(R u90 Z1325 90)⟩,⟨(R Z2214 u44 44),Z6716,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u127 Z3049 127),(R Z7309 u88 88),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z612,(R Z4538 u112 112),Z612,Z612⟩,⟨Z1479,(R Z5801 u102 102),Z1479,Z1479⟩,⟨(R (R Z2400 u102 102) u112 112),Z6811,(R (R Z2400 u102 102) u112 112),(R (R Z2400 u102 102) u112 112)⟩,⟨Z3218,(R Z7566 u88 88),Z3218,Z3218⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3452,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u79 Z790 79),Z4997,(R u79 Z790 79),(R u79 Z790 79)⟩,⟨(R (R u36 Z1843 36) u44 44),(R Z6115 u88 88),(R (R u36 Z1843 36) u44 44),(R (R u36 Z1843 36) u44 44)⟩,⟨(R u113 Z2731 113),Z7033,(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R Z294 u86 86),Z3692,(R Z294 u86 86),(R Z294 u86 86)⟩,⟨Z1141,(R (R Z5315 u22 22) u86 86),Z1141,Z1141⟩,⟨(R (R (R Z2077 u100 100) u102 102) u112 112),Z6524,(R (R (R Z2077 u100 100) u102 102) u112 112),(R (R (R Z2077 u100 100) u102 102) u112 112)⟩,⟨(R u49 Z2921 49),(R Z7209 u88 88),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R Z485 u26 26),Z3884,(R Z485 u26 26),(R Z485 u26 26)⟩,⟨Z1363,(R (R (R Z5413 u22 22) u86 86) u112 112),Z1363,Z1363⟩,⟨Z2300,Z6737,Z2300,Z2300⟩,⟨(R Z3097 u44 44),Z7396,(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨Z676,(R (R Z4752 u22 22) u86 86),Z676,Z676⟩,⟨(R u90 Z1527 90),(R Z5833 u112 112),(R u90 Z1527 90),(R u90 Z1527 90)⟩,⟨(R u49 Z2515 49),Z6853,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u63 Z3241 63),Z7640,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩⟩,⟨⟨⟨Z113,Z3521,Z113,Z113⟩,⟨Z917,Z5050,Z917,Z917⟩,⟨Z1926,Z6167,Z1926,Z1926⟩,⟨Z2781,(R Z7068 u88 88),Z2781,Z2781⟩⟩,⟨⟨(R u79 Z341 79),Z3745,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u20 Z1188 20),(R (R Z5346 u22 22) u86 86),(R u20 Z1188 20),(R u20 Z1188 20)⟩,⟨Z2115,Z6619,Z2115,Z2115⟩,⟨Z2965,Z7241,Z2965,Z2965⟩⟩,⟨⟨(R u15 Z518 15),Z4070,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u20 Z1399 20),Z5587,(R u20 Z1399 20),(R u20 Z1399 20)⟩,⟨Z2352,Z6756,Z2352,Z2352⟩,⟨(R u63 Z3126 63),(R Z7498 u88 88),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨Z710,(R (R Z4796 u22 22) u86 86),Z710,Z710⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5879,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2542 49),Z6878,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u127 Z3263 127),Z7804,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨(R u36 (R u20 Z161 20) 36),Z3589,(R u36 (R u20 Z161 20) 36),(R u36 (R u20 Z161 20) 36)⟩,⟨(R u20 Z975 20),(R (R Z5086 u22 22) u86 86),(R u20 Z975 20),(R u20 Z975 20)⟩,⟨Z2007,Z6231,Z2007,Z2007⟩,⟨(R u127 Z2846 127),Z7107,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨Z390,Z3774,Z390,Z390⟩,⟨(R u90 Z1264 90),(R (R Z5366 u22 22) u86 86),(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨Z2168,Z6668,Z2168,Z2168⟩,⟨(R u90 Z3004 90),Z7276,(R u90 Z3004 90),(R u90 Z3004 90)⟩⟩,⟨⟨Z579,(R (R (R Z4277 u22 22) u86 86) u102 102),Z579,Z579⟩,⟨(R u90 Z1432 90),(R (R Z5721 u102 102) u112 112),(R u90 Z1432 90),(R u90 Z1432 90)⟩,⟨Z2368,Z6780,Z2368,Z2368⟩,⟨Z3190,(R Z7542 u88 88),Z3190,Z3190⟩⟩,⟨⟨(R u15 Z735 15),(R Z4875 u102 102),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1655,Z5995,Z1655,Z1655⟩,⟨(R u49 Z2597 49),Z6911,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨(R u127 Z3297 127),Z7840,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3397,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u15 Z761 15),(R (R Z4945 u22 22) u86 86),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1809,Z6075,Z1809,Z1809⟩,⟨Z2684,Z6971,Z2684,Z2684⟩⟩,⟨⟨(R u65 Z239 65),Z3661,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1046 u22 22),(R Z5174 u112 112),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2040,(R Z6366 u88 88),Z2040,Z2040⟩,⟨Z2896,Z7184,Z2896,Z2896⟩⟩,⟨⟨(R u65 Z449 65),Z3864,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u90 Z1329 90),(R (R (R Z5399 u22 22) u86 86) u112 112),(R u90 Z1329 90),(R u90 Z1329 90)⟩,⟨Z2241,Z6723,Z2241,Z2241⟩,⟨(R u127 Z3057 127),Z7321,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4593 u102 102),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1493,(R (R Z5807 u102 102) u112 112),Z1493,Z1493⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6822,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3222,Z7606,Z3222,Z3222⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3463,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u49 (R u1 Z821 1) 49),Z5011,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1880,Z6139,Z1880,Z1880⟩,⟨(R u113 Z2739 113),(R Z7039 u88 88),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),Z3703,(R (R Z298 u86 86) u102 102),(R (R Z298 u86 86) u102 102)⟩,⟨Z1154,(R (R Z5320 u22 22) u86 86),Z1154,Z1154⟩,⟨(R (R Z2081 u100 100) u112 112),Z6579,(R (R Z2081 u100 100) u112 112),(R (R Z2081 u100 100) u112 112)⟩,⟨(R u49 Z2930 49),(R Z7214 u88 88),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u90 Z491 90),Z3974,(R u90 Z491 90),(R u90 Z491 90)⟩,⟨Z1370,(R (R Z5417 u22 22) u86 86),Z1370,Z1370⟩,⟨Z2327,Z6742,Z2327,Z2327⟩,⟨(R u108 Z3107 108),(R Z7404 u88 88),(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨Z689,(R Z4764 u112 112),Z689,Z689⟩,⟨(R u90 Z1533 90),Z5844,(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R u113 Z2525 113),Z6859,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3249 127),Z7683,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3536,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z960,Z5056,Z960,Z960⟩,⟨Z1933,(R Z6179 u88 88),Z1933,Z1933⟩,⟨(R (R Z2803 u86 86) u102 102),(R Z7086 u88 88),(R (R Z2803 u86 86) u102 102),(R (R Z2803 u86 86) u102 102)⟩⟩,⟨⟨Z353,Z3756,Z353,Z353⟩,⟨Z1192,(R (R Z5350 u22 22) u86 86),Z1192,Z1192⟩,⟨(R Z2133 u97 97),Z6627,(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨Z2986,Z7246,Z2986,Z2986⟩⟩,⟨⟨Z536,Z4146,Z536,Z536⟩,⟨(R u20 Z1403 20),(R Z5599 u102 102),(R u20 Z1403 20),(R u20 Z1403 20)⟩,⟨Z2356,Z6761,Z2356,Z2356⟩,⟨(R u127 Z3151 127),(R Z7509 u88 88),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z716,(R Z4834 u112 112),Z716,Z716⟩,⟨Z1606,Z5943,Z1606,Z1606⟩,⟨(R u49 Z2548 49),Z6882,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨(R u63 Z3267 63),Z7815,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨(R Z189 u100 100),Z3598,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨(R u20 Z979 20),Z5124,(R u20 Z979 20),(R u20 Z979 20)⟩,⟨Z2016,Z6246,Z2016,Z2016⟩,⟨(R u127 Z2852 127),Z7149,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R Z400 u88 88),Z3817,(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1274,(R (R Z5370 u22 22) u86 86),Z1274,Z1274⟩,⟨(R u108 (R u98 Z2173 98) 108),Z6692,(R u108 (R u98 Z2173 98) 108),(R u108 (R u98 Z2173 98) 108)⟩,⟨(R u90 Z3009 90),Z7281,(R u90 Z3009 90),(R u90 Z3009 90)⟩⟩,⟨⟨(R Z590 u44 44),(R (R Z4290 u22 22) u86 86),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R Z1445 u84 84),Z5729,(R Z1445 u84 84),(R Z1445 u84 84)⟩,⟨Z2372,(R Z6793 u88 88),Z2372,Z2372⟩,⟨Z3197,(R Z7546 u88 88),Z3197,Z3197⟩⟩,⟨⟨(R u79 Z743 79),(R Z4898 u112 112),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6013,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2622 113),Z6916,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3318,Z7852,Z3318,Z3318⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3326,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u79 Z748 79),(R Z4912 u102 102),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R (R (R u98 (R Z1761 u97 97) 98) u100 100) u102 102),Z6023,(R (R (R u98 (R Z1761 u97 97) 98) u100 100) u102 102),(R (R (R u98 (R Z1761 u97 97) 98) u100 100) u102 102)⟩,⟨(R u113 Z2634 113),Z6943,(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3616,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u20 Z984 20),(R Z5144 u112 112),(R u20 Z984 20),(R u20 Z984 20)⟩,⟨Z2029,Z6271,Z2029,Z2029⟩,⟨Z2870,Z7159,Z2870,Z2870⟩⟩,⟨⟨(R u1 Z408 1),Z3831,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u90 Z1318 90),(R (R (R Z5385 u22 22) u86 86) u102 102),(R u90 Z1318 90),(R u90 Z1318 90)⟩,⟨(R u108 Z2178 108),Z6704,(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨(R u63 Z3023 63),Z7290,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨Z605,(R (R Z4303 u22 22) u86 86),Z605,Z605⟩,⟨Z1456,Z5751,Z1456,Z1456⟩,⟨Z2384,(R Z6799 u88 88),Z2384,Z2384⟩,⟨Z3211,(R Z7554 u88 88),Z3211,Z3211⟩⟩⟩,⟨⟨⟨Z35,Z3418,Z35,Z35⟩,⟨(R u15 Z766 15),(R (R Z4950 u22 22) u86 86),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R Z1817 u97 97),Z6092,(R Z1817 u97 97),(R Z1817 u97 97)⟩,⟨(R (R Z2698 u84 84) u100 100),Z7010,(R (R Z2698 u84 84) u100 100),(R (R Z2698 u84 84) u100 100)⟩⟩,⟨⟨Z262,Z3672,Z262,Z262⟩,⟨(R Z1071 u86 86),(R Z5183 u112 112),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z2045,(R Z6391 u88 88),Z2045,Z2045⟩,⟨(R Z2907 u88 88),Z7199,(R Z2907 u88 88),(R Z2907 u88 88)⟩⟩,⟨⟨Z460,Z3876,Z460,Z460⟩,⟨(R u90 Z1336 90),(R (R Z5406 u22 22) u86 86),(R u90 Z1336 90),(R u90 Z1336 90)⟩,⟨(R (R u108 (R Z2289 u100 100) 108) u112 112),Z6729,(R (R u108 (R Z2289 u100 100) 108) u112 112),(R (R u108 (R Z2289 u100 100) 108) u112 112)⟩,⟨Z3071,Z7345,Z3071,Z3071⟩⟩,⟨⟨(R u79 Z656 79),(R Z4678 u112 112),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1499,(R (R Z5812 u102 102) u112 112),Z1499,Z1499⟩,⟨(R Z2475 u44 44),Z6828,(R Z2475 u44 44),(R Z2475 u44 44)⟩,⟨Z3227,Z7617,Z3227,Z3227⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),Z3491,(R u98 (R u65 Z71 65) 98),(R u98 (R u65 Z71 65) 98)⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z5032 u112 112),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1897,Z6148,Z1897,Z1897⟩,⟨Z2767,Z7047,Z2767,Z2767⟩⟩,⟨⟨(R u15 Z317 15),Z3724,(R u15 Z317 15),(R u15 Z317 15)⟩,⟨Z1174,(R (R Z5325 u22 22) u86 86),Z1174,Z1174⟩,⟨Z2104,Z6596,Z2104,Z2104⟩,⟨(R u113 Z2947 113),Z7227,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z500,(R Z4014 u102 102),Z500,Z500⟩,⟨Z1382,(R Z5478 u102 102),Z1382,Z1382⟩,⟨Z2344,Z6748,Z2344,Z2344⟩,⟨(R u108 Z3114 108),Z7419,(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨Z694,(R (R Z4788 u22 22) u86 86),Z694,Z694⟩,⟨(R u90 Z1545 90),(R Z5853 u112 112),(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨(R u113 Z2531 113),Z6866,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 Z3254 127),Z7730,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3557,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z966 u84 84),(R (R (R Z5079 u22 22) u86 86) u102 102),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1944,Z6211,Z1944,Z1944⟩,⟨(R u63 Z2815 63),(R Z7093 u88 88),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨Z374,Z3762,Z374,Z374⟩,⟨(R Z1206 u22 22),(R (R Z5357 u22 22) u86 86),(R Z1206 u22 22),(R Z1206 u22 22)⟩,⟨Z2146,Z6647,Z2146,Z2146⟩,⟨Z2992,Z7266,Z2992,Z2992⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z4261 u22 22) u86 86),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u20 Z1414 20),(R Z5679 u102 102),(R u20 Z1414 20),(R u20 Z1414 20)⟩,⟨Z2361,Z6768,Z2361,Z2361⟩,⟨(R u127 Z3163 127),(R Z7519 u88 88),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z721,Z4858,Z721,Z721⟩,⟨Z1629,Z5961,Z1629,Z1629⟩,⟨(R u113 Z2571 113),Z6898,(R u113 Z2571 113),(R u113 Z2571 113)⟩,⟨(R u63 Z3272 63),Z7827,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3372,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u79 Z753 79),Z4920,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u36 Z1770 36),Z6027,(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨Z2647,(R Z6951 u88 88),Z2647,Z2647⟩⟩,⟨⟨(R u65 Z225 65),Z3620,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u20 Z988 20),(R Z5159 u102 102),(R u20 Z988 20),(R u20 Z988 20)⟩,⟨Z2033,Z6286,Z2033,Z2033⟩,⟨Z2878,Z7170,Z2878,Z2878⟩⟩,⟨⟨(R u1 Z424 1),Z3848,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R u90 Z1322 90),(R (R (R Z5389 u22 22) u86 86) u102 102),(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨(R u98 Z2182 98),Z6713,(R u98 Z2182 98),(R u98 Z2182 98)⟩,⟨(R u63 Z3036 63),Z7296,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u108 Z609 108),Z4466,(R u108 Z609 108),(R u108 Z609 108)⟩,⟨Z1470,(R Z5795 u102 102),Z1470,Z1470⟩,⟨(R Z2397 u112 112),(R Z6804 u88 88),(R Z2397 u112 112),(R Z2397 u112 112)⟩,⟨Z3215,(R Z7562 u88 88),Z3215,Z3215⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3434,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u79 Z786 79),(R Z4987 u112 112),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u36 Z1837 36),Z6106,(R u36 Z1837 36),(R u36 Z1837 36)⟩,⟨(R u49 Z2707 49),Z7023,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R Z272 u22 22),Z3684,(R Z272 u22 22),(R Z272 u22 22)⟩,⟨Z1129,Z5190,Z1129,Z1129⟩,⟨Z2050,Z6482,Z2050,Z2050⟩,⟨(R Z2911 u88 88),(R Z7204 u88 88),(R Z2911 u88 88),(R Z2911 u88 88)⟩⟩,⟨⟨(R Z482 u26 26),Z3881,(R Z482 u26 26),(R Z482 u26 26)⟩,⟨(R u90 Z1340 90),(R (R Z5410 u22 22) u86 86),(R u90 Z1340 90),(R u90 Z1340 90)⟩,⟨(R (R u108 (R Z2293 u100 100) 108) u112 112),(R Z6734 u88 88),(R (R u108 (R Z2293 u100 100) 108) u112 112),(R (R u108 (R Z2293 u100 100) 108) u112 112)⟩,⟨(R Z3094 u44 44),Z7380,(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u79 Z660 79),(R (R Z4735 u22 22) u86 86),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1510,(R Z5819 u112 112),Z1510,Z1510⟩,⟨(R Z2479 u44 44),Z6838,(R Z2479 u44 44),(R Z2479 u44 44)⟩,⟨(R u63 Z3233 63),Z7629,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3510,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R (R Z889 u22 22) u26 26),Z5041,(R (R Z889 u22 22) u26 26),(R (R Z889 u22 22) u26 26)⟩,⟨(R (R Z1920 u97 97) u102 102),Z6160,(R (R Z1920 u97 97) u102 102),(R (R Z1920 u97 97) u102 102)⟩,⟨(R Z2777 u22 22),Z7052,(R Z2777 u22 22),(R Z2777 u22 22)⟩⟩,⟨⟨(R u79 Z334 79),Z3741,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R Z1180 u88 88),(R (R (R Z5343 u22 22) u86 86) u102 102),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2109,Z6607,Z2109,Z2109⟩,⟨(R u113 Z2956 113),Z7236,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z512,(R (R Z4057 u22 22) u86 86),Z512,Z512⟩,⟨Z1392,Z5492,Z1392,Z1392⟩,⟨Z2349,Z6752,Z2349,Z2349⟩,⟨Z3119,(R Z7494 u88 88),Z3119,Z3119⟩⟩,⟨⟨Z705,(R (R Z4793 u22 22) u86 86),Z705,Z705⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5865 u112 112),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2538 113),Z6871,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u127 Z3258 127),Z7794,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩,⟨⟨⟨(R u20 Z158 20),Z3575,(R u20 Z158 20),(R u20 Z158 20)⟩,⟨(R u20 Z972 20),(R (R Z5083 u22 22) u86 86),(R u20 Z972 20),(R u20 Z972 20)⟩,⟨Z2002,Z6223,Z2002,Z2002⟩,⟨(R u127 Z2837 127),Z7100,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨Z380,Z3769,Z380,Z380⟩,⟨(R Z1259 u26 26),(R (R Z5362 u22 22) u86 86),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨(R u108 Z2165 108),Z6663,(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨(R u90 Z2998 90),Z7272,(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z4269 u22 22) u86 86),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1426,Z5705,Z1426,Z1426⟩,⟨Z2365,Z6777,Z2365,Z2365⟩,⟨Z3175,(R Z7537 u88 88),Z3175,Z3175⟩⟩,⟨⟨(R u15 Z728 15),(R (R Z4872 u102 102) u112 112),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1645,(R Z5974 u88 88),Z1645,Z1645⟩,⟨(R u113 (R u98 Z2575 98) 113),Z6906,(R u113 (R u98 Z2575 98) 113),(R u113 (R u98 Z2575 98) 113)⟩,⟨(R u127 Z3292 127),Z7837,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3380,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z758,(R (R Z4941 u22 22) u86 86),Z758,Z758⟩,⟨Z1785,Z6038,Z1785,Z1785⟩,⟨(R u36 (R u20 Z2666 20) 36),(R Z6956 u88 88),(R u36 (R u20 Z2666 20) 36),(R u36 (R u20 Z2666 20) 36)⟩⟩,⟨⟨(R u65 Z233 65),Z3654,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u20 Z995 20),(R Z5163 u102 102),(R u20 Z995 20),(R u20 Z995 20)⟩,⟨(R u36 Z2037 36),Z6347,(R u36 Z2037 36),(R u36 Z2037 36)⟩,⟨Z2886,Z7177,Z2886,Z2886⟩⟩,⟨⟨(R u65 Z441 65),Z3860,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u90 Z1326 90),(R (R Z5395 u22 22) u86 86),(R u90 Z1326 90),(R u90 Z1326 90)⟩,⟨(R u108 Z2217 108),(R Z6717 u88 88),(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u127 Z3050 127),(R Z7313 u88 88),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z618,Z4546,Z618,Z618⟩,⟨Z1481,(R Z5802 u102 102),Z1481,Z1481⟩,⟨Z2401,Z6812,Z2401,Z2401⟩,⟨Z3219,Z7597,Z3219,Z3219⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3456,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u79 Z792 79),Z5007,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R (R u36 (R Z1844 u34 34) 36) u44 44),Z6124,(R (R u36 (R Z1844 u34 34) 36) u44 44),(R (R u36 (R Z1844 u34 34) 36) u44 44)⟩,⟨(R u113 Z2732 113),Z7034,(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R Z295 u102 102),Z3697,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1142,(R (R Z5316 u22 22) u86 86),Z1142,Z1142⟩,⟨(R (R (R Z2078 u100 100) u102 102) u112 112),Z6531,(R (R (R Z2078 u100 100) u102 102) u112 112),(R (R (R Z2078 u100 100) u102 102) u112 112)⟩,⟨(R u49 Z2926 49),(R Z7211 u88 88),(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨Z486,Z3885,Z486,Z486⟩,⟨Z1364,(R (R (R Z5414 u22 22) u86 86) u112 112),Z1364,Z1364⟩,⟨Z2318,Z6739,Z2318,Z2318⟩,⟨Z3099,(R Z7398 u88 88),Z3099,Z3099⟩⟩,⟨⟨Z677,Z4756,Z677,Z677⟩,⟨Z1529,(R Z5834 u112 112),Z1529,Z1529⟩,⟨(R u49 Z2518 49),Z6854,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u63 Z3242 63),Z7641,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3522,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u20 Z922 20),(R Z5051 u112 112),(R u20 Z922 20),(R u20 Z922 20)⟩,⟨Z1927,Z6168,Z1927,Z1927⟩,⟨Z2790,(R Z7082 u88 88),Z2790,Z2790⟩⟩,⟨⟨(R u79 Z343 79),Z3746,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u20 Z1189 20),(R (R Z5347 u22 22) u86 86),(R u20 Z1189 20),(R u20 Z1189 20)⟩,⟨Z2121,Z6620,Z2121,Z2121⟩,⟨Z2966,Z7242,Z2966,Z2966⟩⟩,⟨⟨(R u15 Z519 15),Z4078,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1400,(R Z5589 u102 102),Z1400,Z1400⟩,⟨Z2353,Z6757,Z2353,Z2353⟩,⟨(R u63 Z3127 63),(R Z7499 u88 88),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z711,(R (R Z4797 u22 22) u86 86),Z711,Z711⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5891,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2543 49),Z6879,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3264,Z7805,Z3264,Z3264⟩⟩⟩,⟨⟨⟨Z172,Z3591,Z172,Z172⟩,⟨(R u20 Z976 20),(R (R Z5087 u22 22) u86 86),(R u20 Z976 20),(R u20 Z976 20)⟩,⟨Z2009,Z6234,Z2009,Z2009⟩,⟨(R u127 Z2847 127),Z7114,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨Z392,Z3810,Z392,Z392⟩,⟨(R u90 Z1265 90),(R (R Z5367 u22 22) u86 86),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨Z2169,Z6671,Z2169,Z2169⟩,⟨(R u90 Z3006 90),Z7277,(R u90 Z3006 90),(R u90 Z3006 90)⟩⟩,⟨⟨(R Z587 u44 44),(R (R (R Z4278 u22 22) u86 86) u102 102),(R Z587 u44 44),(R Z587 u44 44)⟩,⟨(R u90 Z1433 90),(R Z5722 u102 102),(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨Z2369,Z6789,Z2369,Z2369⟩,⟨Z3194,(R Z7543 u88 88),Z3194,Z3194⟩⟩,⟨⟨(R u15 Z737 15),Z4877,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R Z1656 u88 88),Z5999,(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u49 Z2598 49),Z6913,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨(R u127 Z3299 127),Z7841,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3399,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u15 Z762 15),(R (R Z4946 u22 22) u86 86),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R (R Z1812 u97 97) u100 100),Z6076,(R (R Z1812 u97 97) u100 100),(R (R Z1812 u97 97) u100 100)⟩,⟨(R Z2694 u100 100),Z6975,(R Z2694 u100 100),(R Z2694 u100 100)⟩⟩,⟨⟨Z247,Z3665,Z247,Z247⟩,⟨(R Z1048 u22 22),Z5177,(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R u36 Z2041 36),(R Z6374 u88 88),(R u36 Z2041 36),(R u36 Z2041 36)⟩,⟨Z2897,Z7185,Z2897,Z2897⟩⟩,⟨⟨(R u65 Z450 65),Z3866,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u90 Z1330 90),(R (R Z5400 u22 22) u86 86),(R u90 Z1330 90),(R u90 Z1330 90)⟩,⟨(R u108 Z2271 108),Z6724,(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨(R u127 Z3061 127),Z7336,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u79 Z645 79),(R (R Z4606 u102 102) u112 112),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1494,(R Z5808 u102 102),Z1494,Z1494⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6823,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3223,Z7608,Z3223,Z3223⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3464,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u49 (R u1 Z827 1) 49),(R Z5022 u102 102),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1892,Z6140,Z1892,Z1892⟩,⟨(R u113 Z2743 113),Z7042,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R (R Z299 u86 86) u102 102),Z3704,(R (R Z299 u86 86) u102 102),(R (R Z299 u86 86) u102 102)⟩,⟨Z1155,(R (R Z5321 u22 22) u86 86),Z1155,Z1155⟩,⟨(R (R (R Z2082 u100 100) u102 102) u112 112),Z6587,(R (R (R Z2082 u100 100) u102 102) u112 112),(R (R (R Z2082 u100 100) u102 102) u112 112)⟩,⟨(R u49 Z2932 49),Z7221,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z496,Z3978,Z496,Z496⟩,⟨Z1371,Z5447,Z1371,Z1371⟩,⟨Z2329,Z6744,Z2329,Z2329⟩,⟨Z3108,(R Z7405 u88 88),Z3108,Z3108⟩⟩,⟨⟨Z690,Z4767,Z690,Z690⟩,⟨Z1536,Z5845,Z1536,Z1536⟩,⟨(R u113 Z2526 113),Z6860,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3250 127),Z7685,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3542,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z961,(R (R Z5073 u22 22) u86 86),Z961,Z961⟩,⟨Z1934,Z6186,Z1934,Z1934⟩,⟨(R (R Z2804 u86 86) u102 102),(R Z7087 u88 88),(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩⟩,⟨⟨Z365,Z3758,Z365,Z365⟩,⟨(R u20 Z1199 20),(R (R Z5351 u22 22) u86 86),(R u20 Z1199 20),(R u20 Z1199 20)⟩,⟨(R Z2134 u97 97),Z6631,(R Z2134 u97 97),(R Z2134 u97 97)⟩,⟨(R Z2988 u26 26),Z7261,(R Z2988 u26 26),(R Z2988 u26 26)⟩⟩,⟨⟨(R u79 Z539 79),Z4169,(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1404,Z5606,Z1404,Z1404⟩,⟨Z2357,Z6762,Z2357,Z2357⟩,⟨(R u127 Z3152 127),(R Z7513 u88 88),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z717,Z4838,Z717,Z717⟩,⟨Z1617,Z5955,Z1617,Z1617⟩,⟨(R u49 Z2550 49),Z6883,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨(R u63 Z3268 63),Z7816,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),Z3602,(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨(R u20 Z980 20),(R Z5134 u112 112),(R u20 Z980 20),(R u20 Z980 20)⟩,⟨Z2024,Z6250,Z2024,Z2024⟩,⟨Z2855,Z7152,Z2855,Z2855⟩⟩,⟨⟨(R Z402 u88 88),Z3823,(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1287,(R (R Z5371 u22 22) u86 86),Z1287,Z1287⟩,⟨(R u108 Z2174 108),Z6695,(R u108 Z2174 108),(R u108 Z2174 108)⟩,⟨(R u90 Z3010 90),Z7282,(R u90 Z3010 90),(R u90 Z3010 90)⟩⟩,⟨⟨(R Z591 u44 44),(R (R Z4294 u22 22) u86 86),(R Z591 u44 44),(R Z591 u44 44)⟩,⟨Z1447,(R Z5734 u112 112),Z1447,Z1447⟩,⟨Z2373,(R Z6794 u88 88),Z2373,Z2373⟩,⟨Z3200,(R Z7549 u88 88),Z3200,Z3200⟩⟩,⟨⟨(R u79 Z744 79),(R Z4899 u112 112),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6015,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2623 113),(R Z6918 u88 88),(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3321⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3327,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u79 Z749 79),Z4913,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R (R u98 (R Z1762 u97 97) 98) u100 100),Z6024,(R (R u98 (R Z1762 u97 97) 98) u100 100),(R (R u98 (R Z1762 u97 97) 98) u100 100)⟩,⟨(R u113 Z2635 113),(R Z6946 u88 88),(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨(R u1 Z201 1),Z3617,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u20 Z985 20),Z5147,(R u20 Z985 20),(R u20 Z985 20)⟩,⟨Z2030,Z6278,Z2030,Z2030⟩,⟨Z2871,Z7160,Z2871,Z2871⟩⟩,⟨⟨(R u1 Z414 1),Z3832,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u90 Z1319 90),(R (R (R (R Z5386 u22 22) u86 86) u102 102) u112 112),(R u90 Z1319 90),(R u90 Z1319 90)⟩,⟨(R u98 Z2179 98),Z6707,(R u98 Z2179 98),(R u98 Z2179 98)⟩,⟨(R u63 Z3024 63),Z7291,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u108 Z606 108),(R (R Z4306 u22 22) u86 86),(R u108 Z606 108),(R u108 Z606 108)⟩,⟨Z1464,(R Z5790 u102 102),Z1464,Z1464⟩,⟨Z2393,(R Z6800 u88 88),Z2393,Z2393⟩,⟨Z3212,(R Z7555 u88 88),Z3212,Z3212⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3420,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u15 Z767 15),(R (R Z4951 u22 22) u86 86),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u36 Z1824 36),Z6095,(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨(R (R Z2699 u84 84) u100 100),Z7013,(R (R Z2699 u84 84) u100 100),(R (R Z2699 u84 84) u100 100)⟩⟩,⟨⟨(R Z268 u22 22),Z3680,(R Z268 u22 22),(R Z268 u22 22)⟩,⟨(R Z1072 u86 86),Z5186,(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R u36 Z2047 36),(R Z6399 u88 88),(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨(R Z2908 u88 88),Z7200,(R Z2908 u88 88),(R Z2908 u88 88)⟩⟩,⟨⟨Z470,Z3878,Z470,Z470⟩,⟨(R u90 Z1337 90),(R (R Z5407 u22 22) u86 86),(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨(R (R u108 (R Z2290 u100 100) 108) u112 112),Z6730,(R (R u108 (R Z2290 u100 100) 108) u112 112),(R (R u108 (R Z2290 u100 100) 108) u112 112)⟩,⟨Z3075,Z7350,Z3075,Z3075⟩⟩,⟨⟨(R u79 Z657 79),Z4706,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1500,(R (R Z5813 u102 102) u112 112),Z1500,Z1500⟩,⟨(R Z2476 u44 44),Z6835,(R Z2476 u44 44),(R Z2476 u44 44)⟩,⟨Z3228,Z7619,Z3228,Z3228⟩⟩⟩,⟨⟨⟨Z88,Z3493,Z88,Z88⟩,⟨(R u113 (R u65 Z856 65) 113),Z5035,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1911,Z6155,Z1911,Z1911⟩,⟨Z2774,Z7049,Z2774,Z2774⟩⟩,⟨⟨(R u15 Z320 15),Z3733,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R Z1176 u88 88),(R (R Z5326 u22 22) u86 86),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2105,Z6599,Z2105,Z2105⟩,⟨(R u113 Z2952 113),Z7231,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u90 Z501 90),Z4018,(R u90 Z501 90),(R u90 Z501 90)⟩,⟨Z1388,(R Z5479 u102 102),Z1388,Z1388⟩,⟨Z2345,Z6749,Z2345,Z2345⟩,⟨Z3115,Z7436,Z3115,Z3115⟩⟩,⟨⟨Z695,(R (R (R Z4790 u22 22) u86 86) u102 102),Z695,Z695⟩,⟨(R Z1550 u86 86),(R Z5857 u112 112),(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨(R u113 Z2533 113),Z6867,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u127 Z3255 127),Z7731,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨Z139,Z3559,Z139,Z139⟩,⟨(R Z967 u84 84),(R (R Z5080 u22 22) u86 86),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1948,Z6219,Z1948,Z1948⟩,⟨(R u63 Z2824 63),(R Z7094 u88 88),(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨Z375,Z3763,Z375,Z375⟩,⟨Z1235,(R (R (R Z5359 u22 22) u86 86) u112 112),Z1235,Z1235⟩,⟨Z2155,Z6648,Z2155,Z2155⟩,⟨Z2994,Z7268,Z2994,Z2994⟩⟩,⟨⟨(R u79 Z551 79),(R (R Z4262 u22 22) u86 86),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u90 Z1421 90),Z5697,(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨Z2362,Z6772,Z2362,Z2362⟩,⟨(R u127 Z3164 127),(R Z7520 u88 88),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z722,(R Z4868 u102 102),Z722,Z722⟩,⟨Z1630,Z5962,Z1630,Z1630⟩,⟨(R u113 Z2572 113),Z6901,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨(R u63 Z3273 63),Z7829,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3375,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u79 Z754 79),(R (R Z4937 u22 22) u86 86),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u36 Z1772 36),Z6028,(R u36 Z1772 36),(R u36 Z1772 36)⟩,⟨(R u36 Z2655 36),(R Z6952 u88 88),(R u36 Z2655 36),(R u36 Z2655 36)⟩⟩,⟨⟨(R u65 Z226 65),Z3642,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u20 Z989 20),(R Z5160 u102 102),(R u20 Z989 20),(R u20 Z989 20)⟩,⟨Z2034,Z6290,Z2034,Z2034⟩,⟨Z2880,Z7171,Z2880,Z2880⟩⟩,⟨⟨(R u1 Z426 1),Z3849,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u90 Z1323 90),(R (R Z5390 u22 22) u86 86),(R u90 Z1323 90),(R u90 Z1323 90)⟩,⟨Z2189,Z6714,Z2189,Z2189⟩,⟨(R u63 Z3037 63),(R Z7307 u88 88),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u108 Z610 108),(R Z4518 u102 102),(R u108 Z610 108),(R u108 Z610 108)⟩,⟨Z1471,(R Z5797 u102 102),Z1471,Z1471⟩,⟨(R (R Z2398 u102 102) u112 112),(R Z6805 u88 88),(R (R Z2398 u102 102) u112 112),(R (R Z2398 u102 102) u112 112)⟩,⟨Z3216,(R Z7564 u88 88),Z3216,Z3216⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3437,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u79 Z787 79),Z4989,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R (R u36 (R Z1840 u34 34) 36) u44 44),Z6108,(R (R u36 (R Z1840 u34 34) 36) u44 44),(R (R u36 (R Z1840 u34 34) 36) u44 44)⟩,⟨(R u49 Z2719 49),Z7024,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨Z275,Z3686,Z275,Z275⟩,⟨Z1130,Z5192,Z1130,Z1130⟩,⟨Z2054,Z6484,Z2054,Z2054⟩,⟨Z2912,(R Z7207 u88 88),Z2912,Z2912⟩⟩,⟨⟨(R Z483 u26 26),Z3882,(R Z483 u26 26),(R Z483 u26 26)⟩,⟨Z1341,(R (R Z5411 u22 22) u86 86),Z1341,Z1341⟩,⟨(R (R u108 (R Z2294 u100 100) 108) u112 112),Z6735,(R (R u108 (R Z2294 u100 100) 108) u112 112),(R (R u108 (R Z2294 u100 100) 108) u112 112)⟩,⟨(R Z3095 u44 44),Z7392,(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨Z669,Z4740,Z669,Z669⟩,⟨Z1516,(R Z5824 u112 112),Z1516,Z1516⟩,⟨(R u49 Z2510 49),Z6848,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u63 Z3235 63),Z7631,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3514,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u90 Z910 90),(R Z5047 u112 112),(R u90 Z910 90),(R u90 Z910 90)⟩,⟨(R (R Z1922 u97 97) u102 102),Z6163,(R (R Z1922 u97 97) u102 102),(R (R Z1922 u97 97) u102 102)⟩,⟨(R Z2778 u22 22),(R Z7054 u88 88),(R Z2778 u22 22),(R Z2778 u22 22)⟩⟩,⟨⟨(R u79 Z335 79),Z3742,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1181,(R (R Z5344 u22 22) u86 86),Z1181,Z1181⟩,⟨Z2110,Z6608,Z2110,Z2110⟩,⟨(R u113 Z2958 113),Z7237,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u15 Z513 15),(R (R Z4058 u22 22) u86 86),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨Z1393,(R Z5503 u112 112),Z1393,Z1393⟩,⟨Z2350,Z6753,Z2350,Z2350⟩,⟨Z3124,(R Z7495 u88 88),Z3124,Z3124⟩⟩,⟨⟨Z706,(R (R Z4794 u22 22) u86 86),Z706,Z706⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5871 u112 112),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 (R Z2540 u97 97) 113),Z6872,(R u113 (R Z2540 u97 97) 113),(R u113 (R Z2540 u97 97) 113)⟩,⟨(R u127 Z3260 127),Z7797,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨(R u36 Z159 36),Z3578,(R u36 Z159 36),(R u36 Z159 36)⟩,⟨(R u20 Z973 20),(R (R (R Z5084 u22 22) u86 86) u112 112),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨Z2004,Z6224,Z2004,Z2004⟩,⟨(R u127 Z2840 127),Z7103,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨Z383,Z3771,Z383,Z383⟩,⟨(R Z1260 u26 26),(R (R (R Z5364 u22 22) u86 86) u102 102),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨(R u108 Z2166 108),Z6664,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R u90 Z3001 90),Z7274,(R u90 Z3001 90),(R u90 Z3001 90)⟩⟩,⟨⟨Z562,(R (R Z4270 u22 22) u86 86),Z562,Z562⟩,⟨Z1427,Z5707,Z1427,Z1427⟩,⟨Z2366,Z6778,Z2366,Z2366⟩,⟨Z3177,(R Z7539 u88 88),Z3177,Z3177⟩⟩,⟨⟨(R u15 Z730 15),(R Z4873 u102 102),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R Z1653 u88 88),(R Z5975 u88 88),(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R u113 Z2576 113),Z6909,(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨(R u127 Z3294 127),Z7838,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3392,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u15 Z759 15),(R (R (R Z4943 u22 22) u86 86) u102 102),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1791,Z6056,Z1791,Z1791⟩,⟨(R u36 (R u20 Z2667 20) 36),(R Z6957 u88 88),(R u36 (R u20 Z2667 20) 36),(R u36 (R u20 Z2667 20) 36)⟩⟩,⟨⟨(R u65 Z237 65),Z3656,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1023,(R Z5164 u102 102),Z1023,Z1023⟩,⟨Z2038,(R Z6354 u88 88),Z2038,Z2038⟩,⟨Z2888,Z7181,Z2888,Z2888⟩⟩,⟨⟨(R u65 Z446 65),Z3861,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u90 Z1327 90),(R (R Z5396 u22 22) u86 86),(R u90 Z1327 90),(R u90 Z1327 90)⟩,⟨(R u108 Z2223 108),Z6719,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R u127 Z3051 127),(R Z7317 u88 88),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u15 Z621 15),Z4550,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1482,(R (R Z5803 u102 102) u112 112),Z1482,Z1482⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6814,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3220,Z7599,Z3220,Z3220⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3458,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z810 u112 112),(R Z5008 u112 112),(R Z810 u112 112),(R Z810 u112 112)⟩,⟨Z1871,Z6135,Z1871,Z1871⟩,⟨(R u113 Z2733 113),Z7035,(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),Z3699,(R (R Z296 u86 86) u102 102),(R (R Z296 u86 86) u102 102)⟩,⟨Z1145,(R (R (R Z5318 u22 22) u86 86) u102 102),Z1145,Z1145⟩,⟨(R (R Z2079 u100 100) u102 102),Z6571,(R (R Z2079 u100 100) u102 102),(R (R Z2079 u100 100) u102 102)⟩,⟨(R u49 Z2927 49),(R Z7212 u88 88),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u90 Z488 90),Z3886,(R u90 Z488 90),(R u90 Z488 90)⟩,⟨Z1366,(R (R Z5415 u22 22) u86 86),Z1366,Z1366⟩,⟨Z2319,Z6740,Z2319,Z2319⟩,⟨(R u108 Z3105 108),(R Z7399 u88 88),(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨Z682,Z4757,Z682,Z682⟩,⟨Z1530,(R Z5839 u112 112),Z1530,Z1530⟩,⟨(R u49 Z2519 49),Z6855,(R u49 Z2519 49),(R u49 Z2519 49)⟩,⟨(R u63 Z3247 63),Z7653,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3524,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z935,(R Z5052 u112 112),Z935,Z935⟩,⟨Z1928,Z6170,Z1928,Z1928⟩,⟨(R Z2800 u102 102),(R Z7083 u88 88),(R Z2800 u102 102),(R Z2800 u102 102)⟩⟩,⟨⟨(R u79 Z344 79),Z3747,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1190,(R (R (R Z5348 u22 22) u86 86) u112 112),Z1190,Z1190⟩,⟨(R Z2130 u97 97),Z6623,(R Z2130 u97 97),(R Z2130 u97 97)⟩,⟨Z2976,Z7244,Z2976,Z2976⟩⟩,⟨⟨(R u15 Z530 15),Z4114,(R u15 Z530 15),(R u15 Z530 15)⟩,⟨Z1401,Z5591,Z1401,Z1401⟩,⟨Z2354,Z6758,Z2354,Z2354⟩,⟨(R u63 Z3128 63),(R Z7501 u88 88),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z712,(R (R Z4798 u22 22) u86 86),Z712,Z712⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5931,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2545 49),Z6880,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨(R u63 Z3265 63),Z7807,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨Z178,Z3595,Z178,Z178⟩,⟨(R u20 Z977 20),Z5115,(R u20 Z977 20),(R u20 Z977 20)⟩,⟨Z2010,(R Z6238 u88 88),Z2010,Z2010⟩,⟨(R u127 Z2849 127),Z7117,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨Z394,Z3813,Z394,Z394⟩,⟨(R u90 Z1267 90),(R (R Z5368 u22 22) u86 86),(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨(R u98 Z2171 98),Z6672,(R u98 Z2171 98),(R u98 Z2171 98)⟩,⟨(R u90 Z3007 90),Z7279,(R u90 Z3007 90),(R u90 Z3007 90)⟩⟩,⟨⟨(R Z588 u44 44),(R (R Z4282 u22 22) u86 86),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u90 Z1436 90),(R Z5723 u102 102),(R u90 Z1436 90),(R u90 Z1436 90)⟩,⟨Z2370,Z6791,Z2370,Z2370⟩,⟨Z3195,(R Z7544 u88 88),Z3195,Z3195⟩⟩,⟨⟨(R u15 Z741 15),(R Z4879 u112 112),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R Z1657 u88 88),Z6003,(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u49 Z2610 49),Z6914,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨(R Z3316 u112 112),Z7849,(R Z3316 u112 112),(R Z3316 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3412,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u15 Z763 15),(R (R Z4947 u22 22) u86 86),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R (R Z1813 u97 97) u100 100),Z6079,(R (R Z1813 u97 97) u100 100),(R (R Z1813 u97 97) u100 100)⟩,⟨(R Z2695 u84 84),Z6978,(R Z2695 u84 84),(R Z2695 u84 84)⟩⟩,⟨⟨Z249,Z3666,Z249,Z249⟩,⟨Z1063,Z5178,Z1063,Z1063⟩,⟨(R u36 Z2042 36),(R Z6379 u88 88),(R u36 Z2042 36),(R u36 Z2042 36)⟩,⟨Z2899,Z7186,Z2899,Z2899⟩⟩,⟨⟨(R u65 Z452 65),Z3868,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u90 Z1332 90),(R (R Z5401 u22 22) u86 86),(R u90 Z1332 90),(R u90 Z1332 90)⟩,⟨(R u108 Z2272 108),Z6725,(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨(R u127 Z3062 127),Z7339,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 Z646 79),(R Z4618 u102 102),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1495,(R Z5809 u102 102),Z1495,Z1495⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6825,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3224,Z7609,Z3224,Z3224⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),Z3465,(R u98 (R u65 Z68 65) 98),(R u98 (R u65 Z68 65) 98)⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z5024 u102 102),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1893,Z6143,Z1893,Z1893⟩,⟨(R u113 Z2744 113),Z7044,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨Z300,Z3706,Z300,Z300⟩,⟨Z1167,(R (R Z5322 u22 22) u86 86),Z1167,Z1167⟩,⟨Z2083,Z6591,Z2083,Z2083⟩,⟨(R u113 Z2940 113),Z7223,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u90 Z497 90),(R (R Z3986 u22 22) u86 86),(R u90 Z497 90),(R u90 Z497 90)⟩,⟨Z1375,(R Z5455 u102 102),Z1375,Z1375⟩,⟨Z2341,Z6745,Z2341,Z2341⟩,⟨(R u108 Z3111 108),(R Z7407 u88 88),(R u108 Z3111 108),(R u108 Z3111 108)⟩⟩,⟨⟨Z691,(R (R Z4784 u22 22) u86 86),Z691,Z691⟩,⟨(R u90 Z1538 90),Z5846,(R u90 Z1538 90),(R u90 Z1538 90)⟩,⟨(R u113 Z2527 113),Z6862,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3251 127),Z7686,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3543,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z963,(R (R Z5075 u22 22) u86 86),Z963,Z963⟩,⟨Z1938,Z6199,Z1938,Z1938⟩,⟨(R (R Z2805 u86 86) u102 102),(R Z7088 u88 88),(R (R Z2805 u86 86) u102 102),(R (R Z2805 u86 86) u102 102)⟩⟩,⟨⟨Z366,Z3759,Z366,Z366⟩,⟨(R u20 Z1200 20),(R (R Z5352 u22 22) u86 86),(R u20 Z1200 20),(R u20 Z1200 20)⟩,⟨Z2136,Z6639,Z2136,Z2136⟩,⟨(R Z2989 u26 26),Z7262,(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨(R u79 Z543 79),Z4186,(R u79 Z543 79),(R u79 Z543 79)⟩,⟨(R u20 Z1411 20),(R Z5623 u102 102),(R u20 Z1411 20),(R u20 Z1411 20)⟩,⟨Z2358,Z6763,Z2358,Z2358⟩,⟨(R u127 Z3153 127),(R Z7514 u88 88),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z718,Z4848,Z718,Z718⟩,⟨Z1621,Z5957,Z1621,Z1621⟩,⟨(R u113 Z2568 113),Z6884,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨(R u63 Z3269 63),Z7819,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R (R Z191 u84 84) u100 100),Z3613,(R (R Z191 u84 84) u100 100),(R (R Z191 u84 84) u100 100)⟩,⟨(R u20 Z981 20),Z5137,(R u20 Z981 20),(R u20 Z981 20)⟩,⟨Z2025,Z6258,Z2025,Z2025⟩,⟨Z2859,Z7154,Z2859,Z2859⟩⟩,⟨⟨(R Z403 u88 88),Z3828,(R Z403 u88 88),(R Z403 u88 88)⟩,⟨(R u90 Z1315 90),(R (R Z5372 u22 22) u86 86),(R u90 Z1315 90),(R u90 Z1315 90)⟩,⟨(R u108 Z2175 108),Z6699,(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨Z3012,Z7287,Z3012,Z3012⟩⟩,⟨⟨Z599,(R (R (R Z4298 u22 22) u86 86) u112 112),Z599,Z599⟩,⟨Z1452,Z5736,Z1452,Z1452⟩,⟨Z2374,(R Z6795 u88 88),Z2374,Z2374⟩,⟨Z3201,(R Z7550 u88 88),Z3201,Z3201⟩⟩,⟨⟨(R u79 Z745 79),(R Z4900 u112 112),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u98 Z1758 98),Z6016,(R u98 Z1758 98),(R u98 Z1758 98)⟩,⟨(R u113 Z2624 113),Z6929,(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3323⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3342,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u79 Z750 79),Z4916,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R (R u98 (R Z1763 u97 97) 98) u102 102),Z6025,(R (R u98 (R Z1763 u97 97) 98) u102 102),(R (R u98 (R Z1763 u97 97) 98) u102 102)⟩,⟨(R u113 Z2636 113),(R Z6947 u88 88),(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R u1 Z213 1),Z3618,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u20 Z986 20),(R Z5157 u102 102),(R u20 Z986 20),(R u20 Z986 20)⟩,⟨(R u36 Z2031 36),Z6282,(R u36 Z2031 36),(R u36 Z2031 36)⟩,⟨Z2872,Z7167,Z2872,Z2872⟩⟩,⟨⟨(R u1 Z415 1),Z3842,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u90 Z1320 90),(R (R (R Z5387 u22 22) u86 86) u102 102),(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨(R u98 Z2180 98),Z6708,(R u98 Z2180 98),(R u98 Z2180 98)⟩,⟨(R u63 Z3025 63),Z7292,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u108 Z607 108),(R (R Z4310 u22 22) u86 86),(R u108 Z607 108),(R u108 Z607 108)⟩,⟨Z1465,(R Z5791 u102 102),Z1465,Z1465⟩,⟨(R (R Z2395 u102 102) u112 112),(R Z6802 u88 88),(R (R Z2395 u102 102) u112 112),(R (R Z2395 u102 102) u112 112)⟩,⟨Z3213,(R Z7556 u88 88),Z3213,Z3213⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3427,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u15 Z768 15),Z4980,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u36 Z1825 36),Z6096,(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨Z2700,Z7016,Z2700,Z2700⟩⟩,⟨⟨Z269,Z3682,Z269,Z269⟩,⟨(R Z1074 u86 86),(R Z5188 u112 112),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R u36 Z2048 36),Z6423,(R u36 Z2048 36),(R u36 Z2048 36)⟩,⟨(R Z2909 u88 88),(R Z7202 u88 88),(R Z2909 u88 88),(R Z2909 u88 88)⟩⟩,⟨⟨Z472,Z3879,Z472,Z472⟩,⟨(R u90 Z1338 90),(R (R (R Z5408 u22 22) u86 86) u112 112),(R u90 Z1338 90),(R u90 Z1338 90)⟩,⟨(R (R u108 Z2291 108) u112 112),Z6731,(R (R u108 Z2291 108) u112 112),(R (R u108 Z2291 108) u112 112)⟩,⟨Z3086,Z7366,Z3086,Z3086⟩⟩,⟨⟨(R u79 Z658 79),(R Z4710 u112 112),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1503,(R Z5815 u102 102),Z1503,Z1503⟩,⟨(R Z2477 u44 44),Z6836,(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨Z3229,Z7620,Z3229,Z3229⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3495,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u113 (R u65 Z857 65) 113),Z5037,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R (R Z1918 u97 97) u102 102),Z6156,(R (R Z1918 u97 97) u102 102),(R (R Z1918 u97 97) u102 102)⟩,⟨(R Z2775 u22 22),Z7050,(R Z2775 u22 22),(R Z2775 u22 22)⟩⟩,⟨⟨(R u79 Z328 79),Z3735,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R Z1177 u88 88),(R (R Z5340 u22 22) u86 86),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2107,Z6603,Z2107,Z2107⟩,⟨(R u113 Z2953 113),Z7232,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u90 Z504 90),(R Z4034 u112 112),(R u90 Z504 90),(R u90 Z504 90)⟩,⟨Z1389,Z5485,Z1389,Z1389⟩,⟨Z2347,(R Z6750 u88 88),Z2347,Z2347⟩,⟨(R u108 Z3116 108),(R Z7489 u88 88),(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨Z702,(R (R Z4791 u22 22) u86 86),Z702,Z702⟩,⟨Z1553,(R Z5859 u112 112),Z1553,Z1553⟩,⟨(R u113 Z2534 113),Z6868,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u127 Z3256 127),Z7784,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨Z141,Z3561,Z141,Z141⟩,⟨Z969,(R (R Z5081 u22 22) u86 86),Z969,Z969⟩,⟨Z1977,Z6220,Z1977,Z1977⟩,⟨(R u63 Z2826 63),Z7098,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨Z377,Z3764,Z377,Z377⟩,⟨Z1247,(R (R Z5360 u22 22) u86 86),Z1247,Z1247⟩,⟨(R u108 Z2163 108),Z6651,(R u108 Z2163 108),(R u108 Z2163 108)⟩,⟨(R u90 Z2995 90),Z7269,(R u90 Z2995 90),(R u90 Z2995 90)⟩⟩,⟨⟨(R u79 Z555 79),(R (R Z4263 u22 22) u86 86),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u90 Z1423 90),(R Z5702 u112 112),(R u90 Z1423 90),(R u90 Z1423 90)⟩,⟨Z2363,Z6775,Z2363,Z2363⟩,⟨(R u127 Z3165 127),(R Z7521 u88 88),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z723,(R Z4870 u102 102),Z723,Z723⟩,⟨Z1631,Z5963,Z1631,Z1631⟩,⟨(R u113 (R u98 Z2573 98) 113),(R Z6903 u88 88),(R u113 (R u98 Z2573 98) 113),(R u113 (R u98 Z2573 98) 113)⟩,⟨(R u63 Z3274 63),Z7830,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3376,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u79 Z755 79),(R (R Z4939 u22 22) u86 86),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u36 Z1773 36),Z6031,(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨(R u36 Z2664 36),(R Z6953 u88 88),(R u36 Z2664 36),(R u36 Z2664 36)⟩⟩,⟨⟨(R u65 Z227 65),Z3647,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u20 Z990 20),(R (R Z5161 u102 102) u112 112),(R u20 Z990 20),(R u20 Z990 20)⟩,⟨(R u36 Z2035 36),Z6323,(R u36 Z2035 36),(R u36 Z2035 36)⟩,⟨Z2883,(R Z7174 u88 88),Z2883,Z2883⟩⟩,⟨⟨(R u65 Z434 65),Z3854,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u90 Z1324 90),(R (R (R Z5393 u22 22) u86 86) u112 112),(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨(R Z2212 u44 44),Z6715,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u127 Z3045 127),(R Z7308 u88 88),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u108 Z611 108),Z4530,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨Z1478,(R (R Z5798 u102 102) u112 112),Z1478,Z1478⟩,⟨(R Z2399 u102 102),Z6810,(R Z2399 u102 102),(R Z2399 u102 102)⟩,⟨Z3217,(R Z7565 u88 88),Z3217,Z3217⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3451,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u79 Z789 79),Z4990,(R u79 Z789 79),(R u79 Z789 79)⟩,⟨(R (R u36 (R Z1842 u34 34) 36) u44 44),Z6112,(R (R u36 (R Z1842 u34 34) 36) u44 44),(R (R u36 (R Z1842 u34 34) 36) u44 44)⟩,⟨(R u113 Z2727 113),Z7031,(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨Z284,Z3690,Z284,Z284⟩,⟨Z1135,(R (R Z5314 u22 22) u86 86),Z1135,Z1135⟩,⟨Z2066,Z6507,Z2066,Z2066⟩,⟨(R u49 Z2920 49),(R Z7208 u88 88),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R Z484 u26 26),Z3883,(R Z484 u26 26),(R Z484 u26 26)⟩,⟨Z1362,(R (R (R Z5412 u22 22) u86 86) u112 112),Z1362,Z1362⟩,⟨Z2295,Z6736,Z2295,Z2295⟩,⟨(R Z3096 u44 44),Z7395,(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨Z671,(R Z4747 u112 112),Z671,Z671⟩,⟨(R (R Z1525 u22 22) u26 26),Z5825,(R (R Z1525 u22 22) u26 26),(R (R Z1525 u22 22) u26 26)⟩,⟨(R u49 Z2511 49),Z6852,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u63 Z3237 63),Z7639,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3517,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R (R Z913 u84 84) u86 86),Z5049,(R (R Z913 u84 84) u86 86),(R (R Z913 u84 84) u86 86)⟩,⟨(R Z1923 u97 97),Z6164,(R Z1923 u97 97),(R Z1923 u97 97)⟩,⟨(R Z2779 u22 22),Z7067,(R Z2779 u22 22),(R Z2779 u22 22)⟩⟩,⟨⟨(R u79 Z340 79),Z3743,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u20 Z1187 20),(R (R Z5345 u22 22) u86 86),(R u20 Z1187 20),(R u20 Z1187 20)⟩,⟨Z2112,Z6615,Z2112,Z2112⟩,⟨Z2961,Z7240,Z2961,Z2961⟩⟩,⟨⟨(R u15 Z517 15),(R (R Z4059 u22 22) u86 86),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨Z1394,Z5507,Z1394,Z1394⟩,⟨Z2351,Z6755,Z2351,Z2351⟩,⟨(R u63 Z3125 63),(R Z7497 u88 88),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨Z707,(R (R (R Z4795 u22 22) u86 86) u112 112),Z707,Z707⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5872,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2541,Z6873,Z2541,Z2541⟩,⟨(R u127 Z3261 127),Z7800,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨(R u36 (R u20 Z160 20) 36),Z3579,(R u36 (R u20 Z160 20) 36),(R u36 (R u20 Z160 20) 36)⟩,⟨(R u20 Z974 20),(R (R Z5085 u22 22) u86 86),(R u20 Z974 20),(R u20 Z974 20)⟩,⟨Z2006,Z6227,Z2006,Z2006⟩,⟨(R u127 Z2841 127),Z7104,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨Z386,Z3773,Z386,Z386⟩,⟨(R u90 Z1262 90),(R (R Z5365 u22 22) u86 86),(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨(R u98 Z2167 98),Z6667,(R u98 Z2167 98),(R u98 Z2167 98)⟩,⟨Z3002,Z7275,Z3002,Z3002⟩⟩,⟨⟨Z565,(R (R Z4271 u22 22) u86 86),Z565,Z565⟩,⟨Z1430,(R Z5720 u102 102),Z1430,Z1430⟩,⟨Z2367,(R Z6779 u88 88),Z2367,Z2367⟩,⟨Z3184,(R Z7540 u88 88),Z3184,Z3184⟩⟩,⟨⟨(R u15 Z731 15),(R Z4874 u102 102),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R Z1654 u88 88),Z5982,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u113 (R u98 Z2577 98) 113),Z6910,(R u113 (R u98 Z2577 98) 113),(R u113 (R u98 Z2577 98) 113)⟩,⟨(R u127 Z3295 127),Z7839,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3395,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u15 Z760 15),(R (R Z4944 u22 22) u86 86),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1808,Z6072,Z1808,Z1808⟩,⟨Z2678,(R Z6958 u88 88),Z2678,Z2678⟩⟩,⟨⟨(R u65 Z238 65),Z3658,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1037,Z5167,Z1037,Z1037⟩,⟨Z2039,(R Z6359 u88 88),Z2039,Z2039⟩,⟨Z2891,Z7182,Z2891,Z2891⟩⟩,⟨⟨(R u65 Z447 65),Z3863,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u90 Z1328 90),(R (R Z5397 u22 22) u86 86),(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨(R u108 Z2224 108),Z6720,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R u127 Z3056 127),(R Z7319 u88 88),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4590 u102 102),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1491,(R Z5804 u102 102),Z1491,Z1491⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6817,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3221,Z7601,Z3221,Z3221⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),Z3460,(R u98 (R u65 Z65 65) 98),(R u98 (R u65 Z65 65) 98)⟩,⟨Z811,Z5010,Z811,Z811⟩,⟨Z1873,Z6136,Z1873,Z1873⟩,⟨(R u113 Z2738 113),Z7036,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R (R Z297 u86 86) u102 102),Z3701,(R (R Z297 u86 86) u102 102),(R (R Z297 u86 86) u102 102)⟩,⟨Z1150,(R (R Z5319 u22 22) u86 86),Z1150,Z1150⟩,⟨(R (R Z2080 u102 102) u112 112),Z6575,(R (R Z2080 u102 102) u112 112),(R (R Z2080 u102 102) u112 112)⟩,⟨(R u49 Z2929 49),(R Z7213 u88 88),(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨Z489,(R (R Z3911 u22 22) u86 86),Z489,Z489⟩,⟨Z1369,(R (R Z5416 u22 22) u86 86),Z1369,Z1369⟩,⟨Z2326,Z6741,Z2326,Z2326⟩,⟨Z3106,(R Z7400 u88 88),Z3106,Z3106⟩⟩,⟨⟨Z688,(R Z4759 u102 102),Z688,Z688⟩,⟨(R u90 Z1532 90),(R Z5843 u112 112),(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨(R u49 Z2524 49),Z6857,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3248 127),Z7670,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3525,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z936,(R Z5053 u112 112),Z936,Z936⟩,⟨Z1932,(R Z6178 u88 88),Z1932,Z1932⟩,⟨(R (R Z2802 u86 86) u102 102),(R Z7084 u88 88),(R (R Z2802 u86 86) u102 102),(R (R Z2802 u86 86) u102 102)⟩⟩,⟨⟨(R u79 Z346 79),Z3749,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1191,(R (R Z5349 u22 22) u86 86),Z1191,Z1191⟩,⟨(R Z2131 u97 97),Z6624,(R Z2131 u97 97),(R Z2131 u97 97)⟩,⟨Z2977,Z7245,Z2977,Z2977⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z4126 u22 22) u86 86),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u20 Z1402 20),Z5595,(R u20 Z1402 20),(R u20 Z1402 20)⟩,⟨Z2355,Z6760,Z2355,Z2355⟩,⟨(R u63 Z3140 63),(R Z7505 u88 88),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z713,(R Z4809 u112 112),Z713,Z713⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5939,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2546 49),Z6881,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u63 Z3266 63),Z7812,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R Z188 u84 84),Z3596,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R u20 Z978 20),(R Z5118 u102 102),(R u20 Z978 20),(R u20 Z978 20)⟩,⟨Z2015,Z6242,Z2015,Z2015⟩,⟨(R u127 Z2850 127),Z7125,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨Z397,Z3814,Z397,Z397⟩,⟨(R u90 Z1268 90),(R (R (R Z5369 u22 22) u86 86) u112 112),(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨Z2172,Z6691,Z2172,Z2172⟩,⟨Z3008,Z7280,Z3008,Z3008⟩⟩,⟨⟨(R Z589 u44 44),(R (R Z4286 u22 22) u86 86),(R Z589 u44 44),(R Z589 u44 44)⟩,⟨Z1439,(R Z5724 u102 102),Z1439,Z1439⟩,⟨Z2371,Z6792,Z2371,Z2371⟩,⟨Z3196,(R Z7545 u88 88),Z3196,Z3196⟩⟩,⟨⟨(R u79 Z742 79),(R Z4890 u112 112),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6007,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2621 113),Z6915,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3317,Z7850,Z3317,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3415,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u15 Z764 15),(R (R (R Z4948 u22 22) u86 86) u112 112),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R (R Z1814 u97 97) u100 100),Z6087,(R (R Z1814 u97 97) u100 100),(R (R Z1814 u97 97) u100 100)⟩,⟨(R (R Z2696 u84 84) u100 100),Z6979,(R (R Z2696 u84 84) u100 100),(R (R Z2696 u84 84) u100 100)⟩⟩,⟨⟨Z256,Z3668,Z256,Z256⟩,⟨Z1064,(R Z5179 u112 112),Z1064,Z1064⟩,⟨(R u36 Z2043 36),(R Z6388 u88 88),(R u36 Z2043 36),(R u36 Z2043 36)⟩,⟨Z2902,Z7187,Z2902,Z2902⟩⟩,⟨⟨Z455,Z3874,Z455,Z455⟩,⟨(R u90 Z1333 90),(R (R (R Z5404 u22 22) u86 86) u112 112),(R u90 Z1333 90),(R u90 Z1333 90)⟩,⟨(R u108 Z2278 108),Z6727,(R u108 Z2278 108),(R u108 Z2278 108)⟩,⟨(R u127 Z3063 127),Z7340,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 Z647 79),(R Z4634 u112 112),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1496,(R Z5810 u102 102),Z1496,Z1496⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6826,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3225,Z7612,Z3225,Z3225⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3467,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u49 (R u1 Z831 1) 49),(R (R Z5025 u102 102) u112 112),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1894,Z6144,Z1894,Z1894⟩,⟨(R u113 Z2745 113),Z7045,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u15 Z308 15),Z3716,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1168,(R (R (R Z5323 u22 22) u86 86) u112 112),Z1168,Z1168⟩,⟨Z2084,Z6592,Z2084,Z2084⟩,⟨(R u113 Z2943 113),Z7224,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z498,(R (R Z3987 u22 22) u86 86),Z498,Z498⟩,⟨Z1376,(R Z5460 u112 112),Z1376,Z1376⟩,⟨Z2342,Z6746,Z2342,Z2342⟩,⟨Z3112,(R Z7409 u88 88),Z3112,Z3112⟩⟩,⟨⟨Z692,(R (R Z4786 u22 22) u86 86),Z692,Z692⟩,⟨(R u90 Z1539 90),(R Z5847 u112 112),(R u90 Z1539 90),(R u90 Z1539 90)⟩,⟨(R u113 Z2529 113),Z6863,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u127 Z3252 127),Z7722,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3547,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z964 u84 84),(R (R Z5076 u22 22) u86 86),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1939,Z6203,Z1939,Z1939⟩,⟨Z2806,(R Z7091 u88 88),Z2806,Z2806⟩⟩,⟨⟨Z369,Z3760,Z369,Z369⟩,⟨(R u20 Z1201 20),(R (R (R Z5354 u22 22) u86 86) u102 102),(R u20 Z1201 20),(R u20 Z1201 20)⟩,⟨Z2142,Z6643,Z2142,Z2142⟩,⟨(R Z2990 u26 26),Z7264,(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨(R u79 Z544 79),(R (R Z4254 u22 22) u86 86),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R u20 Z1412 20),(R Z5647 u112 112),(R u20 Z1412 20),(R u20 Z1412 20)⟩,⟨Z2359,(R Z6765 u88 88),Z2359,Z2359⟩,⟨(R u127 Z3154 127),(R Z7516 u88 88),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z719,(R Z4850 u102 102),Z719,Z719⟩,⟨Z1627,Z5959,Z1627,Z1627⟩,⟨(R u113 Z2569 113),(R Z6887 u88 88),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨(R u63 Z3270 63),Z7820,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨(R (R Z192 u84 84) u100 100),Z3614,(R (R Z192 u84 84) u100 100),(R (R Z192 u84 84) u100 100)⟩,⟨(R u20 Z982 20),(R Z5139 u102 102),(R u20 Z982 20),(R u20 Z982 20)⟩,⟨Z2027,Z6262,Z2027,Z2027⟩,⟨Z2860,Z7156,Z2860,Z2860⟩⟩,⟨⟨(R Z404 u88 88),Z3829,(R Z404 u88 88),(R Z404 u88 88)⟩,⟨(R u90 Z1316 90),(R (R (R Z5382 u22 22) u86 86) u102 102),(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨(R u108 (R u98 Z2176 98) 108),Z6701,(R u108 (R u98 Z2176 98) 108),(R u108 (R u98 Z2176 98) 108)⟩,⟨Z3018,Z7288,Z3018,Z3018⟩⟩,⟨⟨(R u108 Z600 108),(R (R Z4301 u22 22) u86 86),(R u108 Z600 108),(R u108 Z600 108)⟩,⟨Z1453,(R Z5747 u112 112),Z1453,Z1453⟩,⟨Z2380,(R Z6797 u88 88),Z2380,Z2380⟩,⟨Z3208,(R Z7551 u88 88),Z3208,Z3208⟩⟩,⟨⟨(R u79 Z746 79),(R (R Z4905 u22 22) u86 86),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R (R (R u98 (R Z1759 u97 97) 98) u100 100) u102 102),Z6019,(R (R (R u98 (R Z1759 u97 97) 98) u100 100) u102 102),(R (R (R u98 (R Z1759 u97 97) 98) u100 100) u102 102)⟩,⟨(R u113 Z2632 113),(R Z6932 u88 88),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3324⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31036 ok31036)
