import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1
import Mathlib
namespace Q7.Orbit003356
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
def fstPort (b : Bool) : Nat := if b then 0 else 28
def sndPort (b : Bool) : Nat := if b then 48 else 44
def common (b : Bool) : List Nat := if b then [16,32] else [12,60]
def exclL (b : Bool) : List Nat := if b then [1,2,4,8] else [20,24,29,30]
def exclR (b : Bool) : List Nat := if b then [49,50,52,56] else [36,40,45,46]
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

structure PoolCut (w : List Nat) (b : Bool) : Prop where
  eight : missing w (columns b) = 8
  left : 4 - missing w (common b) ≤ missing w (exclL b)
  right : 4 - missing w (common b) ≤ missing w (exclR b)
  outer : missing w (outside b) ≤ missing w (common b)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem geometry (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w)
    (degree : ∀ p ∈ [0,28,44,48], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
  have eight := balanceBoth w bounds nd size pairs b
  have dl := demand w (common b ++ exclL b) (fstPort b) (by cases b <;> decide)
    (degree _ (by cases b <;> decide))
  have dr := demand w (common b ++ exclR b) (sndPort b) (by cases b <;> decide)
    (degree _ (by cases b <;> decide))
  have sub : region b ++ outside b ⊆ columns b := by cases b <;> decide
  have nod : (region b ++ outside b).Nodup := by cases b <;> decide
  have bound : missing w (region b ++ outside b) ≤ missing w (columns b) := by
    apply List.Nodup.length_le_of_subset (nod.sublist List.filter_sublist)
    intro x hx
    obtain ⟨m,u⟩ := List.mem_filter.mp hx
    exact List.mem_filter.mpr ⟨sub m,u⟩
  simp only [region,missing_append] at dl dr bound
  exact ⟨eight,by omega,by omega,by omega⟩
end Q7.Orbit003356
namespace Q7.Orbit003356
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

end Q7.Orbit003356
namespace Cert003356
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
end Cert003356
namespace Cert003356
open Q7.Orbit003356
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,28,44,48]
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
  if b then [7,11,13,14,19,21,22,25,26,31,35,37,38,41,42,47,55,59,61,62]
  else [3,5,6,9,10,15,17,18,23,27,33,34,39,43,51,53,54,57,58,63]
def which (s t x : Nat) := if x < 32 then s else t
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
end Cert003356
namespace Q7.Orbit003356
open Cert003356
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
end Q7.Orbit003356
namespace Q7.Orbit003356
open Cert003356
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
end Q7.Orbit003356
namespace Q7.Orbit003356
open Cert003356
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 28 44 48 = [0,0,3,3,5,6] := by decide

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
end Q7.Orbit003356
namespace Q7.Orbit003356
open Cert003356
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,28,44,48]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit003356
open Q7.Orbit003356 Cert003356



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
private def s39666 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3162391) (lf 1130531062167699512) (lf 57349)) (node (lf 34636696838159) (lf 94568939651116) (lf 6789149499130388987926) (lf 34636696838159)) (node (lf 4228309023) (lf 7822284264148849655836) (lf 4228309023) (lf 4228309023)) (node (lf 15101321431) (lf 139650191573046) (lf 15101321431) (lf 15101321431))) (node (node (lf 13356032135) (lf 3342663) (lf 10402922584) (lf 13356032135)) (node (lf 1400875) (lf 112161125695564) (lf 1071946878650351652) (lf 1400875)) (node (lf 57729259987013) (lf 7822239229252087496734) (lf 57729259987013) (lf 57729259987013)) (node (lf 7047274535) (lf 9371900864724097204300) (lf 7047274535) (lf 7047274535))) (node (node (lf 1171593) (lf 3252619) (lf 8560117987306438590472) (lf 1171593)) (node (lf 64325255864371) (lf 711652311524687896) (lf 101163660410936) (lf 64325255864371)) (node (lf 8117504253868195217548) (lf 7822320301741961707564) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 62129856946257) (lf 747682759690207244) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 118208171548823) (lf 10940022812) (lf 936825696897597452) (lf 118208171548823)) (node (lf 3825655833) (lf 7896161310237346398232) (lf 1062977062656868440) (lf 3825655833)) (node (lf 1108007568553853078) (lf 7896161322331974303790) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 2089211) (lf 1107970730417373204) (lf 2089211) (lf 2089211)))) (node (node (node (lf 1597575) (lf 3326245) (lf 1044942876092203076) (lf 1597575)) (node (lf 6510092313) (lf 954862087988478004) (lf 1062931984022339606) (lf 6510092313)) (node (lf 4362592313) (lf 918820093407363100) (lf 4362592313) (lf 4362592313)) (node (lf 15101313244) (lf 112163071557696) (lf 15101313244) (lf 15101313244))) (node (node (lf 9597722763) (lf 3359063) (lf 1108015261108060268) (lf 9597722763)) (node (lf 90673421238057828838834188) (lf 1597552) (lf 7231952430489609371686) (lf 90673421238057828838834188)) (node (lf 57729796874249) (lf 112160789856286) (lf 57729796874249) (lf 57729796874249)) (node (lf 15503777959) (lf 17046683760) (lf 15503777959) (lf 15503777959))) (node (node (lf 7748434236364146507923) (lf 3408255) (lf 8781541966586139164680) (lf 7748434236364146507923)) (node (lf 134702591025317) (lf 7822203197156533583896) (lf 8560226106682844512324) (lf 134702591025317)) (node (lf 15101206729) (lf 954857686519414828) (lf 15101206729) (lf 15101206729)) (node (lf 16577896691) (lf 1130534357749841932) (lf 16577896691) (lf 16577896691))) (node (node (lf 1677910037) (lf 783713201077731358) (lf 738668410120208398) (lf 1677910037)) (node (lf 499763) (lf 7526983236581629083676) (lf 499763) (lf 499763)) (node (lf 778333) (lf 7896071253637961613364) (lf 778333) (lf 778333)) (node (lf 1148555360443678942) (lf 1107970730551590934) (lf 1148555360443678942) (lf 1148555360443678942)))) (node (node (node (lf 4630814725) (lf 3391797) (lf 1044943975603830854) (lf 4630814725)) (node (lf 3557072901) (lf 918839882200670272) (lf 8560118002699601379364) (lf 3557072901)) (node (lf 55531042086981) (lf 6641602572536254922782) (lf 55531042086981) (lf 55531042086981)) (node (lf 1990887) (lf 963875880890449984) (lf 1990887) (lf 1990887))) (node (node (lf 95118293049483) (lf 3318163) (lf 5534689829625983565832) (lf 95118293049483)) (node (lf 1433647) (lf 117655261069379) (lf 936839990548758566) (lf 1433647)) (node (lf 1044945627757707400) (lf 963857189192777758) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 7584194605) (lf 698140414741495816) (lf 7584194605) (lf 7584194605))) (node (node (lf 86321931657349) (lf 819738699561877528) (lf 8781713103371979554824) (lf 86321931657349)) (node (lf 65424633159703) (lf 7527091320773662916632) (lf 1098986069808808004) (lf 65424633159703)) (node (lf 102762974726248130400632852) (lf 7379517380278345973806) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16443416757) (lf 137998239465486) (lf 16443416757) (lf 16443416757))) (node (node (lf 5972893705) (lf 954870333990141982) (lf 6789140490831622602772) (lf 5972893705)) (node (lf 2056383) (lf 9371720694350722990108) (lf 2056383) (lf 2056383)) (node (lf 1826971) (lf 123157382692916) (lf 1826971) (lf 1826971)) (node (lf 3187075) (lf 137999716188196) (lf 3187075) (lf 3187075)))) (node (node (node (lf 4764803079) (lf 3375425) (lf 1130533262801600592) (lf 4764803079)) (node (lf 819750800901554310) (lf 13422362659) (lf 891802892078989348) (lf 819750800901554310)) (node (lf 1630279) (lf 8264925058224903012382) (lf 1630279) (lf 1630279)) (node (lf 7852564517) (lf 8265096218100487585864) (lf 7852564517) (lf 7852564517))) (node (node (lf 25840603750407) (lf 3195245) (lf 8707601867903835865096) (lf 25840603750407)) (node (lf 1433773) (lf 7526974227183351070744) (lf 7305793459875714990136) (lf 1433773)) (node (lf 44535388872717) (lf 810742498443296812) (lf 44535388872717) (lf 44535388872717)) (node (lf 69826438324271) (lf 1044920334828765192) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 1237015) (lf 1008913529116033048) (lf 738667310608580620) (lf 1237015)) (node (lf 135801968418967) (lf 7822320290746845429784) (lf 9003083073541012045894) (lf 135801968418967)) (node (lf 48934106488855) (lf 109962840309806) (lf 48934106488855) (lf 48934106488855)) (node (lf 17114783927) (lf 1130504671472320532) (lf 17114783927) (lf 17114783927))) (node (node (lf 221203) (lf 810742495423397932) (lf 9076861015148939018260) (lf 221203)) (node (lf 4094009373) (lf 7896017197248293535772) (lf 4094009373) (lf 4094009373)) (node (lf 6241755165) (lf 7527172402059630149686) (lf 6241755165) (lf 6241755165)) (node (lf 3260681) (lf 1130534359494672422) (lf 3260681) (lf 3260681))))) (node (node (node (node (lf 155655) (lf 3391773) (lf 1130534360702631992) (lf 155655)) (node (lf 999903581552459926) (lf 1144008871808360492) (lf 8707691947592964833302) (lf 999903581552459926)) (node (lf 8523341855) (lf 9371810766343270563868) (lf 8523341855) (lf 8523341855)) (node (lf 14967038111) (lf 8265105215404137693238) (lf 14967038111) (lf 14967038111))) (node (node (lf 9740205143286557491204) (lf 3391821) (lf 1071984265065775208) (lf 9740205143286557491204)) (node (lf 11611234443) (lf 1144026468625399884) (lf 8707908128071660404772) (lf 11611234443)) (node (lf 44535120453641) (lf 7379562407478526738462) (lf 44535120453641) (lf 44535120453641)) (node (lf 7986798663) (lf 1008918474234003532) (lf 7986798663) (lf 7986798663))) (node (node (lf 14026907785) (lf 3449251) (lf 7305793433487435923464) (lf 14026907785)) (node (lf 64325255864357) (lf 7379472332187444281368) (lf 9003074058645175894072) (lf 64325255864357)) (node (lf 8707854109071898083468) (lf 9371846803936382615596) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 70926084186217) (lf 882790748511567884) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 100615985488019) (lf 963856087935901724) (lf 8781713105571002810380) (lf 100615985488019)) (node (lf 4362543129) (lf 8265105198911463276568) (lf 1108015258624950360) (lf 4362543129)) (node (lf 48934106603545) (lf 963865985285799982) (lf 48934106603545) (lf 48934106603545)) (node (lf 1711438234930479196) (lf 747682760361295894) (lf 1711438234930479196) (lf 1711438234930479196)))) (node (node (node (lf 1335443) (lf 3309863) (lf 1071964473856475204) (lf 1335443)) (node (lf 1297089473536032792) (lf 98963563241524) (lf 7305658340891777351716) (lf 1297089473536032792)) (node (lf 12953559225) (lf 123155772080156) (lf 12953559225) (lf 12953559225)) (node (lf 843877) (lf 918839884616663104) (lf 843877) (lf 843877))) (node (node (lf 13624270987) (lf 3490135) (lf 1099009161364930670) (lf 13624270987)) (node (lf 15906218155) (lf 17047249022) (lf 8707691956389057855526) (lf 15906218155)) (node (lf 128106595147973) (lf 918821192918990878) (lf 128106595147973) (lf 128106595147973)) (node (lf 15638257865) (lf 1008922872280514644) (lf 15638257865) (lf 15638257865))) (node (node (lf 46732801155093) (lf 3539327) (lf 8560226073697495678984) (lf 46732801155093)) (node (lf 134702322458773) (lf 9371729699350954491928) (lf 1044942872669519940) (lf 134702322458773)) (node (lf 16309199059) (lf 1008900882047959084) (lf 16309199059) (lf 16309199059)) (node (lf 16577880243) (lf 137998105575436) (lf 16577880243) (lf 16577880243))) (node (node (lf 1677910025) (lf 819741998096760862) (lf 9002749776382260445198) (lf 1677910025)) (node (lf 516139) (lf 8264852999531353325596) (lf 516139) (lf 516139)) (node (lf 778315) (lf 7527172400960118521908) (lf 778315) (lf 778315)) (node (lf 9408965512754617893054) (lf 828752501791981604) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 13221568645) (lf 3408183) (lf 1071965573368102982) (lf 13221568645)) (node (lf 810742502000967812) (lf 13087801408) (lf 9076626836764408348708) (lf 810742502000967812)) (node (lf 97926681079912863791333380) (lf 94568603549726) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1925315) (lf 1144019866925006912) (lf 1925315) (lf 1925315))) (node (node (lf 11610988677) (lf 3490145) (lf 666607517547266056) (lf 11610988677)) (node (lf 11142328842320922066958) (lf 1144037461594194016) (lf 1098969576328855590) (lf 11142328842320922066958)) (node (lf 5167996939) (lf 1144001175227334686) (lf 5167996939) (lf 5167996939)) (node (lf 110016382146554406048989228) (lf 1130494775062216712) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 117108257235077) (lf 900803493190197272) (lf 9003083039456151584776) (lf 117108257235077)) (node (lf 93696104703966975552176150) (lf 8264961083723387158552) (lf 9002947965552190685254) (lf 93696104703966975552176150)) (node (lf 134705007206597) (lf 7896026214343152943150) (lf 134705007206597) (lf 134705007206597)) (node (lf 69826975031351) (lf 1071941932995690510) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 101715094462613) (lf 963877533244899358) (lf 738671708655091732) (lf 101715094462613)) (node (lf 1400987) (lf 7527055294175667142684) (lf 1400987) (lf 1400987)) (node (lf 2056395) (lf 9371900851529957670964) (lf 2056395) (lf 2056395)) (node (lf 3285391) (lf 1130511269750145062) (lf 3285391) (lf 3285391)))) (node (node (node (lf 2617434119) (lf 3547567) (lf 114359612211280) (lf 2617434119)) (node (lf 8486322024707295297670) (lf 954873077803057219) (lf 9002902910864219226148) (lf 8486322024707295297670)) (node (lf 98531217821732469624815622) (lf 7084360459103108497438) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15638241477) (lf 9371909869724328706120) (lf 15638241477) (lf 15638241477))) (node (node (lf 1215997190170861574) (lf 3244399) (lf 7305658325498614562824) (lf 1215997190170861574)) (node (lf 1466419) (lf 702645112269930520) (lf 9002893914660080746552) (lf 1466419)) (node (lf 100344237589254090412032012) (lf 100067101294636) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 13503521126143666995246) (lf 1071941932593037320) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 30238650327059) (lf 734173611149213724) (lf 9076536751577721241612) (lf 30238650327059)) (node (lf 7010591510958326464662) (lf 9371846792941266337816) (lf 1062963868517204048) (lf 7010591510958326464662)) (node (lf 103366625961301253300994070) (lf 9371846805035894243374) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 140204310192311) (lf 1130512368053829652) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 1269899) (lf 864785690951942188) (lf 6125057705276382412822) (lf 1269899)) (node (lf 12953559213) (lf 7084369465202851627036) (lf 12953559213) (lf 12953559213)) (node (lf 15101304989) (lf 8265042165009354391606) (lf 15101304989) (lf 15101304989)) (node (lf 3244301) (lf 91269868027942) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 1106053) (lf 3522845) (lf 101165472677944) (lf 1106053)) (node (lf 4362330141) (lf 1008901980485607470) (lf 8781532967083465801750) (lf 4362330141)) (node (lf 17114341567) (lf 7896107269240841109532) (lf 17114341567) (lf 17114341567)) (node (lf 8657838175) (lf 9371954895824997842998) (lf 8657838175) (lf 8657838175))) (node (node (lf 10268778629) (lf 3178833) (lf 1108013062084804712) (lf 10268778629)) (node (lf 8633859947400709554314) (lf 14362632278) (lf 1044925282094219300) (lf 8633859947400709554314)) (node (lf 48933703852101) (lf 7896071241543333707806) (lf 48933703852101) (lf 48933703852101)) (node (lf 16577798375) (lf 123159530176596) (lf 16577798375) (lf 16577798375))) (node (node (lf 1204243) (lf 3391869) (lf 8707745983091911983112) (lf 1204243)) (node (lf 93091568025198314593337380) (lf 7895981166252251250712) (lf 1098979472739041336) (lf 93091568025198314593337380)) (node (lf 62128917192781) (lf 8265060173910305767468) (lf 62128917192781) (lf 62128917192781)) (node (lf 111225898279995991999184976) (lf 936833944040112140) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 118209782210711) (lf 89620667564060) (lf 6051198666989325418510) (lf 118209782210711)) (node (lf 106115288719513) (lf 9371954879332323426328) (lf 8781713156148537688168) (lf 106115288719513)) (node (lf 53332287332425) (lf 1144009971320356910) (lf 53332287332425) (lf 53332287332425)) (node (lf 1711431637323710524) (lf 891797948437413910) (lf 1711431637323710524) (lf 1711431637323710524)))) (node (node (node (lf 872488965) (lf 3440941) (lf 1107993270875504708) (lf 872488965)) (node (lf 417827) (lf 918834384642531382) (lf 8707610890496253411364) (lf 417827)) (node (lf 614467) (lf 954848890426392604) (lf 614467) (lf 614467)) (node (lf 942147) (lf 123158187999296) (lf 942147) (lf 942147))) (node (node (lf 42334217805837) (lf 3277145) (lf 138004682244206) (lf 42334217805837)) (node (lf 15906218149) (lf 1008922871206674499) (lf 8781532975879558823974) (lf 15906218149)) (node (lf 128106595147913) (lf 123155906297886) (lf 128106595147913) (lf 128106595147913)) (node (lf 7449976939) (lf 9371954913417183887446) (lf 7449976939) (lf 7449976939))) (node (node (lf 83418980840614172431630340) (lf 878287699444989976) (lf 1062924286098604040) (lf 83418980840614172431630340)) (node (lf 9002839869819446395028) (lf 7527082313574408159256) (lf 107760730177604) (lf 9002839869819446395028)) (node (lf 1744981) (lf 7379508373079091216430) (lf 1744981) (lf 1744981)) (node (lf 7852679221) (lf 747682759824424974) (lf 7852679221) (lf 7852679221))) (node (node (lf 48929945346057) (lf 900806791725080606) (lf 882783598196326414) (lf 48929945346057)) (node (lf 1564861) (lf 7084324429206577840156) (lf 1564861) (lf 1564861)) (node (lf 1827037) (lf 9371846808334429126708) (lf 1827037) (lf 1827037)) (node (lf 70927023743073) (lf 936838892849070116) (lf 70927023743073) (lf 70927023743073)))) (node (node (node (lf 11074183301) (lf 3522871) (lf 1130538759688732742) (lf 11074183301)) (node (lf 8412526040113556504708) (lf 1008911876090257472) (lf 882795692824231972) (lf 8412526040113556504708)) (node (lf 112713432342661) (lf 774706004842872862) (lf 112713432342661) (lf 112713432342661)) (node (lf 8929278100447367282850) (lf 918844282663174216) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 13758734477) (lf 3195235) (lf 675614716802023432) (lf 13758734477)) (node (lf 12819226791) (lf 139651063988336) (lf 9003056034351061729318) (lf 12819226791)) (node (lf 1053954476615417994) (lf 95669054717996) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 130307833036972) (lf 1130511267736879112) (lf 130307833036972) (lf 130307833036972))) (node (node (lf 117110136348821) (lf 10201096216) (lf 6051207673089068548108) (lf 117110136348821)) (node (lf 135802102669491) (lf 105563317338136) (lf 108860241805382) (lf 135802102669491)) (node (lf 990909030104334484) (lf 7379562416274619760686) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 13798700558169410289718) (lf 1107970730014720014) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 84122707067016) (lf 86868935073822) (lf 9076536755975767752724) (lf 84122707067016)) (node (lf 1548349) (lf 8264925057125391384604) (lf 1548349) (lf 1548349)) (node (lf 6510321749) (lf 1144013269855240244) (lf 6510321749) (lf 6510321749)) (node (lf 3350935) (lf 1130517866820010022) (lf 3350935) (lf 3350935)))) (node (node (node (lf 10134560903) (lf 3260741) (lf 129752774836312) (lf 10134560903)) (node (lf 3825524745) (lf 1144024264971190339) (lf 8560226089090658467876) (lf 3825524745)) (node (lf 1035945575462789314) (lf 7822230222052832739358) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 15906676901) (lf 116561923440716) (lf 15906676901) (lf 15906676901))) (node (node (lf 10671480967) (lf 3408241) (lf 8707610875103090622472) (lf 10671480967)) (node (lf 12282405043) (lf 6641539518842936737816) (lf 8707755016679445807160) (lf 12282405043)) (node (lf 100344827939109294114897932) (lf 105564659515436) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 139654017663206) (lf 1107970729612066824) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 84023517546404981246148614) (lf 878296495806578716) (lf 9002839847275296391180) (lf 84023517546404981246148614)) (node (lf 9076653869361651826838) (lf 8265060162915189489688) (lf 8707908152260916215888) (lf 9076653869361651826838)) (node (lf 135804116164807) (lf 8265060175009817395246) (lf 135804116164807) (lf 135804116164807)) (node (lf 16577798329) (lf 137998642118676) (lf 16577798329) (lf 16577798329))) (node (node (lf 103914386137229) (lf 11544059948) (lf 7674584207470803320854) (lf 103914386137229)) (node (lf 12684992669) (lf 7822239228152575868956) (lf 12684992669) (lf 12684992669)) (node (lf 1008927826794610844) (lf 7896125297933001785398) (lf 1008927826794610844) (lf 1008927826794610844)) (node (lf 3211535) (lf 891813891691561016) (lf 3211535) (lf 3211535))))) (node (node (node (node (lf 1597573) (lf 3244321) (lf 1130517868833275972) (lf 1597573)) (node (lf 6510092319) (lf 918833290969448500) (lf 1062931982679998486) (lf 6510092319)) (node (lf 12819226783) (lf 112160655638556) (lf 12819226783) (lf 12819226783)) (node (lf 8657838161) (lf 7896107289032050409536) (lf 8657838161) (lf 8657838161))) (node (node (lf 900803497552822404) (lf 3391829) (lf 1071986464089030764) (lf 900803497552822404)) (node (lf 11068316684945203691532) (lf 15033172035) (lf 1062939680603734052) (lf 11068316684945203691532)) (node (lf 48933166948361) (lf 7527172388865490616350) (lf 48933166948361) (lf 48933166948361)) (node (lf 16040911047) (lf 14362214486) (lf 16040911047) (lf 16040911047))) (node (node (lf 12013707411) (lf 3506557) (lf 7674737322161552801800) (lf 12013707411)) (node (lf 99517816152213) (lf 7084333434206809341976) (lf 8707755023276515573828) (lf 99517816152213)) (node (lf 1513271053890756680) (lf 123156845821996) (lf 1513271053890756680) (lf 1513271053890756680)) (node (lf 13577380161132323209296) (lf 1044920335097200652) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 7896026202252887867526) (lf 774708756708950046) (lf 6789140487533087719438) (lf 7896026202252887867526)) (node (lf 12953526453) (lf 6641539521041959993372) (lf 1071986462277091436) (lf 12953526453)) (node (lf 12691792317210438565960) (lf 819754095744565300) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 14093889002893308837950) (lf 1062934734277804054) (lf 14093889002893308837950) (lf 14093889002893308837950)))) (node (node (node (lf 1409392645) (lf 3408175) (lf 1130517868967493702) (lf 1409392645)) (node (lf 1466531) (lf 1008906378532118582) (lf 7231952429390097743908) (lf 1466531)) (node (lf 1663171) (lf 9371909845535072895004) (lf 1663171) (lf 1663171)) (node (lf 1990885) (lf 8265096213702441074752) (lf 1990885) (lf 1990885))) (node (node (lf 9887797121271134789636) (lf 3391835) (lf 138005219115126) (lf 9887797121271134789636)) (node (lf 103915460010125) (lf 1144030862041055299) (lf 9002902911963730853926) (lf 103915460010125)) (node (lf 128107132035209) (lf 8265096195010743402526) (lf 128107132035209) (lf 128107132035209)) (node (lf 16040943787) (lf 1130480481410842632) (lf 16040943787) (lf 16040943787))) (node (node (lf 117108257235091) (lf 774708756306296856) (lf 8707908112678497615880) (lf 117108257235091)) (node (lf 31339772698647) (lf 8264952076524132401176) (lf 9076861041537218084932) (lf 31339772698647)) (node (lf 64327403610133) (lf 8264952088618760306734) (lf 64327403610133) (lf 64327403610133)) (node (lf 16443662549) (lf 891797947900542990) (lf 16443662549) (lf 16443662549))) (node (node (lf 5972893717) (lf 10603749406) (lf 1071934785230585870) (lf 5972893717)) (node (lf 2056381) (lf 7822194192156302082076) (lf 2056381) (lf 2056381)) (node (lf 1810587) (lf 918833287546896436) (lf 1810587) (lf 1810587)) (node (lf 8657969217) (lf 1062939682415673380) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 1105927) (lf 3473723) (lf 138002668650576) (lf 1105927)) (node (lf 6912663591) (lf 1144019869408149568) (lf 9002893903664964468772) (lf 6912663591)) (node (lf 7822338331541218279556) (lf 7527055295275178770462) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7047258181) (lf 123158724870216) (lf 7047258181) (lf 7047258181))) (node (node (lf 112711552966797) (lf 3211625) (lf 6789140484234552836104) (lf 112711552966797)) (node (lf 131403384971407) (lf 6641530511643681980440) (lf 9076861025044543668262) (lf 131403384971407)) (node (lf 59928551710789) (lf 7084360466799689891884) (lf 59928551710789) (lf 59928551710789)) (node (lf 62129856929839) (lf 1130517864806744072) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 7822230220957885309074) (lf 963859940656201752) (lf 6789140486433576091660) (lf 7822230220957885309074)) (node (lf 101717107859607) (lf 864774698855563288) (lf 8781713137456840015942) (lf 101717107859607)) (node (lf 1098999269653250196) (lf 8265006131814288850990) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 16577880279) (lf 738675560972320788) (lf 16577880279) (lf 16577880279))) (node (node (lf 101165338624136) (lf 1144001175226703902) (lf 828743701202665492) (lf 101165338624136)) (node (lf 532541) (lf 7379508363183486566428) (lf 532541) (lf 532541)) (node (lf 6241820749) (lf 7822284278442500816950) (lf 6241820749) (lf 6241820749)) (node (lf 3514795) (lf 1130531060959739942) (lf 3514795) (lf 3514795)))) (node (node (node (lf 11208351879) (lf 3211591) (lf 134150821412952) (lf 11208351879)) (node (lf 7046897701) (lf 954875276826345539) (lf 9076734923155465437220) (lf 7046897701)) (node (lf 1035945575395639430) (lf 9371756724247253647390) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1892455) (lf 139651667968076) (lf 1892455) (lf 1892455))) (node (node (lf 96217938911367) (lf 3277173) (lf 7231952413996934955016) (lf 96217938911367)) (node (lf 16308953267) (lf 86871619387416) (lf 9002947957855609290808) (lf 16308953267)) (node (lf 114912724033677) (lf 864785693971841068) (lf 114912724033677) (lf 114912724033677)) (node (lf 139654017630382) (lf 698139315498287116) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 100615582834835) (lf 864776894858919964) (lf 882782501369053196) (lf 100615582834835)) (node (lf 3825655861) (lf 117657945423896) (lf 9076861048134287851600) (lf 3825655861)) (node (lf 1108007568553951430) (lf 117659421818926) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 16510779576) (lf 1130533258775068692) (lf 16510779576) (lf 16510779576))) (node (node (lf 990895282651873420) (lf 963864889196724268) (lf 8781388851895389683734) (lf 990895282651873420)) (node (lf 4362592303) (lf 9371765730346996776988) (lf 4362592303) (lf 4362592303)) (node (lf 6510338079) (lf 116560447045686) (lf 6510338079) (lf 6510338079)) (node (lf 3391763) (lf 101160975794203) (lf 3391763) (lf 3391763)))))) (node (node (node (node (node (lf 90117) (lf 3277079) (lf 1062950677531951160) (lf 90117)) (node (lf 86441664369572064459407374) (lf 94565516730412) (lf 8707610882799672016918) (lf 86441664369572064459407374)) (node (lf 8523341879) (lf 7896071240443822080028) (lf 8523341879) (lf 8523341879)) (node (lf 17114603743) (lf 7896161326730020814902) (lf 17114603743) (lf 17114603743))) (node (node (lf 7305658333200028598407) (lf 3375433) (lf 16845373528) (lf 7305658333200028598407)) (node (lf 3154485291) (lf 112157702848579) (lf 1098968476817227812) (lf 3154485291)) (node (lf 40136939708425) (lf 8264961087021922041886) (lf 40136939708425) (lf 40136939708425)) (node (lf 7986864231) (lf 8265105227498765598796) (lf 7986864231) (lf 7986864231))) (node (node (lf 14026924169) (lf 3277175) (lf 8707691939896383438856) (lf 14026924169)) (node (lf 29140480991253) (lf 9371657641756916432920) (lf 8707908139066776682552) (lf 29140480991253)) (node (lf 8707800064226900869260) (lf 7896107278036934131756) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 70926084202601) (lf 1130494775330652172) (lf 70926084202601) (lf 70926084202601))) (node (node (lf 100615582834823) (lf 10469531676) (lf 1062926485121859596) (lf 100615582834823)) (node (lf 4362543157) (lf 8265096191712208519192) (lf 1071984262045827160) (lf 4362543157)) (node (lf 9076798001593970114710) (lf 8265096203806836424750) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2056435) (lf 1130538756333289492) (lf 2056435) (lf 2056435)))) (node (node (node (lf 1204363) (lf 3162407) (lf 1130531062973005892) (lf 1204363)) (node (lf 1297071879068287000) (lf 963869282075697204) (lf 1071939183277096982) (lf 1297071879068287000)) (node (lf 8657575993) (lf 9371864809538799108124) (lf 8657575993) (lf 8657575993)) (node (lf 123709958095056) (lf 7822338327135587500096) (lf 123709958095056) (lf 123709958095056))) (node (node (lf 11476770955) (lf 3408215) (lf 1130538762238869612) (lf 11476770955)) (node (lf 11068532865973856010252) (lf 17046683683) (lf 7674674288259443916838) (lf 11068532865973856010252)) (node (lf 57730333745161) (lf 7822338308443889827870) (lf 57730333745161) (lf 57730333745161)) (node (lf 1908841) (lf 8265105231896812109908) (lf 1908841) (lf 1908841))) (node (node (lf 1220629) (lf 3441023) (lf 9002902895471056437256) (lf 1220629)) (node (lf 134702591025301) (lf 7895990173451506008088) (lf 8707800059272789360708) (lf 134702591025301)) (node (lf 123159329734856) (lf 8265105209906579554348) (lf 123159329734856) (lf 123159329734856)) (node (lf 16443662547) (lf 1098963530625744908) (lf 16443662547) (lf 16443662547))) (node (node (lf 13745439023113) (lf 810737553727979550) (lf 8560027918612425900046) (lf 13745439023113)) (node (lf 499755) (lf 86871887822876) (lf 499755) (lf 499755)) (node (lf 761931) (lf 8265006135112823734324) (lf 761931) (lf 761931)) (node (lf 1148555360443678910) (lf 85222218530838) (lf 1148555360443678910) (lf 1148555360443678910)))) (node (node (node (lf 9463472261) (lf 3424565) (lf 1130531063107223622) (lf 9463472261)) (node (lf 88255274414894044026257412) (lf 918841539252813888) (lf 8707691955289546227748) (lf 88255274414894044026257412)) (node (lf 46734412128261) (lf 6715389548831227346974) (lf 46734412128261) (lf 46734412128261)) (node (lf 1892547) (lf 9371909865326282195008) (lf 1892547) (lf 1892547))) (node (node (lf 112710479093899) (lf 3375457) (lf 6051198663690790535176) (lf 112710479093899)) (node (lf 61026049777679) (lf 1144031961552699459) (lf 1044926379995103270) (lf 61026049777679)) (node (lf 1044949476249747592) (lf 9371909846634584522782) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 62129722466349) (lf 1130485978969063432) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 99516339658901) (lf 864780748853870616) (lf 9003074032256896827400) (lf 99516339658901)) (node (lf 93694038668630720082395158) (lf 100065759117336) (lf 936857580050448454) (lf 93694038668630720082395158)) (node (lf 102762974726246480931749908) (lf 7527091332868290822190) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 1103514964915290292) (lf 1044920335231418382) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 5973155865) (lf 963857187447529502) (lf 7231862348601457147924) (lf 5973155865)) (node (lf 1466539) (lf 6641611578635998052380) (lf 1466539) (lf 1466539)) (node (lf 1728715) (lf 12080513076) (lf 1728715) (lf 1728715)) (node (lf 3195139) (lf 828753601303609382) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1543626759) (lf 3408193) (lf 1130534362313244752) (lf 1543626759)) (node (lf 1035927981531652258) (lf 13423108168) (lf 8560181053094384680996) (lf 1035927981531652258)) (node (lf 12027736550504451858498) (lf 783713204097630238) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 6778560549) (lf 954873079682203720) (lf 6778560549) (lf 6778560549))) (node (node (lf 9961448981879698046982) (lf 3244397) (lf 9002749773083725561864) (lf 9961448981879698046982)) (node (lf 1581231) (lf 85772107743256) (lf 882806687940509752) (lf 1581231)) (node (lf 59928820162573) (lf 7084369473998944649260) (lf 59928820162573) (lf 59928820162573)) (node (lf 69826438291503) (lf 1130531058946473992) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 30238650343447) (lf 89620399128600) (lf 8560027917512914272268) (lf 30238650343447)) (node (lf 105015642742935) (lf 7896107267041817853976) (lf 1071965571556163654) (lf 105015642742935)) (node (lf 65426915254295) (lf 7896107279136445759534) (lf 65426915254295) (lf 65426915254295)) (node (lf 16577781975) (lf 882790749048438804) (lf 16577781975) (lf 16577781975))) (node (node (lf 1286299) (lf 819749701120606252) (lf 1062930884510711828) (lf 1286299)) (node (lf 499757) (lf 8264952078723155656732) (lf 499757) (lf 499757)) (node (lf 761885) (lf 109963377180726) (lf 761885) (lf 761885)) (node (lf 3326217) (lf 1098969578946330662) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 548871) (lf 3440925) (lf 1130537659237564472) (lf 548871)) (node (lf 999903581552459918) (lf 864786790463569966) (lf 8781478923887937257494) (lf 999903581552459918)) (node (lf 12953575607) (lf 7527172387765978988572) (lf 12953575607) (lf 12953575607)) (node (lf 17114587295) (lf 963870383332311094) (lf 17114587295) (lf 17114587295))) (node (node (lf 10268778631) (lf 3440973) (lf 1130534363923857512) (lf 10268778631)) (node (lf 15772000427) (lf 14228414548) (lf 8781695104366632828964) (lf 15772000427)) (node (lf 57730333745223) (lf 7527136360068471586846) (lf 57730333745223) (lf 57730333745223)) (node (lf 7986798631) (lf 9371954907919625748556) (lf 7986798631) (lf 7986798631))) (node (node (lf 1712269) (lf 3187075) (lf 7674728314962298044424) (lf 1712269)) (node (lf 64325255864341) (lf 7527046284777389129752) (lf 9076861034940148318264) (lf 64325255864341)) (node (lf 1712209) (lf 112161729380396) (lf 1712209) (lf 1712209)) (node (lf 62129722695761) (lf 1130511268005314572) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 118208171532435) (lf 963856087936163868) (lf 9076861010750892507148) (lf 118208171532435)) (node (lf 106115288719541) (lf 963853890657894424) (lf 129750962896984) (lf 106115288719541)) (node (lf 53332287348809) (lf 9371909855430677545006) (lf 53332287348809) (lf 53332287348809)) (node (lf 1711438234930479164) (lf 828747553654112278) (lf 1711438234930479164) (lf 1711438234930479164)))) (node (node (node (lf 1597587) (lf 3457321) (lf 1130534361507938372) (lf 1597587)) (node (lf 303139) (lf 1144013269854871604) (lf 7674593222366639472676) (lf 303139)) (node (lf 106115624304824) (lf 10469900316) (lf 106115624304824) (lf 106115624304824)) (node (lf 876645) (lf 9371864829330008408128) (lf 876645) (lf 876645))) (node (node (lf 7453250302387237781643) (lf 3539287) (lf 1130537662861443182) (lf 7453250302387237781643)) (node (lf 130303739125925) (lf 963886874261880867) (lf 828753599491670054) (lf 130303739125925)) (node (lf 110514274869385) (lf 9371864810638310735902) (lf 110514274869385) (lf 110514274869385)) (node (lf 15638241481) (lf 9371954912317672259668) (lf 15638241481) (lf 15638241481))) (node (node (lf 46732801187861) (lf 1597475) (lf 8781587002582412951560) (lf 46732801187861)) (node (lf 6936804533563976614036) (lf 6715425574329711493144) (lf 1062957271447437380) (lf 6936804533563976614036)) (node (lf 14295916691) (lf 9371954890327439704108) (lf 14295916691) (lf 14295916691)) (node (lf 9224480056519836713138) (lf 698139315632504846) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 3825410071) (lf 864780749256523806) (lf 9076536752677232869390) (lf 3825410071)) (node (lf 516123) (lf 711654510547943452) (lf 516123) (lf 516123)) (node (lf 778267) (lf 109963242962996) (lf 778267) (lf 778267)) (node (lf 8658083953) (lf 882795697320525860) (lf 8658083953) (lf 8658083953)))) (node (node (node (lf 10000375941) (lf 3424567) (lf 1130534361642156102) (lf 10000375941)) (node (lf 1026919682631049378) (lf 954868679756505152) (lf 828752499980042276) (lf 1026919682631049378)) (node (lf 97926681115941660810297348) (lf 7822194193255813709854) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1925283) (lf 112163608428616) (lf 1925283) (lf 1925283))) (node (node (lf 13758472325) (lf 3514795) (lf 8559955857719852957704) (lf 13758472325)) (node (lf 11142328850567594852366) (lf 1144037463741677664) (lf 91268055760934) (lf 11142328850567594852366)) (node (lf 12175328511995280900106) (lf 6715398563727063498796) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 130307833233612) (lf 828747552714588168) (lf 130307833233612) (lf 130307833233612))) (node (node (lf 117110136316053) (lf 918823944382414872) (lf 1071931486695702536) (lf 117110136316053)) (node (lf 93696104730989123407757334) (lf 819738702581776408) (lf 936857582734803014) (lf 93696104730989123407757334)) (node (lf 121510330671253) (lf 8264961095818015064110) (lf 121510330671253) (lf 121510330671253)) (node (lf 65427854778423) (lf 1130534357884059662) (lf 65427854778423) (lf 65427854778423))) (node (node (lf 101715094462601) (lf 1008895937332641822) (lf 8560027921910960783380) (lf 101715094462601)) (node (lf 2056363) (lf 95667980976156) (lf 2056363) (lf 2056363)) (node (lf 1663131) (lf 963869283820683316) (lf 1663131) (lf 1663131)) (node (lf 3293443) (lf 891803996086911014) (lf 3293443) (lf 3293443)))) (node (node (node (lf 4764917767) (lf 3178821) (lf 138002668978256) (lf 4764917767)) (node (lf 3825524773) (lf 963880277192015907) (lf 9076689887159191650340) (lf 3825524773)) (node (lf 12027736550504384708614) (lf 7379508364282998194206) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 15638241445) (lf 1008916275210747976) (lf 15638241445) (lf 15638241445))) (node (node (lf 9961448981879698046982) (lf 3285391) (lf 7674593206973476683784) (lf 9961448981879698046982)) (node (lf 3691421747) (lf 9371648634557661675544) (lf 882806690624864312) (lf 3691421747)) (node (lf 100344827885064449117683724) (lf 8264961094718503436332) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 13503584176538450182190) (lf 1130534357481406472) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 47832447049751) (lf 711654507528044572) (lf 738667313292935180) (lf 47832447049751)) (node (lf 9076653869361651925158) (lf 112160387203096) (lf 1071971067906162768) (lf 9076653869361651925158)) (node (lf 103367511432038939215151126) (lf 112161863598126) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 9372058511608756486326) (lf 936833944576983060) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 1286173) (lf 918828892922937388) (lf 6789140491931134230550) (lf 1286173)) (node (lf 12953559197) (lf 7379517370382741323804) (lf 12953559197) (lf 12953559197)) (node (lf 14832804045) (lf 900819988549009462) (lf 14832804045) (lf 14832804045)) (node (lf 3260685) (lf 137999850405926) (lf 3260685) (lf 3260685))))) (node (node (node (node (lf 1138821) (lf 3359007) (lf 138001058365496) (lf 1138821)) (node (lf 6509813789) (lf 1144009973803499566) (lf 882787998927192086) (lf 6509813789)) (node (lf 12819292335) (lf 8265042150715703230492) (lf 12819292335) (lf 12819292335)) (node (lf 70925010280529) (lf 1144014369366868022) (lf 70925010280529) (lf 70925010280529))) (node (node (lf 13490004101) (lf 3244369) (lf 1130538761970434152) (lf 13490004101)) (node (lf 1417261) (lf 14362001475) (lf 8781713118765142343716) (lf 1417261)) (node (lf 57729796874309) (lf 8265006123018195828766) (lf 57729796874309) (lf 57729796874309)) (node (lf 15638257863) (lf 14227996756) (lf 15638257863) (lf 15638257863))) (node (node (lf 1543675923) (lf 3416479) (lf 8781532959386884407304) (lf 1543675923)) (node (lf 93091568025198314593337364) (lf 8264916047727113371672) (lf 7674737355146901635140) (lf 93091568025198314593337364)) (node (lf 62128917192777) (lf 9371864818334892130348) (lf 62128917192777) (lf 62128917192777)) (node (lf 13577380161132323242088) (lf 1130517865075179532) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 6715326495144419672198) (lf 85769423708188) (lf 6051207674188580175886) (lf 6715326495144419672198)) (node (lf 12953526455) (lf 1143997876692451352) (lf 9076861061328427384936) (lf 12953526455)) (node (lf 53332287332377) (lf 7379517383576880857140) (lf 53332287332377) (lf 53332287332377)) (node (lf 2089087) (lf 1130517865746268182) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1409359877) (lf 3457325) (lf 1130538759554515012) (lf 1409359877)) (node (lf 1351843) (lf 12214362166) (lf 9002758795676143108132) (lf 1351843)) (node (lf 680003) (lf 9371900838335818137628) (lf 680003) (lf 680003)) (node (lf 106994141370981130044981282) (lf 12885819456) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 9887652997285959254020) (lf 3293529) (lf 1130538762775740532) (lf 9887652997285959254020)) (node (lf 12684992653) (lf 116559172206676) (lf 9002893904764476096550) (lf 12684992653)) (node (lf 128107132035269) (lf 10604118046) (lf 128107132035269) (lf 128107132035269)) (node (lf 16040960235) (lf 1144031961552912470) (lf 16040960235) (lf 16040960235))) (node (node (lf 83418980840616371656237060) (lf 734173610880778264) (lf 1071931485487562760) (lf 83418980840616371656237060)) (node (lf 9002857884217955877012) (lf 98966247473176) (lf 8707908145663846449220) (lf 9002857884217955877012)) (node (lf 48933972369477) (lf 7527082325669036064814) (lf 48933972369477) (lf 48933972369477)) (node (lf 7852564565) (lf 828747553117241358) (lf 7852564565) (lf 7852564565))) (node (node (lf 48932092846103) (lf 918821190502998046) (lf 882783600880680974) (lf 48932092846103)) (node (lf 1548467) (lf 7379472334386467536924) (lf 1548467) (lf 1548467)) (node (lf 1810643) (lf 112162266251316) (lf 1810643) (lf 1810643)) (node (lf 70927023743041) (lf 1130517866685792292) (lf 70927023743041) (lf 70927023743041)))) (node (node (node (lf 13221666949) (lf 3359035) (lf 108862054072390) (lf 13221666949)) (node (lf 1368103) (lf 1008913531800387648) (lf 8560172045895129923620) (lf 1368103)) (node (lf 117111478853765) (lf 9371720695450234617886) (lf 117111478853765) (lf 117111478853765)) (node (lf 1876069) (lf 9371864833728054919240) (lf 1876069) (lf 1876069))) (node (node (lf 95118293049477) (lf 3228003) (lf 8707538817509052563464) (lf 95118293049477)) (node (lf 11745419407) (lf 5829873772398985314328) (lf 1044926381605847078) (lf 11745419407)) (node (lf 1679437) (lf 7895990184446622285868) (lf 1679437) (lf 1679437)) (node (lf 130307430383788) (lf 891797947497889800) (lf 130307430383788) (lf 130307430383788))) (node (node (lf 117110136283269) (lf 13087473688) (lf 6789077436038792790028) (lf 117110136283269)) (node (lf 105015777091751) (lf 7822284261949826400280) (lf 8707908146763358076998) (lf 105015777091751)) (node (lf 1098999269653364884) (lf 7527136368864564609070) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 13798732086115580952630) (lf 85221681659918) (lf 13798732086115580952630) (lf 13798732086115580952630))) (node (node (lf 101165338640532) (lf 89620801781790) (lf 738671711339446292) (lf 101165338640532)) (node (lf 4362575925) (lf 783712104586002460) (lf 4362575925) (lf 4362575925)) (node (lf 6510321741) (lf 7379562420672666271798) (lf 6510321741) (lf 6510321741)) (node (lf 3416479) (lf 91269867700262) (lf 3416479) (lf 3416479)))) (node (node (node (lf 11208302727) (lf 3293509) (lf 138004547862616) (lf 11208302727)) (node (lf 7046897703) (lf 13691543628) (lf 8707800041680603316260) (lf 7046897703)) (node (lf 963880284776317062) (lf 7896017198347805163550) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 16443547845) (lf 117661435084876) (lf 16443547845) (lf 16443547845))) (node (node (lf 11745222791) (lf 3457393) (lf 8781397851398063046664) (lf 11745222791)) (node (lf 12148170899) (lf 7084261376612771282968) (lf 9002902921859335503928) (lf 12148170899)) (node (lf 130305886871749) (lf 7822284272944942678060) (lf 130305886871749) (lf 130305886871749)) (node (lf 1144045712696983726) (lf 1130538755527983112) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 84023517546408279848181766) (lf 810733699330375708) (lf 828739305840508940) (lf 84023517546408279848181766)) (node (lf 9076653868811560468630) (lf 918817894384107544) (lf 1044949471350030416) (lf 9076653868811560468630)) (node (lf 135804653068487) (lf 918829989012013102) (lf 135804653068487) (lf 135804653068487)) (node (lf 16443580601) (lf 1044920335634071572) (lf 16443580601) (lf 16443580601))) (node (node (lf 846763051944411276) (lf 11543273516) (lf 738672808166719510) (lf 846763051944411276)) (node (lf 864795044384964764) (lf 7896026204447548293148) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 1826911) (lf 8265060179407863906358) (lf 1826911) (lf 1826911)) (node (lf 3244303) (lf 1130512370469748792) (lf 3244303) (lf 3244303))))) (node (node (node (node (lf 1138823) (lf 3277089) (lf 107758045659163) (lf 1138823)) (node (lf 4362313753) (lf 918833285130903604) (lf 8707908120375079010326) (lf 4362313753)) (node (lf 17114325167) (lf 7822338307344378200092) (lf 17114325167) (lf 17114325167)) (node (lf 106390194929471084095537232) (lf 8265042170506912530496) (lf 106390194929471084095537232) (lf 106390194929471084095537232))) (node (node (lf 1138699) (lf 3424597) (lf 1130534364192292972) (lf 1138699)) (node (lf 11068532865973856059428) (lf 15033983072) (lf 9076870031144286797860) (lf 11068532865973856059428)) (node (lf 57729259970569) (lf 109961766567966) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040911015) (lf 139652339056726) (lf 16040911015) (lf 16040911015))) (node (node (lf 14161191059) (lf 3539325) (lf 891787498916200456) (lf 14161191059)) (node (lf 134702322573461) (lf 7379481339386699038744) (lf 8781541999571487998020) (lf 134702322573461)) (node (lf 12396716473473078755400) (lf 11543642156) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 13577380161132188991568) (lf 1130531059214909452) (lf 13577380161132188991568) (lf 13577380161132188991568))) (node (node (lf 7896026205551489900678) (lf 774706001822973982) (lf 7231862345302922264590) (lf 7896026205551489900678)) (node (lf 12416622745) (lf 6715326497336932417564) (lf 9076897092324469669996) (lf 12416622745)) (node (lf 12691760790363645214744) (lf 7527136372163099492404) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 14093889002892771967038) (lf 1130533258909286422) (lf 14093889002892771967038) (lf 14093889002892771967038)))) (node (node (node (lf 2483134469) (lf 3440943) (lf 108857557303323) (lf 2483134469)) (node (lf 1351717) (lf 100066497790006) (lf 7305739405685070168100) (lf 1351717)) (node (lf 1728707) (lf 1008892085954936860) (lf 1728707) (lf 1728707)) (node (lf 1876163) (lf 954868681635692608) (lf 1876163) (lf 1876163))) (node (node (lf 10537246859) (lf 3440987) (lf 8707493781512778776584) (lf 10537246859)) (node (lf 130304812884133) (lf 1144030866671910996) (lf 891803994274971686) (lf 130304812884133)) (node (lf 1044949476249747652) (lf 954849989938020382) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 1941613) (lf 698136016694919176) (lf 1941613) (lf 1941613))) (node (node (lf 99516339626131) (lf 774702703288090648) (lf 8781695088973470040072) (lf 99516339626131)) (node (lf 65424767508519) (lf 810731503327019032) (lf 1062957272789778500) (lf 65424767508519)) (node (lf 64327135043605) (lf 810743597954924590) (lf 64327135043605) (lf 64327135043605)) (node (lf 16443662517) (lf 936833944174329870) (lf 16443662517) (lf 16443662517))) (node (node (lf 48929945329673) (lf 13087522846) (lf 6051207677487115059220) (lf 48929945329673)) (node (lf 1564851) (lf 7895981168451274506268) (lf 1564851) (lf 1564851)) (node (lf 1827027) (lf 9371864822732938641460) (lf 1827027) (lf 1827027)) (node (lf 8657838145) (lf 1071946881670430756) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 1006706695) (lf 3506491) (lf 1044949473161969744) (lf 1006706695)) (node (lf 88859811120685952352403462) (lf 1144019866924638272) (lf 9076680879959936892964) (lf 88859811120685952352403462)) (node (lf 8412634141899923931268) (lf 95668115193886) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7852630117) (lf 13422690376) (lf 7852630117) (lf 7852630117))) (node (node (lf 7527046286980775231620) (lf 3228009) (lf 7674584199774221926408) (lf 7527046286980775231620)) (node (lf 131403384938639) (lf 6715317487938654404632) (lf 1062940780115361830) (lf 131403384938639)) (node (lf 42336231399437) (lf 7379508371979579588652) (lf 42336231399437) (lf 42336231399437)) (node (lf 69826572574823) (lf 74772696489992) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 7822230218758660702340) (lf 963853888912908312) (lf 7231862344203410636812) (lf 7822230218758660702340)) (node (lf 135802102669479) (lf 9371810764144247308312) (lf 9003074066341757288518) (lf 135802102669479)) (node (lf 1761367) (lf 864786793483468846) (lf 1761367) (lf 1761367)) (node (lf 16577880247) (lf 747682760227078164) (lf 16577880247) (lf 16577880247))) (node (node (lf 1269787) (lf 1144003926154002462) (lf 8781478922788425629716) (lf 1269787)) (node (lf 4094074925) (lf 7527082315773431414812) (lf 4094074925) (lf 4094074925)) (node (lf 761941) (lf 8265006136212335362102) (lf 761941) (lf 761941)) (node (lf 3547567) (lf 1062940781927301158) (lf 3547567) (lf 3547567)))) (node (node (node (lf 13355835527) (lf 3227975) (lf 138005084799064) (lf 13355835527)) (node (lf 7046733833) (lf 954875284275494988) (lf 936838891037130788) (lf 7046733833)) (node (lf 1646665) (lf 7084369466302363254814) (lf 1646665) (lf 1646665)) (node (lf 7449944167) (lf 7896161338824648720460) (lf 7449944167) (lf 7449944167))) (node (node (lf 783713206178758790) (lf 3309941) (lf 7305739390291907379208) (lf 783713206178758790)) (node (lf 8929043885775664726162) (lf 7822131139562495524888) (lf 936849886153408568) (lf 8929043885775664726162)) (node (lf 130306960629957) (lf 9371810775139363586092) (lf 130306960629957) (lf 130306960629957)) (node (lf 1144045712696983726) (lf 698140415009931276) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 118207768879251) (lf 878307490923020316) (lf 936825694213242892) (lf 118207768879251)) (node (lf 31339772813337) (lf 123155503644696) (lf 1062963869859545168) (lf 31339772813337)) (node (lf 999917328870719638) (lf 123156980039726) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 135256306679992) (lf 1071941933398343700) (lf 135256306679992) (lf 135256306679992))) (node (node (lf 8117414155484147122316) (lf 963864884029186092) (lf 9002749780780306956310) (lf 8117414155484147122316)) (node (lf 4362592287) (lf 7379562406379015110684) (lf 4362592287) (lf 4362592287)) (node (lf 8523604055) (lf 117659958689846) (lf 8523604055) (lf 8523604055)) (node (lf 3178773) (lf 101165472350264) (lf 3178773) (lf 3178773)))))) (node (node (node (node (node (lf 155653) (lf 3326231) (lf 1130533261190987832) (lf 155653)) (node (lf 855771350710796430) (lf 107213927350316) (lf 7305739397988488773654) (lf 855771350710796430)) (node (lf 4228243487) (lf 8265006121918684200988) (lf 4228243487) (lf 4228243487)) (node (lf 15101321375) (lf 8265096208204882935862) (lf 15101321375) (lf 15101321375))) (node (node (lf 1122313) (lf 3293515) (lf 1062977065811017832) (lf 1122313)) (node (lf 3020251147) (lf 112163273179212) (lf 1107975676206186532) (lf 3020251147)) (node (lf 48933703852103) (lf 819742001116659742) (lf 48933703852103) (lf 48933703852103)) (node (lf 7449927751) (lf 963882477960216652) (lf 7449927751) (lf 7449927751))) (node (node (lf 1712271) (lf 3309943) (lf 9002839845076273135624) (lf 1712271)) (node (lf 64324987412517) (lf 6715389545532692463640) (lf 1044936277210497080) (lf 64324987412517)) (node (lf 8707854109071898132620) (lf 8265042159511796252716) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 62129856913489) (lf 828747552983023628) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 118207768879239) (lf 13087506460) (lf 76974404599820) (lf 118207768879239)) (node (lf 35737953542169) (lf 954846691403137048) (lf 1071986461069115480) (lf 35737953542169)) (node (lf 53332287348821) (lf 954858786031042606) (lf 53332287348821) (lf 53332287348821)) (node (lf 2056427) (lf 137998642446356) (lf 2056427) (lf 2056427)))) (node (node (node (lf 1335435) (lf 3227943) (lf 1062957274601717828) (lf 1335435)) (node (lf 1297089471254331416) (lf 1008905279020490804) (lf 6789149506826970382372) (lf 1297089471254331416)) (node (lf 11806492703664705601592) (lf 116558702215196) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 15101313232) (lf 7896125303430559924288) (lf 15101313232) (lf 15101313232))) (node (node (lf 13624254603) (lf 3424599) (lf 129750962896923) (lf 13624254603)) (node (lf 11611234469) (lf 17046986878) (lf 828753596807315494) (lf 11611234469)) (node (lf 99135164195684672269221896) (lf 7896125284738862252062) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 7584161865) (lf 963886876006727764) (lf 7584161865) (lf 7584161865))) (node (node (lf 29139004497941) (lf 3473791) (lf 891787501600555016) (lf 29139004497941)) (node (lf 103915996881045) (lf 8264925054926368129048) (lf 8781587035567761784900) (lf 103915996881045)) (node (lf 5839167571) (lf 963864885774172204) (lf 5839167571) (lf 5839167571)) (node (lf 16443662515) (lf 1130537656284774412) (lf 16443662515) (lf 16443662515))) (node (node (lf 31337759301653) (lf 810734798842003486) (lf 8707601871202370748430) (lf 31337759301653)) (node (lf 499739) (lf 7822131141761518780444) (lf 499739) (lf 499739)) (node (lf 761883) (lf 864790092018352180) (lf 761883) (lf 761883)) (node (lf 1148555360443547838) (lf 137998776664086) (lf 1148555360443547838) (lf 1148555360443547838)))) (node (node (node (lf 10000343173) (lf 3522869) (lf 1062958374113345606) (lf 10000343173)) (node (lf 99517413499013) (lf 12886237248) (lf 8781478931584518651940) (lf 99517413499013)) (node (lf 97926681115943860034904130) (lf 7084324430306089467934) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1892515) (lf 1008911877164236864) (lf 1892515) (lf 1892515))) (node (node (lf 112711552835723) (lf 3408225) (lf 6124985639985762959368) (lf 112711552835723)) (node (lf 11142112669538808283150) (lf 123156241973344) (lf 1062940778773020710) (lf 11142112669538808283150)) (node (lf 1044949476249731208) (lf 1008893185466564638) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 7315693613) (lf 738675560167014408) (lf 7315693613) (lf 7315693613))) (node (node (lf 117108525703317) (lf 864774695835664408) (lf 9076861008551869251592) (lf 117108525703317)) (node (lf 93696104730989123407855654) (lf 7822239225953552613400) (lf 8560226107782356140102) (lf 93696104730989123407855654)) (node (lf 134704470319301) (lf 100067235512366) (lf 134704470319301) (lf 134704470319301)) (node (lf 2023543) (lf 1130531059349127182) (lf 2023543) (lf 2023543))) (node (node (lf 48932092846089) (lf 963859941058854942) (lf 7305649324896429572116) (lf 48932092846089)) (node (lf 1466523) (lf 6715398554930970476572) (lf 1466523) (lf 1466523)) (node (lf 2056403) (lf 139650057355316) (lf 2056403) (lf 2056403)) (node (lf 3219847) (lf 1130504672680280102) (lf 3219847) (lf 3219847)))) (node (node (node (lf 2617368583) (lf 3473729) (lf 1130537660848177232) (lf 2617368583)) (node (lf 1035923583015338118) (lf 13422362691) (lf 8707755005684329529380) (lf 1035923583015338118)) (node (lf 12027664485213765386246) (lf 9371729702649489375262) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 15906709733) (lf 9371900862525073948744) (lf 15906709733) (lf 15906709733))) (node (node (lf 1215988393071165446) (lf 3260781) (lf 738665114269679624) (lf 1215988393071165446)) (node (lf 1581229) (lf 7895909108658213191704) (lf 8560172056890246201400) (lf 1581229)) (node (lf 59928551661581) (lf 7379517379178834346028) (lf 59928551661581) (lf 59928551661581)) (node (lf 13503584177088541573222) (lf 1062934733338279944) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 47830836387863) (lf 1144003925751349272) (lf 8707601870102859120652) (lf 47830836387863)) (node (lf 135802505322647) (lf 8265042148516679974936) (lf 1098987169320435782) (lf 135802505322647)) (node (lf 65426780905495) (lf 8265042160611307880494) (lf 65426780905495) (lf 65426780905495)) (node (lf 16577781943) (lf 1130511268542185492) (lf 16577781943) (lf 16577781943))) (node (node (lf 1302683) (lf 864785690750451747) (lf 1071938083765469204) (lf 1302683)) (node (lf 499741) (lf 810733702350274588) (lf 499741) (lf 499741)) (node (lf 15101305045) (lf 7822320307239519846454) (lf 15101305045) (lf 15101305045)) (node (lf 3178765) (lf 1130537658029604902) (lf 3178765) (lf 3178765))))) (node (node (node (node (lf 155659) (lf 3473693) (lf 1107986673805738040) (lf 155659)) (node (lf 8191210140077751713934) (lf 11678277678) (lf 828744803398647830) (lf 8191210140077751713934)) (node (lf 12953575599) (lf 109961632350236) (lf 12953575599) (lf 12953575599)) (node (lf 1843297) (lf 9371909859828724056118) (lf 1843297) (lf 1843297))) (node (node (lf 13490004103) (lf 3457357) (lf 1099005862830047336) (lf 13490004103)) (node (lf 11745452171) (lf 14227767363) (lf 9003056033251550101540) (lf 11745452171)) (node (lf 48933166964745) (lf 105563719991326) (lf 48933166964745) (lf 48933166964745)) (node (lf 6912794663) (lf 1144026463994773580) (lf 6912794663) (lf 6912794663))) (node (node (lf 1712265) (lf 3219847) (lf 882780299661443080) (lf 1712265)) (node (lf 64324987297813) (lf 94568200896536) (lf 1062950675720011832) (lf 64324987297813)) (node (lf 53331750395977) (lf 7822338316140471222316) (lf 53331750395977) (lf 53331750395977)) (node (lf 70926084186193) (lf 891797947766325260) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 100615985488007) (lf 1008895937198424092) (lf 1062926486464200716) (lf 100615985488007)) (node (lf 101717107974297) (lf 9371909843336049639448) (lf 130850474541144) (lf 101717107974297)) (node (lf 53332287348761) (lf 1008901981559586862) (lf 53332287348761) (lf 53332287348761)) (node (lf 1711438234930348092) (lf 882790749182656534) (lf 1711438234930348092) (lf 1711438234930348092)))) (node (node (node (lf 7158066364012550996100) (lf 3375405) (lf 1098986071620747332) (lf 7158066364012550996100)) (node (lf 319523) (lf 864791188510081078) (lf 747687704002871332) (lf 319523)) (node (lf 565315) (lf 139648446742556) (lf 565315) (lf 565315)) (node (lf 942181) (lf 116561118134336) (lf 942181) (lf 942181))) (node (node (lf 1155085) (lf 3178841) (lf 1108016360619688046) (lf 1155085)) (node (lf 12684992677) (lf 963886874261880899) (lf 882796792335859750) (lf 12684992677)) (node (lf 128107132035271) (lf 116558836432926) (lf 128107132035271) (lf 128107132035271)) (node (lf 128108541542600) (lf 1144030862041284692) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 83418980732527781374738436) (lf 734172511369134104) (lf 936823497874341896) (lf 83418980732527781374738436)) (node (lf 9002857885867424759972) (lf 7084360455804573614104) (lf 1071964470836396100) (lf 9002857885867424759972)) (node (lf 14430134419) (lf 1144008871808729132) (lf 14430134419) (lf 14430134419)) (node (lf 2007157) (lf 698140415144149006) (lf 2007157) (lf 2007157))) (node (node (lf 5972893719) (lf 864777994370547742) (lf 738668412804562958) (lf 5972893719)) (node (lf 417835) (lf 9371657643955939688476) (lf 417835) (lf 417835)) (node (lf 680011) (lf 8265042163909842763828) (lf 680011) (lf 680011)) (node (lf 8658083937) (lf 891802896575283236) (lf 8658083937) (lf 8658083937)))) (node (node (node (lf 11074117765) (lf 3473719) (lf 1130537660177088582) (lf 11074117765)) (node (lf 1026915284114751620) (lf 963875879145463872) (lf 7305793448880598712356) (lf 1026915284114751620)) (node (lf 97926681115943859833552900) (lf 7895981169550786134046) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1990851) (lf 7822338331533634011208) (lf 1990851) (lf 1990851))) (node (node (lf 11611119757) (lf 3539297) (lf 9002677715489687502856) (lf 11611119757)) (node (lf 11142328850567594819598) (lf 139648916504688) (lf 8707908129171172032550) (lf 11142328850567594819598)) (node (lf 15772262603) (lf 7379481350381815316524) (lf 15772262603) (lf 15772262603)) (node (lf 130307833233580) (lf 1130504670667014152) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 99516339626117) (lf 918817891968114712) (lf 6051171644292049518604) (lf 99516339626117)) (node (lf 93696104730988573316399126) (lf 7379562404179991855128) (lf 1044943972181147718) (lf 93696104730988573316399126)) (node (lf 134704470204565) (lf 819750797209681966) (lf 134704470204565) (lf 134704470204565)) (node (lf 13798732086116386390102) (lf 1098963530759962638) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 101715094446217) (lf 1008893184392585246) (lf 8707601874500905631764) (lf 101715094446217)) (node (lf 2056347) (lf 7822203199355556839452) (lf 2056347) (lf 2056347)) (node (lf 9224371956932425629850) (lf 1008905280094470196) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3318163) (lf 1130512369261789222) (lf 3318163) (lf 3318163)))) (node (node (node (lf 4765048839) (lf 3195205) (lf 127553751547992) (lf 4765048839)) (node (lf 2617548809) (lf 963880282359513160) (lf 891802894763343908) (lf 2617548809)) (node (lf 127008023060679) (lf 7527082316872943042590) (lf 127008023060679) (lf 127008023060679)) (node (lf 16443613413) (lf 9371954905720602493000) (lf 16443613413) (lf 16443613413))) (node (node (lf 10671480971) (lf 3342703) (lf 747672310840082440) (lf 10671480971)) (node (lf 3691405331) (lf 6346391613663047041048) (lf 891813887195267128) (lf 3691405331)) (node (lf 100344827939109294114947084) (lf 9371765739143089799212) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 140203773485231) (lf 1098963530357309448) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 84022336846697872777953286) (lf 878288799225069596) (lf 8707610877302113878028) (lf 84022336846697872777953286)) (node (lf 9076653869361651925142) (lf 7822338305145354944536) (lf 1098992666073038928) (lf 9076653869361651925142)) (node (lf 103367511405016791359471638) (lf 7822338317239982850094) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 16577896681) (lf 1130517865612050452) (lf 16577896681) (lf 16577896681))) (node (node (lf 1946329101) (lf 918828887084392492) (lf 7231862349700968775702) (lf 1946329101)) (node (lf 12685058221) (lf 7527091322972686172188) (lf 12685058221) (lf 12685058221)) (node (lf 14832803997) (lf 9371846809433940754486) (lf 14832803997) (lf 14832803997)) (node (lf 3326221) (lf 882806692436803640) (lf 3326221) (lf 3326221))))) (node (node (node (node (lf 1204357) (lf 3178785) (lf 891820488761327684) (lf 1204357)) (node (lf 4362330137) (lf 819754092724666420) (lf 891795198181949462) (lf 4362330137)) (node (lf 12819292319) (lf 900805694897848348) (lf 12819292319) (lf 12819292319)) (node (lf 6510288977) (lf 109964048269376) (lf 6510288977) (lf 6510288977))) (node (node (lf 110511187370117) (lf 3342673) (lf 138004279591016) (lf 110511187370117)) (node (lf 24741897609229) (lf 14362894422) (lf 9003074047650059616292) (lf 24741897609229)) (node (lf 44535120437257) (lf 864777997390446622) (lf 44535120437257) (lf 44535120437257)) (node (lf 15638257831) (lf 139652204838996) (lf 15638257831) (lf 15638257831))) (node (node (lf 82814444134824463330082835) (lf 3441021) (lf 9002893888271801679880) (lf 82814444134824463330082835)) (node (lf 93091568025198314593222676) (lf 774702706307989528) (lf 891820484265033796) (lf 93091568025198314593222676)) (node (lf 1513262256791060552) (lf 116559775957036) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 13577312605488510992464) (lf 85221547114508) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 7895918115861830975622) (lf 107212853608476) (lf 6789077437138304417806) (lf 7895918115861830975622)) (node (lf 12416639129) (lf 6346391615862070296604) (lf 1062977063999078504) (lf 12416639129)) (node (lf 48933972287513) (lf 100067638165556) (lf 48933972287513) (lf 48933972287513)) (node (lf 70927023792239) (lf 85222218203158) (lf 70927023792239) (lf 70927023792239)))) (node (node (node (lf 2483101701) (lf 3506477) (lf 107760730013723) (lf 2483101701)) (node (lf 1368227) (lf 13087719478) (lf 9076545771971115532324) (lf 1368227)) (node (lf 1614019) (lf 8265105201110486532124) (lf 1614019) (lf 1614019)) (node (lf 1892581) (lf 139650862661696) (lf 1892581) (lf 1892581))) (node (node (lf 9887797112474035109892) (lf 3342681) (lf 134150821511284) (lf 9887797112474035109892)) (node (lf 15906349229) (lf 116555749425219) (lf 882796795020214310) (lf 15906349229)) (node (lf 114912455598217) (lf 139648580960286) (lf 114912455598217) (lf 114912455598217)) (node (lf 15906726091) (lf 1144037459111051360) (lf 15906726091) (lf 15906726091))) (node (node (lf 86321931657363) (lf 711652308504789016) (lf 1098953083654438920) (lf 86321931657363)) (node (lf 9002857885867424645268) (lf 7822230218754297856024) (lf 8781695121958818873412) (lf 9002857885867424645268)) (node (lf 64327403610181) (lf 98967723868206) (lf 64327403610181) (lf 64327403610181)) (node (lf 7852433461) (lf 882790748645785614) (lf 7852433461) (lf 7852433461))) (node (node (lf 1677893641) (lf 918841536971112478) (lf 9076861011850404134926) (lf 1677893641)) (node (lf 1548459) (lf 7527046286976412385308) (lf 1548459) (lf 1548459)) (node (lf 1810635) (lf 7822338320538517733428) (lf 1810635) (lf 1810635)) (node (lf 70927023611969) (lf 90170356072484) (lf 70927023611969) (lf 70927023611969)))) (node (node (node (lf 13221798021) (lf 3391803) (lf 138001997889606) (lf 13221798021)) (node (lf 3691372583) (lf 105564055928896) (lf 8707745998485074772004) (lf 3691372583)) (node (lf 117111747289221) (lf 6715398556030482104350) (lf 117111747289221) (lf 117111747289221)) (node (lf 7315726437) (lf 116561655005256) (lf 7315726437) (lf 7315726437))) (node (node (lf 112710479093893) (lf 3309923) (lf 8781325793804024987656) (lf 112710479093893)) (node (lf 16040452263) (lf 6346382606463792283672) (lf 8781713119864653971494) (lf 16040452263)) (node (lf 44535388921925) (lf 783720900679024684) (lf 44535388921925) (lf 44535388921925)) (node (lf 1957999) (lf 1130512367248523272) (lf 1957999) (lf 1957999))) (node (node (lf 6641530511650192507012) (lf 954852741401444376) (lf 9076473701182937939980) (lf 6641530511650192507012)) (node (lf 105015777091735) (lf 7896071238244798824472) (lf 8781695123058330501190) (lf 105015777091735)) (node (lf 1098995421161226388) (lf 105564793733166) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 113039213249465437307715638) (lf 137998239793166) (lf 113039213249465437307715638) (lf 113039213249465437307715638))) (node (node (lf 828746454143238280) (lf 86868935335966) (lf 6789149498030877360148) (lf 828746454143238280)) (node (lf 4362575917) (lf 9371729701549977747484) (lf 4362575917) (lf 4362575917)) (node (lf 794717) (lf 7527136373262611120182) (lf 794717) (lf 794717)) (node (lf 3449251) (lf 137999850078246) (lf 3449251) (lf 3449251)))) (node (node (node (lf 13355786375) (lf 3342661) (lf 130852286480472) (lf 13355786375)) (node (lf 7046750217) (lf 13690830915) (lf 8781587017975575740452) (lf 7046750217)) (node (lf 1035937878814244998) (lf 8264952079822667284510) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 16443547813) (lf 123158993305676) (lf 16443547813) (lf 16443547813))) (node (node (lf 11745353871) (lf 3482023) (lf 9002758780282980319240) (lf 11745353871)) (node (lf 16308936883) (lf 7379409281792660979736) (lf 891813889879621688) (lf 16308936883)) (node (lf 112713566560397) (lf 7896071249239915102252) (lf 112713566560397) (lf 112713566560397)) (node (lf 131407344877742) (lf 85221279006728) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 84023517546408279781031942) (lf 819740898585133084) (lf 882782498684698636) (lf 84023517546408279781031942)) (node (lf 1515577) (lf 9371864807339775852568) (lf 8781713142954398154832) (lf 1515577)) (node (lf 122609976533143) (lf 9371864819434403758126) (lf 122609976533143) (lf 122609976533143)) (node (lf 16510779624) (lf 1130531059751780372) (lf 16510779624) (lf 16510779624))) (node (node (lf 990878240020267148) (lf 954857684640227372) (lf 8560027923010472411158) (lf 990878240020267148)) (node (lf 1564735) (lf 8264961085922410414108) (lf 1564735) (lf 1564735)) (node (lf 6510338135) (lf 918834387058524214) (lf 6510338135) (lf 6510338135)) (node (lf 3260687) (lf 936849887965347896) (lf 3260687) (lf 3260687))))) (node (node (node (node (lf 1204359) (lf 3178789) (lf 107762542116932) (lf 1204359)) (node (lf 6509797401) (lf 12080930868) (lf 1044917585512824854) (lf 6509797401)) (node (lf 17114325151) (lf 7896125283639350624284) (lf 17114325151) (lf 17114325151)) (node (lf 123709958095056) (lf 900825486107148352) (lf 123709958095056) (lf 123709958095056))) (node (node (lf 1006739467) (lf 3473749) (lf 1099008061853302892) (lf 1006739467)) (node (lf 11068532857727317475340) (lf 1335408) (lf 1071946879858491428) (lf 11068532857727317475340)) (node (lf 57730333810761) (lf 7896107270340352737310) (lf 57730333810761) (lf 57730333810761)) (node (lf 16577781959) (lf 15033303136) (lf 16577781959) (lf 16577781959))) (node (node (lf 12013723795) (lf 3359103) (lf 8560181037701221892104) (lf 12013723795)) (node (lf 103916265447589) (lf 7527055291976643887128) (lf 891820486949388356) (lf 103916265447589)) (node (lf 14027432137) (lf 139649520484396) (lf 14027432137) (lf 14027432137)) (node (lf 1990771) (lf 1062934733606715404) (lf 1990771) (lf 1990771))) (node (node (lf 7896026205551422750854) (lf 878296495940796446) (lf 7305649321597894688782) (lf 7896026205551422750854)) (node (lf 12953526425) (lf 7084261378811794538524) (lf 1099008060041363564) (lf 12953526425)) (node (lf 12691792317210438467608) (lf 105565196386356) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 14093884494345342271550) (lf 1071941933532561430) (lf 14093884494345342271550) (lf 14093884494345342271550)))) (node (node (node (lf 4630618117) (lf 3457327) (lf 108862053744710) (lf 4630618117)) (node (lf 3557138469) (lf 1144014369366499382) (lf 7674674287159932289060) (lf 3557138469)) (node (lf 1613893) (lf 9371954881531346681884) (lf 1613893) (lf 1613893)) (node (lf 1876131) (lf 9371900858127027437632) (lf 1876131) (lf 1876131))) (node (node (lf 11610988683) (lf 3473755) (lf 7305550239107557474312) (lf 11610988683)) (node (lf 130303739076749) (lf 1008923975214694486) (lf 8560226090190170095654) (lf 130303739076749)) (node (lf 936859236700815496) (lf 9371900839435329765406) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 7584194667) (lf 698139315229851656) (lf 7584194667) (lf 7584194667))) (node (node (lf 117108525670547) (lf 810737553325326360) (lf 9003056017858387312648) (lf 117108525670547)) (node (lf 65424767508503) (lf 7084369463003828371480) (lf 9003083072441500418116) (lf 65424767508503)) (node (lf 102762974726248130400632900) (lf 9371756733043346669614) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16443547861) (lf 1130517865209397262) (lf 16443547861) (lf 16443547861))) (node (node (lf 48932092846101) (lf 954852741804097566) (lf 675621313871790100) (lf 48932092846101)) (node (lf 1564843) (lf 8264916049926136627228) (lf 1564843) (lf 1564843)) (node (lf 1827019) (lf 116560312827956) (lf 1827019) (lf 1827019)) (node (lf 70926084087873) (lf 1107975678689460260) (lf 70926084087873) (lf 70926084087873)))) (node (node (node (lf 1543577607) (lf 3522875) (lf 1130531063778312272) (lf 1543577607)) (node (lf 100617059360903) (lf 918844280247222339) (lf 882795695508586532) (lf 100617059360903)) (node (lf 8412670170696942895236) (lf 7822203200455068467230) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7315693637) (lf 139651399532616) (lf 7315693637) (lf 7315693637))) (node (node (lf 1171471) (lf 3260777) (lf 738665111585325064) (lf 1171471)) (node (lf 8781505959233624260750) (lf 7084252369413516525592) (lf 1071947979370119206) (lf 8781505959233624260750)) (node (lf 59928551710733) (lf 7527082324569524437036) (lf 59928551710733) (lf 59928551710733)) (node (lf 62129856897071) (lf 85221278679048) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 7822230220957683957892) (lf 1008895936929988632) (lf 7305649320498383061004) (lf 7822230220957683957892)) (node (lf 135802102669463) (lf 7527172385566955733016) (lf 9076861042636729712710) (lf 135802102669463)) (node (lf 52232775720983) (lf 9371810776238875213870) (lf 52232775720983) (lf 52232775720983)) (node (lf 17114783975) (lf 1130494775867523092) (lf 17114783975) (lf 17114783975))) (node (node (lf 237595) (lf 1144001175226966046) (lf 828743703887020052) (lf 237595)) (node (lf 4094074909) (lf 98966515908636) (lf 4094074909) (lf 4094074909)) (node (lf 6241820701) (lf 864791191529979958) (lf 6241820701) (lf 6241820701)) (node (lf 3178761) (lf 1130533259983028262) (lf 3178761) (lf 3178761)))) (node (node (node (lf 11208417415) (lf 3260743) (lf 135250333057112) (lf 11208417415)) (node (lf 7046897673) (lf 963882476215304259) (lf 1044925280483475492) (lf 7046897673)) (node (lf 44535120453701) (lf 7527091324072197799966) (lf 44535120453701) (lf 44535120453701)) (node (lf 7986815079) (lf 8265096220299510841420) (lf 7986815079) (lf 7986815079))) (node (node (lf 1171597) (lf 3342709) (lf 7674674271766769500168) (lf 1171597)) (node (lf 1482805) (lf 7895918115857467949080) (lf 1062950674377670712) (lf 1482805)) (node (lf 130305886822541) (lf 7527172396562072010796) (lf 130305886822541) (lf 130305886822541)) (node (lf 62129856946281) (lf 738667307118845964) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 87421443301511) (lf 900805692213452828) (lf 8560226075896518934540) (lf 87421443301511)) (node (lf 4362543159) (lf 10201464856) (lf 1071971069114302544) (lf 4362543159)) (node (lf 1108007568553951382) (lf 11677859886) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16510681272) (lf 1130534358286712852) (lf 16510681272) (lf 16510681272))) (node (node (lf 1302559) (lf 1008900885470511148) (lf 9076536757075279380502) (lf 1302559)) (node (lf 8523358271) (lf 7527136358968959959068) (lf 8523358271) (lf 8523358271)) (node (lf 6376054815) (lf 123157516910646) (lf 6376054815) (lf 6376054815)) (node (lf 3195157) (lf 138001058037816) (lf 3195157) (lf 3195157)))))) (node (node (node (node (node (lf 286725) (lf 3375389) (lf 1071957876786708536) (lf 286725)) (node (lf 999886538786652302) (lf 1144008874291871788) (lf 8560117995003019984918) (lf 999886538786652302)) (node (lf 8523341871) (lf 864776897878818844) (lf 8523341871) (lf 8523341871)) (node (lf 17114587351) (lf 954863184077553718) (lf 17114587351) (lf 17114587351))) (node (node (lf 4899151881) (lf 3375437) (lf 1130533264412213352) (lf 4899151881)) (node (lf 11745468587) (lf 1144026463994478659) (lf 90168544133156) (lf 11745468587)) (node (lf 57729796874311) (lf 9371765731446508404766) (lf 57729796874311) (lf 57729796874311)) (node (lf 7449927719) (lf 9371909871923351961676) (lf 7449927719) (lf 7449927719))) (node (node (lf 1155209) (lf 3342711) (lf 828737106817253384) (lf 1155209)) (node (lf 31339638464533) (lf 7084324427007554584600) (lf 8781713129760258621496) (lf 31339638464533)) (node (lf 8707854107422429315212) (lf 900814490990870572) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 70926084202577) (lf 1130504670935449612) (lf 70926084202577) (lf 70926084202577))) (node (node (lf 118209782161559) (lf 954848888547205148) (lf 8707908114877520871436) (lf 118209782161559)) (node (lf 3825639449) (lf 9371900836136794882072) (lf 1099008059235991640) (lf 3825639449)) (node (lf 48934106603593) (lf 9371900848231422787630) (lf 48934106603593) (lf 48934106603593)) (node (lf 8658002029) (lf 738675561106538518) (lf 8658002029) (lf 8658002029)))) (node (node (node (lf 1597579) (lf 3260711) (lf 1130533261996294212) (lf 1597579)) (node (lf 1297089473536049176) (lf 98966986162228) (lf 7231871364596804927524) (lf 1297089473536049176)) (node (lf 12953575609) (lf 117658213859356) (lf 12953575609) (lf 12953575609)) (node (lf 15101296848) (lf 8265060184905422045248) (lf 15101296848) (lf 15101296848))) (node (node (lf 11476787339) (lf 3473751) (lf 138004548026476) (lf 11476787339)) (node (lf 11611234445) (lf 17046683715) (lf 8560118003799113007142) (lf 11611234445)) (node (lf 114912455614661) (lf 8265060166213724373022) (lf 114912455614661) (lf 114912455614661)) (node (lf 13282160193960349040712) (lf 9371909876321398472788) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 46731190542357) (lf 3506559) (lf 936823495189987336) (lf 46731190542357)) (node (lf 134702859460757) (lf 783709905562746904) (lf 936856483223175236) (lf 134702859460757)) (node (lf 14430150867) (lf 9371909854331165917228) (lf 14430150867) (lf 14430150867)) (node (lf 16577880275) (lf 1107970729880502284) (lf 16577880275) (lf 16577880275))) (node (node (lf 48929945346069) (lf 819744752982736926) (lf 8781388847497343172622) (lf 48929945346069)) (node (lf 516147) (lf 7895918118056491204636) (lf 516147) (lf 516147)) (node (lf 778323) (lf 9371810779537410097204) (lf 778323) (lf 778323)) (node (lf 1148555359906676926) (lf 747687708499165220) (lf 1148555359906676926) (lf 1148555359906676926)))) (node (node (node (lf 11074084997) (lf 3359031) (lf 1130533262130511942) (lf 11074084997)) (node (lf 125906229502117) (lf 12885450816) (lf 9002839860469435924516) (lf 125906229502117)) (node (lf 97926090784102505085681668) (lf 7527046288075924013086) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1990891) (lf 9371954901322555981888) (lf 1990891) (lf 1990891))) (node (node (lf 10537246853) (lf 3440993) (lf 6789068426640514777096) (lf 10537246853)) (node (lf 11142328850567594852390) (lf 123158389456992) (lf 1071947978161979430) (lf 11142328850567594852390)) (node (lf 7181279307) (lf 9371954882630858309662) (lf 7181279307) (lf 7181279307)) (node (lf 7315497005) (lf 747682759421771784) (lf 7315497005) (lf 7315497005))) (node (node (lf 99516071190661) (lf 878307490654584856) (lf 1062924287440945160) (lf 99516071190661)) (node (lf 93696104730989123407855638) (lf 7896026202248525037592) (lf 8707800060372300988486) (lf 93696104730989123407855638)) (node (lf 117112149942421) (lf 7822239238048180518958) (lf 117112149942421) (lf 117112149942421)) (node (lf 69826975260727) (lf 1062934733740933134) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 84122774184073) (lf 963857187447791646) (lf 7674584206371291693076) (lf 84122774184073)) (node (lf 2056371) (lf 7379481341585722294300) (lf 2056371) (lf 2056371)) (node (lf 1728667) (lf 954862084565925940) (lf 1728667) (lf 1728667)) (node (lf 3260675) (lf 882796796832153638) (lf 3260675) (lf 3260675)))) (node (node (node (lf 4764852231) (lf 3522881) (lf 1130538760359821392) (lf 4764852231)) (node (lf 1035927981061849222) (lf 13423370312) (lf 8781541981979301953572) (lf 1035927981061849222)) (node (lf 12027736542807803314182) (lf 6715425577628246376478) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 16443580645) (lf 963880278936961096) (lf 16443580645) (lf 16443580645))) (node (node (lf 1215997189164187654) (lf 3162479) (lf 6789149491433807593480) (lf 1215997189164187654)) (node (lf 12886327468) (lf 8264843990133075312664) (lf 8707746009480191049784) (lf 12886327468)) (node (lf 100344827939109294114947140) (lf 7527091331768779194412) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 110621361578709332567834670) (lf 1130533257969762312) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 47832447000599) (lf 1143997876692082712) (lf 8781388846397831544844) (lf 47832447000599)) (node (lf 135801968320663) (lf 900803495874592792) (lf 1044949469739286608) (lf 135801968320663)) (node (lf 103367511432038939215151174) (lf 900815590502498350) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16577650871) (lf 891797948303196180) (lf 16577650871) (lf 16577650871))) (node (node (lf 1269907) (lf 864785697394393132) (lf 1098959681529741332) (lf 1269907)) (node (lf 12953559221) (lf 9371756723147742019612) (lf 12953559221) (lf 12953559221)) (node (lf 15101305037) (lf 7896107283534492270646) (lf 15101305037) (lf 15101305037)) (node (lf 3195149) (lf 1130538757541249062) (lf 3195149) (lf 3195149))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3490077) (lf 1130538758749208632) (lf 77978150488493595035746308)) (node (lf 2080612377) (lf 13087653934) (lf 8707745990788493377558) (lf 2080612377)) (node (lf 12953575583) (lf 7822320292945868685340) (lf 12953575583) (lf 12953575583)) (node (lf 6510338137) (lf 1008906379606097974) (lf 6510338137) (lf 6510338137))) (node (node (lf 110511187370119) (lf 3490125) (lf 1130537662458789992) (lf 110511187370119)) (node (lf 15772016811) (lf 14228676692) (lf 9076843009546522525732) (lf 15772016811)) (node (lf 57729259986953) (lf 7822284265248361283614) (lf 57729259986953) (lf 57729259986953)) (node (lf 16040927463) (lf 117661971955796) (lf 16040927463) (lf 16040927463))) (node (node (lf 114358739894408) (lf 3375485) (lf 8560172030501967134728) (lf 114358739894408)) (node (lf 93089501971846011145191444) (lf 7822194189957278826520) (lf 1071957874974769208) (lf 93089501971846011145191444)) (node (lf 62127843418185) (lf 7896125292435443646508) (lf 62127843418185) (lf 62127843418185)) (node (lf 70926084153425) (lf 1130512367516958732) (lf 70926084153425) (lf 70926084153425))) (node (node (lf 118208171532423) (lf 1008913529384468508) (lf 1071933685718958092) (lf 118208171532423)) (node (lf 12416639157) (lf 1008889886931681304) (lf 134149009473624) (lf 12416639157)) (node (lf 48934106505241) (lf 9371954891426951331886) (lf 48934106505241) (lf 48934106505241)) (node (lf 1711438234393477180) (lf 1130511268676403222) (lf 1711438234393477180) (lf 1711438234393477180)))) (node (node (node (lf 1089541) (lf 3391789) (lf 1130537660042870852) (lf 1089541)) (node (lf 352291) (lf 900819985864613942) (lf 8560036937906308562980) (lf 352291)) (node (lf 581699) (lf 8265096193911231774748) (lf 581699) (lf 581699)) (node (lf 942183) (lf 117660629778496) (lf 942183) (lf 942183))) (node (node (lf 24740957888523) (lf 3211609) (lf 1130538762373087342) (lf 24740957888523)) (node (lf 11611185293) (lf 963886881576763476) (lf 8707745999584586399782) (lf 11611185293)) (node (lf 114912455614601) (lf 117658348077086) (lf 114912455614601) (lf 114912455614601)) (node (lf 1925227) (lf 1008923971792142422) (lf 1925227) (lf 1925227))) (node (node (lf 83418980840616371656237074) (lf 702645109250031640) (lf 1044909887320686600) (lf 83418980840616371656237074)) (node (lf 9002857885867424759956) (lf 7379508360984463310872) (lf 1098986069003272260) (lf 9002857885867424759956)) (node (lf 8929188018558074372242) (lf 7084360467899201519662) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 7852679253) (lf 738675560569667598) (lf 7852679253) (lf 7852679253))) (node (node (lf 31337759301641) (lf 878307491057238046) (lf 828740405352136718) (lf 31337759301641)) (node (lf 11584834534455200006170) (lf 6715389547731715719196) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 12765570287955020955674) (lf 900818889037381684) (lf 12765570287955020955674) (lf 12765570287955020955674)) (node (lf 8658083905) (lf 1130512369127571492) (lf 8658083905) (lf 8658083905)))) (node (node (node (lf 13221601413) (lf 3506487) (lf 1107994370387132486) (lf 13221601413)) (node (lf 1026919682161262724) (lf 1008911880586788928) (lf 7674728330355460833316) (lf 1026919682161262724)) (node (lf 117111747322053) (lf 8264916051025648255006) (lf 117111747322053) (lf 117111747322053)) (node (lf 1990819) (lf 8265060189303468556360) (lf 1990819) (lf 1990819))) (node (node (lf 13758603405) (lf 3162467) (lf 6789077433839769534472) (lf 13758603405)) (node (lf 11745452199) (lf 139646433361987) (lf 8781695105466144456742) (lf 11745452199)) (node (lf 13758980235) (lf 7527055302971760164908) (lf 13758980235) (lf 13758980235)) (node (lf 1067481769849749676) (lf 882790748243132424) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 117108525670533) (lf 10939990040) (lf 6051198665889813790732) (lf 117108525670533)) (node (lf 101717107957927) (lf 7527136356769936703512) (lf 1062958370959065158) (lf 101717107957927)) (node (lf 1098999269653364932) (lf 9371765740242601426990) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 13798732086116386258998) (lf 1130537656418992142) (lf 13798732086116386258998) (lf 13798732086116386258998))) (node (node (lf 828746454143238280) (lf 1008913529518686238) (lf 9002749779680795328532) (lf 828746454143238280)) (node (lf 9224227824150015983770) (lf 7895990175650529263644) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1810525) (lf 9371954894725486215220) (lf 1810525) (lf 1810525)) (node (lf 3326211) (lf 936839992360697894) (lf 3326211) (lf 3326211)))) (node (node (node (lf 9597689991) (lf 3227973) (lf 138004279394392) (lf 9597689991)) (node (lf 7046750245) (lf 963880277192015939) (lf 936838888352776228) (lf 7046750245)) (node (lf 118210990497927) (lf 98966650126366) (lf 118210990497927) (lf 118210990497927)) (node (lf 15906676933) (lf 1144024264971518024) (lf 15906676933) (lf 15906676933))) (node (node (lf 11745222795) (lf 3375473) (lf 8560036922513145774088) (lf 11745222795)) (node (lf 7717969971) (lf 6420178589958019465240) (lf 8560181064089500958776) (lf 7717969971)) (node (lf 100344827939107644646129676) (lf 7527136367765052981292) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 140203773452463) (lf 1130537656016338952) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 84023517438318590189256710) (lf 774708756574732316) (lf 8707691942095406694412) (lf 84023517438318590189256710)) (node (lf 9076626847213796245654) (lf 7896125281440327368728) (lf 114357799944272) (lf 9076626847213796245654)) (node (lf 103367511432038389123694614) (lf 7896125293534955274286) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 16577896633) (lf 85222083985428) (lf 16577896633) (lf 16577896633))) (node (node (lf 85837127663780156267462668) (lf 918841537910636588) (lf 7305649325995941199894) (lf 85837127663780156267462668)) (node (lf 12685058205) (lf 100066027552796) (lf 12685058205) (lf 12685058205)) (node (lf 14832738461) (lf 112162400469046) (lf 14832738461) (lf 14832738461)) (node (lf 3162383) (lf 1130511270958104632) (lf 3162383) (lf 3162383))))) (node (node (node (node (lf 1335429) (lf 3211553) (lf 1130512371275055172) (lf 1335429)) (node (lf 6509813785) (lf 864790088998453300) (lf 936831194455736342) (lf 6509813785)) (node (lf 17114325175) (lf 9371846795140289593372) (lf 17114325175) (lf 17114325175)) (node (lf 8657838169) (lf 7822320312737077985344) (lf 8657838169) (lf 8657838169))) (node (node (lf 13490135177) (lf 3375445) (lf 1071986461069115419) (lf 13490135177)) (node (lf 59926403915789) (lf 15033720928) (lf 9076861023945032040484) (lf 59926403915789)) (node (lf 57730333745221) (lf 9371810767442782191646) (lf 57730333745221) (lf 57730333745221)) (node (lf 16577847527) (lf 123159664394326) (lf 16577847527) (lf 16577847527))) (node (node (lf 10134659219) (lf 3473789) (lf 882780302345797640) (lf 10134659219)) (node (lf 101716973740197) (lf 9371720692151699734552) (lf 8560181070686570725444) (lf 101716973740197)) (node (lf 1513271052884082760) (lf 117659287601196) (lf 1513271052884082760) (lf 1513271052884082760)) (node (lf 13577380161132323242064) (lf 137998105247756) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 7896026205551489900690) (lf 1144000075715338268) (lf 6125057700878335901710) (lf 7896026205551489900690)) (node (lf 106115288703129) (lf 6420178592157042720796) (lf 9076870070726705397868) (lf 106115288703129)) (node (lf 53332287234073) (lf 8264961099116549947444) (lf 53332287234073) (lf 53332287234073)) (node (lf 14093889002893308969022) (lf 1044920335768289302) (lf 14093889002893308969022) (lf 14093889002893308969022)))) (node (node (node (lf 4630585349) (lf 3359023) (lf 138001863671876) (lf 4630585349)) (node (lf 1400995) (lf 954863182198366262) (lf 747687706687225892) (lf 1400995)) (node (lf 1630403) (lf 963856089681149980) (lf 1630403) (lf 1630403)) (node (lf 1925349) (lf 7896161332227578953792) (lf 1925349) (lf 1925349))) (node (node (lf 9887797121270128132100) (lf 3359067) (lf 138005084897396) (lf 9887797121270128132100)) (node (lf 15906218125) (lf 116561319690324) (lf 891803991590617126) (lf 15906218125)) (node (lf 128106595131529) (lf 7896161313535881281566) (lf 128106595131529) (lf 128106595131529)) (node (lf 16040943819) (lf 698134917183275016) (lf 16040943819) (lf 16040943819))) (node (node (lf 99516071190675) (lf 878288798956634136) (lf 74775381344264) (lf 99516071190675)) (node (lf 1499191) (lf 7896017195049270280216) (lf 1044942874280263748) (lf 1499191)) (node (lf 48933972254741) (lf 7896017207143898185774) (lf 48933972254741) (lf 48933972254741)) (node (lf 13724904574675183108148) (lf 1130511268139532302) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 3825410069) (lf 10940039198) (lf 1062927585975828494) (lf 3825410069)) (node (lf 1548443) (lf 94568469331996) (lf 1548443) (lf 1548443)) (node (lf 2056413) (lf 8265060178308352278580) (lf 2056413) (lf 2056413)) (node (lf 8657969249) (lf 1044925283906158628) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 7231862348606289805445) (lf 3440955) (lf 114359611883600) (lf 7231862348606289805445)) (node (lf 3691307015) (lf 105560633008192) (lf 8781532974780047196196) (lf 3691307015)) (node (lf 8412670172896167502018) (lf 7084333437505344225310) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7852597349) (lf 117661166649416) (lf 7852597349) (lf 7852597349))) (node (node (lf 112711552835717) (lf 3178857) (lf 6125057697579801018376) (lf 112711552835717)) (node (lf 16040452239) (lf 6420169582758764707864) (lf 9003074048749571244070) (lf 16040452239)) (node (lf 44535388921869) (lf 9371729710346070769708) (lf 44535388921869) (lf 44535388921869)) (node (lf 69826572574827) (lf 936833943771676680) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 7822122132367603810436) (lf 954846689523949592) (lf 6125057699778824273932) (lf 7822122132367603810436)) (node (lf 135802505339063) (lf 8265006119719660945432) (lf 1044943973791891526) (lf 135802505339063)) (node (lf 9003002017000365523092) (lf 7822284274044454305838) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 17114783987) (lf 698140415546802196) (lf 17114783987) (lf 17114783987))) (node (node (lf 101165338640520) (lf 107212987826206) (lf 9002758786880050085908) (lf 101165338640520)) (node (lf 4362575901) (lf 7084360458003596869660) (lf 4362575901) (lf 4362575901)) (node (lf 6510321693) (lf 105565330604086) (lf 6510321693) (lf 6510321693)) (node (lf 3482023) (lf 1044926383417786406) (lf 3482023) (lf 3482023)))) (node (node (node (lf 10134610055) (lf 3162439) (lf 138004682096728) (lf 10134610055)) (node (lf 3825508361) (lf 13691805772) (lf 9002947946860493013028) (lf 3825508361)) (node (lf 8486466154191170060422) (lf 810734801861902366) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15369543845) (lf 13691125836) (lf 15369543845) (lf 15369543845))) (node (node (lf 96217938911371) (lf 3195253) (lf 747672313524437000) (lf 96217938911371)) (node (lf 12282388627) (lf 7526983234382605828120) (lf 8707800052675719594040) (lf 12282388627)) (node (lf 130306155323589) (lf 8265006130714777223212) (lf 130306155323589) (lf 130306155323589)) (node (lf 139654017663150) (lf 137997837139976) (lf 139654017663150) (lf 139654017663150))) (node (node (lf 87421443301523) (lf 864780749122306076) (lf 8707745985290935238668) (lf 87421443301523)) (node (lf 35737953558581) (lf 116558433779736) (lf 9003074071839315427408) (lf 35737953558581)) (node (lf 135804116066455) (lf 116559910174766) (lf 135804116066455) (lf 135804116066455)) (node (lf 135256306679992) (lf 1062934734143586324) (lf 135256306679992) (lf 135256306679992))) (node (node (lf 990895282651873428) (lf 963864884028997667) (lf 8707601875600417259542) (lf 990895282651873428)) (node (lf 4362592311) (lf 819740901605031964) (lf 4362592311) (lf 4362592311)) (node (lf 8523620447) (lf 9371864823832450269238) (lf 8523620447) (lf 8523620447)) (node (lf 3326223) (lf 1130517868027969592) (lf 3326223) (lf 3326223))))) (node (node (node (node (lf 1335431) (lf 3309861) (lf 138001863344196) (lf 1335431)) (node (lf 6510092317) (lf 12080144436) (lf 9076861016248450646038) (lf 6510092317)) (node (lf 1581121) (lf 8265060165114212745244) (lf 1581121) (lf 1581121)) (node (lf 123709958095056) (lf 9371846814931498893376) (lf 123709958095056) (lf 123709958095056))) (node (node (lf 5033287691) (lf 3539285) (lf 1130537662727225452) (lf 5033287691)) (node (lf 11068532865973856059404) (lf 917571) (lf 1098968477622763556) (lf 11068532865973856059404)) (node (lf 48933703852041) (lf 900806794409476126) (lf 48933703852041) (lf 48933703852041)) (node (lf 16577781927) (lf 139653010145376) (lf 16577781927) (lf 16577781927))) (node (node (lf 14161207443) (lf 3383707) (lf 8707754990291166740488) (lf 14161207443)) (node (lf 101716973625493) (lf 95667712540696) (lf 936856480538820676) (lf 101716973625493)) (node (lf 15101206733) (lf 8265096202707324796972) (lf 15101206733) (lf 15101206733)) (node (lf 7986913395) (lf 1130533258238197772) (lf 7986913395) (lf 7986913395))) (node (node (lf 1253401) (lf 783715955963707422) (lf 7674584203072756809742) (lf 1253401)) (node (lf 864792845495992472) (lf 7379409283991684235292) (lf 1108015259296120940) (lf 864792845495992472)) (node (lf 12691792317210304249880) (lf 7822284277342989189172) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 140204310388927) (lf 1098963531296833558) (lf 140204310388927) (lf 140204310388927)))) (node (node (node (lf 4630683653) (lf 3375413) (lf 138001997561926) (lf 4630683653)) (node (lf 6778363941) (lf 900825483422752832) (lf 828752497295687716) (lf 6778363941)) (node (lf 46734412161093) (lf 1144000075715706908) (lf 46734412161093) (lf 46734412161093)) (node (lf 1925351) (lf 8265105220901695832128) (lf 1925351) (lf 1925351))) (node (node (lf 13758472331) (lf 3490139) (lf 639585919782993928) (lf 13758472331)) (node (lf 8707709974640019669132) (lf 117658683834454) (lf 8707800042780114944038) (lf 8707709974640019669132)) (node (lf 8560226109437932765320) (lf 8265105202209998159902) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 7584194637) (lf 1130484879457419272) (lf 7584194637) (lf 7584194637))) (node (node (lf 117110136283283) (lf 810731500307120152) (lf 1044909888931430408) (lf 117110136283283)) (node (lf 65424633258023) (lf 7379517368183718068248) (lf 1071964472044535876) (lf 65424633258023)) (node (lf 102762089264516544363790356) (lf 7084369475098456277038) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 16443547829) (lf 85221681332238) (lf 16443547829) (lf 16443547829))) (node (node (lf 3825410057) (lf 954849988058832926) (lf 6125057704176870785044) (lf 3825410057)) (node (lf 1564827) (lf 774704905331245084) (lf 1564827) (lf 1564827)) (node (lf 2056415) (lf 117659824472116) (lf 2056415) (lf 2056415)) (node (lf 3162371) (lf 90170356400164) (lf 3162371) (lf 3162371)))) (node (node (node (lf 2617319431) (lf 3350935) (lf 1062963871671484496) (lf 2617319431)) (node (lf 127005875364007) (lf 918844288233209928) (lf 7674737337554715590692) (lf 127005875364007)) (node (lf 8412670172895966150788) (lf 7895990176750040891422) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7852564549) (lf 7896161336625625464904) (lf 7852564549) (lf 7852564549))) (node (node (lf 25840603750411) (lf 3309929) (lf 8560027915313891016712) (lf 25840603750411)) (node (lf 12953444525) (lf 7379400274593406222360) (lf 1098969577134391334) (lf 12953444525)) (node (lf 59928820162629) (lf 98967589650476) (lf 59928820162629) (lf 59928820162629)) (node (lf 69826572574767) (lf 137997836812296) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 7822230220957885309060) (lf 1008889885857701912) (lf 7674584201973245181964) (lf 7822230220957885309060)) (node (lf 100617327796375) (lf 109961363914776) (lf 1062958372301406278) (lf 100617327796375)) (node (lf 65426915254343) (lf 7527172397661583638574) (lf 65426915254343) (lf 65426915254343)) (node (lf 17114783959) (lf 828747553519894548) (lf 17114783959) (lf 17114783959))) (node (node (lf 253979) (lf 783720897659125804) (lf 8781532965983954173972) (lf 253979)) (node (lf 499765) (lf 7822230220953321111580) (lf 499765) (lf 499765)) (node (lf 761933) (lf 9371810780636921724982) (lf 761933) (lf 761933)) (node (lf 3211529) (lf 1071947981182058534) (lf 3211529) (lf 3211529)))) (node (node (node (lf 13355901063) (lf 3293511) (lf 138005219033176) (lf 13355901063)) (node (lf 1333122668064718884) (lf 1008918473160097859) (lf 1062939679261392932) (lf 1333122668064718884)) (node (lf 48933166964805) (lf 100066161770526) (lf 48933166964805) (lf 48933166964805)) (node (lf 7047274567) (lf 954875278705459276) (lf 7047274567) (lf 7047274567))) (node (node (lf 14026924173) (lf 3211639) (lf 828737104132898824) (lf 14026924173)) (node (lf 31339638579237) (lf 8264852997332330070040) (lf 1098979471933505592) (lf 31339638579237)) (node (lf 8707854109071898132676) (lf 109962706092076) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 70926084202605) (lf 738675560435449868) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 100615985504407) (lf 918820090991370268) (lf 8707800028486463782924) (lf 100615985504407)) (node (lf 35737953558553) (lf 139648178307096) (lf 1098992666878574672) (lf 35737953558553)) (node (lf 1108003719927611542) (lf 139649654702126) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 16376463544) (lf 1098963531162615828) (lf 16376463544) (lf 16376463544))) (node (node (lf 2080563215) (lf 1008900880973979692) (lf 738672810851074070) (lf 2080563215)) (node (lf 4228309039) (lf 105563585773596) (lf 4228309039) (lf 4228309039)) (node (lf 8523603999) (lf 12214730806) (lf 8523603999) (lf 8523603999)) (node (lf 3277077) (lf 1044936279022436408) (lf 3277077) (lf 3277077)))))))
set_option maxRecDepth 524288 in
private def p39666 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x11a443b887d121623ac3ee88032a1702240028170aa130d6c13355078d661bd2a19c1c92865541619b8266a9071e4c3ca941524e90a3e14783ce8ea7493c25484748e9f520c436462f8ea618bc3a755038d2610dc3b3876d08ee49dc254924f2a0300dca3c54ff83fe467aa7ec695287953ee915869529f308d413354f7813600b2a7ac42f0d12157c23454f385aa50e2a78c2d504c953be20e82b38c160822153c2b3054e0f3aa76d3fb10f153ae191815aa9d3230441454e78b7a13faa72c35d24f151e6216865f0a6a112a2c0c437095651e22bfc57f0b761602a71c053039d53860409410a9bf149c2be54dd8a6e112aa6dd4d729b605c237cc4350df105be217846902de536ea63887ca9b306c42b08b62a9af1a242b28468a9ab01c404c43718d3a01d423b436f86de0eec1b854d380c607fc0b754d18f4a1beaa67c0e3104a533648087f2a99700540088192a99300440ca4471886e11c2a63c8eb10050cd603d847486630cd41d98330a98b1794a61c6010c3d4fe604093f8a9830604304857ca97f05142f6855291ff18cc3a688d1121a23faa5ec3d907c633620cdc5b70b62105c3d24197833600740cb45498ec21522a5dc233009a092259ec38706f20e0c59e54b9822e0552a5bc5e50c3d1b4e01180c327811b4636986370da152d648b883391ea20caa59c1f5022e4f02a58c283059552be33b8250a95b151c2e64357876e0ec4302820a86a30d5c1a883ce84d3105420c8268a957104c1b454a9822e0652a53c6350c6e1bcaa51d3b5059520bea51882ea94b045c0ad5477875e51dc48754a39226248208fc1e5023e1732a4dc13d2935189e34f82688c4b189c2d88624a94324a442ec3af10d22172a4fc347293b248c425c9091095526e2f693a083f3078c0fc54998c0a187aa4bc879292b243447b5493846e0a240165491803e1942a47c68d2915523634d86f4a91710bc233548985aa1bd2a43c42f00da11a247cc8eb11f1521611a869b0ca1520e48687dea90351ac448547f92161f72a3ec53d28f7245444dc909113551e6024845c8e4f19443c187270b9951de48f8852a7d708ac9f58242a8eb0fe4212547387b21e2aa38c5d50f1151be2168448a8db10bc231546b921621daa34c5b90b9614025cfcbfb173e085456f546787be1e2a391c7830e455196216865909261122391c7230b99518e08b8156a8c3182c20e87a6a76f10549db545f8bd6113c280545d8f02181c3b487a48eaf10443c087570f49516e1f186c70f1d08260f2820889e3180ca2a44eb89d6168c27854598ba2164430d54578bbe1afc9d554558f0210443d35453971e1eac5c85451a8a2391c3d58e44a8a31ee43d78eb482bf2e3c3dc8b5682b3056400a815ea89f003400284e10169513611980470cea0c8412747c580a611623e1c00f0f8a1f0aa25c6b709a1507603f944a80174e94461400180160004a0e544b886e15dc34e8478a89319a422b54478cd61ab2a22d41b0fc1510e11a8264a87b08d4a1e544185a650fe11a86a104c950f61ac82668a93105c3d145458a8a15242e6543b8d2a099aa1cc2350d2a0992a1bc7410ef550d6178836a9163014c0ad47c98f9222c42cd5433822e06623d4c7810f5150c611a8260a85f10d41198055005923ee298859a908b12a4a1240098012000442247fd921a1ff2473c90b11cd1f363e688fa9e933d2c7a485cca85b19dc02a845aa85723044394845826221142cd54298ab6166aa13c4ad284b1a4ca0c54238a6e2d82410c119079d1f463e88820a84307a4055541f85a20b3c1e7541d8b364f9c225541b91d622c2239c43708e5506621b8474a82f08d4a0b5411886e5042a0bc2670d2a1a8426054158d661bc2a09c78104d21a6c34f87a8a8231a8423a540f8d3e099aa06c1170325502e1f881f6a813053c09e802ca80f04e40a4802c83ef17b40fb54058bd61542a01c43708f1500621b86a108f14fbe0f193eea7ff08d43508268a7fb21bc3f4c9010fd14fb60f193eca7cb21c43ffc8eb0ffd238e48088e2908b4f943fe47db8fb621129fdc90d10d94fe63508266a7ef238c480886e9143247c45053f5922620ba9f9c8a1123e243a454c8cb11511f563ea88a4a7e322a4465884ea7df17bc9f6c3eb03f14fae43988c1103d4fa62cd93e790da4f9648688ae81b317bc06c47a38f021e8a9f1c86d121a23629f0c6b30d994f7e4798716a7bb210c4848914a7b7190432386f0923b18d431b86f092231f6448c47d392221b043e988f10e3523ce48e891f11dd1f5e3eb88f2a7970f849e553d9a74a243a9ebc37307860b729eac23704720f3a411c823121621aa9dec3f7277920264898808a7a74f14212411f823e0822420c91310814f46292856aa7534ea438d53cf80fe11d29e6c6c1053d4f2e2f186c10f1d4f2617893c7850e0fb41e753c5a74e218a9e1c3ef02864e829e0c1f903ea0fbc0ad53bf85960eb41a353bd85d60d1a9ddc5e30f194ee60a581d8a76f07940bf82088df319cc22e46f78dee18fc37c48cf92521094433c7db10cd1f063e088cf0c654ed63cd93b3924a20f647a883c906f247c41b53b1822e00b29d7c1e504154eb62938552a7571c5c3c793a991e24e9e48989109027247c40953a5923e24729d1c91d123e218206cc1e301b20fc40fc47d98fb2203a0fbc1e3028a07da9d0c1e303ed) (ReplayFast.packedGroup 6 0xd0434585630e3e1d44481890711d6217c3f088052a15553e0028088aa2f02049158075116b436c138923c908b028c02c927124be22d4a8b807100e647c4915868d0ee21dcc937927924ee1584a7a871f06822112aa6c1ad2a59545657a9515163554de08981a70a6e00fc0985517a4e2028c45a925f21b61dc4937927b24f211242af8877121622b4a8b5523837614e42cd5519aa46119aa8ac419040922d692f842f00b248f445a807100e601bc8f8922b233e0ce4346926f03661584234887d11d6200c0ff8172916b48f486d9519247a016403e807923e2467c92f926f0ac2436c0e2927b116a0014a698617100a54dc2ce48b58ac2071404487e310be22d4a8a554b8cca1acc36755498fc6217c4408465885e1192aa3c6470de9536e2b2833d29b554f621681bd1165069621688b28147028c86d9271034a54e621b8693096211d2a7dc23527f115663b3836e88c7071c04c41a58146436c938925f034a1dc43b9926f24f649e493b86890abe1c7c23191f1039653f4915806d29ea21e443f8877121a2304485886d120a22b43a68559013212dc92785350f5a16622acc02f009251e492744638d1210bc03594d710fe23044828751066e0d04a7d41a5a4be48f40d295390d5212dc93784632456070c927926f2a8e49bc3b6927b24ee14d430b859f115e2434083886d22be00f4a3c45558aaa16cc2ac4463a47a070c11a826706ce49e42af8689085e118a459c537007e166c45788b3121a23044368905089618b43a85539a4be0694a9e923d24de55249158099008a471c0de95390eda551eaa39278aa9349bc92f82350d2a099c04c83670092011493c924f238e157c29b81bd16c22d8c29385510b6215e2aa0c7cd0e6d54f60cf81c724de54f4915954724f2025caa0554780da550e2af954329e955068e3926f247a1db493d862524ee0cc430b830b1b5954f6937819f085e08d434a826706ce49e4344855f08c7550c23141a5a47a497c21791f100d649bc0d98561034a48ac34683392a790696aa0925f23e206949378561247a06cc3548fb1046a099c1329535082649cc8cf820503fe2bf2aa2c4692a8721dc48588ad0b3a185c93d5541812e0692a9bc85f116906968f8923d2a6e067c0d291c72a7f011404c5537a3e2497ca9b922b247a0ce4346806b085e49bc2b0953d88d221f447588032a7705cc08094feaa73471c91e927706620c2c59755378d2a08d4133925f2a6a47c493785610d2a08d41338265082649cc64ed1f11f62467c10281ff193954d63b3857eaa6706e48e35531837249baa97c1ad24dd53962ad855f29ca0662096c03d022614dc0f6812caa5b019c217856103fe11a40b7887b001a24043f980e288bb10d422e552b838649baa94c06d020e04048af919f013a549e1619525a916548e07394cd10f554862f681f4aa3f18dc37a551d8b8616f42bc551b807e14dc089844b02e221ac400c90b1001544e93d951324f15466138922a908b21fc4228750aa2753d42af8877121622b4a8a550390da14dc48688af0b3d53a635886c8a90721cc422862ea4e70b4ca1c48ed8c8619140164753a9d221fa373d27508cf1a14a4540a3a4e2028c314862d0ca623b493c846724e6540c91e87730ea649bc93d92772456197c02f924f0dce1a4c347925f24ea53d42af87952a251b9e02f86ad0952520c92f446791da196c93b877324de48f4138922b0d2a1b9c233925e91db1db447692770cb649caa8bc1c12a2b185c2ce551390fe21143a6550d830e075a224c06129e9028e93880a30cca23b4a81923d0ee649bc93b87532456017c224924f2a1a497c349950f89521ab2a86c0a311da49e4a81923d0ea648ac345805f0ee649dc38f927b24de53d42af950d10fe1a3c4609275120a1e543a64449806e1124a3c550d814623b4a81923d0ea648ac93c868b00be1dcc93b871f24f649bca41d4f50abe21fc460890529061d323a9c77324ee49bc93c82350d2a099ca1e833723e2543492f84370ea606c402e9512aa1b06c4344950caa0723b493c866504e248ac11a869504ce0994a79833705a649d4356919f00b649bc0e2846724be10dc254924f006e02243f1885f120e49ec3ca862f11ff156c23c48ed8cca1a443b8926f247a09c40e284672456497c11a826706ce540c8f886ad10da0174254890d249e1f7c01b808891a3243446886328eab1a2421794d70aca21fc3aa884591822412051d273014648ac138950e8f9b1f3443940a391fe545493c8693086e49cc11a826704ca0cdc209926f0dce48f4a1e834f23e2158c05187528dcf1a4c11a8265058249e40e294f305a649d48cf805b0dce211492746e78d061ac401b80890fc6217c476927b0dfe1e5437355158d2610dc3b8923d04e248ac11a82671f671d9c23c444990da24343ef81c10111028e0d8805d1f663ec4216803701121f7c3ee890d121621b440094790892112c0b8927709ca14c429b811122be471c0258323005a057405181f1079d544e01b9511a8f21d3e3a7808891ff49cc92f842f2a2219e434a868f0d2248ac93a9279045a09c4358923d0ee649bc93d92770abe1e5438f88feaa2349bc233950fa47a1dcc93d878724ed119e030842f04e20714915823504ca53cc16082d324ea467c342846710ee21ec48589010fba1fcc044800301cd5436030842f0ac2)) (q (ReplayFast.packedGroup 6 0x28c92f926f09160984133819f0cfe10bc3518fb104e6026491e84bb2a52041c08094e524ea457c8cf8469013a21dc43d890b120222b43f994b30a62166410b80e4a96710d408b815b02ae0e3ca5981990b6616c42f785790ebe247422f53c9a4de06b413353c188264f22407c80f075e216e465885a84c348ac13393c1238e53fc0b780732a7e028c35184bb086a067c0228fb12a5e09848f854ff84ce536ea95923ca78354c4133462d80e62012133c62d014605bc9e081cd247a503c0b78073046a028c92f867f085e49bc245862d2782071c8f8856108d221f4475880329b61a7c1338265066e0b4ca7f8172a9b705bc93780a324be122c31693c1038e47c42b0867f085e11a443e88eb1006073491e9279067a54ea9e0c0a324be49bc245867f085e4f048f885612a894f069e080a324be49bc245816f0c5a19fc2178071022e5394aa253c1a9b605bc91580730146497c937848b0c5a01143518fb12782201404c9279097653d421a887b12021fcc13091f10202041c8cf915f2a5b07fc04e80e484c308d41ac811728665034130802d0c1203b420c820aa78305bc03982350146497c937848b0c5a19fc21793c123e21584234887d11d6200c080919f2a5a07fc1608173066e09829e0c16f00e6011405186a31f62045c04c836709761dec08384350ce61534a31845f0bde4f02aa1c34f079d544e43d89010fe603923e1c1ed016918b6937862d24561f0c8e3925f02de550c8f881cb2a25550e051848b0cfe10bc2b0846910ee21f448588eb115a200c2cd95630a720d04ab35513a4be49bc3e191c702de3ec4a8992790ede49ec93b8539020e18948af861703da2e0ca908ae6aa27028c24595428e9b04048cf462d8f86471c051925f0cfe05bc039880524f249bc245855f29ea21fc43e88c111d6237c48288030c5a0cdc1ac956323e118b60b78073100a49e411a80a304ce1a6c93a927b0e061e54353862d0e991f0e3e19505a456536e05190db84e648f23e1d25f014648f4937848b238e19fc217816f046a01cca6d91f1022615843e1846924f221f434f90daa9b705bc039925f014649bc24583672a25503e139922aa1b723ac40195052ac52af6039809886cf08d41b3940e8f8710bca6d4269846a09a410246e78f8621e20b7c0a321b609f491e816f00c22af492f416f8146436c13a922b046a09f491e8fb102de241c04086a127f247c4132835305a6467c93781b10dce08140ff8af88dcf436c051827d247a09d4915816f046a0e549fc416fa1b649bc0e086e7238e028c92f867f085e436c247816f0ab611a443d89010fe621dc48587dd04ea48ac13e923d2a9e01f403c857f233e0224a6c80032adb0b04073554f81461a8c26190db24be123c13a922b04fa48f4402857f03922d7a373d0db006606d492f80a30cfe10bc86d848f02de156cab4846882df028c86d925f091e09d4915823504fa48f40b7835900fa50cc13091c70dce00cc43b887b121624043ee87f32a9e067c044554f8146436c13a922b00fa08d413e923d06b20984169919f058232760cb81fd01d105be05190db24be123c33f842f04ea48ac8f88c9d00f2467c93781b10ac211a443b890b03fe1f74aa7816ea9b308d41ad869f04c532768f880a321b6497c2478275245608d413e923d0d46201493c856524de130ca6c839504c20b441698c9caad708d41338265069e507a369c5ef0da555a643b890b0fba0222402c235100922664898898a9bb10b432c94dcaacf49e43b79276a79f10bc9e754ad810250022a5c54b295955962b08e56aabf14eca84c42d089551fe33f948a8c4f01f411a83670c4d1b9e16a86e6920f08d448353cf8ac211a2938d4fb24552af602f8abd046a48aa452c5af114a242445d4abd80be017491591f1120f0d649fc48b5814a1732402c69f2a111d4ea3f87ee81471d4c051847b24e21a4c21b93cf116a49c43b992770ee249e438f8abd0d1649bc3a980a308f601a42b183410ea2241c42f88052ac6471caaf90db00ea54faaafd27124de1d4c34980a308f61264aaf55638226069c0b8553f839a54fa9e7d3cf23e1558621b807f0aee11da55ed2710ea61a4c21b80a308f62af4915555b8bd6154aa1dc69308eb10dc23a48b58ea649c434980a308f610dc45a847580ea11d245ad43b116a48aaa1dd2710ea61a4c21b80a308f62af604084748ea749c492f842f157a0164a1d90db00e201cc8f8922b0d1a1d4c91e87710ee649bc93c92770ac20d04aad4753a4be2af4a1d90db00e648ac346822d00de467c03891f100b210bc93883392ac21a3c348927524f20b0c2b28752aac3497c051847b24e249bc23f955fa49e557633486acaab71c7c3a8890311d621f4235543ba4be028c246926e91c324344704abda4be028c23d92712ab61dc4937927b24f2123423f855f21b6493c024809903960e548f8857f0c4a185c7048abd068250ec915555ba4be10bc051847b24e248f4937848d08fe436c92786690202467c03386ad0cf21a543478691245649d493c822d0586157c19d875384b61d4c23555598cbe14ec39b555783fa0652aaac0b505861f94aa9c0e72aa3242c3f748e9920223a2a8bc02301f5542e301862290a700340b64845923e214c1d740a3a4e2028c02c8845010201fc03a922b23e2436ca8b87710ee649bc93c92770362) (q (ReplayFast.packedGroup 6 0x1274242926291971a8423b48c98d2611da134c1e504d104b60dc812c8eab01ac3aa48c1846a504a45fc3e3279905be21a816e917b1a3c35648bb885e535a121c22b048507be0ee81ee888b10b42224447885a111a226c42d089921de1bb93bc8407077c101425b845a096a234c42f08d111ae217846a90d3125c43b485190d22142408c8691021215e4658856911f232c464485f9196223a3e7c85f0f9d1fde42f87f68fdb217c3f647e390be1f8a265c8c109951f2e46087ca90ff230443f488d91ea2232415c8f51055210e484884290ab244c42a47c792261f1a08ac91302292226489888890b3247c42c4847923e211a45cc8eb1205206e475881a912724044494819920220623f3c90d0fcd1efe48587be8c67235431948b791a618ca2d7c8bb0b5d221645e85ae90b322dc2d74857917e16ba42ac8b90b5d132e44284ca875f215c1d747f990b20eba3e3c855075d04563fc8114801f1f1c00747bf8f7e003a3e5c7cb001d1f3e3e7800e96c3078ca9049058d3211c2233c06708cd23fe2f4949886e310dc1b84449891a112219ac437066923de11994ae916701b4a4748738872512a3e2c4350f8921b621a9448905301f4a1e47f18d2a511a090c1e702411cae3c1872a852308dc14847a18f021e823d2c7810f491e9e3c087a684c708d413144d1887213420f9c1e303e507d60f181f483f7078c0fd425184660942127c233049d092e119824a849b08cc1264459886a116222fc43508bd11de21b847685f708e417d452f887614ba124c2330491081e0f28206841b0794106420583ca08123f7c3e52775116e21a845a88af10d422b436780fa0d9a3a6c69d2ac111e603e94fc889701e49394427882e5172211c78128c1099604093fe84c310d4a16420b80ce01b48cb416f89f2116a055c3c3077a0daa051c02d0c860992000c00124be098403394b3233d026e0bb802c8003000404d80a3120e536a051c16f0e9a026c91580a304e648f40b780ab0956493c937847b0002067c03880650372471c2138107066e09548af940d013a00f40fe844b01c605ceaa8886a815700040b7809b00e249bc0e1923d2a7e54ca000c00102de026c0389411000249bc0b980ab247905cea0780a2815705bc04d81cb00e23ec405180992a7e012402191c7249e457c29b849703da2d84a908ade800305bc000922b0d4205cc04d8071086e011411a8117005a11e42ba8423038e3ec410593f904ca49d40c8828d020e0b8c05585b50c3e4f245ac8b8f04322c02211c0eb02dd082e11a816f013601c4a78417382de49bc000922b0d42028c255924f08f610dc04d8071238e14dc43b886d121a22bc47f40018146082c0b784ab249e1964937847b013605cc2118045022e109c032919f0fde156c00085310a6a056c93b832321b51fbe04d811702de011421b807108f252a4322862f81da00b2213c16f0136507493c817301461a041168273247a0404083919f22be027401e84270ab6112c43988c11052241412d862f05820b0c3c986f724e9112e04d811702de01140518659085a112a213c0a30d0208b421b816f013601c423c94a90d3207f493a82c3299e096a211c09b283a49e40518681041605bc255924f0cb210b4937847b086e01c48e38877116621cc2ad88c108f2237c34c86a7279249d2105c337041649c212bc31b079d082e12b816f24de12ac927809b283a49e40b9833b247a0cdc03894b30846471ca198575066e05bc04d8071281a07f48cf833b247a028c32c8fb104aa041c105915f084e106420e809d073e2ca407182fd06461d1c3f89277121a14d447b873688470cdc04d94b3233e11ec0b7926f0956493c05181730a6e21dc435886d04aa242c48687ef115e166c2ad8c9c82e7028c04d816f0396436a04dd1f102e6026a075c073046a108a04dc0eb0135200e3b3877a81d749bc8f880eb02e7018c8cf817302de08d4039806b24be1a84211c2d304c903ae8f881ad23e205bc0b9862d24f2158c11a826127f20cdc03986a104ca0b04211919f02de041c8af81ff013a03aa211c2d302e747c493781ad24f647c491594b3233e05bc9378069084649e4083856322be07fc04e8173100623ac3fa80e4a4f747c4915834124f2108e0b791f1245654140348261084612ac927847b24de041c3b7915f24ee49ec01e85350c2e534ea3c93e70b3d112e22594790a6253ac93b54b3820205ba42dc6fd0d4d209e2d783af10b622fa211d26f02de53740e691c70e9a044c0348261084605bc03a94d3100623ac41394ff00d209840b7807501461a04116825b058652caa6ec16f00d2098403a94dd29ff0d0493c94e58d3a5062a6ec06924de0984211816f00ea028ca9f8099238e0124927842d0cb2125ca8d4423886e108c0b754b38fe649d204dc0a3247a026ca0744238ab6158c1b89278813705bc13080750d425064211823504c21a840b7807504ca0b4c8cf82d105824fe419b926f23e248f40d98437012a52cc93c836d0ac60bdc016809b03fe03ae0b9880311d61fd407554b3846a0984350816f00ea3ecc9fc53c981461c0c93d4423846a0984350816f00ea0994169919f05a249bc8f8923d03663ec4171820503fe2bcc211927a9f6710dc7d948ff91fe166a43bc03f29b91fce34c941884cf53b4a45426184ce49bca9993c923e2045c0b7804500e2) (ReplayFast.packedGroup 6 0x167a915c1b3067a158c5a351c1a8d622ca531c41d104b182c9d7417382e647240e191c082e706dc0dc923e825b05cc0968825245648f20b9c17300e62094096922b013201240218045119600049e48a62a4e700f49394173a45605cc412812d247b4f248c941758cbe54220b9c825025a48ac0b993c923d105ce915812d104a05cca47817500ce000408388b310f221ec9fd94cd247a4f265af8e5702ce05946f19529193548f68a8809d01ce0b0c8fc88bd0ca619a48f6803d279105d68f78fad245207fca25817482e705cc8cb91a32456464c412812d000248f48ce940f035a4682a07cb630ac2468291ec07504e64664083953f013245348c88049233606840f684e115be48f45ae417595ea54541028255082a2cfa0b9c12d020e52cc412922b02e6018ca308175245e503c8ab867f013a46ea0bad22b025a2094a598173020e51845af8063116621ec43e94cd298e551407280e9001a027412a94fd02e9551641281651cad51865af944b835a49820b9c12d020e52cc412922b000247bc8fa91e902e6454403388b30092027443d94cd11260394a2582170a32145438584d324be47daa25cb670e1e47fa9ffd41327fe09cca075275809219a422d490395f254a45a148d38d021a349314825825a0004469882524e9234e4818049157920960968001245652cc46989030cd220923fbc7f711292096000944b03fe018c46988bd020e518404e80e5299a21ec412953b090a48b4940868d058611ac12d816715f22c7c20c8204aa774984a6781ad16f653ac57c553387d64e82a98c40f04094a162b29284a3e747cc2af91fcaa5f11a4a96c87d2a57506c2ce5529882a0812a57c2f3024149d6a578075119249d2096c107025953b62868ca8a9b70bdc09052718ee6154a91ec5ef03e946eea89948a94c745448f791ed2376027401e84e100ce02d43f287e928d621bc938412d94c648ac0008903025a45348cd9193234248f48ce806b0ac253b48d180011206536aa76c03d0cfe49cca768468aa3715442e18500825b00045318903245604b48f981ff2a364fe630c9286825b0004096948f14c6240c91593f92aca533c0ff951b9cb253ac64d53f9800245448f6861509c2396472585e70a0249be2de861e84cf01cc4854173a2a247d48f791ed0cfe019c01e826724e504b6a59800114c6240c0cf922b2a36018c096804524de55940b9526f80c64934931915d299e49bc01e9273013a07fc435886f2aa21fa440c80e3016e089c530c2c10526107c173412d800248ac53189032966546c031812d24c2494493e9161239210bc01e9273013a044c53093f8825b5594926926322ba471401e927327ca04b2a90c5610ac649aaa8dd15123e647d48f695058c2a49ee2709279807a49cc28a91f1912621ba0b9d25124fa4584a6b803d02e649ca481c90300ea232493d9251092649f2531d22b14c647c400091a124f2468ca6dd1a12456464ca479565233949e68c9819f247a467403585610cfe11a443e941b0c2a167291ed19300ea0dc446591ab232e0d042b18de7072a0dba531d23d23e249e433480010092116c22e84352456074c09c8a63011600b431284cf1cb25084a6d83bd040a326aa7fd55101c946ee8dd9150a9fb45442b09160a4f349e491ec1cd0c4a48f2a78c2111c2953ae3028206a9bb45740f691c4a47b00048f8923ca37707b48dd54d7a2c254b48f95279800247c491594d700e650f464d927929b707fc30a91f2a9af48aca5991f129ae395c480856123ea47ac13991e8a9af498c91d82732451533e30a92609203240491f46f98a9a1be2a59c07508e552be8ce84852341523e03a88c8a3e3022c8f85461a2ba12148b054498c1608328f8c04928922324334845d08b6134c00091f12a7e15343bc945d8d221ab2a25d1f3090a47baa24c001289201d44695449800211cc469543d840a0b4420a9430a85b133ca104faf9f5a3ebc2e653d788264f5aa09c1ff23e9503e0ff91e8a7ff07fc8f553cda7f6111a9e4c4e128dd49c6a3786298c52522a915d3c900e248ac00a8199032a10549388045008600049d78605247949c60389271119248ac0248903000149c69e48071245600540cc8195082a0004024804324e201149e68b5ea7f31efc43553cda75e16c430281f51cb2087460653c9812248aa938c07124e14ef68ab84e1244d4eee91c84e122b149c6239927124c6124c926527b893a124492952798c4a396293bd4810a3149d68d0849d234549ce27094648e431dfc390877ca4e3121c23e9252a4df134c27084e3249a499492fc66f08b5493e209836aa45701c42398099038e48ac08380010c4a48f672c8615239245840f68c0d03ea07cc2d883b107d64ebc72c8e150432326a915c00111a6240c334845b09a647c646989030cd2041c45e91f10d2a1ab28f8d22b245246748e2915d24ce01948f8522b841612148d0922d2392458494091f1813a07b401c9554a38f02ec016519f96be38541108e58a2bf045ca548199082a436e30293ae9f632d7c70a821b04420e146068e591b5632762f483ef03f1247e2f481f49227179c31148d391a64984243927c921b16ec2a9490b85aa242634d94429207240c930847d24a1240e248848524992406916827324f923d68df81ed22ad23ae30c9450801f1ffc00748d596ae2bfc1088ae691a7)))) (q (q (ReplayFast.packedGroup 6 0x6b45bc400d825a0034258816d232e4674105868d025a12c48ce91a108f600041aa91930ac2453c8ac846886ab000409691a10c2a12dc8cd84b1233a11ec03887f7020e453401e84e1088e070c0dc9199232250cc1aa94a922be0d749d791ab0b6216f42af85011d05111e0388f2f088e14c429b9191008a457c08b815712ba25845b886d30059111e2cf93e7088d23d645994810a291fde0cf81c7232200fc29b859f115e22b49fd946b28f253d48d4876d235505b6096800d096205b49148067000248b423d87f723d215842329159229d1fde096816d001a48b425b92270002185404b847b00e2041c8ab93bd013a00f448088f50fd918a601f85370b3e22bc45693fb28d618a4a84416d801a1fdc0b648d38a6e111a3fbc12d08f60004459887d283621ec44994cd10f21f9c4408065045a1fdc469810722c2027401e84e1016a0394109851491a70004096822d00ca11ec459888110f65334449887d28361fdc04b84b7011a041c46991510ac2453e30a81ad0b39234e459887d283621ec44986150a2a138446981c303724eec8a7943322be0d748b4855f1d2d234e469915ba2be2dea3e1c03f013a13843e15151a2a21854270851491a7185428a859f09c214dc8a747f7885e12dc23d92510c2a234c046810722b6027407281fd03fe47b4a548195238604443fb48d3833e167c2ce85610abe47b492d81c7238614e43b6925882db0194116812d001a12dc258847b000249849268093012e023408394cf22ba027401e84e102da24048f781ad234a234ca3c91630ee649a28d2c03d085a21ac43788710f7e1fa4a0d859f0222513c29881eb02ad458e91d91ef24d60dbc9154901a952457c08b8199082a4ebc2d885bd0a0239d2469d4790eda49a20b6d15d007a4714a6e8537016a4ff4223400d82da00348d04533882e0f3a006c16d001a04b423d922d24c208b4032842f116621ec44094cd120214cc08394d68a6701c40e5810722c2027407281fd032a52a408887f7239105b6006812d097605b48cb91a3233a234c105812d08f6000430a8533232606b42b0952ea2b3506c43e453380e20004024812d08f614ca77ed4f51207157ca96470fa7b61daa299c615291621ec43e946b1126506c46b8515044e134c8d2866f08be14c42cf8599038606e42af9199232214cc8d5416d825a003425d847b000205b4917922900ce19fca45887b10fa51ac449941b11ae089c918866f0092185428a84d308be14c42cf8599038606b40dc855f244a47a48df923500e214ce1ae943282db04b400684bb08f60004116806502da1c3c93188b310f621f444094cd1126506c21786150a66240c77e91f4920701c40839163013a03940fe8195295204448e587f780721f3a387c001025a11eca9487f71206257c459887b10fa224ca0d85190e1e47fc77ec1ad0ac216724afc00123de07fca9d49038c2a00023fbc065009210d403881070fee22cc43d887d299a224ca0d86150a321454387870b09a6240c8af8117295207f454b94f701c9240e44a859f0372474a44ac53108be19bc33991cd0a724a523fbc435299e1fdc8af8117295250cc20a8a97275e00b41c785b10b7a5084a5c8815876a07e23fbd15d013a533c032822d29ba47140dc8039112a1fb49e484d309c622b4932859f0cde1f96298845e82db003409684bb08f600040b6924124c622cc43d887d1126506c0248615038614542cf84d30a62117c33781072512138c8b14533833e012430a85150b3a167c26985610a6247d422f81c70ce6472c29c928c844f195438586a682db0034096847b000218540008273247622cc43d88930a321c3c925400d825a11ec00084ab001a48bc91681070c2a489c8ab93bd24f1003609684ab00ea11ec000800d2346466c3408659020e453493993fb11b21a9c382940f234d0036116812d095601d400080651206003493e9251012e041c8b0927322b221acaa894d6801b019409684ab08f600044af9529020e1f9492b8123001a458ca09809d09c2185407287f70a290036032950522a23bf40d681ff044e554440080e501d2003412a816c844f18540d68815112222b411382250a2a167c2ce83d70bc207bc26a85330aba545292bc10700ca08b492b91f5239651848b15257a4a654148a747e580ea041c21b87e5008a50cc08b94a906aa4ebca0185bb0b6216f4322802d28420ed40fc94b928c60c8e191854e8fcb01d40838065045a1f9408392568fcb1f948b15257a2b2453c929c6150372540a8acc42d013a49cc01e93c910d5257e032812d095611ec00092532a52041c8ad809d22b247b40ff861501ca55444af515980ea041c8ad809d00ca4564a5481fd0c2a500c07286992aa2495c44887050a31456603a810722b6470c01c809d00ca08b430a81b903da22549e4895f91221464387925c912b24bc48f895e8fdb145405a87ed1129240e032822d025a12ac03a847b00022404a7e952922b2490408391630fca47d40d9833927fe240a3f2c4e1007a0274216944b279214c429b87e5239602d402281eb28c5512e216809d09c24f24a25515984e6041c30a9158aa53025c0965461807e02742709460a2b345649dd9278aa2b21644035503aa0621a2a7ed25304e648e2a30c42d022614dc3df944b90d6111aa07c69928054f26aa887bf01ca0444aab523d8a72) (q (ReplayFast.packedGroup 6 0x1d4c04440e3816a451422591b500b611e490f8695272e06a40ff914f05822e24a7c833701c61f74044915188f61ab28a7c479243e02d48a281a9089650e4040935d236a02d48a2805b02164de42448a609dfb02d40d4914497134e5c22591b501024d743428479243e1a5416086ad08f655349c442b9816a451477e930b05724b6413a8b889dfb02d48a2827d17134e4c15788008573428c85082b9055e0934a5d86350c6e0c5cab5941f0036098c1488353079d2986ab4846685730c7415c495f913616ba469c675049d2326178841306d9224631a941890a70344281481b82f6048240cc07103960262400c66b0499038e03195511002214c07147ed8b76187a3f5c5372a111f963a085548f874f643cd42b98572092228cc6950cd653e4a21824f27820932284c677049d02d60869379271202d423d8518844b1a54aae40b5816a4b64133939700e604048da822526ba019c233887b299a224c083918b013a04349bc80e7058250e4284459d89721ab2284d39311224e22114c677049908961128107231508960869379044a18549c442258a1247840f68101236a4de405a92d90072027405680730fda134c2709339009212ac22c88cb16c2531460940b58a12478408091b50fca4e24086810726f2462c0dc81ed0c2a00e4114935d0b3a234c90f80b503fe1fac40d82248b3b04048da87e5021a4de4083918b271214248f081b903da185401c822926ba01c446980b50fd6506c3e181cb261609cc2ce93930ab623223e1cadf123e2d9205ac50923c2041c8c58039020246d404e81ed021a4de43e180b52672134c1309275252e09bc9c94229813a0194459887910f61f9ca6688190166039c530822892130abc126490381d215843e4c7c910f91b9e089809d007210bc37380e8912b011c12447e58fca2252480c03f085a044c00795368fcb11ec9c48519893a12149c9943b26b914269c48101236a0114284921f038e24049ae806700e20434083937923161854242809d29aa1f9496c8267272e119c43d94cd1126039c28c82c10e0a50e49c947e5813a121403381c700e2011445988f510f621f427094cd28364ce407284b703fa4e4ca54855b04de4a5c33b87e4920301c4086810726f2462c30a809911a74de423d84ab09624ce493d93928a13142444ac10d26f114262849393020246d40ff81072316027444a935d117301d4a9c489580c612142b0951308c9142608091b503fe018c24e810723160274284935d0cfe46ea284c50b02c2040403a850925b2099ca1e93970e0a32ca284c075112a12ac2844895aa7e09cc98547f590e21ffc0f681328ea3050c1f785ef274114269bc9389267209bc13992972616011c92991e1063e041c0808249231646d4149803d013a138493993fd016d140e28185b50a111b4e01f88d28c5f045c31794a885b70b6c48441a5a3e61584942416d882a0db2074c06b279d00360749157233a54a4006919302da4682096c71f28f21d4445c8870801b54a40749157233a0034096800123420d9c8d5868900e611ec30a855f0da6468c34a84b708f253e48cd9199066e070c5c481a522be4642369c3672356157c30a868904ce469c382927728d918a6178832a8a9b1a7ca21451587ce0cb2134c8d90d4d082e0ff8565195d03a6074800d041600040398269250e18943838e9c841703a4105426992164a02105d3f9000105ce2a6845e81d300341058461025a03a421e84bb02e611e4316807300021a54a2182c100ce11ec30a851523fa47cca7a887d2836166429a877323f505ce0068073025a082c230800101d210f425d869528860b0423d86150a2a05cc1b391eb0386025c3128b7a82e705cc13491fc8a2b1584369844684d3019c3448efd2a9a070c8f5417380ce05cc92481c30c5247440e3915a82e7019c2af8efd033e05cc8af8e9681d3000409685150c2a0034105806700e611ec074862d04d21a5425b84792886496c8f682c10d125532134d28f1dfa06b40dc91f523960d64a1940e9825a003410580010a2a019c039847b0c2a09a434a84b7288648e416081c31dfa496c1b3890123da03a42b086d38fea506c8a7426980021854033924103861b4c77e928f06ce47d4a0982690ac232ba369c6790d3e522c481928e8a2b082c0338001001a04b423d867f291621ec43e946b1126506c46b86d3000204b423d867f044e3a0c006862d08c204b435184bb00e60004382890b00920034039812d08f6000494d86150abe14548a78e970b32134c8fc809722be2252369c67f00ce522c43d88930da622463828e828dcb18fc36546d380ce522c43e941b10f6533403986d328860b04073809d00e6242c08391668da71a6c34f92452536070c30a855f0b3918aea9091ee888f018c223420b825a18ac1059261096249f2105c6a3025a18ac105843d22ae12ea315c12d001a01cca94862b22a2498c25b895f08f21b4c0e1923a8c570034039890b025a11ec000861522ae499c4af867b0e0a0d9c28c926b1122224c47388db0d4e18ac372879524d9457626a8858a2b34f8c3535157801a45460399400a29b1d042a747e591ea166426987e49d07185428c490183fe47b23fbc68f2a0d1b4e00094cf22b649349308001299e471429b8b7b16ee1794a5b85bb0aa1111e0ff80e886ab137ca32420ba4c212ac928416d8ac2) (ReplayFast.packedGroup 6 0x153c2a9843d024648ac27551fb9a36147c290850b0c0648e472d8e77185647846e186c723f648ec74951fb887e494c8fd84eaa2cf459c273525387b617640589249825607ba91ec0f521b548ee2f28620a47317a491ac3eb021607e2915d1fb03dd48a69ec8798a44f247445e521f8d2a098a8fec75f1a4947ee446880ca3f322a449351f590be24628f9c0cd03f1474e029925ea3a3014412451cd98a202c45d551cb8816147c082810d05ca042c86d91e9239a2eac6288ca923960e4c21583e723da1b448f751cb98a247a45d58ca9016247441c986d1239547466548c510da247428e6c10b23d20b94086851f239a30ac8e9810b05ca0434205851f072610ac1f386d123da346c73b91ef81621b1c85d916504ee45ba8f6c66b049547a62f493eca3c3346c73b80b11855474e8e991bf238a30ac1078b7ca3a70fac3688d1b1cee30ac05891d18d8e461a8e6c40b072610ac1f586d11a3639dc61580b123971b1c8b7827d2175472612582490c6a0044a2151c58bd207e28e1c07f08e546fe2058391085546ee209954305b946d60e394a8a33706f429b803f27d254228b1c66b008e09328afc4b1291d451603b93b08237046c0164b8980ee545c0ce47e18c1208220bac6030f49057e03d87f281c714ec0ba40b5a3821f72059c0e3016602d48a282db25b209b40af929685b701e416d415f81c602d48a2805f04e209d49859393234219ac8f08b8927124e7c0dd87e1020a093c9bc839b0732184c312815e8fc346848f09389016a45140dd916300aa4ce43a7919a81c702d48a280e325b21f84136915f00a24a5a8cdc0b5228a00dc3b9919b273546ae422882d053d457e3f080e325b202d48a2826d04e209d494b930b22be4e4a8d4c6412a8d1f8607192d9016a45143f082712615469e01984990fd54696026824ca34719d412551918cd2543a3f0c0b5228a478407192d90fc209d49c94efd8cee46423f0c0e325b202d48a287e104da4a5a3f0c0b30d1e02d48a28033236a016c3358b890ee64e7c9c4939b037614e404487df0fc24feca0d94790b3e4ce43098efd26f14686028915ea33b18249d7519ba8f24e22392c72505f5466602886750652093a8cbc8a30acd428e02784588aeb15d4a014a618cee015422f40e381c646d23dec6b90521038e05982d50d36547c05982d50d36510c03e80810022098c05a914521464284071939304fa09ec985929706a60d3c53040e3a6ba02d48a2805b0166428c85080e30f7a4c2c13b9297049a093c15682a505e20f3c20b86f68f7b487c9ae80b5228a458c1ca8393271215fc9cf856103622e2c5aa80890f7a54ac3f040e3816a451423d848301c61ab28c9c321049d464602a845c82df129c0b7518b8cd212cc0b746f980a61be20b7c04f02dd45a62769167911a22128adc66922b5458e05a9145005e00d4019929723c2457e335831f049d455e03f9424a29f198ca3743178d260c5a77ec4b30d590c76178836c835f1dcc2aa40e38cd24ce2059d397016a4514059802f01c64e4c8ab81af2316013c026804b26724a5c8f0826d04ee198c96c930b089611e48da921f00b63bf404487df27f61fac9c441af81c64e4c0178011016a45140d792d904da09c494b930b00aa014499c91e1035e4b6405a914500be4e240dd80890fbe4feca3c877327350c5e2568334835f02d48a2844b287246d4160805b013a06bc04495530fb906be05a9145062e02d48a28479261607149c440e3805e004405a914504ea09f413d92d926164a5c02a8051009a4ce48f0918b0936038c9ae8061035e487c1ac943105820b4c8da809d2a3106be05a91450346111a071c659016a451424d827b252e09f4985827525b2428c850914f120e1a848da921f2ad6016c0d182ad063a022412587df0cea4fecaaf939a81674e5c05a914521464284071918b016606bc94b9157272609d413e848f25b24c2c8b1935ca2af06bc94b866b17134e2423d80b5228a12349ae85198d261ab20d7c0b5228a11ec13d826d27264b640d7935d010250920d7c0b5228a12349c440b3816a45145c480b3272606bc94b826d04ee4b649858479062f06a490f41af816a451485190a10cd6093c0d7921f0a324b6413883172615146603e8518862f02d48a2831f23c206ec9c441af816a45140d781a326160c7c8f040b3816a45145c4819f0062428c850827504fa09ec96c930b252e0c5c00e808100fa01e49ae921f236a068c04e846723c221e418f87e70492055414981eb01650c5e8b0956b0c6a093c1268317054a507c1e7835328612e2605a91450062428c8508b8926ba455c8da805b01121f7c3ee87e72aa2457c9c9827504fa09ec96c930b252e458e04086a12ad64586156831d0491457e05a9145013a016c8af929704da4b64040956d2871457e34980b5228a00c4335824d052602dc269915b267213849bc84ad0d59456e254845aa2af02d48a28031229e4e4c082937908964b64136805f04e24a5c044930b0cd61f84127941b063e0c848f0939b27124e7c309923ca29f01ec05a914504ea510496c4b89816a111c8a24a61849e093418e82a5079d1d4e01882b8888f1a1403080312ad2522a15cc05b14c1038e05a914505724a5c13692d904f64e4c22591b500b609dc9858479243e00d49cb80e30cd24ce40d4914f0582042c9bc8495088e))) (q (ReplayFast.packedGroup 6 0xdac1298e4e9a63084c5ec85d50d821edc11e92810f1d336e6b28213178d2e7e1ce82e3173e33346b28d6904261ec45e383eb2a1e46fc6af86d11a821b0c288930d26f60de40858d311827050c0f94b9f99b6173c609950f0da22e7caa88e6d29ba394a5cfc4050bfe1b7c6d48d050f5a33f435f8511173d36a636f86c107c636c2609c40524464a142ff82831b5246fc9cd8c1307c2378285dc6710499304e36f8c1304aa1ec49da82c699b70b8c85d8cdb24464a141f18de18dbe10146f08c1325b3178c3608db18f5636c26f0c6df080a37826d4c3d107ce36a2942cd0504262eca911cc17042639b26d4c283080a1b7c6d48de18f6217543608db1aa2e1e3a6d4cc131b5a08f49424cdb880a0faca8793a1237e050c66d8de91bda33946f085f90f623426360955c99b74e8409181f91b5234146848cdb06f21ec496c4da9815a1b0491184051b5a36c46d485f90f625576288929aa17733346b28213178e0fac0fc93a1237e02b43608123028635049118d30901b103457a955d073a555c312851f021a1b440ec812319fe392c60680b107c2178c360916f217607bc406883304ee0a8a408c3e124a61cd4408891b29f955768f4955782161892aaac5df0f1d554e14191aaaaa33424a8786c31ca54ef61f3842a907752743ce47f9908a20b414d440d95ea33fc72d8c9b081a085c9de83eb24ee2bd43fc8de307d607e436080ad0702058c41d82e31ac1551e1cc842a9077100414182551076393e16386d50dbe39642788e5c907720e441d93f51096540c1d083428ff3085c1f592770bde17a472786d11bd21b0c171838102c60f8c6b2828304aa1fe41758dad0732551690492a9163701f4a18440da77a0fac93b8c9b15ea2c245b38b3f080210345b285f9163617bc5ae86d10d86537628887b70a464dea58dc3eb05c62c6c93b8b3f03f24e8436080ad019e048c5ae851124462cbc1cc842b08222da43d8929aa4470f6ca6e440d87d649dc59f85e923d2495c9d080ad032e2d8c091816b16122d9c3609277167e0f8ca6e8b2f073210ac206841116362da436f87ab0dee488aa6ec2eb06f208f418794dd05454ef664d8af5277954ee338824aa77b0b8caa392772aa255141cc93bd2aa6083ca9d8bb2aaa755441cc93bd2a8e49dcaa282e3161254ee1ed953aaaa3551c1719277085655141fa84112aa6083c5d98bc7182a554460b555396122c6c5b38b692aa30a0c12a85ff0dbe0b1c41e89250f561e6aaa3c2e307620f441f393bd2a765514aa38b0916362b7c5b3823d0506084c9428b6516d2180caa7c7610f49551e1078c0caa770de4a9d5545967e083c5f5553b85d655141078b092a762c6aaa2cbb3178e54ee141953984aa1fe29decb2f041e2f623fcc40103be0ebc3fc884b107a4ef2a97c255058954b61f5927686070c0c0f7552ba7ba0c42488d4fd122207baa94c5e524ad13b627685a90c35548609181f2aa2f0a0c4878917106e20cc3eb82c7053609bc3895515906a1f640f755139066540aa87c0cf27dd5416288861aaa070a0c14f54fd8d8e177c3c854f78bbe516aa6ec8431061535e1ea8383047a1cd421283a70621535639a9264a99f10941d38312a957048c29f548f91361502a40c25d295551b61fe8798a8c70f7c39a878c95eb2bd464d5461a3f215aaa27c6df28ad2bd61728af51c29512e1f880cd03e604d40a091f30b6a022c016949302025082489c51f122502f606480bca8830e0c212543d84223032a1dc6df0f3502f605e802ca7f30bc4197528f8b7a141257ac21115ea0b949fc928ea83f14049ffc66f08b94e2642b891895eb2bd49e083f104320fec108938916ca07e40f9940b0b9e050c7308dad0e6a4ffc1c1941387b24f4c3c653ff8f7239aa9fec425278a1e3a9fcd3c118194fa68fa84e6a7c7180c310526587be49943c653df8ce6116a9edc69b04c54f061f893c0a79f14ac09053c9913e1f6c18a53c18bd247ca947d28f17f6086460953bd868607fc1624789a7521e229ddc39d08554ec60a1832ea73f149c2bd539b9bd2084c5f5539784aa0d129c9c0cd03e54e260668c12a6f3499c31252d985d64b629aed26f0a094ce60918330a617052c19752d98bfe102436f82550f36248c492884b107a0d0c0ff82cca5371b7c5cf4e1b907a2132644c919111e186a57ac19f042a085c1728af4969b0c7c028824e95eb2bd45a685e91c352e7e9ef879a8e1f1a5c3874b4d969a47cc57a4b4d87d20fc457acb9f169a086c1088af4969b2d341078c88a52f18149db528f8426084470d52858f561b049e59281a96a0a6a93dc2eb04aa1fe493cc83d058d49de2058393085548f620c923ca4d71a74238526785ca45da932d3dd0625498e293854ea3c34f643f751cb82a24e828bbd1cb07ce147c8bb85e50a4218842dd839908560eec3a0832d04c2153a8bbc51f1cee147c29091cb0da20e64086810b23d23a4c8bb86c71a3545de72d8d1b1856478421f91ef04c245da92dc89b0a79472e28f91cb1ced48ae3a48798a3f70bac42251cb9a36147c290850b1cb6370c1ed85df0d8e472c749843f0e6a1e4448b888d09d602b48f491e0a397472c8fd8d1b0a3e142c2f292351b860f6c6ff82eb1856478491552578c021882915c1dd0bca37fc75084030d8e177c91d85bb24561cb43c8890f05c621141418d7ca457) (q (ReplayFast.packedGroup 6 0x565480155fb93e203f478e55f993e23c7428582af009a172c0f185b903d2036c11484fe93e327c47a395fb2bf2579c7ed55f9abf23b9402f82532c0200c44f88f4704e257c480191a11eee581403d8077208a3e640d180890fba51ac45d877121415816b0091a11eee19acafc8ee50062079c0f4942f204a13840f681b501121f7c9fd87e701c602e484e82932af15806afc8ee51f725804b01c27b2109579e16995e6ac0327c47a3960108963f6ab00cfb92bf209b477255fbabf257ec77255f993e204047a355c383ce07a4ae149f1abf23b9428585cb0b7202b428289f100ea4114b00902500ea41140f2808d053249d42439084ac03138423e808d1c9527c6afc8ee50a16172c2dc80ad0a0a079c0f181e913e240942708a732c0127c605683c903ce0edc0f181e92b8a50bc4c08a73057e02c44f8560194ee3064016804503da3ddaaffc2771f71565623c86950b82171c0409594abfb464c127831f0aa557ee24f9070abf3021406e80ad0a16043aafbc1e303ca57d45ff8ba3042a2b8aafad5f5191a083c5a855f58436084457c55f381622f2aaf8cfdb04ea4212af7c01101f547c68f8946eabdb084c64555eb983257a61088ca0abcf07a40f2807901f557962f183e50f1d57867a184871e71577e4db8a4504322a5a844c1e52bc24224af182c32bbd578e7a184931e6942268448493205157867eb84931f8d577e62d8d55043235eaaeec1e703d2079414c8093012e2bd40165527813a1a14033952695eb078c0f28af4ab8f079c0f181e903ca0a640468093012e25840168af593022bd44a1820f13552bd610d8af492c30794ae38a4904362582aedc081287d57662e085c72b93020435095c8abaf20142be55d59f7609ec84455b7803e008434795b682633b4c2458edc801f003c09855bb8d661a6c1df83c50cca56eca42875b06d9574e33286acaba31d7c2bc55cf8532572eae795cb0902125c81e55cfa02a4084245901cab97572c82055cd8c7618f401655918cde012425a9590955f158455755cb88fe41b2a92c0672a4957264839594ab8f078c4c2555f8252557aae2c1e703d210d4024802cab8708cc023802cab8340a4adf900701c655e485455bf9f76401c8d08f7aab7b11e47ce55bb846a56daabed57d1f5156e63b8857cab6f19941e285c70d6619443b987710e553c367848f0d1e2a3c9c77c80612b6b14dc3e455b399ee2ec41098c44ab63038ca808f6eaaf70edc1e291ed2af6014419755af806a00c477f425180a20942ad6c0190ca156ae2608298ab531a3c3785525813a5492ad3ced309023b3aad2c4a309364072ad1c1e303ca308465482131d1156860339524ab3f1e94378559d80a652e2acdc1e703c601440ab559986b2067448385788647079c0f185b90b8e055c1918154ab2f19bcac85595900a15f4a01559383fe2b4aac8c4f708b5272e4e58211149d23b60f381e911d9563e0dd8088ab1b0b0c6b5558b8cea55e2ac4d3eb28dd561e0f28298ab0b027405b558389ca126ca375581ab0201540248ec4ab033b3c0238faaaaff0d64a65557d838a3ed2abdc1e703d20934119863b00591f262af87c929e955e6190824aaaef10ec21b857a8fcb17b405480a10b9a0ee40fc415382a61f92abac18b031e00b2ab9c5f703ba175c42a425186520942ab8c4150c120644104556f898a12f43499402aadb10540bf8204aad718240c08206aacf18240c08208aacb10540c68204854719cc37c845d01aa07ea14ec2a307460a724b0c9612ac3086449b4af5926608644ae429999360a6410a8af516bd557e2ed87350f2251ecaa8c5250b12150214cc2991c292bd614c8c9b15ea554470a555d82860cc2aa8c2191cb153c61ea9502a7bb4384944827524610c569ee831484a319d412844d58b5a135429f54dd8e5a1502a6bc41b291f1d7c30387a4a8b705145b04c1387de304aa1ec5d31912516a57ac299193653c414c8e15181a2bd42f493e31cb9395606e82029acf05142a84af595ea359c72a8624a7771b0c2ef93b58f1e246c9d8c8672881395667f851f0bd24ec40a292231b56392c72a8e5b0f661764a2d89151236210c43394d6a763076408481f4a73706140eb52858c06106c3d34d678736359a911c5e9278545de49187989acf0e5414c8c9b15ea359c70a85e906ea45dc35d92231a0e1b1c728851f019e4d72911c6c119fd45de1ec83fb1b56378c67f8e5b05d608f43dc842510c64fd442082a3061e02b4091891e9c9f033c0fa4d67a87a3852406c4111b511036423883e85332bd464d840d101a0a648bb86248533393c1f58d0703ee0a6405681f327de050c6b38daf05060f6c11e8e631ca21b1c39a829b296a53f214cd22307c64e842f781f3073a0a646d78da907764ec4195873f23490a666b3828303ee08f414c8833122e398c728873529f9488e09181431b5e359c1ed82832445359e1718d66a44708f414c883110864a141759222a50b0c3c1bc9223a37e37aa727ce6b042630526f0c69f04c536c61f593ba9b5b17a49f14da987ce0e5c2154d6985061b0c058829e9acb0a0c12a82c69abf523c48a4d418dbe34c620485ff0f35336e4218310973f181ca2a480d881a326c57a880d073a077c1718b9f082210ac1d983d107d60f9c9428cdb080a0a0c6988dad0d8208f43fc829b05d620b49cd88370ec2) (ReplayFast.packedGroup 6 0x41c2ad83371f7a3bfc3738fb7021a00044f886b315ea1a647da849d053212ac3788fab0f26520c9394af58b82171c2bc49f18b8201c40f281e703260d642dc861f00020f241df839315ea0404ae282dd2112571a236c46d06e20f240f183bf03ca01bc03980711e5a3e241378f972b6e3e7416e82c318b62c7c1078bca88db0dc42e085c70dce27c457f8ee506ba11b42bc496188f6024c81290030d9e0b944b095dc88db0dc437389f115fe3b941ac810711d607947ed846d1e22026414c810d00923ee42488f469e2309bc78c8fdb0b96078c2e085b903ca12bc25585010c3e3ee47a384e10c2a307c653820f16e111b67eb8f3108da3c447ef86b3084e1bc2798c1e50532043424e8fce9e233c042e585c10b7212bc25585011f9e187c7e384e10e0a568a772c5c10b8e3e5c13795d71f112bfe0f385c10b8e07940c98f9704de3e2440294fb0b0527c608381e703ca06547cb8efb04de3e2413388051f3a3e843419401046a57147c681e51f22120414c89f101d6510c79682c12a4927c604988ec8dcf079c0f287710dce457c0ca8f911f4217041df85b91f461e947ca86210c2e157c75787ab1d6123ae0238aae8dcf17042e386e70a3215e2373c5c10b8e12c42bc437191d60dc431f8637002201240f2809305321ab4a0c95ca86e323ac1b885c10b72188402180450092172c2dc81e501260a6408681010a021b9c77289f115fe3daa772c6650d9d2bfe0d081e303ca3c447728f3a93e30794af181ff15fe143457b45198cca1462373c1ad03423dba1b8c8eb008601242e585b9021a024c17282e10a020dc431a86ca86e323ac0228047009200440b083b7077e0f14a2195d30d9619b4199839f06e61d9c1b886e713e123ae0868aaf020223ac04c810711da3cc4afb500383ce07a4ae64f3182c217042e381e505c60b94a2190030da251a4ae284ab0af6003479881ff136d40960f381e90c92192c01650038b9616e425b85010da13cc67a1826f1e6123ae0808aaf021a0234475807500e605842e085b90b8e07942bd861f001a3ee414c95e103fe3f6c0d6861515fd3f6e836826f1fa53ee67e7826f20b523ae2e083bf0b721994adb87710d5a1ea431f861f0d9a0b944758fb920d2185ca284fb983c607940d6861511a923ae2dc85c10c3e415c47590809f331a5c37a4ee583da564a373c5c70b7215442e081610af63b947a38f770dce3ed4137906c9eef41041378fac9e8f3eac13790209dcb3dcc1378f58955f0ac485d49f18b8e16e42a885c102c215ec7e98fcb1f8e3d6c373c5610a6e069c5c0408393e2417c8c890711dca411403086e7204a2abc7dc8041010611ec7a38f990362022404180851dca1b9c2609045204a11ec3ef87dd27f651aca8084492bf13d1e04180851dca1b9c2608aaf1f7209b413b8fdb08f2400a772d601155f1b9c812808308f627c482f8aaf002200bc02380511dca3ddc84c9045095a41c484281bb10d221d43f1827501123f6c02d943f05a63d1a84cd071155e011c772806100a23ddc017808308f606ec0448aaf0106011c23086e7098240940288f770a6e3b940dd8061005e11ec3ef93fb01c6428484e4aafa1324664041847b155e42144f8905f20e212b482284b91dca018484c8f7703761b9c812853721431db43e480b2a13327c482f8083155e421425c8ee5095a4114373902520e219ac23d83b7078a4274a80886b28d611248509099049e1dc41975099810627c482f9071095a411425c8ee508f61b9c812909d2a0221aca358449214221c4a0d85350b8e16e42a791a12b36400c0cf82710b363f6c2b09192955f08cc3739025010627c482f81e70b8216e42e381e921323b942579071208a509c84e854f0a6a561cacd808f038e00b47cc9577155d561e4f8905f010642647729071284e1b9c81284af208a19fc32c823308f6079c1db83c503d207947bb803f0fd621aca3580e91f3201c4016863b049e0cbc0e5838f0325509e04189f120be426477284af208a41c437390250cb211eca26900323323ddc8cd82730abe15847ed90a123270d9c7cc50998d46426482284372c0e57c284cc6e7010a1a8c041846109813c7633a91928dcf27c482f86e702163c72373c9f120be020c2539045096a3b9403084b3210a19fc838847b03ce17042dc85c703d242647dc942f00aa19dca138f772be209f403c807d20063d1c7cc857b23261584373909d0aa614e45555427a1323ee433b805513e2417c04184b51dca12cc842827d049e0c7c801509993e2417c04184b51dca12ccb014083a84e561c0418f4700f601bc84c4083ab0e509c0418f9900e201fc84c408393e2417c0419191821a3b92041d60502c2509c06e8085010657fc81295f10d264642b02d587284e02040399099a08a426477255ff83ca0a64aff8ee5093241c2affd42700ea411423f9070a84f509c84289f120be07940868ee50532128c83855fb8906522aa13c9f120be04347729427208a079414c9099891a41c24f8c9f11e3a041c84c55f9a13a1db48505099ac0a57ec7a38ee500b657e47dc8035208a1224aff90032132522c136827b11023f6c84287e30d2a20a40448f99036241c284cc6850d1a1a2484c8fdb21420b54a6c55ffabfe3b92b03c1e703d208d4040802cabff57e4aff56059dca57e4b00cfb904da09ec13b8fdb210a))))) (q (q (q (ReplayFast.packedGroup 6 0xf140f2836b1de2067419d868b0ab654f20b4c11306e23b7475e803f085a3b1c11686651dda197ca3c886b10e223e409887711de21a2c38f95590f820c3435788ed1d8904c61b883b7078a273c19782b123d9044e1b88edd08f611fc28c8ed28067020c1b881e703ca11b4019823b0ce22abc1588051009a55e4008802f00aa092c17e8113026256047708edd1d7a3bb432c84970fd614dc43887ff283623e4a9b95591d821c7c778835d032606740cf9428826304c40b48f731e32423481081bb0a6e197c3fa91a682d309d4ad28f011eb63f8c7e3950103763c42098d06d04ea3f4a089c083006619c4158824b05fa11b4abc8aaf00aa01442aa802f0022013411d83710b82171c22395e7100a15f4089820102623d0c79f8f2b1e9a3cd4ad281692a0108067cb8f8d1eae3e547d08f9f0cb2469c29b871f2a81076e47c87368263016c098906d203a3dbc83c95a503461d3cad841318262158c84890311f0219648d38169a7ca54da098c1db03c60794098822f046227dc4c489c307c208043fc413182d23e040988f2682d3016c2aa81e509723dcc7bf8f631df2569433e95010a6a04b4216809d10ea32dc0b487ce897304c478c8f231e125694a80820b8e3e1f32098c1b100b602744809021205a5694a9194450111044e2e085c70afa00bcac08edd1d7a3adc7608ebb1de210b4a9b85370226027403185630ff62aac3df403388da0dc43fb80331dc2579c75d81311dba111c76088051de2158c2e085c70afa08d40f381e903ca07fc0d68afd13920744016839500a6505ca7d95a7053104c623683710fee00cc77095e71d763b742238ec101023b4c098867f2a9a0b04105403388da0dc43fb8447141e00cc83684b901024104246807915ea3edc01a81b10572294caea44b988da0dc43fb8447141e00cc7db803520da06c402e85c10b8e2014848857d09721f74044847b091a232c82044b9a8d61124a009040888f079c2e085c703ca01f41b39598806709ec7da83710fee11b425c86d31eb206ec25180330022013c4858eff2baa111caec8fac8067017413d8fb506e21fdc23684b90da63d640dd8033086a128c2e585c10b72171cb038faf0cfe55a407446d38cde10d47da84a3046a172c0f385c10b72171c0f480532c0e00b47d7807d0cfe3e1c0d8856101d221f4a0d88fb27fe117c27b84c2897309ec7da84a30fee17042e395c903ca56aa236c3710da612e4236898e89733b2c25c8ee08da70dc411d8671155e0ac4028804d005e015412582fd0dce041436995811d963af475b8ee11dba06f44348f118a6e1fd2369cf1100b63cc48368fff20423dcc24c81c501121f8c43a86d309a61b42798c05b2b4a09f47af8fed1ff606ec3a788688dcf1b9caf3810e8dcf1b9c7708ec704e63b2a788cf4304fa3cca77dc2b10da13b963ca87071d41273e4e78ec51d8e09ac7654aff9fbe09b47dd49619f7e09b47f447f792c21fdc77047cd8f9a556257acf4304f63cba529c69b05aa541a507cf9704f63e1a4f8c217041e30a22c1c1a91df5082e1b88ec11da617042e381e529b23bc42c1820a91db0ac436646e78dce23b24e7c9cf04ee09c47d349cf9f8609b47d4498f9ffe09ec7d4446d84fa11b24b0c9611fae09b47db496184ea09ec7d348ed9ffe09d47e147f79d8e09bc76246e784fa09c47eb44b984f209f4762446d9dc209dc7db437183ca12e414c8371079208d403995c52822572a1e4c6952ba50dc60f284b905320f24475837108da1b9c28c87f71f963f4c242847f1f9e56447e347f78b8223ac1e4837108da1b9c25c851903ca0a642e585b90b8e09ac7d788ed090a11fc00095911f5512e61e488eb06e217042dc87f708da1b9c25c84b70c3e172c2dc8107012e023428089608fef01cc23d87f70b8216e4086898e8fef0dc44e743c986e207941e4823500e657143fb89f10532283c08684ba941f10dc049960693e33ffc03982352b8a3fb424b8ffa939f0efc1db842a8fef01cc2e085b90cca1a54a1c86ad08f612e47fa861f1ff6185454d82e32bb90f261b883c902023cca1e4c37111d611b47ff89f100e203747e185cb0792078c1df85b9021a041c78287f7139e0b7480382c3141a33445e595c5016214046b547f783ce07a417082e50fee401c16195f7141e2834048802c93e30dc4475846d1ffe19942e085b91f1607fc08689f1117a273c23d808d05ca263a4f8c0dd1f860f241df81e505ba401c1618c5a939f041c0868665117a552c25b9468857b19c415e824c931f187c0f195dd139e25ee4bd82110432263a4bdc97b0426294a4e7c1e303ca26bc4b6821f139d23b64758fb48dcf3edc1358fd688db11b413c82731f4d11b67d4826f1f850dc62e085c703ca0dc40e586e708da08d440295c50afa23b404b88cb2b9d23b634a839529f111b61b881cb0b82171c23688ed2b72457a476c6e708da10dcae1837115ea23b44f881e5012e043414c8491092e416a476c6e706e2072c0e685c10b72171c337804909561604476855308ee1dbc2be4af59fb63ed24f8cf471f8d11b608086e706e211b404b809111da574a236c371012e0dc40e585c10b8e15ec37381e703d2079423682992b965644a17800d1eee3f6c2428fb88dcf022c1b8446d83ca3f5c7e58fd309160a621b8c37103ce0794475846d1f0e01c40ca819306ba) (q (ReplayFast.packedGroup 6 0x1043319508856f01c408b81c70331082e03b80fa8403084471341e9804252420d3c21f04322b4a0b4c21315b9044e0dd942281cb129cacb40db894e016627b82608067013415e402f810600cc089805901ca05a41b889cf077e170406d802f0daa1ea44b086170b7225840b485c1034e0e7431081c128a5069e2dc89610b821884a2841699fa609b47da40e58cca0ac407281318c7e1b32072c2b1155e064c02695d30da21474a3440db80b20dc43b889cf0eda2abc0288130805f17041df802f0d661a3cacf402f80b2044c3328fdf15fe41d4856826d04e22abc1588193200e56fc017824b205255e417e84992152082cae040598226172c2dc83c900b207a407280db086e12a425696072b2a401c13b8fbb009a140477d40e583d2016408987450ee21db40b48aaf05620044abd40db80b207a482483710792036c83a85cb2bce16e42e085c71e9211ec08980e52b5e3eec0d38277036256f480341e98d2a242c16a802100fa56ec13141a780b642b4ab494f481cb199434a83c908f6579c2e585c10b72171c55782b100a2064c008824b29e653e41c78f4920ea41248568f7b2052401c02d81c52b69016602c86650d2a0f2423d95e70226079c2e083bf078a171c0f280e5155e0ac4028804d03260044017824b29f23bec1c784d328d255ec256876d0af20db40ca819f1e1a069c7998f511e7e3ce479a8f2b0d06157ca9e41a780b61d4c044903d1ece40543ef85372799039634a83c92bce044c07283670ee2069c0408fb329f5069e23d83710b9617042dc85c701b6069c13b8f2f2afa0802072c6d5079211ecaf3811306e2172c2e083bf0b72171c3d480e51f6a3cbc7de805b03d215e406d8faf1dfe157c04e8e991d361b7ca8c41e99f7a0efc2e086d50f521a542e381e5086e0204a7d94032c0e15f40c3957f2afa2dfc3ca8fbe81cb0efc2e086d50f521a541e481130b8e079413b80e5086e0204a7d84ad2806581c2be81872afe40347fa8ee5202103960898277079211ecaf3837103ce17042e381e50af2036c072807d08f206547998ff11e0a067c3a940e586e20f2406d85c70b8215e40898277077e1b543d4805908f6579c0d380e5207a413c7c890530ac606c43ca8e0d072a2e32072c1132bce0f2423d827706e2036c0d3877300b203947a88f531e5a3d343ca871f0ea9039606d803508f6039415c40db83c607a415b810b097a013c27e80da81cb119c43d94cd00c2078c2e085b90c42160c04e89f101c90ae623d82b880b30f2423d86952bce044c19b94fb29f2098c008807d05aa2abc02c8169061641f47de8f511f42413c0d8803505710c2e33281130d2a0cdc13182d529f20044557805902d217042e394fb00fa15ec1e4847b2bce172c1df85b90ee21e9c3b586470d9a0adc0d3827707023cbc100cfaf0ea63bfa0d3cf8b1e663fc47fd8f0503621d4a0b4cfbb215a09dc3b8900680b3170419b94fb0d2a098c16a94f900222abc03e8059079211ec0898665077e1d143d4816920ea3eec7ce90490362112401a956882d31a5419b94f900fa016401094fb02d21e543a38fa30d061d1419e9053085e22ec43c90110d2a08d41e285c70ee61cac7df90b50ca208ac33086af11a105a62e085c70af6069c0b4903d0ac63a6a0d3c5c10b8e15ec7ca8f910abe3a6a0b4c5651d35044e3328371078a171c08982352bce0f2434a8ebb08f605a43b884790ee63bc4760872b1dea018c0d3833729f653e41318ed3004256dc160868911761944774887b0d5e1e5447486ea834f0dc40b487711de2044c3b98eed0e3e0efc2e087a51dea11e476085c70afa0f2423d8edd034e0204adb8ed31dd21e543aa416982261a541e4847b06e23b742e585c1077e16e42e38ecb02d23b0403e836729e653e477887a91dd20cdc34181a70ab615e421b84a9095a581c7678ed72a7a3af40258eb70a023bd427087951cf1069e34a94031da6157ca798ee91d361e5477a416986e23b2c08986951dba0edc2e083c50b8e05840b4833706f20cf4a7d94f91de23b4c2bd80110eda1584557832d1b7d05a60b0811306e23b742e085c702d2069ca7d8ed30af615846fd41a786e2080476281611d963b740f383b703c60efc1e2836d0eda1d9c3b08eed065a3bd418481a702ba014c76785351b921eac6e341a782260f241b88edd0b72171c2a784a91da615846df41699d963b740d98161076e0efc2dc83c50b8e3af40ea816906da1db47768553065e14e41858b3482d3058476e85c10b8e53ec769857b0ac22d1a089c3711dba0efc2dc83c50b8e3b1c0898ec102d23af40d383231d96273c1b481d504d60ce455781932b02154429b8b4486473b0475e8edd034e3b1c2e083bf078a171c3b8857d06e63bc41a0856303a22d1a0b4c37102263b047638edd0b820efc1e285c70402273c3b8857d06e63bc41a085631bf5044e1b88ec702d2044c4e7820180a22aba089c3711dba079c0f28771234207247788ec50d16080419b84471d9e0c8c0898041002206542ad8773025a3bb2223c1e703c6014c1c78154840317042e381e5281a065c03f857882d30dc476e83b70b820efc2dc83c50b8e3af40b48193139e3b143b8877306663bb42a98539061a371c77a87a50f5637220c9c055155d05a61b88ebd1dba3b3c08981690ee6273c55780110eda3b2c76381e7077e) (ReplayFast.packedGroup 6 0xf6c3e350a187be1e427f4d3f50f8e0c1414d4ebb9fd21afc75d4fe99fd234a27ebcfd716f5427633886caa133115402b50918ebe537a846c37b068d20ee1ff91fa8ed31da4a6f431185d60c421a6c40310760d32844c6450c961bc2842c7350bb604a4932473f8bf61cfa71fd5711c7d411682287eea1030f7c4b0507d9d3e35ec36f8e9c8de718d4379507982ce416a83ac2f706d9336e1fb83fd1c210ebe66d83aea0e317f47584f2b882e3caa836c6930ca141a61d9836ca0bf210c1d74ddb86ee3842295c5530a5314ac29482fa85b3376c3dc8e0e814f0b64053505b88061d24a4f85ca8f17217448d878a9f4755b40bf8fa30789415e335824e81570b3c05550458e8a4112829c7ab1b9d0b3636a854885930b341d482c8a09f1d9c0c390498ab2576c2bf50458e5a1de2820c5e30256535281ecde127b61ea2818c6910ed540b613d93048a1301542844d97a05a365c1c38b48a05b0e041bc8b38a05340a46cb83831bb540a61bc837d1b45409639e865091a701344695021887610d42a7501d8b7a4eba80ac3d50535403634d86f0a00f0f5414f5003865e01441964ffb87de3fea7ffcfbd008e0caa7fdc1431f86304a798c4eb23ea53da5abcf311bb60e045ab4b458c861a5c5a2802c9feb09cc87b4ff19dde1e1c7734fed921e1fba7f4c6c71d113f8e3d58d2a9fbf1cb499c4fdb8cca04c4ae94fd782ce058c65f4fd38cda1b327e7d4b50f153f2e30387a89f7b0cac7de824c91ef52d4150479d8ce21b3239fc7490f391cee178873f0e7623da147c785051d1ef60c681890059029e05387bc9f8f17ec3a485cb0b1214940b394609f671d042f68fb29f873ef48d2832a9e471cb47914fbf882e553a7dec32b0cea0cba7ddc41506d53ee61f1829f1f6f52d43c849cf85e2273a7dac32d079e08ec140829a9f6705449d64faf8bbe1afc3c84fa79f4e1e3a19fc407106e0cfa7d6c4df0ff50b2e20386df05953eae20793ae9f5317ac27f4fa78b421e6a7d1cf0506d93e862028407198d3e7e87390d704f243ba7cecf870a9a0db27cbc5c50b6e15427b9c68f1ee53e5634f87769f23238c46d4f8d830652027c5c40f08553e261dd842a9f0f0bc41b44f81841201dc9d74f7f87da053406981f29ef7243c7bbd3a50b953dce34887a89e673ccc87b4f6fa026425413c8fc09e0b1a7c78245cd9242172a297c52f0b993dae3d58d8e9ecf1e1c8824f6386320f3a7afd2ab21ee09dc91b4f5b84aa0e048734f5985e21d841b54f578d7e389a7a9c07103313d469ed8de10f453d3603994f89e8f1d842234f438a6a4baa6b8cd7104aa37ca79fc5fb11093cee2c493d09e73177c271878e9e6b3784132943100fa15fa799d0e504de44fa162c2c5075a0d0a798c38906fa2d22797c60b0846111c10493af0daa1d140b080dd277d3cb61ec878c9e571da43d44f278e82052c1984f2384760cb2412c41d0c16209278cc3bd057d094e1298f1781ba0b1278ac18508de15fa099c43f09d504be0998005025d3c462d985c30a0d3c3611c8d669e1316c49474f0580f2510a780c78505160f3a123c3ed048e1cfc196433f867e0b1a04dc17d01353bfe360828305353bee0bb93ce9df3149ca5f40f9a74e1e3a07bc0f901ed3bd611d832a9de3182c9db4eeda7ee1b22774c13b029a00b2772c2290aa93b86a7c82dc918355d41044825918201e44124edd8c6a547a76bc69b1da701f4a214ecf86fa37f2765c3c3076a0cb207bc0f700593b1e09b802c823f082408f81989c132d24704816519053b162ed87908f9b1f340714ec1865a0cbc75ec05104992b1e5628ac70ca13aee3608d109d6f177c2f18c1e9acf0bcc01649898bd6113c4c4854e968b0a3416e4b3587f60fdc6414aff809a200256ec3f915b92bd603c94f895bb0fdc6a548ed91da0cca557c8d728d6119a555c0230331294e0399430941f111c7cc842293ef182c20e87a893e31ee474e468b8bda1a2a4e7c415079d270e41994f0931f106416e4909809a24223a9c3ef0ea526262e184fe92c31afcaaa49018296155247dc44f0aa923de328875b04be0daa476c3c3057d23a618c82be8ecb1cbc468475b8eb61d94328483590be20d20b6c2f102d9232e419829e91770fbc9d047e5880e4a6a185c4a30615044e24c81128b47078c3f244d58b461352151c67305452216203943a88db17d423642bd8cf60af242dc0612bf51ffe1ef955e8fd7149c6b341e1807e1faa08ac1e10229132e21884ca8d0717fc34145cb8806172a3fdc041229d1fde2ed94628feb1264a8040e3807e038a2bac6990ae91f3e03891b48f7f0f8ca7e475587e247ca3a9c5ed23951d3e20790da8e8f4f4ca33431b87d607da08cc31b023105ce3398172845301541144725896e49d2375c08111951b9e02a88f68da7103cab346af8c0a1882345d3a103f20284a04468388121e622e5c5fb245516ae30184170f490a8e22b85ef0545160e3a0855289fb033460944fb819e516a279c76106d912e678b8f150b990cfe9d2879b0f2e16ac19f884480730a6420e83be801f027401c800e88db16149e844478c1610743d243c582fe10541b443bfa75e0a621dbc0530a964ffa1b8c5ef03f10d2e20e9448869313cc27d85cc867b0d2c1d3834886470e94442411982321c92185c65922b254020b9c05302e50af632a885a8573))) (q (ReplayFast.packedGroup 6 0x498e2f5854f0b863ea408585069a471b04172861d1a463414584858d0b26340c9318d009a47348c589858b0b222c449318b0e9a47165c2ca858f1a3e498c691461d8a3e18729dec0410a6a0c249f551498f0e1bfc88290e3229209ac16a90f4a1ef43dc24c8b71a4ba09dc9754b6596e22d9287bd11721ca441c23f826b224a576c87b4b718d821afc5b8537f80024c9c9bf93bd008214d49f5d3eb08994ef6000937f06124bea5b8c2e51a152d969b686690cca19ac35586370ee21db434880352b2e2dc45b25377a61209ac96b4e6da5ce09ac9574b7181160434171854d16e2365e986929904d64b6a5b8c6f516e2365c13592f70e0e4c1a6cbc0010e0e4a4a5b8d2d50e0e4afa5b2c0352b2e043431282e50202041cacc8b6526f64634986933b09c212440e18b5c96cb1edc3d58b6516e23a2c736850f03864bda5b8c4110ec21d7c531842b1c12065c1f38d9724112d965b28b711626514c9bb8411277a2ce2accd299248600343db81c30ebe514a01ac0352532495492192950f6e126401b81c529a500d613b826d006a4b9c984930d255212643db836729a606c49045597a28e450c88890e122061edc020826b21e20d9c86981b329a611fc88f86eb2b271d9ca7d54d38a6a534a9b6c6650cd61dc43b6959326da5656965928304ee44d2941d2830f0e4a1a965d3010f0e4bfa964d2cb0f0e4b22ac9c6650cd61dc43b6927f25fa55f413591352b264b129b6d36d250e4c0413592cb2b2701cc171854cab2355f4ac3d1352b03041c0868502a6db1e1c386810d26d955fe9438277260155f693f827725f955ee9c58535267555e63b59577a52e0a62ab4c6d30531557e1f3952508554cbe99793310f0e4caa89ad131226e1e1c89a54e7aa4a36a2a50c5e5294118762f394e70c3952862a785bb0c41498e2f59262a6ef1b0c287937706124bda936d26d08fe4972460c40f11811d1e1e986c10e8d41e61759078a6170bc41c6930aa87f1a4c238527b85065284442514d8fee1cd46af50218812080a7acc38f1eb13e2e200943e9df70fac7c54eb782723bea69fc5d51d6d25b62f286ae8aeb01fc2ba462f87fe49ea03bc0770c5d24de2018d3e926324c44b6821d126d24c610982171261046e3a0902102a6453408d8554827f1d04229813f0aa555661fe83f907ee353a4d7c217135d55568868493225d54d619686f9065543661f1878c9dcb061ca9a49ab82961d047728f2692f718344bd496992d226aa122c24521b103e61ec80f89e4f0e6c79340a3846a028a40dc137103525ee4bd89af043e25b2aa7c5f70bf217d4661554d80fa52a2aa5c5851c3155063508650a5df0d9c2bc50fba1f2120487d52e5a5ca120c9774aaf955e0af2476c8ed08b154f63c793a707fa218c21254f3a9be4434a79912e88ef18d423b55378d8e45faa92c3bb07620cb2a91c14303b1547e24d931e939f07944e755199dfa0abc28155019dd24e82a6fd4df2652120c9a654fda9be4434a79c4812235537e247849b2629206e296881aa97f098422b87c50ce60cc2a4fc6670cd60cb2a48d49108b1306e2eb85d30ba2306a476c05511d952762e985d114f552461f7814d009e07caa41c1571f7952061cd81d8a587189c2bc52a7819600b240dc2f310350ca611485510652153a09fc13f005949064fb841d0e9a08224d5c9ab042625da4b4c219043e25a2763c04b1d8d48be9a19367091e449a0d3c1a72bda2ff20d3c219043e2e820b4c1a702d2069c579821d1739069e11081a682d3085c0b4466f8cde115a86fc0451d8e026286cc14700ad14ce3c082f10a653e7e86f922f21b209bc13d8f9ea45f437c13e82731f3d436686c82752449437e86f922f04d609dc7cf522fa54e09b488050dfa48248bc13890dea4fb49f4961826f04f643b2961d0dd04ea48b293ed27d225e09b496148ed87da013c02988eca8d306042bd54678a1a50f26b3c3ef03c64f546b383ce86e3033c1b8539787fe4e5aa31c5f50acd2aae00d8aaaa89317b43aa5445803a00440ae543f8bfa05ac10150258e724092a1dc3f90bfe1ecc1e98283110a248449493f52152219c80a82ff084950ce1fe83fb198d50be1d887a4a8534fd414d50d788060f6c86b54278dbe359296cc6df07c24b62a11c2292a76505ea5d8502a823501c0ec540d870e2e3aa00cc4f041e2c4a9ffc6c301620a729fbc88527b225829f2d3d90f1d4f4617590a8a79b52ec8e881f29faf199433687769c133f5c70447eb8bda1faa9dfc5ed03f14ce61b083ce9eaf3d5c722529b8bda1542947c0d3028207ca394c41d1e8e523c0cc436186c21ca2153c44707d63e2c20e860b04120d747c08a630846078c3c08729079e029c15381f3291e50ca866c7350256433293acf1d0cea56b2924c2fb079d03de07b8f98a45748ac68c4729823a1ca2915c23d1b811ca639482fa8e7f100c3a4873f293a4e5a8fdc3dd0bba4922529d43114a601f40e751f583ba077c5d451f386fa2fd206ac5ef02820352467c8cf0b95472e1c18dc0a36b0f641bb87f7234f4f14a3a51a58e824c2a8c9cf7b279546460b5905aa29f243c9e548c18c122302877c4030e7d439e420830e87d30fa493b478b847a34a214ac3db052a0c2417f878aa1af1b7c141927aa1770f4c18940d581aa07d285ac3d90f1d1c9e34e8726a15b04a4aa850a98506) (q (ReplayFast.packedGroup 6 0x141a1a2c241006a36943b687710d5619ac33286691b8e0d1420692cb0a6a4b7a206cdc71b5e0df46cc87670ec2372c9b685870f5e4cbcabf958721f10d1635582411b5e00d46d2876d06260df46cc87670ec2372c8fe8dd086271aac120955f1b5d09063b687710d5619ac3328669006a194c3a283df1f5238741c192cb0482398c39a92e9248e4c4429b87af1cde56043b0875f1bd60fdc1758313107e211c43b83450ac209b4979915f1a4509061c192cb07be1d142988555024643dc9749247262209043dd87af2a1239bcac088710ec2506c6f5859f05d6059c189840d10ed43de2988383259645c497f878724960904a3c8871283643dc2cc82210b3543de2aa90f70b1a2d9c0a2821f18294bfe1c1930d0f7643dea508e6a9f531db43b8866b0cca19a401a90f72ad23ea48b892ff2b320de41848ddd24fe1d9cacd5599a596124424c92f7021a440a97fc7710cd61994334876d0d5645c434887872b324bfc96555998eda00d41bc83091bba1d9c9365171a5be0c2492e878724a93ea67d483791bba1d9c3b08e411c9256649c787ad22e1566e72095998b1645c6a508e449f534e74965917125d238a424c85eb1f5244140848506aad31db43b8866907064fac3b687710cca1aac334838325961a44ab492f18eda1dc433286ab0cd24b2c348878725ce11fc24c92f108ea440aab4d2eb261a4bfe23f849925fd49b633486650cd64a1c92e926d253212648af9590aabf19a43b8876d27d74ba43b687710cca4b2c23f849927d547f62c387af271d43de87b876d0ee21aac3328669006a1a448fe955f1c761cd4ab483791bba1d9c3b08e411c92161c9c787ad0c3a3912ab4d2cb08fe126497984751a45557e3b687710cca19a401a86ab23fa1a441c192cb08fe12649f592ff261a4bc488187af22be1d7c9b653eb8eda1dc4355869125e611d488252ff8f0e4be6883847525e947f68fe8e3b070648c696f92e8a1ef1db43b8866b0cca19a401a92311c7639fc1c19171259643dc96fd2eb0f0e4b9a965d2cb25f943de3b687710cca19a48b8849108fe1264941930d25e2440c3d7915f0ebe43da941c78709ca441c97d810922e545c698492ff25d2124424c84e525f244140849170a4631cd491891fd087e38a41c187af25fe43dc2c3959aa3fb1cd499792e90b0e0e0c1bc8e410ece377287ccdc7087e36e23c5c78b1b9943de746843f1d5943ae703843f1be91bae1d883b30e9a1bac1b44d23a1f214d488246138bca153a28ac26b21d500d633486650cd61aac3b8876d0d2200d430985150a6243dc8fe937925be4a0c2ca8d22a5074b2c941826b259201cc1719442a5bf0b94086808b05c6041c2a685031d761644965924da50609ac9645231a71e4a7c98893410b0e09ac21f847f1d0a4b7cac99364a3fb1db43b886ab0cd6199433480350c26145487b810d05ca341c36393eb1ca144562c287ad2b012dc65b88787222a496413b92e8a1ef565417290f726f23aec2c89598a1ef0b94aca85310c3a43dc7358d290b2a348c0eb955f0e9a3734926823d2b2143de2c985910b0a2d9cab48e668a2b184c01a86690cca19ac35587710eda1454aca82e521ee4ddc731950f0c3a30c4754858b0b2e3a945c286d3042632ea87bc2e524c643dc75d9267246143de93182e52b2a43dc3d691fd0d8e3944746858b2b371d7c74251fd9a0e34b42c591fca1ef565417282e324c643dcaccce510d8e341a5b8cb71222d5606737875f1ccd493624c848d25c209dc9264f67ab0256441358f67220d5646872878721c55606ac087871ebe445c375847f2249560688a90f508fe1bac891540d8ec237aa28ac613006a19a4332866b0d5618f431d87710eda1454086940d2b02189475445158c2600d433486650cd61aac31e863b0ee21db4a0695811cc62e142cb92cb07020e1c7038dc705e21452ac0c555008a026400e81072abe0554a73c3eb277d5036086808b05ca0404083850326ee1554a03939d28420ef41da842aa73b170c2da854ea6ef34843638e7e8c2700d433486650cd61aac3b8876d0c254db66e887351d5948c62f287ed0a9d4596abd939c9ae34ddc94a4b6596e62c540588ae88c270b945b2955f0c2656449188d7122ca2d9c93f925509324382918cdaf1676021c9b69134a2cb35c411e8b149ae34db41c392fc8c27557c17182e5021a040408386251ae2184c7449165070e2dcc58a8b67047a143400051659b7236bc59d850d0b2e4da2744d40d1b99184e97e92e70c264c326b8c10d0c4a539c045854d1b2e35c4736958125fa184e97b916f0c2613847444d71a4fe49548b28001001a48c427086170ece35c2ac0d37704d60c2496292bf0c2637325b2cb652b0256460eb836729a7534c870910304d643c2a69d4d304ee09c491854d3a48609b49544b65a4c61874ac88d2316ca04349b6c1c126d92d96281810716ca4db60e1910296cb07145b24d23970a2e3c2c88b6696cb490c9739309261a4bdc02084990c260704a6940358cd2199433586ab0ee21db49b68b651a4600d4ac09596a7d7041c2814d2396ca4db433486650cd61aac32987710eda1b049f58d22a8a70104135945325be207c29a942b0899514e121826b06124b7a95dd26d257609ac97a53eb89a60b9430e92631a320b8c3db93eb0a2643dc086937ea7d755a468085851a05) (ReplayFast.packedGroup 6 0x41c13383671e9a46cc8bc933f24261d9c031803b22be090c98e881d0ac21a14a35846a80d3054403986c10d7e13641a280390cd219ac35586530ee21db4348849108fe4dfc2b887671e9a4aeca2992370e9a01d408483170fe60b648b591ad23fe01a494e803d06720b0c343844d1046096a2b8c47f0ca6457c93693bd26c901ce26c80390cd2199433587710d224cec6cb847f00e653e49af876722bd13661a28151006a19a4332866b0ee21db434887ab0f7213642b892551cda0d9c03994f9241e1d9c3b08e4322be158498c45718f0e1bfc92c933d04d6099c95944d982a20d1401c866b0eda11fc26c87870dfe15c4934936104d6099c95c45718d561a4423a44d9807211fc332866b0ee21db42b8935b09b235c22b8c03908fe12440a887b90f561edc33285350ae204349a34571806a19a43b6915f0ebe15c4a2886131c790d161a280388e63010412146db84ee451a26cd59322bd0b6692e929f0a6a4a1a12cc83f260103de20e82088073054401a86690cca19ac35586530ee21db434880391c2a1ee426c825901ee0df46c942598eda1dc4355866b0cca19a401a81511c2a0f643dc86530e8a0e0c12c923126224c3492583fd085a1cc435f86bd045651043fd886110d64e943e086db0f2d096626c81510d221db43b886ab0cd6199433480351c2a1ee4329838324624c44986924b085a1cc435f86bd04561fec435946b0f8229ac955825910ee156c16c4a6b95ea53ec6f091af25ea0b54233930e90ef09b4346910722be4bd226cc1510d221db43b886ab0cd619943348035007238543dc87611b5613641c192cb261a20fc35f8e6524c6394a26cc7450eda1dc432986ab0cd6199433481510d2200d401c8e150ece36ac1ec87b907fa13645358a6f070651049189311261a492c43087310d7e1af49d287fb0f2e21ac36d87c089b31a443b687710d5619ac3328669006a054401c8e1507fa1d146d583d90f7217eca368241a76224a201cc0391c29054e91e86f480730bf432987450f7200e407b837d07122cfc3b3876105e22d8c5b48247065a0ff42fd8b0907de1e643608adf12424e9caf240f7a4624c3492586bf0d820104ac440398662549431b863d0c7618e409b955d028e3c9c01c83370532559c3b58a6301ee108a01cc7b90072054c12086c1043e2ecc5f582f1048d0b6616c87670ec239a216ccde70ebe37b2120d165043e303a0a9cde91cc20bc48b282470d82341201cc0390ece378a01cc6370c7a18ec0a986030f4e0a6407b803882a718e4abc4151806a19ac35587710eda09040a881531c3a0e241be8b671bd6557460a821f2aee39aa0a9c15104821db43b886ab0cd61994334803505b24cbc26c815307120df45b88bf70b1621dc5c294a1171d21de3b686650cd21dc4355866b006a0b64997824109b205440a9838906fa2dc45fb858b1e4e381c75488770ec20bc475682470f5e4ddc99d4bf79d4a3c9c5c54b718b22161c7578b8b1c16557494b8c37042233020a9c1530b0e390226cc76d0ee219ac33480350d561994120815105b24cbc2ae8ecb066218f431d876709b2054c2c885951c8a2d6430081c70c4218942d985b50af601d418b81092842437a26cd52506fa1364aae8bf72ace0844642455d96e2495413b911085b305443b8866b0eda1aac33286690aba0b64248847f093214d469091232286438c7b3826b0ece53ec87a4d219a4201cc03a92b904d649a2690d425021a4d22375c5e724ad0b66120876d0ee219ac01a86910d56199433481510aba38cc16c87670ec20bc419686eb1a421ebc7504d21a71e55ec9a8959508fa04349b742d986fa14c487582d9271e55ec943959504d63d3496442d98f761ebc16c8e131a0f179c9f148778cd2199430e455d8aba124423f84990eda1dc4355866b0cca19a401a824102a2054c1be88771c0e3c9c26c48778eda1dc4355866b0cca19a401a824102a2054c1c487670ec20bc419686eb10ee1ebc7568f27172521de9a5810d224915763b687710d5619ac3328669006a09040a8815307b20cc409187450aba55747938c310bc60df470387670ec20bc47528ead048e1ebc2fd8d2124da4e2ca368297124220240f7455d8eda1dc4355866b0cca19a401a824102a2054c1be84d90ece1d84178824707122e4c58a87af24da4e2c14b9595020e461226cc3891695054ea928e3b1e4e054c5ac8087070237743b38e410b1e44d404c807100e63e1a0a8c3450eda1dc433286690d5619ac01a9231259609043a28e1d02a2398c41f91150f5e39acac08e6f281a4b2c2c48b672aba30541fb883f0f5e39bc30185250bb60f6419881230a6a4c2426c89131ca113660ee86c709b2139468381ef048e201c174884710b215741a3483f9e864c421a2c76d0ee21aac334866525961a441a292f127d50d16975831388fe126497c41518cd209040a9876d0ee219ac19881511e4e199435592cb068a4ba441f847f09324bcc1899104868b19a412081530eda1dc4335833102a23c9c33286ab25964b7c1a292f1107d0d161a2883f96ce086c60a434588fe126497a9107062701d404c42418eda19a401a82411b4a0d1443b883f062521de2aa8389167605145f2821f2942373241fc76d0cd20d149ce86ab048236bc3b8866525964b7c978849109324c3497d9283220e04246dc840d8bd6)))) (q (q (ReplayFast.packedGroup 6 0x17242db81930632141206dc0db10e2003c81182330cee1c747ec847b1dfa098428486310ae6423a318c32103b515ce2e2872d2ab60c7c0edc2712001036e007847b0942128c06d86a504fa09d40ed94e11f91076e21b84610f0a17241e685bf0b6e08cc02a82290cee142423582611dfa0a4c38e872705fa1a6426985310ae63f147f38fe11e3a53a47f288e50e3e076a088c6b10dfa1b2206dc00f08c211ec80f85091dfa1d0432f4065801e21c423d8ee31da2142477e80650cae1d04777406590e23b8c35e80db0c62003c76882330cee1c74764847b1dfa14c428482fd10e23b8c03288e511f209cc39b8ecd06423bba06dc233001e3b4433b871d1d9208b423586991dd616fc21b85b70f0a17241e687271de619e423d805510e23b8c3468ed901b6019477388e30d6222dc38f8eef1e3a09cc766406588d61a64775826109a608a414988711dc6036c773857129d1003e007849b092e124c76f810d20b1003e438847b107e3b8c03a889110e220fc771847b00ea011c21b82330e3a093c7ec800f20ba1244837400f845a0bf404c819f085a0f2c2e4810302123d1478d942100ca00b486f81111eea003c29b906e90e308cc3358652907f126483748238f0a207e3c0881d8d321bc23fdc4c528311e765ae86c716111d6601b83548e3b1e143c184372a811bee24080e28d7b3b64346c49d1dbd197e32a8657213e419406d904c89531e143c084a88ca71e143c1843720d9184e32c90368b3b00c432a95828b371394a3745739fa23f247e680db1fb915863c285608ae31e1437e8ee70ac30ac43ce455da0de123c76f454b8a963b7c81f8483203d152e2a58ed1091a405a2a5c47f09323b522a3c547203e124c82c4547892e127480c416982d2235428dc51b042a083c602451b9926086c5d444f58ec615e226ccff300da3f12256cfd100da40e2254c6990df511ae3c28783046610d433b865088cb196c29a84df0889118e26f865d23e2146a226c06728fd0d963da946c86930fac0f943458a6a197c39b4339863e52ea18bc20905310c2620887a483631814207820882e30c84469416f87da4f1c78086f4816b01c402284628083010405a912482a311ec01ac03528b9039e073815126a212249b74151891a127c9a540e7a26e44b4242912480bb3d7c138805c807300e49a5931d09224d42072c3070612479a05ad31d09324d4202ec26b21c90106020913709064cc2020c47f091a445a01cc039266211f49b7403988c2121401c4005819e140a001c0350d2245443b880410006441c01a84b728b9000e3b89301016a48340d8805d000645cc01880890ee24c0405a920d01ca4bd42b0805d2a91000e3b89301016a483407292f50ac201740d8804102de46bc232887b10fa2204a6694c70fc60224001800501ce05c40a882c1066e3784955416f8ee201040a8844b255505461368319249503963b880410eda021405a9301241a06c4254815122b6134c02e80350d220ce497d816f01ca0c5c8b9930d235e00c404e80890fbe1f9c05b8297288e492a19cc6910eda1dc401a8041016a12a40429301241a06c40a8915b0a160ce422e901120260d1427a83650a950d16020803509521db43b88085016a4c0490681b102a21174348915b0672151c2f5901120260d141a483658ae611c21a2c0350d2214149359425099a1d640f44339810a4c0490681b102a211742f593ad08e10546988805300aa0cc40ea91dd24960c3459740b580821dc405a92f509521d3205ac0410ee21db49889301006a0d9c95580b50a6214e48ee805308be117426984b325f64c0430a88f4816b1dc41b392ab016a470445640b58ee20d9c95580410ee24c0405a806102a10c66157822882a307042cf861525f6462c8b9806380620222020c77125d64c043b693110082441c3fa88750fc600dc0318151241a06c402e808884b70abc57f41518ee2054497593010eda4c4402091070fea21aca35806304b6507425e4313914a15ba12dc74d25ea0d9c45992aa82a300d434886ad0ee24bac980876d2622010488387f510e2506c435946b00c620fc01a84ad25ea0544034859b255606c41b3920c82a3441c03087f510ea1f8c43888f910d651ac32f901120261a442ad8561241a0d9c955826d24960544028824f049a0bf41928319054a1cdc1e7871d06ca1dac20d879f083a4c3c5c48467235d054688380372b1e4772020c0630eda1dc4980883f25d64c4401a86910082167497d40418cbe05442ad915f25ea158490683672556096c020887884b7457c45992f482a3054430a859882a3197c4578041a7f61114a3c84df09c2010498691730066492a034c68d290d018e3b892eb26021a4423d831280734c9c23f934a806b00e40a886690cca19ac35587710eda1a441a280350aba018c24c847f2b2e3d9cac8876704d601a47af9125010253e2034c78722923cd487a4063ab2a55f489a4035868a054401a86650cd61db4348806300d2096c7a687610455096e9268243a4fe09ac962422b8f7201ce3d58e3480d31db4332866900c64cbc216834502a219ac3298691250e4e3c9c5822b04d6010418486bf0d7a1b04964824304ce3d3440e881f271a1d9ca15915f089a4d4439786850f81018e1a281510cd2199433586530ee21db434884d900e61b04034934124ba45c413592b50896) (q (ReplayFast.packedGroup 6 0x145c8e8831f1fee09cc7e882bd201a418a28bc65901d24fec46c84e520ca16dc2e28f6d0aae14ec68686c10d4d12e6149811300ca022405b905d0cb2003c83084b920c61ac437e82af1e26139425dceed01d112e6044806509720abc78944b9811201948308293022602dc82e8659001e1e143c0803d09ca03a4437900d0fd23f4413a8ed90202561479e444d8cb2003c3c287810cea046c48490611e261394074886f11c612e4149811120c640347e8827504e6113225cc675049a562c0238ff704fa3b62226ced9289a3fda05bc06509fe046c335808902260194230800f0f0a1e0c1199061016e1944348869520ce12b4226825b1e25113632e80e910d651aca7a9058816f02240329061022619ac27f89091e26139453b40898f0a1e0404495a90112044c28b84df09c2019427f878102363c7c48e890881131134032811309fe12e4845866b0236426c26f865d001e2424790803d01d221bc43a87e90fc612ec7758061011202dc7a5844b1fc209c480491a1036a3df205bc09d1cee1b0405b44bb8cd6242479085c90b7e16dc2e2916305260404ac28f488973044c226806509fe046c84d84df0e1639da226c06509fe044c23084b9001e113408d90870e0a12ec72d451780ca13fc230800f0976392a25cc7850f0608cc33584b90ca229dc26f84e10f0a1b2c4848f1e897319ac00787850d9611344848f1f09c21aa4725444d89be093e3808e768227019427f87850226408c335824f0d96409a127c1132046019480c87850f02093c38095a92055093e08990230cd6019480c84ff1cee138c4848f0a8227019480c84ff001e19fc0898f37089a21fc46f811b044e409a0eac4e30a2d046e3c2909c8227044c7f7827d02023b42089c67f0d460194230800f0f02040476884bf00c209d4a3f8fc910fe01e440282db05a6237c819902b1ac2397436f87950c261a9a019d073006612e2075c3b90b6e0c7c0e68159020e07e2074c03d0b350196075806508c2003c3c1810d098203a48118ee300c2046c33a91991f2e3dd43a18113037614dc19081d50f924004849827106ce3f6208dc06501d2423c2b090950f0e421a074c67f021a03ac007811b1da209d47e486bd0ac240ac81382bd11ae51ac22480e920660d9c7c7411b849e19fc03280eb08c2043426087830a8e046c2cec67523320efe1908f970e85046e2b080eb0cfe043408d909f1dce1fd41df886a823703ac2e285b70a9e01940868461098219fc2ce867102363bba338c00f0b9216dc29a87870ce21b0435f8d010d923932338c30b1ded167607586bd0a96003c33890ab057a236446b93fb28d616742338f2501fa3d3a338c67f06161c2437e86bd2161151e766856104ea160c7e2854720160c2c37e86bd2011151e00785c90b6e19d48cc89091f2e3d8428385471e0d093e33f806501d6118408684c1001e17242db827d04e63b4476486850ac2093c33a919912123e5c75f85071d72151e29b84e51c99093e76883751dde14d40d98ec306ce1dea004c1bd0abe00243e441b38366240a075c00f049e19c42a38ffd20fe09f41398edf1faa1a7c2b0826701d641cc83b8aaf1e811bfe34f868d84e23f62338c24f00ca41bc83f867f0ede41ec80f906f0cb2003c84186711ee2038c9fd88d90d4e1c243464671969a19c43c390728de3003c353465f91b20af21dfd46b10b5093e2a3824f0cbe003c2df83c1077e040c2df83c1001e0efc83b8edf05b609d47ea46d784e63fba127c65f00ca1184007878120de407c83b84c1008e1b5ca26907b0e3e24745a6824f1ee20bf43e646d78f0a1e047fe8273201a3f520edc1db1fb11b2615785068d7b1e143c0900c8d1b158483946858ac23b9a32fc46100ca151c3a2800f0f02420c3ca87031cde13043ba944d0ef9160e802827d1dcd151e032906e823709d47f240658f0a1e0c3c082330cd6151c2c1851d0a42019435486510de2046c83990770cbe41fc84187950dfe2b4232fc76d21061e1c83d411b84661e0c3c2866b0ca2009c0f485b70032415c08d87810de2018434686bd0d92197c5688ab7158e14d43d690368cbf1a14217800f0cbe1b5ca458a8f125621e439987648d9340ac84d853514f61afc55b46bd8d7a42bc3b690aa8d7b08cc3c187850cd619443c086bd0eda42dc84f86ff15a21eb456346bd816642cc81991991f0642e429b86ff156d1a3623085bf0b8a1d142af85791529197e3c08a8915761afc81390730a6e14d47bc9199213d160e08285828c63397436f8e5a8b07003c2df83c1077d157608183be8a8f15840868ee71da219742a3854b9fe23bda2a3ced1001e466475f8edf0ee61db47668ef30abe466a032c7850d95003e2a3854b08d61a4434a850908f63bf4032800f0b7e0f041e385c50aba46840a5836b0af2160c3188ef3091a41fa318c6311dbe3b34764855f03860cec5a34631891a3ff41388fd48b073b547e682711fe5152e032800f0a9513fe2e485b70a0200cc27f455d8b6e17142c145478a8e01940078ee3208612342ae4547801e01942a38ed509163b7a2a3c48f094640fa06dc57304c10196007847b0b9216dc475810d020e1414130806501b640fc23e905881b7124423f903880cb405c80c8485203d003e23d85c90b6e003c06d80650c6223ac08681070a0a09842a3463190e2408c130810d0ae7) (ReplayFast.packedGroup 6 0x19428584ff001e08cc01f90231fb200dc32e84df045a51bc43582712002145c84780812116011c343804c810310dc3c287830f021a6448e8650808f3d147ec83cb0782011c845404da0461974216850b00f6013484586b10f821c7c849869d0ff5013616b84a8807f00f4003827504fa3f1428b80b6807b001c042803310e2019428584c5006621c400380650a1613fc08d908704ea53847ee403380ca142c27f804d0066046c8234033809a405c019904300ca001c00787850f021d649fd827511b23f3480682bd209500ce003804d202e00dc04280650a1613fc00787850f0608cc3358081208e197426f946f10de238c0198293007a412c3478651097a297a01ec70129d100ce026901700ca020482384df000e00dc007865d28de21ac335842d0f0a1e0c11991ed10020064328869506723f34826827106423fca003c007009a21c476a91630526405c33580650a1613fc00787850f0208cc08d8909208e3c3c32e84df01d221bc47180330e02044a019c7850f0653a4825868f150a1942003c065009a003c00390171daa410c04090470e16041c787803d08c6185481f4007800e00fc01980810f0a207c84d408180ca142c27f811a8067019428584ff0066046c81340338cf60194382800f0cb21a9c46c93fb24e602042e485bf0b6e17140194081801e19ec03287050cb21a9c46d88931d0500fe00380650a1613fc08d9086800f10dc032850b09fe1e143c185b70b8a08cc0038081007e408c84584df0d32194433a908f20de153c29a906f0a1616fc2db861f011100fe01f902b04661e0c3c284370d32194433a902f00ca1c2c32a800f0b6e171480f854f04ce3f2434086a711ba506c36b8065001e03ac7b286150a7206e42cf403f807e01d4119871d0cea53ec3509403100616fc2e289072bad00fe032870b001e00fc83b81071e4200f430a8462807f019426f870b0caa10dc3c2878304661a643288675007e02de7f287871fd500fe340827304661e0c3c284370d32194433a8065001e00fc8ac9464807f003c01f803d22b2003c2228531016e14d40b840b79ffa03ac7b84081800e10dc032800f0f0a1e0c1198ee31dd63b4434c86510cea3bbc040822711b24fec2328ede81033b8c3408ec90102242a003c065001e001c7718ed10cf602dc75c811124e502de0328ed1001e242433a8eef025a3b7a023c2dd2b19001e05b867b00ca1c04358800f000e0af446b88db11ce224c0238f3701fa075478540478dd20b0416195db1f91001e0078065008e19d405b867b01c6003c0328007025a4fec9398171820e3c92096c3bf08c9001e03284df0cf61954007907b000e1114088d3fb01c5001e216867b0caa1ac400782bd11b24fec3b2800706a9011e05b8047049a0abc023824d05261954032800f025a3c2c27182bd1f220442096c047049a0a4c33d865500ca003c26f811111c2038e46c8226816f011c03287010d62003c811865d09be02dc1268909052612ec78d40b78cea423c032902309be1c0428584ff0b6e1714837854f0a6a39fa044c6151cf90196026806501c602dc096904301123b8a096c87102e102de0718065016e0134096904304d20c2a19cc6790d1e1a4434a904b20a23f34358871f045a1f02185c04d06161aa40268ff304661e0c3c2866b0ca20064400802b004e07a402682711f9a0b84051430ba88e0b4e7f9869504e23f32096c0e310e2408c096900104e23f6483788712bb60b4c7a2805b04661c7433a908f200200dc00781c52a2104b603280b710e2038c28b908f0f0e4252071c04d01c604b480b8823205504b60718065025a0c2c04488231dd50c2e0268171821a3b52096c065016e0134096817104d3145c2264171809a12ba096c0e300ca02dc0968517104642ac0b88709216105c61348fe10d0205c2134d4fb06b642bc33e8171861641da096c0e3104609f480440e380ca038c233867b016e1bf4096817127f609a413e8fef1ffa402c43491991ec109a603280b701c61bf433d8467025a05c49fd827d1fde1fd47fe41718cf61bf432a800f04d104b605b8655001e09a476880b70caa1aec00793fb01d23ae448486750a95038e0b884670cf602dc37e8655001e12e446c93fb0a2e04b42a38ed11dde03a40718eb906723afa2a3c51727f602dc32a800f04ea3f247f280e901c63c0c7ae8339855e0ce228bc7830b3912e605b86550de105c6233867b016e1bf432a804d001e405c76a84af22b2003c0748f0f055e05c4a5d904d063e038c7b444af84fa3fca233c0b7009a003c0449017207e0af446c93fb10d23da48cc844da09a1e1c82a43bfa7f6197a044c00f0b7e0f04044412d8b7e1714ae440b7809a02dc2b09046822756a482540b790e202dc2b09086816f1e143c0881d0ac2409c84d867b0ac204347738037001e1e143c182330b0609d47ee86a129f620a493a833706b63e6c84f80b320e6158c0964089895e1572032c4ff00ca046c8304065811201948324089809a40e4438905d0f0608cc33a91990e3a0efc7e882731fed01963c3906a809b019427f8113011202dc82e844d20ca046c25c85171e260134a5d824d0a8e0c7c7b686fb10d651ac007878101fa3cf4233891d20c5151e7fb827d020e3b6228bc06509fe044c04480b720ba113408d84b920c2196433f800f0f0a1e0407493fb11b2))) (q (ReplayFast.packedGroup 6 0x1bd421d446794c6192432180f508cb1bd42114463948608644da444d882236c2222c9d70426265221dc54903390f3610f898481ef1ca407b43bf8f763cb21b4c21913750d5620e948e86a71d1419cc41502fe0c72197c74112010c2e0a2830a845b10dc21d822c84d309a497291008643192431d8439086a17bc06785070eaa1b3218cd05f061d0c2e21a843b2535076e1f381da85af1074ab342d38bde393a15ec9610d7e245c44684ea855f0bc420b84f284d343ec247849b25c1099e1f383971b520eec1728fbc849f0f7c9e987f6845b1824a344227812e07620edc2f107160cba0eac2f10716102c1b441c5881e551a0dec4171eb106ce2fb83648017002c30d417182e218920c9c5c10c4105c629080ea827f1d0c3bf411b82362a143638a0482371afc36089ee81d7299c040c0eb01010446207919c8103020421b8111023611fc24b8491268904be302812d8bd2188208dc437086a046c98b849d2625046e24584852641044e20c956681d316c49d0408188f6190c31d843701d20204356934c810310dc0748435262a0204249810d268503a6040843502220434074411188f6190c31d86ac81d7043404040e981d24c7c240936681d3121c23e9328810311ec321863b086e10d404086ad01c7537c24684a309324c5a06dc47f0916443a05bc6490c8618ec32680b7158e1eac56540b78f5a1edc5684081810218ec321847b086a10dca7e86ad225d020631d864308f610dc05b847f010102de21a843708f6190c31d9109221a122c356910e80ab181c02a4089892e4472040c4970d5a4472032c419275d0186248847f223101662f193e92bc9015621b843b2ba1013604b84bc808f29dc2888aa0807f085c1098ae8807b0d4caa1403787c61b042ea878e80671444725400f8a1a144c73b40098d661bcc3654007800e00f4004853100a9002601e803700663fdc82c800708d619e428482fd001e16fc1e083c70b8a00fc82e88710d221a5481c90670af20dac25681b30f9200247c981c51eda0adc76c403f807a00dc0198ff720b2001c235800f007e46647b681bd008e418c34c869b0d2e40e425687c920cd011e01b803d20b200cc7fb803f23323db40de80070a120bf4007831903263c4c83082bd11b21ff40f6812e807f00f401b9059000e11ac28482fd001e419432b803f20c6011c15e819320c1011e01b803d000e11ac28482fd20ca195c0198ff711b2525439b871f20ce1a7c1398fd0806700f4019403f8d321a6c34b9039095a0134833403d8ac2043401f8059000e142401e832104520a4c33b8435001e1e143c1874114c2134c2c1827d04e6195476494851dd615c415e8f9129d100fe0868059000e142401e832108d619dc119803f00c221c438e804680c33b541699042807f016401f8007007a4664235800f00ca3bf453084b309f23dd47718f1b037a01840408fd90d3e424c22488810fc6018a040c2711dc5019600385090e8200f202cc03f000e142401e8321233211ac0078f61021a3b3402c81bb200221c4348869509660b4c80784d91dfa14c43e44059800e142401e832100b23fcc25387411df9016601e9199000e14241908f611d9a00fc0dd8677086a003c3c2878300c2016480784490f9221fc29888df14c209d427b8fc50b06521415e900880b300f4003850906420164235403f800e142401e8741000e142401e83211ffa3bf425a84b31dbe09f4837403d800e00f433b8b4d0b6e17142a98efd0a3a298201ec00708d600f477e84b5096600fc8008ee31f2a1a3201fc007007a3bf425984b508d600fc76682731f2a3b2201fc007007a3bf4259846b04fa01643bd403d800e11ac28482fd001e14c401e84b50966129c01f8ecd20023ff48058ff30cae01840268059201d00fe003803d096612d4235803f0d3e019413e808080cb001c235869f008f1a34771403f800e00f42598046807b001c284846b021a00fc01e8065286e043413e800708d61a7c040c2731d910196086803d1d9a50dc02cc69f04ea3f1201fc00700b20434298846b0cf2003c438868f0d221a5401f8ecd1fe640147fe9009201e3f1421786b1089208b443c900b0cb61c7c468403f878e0f04348869506d600fc2df85c50af23b247798ed51dbe0cec2af8de6807f1a5434882d304e201847ea8fe7038a1f2201ed0011dc61bfca1b4037807a00dc003846b007e019434f81930101019601f8065007a1a8c023800681033f74139900480cb142c00380558ae62982026c71f29ea525c39b403d809a00dc003803d096e015201ec50b007901560c99086806700cc003404d806e001c23581931dce00fc802858304e2421c34a8fdc807f001c28580338ae600cc5304037806e142c003846b01b60c642b9803f096e1a3c75c8eeb09c6093a01fc0070a1615cc530831901b6142421a83cb0b9216dc2e28233007e130c080808d284204fa023d4370a1100fe003850b0ae629842848677086a1e142e483cd0b7e16dc11980330e4e50da01bc0070a1615cc530803301b600dc235867704661aa404284c30e3a076a01bc50b006e00f606d8006806f001c18c85bf000e10d411986770b6e1e142e483cd010a142c35184c30e4e1aec284850514c250dc019c0070cee01542db85c52bf9001e032850b000e02140198871006e1314a704037807a00cc4388007010a) (q (ReplayFast.packedGroup 6 0x180c18445398aa656742a74535887e139a28cc5e924ad0aee290862485570aac15d83ce8a2f180c37b408f812a023c01644ff8142012c00c44f9a75e13de1d881f889eb1d842d544f38e4615143a144e58a061b9c00044e38a4a17d42b444df8c02149c27a44d9921a48ea25dc17903060c2a00cc019228912e600c88c0896f0064a8044b380323c32257c019282111d600c8d6688d70064763446980323ba222ec0192049112600c87bc8137006404d43cd80321cea1e5c0190d150f2600c875a878f0064aba436f8032501a1a2c019281102f600c80bc86830064a254077803201da18bc01929250c3600c8650805b006401642258c0e1d7c3d0420d83f205a20fdc52503d3176c8a641e18a9a0db4a18411b8236337435f8ce082371b1c3608db880df0f8c623406d80aa50045de406b9d3635e436f8e9880d318c46b04003800e3f0408d81e920aa07ec84a806f1f0a01ac81b8663210611fc0f0886b28d6000c7f5822500d1000e08d81e920aa07ec84a908300de3e140038fc100d640dc331847f03c221aca3580031dee14dc2e285b70aa211e4106862d1f4a12cc72f400386ea112400190b880d700640f4905503f6425408d86690ee242e4344806f1f0a001c7e087850f0616fc2e290830af2157c186806b14da21f432894c70d2a3fac136806d1dee012440c8fa50682558a186d08303f64254334806f03d2415408d85b70b8a123477b804924e21172112c7712172157c841420d8b7e171423c857a80d701a42348feb00d611e47d241fb841a07a482a90832172157c24585c50b7e15e40038fc1077216dc037827b1f0a3bdc0838f2903f607b4608420d8236001c7e0826f04f63fac3168ef683d3001c7e081e9212a09bc10641e980de3e140f490b90236001c7e083b90b6e0f1c2e286930ee642dc199830d044a40dc2ab853b1442194c33290a721061c7c330834511fa1f446e386c10e61089600c8f85000e3f0485b830d078e0ee419987850f0616dc2e286690ca2420c2a98539144107a62df83c10e9a0c5c112909521061a74a7287850f0601d40f48ef70cd2126481b42258d3a089423a8ef6844b001c13d8fc0841b53847f5411b800e3f04809811b04ee3bda08dc10d000e3dbc08d9013000e3f04106826b1fd5083608383c906dd046e835811b206e1244841411ba0d6046c2e485b70e4a420c24290550a32041c282411ba12a1274841406f800e3f0403790131ede09dc1358ef71fd60f240838225021a0dbc8419037092241aa037c019000e3f043c287830b7e16dc2e2806f1dee09ec13690951fd608d423c86951f4a19443b98669216e40dc841854f006a14d424c90b90afa158c72f406f8b7e0f04a9f8071021a01bc7d2820d20d63d5408d829903fe32c42898cb286df429c83580071f820f2c2e483b90b6e141479482bf09c60a5c67e436988223f2a1b2c3e5016224420b8c1712b662ef41088c4e864308f414e430b803202fc953424d8032031c8e34033802a5322007c00f00663942116c4d30a1a00cc72d4201840208b48bd84df22e908b627184e5263d08069b4918309c24caa0d3c1a7194e080460f417182e2084c10c8bb082e32e5410f8c4480ab01545ca821d15d90156109821715a9011e1c688c880430f4ca20401982e22a6c01083690031008600c805508d609341168a95008e093402a84af0032190c0108aa906ca172c3a28a35072a55b40bf80f528860dba023c055079a0c2c1908927111e12bca4e80470c36161454743cd803205c41e68a9a896b03d4ab6430b86160932259c5652171002e289800b110912a63048064863b180c3d0424d82e2093454d401980322922126c01912a60884524411b8b6e16fc31140b7882e1e9a00cc2e50031009e205802681470e2ca1a404d8bee2212015c7ad29ed006600c80b702e212cc54d402787160c7200cd50f0236192431d86cd095202dc026802b00420064013810d05c6042c12680a30692534c1cc815a895301342f69234888b3ccc136827b25a510d613e827921c91036203927a81ef1b043f240b782e22a6c02a804d021a042c010802b0032009c17180a3016e10341ce863b049a03dc222843503b11116324863b0d9a0064126950f088910d6324863b0d9a0064126802b086a0574931811b1b2d03de324863b0c9a1b343a180f7088b046ca69440d873a006431d824d02e22a6c32483e7182607143668445081a365a05bc171016d10de20887a281d7322401b404d886e10d4075804d095205c454d950f0967254c10e8984895f17dc55444a9895205c4324863b0d9e2a6c08d937b00aa02da256d12d04da4b02254c171008e2a6a249c5db0a4a04a48a644818202003223ed3272696120c896446b8f6a2aa221cd11708724492032c0f500c9119e9f28d308873120489f440d881a084c3608970881b1b044ce40f7887210d42064081a64e4d2c240937280ab00ac01080550102182c07b446381ea298a040c0550102118cab0894688c708844d7408180aa1044a47802b0042065404087810c9200ac32680271262078c1f582e308560b941cc843b85224922040c6490c861d842a4839329120dba02ac08108ce0a6402a86490c7610dc21a8097097a147421d897b08c6292418582190d96275c4e489c10f6e1afc2c2938a887701543248643005600841ce82e303ae) (ReplayFast.packedGroup 6 0xf8ca7b86c7250111162228f33246e09d4948470b8d824eaa384c7bb0f6e2952382c7b70f5a2b32381c5d519121fda37fc9151236210c43394ce8dfb0e6407246fb87e20afa379c22900a21552378d4fb25dd0d8e9ed8de10f410d7e1b1835f079d03a607482088dd319dc5a646d78bba04ac2a046cf8d8e3cc20a8c77902a21dfa27bc207040a16c427b46c9802a00440cc434f86b20d3c09046bd824607ba353c09703ad178630386a689c7101c96c43cd871e0f32155c58509c508b600382aa801f08b400743658bc20d920e2c3e70389036e24680da80c3126403046b186f641e2353c1870ed101363d8804c8ab30e542ac454b8c12152a051c40b01450abe1c782ae8d4317fc81040378f6e00da33ac3ff1e5d19761ed8fe8852b0a5c14a411f9f02047a32bc69f168919460ef943a879b104c1e646498cde23b225bc3ef096d18c615895188c570ffca13461387c63bfa2e4c60b248116e63a994908b3f0e6c8d242f985f21caa2aec411291d0ace159855d14c508e611b82390f0210441e74333843227f216cc2eb2321070e30981c3128509661bb82eb2175064e1c7832c82af005c5224153872a413a081c64b0c7a036436540298f5a172a00bc9810436253c4c08211136e107c32b839b002e0604ab581d70206189200bc2d90c06260400f80291f7e054c0ce81570d4e0b64301898102a6055c20f86571f7e1e04119839b1e4e064c014801f033a18f400b82111226074c4de86b10ca2117c193825883274f542dc819282af107c32b8029003e180c7df819d02ae0e6c32181d682af0ec420f86570c06005c0148239046617242cf876f066648ec0ab459f8c0618c20a9c2d90c8a108c325815285b319243d783fd083e195c315837505b217241f683b11302086c35386a10b3e256432e95e50bf61d1491446498c560b641c4896485b32a944c0862b06ea107c32b83d707fa1ebc10882d90cea192449042d9930218ac1ba821105b21ebc20f865707ae48f432489211522283479f8a9c8c93178c11c823310124e9c3c695e50e5a1aec198832d02460fb40f780ad0caa192433c896113d5195628f865485b31ebc1ba841f0cae08d411c8233138a17ec4e986b106d60b64a92899f0e5a478434546b186fa269a33ac6450c9e1d143b58799252e17ec4e2462b93021ac4108841f0cae0e6c1eb862b07fa1ebc35e8675252e26644e993d3279519d64c0841f0cae1ac41cd82110c560ff43d786750d7b178c11c823307da0cb439694128ceb1ebc1fe83d7084a218443193a5274e579433a85cb13f24f2c55f462b8bc6107c32b839b07ae08e411989db252e48f4aac8a13159a18aca3a941310c61cb49d3832d27960fb450346b19302086c4a746a784360844499860504111a8649c821b12dd167e2cf821b0d82264233ac67513c5184e0e1861312591a5e1759084877f17541df469182c215a2346c5f70f351a2e3d588848d0f0a0ca3b468584aa0d0a340c80f24a519fe33c8a010d7e27aa33ec9fd0f6e280233dc521296d19e636386c1150119d63608a3a8ce31b044fe465f92d2272c4c641c38386088410e89768387263410d8a4e81cb039432b863d0c9e197c3a18671002e00a40ad81c3127a255439a8235046619d42f39533125a433409591cf04da475a33ac9630c9618f411a82330d96252c35f92d7252a09b48a14671802e007c15d80988387039432f80170052056c15d86450c7a08d400b801f04661ab404c927d046a08cc0dc81c12186432c13790c4836f06dc0dc81c10386431a0dbc67121fe06dc8644671837e06d48ec46638cc619c40d481b5237919c633190c903424342331c1b9038206b4860465f8cae189407280170052197c91c81548cbf0aec31e80170bca48ec31285bb0a3e116c2a8465d846a007c0148239032a3eec0cc46578cba197c52282150cad198648b891b1066219c80383a90849195e2f493e30cae268c1ec88ff0cc2289a32bc5e927c60f4c54e86570cc3142c3dc851f14e62a944db9457247a1b7c506465f8cba260410d8a448cbb03944a746318c9619143d286310f41196e3158a550f56296232cc23d2531195e47f89b68cab179c9ae42d9846a08e492740e581ca0b641ce8a4485b30b64321c10d0c490b66322863d046a08cc7cf82bb0d5903963218651136e48f494b86050c96191431e80170052193c11986250aca04b44b685210dea1b2c22d874302ba108caac86551516459416c86bf143203941274655944e264451d8ab30ca70bac1bb90408ca3192c32287b90c56274c232c46308c9190e32183831439190e321821107f6194c1ec842510c64e9c4b08a1d049e1942329c3d9084a218c9d38a271322093c9e08ab309f61922321c2110c8519464c08a8b09f629ca326c5e527c5192650094f71501190e3dc862b1b5a264231dc7490b3918c620d86f48c571ebc3dc8acc834b069431592608ab3061c2ac462d8c0e4242309c21f12b9172600b8029047208cc196832b0e82055a2d5c2c31419167e36089628b3b0bac846459b96fa14445b5458381b644222b9c32f04c23c9a2b0c01b002215822b8c5db10a9159630289128ac7106407a82048ac3181404d80f1040d1576076801889ff0fac2f491c509fe4e822abd3af1f020f2a2a5c52d031615f227fc1b109fe1d3a2a3cfe9214115161cd81d28a77)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x17ec11c8151057610b421987a903be1f44443888b1142226c34885e9096e54cc4d881230b0e14fa348c23902a20aec219842f12fa25ac2c3869103611f463668239085a10c427384e90d7e1f423d4c79900b217ec3668239085a10c43ad87a9110e13a43e8c0ad23d2264a3ccc5db02a1159e11c8151085a10cc217953307d6048c8df853f112e22843ad856703be1d244d4477d8472054449789410256009c49f47698e8a18ea3adc433086217ec42c415182a22a343268aa68c7710cc217876882a308e40a8863b0c0a12dc91d89868c7701640a8875b057610cc217877d136226fc4b5875307d60c6c4d29277126a26a42c78167080618ec9f885688efb1df43cc831b15191e660a889828efb102402c81510eb60aec219842f12a22a344c18a6502ca0fac2c785690ea649dc4558a1f1466214431d405980b22a4a3adc0590bf617fc4c584b7138d054602c81510be617ec91d8aac82a31df411c839d0fa20aec3f181510812077421984310bc6215442b8921123241143cc415183ba10cc21889b102a2178c396875a8fc71eac9bc47d184721f263a781050c491df611c81dd00b20aec3e48aad14d2255c3be85fb041e26fc0d881610bc617223e4d23b0c0a26e410789508f8317ec2e447bda9ee280a3d4c42d086610c42ef87a8847308e4523473b94f20c6c4a640598c0204b402c4701885a10c42ef93e929ed016611c8a470c021bac02c8a9f0e761574543899703ba0aec538850f085a10cc21886bf07ca139c443888d2a52216448b8ab90e023ebc4ee8735038a28aa02cc23900b2295c9bc80598c021cec11c87a1148e1e4c37582bb085a10cc2188a7514ca143c35f84e7110e21642ff80588f531afc8b347a183ba260a39dc5cf0c411726219842f0e75057e531815f0b911e16076833305a51d6e42c8fec8eb30d0401684550aa108e63ad82bb0eb21e843c28a7501aa08e23d0c75b0f42179c53a47a18f0a52644c1821113711d664a8875912a21e1447f8215137103e607c89208f0b1d6c28f8a748f0711c423986350022116a3bec77d0b2a163c556477d92ae161c4ad476f885a10cc3fb87638e6a51f219ad4c10af61d8c19a475b8eb62a7a3b6c58705311da633c91968ecb53bc08f8aab10e51d6e3ad874d885a10c43a6475b8576143c53247598436260a3a6c3d90bbe1afc3dc93e912c11cee33c88a30ad11cdea7b86c70e63245c44684ee8e571cb43c786bb13111c9e45188990a7d01662168431154e29d454f89b90f561afc25b805913051bee6d689828ae317f40ef8433086216242b886fa8e4710cc21787490add1bee45186fa8e3f291c2ae8a928e13025c0e847058d7e2ad2380c5ff154d1bf635f95e48b5f496c2d746fb886610bc0b285688d9b142c31246b58c124e7a1adc35b05aa1ea233fd305227e09c4969467d8cfa4cdc24193568cfb126c247931c8cf310c421988548ce31c644798d308cdb093440a94208cbf18141e682088cb70f5421246578bee17e465e464f820e192e14694208c8b191487f826d247d1916135827121b918f691682772549188e016815502b603049df405180a2415a2e0c3f103f116ae2ed856186f20baca6a455791de23c49d293a71f4d0ace33686b50595005e00b82b289ff005c2b0408f802e023a25dc017097512e600b8556896f005c27f424d802e0932185c0170615006600b8018895f005c25c446b802e12da234c017095d119600b846a88bb005c2344449802e11721e6c0170891026e00b809a8797005c32b43c9802e0f321e3c01707950dbe00b83c8868b005c1e34341802e0dba199c017068902f600b80bc861b005c1a04077802e01da165c017061900b600b802c8473179c30f85bd09f6033ca0f8654846f07cc0fa83b1046b16c410442338ebe27da0e1c4072945040e2f494c281f74f74072c0e5259a09b489c40e584f609bc878401f87de0dc200bc64b0c8a18f411a8233003e005c17182e50dea2a7407284450e3e1b3435687230cfe1c0428e84ad000103963258645002e0b8c37a82e5003e18f408086cd01ca08d49cc91b70b564b6a072c01705ca18f432586cd020e043433f80e50a0a16f431180fb081e0cca07dc10d01ca005c172867f020e18f432586cd0a0a16f43118101275e0cca072c01705ca19fc08085b10bce3eac1994017948a005c07280fb0c96191408184650cbd040e07d81032bbe055e23182e6802f253c1108a9701f636b400b40fba112055c52281c30206253c10a80fa838729140ab80170385055e52281571302087c0728a9682af039454b81032112086407dc9b701f60b9a081c1030cf103960729223002d03ee11a823701ea263a012c2830595007e00f86450c7a08d4119865b0c9e0aec37e86ad0c863e7a00fc64b0c8a007c119802502ae0b8c17286f509e25154211867d0b82181c07d823907ce10a4338810d001a08f450e46718c7a192c3668235046619c20abc6fb1b5a055a327c7050c96191431e864f15921eac56346fb8c96191431e864f0e12293c3dc8ac68cf308dc11980cd0df519c619994d280bb0174955924b04da441a199c6710cf228044cc83330d7e084c4f389eb2a1e25ba33cc6710cf21b044e9821904262954a8789908ce319c45624723846a08cc96d929904da451a199c33313311c7e11a823325ba4a74136914a8e3b) (ReplayFast.packedGroup 6 0x2b402580cd095f02ec25789b313361b1c398802a8b5f4fb44dc85ed0b621eb420781111f0203b422e85ae8e9b1eb410b8a930f261e142ce8221135a285c30483ef09de0dc4520876903f207cc2da814d0e991da62ea80ad019a1da44f447858f0a1e661108a4a8f0b175410b819f152617dc219843104421d4c4d68a172ae212a4a2483df145a282c4f4840306f60bac1418827073e3fe23b6c1812ace55ac1dd83b10eda08dc3b7d3a1018e16cc09086fa8edb050409a86fa8e9b1bec1b693af068a0ef4a104727886610c42ed895f085a10cc2ed853e8e3f02ec1a246918bda1754a2481f5015a1cda31dc075154e1c7c02c8a9904322a4c3af844713711726288874c8b5f287c2ce8a8c8a8b06040a185448b03469ca7b45678c120682277c52d031604eca5742678e8a111a03ac9830c7601d4133831b281607dca2d83b30762031c05d833d09de01642ea85df14fd13be0568059085a10cc218856714fe27344ff81df0bfa1b1c42c888709dd159e0568433086217d43b681df0432216444385ae89ef05e40c1824c867b3adc37d809b0409099e03a863b04ce0cf42e785a10b4a17549e18726867b160409a8141024610b42198431067a14fc44b889d113e228444687db09ee02b406685c91366159c4cd45c9819a02ec05680590df6026ca98876d0b5e1dbc53f44f7828604d40a0812300b213dc4e68a250e460db439a8a390392096477d8a5089ef050c09a8141024610bc155816106da1a443dd87ad135a11344ee436d8df613da19ec059156226fc37d872314c628dc1b68ab90e920cf22c0c059086610bc2e48ab1137e29e42fa8581069207cc11b8a4b07e205843dd89f50ad24fcca7b4581818e02ec2c0876c8b9301642e48a7f139a1e1406380bb0ede1604528478580b210b42198c1303e628941f8873513fe1df629e947b0f7d1dbe02c842d086202b406380bb019a026c4ff85630d8e2844277883529e117262e485f5086610bc3b68c1303e60fc43b788a30ad2058411b89ad134a1eec2ce476f885a10cc44c93a70a7a1cd450d8a1713c21eeca7b476d815a031c05d80cd0e6e026ca778a7513e61da621684310d8e13bc446891729ee00ac3dd8a5a8e6f10b421889ad133626cc3dd87368b9310b4219842f086254cc1a485b1015a031c05d80cd0b02266c4d986c709de221c44688a1122e518c0158745061227722c0c09b0469099e03a863b0bfa077c02c842d086610c42c093c30286304c27e85cf015a031c42c888704ce16bc10c89ff0ace29fa2d7c42d086227a42b38a408b0317f40ef87270baa16bc2e483eb02d61da42c0927714291da61f591bf146d1d6e9bb878e8e4f01645588581144918ee03a85ef09f6543c06793c305a6035409a81b502a2048c31d89ad0f761a420dac1f907621bec10284f902fa06d404d46fb81e21bea391d56d08ee1bee076802c8d2310cc4df81e9134918ee2fa85af83be08645258581142d16762ed876e8b0310b421984310bb61cd42d74571813653ba03ac07512a115b623b84150bda08149d781890b7a0934336823888ef03c4ab2433d8bea10cc21794630c761f541d5917680eb260c0a88075067a05944dc8161081e54c410485b101fa4fb21b6c7ad157101d60a8807506da11dc10b89b9036212e63d687b7159d01d603a815108ee085c21784330bea15a43ea88c71246228c9d38889044210b421884b9137e26b42f685d52a1e51249f689b3133602b42b3c6c709dd12e62fa84b914961d4c2ea9449142e186c4f483df0a1653dc3c78a410d760dc406781a907623c249d744b98bea175430d8a8d0342182c2f693ed07d6526ca24950f049a03c4ab284b90a221ef225cca870b9628c2255c60b034112960d48a6288ef085c23b822112f111de4b585d508ee265c305842f086617d42b488ab10a23d1c18489750e8a18ec1d5859d038a25ca23bc7a10f8108e61998b60836b16f433641a981e21e120d0c3eb081e12e203ac151047210b40d0901b04720684298855b085e06d481d807503523b6a0dac239034210bc23b81a98ba210b4219842f035206d439382aa88ef40ec2558eda80eb01d423b8580834317442fd842d08661d6c2e48897034108d620782352a6508e62b889b9154e08e41b6c151067b08845234239930606c60e282a68343068429f415180b22a62093c16129dd021612a833c80b3021455386fb00b2021409385fd036212942b3815102ca259a0a8c239010a049c0d884a50bfa159c0b58a3d081605840a885dd03ba0e448df83b30ed20db22b3c1510bba07742e444a58bfa05442ee81dd04721da429d41b183fa054415d876c824f08e415d81270f9226c2093c1510b0e26e40428aa70472054421781b102c2177421684330a761d142b688a3113214fc093812b12a2203450f408584720544216843300b217ec2b381dd0bba1d6c44b8085094a161c3e0863b0a7e14f40b08749024604ac39681b11352076c4d244a58bf619e4451823902a20aec4d881b102c21f043918589145e4a5c4a44085857607f414c856700b217ec0a885dd03ba083c3ad8897110607ac3668239085a10cc2178587094a1f0431d853f010a05840b5874502461df41ce81ce8acf260c2b3950f0471159e3cc80590bf608e40a882bb0d2229744bf85870bd212dc2b389b30ae22532348c79900b2)) (q (ReplayFast.packedGroup 6 0x249c48c93cb05ca049c504888513bd0cc60a885f50bee2b0a191c05902a2087c10981270bae07742198431135a27744ea85f72ae6215c4908919110a268416f93cb133508de02c8151043e084c52389b90aba53bc549844702c217d43a28236824f054425c805902a2084c09387b713a9049e0a88611024d076e3a081da824f0c8c02c81dd02a2175c33c88a3088e1d14219842f024d01eea01941d00f60d2a093c1270add0c4e0589502846f01642f181dd086610bc218831280eb0f34102405980b22a6403a89828187113c28e939d0a0101d603a83b9018608dc19883a50b26163455c855d15590e964b389570aba16144ad4331846e0cc44b3894512ae16144ad8355043224d219ec377049d0cc62c98798846f185c11b83eb0ea610b421786150662259c2ae895b054e49dc2c58299126a25040cb816b2426485425392168663165c2c682170662271c2ae89dc866312ac19842378c2a08dc2cb858d0442085c51f8a4d014a26b211bc967128a086449a9449094a24ec11b894c866329c40528ac286471074a478a9281870ee42ea8075086610c4307861706460cf4487885903be030c20f846f06621d441d28591036a0a6404b83aa88df1754218843300ea183c1dc833d121e21640ef83230a6211ba061c07507720c8c061831b09f6290219ec3230c2e175419e831b03ee05141e8878d0e5a3be42748a41149a23ec2c58a3e89d30cf42988323043211be27d8700867b0c8c30b80c304320cc43a883a50fee0cf451543a5836a26fa19ec5850fee288c16b89a486632a1c4d98a7905ae161453e43238c2a185c30785d5085a10cc21884d3046e0c8c35d86bf0c761c141988859110e13a4056945b182629842d786910b0a1fdc51189e1291e0fc478c43318e0a183c30b86150c76175419186bf0d7608dc26981df067a1c7c2a281df067a298430b85c9009e030422f8669066215c44df43318baa185c1d2878d0e5a16143fb846f02860cc238fc9f51412266c2c282d713f51c1630786170c2a1754216843308621c1405684e9110e1c7c42c4545957227742c287f715861514515471f885a40d2382c60f0c2e185431d85d506461afc60986910fee28a2348d45b1569005e20e80168c77175419186bf0d7608dc269842d086610c4487891710b2223427480ad28b6304c2d790350b93516c53085c88b5f2ae451585af1411172660981df0baa172431d899b134a16be1f895210b5d18ee2c2841d2ace2b022e4d45b13ea26fc1f882bf29de07cc144814101350cc61cd83308b5f10b421987350fee159ea3d854288df288c3af8774818711bc06182d70ace17e42ae89ac8acf0b5c30385d5085a10cc218855d149629044d685ef0ea2077c50b88590ebe1cd444b8543024650bc9d040c388de2a1c52d8ab90bde03549f785912a66030c5388135011e0e749cd802c88df11bc2268ac30b0a2ae21dcc07507722a4c2b385af0b0a16343d685f70baa185434885c90c750cf6a0581f728b60cf44cd470194f226cc35ac1f728b60cf61d983b1018e02ec19e45c98f5a29d411b85c91406512455a469186361cec38283228c77292c520940b046e27a22d7c58d12a1159e549858b0b0a1634a8780cf0b5e159c10c8a4b28b625122d7c3710762033c0da8957129206a428e901d28bd06d616980cf0bde06d22b3c56728b624d20dac0d5026a06d2191c42d086610c4273888d122e0c8c3c74567938e16144df446f949a161452543b987721eb42fb85d5086610c423781f71df20ec41e8872d2ace159c3c6446f877201d4546876d08dd159e487885903be26e2279c1431036304c126818501160742237c5910f5a17dc2ea86150532025c23784f30286206c60981d1030a0932279c7ad0bee175421984310756216448787f7142e08644d243ab885a10cc1d581df134a26b43fb8735122a226c2a1812303b20dd4127446f886610c4a87846f09e64e9442c81df13aa0b8c34589a089e710b42188887121e1fdc50d84e70d7e28a2237c3972a450ee603a89510b2e164c54682170772159c4dc43b98b5e02941108a3e814b18243a985270bda078c23793ad274215440fa873d07620ee422984f3041202941a2446f8c12149c09e814f0782168c1a2802d08de1ad21e0c6090a4e17b40f18207275e13e41a283c1116916be11089ac8b3b0a0c0e142378d8e1c0203ac075130618ec0a88a930b5e08da257c3f1272508de38f895105a617543d685f7086610c411b84af03be086442c890f0b3a0f441f883eb0f1e27a43638a408b3b08dc25785d5086210cc2fb81df10b2243c16981f3019a16744f680371505167601589f2895f0b4c2ea87ad0b3a07cc05680cd095e1cda2cec2d307d60fbc34889a50b3a26fa11bc1812ace55ac11b83bb07621dba38fc7ad0bee048c398878500a61c7c3b4859d0e4e077c4a88143026a1d344d2471f8bda04f40a2871e8f0b048c3c287690bda1fac09e814f0e3f251410c89350c121bec103871f09f11e16216901b0e4d1da652589570432050409a89bf0e9b1becab54731824617543d685f7086610c4a8784af03be216439388c3121e1cec30d802b0a221cc455a87eb0e991cc6a8781730e623be43a6d44912751cc617289f48b5f2a4c3a68217095f175421684312a1e16bc1a480ad019a031c25745afaa1e175421684310b5e) (q (ReplayFast.packedGroup 6 0x80427c8b291b22087410b8bd518ca13bc30495711a7a06846a787b706f6361a27cc201014a13e43748b1f0c121ec428885f7043a2f2c0d084ef1aee1cec69a46e98dd2080458f46e9842e080462d44f9964e087410b8bd318c61824ab881a109de1eb46a68d8506f634ea100c20116fe1eb427c85110bee185e35f87e489f32df4100c0a5114a217c20786091f0208240d0818b09f2185c1728871038a093436883491162080227cc0a5114a217c27c8609034255c427786e889f31eb427c47378a221f9227cc1110bee103c304820903160684ab88f810ba613bc12686fb0dee13e41a493ed008a144402686df0b66249c447861b0382164c39b90f304aa37e242fc8af116913b62e9888f10be13b245ac217196922be3d685f7042e22942e980a5115e144402686df124a249c3eb888f107e186c2c982e518961e147d983df188122be10b8cb2914b02944528b7f014a22bc45280a5022203745be804d124a20f401288b385ca2c32457c8a5115e224456948af8426229457c48ad96fa2b8c1f28784914b08741728c2d0f5a30ac5db87c18a221b7c3e0489f8b221c0a44ec89115f1225e11e871c91272bac1098b029123084c571488b8a1a186a443c7ad0f6e3642441c511185522063db8e8c90ff101c9e8487da94a07ca43dd4f718a121e63b38393209121de1f283df173121d6a7b8b1490e714342888e6e8fd31fa42bc4871820a0442437cca90a2632623c2c7ab27ed030618b80c0846f0df411b40a18f720282061c5eb01850d6e20d835a88871ee42214325864a1e121e1c3ed0785124e2c4849290d71f2ca2847bd87f61ef21d2c3e7074919d620e86748cc30f5433047478f721d1a26cc5e509b1070e06e81c2868b0fe41fe83fb18c902961a280a510d3088410c8af8868b02941a2822116d50d16052821f04420d1457144f99bfe370c1bd8e92868b1eec2e98345163d029627c80a51c42143470a40a5904213e430c8b51043a55c45ff84ef014a209a42dce330a223882221c6bf21691106221844108dd21562fc8c8c8d030a0c340483f8d861c5a27cc4f90432088457c84f904422c7c27c822116d613e4110883f0f7617541a2c60910aa0f0407880ed078e08e41d880c7068a082242ac4ef2ae221545a18377166521562c08b4316662ddc586873505d60fc4066952124c920fe27c8835844220a610f8ae28b47182429383c10b4603c407f82388b030f642c047c187c6515a27cc7c110410f062f686090782031c27c48279c5a375c1bd8d9c8f83388440e835516a21f041aa8e350bee209ca2480a50c1a33c48cf85972879209e27785f7104738b46ce873b8b261c0a277c60909de1cec06380bb0df60d14103473b8c1213bc40a836d068a1bec39d482196a2207e10b8c8c903b2d4440cc21d17fd1a061f081dd05d61a0240ac3ef029a07ca407c2171915203635f8d2c900b1b7c719473ba75e0ef439d84f89007054c79a47fd8dbe4e3239bc265258505ee0bd818501a6547439b47fb886a44fa303c6071e551fd614494208fd3189c2bd467f982e164461946458f5a3ab228ac0010a2a43f413692a28a2b09dc28a463d8fd2191431e45058cfe1414883827525551b9631a86e48fe7190435641e783ce2082390c7ad18c904fe390813e8fd3191487640c1805a0304a1047e3aa5642823edc4a3092e442a3e8c30f0fb623323e5c7bb0f81118623084bc8f831eb43db8e488f7f0f94a2b464988ae19cc32447bd87fa0fdc64346ab8afa15e40c287f281af115406b8502866b060430483348c8f114c260456f8092014c0e844d18ade0314016445f897a130c355845e85f7134417d94d089a3190432394d081531adc05484d08f5318dc3d287a19f321e9a3cccee529c215623a6c7eb27be3be21e1c3c311d115be3a6802c8a0b15bc33f43b78a020edc2824785800e3d8a3b7c3fd080e24da3b4c18f068a1cde18b94208d531aa435582ca8dd31cdc6e2467d8dd20afa17dc2fb1e0110e633e84388e9b0c5ca16473d8dbe39da39dc5b528411c9e1be82552541011e0c3804681a7061439340c18182034a39bce0106f63a52398c3bd1f020c5a1b4d3db1bc20da2395c50d28b11c9e0bd802c8e3f1eb43db8cc8811f00b4047939a8e0b1eb43db8b928d2f01345be437b86f61a5a380c01d0022056a379cb8d0b263a9a069c0d3005903a60bb813501d11a763bc80350efd1a4636f8283067e243a33cc6a51cad197e0b984c4885b0ff4216445188a2140a32ed1b51bf518ee1f8928e8c6731cc39a8cb68c2352d445f45c98dbe070a2a2c54505f516be02684cba7b21fda02cc4cb00b111be23780588b4b2fcc1bc8be08adf09f47fa42a5854a0ab41e745458c82191c37a89f689d31afc3608d0e8973176c85a44ab824200b2253c7af0f723aca02cc0590c6511be02c87ca88670a241e644318bb61cd4850404b87de012a217d3a7216a51cc2d2865c885b0fe46c543b985d64e5a1d5c72b0f190e96208954686970bc47d14331804e553405140a1a7964f1432d404b8bd247149d0804b082a197c05090da864709248d186f2858b0f643dc9456846f211c41b83f704aa0b120a8c4512add049e2f5830b08aa546a03dc69d00f5016602c8151043e291c11b832300b2054410e8951081e049c02c81510bae077421984312ace0b8c54f833110ae) (ReplayFast.packedGroup 6 0x246c433865b06ea2c7c486837d1685243648680211665243620988f504ba50d2481c3130f720f64481850b28ae1b5458f928516fd240e2f4950b16fd0c4e5be8b510d7e177c1fc83d90f72110c48b891b1066219ca3a83130d7e17a44818af886270c4c484c21115c50c4e576831315a5240e0ef8b0d1203540c30980ad052a07e41f78b3291fb2d0c3a48b7891f70df456d48f98246239247ac3ef117604ec479c24d03f10afe53082be80c301849b548eda6424d9c24c91288b0753cc071858280c301849924693898a1a4c25e48eb8dbe2dfa220c407088123a636f8b1e8c7f1994365863f2ba51d9621183550bd21d9246cc75f0639231e4638b5b0f722e4a463c7ab0f5e2d6243ed3d90df920562ef84428ecb182c20e87810ec9202e3dd8e2086f7386c0d041e39ae600dc66740a386f6028c41382af014a203c40581e308eb1e0420e860b00ee53bc7c08a6315561b2423a80a70845202e40782af1015203e1bd83a5104d202e110821d17f90dee05188270f020abc052837b083a182c1e38a63044206c440785ed023e02a421143c7855e202a1bdc0a3055e02940cb83c7042e329463e8c6d102a0dec6518ca928921b4462386c1244120560b3816518f9028e4138f470145203e7128d9b0926388a299d4ef08ee298c0c4824d0403205437d40a3855e028c0f1c221101d028e413887d04020fbc0f1853307161d842a480ab0d72028a43ec201055e02941108217194a31b46458ca90926328ca2494e7188e02b4190c6c1006e52d41904201904e0abc7a38200904f0abc73c85f7055e02943d68221043a085c4138e250baa322c5fe887d1baa172c35881670e92248c6cd87d50ea63cec711487d8b1a38a42fb83331c46216c249861b1b36230c21993a5009a354a424d3d9006d209e41382af05ca0b8c424804d1ad5212649093a7118d209e1578e769017087460c44418dbe545a0cac5cb02ce06521e3c201055f088422087b71c660abc22083c703621a121e3c2af088208743db869b29de118c17281c51e8e05845e98bbf17ca37fc36383c6855f11043db880b055e38cc22084110f6e0294220821707d610ac1c981970732209c63b8dff05ca059c3688c51279a1b1c11e91f6855f110410e82170f6e2eaa0dec549037a3b5c15748278f6e3302411c21d175520861f3927690171a14220469b8f5a30fa342c7b70f5a3a822b6c4110ec249dc1c99068889311243ba43c785060bac1ed823d0d0a50a4424433388ee15b407683c704720ccc1d980c7049a0f349e744d58e6a42b2192c8071016135442c416d87da079420a838f05e24fe4801832d1e02091c192836f02d9164e00a82fa88830884220407787e2033403b40a39f321bd434d80a289f30e2c3144441888213e453180ed014a208c2c988190c1610747c094ef0f02108c05480a71f7e1b2408f84750bda209a2c9c4410362164c10e858d0bea174c441861b118a4e9ca7b8bb68b271104052821d0362309a27cc823104211041d280a50882164c2fa858d042e21f427c858d0bea50f243ec5d3188221f46284593874a085c62688d919821b0c28886d129ee245448c889b11d2165c2c981c1053232dc39d808d228d23a644785d30c3613b42d380ad0692539c0918cb70c6615021a7c34f0499208e1728823088220647bf83ed042e03340f980171919208e1728819014a512442d8e2f0bea208a43ec5111912420203bd4ef14c61b2403b81f28d0b0ffc34245c1819a0fc4a7794490d9221f22dbc19b0ea911061108440886703d403284770ac616c42de81890cda11aa18bc0cd07e23dfc2e081f308ee16dc09d8317139d05b6219816c91cb0f4c11e9015075a0c3a26ac89b09a9236ea52907502b51a161c08684832b1d24a304027804e028c03e8194907f01f4a1c4441907e236c71a4115822a110246dc0a505ca3a6c2fa858d1d421444a1e8d1c91ab3ddc461483f907e17dc2e980a510b638cc717858d0c36230c46293a5274e01346aa82e111a920fe2fb88db0ba6029447288e90a2220fc2c6861b11864e9402685cb05c6351241fc0a511b6239417182e511d2144403588eb124a1f5c41f8d1691d701346bc48e99bfe3a642e587490d62059c49187d508da3a4c3a98dc291cf0b8c62f48e5aa5a236e46d821d185923861cc8dc491b7236c40c858d043a2382471d3a511ad23862fa85d31856144430d88c3274a013446fc2e3179523762e58d4491b7029410e8c2691b3087410b8ba691af172c5f748d5a9ee33c2469c5cb1bad23462fa8e9a91930ff41fd8caa918f00dc68548a586aa21aa2bbc5770ee921c62fb8e34814b21c43048065014921c643888a515f121c610c88a510e22d42460c21916a122de3638c50916b1afc68d48a58442085c45240f381de03cc01648afa9ee2eba452cc8d10e30b8c052485fa74e00aa39dc3eb29ce526c12646e9842e2e8a27cc51119650446288943c814b02942ae81108403080457b821315c1080610e8217174106861ff8d648223029410084f902222c7410e82171792316427786092ae234cc3d681a11a860dec6b644f9840202945ba821d042e308c65584ef0c1255c46dd8881034237dc1bd8e8082231eb427c80a502220374ab884070bee080439e879b124a20f417282c92962095467344f989f208045b544f98402085c6504201814a)))) (q (q (ReplayFast.packedGroup 6 0x1dc417385b7073d0dce07c837312f20b840cf81e712de146c1f8944903e61c044bd897d0d7e4c0c8b786a5053225dc25880930a9a50c420b88da92ef03e44bc9303255225dc137810d24864bdc284897f89c24b9a4becca7042a389a4bdce45042a33124bbc97912eb4c0c8818275255125be1b980f9033e0e7c3b085b70a35253635f8dcc926b44a4917848b2231231eaaa91268f4716542c78ea28ddf014c22d437381f23aec0f383730dde25e444a879f8dca490a377cebb03ce0dcc07c897909610dce07c819f05ce0dcc1cf4449a1c2070493f43738ec2106c0cf948f0f46066c16a86ed0dde11244b781f903ea0ecc38094a906e51b964a68623042a08f467b4623847a313a258d10303824bf2158d1a91dba1d0a106c0132bdd079e0f386d105c203e4372819f073e0834a8380b6811b024c046802c841b1b4407c819f056a16c410641e78da20b8415880f90dca067c4bc81e72ba6199423d86cb0d66152411282631c12065c900920b22a647ac13690cf020212c48ca95272409079e36882e10dca079c463826283cf1b4407c89790562067c15482b50f023e7c4bb8101021a146c3aa81f30b621c040228fbf0c4652940f389750f3e1acc49a4975844a25d24bcc3870712368a4bbd44902d125d60068e0912ea4802499c3d9070a24ca4bac26f240d25ce0878f051f3d25c607e8a6292df118c28d42bf8cde0afa4b5c21b17a125a604881d892cf09541a6496580fa075a232d56b10361bea090c09b0b6616c41048207077603c437d84650241258e9d981a08dcf0e547d1465f8cbe391a240c6e7282d11be17b8139279d038644a848081bf038406f846e92bf086c5fa494d929a368a4aecb3918ea083c5f1495b872a54324acc3e11ad125464a88e9e92af09546bd49558a4e14e203ac41500e9254e28e898892a31b7c6bd494f803a0044a41494d842a31d24a5c6e72a76141a4a4c0970a3a043a4a3c0f52ada0e0c59c4945884a51d41fe8d8e9287009474f493b8bfe41c236dc37f119d14d628785348ceb086c61444d789ba135c26d932286970e3420a834a866b0cd4ab5465f987a0844663429d86ee19d20e1d3b72ada17cc0e140f99cea38c432f879310d605bc49d8943053a33142ef8113096a0b847578e0f1d7603e42e5429d85c20ff43688ebb07b2177c2218917123620cc43393fd053a12d4767429d86ea313c389802118ea24ac5d480b1231a0a7408386da92873a7449d865f07fa1e4c435816f07b2177c35f844327fa243c9d2894312723b3a4a1cc610e263cfc0a98cbe9283033437d836d02fa030249dc65f02de24ec170879310d63aec1088c2907fa0f642ef93fd06ea472c4958ece927f05040fa493b8cbe24ec74e493da746008249dc5ff07b21e146bd43ad87b21e121a6c5ff080e05ac3a490ef069a24941d692788593211c41b93a50dbe221412a833f0be60b241d680dd068605841034939a76e17cc4428d7a919f0ff4467490d8302075a32fce3102de243432f86bf1d3924de1c1824e8cbf3a7c32f8e9c926b3f5c365465f85c2197a496d4ad0981197e32f87b907b2177c4968add1d9e4ff2389c37d1905197e3dc83fb03fa0f642ef93fd0422197c81484fd23e5197e1ba83d918521d844b089170fae1d541f8830d019a16c40f980b70daa515c389850b0a1e1a8c14c865f0ef524ce2ef93fc925b3bc4658490d82de1b4475d890d1d6a21ac69583d90bbe2584852891b10ce24b46c78933198e12d47088cdb126124ce1ec83fb04224ff40108c3d06ea0df46e7892b1c2124b61ec8961122e20cc48783f905061604a818613108a02b405882ff187a304c6e7490d9d3a0b9c2318cb11d760fec496890d19d60f642ef87b9126342d41be93d2921b0fec3dc83d5121924b63dc892c921b24344318ecf0cb524be045802c925b0fec0b78ebb072a08442ef90b51236219c0108dc1185224ae1788ffa9223025ca91490da74e2582484c39b012e4ee2481ccb1042230a227bc39509ee075a099c50f026523a609b81470059231ea838548915b376c6e7423199ee02c4602422f845e08c4422476982d61b44910416f82de0b943b4479787be0f9456c47698ed205bc5b586d116fa0b8c35f87930dee23a43d593988ed305bc172816f16f62dac5bf86031b5a0e9491d8ae316ee2c344088b328ebb3ce426b938883171b1c0c594f686773deca7b43138e3a0c1c0f4418f8d8e53dc058818b9386245a0b7cb6b16a22df41898b7b0eca48f40b78b1f0eca22b446388eb07f24f045a18b7f0eba062c06e8ae307ae1bf4487891b274a20dc433879705920ceca3a418ba9d6063c0c580bd27822b8c1eb944f0a16143ca61810f16be16d404987688ebb4f043ae48ada78255c43aecb7f16f217ec456416f96f648f40f2878114c653bc20e84f501e2108c22387290eba3e6408e816f05160f3c1e88b1f16862ccc1bb89018f7219d6a3a8861106e211c33a4765a78257d4571431396fa2d445b58b7b06261b443b28b0d247a240c1ec87b912c2245c41986bf247a17a437b8b1f07f21604475909712011d965868b7b247a1d94481cb1f07b21ee44b0891710661afc48194f08ecb13d43b2490381622b8a189c31316d51a0e36f846686272df45a8831312122be2189cb7b0626240c57c8b0d0f72177c221890f274a1a0c3a283fd0bd2) (q (ReplayFast.packedGroup 6 0x52437d9263040a0ec41de867c81af0b84a77827314c6058406e80ed01f2579435d885302e22c945c1823701ae0f345a4417182c23bc404d845502e103e65738ef101f105c66c182371c0903e65e8823717e9039600989f100120b9c0728385128e40a2072c4a908c60f4c0728d190d82064461482d30246068c21283a707fa336c0b8908501f1068e43193f5108223920c8c463043602840b8c3fd19b612d45c840e587a63ad475783fd119e093c7078ea9096a0ccc1348b8e805f0a0c36080e505fe0a54aa9401387a627c4004802f2866004c1708383128a21849d2819101b232c432f82111a822f42009c38302e200bca1989f10012093c0094171801227c40179433032205c41c180a1185100be004802f01b2240a017c9f1001200bc1e983a9074e10841fd8c4f198a188c360829b106220cc4218917061e4f2c09182d3175100be1c189f10012093c01780138346313c0098d1e834700242f789f107a61094431884127ea064436081a2805f27c41e9842510c621049fa824f00120644017817102d208f436080a1072a239461781230bc2076408680e0832324dc0c8402f87a627c40049029166a10941278861108e00bc17080d9196208445e88bf5185e0954175834302c205ac3168c34805f2cd44f89029049e00240178c4f1a3e085458984fb02e100be173841b166a27c41e99029084a218c42093f5049e1e0400481910d821d1c05093fd085e1cb42e78281005e068e06788f903e900be81483f3185e239401781230a560f3a0c8ccc51d5225ec1088b8f09f630ea0c6c7351d8905660d483c081f30ccc75540e58ff20c047e7829a8027085427d8b12801b039400990e28013056400482e51a3100260c6800d01f225e40048db71b46373c1ec85df129a54f2004c0f912f205640c6800d00120b8475d8d111a5633dc1ef81a280130b9c0c6800d032203e44bc81bb261a06ec07c8979001241f498741bb81f225e40cf839f037639d41ef85df0f1e243c48d93a510ce25146ac8e451c8e3cfc71f41bb92fa0f7c2ef878f121e246c9d28867128a35647228e471a82324a0c8c0f912f23d5c1e9894510c64e9c3fb81911cfa512433a41918d7e1fdc754821b289230ea0acc18d001a0a4c3688ebb03220b8c0ac81bb1b6e34e46e68dcf07c61104a7b41bb85263aec368865882b3092ca53907d02b106461498ebb0da203e40cf8979261a0e7c0c89299047a36dc6d18dcf297a068e2ef953c832347448f6889523c64e548a381a304ea48841ac92da831b003443582e505c61b4475d86f720fa0564949878b20a608f47f14159a3da22548e49391228209d496a415783ce231a0aac01500220672006c279001a07c4a77815505ca118c3688ebb14c6055c8f6844b29a5055e0cd803d1da618d41254155801a3d1c00681f1031a108ca77815703220b84305841d1ee63b4c07c897904f209cc0f2878104f60554156859320ad055607c860b083a07943c094d30a2a18f47ab82910ab6152c0aa83f105f505560cf81bb12d6257c0aa815900a609547ad853125424894043859927ce3eb2148c19f0b821b24a5c81bb92d6257c12a8f5b0376475213dc00d03e203e40cf827904e653bc20e81e50f020d84152805d29a61454452870d0b823914134c21b1875064620e81e50f020ad41548665079e1b2c1b086b313ed0636006815705c209e4a77827b031a0644313890b13ed064600694ef03e209e407c815704f606340c8897904e610740f287811f3e1424152836113ee503c13484bf1cb109ee17081f129de10740f28781104a3e7c152811d06c2151213cc00d04f20b9407c819f1e8e0e7a13cc00d04de055a139c10514c509bea77841d03ca1e042148a63088e108c053c0a72671055e0ab800c83e3040453140518f0e0144072c0e504de09ec87a40e5a5a209b489e4051ab22004e91982752519003602882e500262254080810d24560032009c05105ca03948f680130da23aec17194d30d2a098c769856c833725d40cd827304fa43c20cdd2cd04e244e201ec03d033609dc13c91388337440c13d930281cb004c02882e51d761b44171922b007a092c12491d10c6a18dc00a80110dea510c21b9455173e25d42d895330ec206740e7816f070e257201ed243251209f4870401380a20b9475d86d12456004c8f6803d02020434006c55d001900f61ce844902dd004e02882e505c648ac2148ebb0da2004c44a8101021a00342138369073a15740cb8e09001a480c137921a8027020c208878101ca00f407d824b049218d431b80130dea0a441a88436807b1e04a6c803d086e1ae4a4640e581061e047a880e527ba092c12486390c6e004c00a843a80a303e4028810712f207c412d834f05c21b4475d879f1d761b440cf839f0ee61dc47df8549084e066c2dd868f0dda0be435482cb053219a4043854f0f4644c21a7c37300a107c607c8979033e0144083837305c21b4475d94bb0106105c258839f05c203f43c082cf05aa09741ad91bb0b760fcc0f8834e882f1b949ee437381f2067c17380cd02d1079e0f387db11d9079e248849d093e443a028c37301f2079c4bd897d0d7e014417091ed0dca1124a6b8101021a0032028c0f912fa25ec35f851b06e6067c0f3841701f2067c4bc82e722de0fc4a2481f300a21c04a1c94d3021a1c944bf92f6882f) (ReplayFast.packedGroup 6 0x2a6a7781770c1610747c08a630f0207940d88757073a515423480a90be214ba17dc1c30c1610741b98f8129de05dc1858a6301da026c048828105f60e74184945505ca06ec13982c9090200d44b9437383860a0417d837307550efe59d82af1b710eae0d883c71665070e14081c31b890b6e67094f71b71070e17d82e505020b6c6e18cdf0f621b7c0268283124a070c41e862b1b290b6e14082db06e70bec140950f06e50e9e10e8bdc86e72f7410e8b3285f70a040b68d9c859701748f6850485030a0417d82ca80f701eca0789f686a323a4a4040eb8b0a03aa165c28102da0e945a883a506a20b2c40c4351874a13bc40c43158a263852140c16d062a0d44140436f9d2618ac68a436999d2138c6ff4281850238d21b0c5851c590d6e02685cb1bb90a0615482810dee38bc7198e2d0f621b7c2c2938c86b3162c30d4351881e36a218ac16d062a07141a8435396d653dc586435186a22d4217fcb07080e0bfc5ac4351904e0d3e00f8bfe86730134615431582da08740e28b50861f2c1c01b8b5885eb4e9c1d54279aae238ba135c58d0b0a2e1a0b6c16d1a6a05b417a826b0f76087c18794ef02ee10743058f8105ae36cc5ee8dc31b7e0c6412685110bea337ca2d943d0b0a36f2053c3f3014d09ae0b68279061e0bd40b6821f07f22f746d9876d07b20c6466f82830b0253dc38e890f106e0c541358f172ad90c6625787550c7604d42da8940862b37146df82951b290c3e17a81b502da087c5ee430381e203b475b8341024e1bea17fc5f71a110be642f892085eb05b41108b3285b7209c599416d82da0b6c17c812105e90bee1cd841d0c16298ca778f8101da05dc474896900590be617c821f05f60b2c1e38ad685f7209c58f42f98552029217ac21f17950a064d583ed05010b6e0b6821f003e2f2a166c88318310ab62fb8c2c82db05b4305841d055a298ca778f8101da23a404d809129010ab615680a505961eec0518828859714cc23a42c98a3a03c437d830b08a10ad62fa8b78848f186c0d9cc270b0a30920b6c41f0f9606cc10f816d024230b412382a907b20484613829517dd05b610f822102da2bac2ea83d909de1d4c00f8b93171a2e1c5ba85110bea1614644896082db087c11081b302da0f642fb822116d61e145be416d87b20fe406c8ae9009a248449493a710ce0efc212872d02da23ea144c8d7184d094e144942c83671eec10f82b5024230b415a821f036604845db41b3856a0f64154839b0506048410f83f9184e06cc492883d052a2fbc17882532ad906ce0d9835311ad0ad61108b7f04422c3411082ad106a0fbc3a980a505060f542ea85f716d62de45bb94f70d8e160438e85850a4a243c48a891706ea08eca1e93a5113620cc0d9829f11fa1384a558628855b007c41a4121a786304c06380bb02410aa6232814708ca060404881d084a7094c1e242a58e92172c8fc846c852b0df4467402b80564f6401442919782172c5d7424787da0e6c0f2841505e20ce41238f0106dd0a061cd87410b3e4c2c3bf877905ea40c213dcc89088509e63da8dc4814f07943c0841d0846111c53180a729dd068e2f183db0162068ca7b890f123221143ec830284df0bac1ff831884d317ac3ac424f897611bc18541a38d8e02c447b94f683230fac9e6418d8122073425541259f6e0a6a070d4bb1295004e3fb873502560c52004cdc11d3a004c17280092a1e0b8c0708d7b18523464072c3dd05064f2c11e86c125010386072824f0026038417280092a1e0b8c07281250f563a7a092d07d0dee103c694878b1b1a30ec1ed828303ba18bc707839324ee0ecc3738e89171e491409291d123b5039600980e105c60b9400481f104e6298c211826f05b606ec24080e5031a3732072c00901c209cc00982e505c6108c0dd840f04de10ac1e8848114c60b6c0f8950f01ca063628a870d29a5039621186d51a52363461d828303ba18bc7a38e0e81c3004c17180092a1e0b9407080dd020a03f4072824f1d3a3dac6148fe307ba0a0c4a1883927ea08f40c6870d053503966e080e101fa041406e80090026543c8fa82e305ca03940c88c291a320f742f18283047a063438381a30c5e101464185491f7e06ec784418d800254ec27240e5882203748fa8d290f1633146c68c3b07b60a0c2f18405031a1aec78494550f4a1b5431787611c1d038600982e30012543c17280e101c9093e8298dcc81cb3a747b58c291a32138c74f40e19b820024009950f23ea0b8c17280e10a16147474e8d7b18520f7468c8cb11cb20a0c11e85e30d82101435287f901ca0bac4788dfd059a1c52070c01305ca0024a878e9d032230a41ee91f51a3232c43608283047a10142ae87f901c20bac1078dfd16f612ec2b641bbaa0e18d49f041a38d820a0ca5880e51071064600982e31af5063614183db01ca1fe441c82eb29620b3470741719066245c9e54013802638c207cc3df0e6a176c0c685250b0e357a070c0e1021d03961ef93a70a8d035e22780d728bd004e0098dc081af13342818fd30185004e00480e501b20e0c07282e1002627c400480d707fa0fe456e8bd11b1e3bc410d8b2481af3a741e9824f0cea109443193a710c2035c61487ef2bca1cb435d8b7b05c2109443093a51af603e475582c91272381207cc0d105c21bdc83e930f231e07b48f281390392))) (q (ReplayFast.packedGroup 6 0x124429285331242249449386e30dc2215c9d387c7107a5794177843b0d8a027a02cc28307c617d401b8443121e245c48c93a5106e20cc3458613175a27646438cbd047e07744ac80af07fe068429288450dba1b6442b82ef00b10eae2fa8c5118a6310c625868b0e921614292892300161f5414c84e50ad50e861f185c11952245c36391cd11950a1620187c284070f8c385406785c605b2015c217043200ac5a8802b043217e40fe8203003e1d4c0338cf31c4653dc27982a1123238dc14c888f0b16222a033c20303fa00ac00f82190bf2019c15082990b220f1c1428e2885430e6c48842858bf2216ca1e41159c82044471240678406304c05687530056007c10c82fd13ca33bc2c984f319c633d42c18cf902d614942fc81df0a221afc30d84ed22d2230c46289190992131c40988a111122584a388f8b08da15a409984eb07421cbc3e6874b00ce0452101c21904262ffc015c3a50432085c1d58b510a561d4c1d5801f0432080c2c984f3050a33cc7118dd9005638da142c52b0756080c2798593043238bc2f88dd68407304c056839b02861d4c00f83ef043217e40ef8cfb1c5638f42c984f329ee377c721890f123210040b585850a4a204c450888f0a8e0a8410182ab0ad61cac14286892b4114ae10c821317fe0eae17e861107560bf4171852b01d5185e42488848c230b8c1f445f182d60a922f7c5131819178646188c5274a4e9ca7b8c7d194a172c65545c190f632a2259c08b09663ffa2dbc4e91a4916664068d128b270e34495458399e6161467a457f99761614660454f8a3a0542023c767008d15362c28cac8a971fbc86c8b948a0b53eca7c86950985036ea7d80db29f110d621a87fb220d10d621a902d249510d613b843525210c9e2b180650b7a03d4048864f0135095e1938256899f22bc5f6426b84d61bca213cafb0b0a2bf2077c7b7084d02fe14680ef099e02fca1040e38a3a517a06dc69f0afd001e003832c811353cc2c180e301b60222244c5f711a10d4e9d38352884312249a643f3a93e3b0202ec5051002017203dc07f00f50fa61a782fb02da15341f98213074a10842a58aeb15d21ec436f8f3f12424e9c01b8ad507d2259c56d454b8a9a0e9421085f50ea6543c382854b0c2a16141358b6d0c2e2e122a5c54d08420e94382854f0b26543c2fa85d50a95164e1d28705118623149d293a70b263cfc2e5887507d22d2a2c9c3a516fd153ea8785d50e0a17d45ba8b731e7e249c447854b8b36186a1f9c42116020e94581854b1e7e248449393a7111e153c17283f28a9f0e942a585f50ea6543c57d85d515ee1614a82454d88422304210886915e509ee3dd851104f5108610b854f0892153410b854f074a08745d687ad1e7e24849d382e50841153e2a683a52a1e209a2a6c221042e18340e182af1915152e58187b11601142631c86350ed5138665d8037189512fe2c28b7689031eec3db8b5885ff2d3c17f8b5a869f12041a782fb02da32bc2fc8217042612fc27084fd184d13865c58ae52a1e2dbc28886bf0f6e0e943f28b8c897f32bc10b821316f20eac6134481869e0bec0b6848105ca134c0528397097e157426980a5039e084c28485d309c1151e14182a0897f0b9426980a5072e073c1f3855d0e3e12fc2a2853307fe101c0a98c868a8b314462983e50bee1e12299c1dd0e3e174c14180b107c2110c43d89190fb21af4150452f90662562150d4f707c61b1c15044bf972a2eb43e08baa89030d3c17d8481097e084c2978da90822146c3a885088a5f084c2ae852f0a6630846118d4112424e9c01b82e5176914ce1cb81ce8a5f0b943a8852b8baa084c270c4e11855146e3d688808a131edc34d44e582c21a9a270cc2d078a2eda0e7c81b0286304c05d80c7049a034c04581ce897f12041a780a52a1e085c44844bb8f6e1912258cbf1175e37fc1e38bea89571a5c5bf4481869e0bec0b682e50aba1c7c2404491880e258c34644818aba110465a84070d1a24849d38cb3006e312223ac7d3006d1146048892e8883110465a444b88422eaa02ac2e500a911264118b0088870a0c308803688831b7c65942a1921e245c422883305d23bd4150426584ca1fa221dc2832a5d10de21b8c8c8853175c2e88ba4884f1eec719434f869e05b465782191c5d0d3e0b6834f084e08642148437843e2e8a217c5b50fe910a627980a4884f086410f801f1745108601b8b9487e72b4c9e58aec869f05b4646834f014a13cc1098bfe869f05b46468213069d0f1636083e30d050bee69a80eb85f605b407584fd18b6084c5e540eb98b6084c5e589ab078a0e944438c5b0bf217541cd8751028613cc495822705320fcc2c580eb082e3354a338d72882f162c2ea851306e6186c46a8cca81d7221c6c88d7510e603aa1f9ccd31b1236041e3c59106e50f1662d82191aa904463db8110801f089c00743c18b0a16446b143ab87ce0e6c0a18db106920eec7e1409f813e01621b9c5d5006e144c64442fb9a6a0dcc17d87b7164d0bee1b982fb02da085c1d2872086e705b417d8b1f101e007c0f042fb82da0bec58c821915dd0bee1108d5483c3085c10e8b9683ab07840ea41c3803e05a2075c5f519ae03ac6c3416d82da07140e18d3482db070c0b68d5485033bf476541c382da183414081c306e60b5c53194ef01da026c04882fb1b3a) (q (ReplayFast.packedGroup 6 0x1db424480e9059a3a6c3fb890f274a0f2a074c025051a0a140b681b501d20a0c11a88971bdd08d62c2828502da1db424481b5046a132c2e542359cf2044475040e9804a0a341428d45053a00941428d5507d6103c0748d7f054a058411a953102821bea14ec025053a3454146828502da06d43b682f91c06360473d831386ee160217cc28d050a05b40da82f91bf20f4c1bb80eb0b023a0217cc3d31b0e03ac6a3429d804a1db414e8d17051a33a4142816d07a60a5468e429d804a0a34142816d0eda0a7432e82cd850a1db46bc429d851a0a140b681b50b0a149414e8283236a37bc1898580853b0a3414281b51afe35ac6a282f90b950a3614293b708ee10541ca85b11f460ecc17b88f2850b01942b180f50b6216f40be8177049a19b449f802c84f30fe41fe8bd483f730242e58be8828710541b74067a76e16f42d8817f08ee1c8c185809129c61402012c02500ce298ca7782d701da026c04881fb0286087c30680a91c59090614183ff034507ee03394ef14c603b404d809105ae00943068143043e07ec0548e2e83f7118c0b694ef14c603b404d809101ba3bc416b860d03f602a46788d551bae494c1ff8807106e10ea0fdcef129de1834054816d03ba05846ea8cef1aa60bac1ff84470e8a11b485488a28287019ca778a6301da026c048846305ae0094778860d028602a45ff414382da0f4c5f7829d1795019e0a1821f03ba019c0128e951ce238b4171816d1a2a35dc2038283034507a69d285cb1bf1050e0338c2481d70ddc4674067804a306c075821f02861b4c03381e903f6204468b41fb8da639ca0f4c6d3005636fa033c5850a4a019c09581e88287050c71a824104f200ac0fd8e2119e21dbc6eb86811aa909060898e2e83f705b40898da0828700ac6ce812b0a4a16142fa81dd02863884678832524a5050e30d88c51c4233c4404925281d7009460d80eb0da60b8c1668c27055a30b42c2861b11864e9412340eb81d6050cab680dd0519050e12080eb805600945ee8113096a309c2c282ad18360b3430d88c3119a4e94433814311ae2fe4604837707ee196a012c5d501d60094a778a6301da026c0488ef105c62094015839d0595009607583f5050a07ec012436f82fe075c7d1809105ee1c8a012ce950da612241b7956d01ba3a4c4428925107a009468a436f9d2a1b4c244836f1d2507ee14282e302da1b4c09584890782101c0fd858500d6132c3cd41fb8912131c74c812b03f5131e265888487830f042c28e9a878307a42928e9a86df2214492883d06de37e2142c2e302da1b4c20782850c16298ca778f8101da026c0488d77098e153c1e0428585c635dc171816d02561b4c6bf8285072205fc26486a7078113266bc81fb02d90a1624484c70b0a352403582850fed131e09581fb1af10fd607582e302da237c1fa8a631de203746128bb70fee243c41b8bef09830ffc21d43f585c630b419c8921274e0fd4235cc31006e2ee21facc2d067224849d387f702d903ae075816d08d6087c1fa82d7098238b21fac0eb02da11ac10f8d5507ea38b4ab884c1843e04ac259c4011c5d11e672184018b0a07ea1fac21f1c5a05b41ef821f0802559c1fa956b01ba33c40b684b3107210ec6eb44019c5a077423c840119e112ce9d387f688f3377c67d87f707fe0bac343446b97fe03ac0b68bcb184a0fe449b445f8b0a1c0a20cc5f51c5d10066eb8e2f10fe17321adc87106b60f2e4428e98851b30b41238925107a2f2c6158025176d09065ff816d07a655646168241048f0ce45e540eb8056044c19384630ac603d425a80bf02c205f40bb809b0616024c087850b01d6087c1238d9f1c7a38dc6ec82eb06f2416a123c489048e0a34461861b28b2552a146d3a50519091e0158da71bbe387c67d82eb02560f6c11e83790fa25162075c4890056091c5ff88c3119a4e94433814307aa03ac1fe842511ae1692075cbf917ce032e1fb80208057175401540398146032a015c0eb0796029405180590056183401c8aed16022bf457b81690a2217d43a98427287900e607583cb01460bf41f48059007210cc065c83516a100e607583cb014601645a882fd01d60fa42b183cb014a2aac36480650b62028c2cd860d106a0fbc3a9846b03f201c403f80390216117a01cc6d10b72148c01c879d26f5024e065851d0126043a1e5c0eb00b2007c41a881c8757165c2c58b54852300dc720428d91a638ba075c0eb05fa05b41cd856302ee05f403285bf096a03d423183270832559c0f281d9028e23a414682570ef21c3c1e58ee082870a445dd40eb81d6304c06380bb02850d3e2fa83c68287050c1f7839b0966548a075c02b00b210da04ac147012a0762057c90708f2130202cc2fd00b2184204fcba3043a2be2003c0071f69016617e8067072e00ac17e82e301d60d3c2ad85f500b21d4c0a187510692164c05683a505420eac14c85e10886162ca76861a80b30bf4171834f01d60e5c1f3802b074a26ac02c82f1013e32cc2fa80370886243c48a8917274a226c419868b0c262eb465e823b03da161429294dd0659027e4d585f500562e546288c530a8a312c3458c470b0a248400593a70532152c04b851d0e5a3b0419683f30cee131202cc9ab074a0bf4171834f0bea03ac1cb83e700560eac1f1828300b227445d58cc9197632140ee84070b96) (ReplayFast.packedGroup 6 0xaac2008cbb197a1a2c1718c5c85573304661868b11cd093601281f72a9e09320fbc04f073a1754012802b18da2e646398c7103ee0f842928359044e147404b890f122a048c0eb88a1113614fc0b0843d08c20aaa17cc04f0baa0094015811503ee0f6c14c8359122a226c12685a70bea2e9c65b86330dad09361268373198232ec13ac12b080109365d583c7174907de6398c7118ee0d3c6354115873a089c04b944503ae045c0ce40d58dbe1242027c04f05f233c2069c5f50bf23242057c2830691013e12680d5015e013c17c83cb0d8e009401581151b4a38ec39a94f7122a245c48c8843111a223c0698299012e256c1338ddc822b093406a80af009e0be41e58025005638b442a83c70532025c4ad94f7122a210c6ce873504ce375a057c0d50da209341e582f9004a00ac08a814503ee2d841e880ad297602bc6d083211c8102be36380af0cb23692057c5f5015a1444088858b0532025c11381d1057a10f42aa80af0ee64b6c8a38275272904561e582f901aa0094015841707ea324471b8da11c8217e41f181150a220af429b84b287eb0be471685f505f20f2c2e980250056161429283f503be100c6d283c129ee50f48ae890e882f0be471782f91c5a17d417c83cb0ba6009401585850a4a0fd40ef84031b4a0f6c3ae943c880704441e543f582223252133c3db047a099a1e5c2f901aa388217cc219059a0864015802518de0be42e983d50d8e0ea61c1823d27fa0ea438e43c18ec653da1b7c3f727f9034e28685d3087e1cac2d484e6809f05143f58b61009e02ec3a680d30e110be610c80d505f10c4628586d1195221bc3608097098a07643b9938684cf0de418840d587820352127c3151c6503561338025049a21541b883b505a604d406a80cf09f625241b782990a16093c44f8e2c84cf09341b883d105a6048c27d802504ce08640128cac84cf099c39a87f707061bfa133c21904cd0f0612680d505a604d407982e686df50b4497810e86d3110462d4359805600dc3c684e10e6a31da1a4c2eb06f254e21a3c6a508e90c960bc846e860731dc63c804d05f50be60128ca0859b009462442a58056337a14ec02b1b850a261c188f8850b0094133c02b18dd093e0158d9f1b4a0f1c66c424d804a078e0f18241843210da0f1cbff042610da0a1c025005631bc1098bdc82333c44a0240e185d60ddc82d40a98a520464a0240a7829211542aa402581c253bc53180ed0136024401282350d6a00ac30681430152029a0a1c0e129de298c076809b012210743058f81004a0d040bb830b08aa050c02b417f8b160dca0a1c34108d2562c2aa40e182fe050c0708025046a1ad40748df11c1a2fcc2fb81e3049d05fe120817f0bea050c07080e9049a37bc127c16d07be35143c28dfe849b33b46fb8d4f0162110c70942418286038401286b501d22fe426788e3121d05fe0bf81e3896a050c171821f1bad05fe0a1824f0049050e012823501c2050c0bf816d0d6a309c0f185f707be09046878cd30f0a3492120c4030bee07740b683df05d60904a7b890f274a01ac3cd42419ade103474241e383ba349c74382411b1505fe0a180250d6a05fc10f824c8287050c0b683df0baa099c2e58921274e1e3c20182eb03c653dc45a41e382da0f7c01286b501c24e9c14281dd0f8e078c1418d0a850b0a14a7b9081177d0a165da80371841099e0a180e1004a1ad46168e791a3a02c475084431afd050e0a1826705c638d2133c0e1004a1ad41ec826702da03ac1bb821f1782308c2c08bd484cf00942ea80e10d6a00ac0a1821f07ee0f645f38bc118461b1c1bb93fc846b55ac07880ed06820604384823481d312d4074424f8d6a12d45f7424d89520b8c717417f8952309a0a1c14305d6172c491884b0e92100c2b1816106f20d1a0a1c02b02da0a141718bdd043e3672074c39502850386015802501c205fc1268dfb049e06d401280e902da05fc1268e9b080e01ac34689211a2e4e9c43f803703ba30da127c025049a05fc0748d78849b08d428e824c82ff093c0bf802b004a03a40b680e107be06d41338289004a00ac0708368851300940da802b01d203840b683df02fe093c13381dd0bea175417585cb12424e9c43f87ef0f1e1cb435d89530512162c034828d86f21cfa144ccff0016346a133c5f50ab617541448921124e4e9c447878f0f1a1aec3968953185617bc01b83591765093e01281b5005603a4070816d07be05fc5e588dd0bea175449093a70fde1e3c39686bb12a635f43608417199905fe015802501c23804012817f01d205b41278d1d07fe0bac0ee83df0506211448780371d41093e0da8c2c82ff00940748d7e81c317ac9db956d08ee05fc2de80ed049e11bc070802d0682024484c424daace55ac1dd8302846b149c19a41e987a603aa074c0650ac602fc2dd817d02ee09a2012c02501d210743058f8129de05dc53186fb028209341a4809103d208d413381d906ea38b42c08d1484cf00940da81e91ce108d601282851aee07a60748025036207a40b68ef105ae08d46bc865d1c5d08d607494ef03d205b40b087f7121e2284133846c83d3118c074c0250eda03a468a8e8f004a03a4146828502da06d41ed8e95046a07a448742358baa00dc3ad40e9804a0a143b68489036a03a468b816d0b0a342c68d85110e0503a6012828502da))))) (q (q (q (ReplayFast.packedGroup 6 0x91e3db83728487176429a401387ba004a0cad0a3057d01de2fd819480bf0c6403b40238022017a00dc01b004507de19483228367176c26a417f8b3605ba0a1c4fd0b2504e625a834a824f17e449d4115833e203a075c5d502dd035617e83e8818b031412940b9833e209a051c19f0145023e26982ae80f31eaca27405f802a049a011c0230cd900c65ff8c2b001e0b8402783df00be00c411a80e9185a309c0758bee8063003c02782e101aa00c202fc6f70c2a2f2c3fe8c2c8063003c02782e101a21754149819f01d2023c23d851d012e25248c0912d00f200c496080b900be1f9c3ef806281ab230c46293a5274e091c3fb8c32811f30ac15685ef0c3619fc04783391252219c06a859117f6032c6f140d59802032c5f8408f979a16445e3404f85c205b2007c08f001e084c166400f811e013c007831b176d023e06a8213009e0e740078115063600ac04b822703ae04e40a186d1064605fc0478be482ff1b048a3930d04ee4a620a1c51d089e035c25e807f0615045606a8213009e003c015831b011e2f945ec8513068d04462fa817e81ab0a14047c04f073a013c171802b011e08f49438615000204341658435107e075a007c0d5001e345206ac00f1a36003c06a8111022a17e4152804f05c6543c0a183df0f0a33420a1c5af199d04560078111009e113468e4111801e03541098bb681ab003c166408fa3a222540ec406f8e6a1b1c11e87e2804b0a0c44b400f801e3a4c012804f00de113400786572a1e175417180d507b604540fb8e94801f013c1ce8111044e048c00780970baa1614047829d1d32256c0d9408f80de013c1ce8111044e050409a80972a1e1b44171802b0286023c4ad80bb27da16cc2d8826503221b04a694143801e01bc027950f0baa04442c2844d05c6050c121824d07b613a40358466849b013c1ce8227028204d404b950f0da20b8c01586c1049a023c4ad80bb27da16cc2d882650322534a126c04f089a3a6a121c00f009e01bca87844d05c6050c1ed85d5004a0d6448793a5196a013462d4143804a00ac08d82fb028617e46e286150fc9050e17d8c6d0f8231e2088c00f00de013c171844d2a1e009401581110286371c7568cbb1cc639fc6c283e30812077c2c594f705063a9448d885d05d637fc0c3887882870094027806f089a003ca8783eb073a0b8c08886570da2175406a83db053204540a181f7878a35da0a1c1df0a260f6c7408d870d8200dc14184051236217423a802f0e3a0c1424b930905464b9a08ac657194632f43c28c5c81ab00ac08d8db51b921cdc17d406f80de03541098c2480df003c2e880d500de050c0278025073a15741888111044e048c1098115036715846ff41158ba204541e288de822b15845fc41118b220a6206ac025009e01bc2ae842901aa050a037c06f001e084c0d9406f8286003c02780250afe01bc17181110b0a039462e411181ca317a037cba70b0a2e92007c04f001e1574037407980f21412037c00f009e0e74037950f0da20b8c015819102a6200c088823d24fe48fc36083791bfd0446368811b04864bf2037c00f004a01bc18882db022a0c0c2fc821305f2099c30b8111179104562ea824d0bee07dc63e8ba1022a328a16dc00f05b60c464ad85591dca025ca7042db85b601bc007804f073a0c0c401802b04260f1c04b851d284618f2181c2e3009d099e61882671bfd0be6619826717f10b6e03785d5001e013c01280d585c6054c12683db047a035416d82f909c6315217cc1dd047a0f6c1bc90d70026317206acbab172e03545cd42db997632141bc8012849b2eb465e8c87022b04ac2b0406f809e175401582f90baa013c012802b10ee0d6448793a505c60c0a007c06f022a003c26986d1009e00ac3638191047a49fa037c02b004a003c03785f9009e0b8c17d824d0222371a126c5f903be00ac269811b0ba6044416d8dcb07c650f448b85250eba544a08ac02b001e009408a824d0bf2084c188811118610c4610985f903be0c442e9943d0642149461b4321a9ee243c8ae83c0862317e4088424d83ee17d45d38811196d07de0fb8111175507de40881111975045603785f9042604445f2406f98e617d40888c76801f013c08a950f0baa01bc0078e852a1e113474382e3078a35ba007c02b009e07dca8785d5001e39fc2268e8105c60f146b6400f809e11342fc804f2a1e09341c884010e06048c00742ab847a0492126c04f2a1e0b8c1268dff1a860f146fb424d8be239e20fbd50f0baa36e4a87844d055636ea037c04f022a543c2ea8025005631b40378ca3194a1cd42928359080217d448a81230e06226c29e843d06210456027802500560e740fb8321022a102c12685d504260d3c6198c31078a0b8c5e6434f873a1fdc4878813069e089c04b812303ae10040b08179183a30e4350815d01ba024a1a7c5f9069e30aa08ac04f004a00ac08a8213078f17e4258826718620dcc60742678fee1cd448a884304cd0d3e1b98298864307dc027839d004a00ac190841108560ecc1a7836b8ec215242b6836b0306242a1a7c5f9022a084c5ef8be5078e2f62190c1f70baa013c01582f984262f9c5f282ab878a0b8c17d41f7809e0e7417c840b03ee09363b085490ada46fc0c183b312160daa0fbc1f707b6013c1ce85d5004a553c1268299044e048c1ac890f274a) (q (ReplayFast.packedGroup 6 0xfac93b82e5032e1da4595402580720004051803100be0fac0128b1d07be49dc1728b41015e2c2a012c0390062000402f83eb03fa0294051927705ca065c36880250a221afc9bd9221020a07fc8db4025964e009458a405f8146224201cc031000208640518b508003028c0188039083e0b94171805700be07ac111881727f6000457b8aef004a2bb2000c1b10062028c17280eb02fe0b8c58f800116ea2dcc39e82031615000601880a305ca0b8c0bf80a5163e0ad4000826507be07c2000c03101460b94015817f032214c4a73873b015a042c07e8107018a0004a98843d057201fc23e405f8062028c01c82e300ae0b9402f8ad315de2c040728aec80bf0b9401880a300be25c41398b6b0da2028c0bf80a70d7e4dea053c6d1162a2d94a9b405f85ca0b8c02f4063816230b202fc0310146017c58e80c316e9017e01880a302fe018c5be8ae311d61efa01cc0a30062017c170802b0072118c57b8af316022bb457885d307a61b0c1d4403980be0b8401580390062029405181d300ca029c2f98b33014605fc05281af014605fc0528b7716f216140a441d380be0b8401580a300622bdc5798b0316022bb457885d30d860f4c1fe93b4814f0b841998563073e1b240b082491666019c59e823d2495017e01c8031014a028c02b80a7045a017c57b8afd15e6109c1208b0080bf00c405280a3056a05fc02f81af835e2dba02fc031014605fc05281d307be00c405280a3095e017c09181510daa515c5c584011709029e01880a300ae00e41168031014a028c10580a716de2db42fa858502fe1c0a053c031014e0f4c05280a3049a099c30a860f03e309ac03c81f11715099e01882658146029415a817f029109365908b23164e1614120c5f50499082e01880a5014612bc091813f041508b601c944905cd082e5aa8b81085a24da0f8c3df014606bc2c28b850f0a2c820e9cb79014605fc05282b5035e12fc0a441af8146117c5b641518c1602da0a4c703287a2c3a09fc40116ed03865c58b59172603846ff40c587be1b3c15e8b148187028c34b83531241018e0188062814f028c17f8b18813b2d5410f8ae480cf2c5c5888b0701c22c12031c0a3163d016e05280a316f1015e06a816d15e100e60188038809f074c0eb808b068100c600182e5001d000e00182130061004e09f87f30e85000e132800f0026034417081e5009e0bf4133805b0006298ca7782d7083a09cc0f880ed01e2026c02b8151054638ca001c00f05c21bdc001851d1aaa0a949be80298c2a4e32001c1e5001e034400180292ad6182419a8105020216cc2e183b7048100a6014800f05c2016c0278d5504f6029c1528e371c7a08b46ec405b872a1054ab686e7020a0bdc0334029801e034401480970a3a113c06180e30a061a4c39c82b2805303a411a800f0062175c17086f7009e0f746aa827b062a0a949be810d0bd603448c7937d275607b408286bb23ca03140a4809b040a081c0eb83b1077a16f433e85068027099c646800f04ce216c170804f04f2025c0098a6329de0b5c07680f100f6082c20c81ae8027099c13c80e9012e003c027885b05c200c402d80292ad6200c486810506ea38b42568012805321c442d85d700520a34142405b801e099c17086f704f203a40188235005238d404b847b04ce216c0cf880526fa452c082810b2372463c02d809d00c653fc3ee427b9c9239046ee8805045909e6007804f10b60b84306852304f20a7416b841904f50a7637b8871053a4df4152c8051c6909e611a860d0a46216c13c936e854738b4053c419006204ac05384011c310a766a8889f1aad06be0d7827b84f61c0c71641af868211a422981af0c8d0a3646188c5274a4e9c710835b21023922014cd5d1aa6356c43e8028850b186c13dc3611c5d0996132803084f338542c58e2e805338bc0148dd684cf087c0184265843e323212cc8051aa909060c081d08417026c10540c18ebe1aac11240a98ae61922018c00f05ca003c01880a904820c3406684fd07e207cca05812304b2367413280c11c76100472085ab04f1030600780cd09fa0b843aa83f103e604d46ce81231c42355420285110bf2173c2da85b10b66003ca05863b07be42043c2890f1232204c447861b1c5a38d42c884b305321d7c2be8f1502c2395406042658152323412cc241001e03341f881f30246502c27e830d015200c410c826504ce32ec3fb873508022454660884304b209e64ad8dfe84cf003c06684fd05c2502c1f881f302460c3410c826504ce086413c827b050a256c657428587f2086463f833d195909ee10c85f50a9a093213ccc5d0fee1cd4200891518be210c4ad825918a9099e62c8ca3080246d4652895b18f9099610c8c6e84832ffc0548240845b0bac14640a9801e0c645ff800f063230ac007831901523bc4027822d046f205448d886701962fba116ca6329de058406e8ef1001e0c64170804f00622f245f680cb046e2182054c00f063230ac00782e1063209e402780310152046640a80219236219c01040a9801e0c6460c40a78a26227a018c00f01b22ffc00780d90482134c00780d901a20794027803105fa298ca77841d1de203b404d809100ae2ffc00780d9009e0b841324057829211540538057023202a41164265979630948da8bee84a71eac1e2403f807e1122126c5df04f5) (ReplayFast.packedGroup 6 0x17400080310006088410c801f0016015c08f8af080170014018800304420864052805d0002002c00280310006088458f8b7902b255c45bb91b51685002e01888690005001602e80010062000c1108219083e183401c8b0102d2007c06782d301b22bc4091805b0049000e001803100ba001410e800b00720272005c031000a07ac04f4003800a08740188b1f001e00c4002821d00ba00e40058b792ae2000c0f5807f03ba1a5c4908017169621fc58a4017801e00c4002821d001607ac03f83e503ba00dc586400b85ca002a007c031000a07ac01f8031000a07ac109821d15de002c001805d009a24849d393cb00a9000e0018031000a08740f5889316b62ca403f83e503ba2e4c01b82e5162d002e002821d01450016018800f00520b8c2ea805d15c6085c002816d00b100165e58ae30126001400583df000602e406a85d500ba0ce449093a70fee1e3439682e5184e02bc015846a8017017408a804509262f2c00182ad07be02e42ea805d00be0ce4005861b1242303400b8c2481272b8c10b81e100062eb42fb805d1756221449093a705ca112a015c5eb12a900a65ff800f81ca003c06984a91c5e017400180a3017203640158d9d0006028c05c80d9019e034c00784a900ca16f416981230052158c08b80f500ba124c35880930666038c077409380ba00ac0188e3b19e6056c08880931c2d00a602e802b000639240708cfb0222038c70f400f81ca028c00780d31aaa000c02e86f7100a00a40b6805d080e0004402868d12424e9c3fb8927111e000c37b887101b217549be861b01ee168c2c680ea81ef33cc71d80f71aad00c602e8030823f12a459b411580ba163401c40ef9ba637740888ce281d70a4467a40e18006017471e84791b4d029657c809d89522de202fc8c3274a087419c40178a160bd2007c0031c69001661680038006005c002800f00ba183401881c3000100160018005002f118c0b6400580ba00c4001800504320884578400580ba00c4001800f18d2085c59640038006001400780a480070014007805d002e000c01c83550139000e007805d0005005e002800f03c5001602e800500620004067822105a6036402f860b00ca53bc01c8a63002e045c0298b790ebe08cc0dd82c91e22057c2bc405f800a017402f405b80ba00c400084010222016c06b8298800b00141aa800f01a7207c051400580ba000401882fd01a6182c20e84a500ca53bc7c080d905a6045c0cc88b102a206ec139800481a7017400080cf0062003c06980e101b2035c14c824f0756175402e861b118a4e9c1878217192a091c62240d78a3a035a051c05d0145038602e80010062003c169812301c2085c6488401191d038602e805b08022d52007c2e300ba003c0cf811501aa543c1d3805d001e0454a8780e101d6157461340eb843a003a070c05d001e0454a87819f08221e042ad821d092603ac3058f470612108c1728a0f0e8a1b5435b811f0bd62f2c5f880e1177103ae007805d043a0454a8786e8801f0b9407581b101d6017400780ef0072157459140ef80ba003c01580eb0f2e05b409f805d001e03ba09fc03915c6077401b855d162100de02e8039006e0a0c487883b16f255c45a140ef807215745c540e580ba0392075c05d01ca0174007889c81cb543c00040e186f603161bc83b8815f103c3f040a787b602ba037c37102d1017602e87b700de029c062821d16f903163db8c2a814f1edc34280ef082236a430c80a703ba084c0628c6318ee0f742088da918ee0e74172842b18a20ecc070836b1909038611e828307fe0bac1bc87f90f0e0eba062c4111b523bc4172882514c6283c1ce8101020a18dc1258514814f01bc615409f8426027a047c09b040d01be037950f01dd01be037808f01721c12047c06f018a0fac02e80d508220a9c172842b06ea1edc04783bf01c217b41ef81df2a66048c10b8b15164e49dc141823d04de2d2a047c5d501aa1edc1df80e1011e085c5b9408f87be023c58a8b27014e2e12070cb01011e32a2062c80b011e1202037c0c50f96543c1f58db1063646fc172839d0a360eec2ea84bb1ff61edc3d68dff1ba234b4175837907b601ba062c44d01dd030e39a877c814f1cd414186c7055501763dd805c80cf05e4a6d405d85c61edc7194045807208746154039806200e40b68b3305c200aa01cc001006200e402284a505a6048c09f40458072118c061804504ea00c45bb4045800217ac01c841d0c161e042ad8031008a3d1c01c4045823e13345074039814e00041698123080200c401c8b770062156c05380012a1e0b4c2b180bf01b2033c17e83330472053c15b807d073e017201cc0a700020b4c091840106e20ec406c950f0ab600c402280390a1614741028161018a0384587833300cd03862ea811100d2080a062cb8506660382053c0a7018a0b8c05140c5814e00c40628b51163e12ac49093a7006e22ca062c03116f9030e0188ae2814f00c44144059806218340b48b9900b20352052c21d04422ffa051c03116a1016616f805880ff035402b821315b1017e018886880b72bec10c8b52808b00041b883b507620b4c09180cf0ab600c42008039285a081408782b7008a0f3201cc1a916ed00965768219160d0006018805b00020b8c01c40018002084c01c81fd0062029405180d5004a2cc459d8ad90d7e))) (q (ReplayFast.packedGroup 6 0x34d2148d23d1aed01ee03d923d05763582146c1fd012501ee03d81fd0aca024a03dc07b01ab48f4302923b1aed01ee269847b29de05dc53180ed08a20b5c03d923d0a6210fc35f8423141e18dc35984572632035499542858f56124a13dcf4d12ca53e213cc01900b109d6171800a84df0f84a8a829e84d74724a9d91ed112a066a134c3a50011099e0cd880129a509969d495e4826318d409840d38476034a127c23319aa1b1c6b942338d821afc66741f98b321b043638e8c83e71b045da41998d7e1b0462340c7916e32a203acbbf0d8e308200cc019096e13bc004401980ea00640f995308033006405d80c705ca543c25b809b03e63eac53185b12a66045c0cc807d05c61bdc11c82210da24b54119802a83e703f400cc40f07d607cc0fc85b11f560824076801902821b2203ac4b707d611dc03a81f303f216c47d580ed08ba002203ac0c7017603f403a424d8f72000a124c04f073d09160d38299030634fc35f871b11e222249d38243216a0782064c0c90489060e0c18111042205e20e5c1af03061bf40d4418d83960632123c3d927f909061be81fe800300044564239800241f211bc00112a108ce000895684630004389416f800205ba116c0010461088e00091f48443000475d421f8002336a10ec00116ad08660008fa0842f000459a421380023182105c0011ce908160008d4a840700045fa41ff800237ca0f8c0011c2107be0008e7c83d7000465c41e780022e0a0f1c0011c0907860008e3883bb000475541d380023a5a0e1c001186906ee0008eae8363000475841af80022ea20d4c001194d068e0008c82832300046494183800233120bfc0011c4d05e60008e4482db00045c84161800233aa0adc001189d05660008cf682af000469441518002347a0a4c001180904fe0008c3c82570004617411f80022f4208cc0011b1904560008d588223000461d40f98002383a07bc00116f503be0008e4681d7000466340e980023ad2072c0011d1503860008d2a81b3301c10a8baa81ab123488840d38a7e3f7c29e40cb8f56325205fc7ab1c8102e61c09208815f106c0ba40a58bd222ea050c50f28ad005e2f181dd002d027e027800280bf000474e40098002002202ec04d00b30004614404f800200bc004404d842200a2017c02f27c6179c312804d009e09ccaf4404f809e0134017862527c617942e784f504e60f5c3128521042201646578c6f19361afc09580f880b331c464083830f721afc1b7404f805e015c0278cb280af09cc312404f8422013601793e30bce306401793e30bca1894290850b0b9e01341398ba2809b30ac1fd804f17ba30343dc86bf0e6a0132027cbdf07a60292017c02100b2017402f809f0f721b049e58915122e246c421883310ce015c2b28c790196321c01780bf009e32f41c1812b11c900be3dc81dd07aa0d140178c6480af1ee49e5891b10ce245c41986c10bc6028402b80cb195603a46fb40a198f236ec91e89591a79027e010821100b1017e0ee83d51ba2084466480e9247a1594aac8e131b223a34175828301621b1c8d5405d8042016402e805f04221ecc1fe85e30d8202849e58caf1b7e03a42b2837700ae37c202fc2110f660ff405093cb121e4e942e5838300bd024e6b5923d1941017e63780e91b29017602e8dcb0f5e084466080e9247a15947058d8906263a1202ec21100ba48f4659405d84221ebc02e805f0aca32ca02fc7af00be318c6b980e90676353202fc7af07fa07741ea829305060e840d1809e80bb31dc07485651b320cec6dc4059985a0164613404f872a013a02cc05900ba017c2b28ba280bf2e8c074923d00bd01765d580e900b901661fe8c2b0f6601645ee81e9012602fc5f78395009e24dc612409397961b04328405998561ecc1fe83d517ba4eec60c404f8a3e0c94a5b804f0b76060c134402180b2008474d8e990126084405c87b31b7e32bc6bc8e8f01d21972049c3d70bca08440578093017348f4657409380d6024a057c565195d024e049850b058a39ca04ec2c51949024ea4c861f194a317c2f987848043016404980211b8a02741eb85e3247a03a4aac85651cf202963dc86bf276902761088cb48043024c02c8021013a0ff43d980e9247a24f4051cf3f11b9027601083d70aca48f42fd8d350f0a36ca010c09d042231243d980d10caa1aec63780212bc902761088c6f013a00863d983fd0041027640a8ca0812701640498ea10f5e027204fc0e9052a37d204ec3d701d20a546ff409380b201fe1088cb280b30164074856500fe30e461b8be1183a1ecc11b407f8aca03a402e923d00be2f9c61187b9046d017e2fd87b300be0f4c03f88150f0a243c7bb8bc480ff1ecc0f48bec80bf2f6c1d68bc280bb30fc5f28dff0f5e07a202ccba300b2016e28f862480b32f7460c80590f721ebc61f405987f60464615405792321f6448b883307aa02c49ff81ef060e1982017c02f0141005e09585250fee243c48c88590fb2005c8fd405599760844618404d8d4a1e22022c15703ce0114476849526510116250951e807f000472c400d801a03ec3c38444807300046e0403780023a42018c0011a3100ae0008dfc8053000465840258f721ebc66440178bb61cd426d84dd0ace10c2007c6c10d7e33ba005c0011af500160008e9e800738c4000c003043e08840188ae3000a) (q (ReplayFast.packedGroup 6 0x2d402f803f0c7e1c943518299065e015c0d382450d7e135c8bf40a9827200bc2328a6301f205e40dd80e907b20a5201fc09700be00fc05a8009012e0b94186810d015215cc0838057034e1a94990917d09b6091205ac00907da040408680970122022c268813705e60e6c195859f0c61021605a9267010a05bc05a92231856084471940b5810a05bc0fe80b50306042c60940b59cee177c41082e3072e36a407c811907760954172810b1ff608840ab86d1022202c4141916d04de048c5294085842a02140bc82e3104204646ff825502c60e040734085810a02d410a820f24ce301c28c8e40810b083c04286250221021605a8e99041e085405a80b9104237fc0b182e3010a17a408c838104aa039e1cc82e50da20884aa240859cee4fb43aa80ad29860464110815707c60e04a81882d106620dc423891703420214a7b855d0f2a03a205ccc0702f2040c72040b5842a38cc0b2855b033e07f44108197104237fc73b839905ca346c36886c70171026e30183bd050e0a2c3d08174813311c4935869906390206911801f02dd01c63dc800304d20106004802f00d2010411b82e105c621ac038809a808705b407080ef014607c2020c041003209d4021805909c60012021c2e500610106017806910d6010437b804300e3007c00180f70093086c02c40438a46015c9be4041808621ac03480650ac612a42d891c326c601248a58107016a07d40204049891a4e32021c2e10ac601942ba85bd0b622474435802f00d24f840738071244e026402480430a0e148c02b808081cf158c032857510d601a4913843904520b542224041a3ca463c0f68058805f00bc02080ed083a039a076d4ef02ee298c0768451013e076407fc39b0011027e53180ed0ae20b5c0a38141013d0106034802f00821b4c08981812ad60cd445282370dee03c4076852d271a1144016914b0ade126499f4041805e010420780e79b520022020c069005e21ac020809f063206d404dc2210da2148c02b937a808300bc4358069073603fc073810d03b24ee40eb8117028e05f48e1809b0df60c2c020942d0df20a02073c02f10d601a40738327296608dc37b937d271a12149b140ff805e21ac1cd80690a46015c07f936e81cf039c8e181d681ff01a401780570a4621ac07f9373092e15cca5f932681ff01a401780570a4621ac913863f26fa4dec11b82e10441015e287820a805f01a402b801700e648f437b856509fe01ec049847301aa0d5c312810b021a4714017839b297e0224a1c80ff023a057c36f806b0b0e3a520afd31b091a444a097c6df1c010476956932d058646c207fc0ff023a120c89990ed058642fa08ed11b25da09c495b40ff893211fc89090e9058642f206ac4ff01da041408088ff06a200ba049d56b066a04142d9949880f71ad411a8573005d01ce6838a6301da53bc0bb8451247a057c20e860524761e9c507863708ae22f4044405780ae1f2491e82e680af159402b807b0f9201ca03dc06901261f2400b82a527824a5c06a88ef11e24e949d38e2100f6420437e82a917ad035603480930f92005c15280c30e221afc3e48e208187143c710407b9c42143c35f871111e24e9c37e81fb180501a601f87c91c2a030c034803f00f6341c0b740c3807e01a427a8de3033e00fc00b806929de181420e8f810f0248f40f2837f0f4e283c39486b9023a0f3c1e8890080d300fc03d8069017b15940b74069825e035405e87b3007e005c36f83f907b201a4212886110ca4e943eb879b1e7e030c2d0842510c64e9c40a93fd0d82340c67e85e7298501a609780d507b202f43d9803f002e1b7c03483f90c0a0dfc1c28d9319ca1b042ab87170a1652dc6f285db0f1e03fc48784ef274a3cfc6f3412f81aa0e2401f93c101aa02f43d9801707f204bc1ec842510c64e9c40a8565181504be10d80d48187035405e87b3007e005c36f850b0a3e1c5c35f8e4a817b00fc06a856500f605bc097821b182d01a601f80d5018648f40c480691cba00fc20a90db01ba11dcab89297002e1f243d98e570bf63cfc2e4859d12520e8c67f886728ea02f47d840c381aa030c01f8605040e03c410484151cba1ecc0e285e911ea530c6d58de303d2395a0e2c07b181a086c5af40ff86fe086c5f540d5807e1f2470a40c3807e1814082820680f701ec01f40a38d820f8c1fb837f27f9024e352807b8f92385400b856507f24a5c6f18e4b0f720f6435f85df1261005e4b6923d1aee012c2b282e50da248f411980190e9e07f400b87ab1796024c6688625016203fc8c6401780960b942b28019247a005c0e2807b01460d545e78cd3102234da051cbd519ae204469e407b9aea0d546b74017a47a159402582e50466005c0b787ff1afe0e9469a404b92da012a03bc6050cf5012e1488017009601dc03d86eb02dd01ee061807b247a028a061c04b0a3201de91e8d78809701ec00b923d0a4a012c58f85890576181420e8f81247a2c7c0fe8d611a0e024c2ec843f04362f2c2f493c111ea33440618d34809701ec3dc8525002e48f458f8d7f0b12124c03b8d351a8a012c051c21b179501ee91e8d54802f01ec91e8d7f0aca0a3494b923d1a8a48f406a80171aaa1ecc0518d790eda0aa45e586531a69028e91e80d5002e35543d99297014624849d38814802f1b4c00c8d79179617ec3d58017038a) (ReplayFast.packedGroup 6 0x1274242911c8043128424f8420802f24d491784a3091a4d1200ac01700120fb400a82e5004201bc0b780030067085401440218042298c00b800907da03c40f2841d29de00541708a0f0e520bcc7804021802e0054019802101ed00ce00b82e510d60b8411c86f72162079400483ed002a3dfc3aa80cd095e04ec277831706da16c4398821d00ae3d4c98792dd22960c7c136929c80430b9400b80490005005e00a82e105ca4f0403580330daa01dc2118021043630ac00b86df185900ce15d82e5278201ac03c807301320b8476e808f0c0600cc91d89130c4a4f04172810d04e601ec0428087013a10fc01f910e813b323c10d8ba4813301cc03593c1002a0b94211807681273b74047c2bb117901ce039860500d64f0400a82e500ed021610a807f841e2ffa03dcc19041e086c6454077abea2e8c10a8bfe80e70b8437b803300d601cc03b9325021a01ea03bc07305c21bdc019806b00ee01ee88981c1265901de285807305c21bdc019806b27820b9403d807900ee4c6c242932c80f70404083807305c21bdc019806b01524cb43fa81b9035a02348ef8117242101de45c9335093a4cb2039c6430d9a0b8403586f700e644ac0e0936a80e70b8437b806b27820b94082852100e601dc03cc29900d2305410d8e1c80ef01dc8ab8087226611fc890407781d244cc24d938280e7081c14c808700e500fe352803f175500ce019862480e743540d6913280c316cc3f640338a3e1484130810d00d60b84019866302e6014c8e9845b0cd21dfc3ba94d9001900ce28f852104c2042c086806100d64f0400a803324be116422d85e50ce61884a9485bb032e154c29c83c307da064a019c0530066532c0db835d2a52115c43686730ee9018600a86050c4a042c082851f0a42436c103835704c20ef40308415032a497ca9486c880d7005405e82e5002a1d92030c3b11e3101562ff878480a3036401fc21b041e3252017c1ab037e434a00ac02f05760052017c009002a00fc17082e5005e04e41cd822703ae027c58d886b04721bdc96e914b04e24c3a017c02905ca002427e80230005005601782e51c6600bc02f93c1002a014402a80611cc63a9461883d7042232ec94b80731c0e0a54756406180aa00bc02f807b09fe11cc94b807907ae0b8401f8015016a39dc030864900a20e6c06a8a6300d637ac73782951ccd01ae37b843f00ee161c035815e80f701e4017807e80f30154030802f05c200fc00a805f016a39dc9e08c37182a0e6c2c3807789a610fc32492e3221a09c413e8277255a4ca43f8925080ab0184017805f2782005401f82e1055218044898e770c92015403b8c1517a610fc1cd880312b61c9c6ff4077855201fa030c02f00be4f04027809300ed0146017805f2782005401f82e1016a018402786010126495c2d98079030e0614378807b0af200d404280891dfa115c337867300a203ea042cc9f0422305203dd4252832190431a87430aed01e60e8857d0af65114a724061805e017c312810502160b8401f8015016a192406480610c0a1abc217808e80c30b8401f8015005e017c05a862500c20214012406180f20a62017c061001213f403d802f00b901ee03082e50005018601782e501423234050802f27822e8c06886a505c200bc9e080d1007e005403d80a1016e027405c8079013200d4436801d018203241cd81d70f72018204ec50f1941018617086f7007e018438c810b020a23bc9d2817b013a3cfc65a40c1809e026e30085790b66495a00ed42522ae007400881d703a20e6c0ae40998dee4e0c89d80e9091a4cd49aa8efd2bb64a2c13692ce80f3180c07793e31dba026c03c85b3117a0224060809881731b540778368816f316435287b90171028606880b70186039c3dc83d90141039e06880b705c200fc00a802f00f64f0436a80e701de1b7c1088c2c81cf02dc17093c101cd03be301831d11b2026c01a926b00f20222076ce790dbe35aa061c0b705c200fc00a802f00f64f0406140e9892e126489d40c3805e57aa05bc2e1007e0054017807b05ca388417282e11aaa034417282e1002a00fc017807b1c5a10fc06186d5054a180c3128225016e026c0828e2f06c601e42c3811c81874f0417280d105c200fc00a802f00f6030c5ff8e2d0bba10fc07488f1111222649d386bf048604cc2d681ed0a861cb42188d9d07361a72074c6a50d7e1c52068c02f053101ee28f80d100f502e628786bf04c902d628f80d10aca01ee087820d016901e60ca845707621ea2011c21100b1008612c82a51ab9005600a814b001217940a282e105ca4f8c011850b0a3e148403d80b90042385471a82590f5601e46978d5307be515a03cc7ab01d2322c43b807881d31a943384021852600540a58145001217949f195290041039e1088bca817338cc03bccb3042230aa011c015029618940044015802a01dc0858625004501de00a803f05c202e403b852103b20744a62810f072a2e2205cc01500472424004401581d202e407380150a3e008a00ac2e501d202e400a801101ce00fc0ec81d100f60e54a94819c80f700bc03d8e3281d3179407340b98172039e004803f290102e631085bb0aa61544339805b08b502d62f389131e1216f4a0f40a98b6a49ba02bc35f163500fe32182e5007e093402f403f80120404083810d012e0c3404882e50152)))) (q (q (ReplayFast.packedGroup 6 0x17c11080c1007a245c07c87d70e36027c1054005801200ac0008143027200e4001841f0046001436381a6800b000c0158009000204e41c6814300aa176c01c841f004614c404c90b5122a069c44d809d007a01e4002811f03860a0c29280e901a61c72002c2110162062c10940018006008c0b7805f000200ca001c01500620054011822100be0004004802b00aa02642ed83e30f1e245c419800302860014160950300ae016412981bd01ca256409f4005801200ac001814300be000413a804d0291000e00a80230442026402a85db07c61e3c48b88330da2020c02f800900560bc40018275022a01c420983ef051e0e3c1e48006800700540118221013201542ed83e30f1e245c419805f0002002401582f10a620b0430995030476000c02b83e707160164035894f080a545c03780970daa181ca54400380be000400180190321000e00483ef002a008c110809900aa176c1f1878f122e20cc02f8613047605bc48a889b000200ac178825300060e2c035832d024604ec3969551004e02f40024027804e1d840d8402b8056012402e808503210176024805d0462017401580230132002400a8089043a090409080ad06fa08140c78202815b0df40b0405d802a012402a85db0046026402f80010332085c12340498056000c0158015004600e402a809900120f5402f81fd0a620844024821d06fa07fc1018c13054202b404f8079057900ae0118099002a09d402f80010056016602f8019039606a40d7815b0a5e245a015c0150062015400a80990046088413a828300be176c1f1878f122e20cc45f86130076077c202890f108a20dc11780652a2e1b6436e802b0053130417682ef01bd008e02f80230d8200e2011c0290046005402c80b5000201542ed80990f1e243c9d2805d02b2056c6a0826901c1017601182c10002002402e821907fe10140de81a280bb008c02c8015016a00a404c8055000601740044097aa2e1b7c061405d8bb61e3c16083a50472545a014c05900020172011c023000200a2011c09700b2008a04bc275000501b607c871a80b3007c00440558012005403680bd012e09d402f8055135600243a98058818703ac0b6820f027d02d61f283e3176d016602f80010052016410780f6812f01b40048015012e0e6c4d581cf05520422036c06d0186017c00080990012005405a89ab03c2078c088837d0ea2012205ac06d012f017c00080ff00be0004081406d80120e9413a800907320f9c02f80010132005410c80550ea61d044d58223016a08ec19682e900da038404b813e80db01b40ad84e3035d01b6111812700da0f8c20640c380be000404c8009002a03f41718275037a01543a9811280ab00040a881eb03ba0f8c02a825303de543c061411387ce0bc41c787411356076c196833104761d8405ac0b5176e06bc09f8613105e350205ac0b500d903f6004805f0002005408980090ea6050c07e80fe8227046408981e082330444089c9ab02d104460f582110255042609581e1042207aa07fc0ff03cd040e004875302d103fe0f0821503d503f620a847711ea16c410493af031203f410040bb821a189407f40778b6a01da010c1cd0bd24e841d9891f021202ec030802080d3126403440f98d4a01a207ac49b00d103c624b806881df163c03440e98b0e01a2073c48f00d1038e246806881bb122c03440d9890601a206ac47f00d10346251806880330064014406f871601ba051c7b90145012e0258000819b1f2400040c987c60492063c6690ddd0126024821727a60302061c5db0bc604aa060c05f102a026411084b903dd02f6a6b855d006d025e1f28687279502562ca8068807b005404b86d10442025401e819b14c224b204ac099002a002411086d1012e451c98682772532005404a88008133026402f40b98cd63af205bc199018d02d60b88612814307640db816e808b01142628068813f143c034409d808e054a04cc7b9000609a43d58004811f08a4a9a4087810e01a200bc4c3002e01a2044d23d010b000402f407b811201a203cc43f00d30a640348e5a80ef16f43104073a4ae2412038c00102d101be178840b03a901ae1f384f880cb08fc39986c502490136026800280af08b40bf404987b20f8c0ac403fa74e4fd41f187911e460a6a010c08b0319005e00b803f0042012488d404388b6116433984d8808308f4873400b8d821eac348878e8003002c0008037802a0b9a000c00105c200c2000c00b000601942de846300821b041f18293001621ac07a8057006e04fc037878f1236219c021956d0242087c00084248087002c231886b00d6010a037c5db0bbe077407280cf01c501ae2198008806f015c03285bd08c6010436083e3001621ac1fe806b00b203dc01b891b10ce0e242124037902a1e3c10585db019e038c01b406b80ae01942d8856302fa016447a800880af12a4005846310d603d410d93cb121e4e9402b80f703a655b42e5802a80af118c002400b84f2002c01cc0150061002e005802b00d61eac02b400b8d820a4c2f183e500de002c0398a6301ba01dc416890f2a0625649e58791015a082c03880d7074a00dc39a803880ef20dc260407380160a0c1f28239000a1eac19f914e80df12a423181d3000a1eac8c9406b84ea55c40e993cb121e4e9479f80579e8e0012024c03f090e44ba01fc0170042) (q (ReplayFast.packedGroup 6 0x9e88f80d1269d004e004816f0076000401980130f060054368810d0046001c1cd8249001e009c021801902e600fa021c1d102aa010a01fc64d0eea136428486ee804f1dcc06384d910d9004e00a800100661b440038037021a0e6c124800f007200d4a1f8027015e02cc0098005223e157c898403da2724e04071935280770aec0004027802a1b440118027228e4d7c06c933a807300e4898911101e244e201cc03926560344999403981ea01a49c040198f8a0062018c023002a009a014cdff0d7e37ba00cc013223e44c406a91108027004c99580e32631004e03480d9269d00260b780130002189400c80010c02001c01b810d03ae02840c2802904f60b44a7d8009059e1bc4320863509be1a543bd85c50b8e095c3a14029821a028400a86d1004600a405c802729a500a608680150da2008c01440198a320002009c0012aae0064009402b826a247a00cc6430001004e000816f0046075c0aa8007006e028408b80f3021e14840ce807d0d3a00640408145238a36b400983b1076a247416e4019802a028434e825103ae008c08b819d00fa00ac00c86d129a6084405b40198da20064a69402b802a1b4400794d28053066c013c00f016e084400c40238112001c01b401980ea2edc36181f2801f001c00a800f19f21b043638e76801b32b41078215180100261b380da8007002400a8d0b000e012c464800d00060e0c6d940038002196c123886310ca176c9fa8841274e1f5ca3980030e5a39c42f480610aa60a246d9400d80021d4c04083890017091c2ed82151959002600382c1006d001e00093790012001c066801900020b8c00a8033021a147c36881990016145c37b80931dba104427a83a5207a092c07d400b819a0aec2788441273245040058393260e06fc0b7879903ae4e148e180e326b1002e3d58c868013000402d80010576006400580090dbe00cc28580f90f5619c2005c00109e20b8c27a8603082240f41d2864d002a024c76e82b10496190c368800c80130054368800105760b8c0fc80090dee002c9ba810b23d2462468e80631cf1002e04f8e7880130064003800105760b8c00a8e0100123474410839301f23714135823d2511001e00082bb00320b8c00a8337000e180405e95290c4a3cd4489810d0da21bdc00581f9004600240768e9501f601e412a8229255d008e12a92d480171b7c07c8255259e4b1c879886d00d24ac2003c007019a00546248001000e1b0419b801904aa1b3400082bb01f2002c00082bb05c6005436881311fb6147c13192bc801703e4066801905c60004005810b23d22e8c01184e31969008e301853b082240f401a92cc80174dc490f92be800f001c19b80010576006417180151a2e19e41f186c104aa008c74785db00163a6c683860309e2104481e86d101264b32011d23b0c9a17cc3128e9b0a161eac3f240078032001c12a8031000218940008015004e0064085810d0a3e1b4401140279a2a193468e402380463a541d280a71b79008e8f485e5247619342dd8e79185a07dc8f780a711c1001e0b585fd00020aec00c82e3002a03a400386d50a4a1bdc29d83a50e8a15ac45388ab107a21440d080c519bd001e2fe816b000213c4011801904aa00c401c80190dba1b6419b80270506077c1ff8015000e371455180090bb60f8c03283e7073210ac1dd802b007e1cb441c87911f720324487803b0052211201cc019000213c42fe816b004600c4013828307fe00541638839000e37142ed83e707323e2401f40318dbe0d32013c0151a39008e2928001057603a400c83ff002a0bac07c825506f20d0c426884f105622a413f856b047a1d2468e401980020b8c00a80190046180405e85190c4a244c08586d1049e1bdc01880ed004e1eac66895f32319009e01180bd05c6000430089130032189400a851902161b4412786f7006203b4a9482bb1b0e335c5ea80f9102202c469e8027230d00c69cc91890f56335c5ea80b11ae9008e1718d7900020aec1718015006218941ce810d0a3e48e434e81d90e5a008a018c2e3163e0064066800105760b8c07780390062011c00082bb010e00f2023cdad0c9a2f341078c5c807b000401e82e3002a011c6c38d3d047a1894191810d21b9011e00c803d05c600543d58d771a6a08f41919286807b0b8c00a8cd0806300641718015000234d43ff8285006208cc6838cd680730064066800105760b8c00a83e710420e641d28027032e10ac1dd802b0e8200e407c8c5d1b0e05943d5921c80730e94410801905c6005401c8cd719961eac7e3403980020aec043801901f2009c00a86c10066043428f86d1227100ae015877680671894000403187c608f41c381290e6a4f240d9402b8a123b02013c2e300020f9c00a82bb073210ac7ed83bb07e6023c39686250c3a042c08680a123d2008e0918d6b19a20d945e5400980121b7c00cd3790001002600082e3012613c400a8ea11a3a0334004828306d247b46e281df080a0f6c11e8349025e0aeca9683931fb630b400392430bc61fe418080c880130004171809309e21b7c4108e01243e095400a8d1d00020b8c15d83991fb6001c96d92a90e0e0e0495f80810216147c616916d016203b2003c6c11a39001600284a7017d00162538e428007142c290806c800300240158001071a000c01180550a62026400a8005008e) (ReplayFast.packedGroup 5 0x43448f80a9027a1f3c00d9219011a03ba007c0010d76003c0678654802f000400a86d10262147c06780d7002d002600480071b390026004800500021ffc02d800e8027001400182150006002e002800700fd00260038e2c8007004c0118ba30016001401180150012006405b801d0f260ff43d7801f0006177c1c48246803f370c4998e76803b0054011800b003202dc0048005003a370c66487ff003d00760028023002a1ee400e8c4118a6124c00fc011195900763dc80050046000400e8cad0bb6124c0518c7909ea319a00ec023002232d200cc05b0001002e0098023000e0054000800b192a31145ce86c10bd2007c47a80a5029a32741f186d11916042c083950b192e032c2fd833b0f0a31ec62b838f04ba099a005c01300460004005801905e213d4012801d00462e8a00ec00500460054000801f0ea602941f78c9d016e32b4091810b020e162429285db216a245444d85410a7e1cb421e832d04b6011200cc55b004600140cf81970016005400080190bd2007c3a98c9d016e1b44656810b020e176ca8587bd004a00bc12340198ab6067c0cb8bab17361ee41bf81672419002e002802306ea0e3c1ec800b0ea600445cd8bad004a1b6a005c005004600540008cad0bb600642f4801f27c602dc3de8025001500665d58bb701462e6a00bd5d308e2005a009c0050046001c10d8c8c8023193400040058002016c00240098046001c6464005800e00040b780050012004c00c80330a420434082803712b6013c008800f0042538400e402180f6497c013401da4d624148e193d680230044239807b00a60e5405040198002189400080070a42041401a8037082613d41ca922701560b7412f86ad0cce1a72009c001000e17a400991c5123e00ac1d98141072a00dc7c680f3005a01dc00d401389ee00040808107021a024404591c5005602a401683b528410026002816f0012022c08681070202000400a80610152004c22888e900cd004e1c682f12842192c1de83b51ffe071c7ce400982de00141c680010102075c9dc81870066028400a80010a42470c368803100310016004800102de004c04080330a42042c0828001123e05048e29161076a0f441d880150da2516c3e281c9024600842f483750046001c01b8dad007200d492b943f003200a400780b7023607e400e80050f661d240d2816b1a360a5c8aa401d85d60fdc16c801d084900e600085e900f6538403982dc803b16dc0208862802700ec0098009000205bc05d9529007200d400e809a80730004a9480bb002a1b4401e8031007100f605d80150da2116422b80110c6a50640188027807a009c06e80e72261))) (q (ReplayFast.packedGroup 2 0x8c0038050801354a400040038002189400180090002042c64e8005042a002a004c007006e0014001821502ca156c0098009001e00640088005033e00543688131002e0dc406782d301ae505408083b1076a053c55e82dc8033000400280190c4a148407780872261006600085e90ab600140118101020e) (q (ReplayFast.packedGroup 1 0x38bc000c00b00021804004812d1226000431280050046001c0008521001e0254006400f802a1b44018938a8017002c05e80070455002e0008519000a) (ReplayFast.packedGroup 0 0x1000600140118007042a32ba003c003000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39666 : (runProg 6 (evenMask 217) (s39666,get4 s39666 0) p39666).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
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
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1487 := (m.upC 28 1 [29, 12] (by decide))
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1491 := (m.upC 28 1 [30, 12] (by decide))
  have Z1492 := (m.upC 28 1 [30, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
  have Z1498 := (m.upC 28 1 [12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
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
  have Z3617 := (m.bitC 31 3 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3942 := (m.poolC true [38] [16, 32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4165 := (m.poolC true [13, 42] [16] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4229 := (m.poolC true [14, 42] [16] 0 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4237 := (m.poolC true [14, 55] [16] 0 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4249 := (m.poolC true [14, 62] [16] 0 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4325 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4339 := (m.poolC true [21, 38] [32] 0 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4345 := (m.poolC true [21, 42] [16] 0 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4484 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4557 := (m.poolC true [35, 38] [16] 0 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4645 := (m.poolC true [38, 62] [16] 0 0 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6001 := (m.poolC false [3, 43] [12] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6045 := (m.poolC false [5, 17] [12] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6505 := (m.poolC false [27, 43] [12] 0 0 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6565 := (m.poolC false [33, 63] [12] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6573 := (m.poolC false [34, 43] [12] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [43, 57] [12] 1 0 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [43, 58] [12] 1 0 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6673 := (m.poolC false [53, 54] [12] 0 0 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6685 := (m.poolC false [53, 63] [12] 0 0 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h16 h20 h39 h62 h72 h80 h84 h88 h103 h108 h120 h124 h126 h128
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u24 := (R u88 Z1201 88)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have good : Claims4 f s39666 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3422,Z6512,(R u1 Z3 1)⟩,⟨Z741,(R Z4354 u120 120),Z7321,Z741⟩,⟨(R u29 Z1565 29),Z5141,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u109 Z2409 109),(R (R Z5686 u39 39) u103 103),(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨(R u65 Z130 65),Z3651,(R (R Z6650 u108 108) u128 128),(R u65 Z130 65)⟩,⟨Z1042,(R Z4606 u120 120),(R Z7548 u108 108),Z1042⟩,⟨Z1821,Z5251,Z1821,Z1821⟩,⟨(R u49 Z2579 49),Z5801,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u88 (R u72 Z385 72) 88),Z3854,Z6833,(R u88 (R u72 Z385 72) 88)⟩,⟨Z1311,(R Z4933 u120 120),(R (R Z7717 u108 108) u128 128),Z1311⟩,⟨Z1972,Z5466,Z1972,Z1972⟩,⟨Z2843,Z6050,Z2843,Z2843⟩⟩,⟨⟨Z545,(R (R Z4158 u39 39) u103 103),(R Z7015 u128 128),Z545⟩,⟨(R u20 Z1421 20),Z5036,(R Z7818 u108 108),(R u20 Z1421 20)⟩,⟨(R Z2240 u108 108),Z5566,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z6226,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3496,Z6546,(R u65 Z27 65)⟩,⟨(R u16 Z796 16),Z4442,(R Z7391 u128 128),(R u16 Z796 16)⟩,⟨(R u16 Z1612 16),(R Z5161 u120 120),(R u16 Z1612 16),(R u16 Z1612 16)⟩,⟨(R (R (R Z2484 u80 80) u108 108) u128 128),(R (R Z5717 u39 39) u103 103),(R (R (R Z2484 u80 80) u108 108) u128 128),(R (R (R Z2484 u80 80) u108 108) u128 128)⟩⟩,⟨⟨(R u65 Z221 65),Z3716,Z6682,(R u65 Z221 65)⟩,⟨Z1120,(R (R (R Z4636 u39 39) u103 103) u120 120),Z7578,Z1120⟩,⟨Z1837,(R (R Z5277 u39 39) u103 103),Z1837,Z1837⟩,⟨(R u113 Z2617 113),(R (R (R Z5834 u39 39) u103 103) u120 120),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z455,Z3882,Z6852,Z455⟩,⟨Z1348,Z4972,Z7742,Z1348⟩,⟨(R u72 Z2074 72),(R Z5490 u120 120),(R u72 Z2074 72),(R u72 Z2074 72)⟩,⟨(R u113 Z2921 113),Z6088,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u16 Z566 16),Z4199,(R Z7088 u108 108),(R u16 Z566 16)⟩,⟨(R u29 Z1469 29),Z5064,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u45 Z2297 45),Z5602,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R Z3258 u128 128),Z6286,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3564,Z6578,(R u1 Z45 1)⟩,⟨(R u20 Z897 20),Z4519,Z7516,(R u20 Z897 20)⟩,⟨Z1729,Z5209,Z1729,Z1729⟩,⟨(R u113 Z2512 113),(R Z5739 u120 120),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z281,Z3756,Z6748,Z281⟩,⟨Z1148,(R Z4679 u120 120),(R Z7611 u128 128),Z1148⟩,⟨(R Z1868 u108 108),(R Z5299 u120 120),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u62 Z2749 62),Z5966,(R u62 Z2749 62),(R u62 Z2749 62)⟩⟩,⟨⟨Z496,Z4075,Z6874,Z496⟩,⟨Z1380,Z4993,(R Z7767 u128 128),Z1380⟩,⟨Z2159,Z5522,Z2159,Z2159⟩,⟨(R u124 Z2988 124),(R Z6144 u108 108),(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨(R u16 Z583 16),Z4228,Z7204,(R u16 Z583 16)⟩,⟨(R u93 Z1492 93),Z5101,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2321 109),(R (R Z5627 u39 39) u103 103),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3318,(R Z6400 u128 128),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3614,Z6612,(R u1 Z92 1)⟩,⟨(R Z983 u84 84),(R (R Z4557 u39 39) u103 103),(R Z7532 u108 108),(R Z983 u84 84)⟩,⟨Z1765,Z5230,Z1765,Z1765⟩,⟨(R u49 Z2531 49),Z5769,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z317,Z3811,Z6801,Z317⟩,⟨(R u88 (R u72 Z1230 72) 88),Z4912,Z7688,(R u88 (R u72 Z1230 72) 88)⟩,⟨Z1937,(R Z5439 u120 120),Z1937,Z1937⟩,⟨Z2802,Z6006,Z2802,Z2802⟩⟩,⟨⟨Z512,Z4104,(R Z6952 u108 108),Z512⟩,⟨Z1402,Z5014,Z7791,Z1402⟩,⟨Z2198,(R (R Z5543 u39 39) u103 103),Z2198,Z2198⟩,⟨(R u124 Z3032 124),Z6192,(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z4319,Z7285,(R u45 (R u29 Z637 29) 45)⟩,⟨(R u29 Z1508 29),Z5121,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u45 Z2338 45),Z5663,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3355,Z6436,Z3355,Z3355⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3452,Z6520,(R u1 Z9 1)⟩,⟨(R Z773 u80 80),Z4367,Z7348,(R Z773 u80 80)⟩,⟨(R u29 Z1569 29),Z5147,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u109 Z2421 109),Z5693,(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨(R Z163 u8 8),Z3672,Z6658,(R Z163 u8 8)⟩,⟨(R u93 Z1076 93),Z4620,Z7552,(R u93 Z1076 93)⟩,⟨Z1825,Z5258,Z1825,Z1825⟩,⟨(R u49 Z2589 49),(R Z5807 u120 120),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u72 Z392 72),Z3861,Z6839,(R u72 Z392 72)⟩,⟨Z1322,Z4956,Z7724,Z1322⟩,⟨Z1976,Z5472,Z1976,Z1976⟩,⟨Z2851,Z6062,Z2851,Z2851⟩⟩,⟨⟨Z550,Z4165,Z7027,Z550⟩,⟨(R u20 Z1430 20),Z5042,(R Z7825 u108 108),(R u20 Z1430 20)⟩,⟨Z2246,(R Z5573 u120 120),Z2246,Z2246⟩,⟨(R u62 (R Z3179 u61 61) 62),Z6242,(R u62 (R Z3179 u61 61) 62),(R u62 (R Z3179 u61 61) 62)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3505,Z6554,(R u65 Z31 65)⟩,⟨(R u16 (R Z803 u8 8) 16),(R Z4455 u120 120),Z7492,(R u16 (R Z803 u8 8) 16)⟩,⟨(R u88 Z1643 88),(R (R Z5167 u39 39) u103 103),(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨(R u49 Z2490 49),(R Z5721 u120 120),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3722,Z6690,(R u65 Z233 65)⟩,⟨(R u88 Z1125 88),(R (R Z4648 u39 39) u103 103),Z7583,(R u88 Z1125 88)⟩,⟨Z1847,(R Z5281 u120 120),Z1847,Z1847⟩,⟨(R u124 Z2662 124),(R Z5843 u120 120),(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨Z475,Z3886,Z6857,Z475⟩,⟨Z1353,Z4978,(R Z7748 u108 108),Z1353⟩,⟨(R u109 Z2115 109),(R Z5499 u120 120),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u113 Z2934 113),(R Z6100 u128 128),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u16 Z570 16),Z4207,Z7092,(R u16 Z570 16)⟩,⟨(R u29 Z1474 29),Z5068,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2303 45),Z5608,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3263,Z6358,Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3574,Z6586,(R u65 Z65 65)⟩,⟨(R Z930 u84 84),(R (R Z4524 u39 39) u103 103),Z7520,(R Z930 u84 84)⟩,⟨Z1735,(R (R Z5214 u39 39) u103 103),Z1735,Z1735⟩,⟨(R u113 Z2516 113),(R Z5749 u120 120),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u72 Z285 72),Z3762,(R Z6757 u108 108),(R u72 Z285 72)⟩,⟨(R Z1171 u24 24),Z4706,(R Z7615 u108 108),(R Z1171 u24 24)⟩,⟨(R u45 Z1880 45),(R Z5309 u120 120),(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨Z2757,Z5980,Z2757,Z2757⟩⟩,⟨⟨Z500,Z4083,Z6878,Z500⟩,⟨Z1384,Z4997,Z7773,Z1384⟩,⟨Z2179,Z5526,Z2179,Z2179⟩,⟨Z3018,Z6154,Z3018,Z3018⟩⟩,⟨⟨Z594,Z4232,(R Z7208 u108 108),Z594⟩,⟨(R u93 Z1496 93),Z5106,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2325 109),Z5637,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3324,Z6412,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3620,(R Z6626 u128 128),(R u1 Z102 1)⟩,⟨Z988,Z4563,Z7536,Z988⟩,⟨Z1789,Z5236,Z1789,Z1789⟩,⟨(R u113 Z2551 113),Z5778,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R (R Z325 u8 8) u39 39),Z3821,Z6809,(R (R Z325 u8 8) u39 39)⟩,⟨Z1254,(R Z4917 u120 120),Z7694,Z1254⟩,⟨Z1946,(R (R Z5446 u39 39) u103 103),Z1946,Z1946⟩,⟨(R Z2810 u39 39),Z6014,(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨Z524,Z4122,Z6957,Z524⟩,⟨Z1407,Z5020,(R Z7798 u108 108),Z1407⟩,⟨Z2211,Z5550,Z2211,Z2211⟩,⟨Z3044,Z6200,Z3044,Z3044⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4327,Z7307,(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1528 93),Z5127,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2359 109),Z5667,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3375,(R Z6446 u128 128),Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3458,(R Z6530 u128 128),(R u65 Z19 65)⟩,⟨(R u16 Z780 16),Z4403,Z7358,(R u16 Z780 16)⟩,⟨(R u93 Z1583 93),Z5151,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u16 Z2445 16),Z5701,(R u16 Z2445 16),(R u16 Z2445 16)⟩⟩,⟨⟨(R u72 Z178 72),Z3689,Z6666,(R u72 Z178 72)⟩,⟨Z1091,(R (R Z4626 u39 39) u103 103),(R Z7556 u128 128),Z1091⟩,⟨Z1829,Z5262,Z1829,Z1829⟩,⟨(R u113 Z2603 113),(R (R Z5818 u39 39) u103 103),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z406,Z3874,Z6843,Z406⟩,⟨Z1329,Z4960,(R Z7731 u128 128),Z1329⟩,⟨Z2044,Z5476,Z2044,Z2044⟩,⟨Z2861,Z6070,Z2861,Z2861⟩⟩,⟨⟨Z557,(R Z4174 u120 120),Z7039,Z557⟩,⟨Z1445,Z5050,Z7833,Z1445⟩,⟨Z2253,(R Z5583 u120 120),Z2253,Z2253⟩,⟨(R u62 (R Z3183 u61 61) 62),Z6258,(R u62 (R Z3183 u61 61) 62),(R u62 (R Z3183 u61 61) 62)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3530,Z6562,(R u1 Z36 1)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4479,Z7496,(R u49 (R u1 Z850 1) 49)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5174 u120 120),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2502 49),(R (R Z5727 u39 39) u103 103),(R u49 Z2502 49),(R u49 Z2502 49)⟩⟩,⟨⟨Z267,Z3729,(R Z6700 u128 128),Z267⟩,⟨(R u88 Z1134 88),Z4655,Z7593,(R u88 Z1134 88)⟩,⟨Z1854,(R (R Z5287 u39 39) u103 103),Z1854,Z1854⟩,⟨(R u49 Z2682 49),Z5856,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z483,Z4052,(R Z6864 u108 108),Z483⟩,⟨Z1357,Z4982,(R (R Z7753 u108 108) u128 128),Z1357⟩,⟨Z2136,Z5511,Z2136,Z2136⟩,⟨(R u62 Z2953 62),Z6118,(R u62 Z2953 62),(R u62 Z2953 62)⟩⟩,⟨⟨Z574,Z4215,(R Z7130 u108 108),Z574⟩,⟨(R u93 Z1484 93),Z5091,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2313 109),Z5616,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3272,Z6370,Z3272,Z3272⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3579,Z6596,(R u65 Z69 65)⟩,⟨Z934,Z4535,(R Z7524 u108 108),Z934⟩,⟨Z1751,(R Z5218 u120 120),Z1751,Z1751⟩,⟨(R u113 Z2521 113),(R Z5757 u120 120),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u72 Z289 72),Z3767,(R Z6772 u108 108),(R u72 Z289 72)⟩,⟨(R u88 Z1179 88),(R Z4720 u120 120),Z7620,(R u88 Z1179 88)⟩,⟨(R Z1920 u103 103),(R (R Z5423 u39 39) u103 103),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R (R Z2784 u120 120) u126 126),Z5992,(R (R Z2784 u120 120) u126 126),(R (R Z2784 u120 120) u126 126)⟩⟩,⟨⟨Z504,(R (R Z4091 u39 39) u103 103),Z6918,Z504⟩,⟨Z1390,(R (R Z5004 u39 39) u103 103),(R (R Z7781 u108 108) u128 128),Z1390⟩,⟨(R Z2184 u108 108),Z5532,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R Z3023 u60 60),Z6162,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨(R (R Z613 u80 80) u108 108),(R Z4237 u120 120),Z7213,(R (R Z613 u80 80) u108 108)⟩,⟨Z1500,Z5110,Z1500,Z1500⟩,⟨(R u45 Z2330 45),(R Z5649 u120 120),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3328,Z6420,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3637,(R Z6634 u108 108),(R u65 Z116 65)⟩,⟨(R u20 Z997 20),Z4587,Z7540,(R u20 Z997 20)⟩,⟨(R Z1812 u103 103),Z5240,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u113 Z2555 113),(R (R Z5789 u39 39) u103 103),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u72 Z331 72),Z3827,Z6813,(R u72 Z331 72)⟩,⟨(R u93 Z1281 93),Z4924,Z7700,(R u93 Z1281 93)⟩,⟨Z1950,(R (R Z5456 u39 39) u103 103),Z1950,Z1950⟩,⟨(R (R Z2834 u103 103) u120 120),Z6022,(R (R Z2834 u103 103) u120 120),(R (R Z2834 u103 103) u120 120)⟩⟩,⟨⟨Z536,Z4132,Z6989,Z536⟩,⟨Z1411,Z5024,Z7803,Z1411⟩,⟨Z2229,Z5554,Z2229,Z2229⟩,⟨(R u124 Z3087 124),(R Z6208 u108 108),(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨Z714,(R (R Z4338 u39 39) u103 103),Z7312,Z714⟩,⟨(R u93 Z1534 93),Z5131,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R Z2381 u126 126),Z5674,(R Z2381 u126 126),(R Z2381 u126 126)⟩,⟨Z3384,Z6498,Z3384,Z3384⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3471,Z6540,(R u65 Z23 65)⟩,⟨(R u16 Z787 16),Z4434,(R Z7378 u108 108),(R u16 Z787 16)⟩,⟨(R u93 Z1593 93),(R (R Z5157 u39 39) u103 103),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u16 Z2455 16),Z5711,(R u16 Z2455 16),(R u16 Z2455 16)⟩⟩,⟨⟨(R Z191 u84 84),Z3708,Z6674,(R Z191 u84 84)⟩,⟨(R Z1116 u24 24),(R (R Z4631 u39 39) u103 103),(R Z7560 u128 128),(R Z1116 u24 24)⟩,⟨Z1833,Z5268,Z1833,Z1833⟩,⟨(R u113 Z2613 113),(R (R (R Z5824 u39 39) u103 103) u120 120),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u65 Z440 65),Z3878,Z6848,(R u65 Z440 65)⟩,⟨Z1341,Z4968,Z7736,Z1341⟩,⟨(R (R Z2055 u8 8) u39 39),(R (R Z5483 u39 39) u103 103),(R (R Z2055 u8 8) u39 39),(R (R Z2055 u8 8) u39 39)⟩,⟨(R Z2865 u24 24),Z6078,(R Z2865 u24 24),(R Z2865 u24 24)⟩⟩,⟨⟨Z562,Z4194,Z7084,Z562⟩,⟨(R u124 Z1452 124),Z5060,(R Z7845 u128 128),(R u124 Z1452 124)⟩,⟨(R Z2263 u60 60),(R Z5594 u120 120),(R Z2263 u60 60),(R Z2263 u60 60)⟩,⟨(R Z3234 u61 61),Z6274,(R Z3234 u61 61),(R Z3234 u61 61)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3538,Z6572,(R u1 Z40 1)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4495,Z7512,(R u113 (R u65 Z876 65) 113)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5182,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2508 113),Z5733,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R Z273 u8 8),Z3735,(R Z6712 u128 128),(R Z273 u8 8)⟩,⟨Z1138,Z4671,Z7602,Z1138⟩,⟨Z1863,Z5293,Z1863,Z1863⟩,⟨(R u113 Z2720 113),Z5956,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z489,Z4062,Z6869,Z489⟩,⟨Z1368,Z4986,Z7761,Z1368⟩,⟨Z2152,Z5516,Z2152,Z2152⟩,⟨(R u124 Z2975 124),Z6134,(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨(R u16 Z578 16),(R (R Z4223 u39 39) u103 103),(R Z7169 u128 128),(R u16 Z578 16)⟩,⟨(R u93 Z1488 93),Z5095,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2317 109),(R Z5621 u120 120),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u62 Z3279 62),Z6382,(R u62 Z3279 62),(R u62 Z3279 62)⟩⟩⟩,⟨⟨⟨Z88,Z3594,(R Z6604 u108 108),Z88⟩,⟨(R u20 Z945 20),Z4550,Z7528,(R u20 Z945 20)⟩,⟨Z1760,Z5226,Z1760,Z1760⟩,⟨(R u49 Z2525 49),(R (R Z5763 u39 39) u103 103),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z293,Z3794,Z6795,Z293⟩,⟨Z1190,Z4908,Z7625,Z1190⟩,⟨Z1930,Z5432,Z1930,Z1930⟩,⟨Z2791,Z6000,Z2791,Z2791⟩⟩,⟨⟨Z508,Z4098,Z6948,Z508⟩,⟨Z1394,(R Z5008 u120 120),Z7787,Z1394⟩,⟨(R Z2188 u108 108),Z5537,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u124 Z3028 124),Z6178,(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨(R (R Z617 u80 80) u108 108),Z4249,(R Z7241 u108 108),(R (R Z617 u80 80) u108 108)⟩,⟨(R u62 (R u29 Z1504 29) 62),Z5117,(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨(R u45 Z2334 45),Z5656,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3337,Z6428,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3644,(R Z6642 u108 108),(R u65 Z126 65)⟩,⟨(R u20 Z1004 20),Z4595,Z7544,(R u20 Z1004 20)⟩,⟨(R Z1817 u103 103),Z5246,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2575,(R (R Z5795 u39 39) u103 103),Z2575,Z2575⟩⟩,⟨⟨Z343,Z3847,Z6829,Z343⟩,⟨(R u93 Z1293 93),(R (R Z4929 u39 39) u103 103),Z7709,(R u93 Z1293 93)⟩,⟨Z1963,(R Z5460 u120 120),Z1963,Z1963⟩,⟨(R (R Z2838 u103 103) u120 120),Z6034,(R (R Z2838 u103 103) u120 120),(R (R Z2838 u103 103) u120 120)⟩⟩,⟨⟨Z541,Z4147,(R Z7000 u128 128),Z541⟩,⟨(R u20 Z1415 20),(R (R Z5030 u39 39) u103 103),Z7810,(R u20 Z1415 20)⟩,⟨(R Z2236 u108 108),(R (R Z5560 u39 39) u103 103),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R (R u124 (R Z3101 u108 108) 124) u128 128),Z6216,(R (R u124 (R Z3101 u108 108) 124) u128 128),(R (R u124 (R Z3101 u108 108) 124) u128 128)⟩⟩,⟨⟨(R Z721 u80 80),Z4346,Z7316,(R Z721 u80 80)⟩,⟨(R u29 Z1555 29),Z5137,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u45 Z2386 45),(R (R Z5680 u39 39) u103 103),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3403,(R Z6505 u108 108),Z3403,Z3403⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3427,Z6514,(R u1 Z4 1)⟩,⟨Z750,(R Z4355 u120 120),Z7327,Z750⟩,⟨(R u29 Z1566 29),Z5142,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u109 Z2411 109),Z5687,(R u109 Z2411 109),(R u109 Z2411 109)⟩⟩,⟨⟨Z139,Z3652,(R (R Z6652 u108 108) u128 128),Z139⟩,⟨(R u29 Z1044 29),(R Z4607 u120 120),(R Z7549 u108 108),(R u29 Z1044 29)⟩,⟨Z1822,Z5253,Z1822,Z1822⟩,⟨(R u49 Z2586 49),Z5802,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R u72 Z386 72),Z3855,Z6834,(R u72 Z386 72)⟩,⟨Z1315,Z4936,Z7718,Z1315⟩,⟨Z1973,Z5467,Z1973,Z1973⟩,⟨Z2845,Z6052,Z2845,Z2845⟩⟩,⟨⟨Z546,(R (R Z4159 u39 39) u103 103),(R Z7017 u108 108),Z546⟩,⟨(R u20 Z1424 20),Z5037,(R Z7819 u108 108),(R u20 Z1424 20)⟩,⟨Z2241,Z5567,Z2241,Z2241⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6228,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3498,Z6548,(R u65 Z28 65)⟩,⟨(R u16 (R Z798 u8 8) 16),Z4447,(R Z7394 u128 128),(R u16 (R Z798 u8 8) 16)⟩,⟨(R u16 Z1625 16),Z5164,(R u16 Z1625 16),(R u16 Z1625 16)⟩,⟨(R (R Z2485 u80 80) u128 128),Z5718,(R (R Z2485 u80 80) u128 128),(R (R Z2485 u80 80) u128 128)⟩⟩,⟨⟨(R u65 Z226 65),Z3718,Z6684,(R u65 Z226 65)⟩,⟨(R Z1121 u24 24),(R (R Z4645 u39 39) u103 103),Z7580,(R Z1121 u24 24)⟩,⟨Z1838,Z5278,Z1838,Z1838⟩,⟨Z2628,Z5838,Z2628,Z2628⟩⟩,⟨⟨Z459,Z3883,Z6853,Z459⟩,⟨Z1349,Z4973,Z7743,Z1349⟩,⟨(R (R Z2077 u103 103) u120 120),Z5494,(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,⟨(R u113 Z2927 113),Z6090,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z567,Z4202,Z7089,Z567⟩,⟨(R u29 Z1470 29),(R (R Z5065 u39 39) u103 103),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 Z2299 45),Z5603,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R Z3259 u128 128),(R Z6290 u128 128),(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3566,Z6580,(R u65 Z62 65)⟩,⟨Z908,Z4520,Z7517,Z908⟩,⟨Z1730,Z5210,Z1730,Z1730⟩,⟨(R u113 Z2513 113),Z5742,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z282,Z3758,Z6750,Z282⟩,⟨Z1167,Z4691,(R Z7612 u108 108),Z1167⟩,⟨(R Z1869 u108 108),Z5302,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨Z2750,Z5968,Z2750,Z2750⟩⟩,⟨⟨Z497,Z4078,Z6875,Z497⟩,⟨Z1381,(R (R Z4994 u39 39) u103 103),(R Z7769 u108 108),Z1381⟩,⟨Z2161,Z5523,Z2161,Z2161⟩,⟨(R Z2997 u126 126),Z6146,(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨(R u16 Z584 16),Z4229,Z7205,(R u16 Z584 16)⟩,⟨(R u93 Z1493 93),Z5102,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2322 109),(R (R (R Z5628 u39 39) u103 103) u120 120),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3319,Z6406,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3615,Z6616,(R u1 Z99 1)⟩,⟨(R Z984 u84 84),(R (R Z4558 u39 39) u103 103),Z7533,(R Z984 u84 84)⟩,⟨(R Z1786 u39 39),(R Z5231 u120 120),(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u49 Z2532 49),(R Z5770 u120 120),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R Z321 u8 8),Z3813,Z6803,(R Z321 u8 8)⟩,⟨(R u88 (R u72 Z1235 72) 88),(R (R Z4913 u39 39) u103 103),(R Z7690 u108 108),(R u88 (R u72 Z1235 72) 88)⟩,⟨Z1940,Z5443,Z1940,Z1940⟩,⟨Z2805,Z6008,Z2805,Z2805⟩⟩,⟨⟨Z518,(R Z4106 u120 120),Z6953,Z518⟩,⟨Z1403,Z5015,(R Z7793 u128 128),Z1403⟩,⟨Z2199,Z5545,Z2199,Z2199⟩,⟨(R u124 Z3033 124),Z6194,(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4322,(R Z7286 u128 128),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u62 (R u29 Z1509 29) 62),Z5122,(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨(R u62 (R u45 Z2339 45) 62),(R (R Z5664 u39 39) u103 103),(R u62 (R u45 Z2339 45) 62),(R u62 (R u45 Z2339 45) 62)⟩,⟨Z3359,Z6438,Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3454,Z6524,(R u1 Z11 1)⟩,⟨(R Z774 u80 80),Z4379,Z7349,(R Z774 u80 80)⟩,⟨(R u93 Z1580 93),Z5148,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u109 Z2424 109),(R Z5694 u120 120),(R u109 Z2424 109),(R u109 Z2424 109)⟩⟩,⟨⟨(R u72 Z172 72),Z3674,Z6660,(R u72 Z172 72)⟩,⟨(R u93 Z1077 93),(R (R Z4622 u39 39) u103 103),Z7553,(R u93 Z1077 93)⟩,⟨Z1826,Z5259,Z1826,Z1826⟩,⟨(R u49 Z2590 49),Z5810,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u88 (R u72 Z395 72) 88),Z3866,Z6840,(R u88 (R u72 Z395 72) 88)⟩,⟨Z1323,Z4957,Z7725,Z1323⟩,⟨Z2030,(R (R Z5473 u39 39) u103 103),Z2030,Z2030⟩,⟨Z2852,Z6064,Z2852,Z2852⟩⟩,⟨⟨Z551,Z4167,Z7029,Z551⟩,⟨Z1440,(R Z5043 u120 120),(R (R Z7826 u108 108) u128 128),Z1440⟩,⟨Z2247,Z5576,Z2247,Z2247⟩,⟨(R u62 (R Z3180 u61 61) 62),Z6250,(R u62 (R Z3180 u61 61) 62),(R u62 (R Z3180 u61 61) 62)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3512,Z6556,(R u65 Z32 65)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4467,Z7493,(R u49 (R u1 Z840 1) 49)⟩,⟨(R (R Z1655 u80 80) u128 128),(R (R (R Z5168 u39 39) u103 103) u120 120),(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨(R u49 Z2491 49),Z5724,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z244,Z3724,Z6692,Z244⟩,⟨Z1128,Z4649,(R Z7587 u128 128),Z1128⟩,⟨Z1848,Z5284,Z1848,Z1848⟩,⟨(R u124 Z2668 124),Z5846,(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨Z478,(R (R Z3942 u39 39) u103 103),Z6859,Z478⟩,⟨Z1354,Z4979,(R Z7749 u108 108),Z1354⟩,⟨(R u109 Z2116 109),Z5502,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2942,Z6102,Z2942,Z2942⟩⟩,⟨⟨(R u16 Z571 16),Z4210,Z7093,(R u16 Z571 16)⟩,⟨(R u29 Z1475 29),(R Z5069 u120 120),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u45 Z2305 45),(R (R Z5609 u39 39) u103 103),(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨(R u62 Z3266 62),Z6362,(R u62 Z3266 62),(R u62 Z3266 62)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3575,Z6588,(R u65 Z66 65)⟩,⟨(R Z931 u84 84),Z4527,(R Z7521 u128 128),(R Z931 u84 84)⟩,⟨Z1736,Z5215,Z1736,Z1736⟩,⟨(R u113 Z2517 113),(R (R Z5753 u39 39) u103 103),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u72 Z286 72),Z3763,Z6758,(R u72 Z286 72)⟩,⟨(R Z1172 u24 24),Z4708,(R (R Z7617 u108 108) u128 128),(R Z1172 u24 24)⟩,⟨(R Z1894 u39 39),Z5419,(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨(R (R Z2781 u120 120) u126 126),Z5986,(R (R Z2781 u120 120) u126 126),(R (R Z2781 u120 120) u126 126)⟩⟩,⟨⟨Z501,Z4086,(R Z6880 u128 128),Z501⟩,⟨Z1385,(R Z4998 u120 120),(R Z7775 u128 128),Z1385⟩,⟨Z2180,Z5527,Z2180,Z2180⟩,⟨Z3019,Z6156,Z3019,Z3019⟩⟩,⟨⟨Z599,Z4234,Z7209,Z599⟩,⟨(R u93 Z1497 93),(R (R Z5107 u39 39) u103 103),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2326 109),(R Z5639 u120 120),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3325,Z6414,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3632,(R Z6628 u128 128),(R u1 Z103 1)⟩,⟨(R u20 Z991 20),Z4565,Z7537,(R u20 Z991 20)⟩,⟨(R Z1791 u39 39),Z5237,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u113 Z2552 113),(R Z5779 u120 120),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R Z326 u39 39),Z3823,Z6810,(R Z326 u39 39)⟩,⟨(R u29 Z1255 29),Z4920,(R Z7696 u128 128),(R u29 Z1255 29)⟩,⟨Z1947,Z5449,Z1947,Z1947⟩,⟨(R Z2813 u39 39),Z6016,(R Z2813 u39 39),(R Z2813 u39 39)⟩⟩,⟨⟨Z531,Z4123,(R Z6958 u128 128),Z531⟩,⟨Z1408,(R (R Z5021 u39 39) u103 103),(R Z7799 u108 108),Z1408⟩,⟨Z2212,(R (R Z5551 u39 39) u103 103),Z2212,Z2212⟩,⟨Z3051,Z6202,Z3051,Z3051⟩⟩,⟨⟨Z671,Z4334,Z7309,Z671⟩,⟨(R u93 Z1529 93),Z5128,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u109 Z2360 109),(R Z5668 u120 120),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3376,(R Z6448 u128 128),Z3376,Z3376⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3460,(R Z6532 u128 128),(R u65 Z20 65)⟩,⟨(R u16 Z781 16),Z4418,(R Z7361 u128 128),(R u16 Z781 16)⟩,⟨(R u93 Z1590 93),Z5152,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨Z2452,(R Z5704 u120 120),Z2452,Z2452⟩⟩,⟨⟨(R u72 Z180 72),Z3691,Z6668,(R u72 Z180 72)⟩,⟨Z1095,(R (R Z4627 u39 39) u103 103),Z7557,Z1095⟩,⟨Z1830,Z5263,Z1830,Z1830⟩,⟨(R u113 Z2604 113),(R (R (R Z5819 u39 39) u103 103) u120 120),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u1 Z408 1),Z3875,Z6844,(R u1 Z408 1)⟩,⟨Z1330,Z4961,Z7733,Z1330⟩,⟨Z2047,Z5480,Z2047,Z2047⟩,⟨(R Z2862 u24 24),Z6072,(R Z2862 u24 24),(R Z2862 u24 24)⟩⟩,⟨⟨Z559,(R Z4175 u120 120),Z7054,Z559⟩,⟨(R u124 Z1446 124),(R Z5053 u120 120),Z7835,(R u124 Z1446 124)⟩,⟨Z2255,Z5588,Z2255,Z2255⟩,⟨Z3211,Z6264,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3531,Z6564,(R u1 Z37 1)⟩,⟨(R u113 (R u65 Z866 65) 113),(R (R Z4483 u39 39) u103 103),Z7498,(R u113 (R u65 Z866 65) 113)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5177,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2505 49),(R (R (R Z5728 u39 39) u103 103) u120 120),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R Z268 u8 8),Z3730,Z6704,(R Z268 u8 8)⟩,⟨(R u88 Z1135 88),(R Z4658 u120 120),Z7594,(R u88 Z1135 88)⟩,⟨Z1856,(R (R (R Z5288 u39 39) u103 103) u120 120),Z1856,Z1856⟩,⟨(R u113 Z2708 113),(R Z5859 u120 120),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z485,Z4054,(R Z6865 u108 108),Z485⟩,⟨Z1358,(R (R Z4983 u39 39) u103 103),Z7754,Z1358⟩,⟨Z2138,Z5512,Z2138,Z2138⟩,⟨(R u62 Z2963 62),Z6126,(R u62 Z2963 62),(R u62 Z2963 62)⟩⟩,⟨⟨Z575,Z4219,(R Z7136 u128 128),Z575⟩,⟨(R u93 Z1485 93),Z5092,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2314 109),(R (R Z5617 u39 39) u103 103),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3273,Z6372,Z3273,Z3273⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3589,(R Z6598 u128 128),(R u65 Z70 65)⟩,⟨Z936,Z4536,Z7525,Z936⟩,⟨Z1753,Z5221,Z1753,Z1753⟩,⟨Z2522,Z5760,Z2522,Z2522⟩⟩,⟨⟨Z290,Z3769,Z6774,Z290⟩,⟨(R u88 Z1180 88),Z4904,(R Z7622 u128 128),(R u88 Z1180 88)⟩,⟨Z1924,Z5425,Z1924,Z1924⟩,⟨(R (R Z2786 u120 120) u126 126),Z5994,(R (R Z2786 u120 120) u126 126),(R (R Z2786 u120 120) u126 126)⟩⟩,⟨⟨Z505,(R (R Z4092 u39 39) u103 103),Z6921,Z505⟩,⟨Z1391,Z5005,Z7782,Z1391⟩,⟨(R Z2185 u108 108),Z5533,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R Z3024 u60 60),(R Z6166 u128 128),(R Z3024 u60 60),(R Z3024 u60 60)⟩⟩,⟨⟨(R (R Z614 u80 80) u108 108),(R Z4238 u120 120),(R Z7214 u128 128),(R (R Z614 u80 80) u108 108)⟩,⟨(R u29 Z1501 29),(R Z5111 u120 120),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2331 45),Z5653,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3331,(R Z6422 u108 108),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3639,(R Z6636 u108 108),(R u65 Z117 65)⟩,⟨(R u20 Z998 20),(R (R Z4590 u39 39) u103 103),Z7541,(R u20 Z998 20)⟩,⟨(R Z1813 u103 103),Z5241,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u113 Z2556 113),(R (R Z5790 u39 39) u103 103),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u72 Z332 72),Z3829,Z6814,(R u72 Z332 72)⟩,⟨(R u93 Z1286 93),Z4926,Z7702,(R u93 Z1286 93)⟩,⟨Z1956,Z5457,Z1956,Z1956⟩,⟨(R Z2835 u120 120),Z6024,(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨Z537,Z4139,(R Z6991 u128 128),Z537⟩,⟨Z1412,(R Z5025 u120 120),(R Z7807 u128 128),Z1412⟩,⟨Z2232,(R Z5555 u120 120),Z2232,Z2232⟩,⟨(R u124 Z3093 124),Z6210,(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨(R Z718 u80 80),(R (R Z4339 u39 39) u103 103),(R Z7313 u108 108),(R Z718 u80 80)⟩,⟨(R Z1552 u126 126),Z5132,(R Z1552 u126 126),(R Z1552 u126 126)⟩,⟨Z2382,Z5675,Z2382,Z2382⟩,⟨Z3385,Z6500,Z3385,Z3385⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3472,(R Z6541 u108 108),(R u65 Z24 65)⟩,⟨(R u16 Z789 16),Z4435,Z7383,(R u16 Z789 16)⟩,⟨(R u93 Z1594 93),Z5158,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨Z2456,Z5712,Z2456,Z2456⟩⟩,⟨⟨Z194,Z3710,Z6676,Z194⟩,⟨(R Z1117 u24 24),(R (R Z4632 u39 39) u103 103),Z7562,(R Z1117 u24 24)⟩,⟨Z1834,(R (R Z5269 u39 39) u103 103),Z1834,Z1834⟩,⟨(R u113 Z2614 113),(R (R Z5827 u39 39) u103 103),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u65 Z441 65),Z3879,(R Z6849 u108 108),(R u65 Z441 65)⟩,⟨Z1343,Z4969,Z7737,Z1343⟩,⟨(R Z2056 u8 8),(R (R (R Z5484 u39 39) u103 103) u120 120),(R Z2056 u8 8),(R Z2056 u8 8)⟩,⟨(R Z2866 u24 24),Z6080,(R Z2866 u24 24),(R Z2866 u24 24)⟩⟩,⟨⟨Z563,Z4195,Z7085,Z563⟩,⟨(R u124 Z1455 124),Z5061,Z7846,(R u124 Z1455 124)⟩,⟨(R Z2266 u60 60),Z5599,(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨(R Z3235 u61 61),Z6276,(R Z3235 u61 61),(R Z3235 u61 61)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3539,(R Z6573 u108 108),(R u1 Z41 1)⟩,⟨Z883,(R Z4498 u120 120),Z7513,Z883⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5183 u120 120),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2509 113),(R Z5734 u120 120),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u72 Z275 72),Z3737,Z6726,(R u72 Z275 72)⟩,⟨Z1139,Z4672,(R Z7604 u128 128),Z1139⟩,⟨(R Z1865 u108 108),(R Z5294 u120 120),(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨Z2734,Z5958,Z2734,Z2734⟩⟩,⟨⟨Z491,Z4063,Z6870,Z491⟩,⟨Z1369,(R Z4987 u120 120),(R Z7762 u128 128),Z1369⟩,⟨Z2156,(R Z5517 u120 120),Z2156,Z2156⟩,⟨(R u124 Z2976 124),Z6138,(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨Z580,(R (R Z4224 u39 39) u103 103),Z7174,Z580⟩,⟨(R u93 Z1489 93),Z5096,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2318 109),Z5624,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R u62 Z3280 62),Z6386,(R u62 Z3280 62),(R u62 Z3280 62)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3595,Z6606,(R u1 Z89 1)⟩,⟨Z962,Z4551,Z7529,Z962⟩,⟨Z1761,(R (R Z5227 u39 39) u103 103),Z1761,Z1761⟩,⟨(R u49 Z2527 49),(R (R (R Z5764 u39 39) u103 103) u120 120),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z298,Z3795,Z6798,Z298⟩,⟨Z1193,Z4909,(R Z7626 u128 128),Z1193⟩,⟨Z1931,Z5433,Z1931,Z1931⟩,⟨Z2792,(R Z6001 u108 108),Z2792,Z2792⟩⟩,⟨⟨Z509,Z4099,Z6949,Z509⟩,⟨Z1395,Z5011,Z7788,Z1395⟩,⟨Z2189,(R Z5538 u120 120),Z2189,Z2189⟩,⟨(R u124 Z3029 124),Z6182,(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨Z618,Z4250,Z7244,Z618⟩,⟨(R u29 Z1505 29),Z5118,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u62 (R u45 Z2335 45) 62),Z5658,(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩,⟨Z3339,Z6430,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3645,(R Z6644 u108 108),(R u65 Z127 65)⟩,⟨(R u20 Z1005 20),Z4596,(R Z7545 u128 128),(R u20 Z1005 20)⟩,⟨Z1818,Z5247,Z1818,Z1818⟩,⟨(R u49 Z2576 49),Z5796,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R Z352 u103 103),Z3848,Z6830,(R Z352 u103 103)⟩,⟨Z1304,Z4930,(R Z7711 u128 128),Z1304⟩,⟨Z1967,Z5463,Z1967,Z1967⟩,⟨(R Z2839 u103 103),Z6038,(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨Z542,Z4148,(R Z7009 u108 108),Z542⟩,⟨Z1416,(R (R Z5031 u39 39) u103 103),(R Z7811 u128 128),Z1416⟩,⟨(R Z2237 u108 108),(R (R Z5561 u39 39) u103 103),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u124 (R Z3102 u108 108) 124),Z6218,(R u124 (R Z3102 u108 108) 124),(R u124 (R Z3102 u108 108) 124)⟩⟩,⟨⟨Z722,Z4347,Z7317,Z722⟩,⟨(R u29 Z1556 29),Z5138,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u45 Z2394 45),(R (R Z5681 u39 39) u103 103),(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3412,(R Z6506 u108 108),Z3412,Z3412⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3430,Z6516,(R u1 Z5 1)⟩,⟨(R Z771 u80 80),(R Z4356 u120 120),Z7344,(R Z771 u80 80)⟩,⟨(R u29 Z1567 29),Z5143,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u109 Z2412 109),Z5688,(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨Z141,Z3668,Z6654,Z141⟩,⟨(R u29 Z1050 29),(R Z4608 u120 120),(R Z7550 u108 108),(R u29 Z1050 29)⟩,⟨Z1823,(R Z5254 u120 120),Z1823,Z1823⟩,⟨(R u49 Z2587 49),(R Z5803 u120 120),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u88 (R u72 Z389 72) 88),Z3856,Z6836,(R u88 (R u72 Z389 72) 88)⟩,⟨Z1316,Z4954,(R Z7722 u128 128),Z1316⟩,⟨Z1974,Z5468,Z1974,Z1974⟩,⟨Z2846,Z6058,Z2846,Z2846⟩⟩,⟨⟨Z547,(R (R Z4160 u39 39) u103 103),(R (R Z7021 u108 108) u128 128),Z547⟩,⟨Z1425,(R Z5038 u120 120),(R Z7823 u108 108),Z1425⟩,⟨Z2243,(R Z5568 u120 120),Z2243,Z2243⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z6232 u128 128),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3501,Z6550,(R u65 Z29 65)⟩,⟨(R u16 (R Z799 u8 8) 16),Z4451,Z7490,(R u16 (R Z799 u8 8) 16)⟩,⟨(R Z1628 u24 24),(R (R Z5165 u39 39) u103 103),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R (R (R Z2486 u80 80) u108 108) u128 128),Z5719,(R (R (R Z2486 u80 80) u108 108) u128 128),(R (R (R Z2486 u80 80) u108 108) u128 128)⟩⟩,⟨⟨(R u65 Z227 65),Z3719,(R Z6685 u128 128),(R u65 Z227 65)⟩,⟨(R u88 Z1122 88),(R (R Z4646 u39 39) u103 103),(R Z7581 u108 108),(R u88 Z1122 88)⟩,⟨Z1840,Z5279,Z1840,Z1840⟩,⟨(R u20 Z2647 20),(R Z5839 u120 120),(R u20 Z2647 20),(R u20 Z2647 20)⟩⟩,⟨⟨Z471,Z3884,(R Z6855 u128 128),Z471⟩,⟨Z1350,Z4974,Z7744,Z1350⟩,⟨(R u45 Z2084 45),(R Z5495 u120 120),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u113 Z2928 113),Z6092,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z568,Z4203,Z7090,Z568⟩,⟨(R u29 Z1471 29),Z5066,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u45 Z2301 45),(R Z5604 u120 120),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R Z3260 u128 128),(R Z6292 u128 128),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3570,Z6582,(R u65 Z63 65)⟩,⟨Z926,(R (R Z4522 u39 39) u103 103),Z7518,Z926⟩,⟨Z1733,Z5211,Z1733,Z1733⟩,⟨(R u113 Z2514 113),(R Z5743 u120 120),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z283,Z3759,Z6751,Z283⟩,⟨(R Z1169 u24 24),(R Z4694 u120 120),(R Z7613 u108 108),(R Z1169 u24 24)⟩,⟨(R Z1870 u108 108),(R Z5303 u120 120),(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R u62 Z2752 62),Z5974,(R u62 Z2752 62),(R u62 Z2752 62)⟩⟩,⟨⟨Z498,Z4079,Z6876,Z498⟩,⟨Z1382,Z4995,Z7770,Z1382⟩,⟨Z2170,(R (R Z5524 u39 39) u103 103),Z2170,Z2170⟩,⟨Z2999,Z6148,Z2999,Z2999⟩⟩,⟨⟨Z585,Z4230,Z7206,Z585⟩,⟨(R u93 Z1494 93),Z5103,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2323 109),(R (R Z5631 u39 39) u103 103),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3320,Z6408,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3617,Z6620,(R u1 Z100 1)⟩,⟨(R Z985 u84 84),(R (R Z4559 u39 39) u103 103),Z7534,(R Z985 u84 84)⟩,⟨(R Z1787 u39 39),Z5234,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u113 Z2549 113),Z5773,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R (R Z322 u8 8) u39 39),Z3814,(R Z6805 u128 128),(R (R Z322 u8 8) u39 39)⟩,⟨(R u88 (R u72 Z1241 72) 88),Z4915,Z7691,(R u88 (R u72 Z1241 72) 88)⟩,⟨Z1943,Z5444,Z1943,Z1943⟩,⟨(R Z2808 u39 39),Z6010,(R Z2808 u39 39),(R Z2808 u39 39)⟩⟩,⟨⟨Z519,Z4118,Z6954,Z519⟩,⟨Z1405,Z5016,(R Z7795 u128 128),Z1405⟩,⟨Z2209,Z5546,Z2209,Z2209⟩,⟨(R u124 Z3034 124),Z6196,(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4325,(R Z7289 u128 128),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u62 (R u29 Z1510 29) 62),(R Z5123 u120 120),(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨(R u109 Z2356 109),Z5665,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3372,Z6440,Z3372,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3455,Z6526,(R u1 Z12 1)⟩,⟨Z776,(R (R Z4390 u39 39) u103 103),(R Z7352 u128 128),Z776⟩,⟨(R u93 Z1581 93),(R (R Z5149 u39 39) u103 103),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨Z2435,Z5697,Z2435,Z2435⟩⟩,⟨⟨(R u72 Z174 72),Z3675,Z6662,(R u72 Z174 72)⟩,⟨(R u93 Z1082 93),(R (R Z4623 u39 39) u103 103),Z7554,(R u93 Z1082 93)⟩,⟨Z1827,(R (R Z5260 u39 39) u103 103),Z1827,Z1827⟩,⟨(R u49 Z2591 49),(R Z5813 u120 120),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u88 (R u72 Z398 72) 88),Z3868,(R Z6841 u108 108),(R u88 (R u72 Z398 72) 88)⟩,⟨Z1327,(R (R Z4958 u39 39) u103 103),(R Z7726 u128 128),Z1327⟩,⟨Z2041,Z5474,Z2041,Z2041⟩,⟨Z2854,Z6066,Z2854,Z2854⟩⟩,⟨⟨Z555,Z4170,(R Z7030 u128 128),Z555⟩,⟨Z1442,Z5046,(R (R Z7829 u108 108) u128 128),Z1442⟩,⟨Z2249,(R Z5577 u120 120),Z2249,Z2249⟩,⟨(R u62 (R Z3181 u61 61) 62),Z6254,(R u62 (R Z3181 u61 61) 62),(R u62 (R Z3181 u61 61) 62)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3527,Z6558,(R u65 Z34 65)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4471,(R Z7494 u108 108),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5171 u39 39) u103 103),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2492 49),(R (R Z5725 u39 39) u103 103),(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨Z247,Z3725,Z6694,Z247⟩,⟨(R u88 Z1132 88),Z4651,(R Z7590 u108 108),(R u88 Z1132 88)⟩,⟨Z1850,(R (R Z5285 u39 39) u103 103),Z1850,Z1850⟩,⟨(R (R Z2677 u84 84) u120 120),(R Z5849 u120 120),(R (R Z2677 u84 84) u120 120),(R (R Z2677 u84 84) u120 120)⟩⟩,⟨⟨Z481,Z4050,(R Z6862 u128 128),Z481⟩,⟨Z1355,Z4980,(R Z7750 u108 108),Z1355⟩,⟨(R u109 Z2122 109),(R Z5505 u120 120),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2946,Z6106,Z2946,Z2946⟩⟩,⟨⟨(R u16 Z572 16),Z4211,(R Z7094 u128 128),(R u16 Z572 16)⟩,⟨(R u29 Z1477 29),Z5072,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2306 45),Z5612,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u62 Z3267 62),Z6366,(R u62 Z3267 62),(R u62 Z3267 62)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3577,Z6592,(R u65 Z67 65)⟩,⟨(R Z932 u84 84),Z4531,Z7522,(R Z932 u84 84)⟩,⟨Z1737,Z5216,Z1737,Z1737⟩,⟨(R u113 Z2518 113),Z5754,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u72 Z287 72),Z3764,Z6761,(R u72 Z287 72)⟩,⟨(R Z1173 u24 24),(R Z4718 u120 120),Z7618,(R Z1173 u24 24)⟩,⟨(R u109 Z1905 109),Z5421,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R (R Z2782 u120 120) u126 126),Z5988,(R (R Z2782 u120 120) u126 126),(R (R Z2782 u120 120) u126 126)⟩⟩,⟨⟨Z502,Z4087,Z6887,Z502⟩,⟨Z1386,Z5002,(R Z7776 u108 108),Z1386⟩,⟨Z2182,(R Z5528 u120 120),Z2182,Z2182⟩,⟨(R Z3020 u60 60),Z6158,(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩,⟨⟨Z605,Z4235,Z7210,Z605⟩,⟨(R u93 Z1498 93),Z5108,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2328 109),(R Z5643 u120 120),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3326,Z6416,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3633,(R Z6630 u108 108),(R u1 Z104 1)⟩,⟨(R u20 Z992 20),Z4566,(R Z7538 u128 128),(R u20 Z992 20)⟩,⟨Z1799,Z5238,Z1799,Z1799⟩,⟨(R u113 Z2553 113),Z5782,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u72 Z328 72),Z3825,(R Z6811 u108 108),(R u72 Z328 72)⟩,⟨(R u29 Z1266 29),Z4922,(R Z7698 u108 108),(R u29 Z1266 29)⟩,⟨Z1948,Z5453,Z1948,Z1948⟩,⟨Z2828,Z6018,Z2828,Z2828⟩⟩,⟨⟨Z533,Z4124,Z6966,Z533⟩,⟨Z1409,Z5022,(R Z7800 u108 108),Z1409⟩,⟨Z2213,Z5552,Z2213,Z2213⟩,⟨(R u124 Z3080 124),Z6204,(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨(R u16 Z682 16),Z4335,Z7310,(R u16 Z682 16)⟩,⟨(R u93 Z1531 93),Z5129,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2362 109),Z5671,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3380,Z6494,Z3380,Z3380⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3469,Z6534,(R u65 Z21 65)⟩,⟨(R u16 Z783 16),Z4423,(R Z7369 u128 128),(R u16 Z783 16)⟩,⟨(R u93 Z1591 93),(R Z5153 u120 120),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u16 Z2453 16),(R (R Z5709 u39 39) u103 103),(R u16 Z2453 16),(R u16 Z2453 16)⟩⟩,⟨⟨Z182,Z3696,(R Z6672 u128 128),Z182⟩,⟨Z1101,(R (R Z4628 u39 39) u103 103),Z7558,Z1101⟩,⟨Z1831,(R Z5264 u120 120),Z1831,Z1831⟩,⟨(R u113 Z2605 113),(R (R Z5822 u39 39) u103 103),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z429,Z3876,Z6845,Z429⟩,⟨Z1333,(R Z4962 u120 120),(R Z7734 u108 108),Z1333⟩,⟨(R (R Z2052 u8 8) u39 39),(R (R Z5481 u39 39) u103 103),(R (R Z2052 u8 8) u39 39),(R (R Z2052 u8 8) u39 39)⟩,⟨(R Z2863 u24 24),(R Z6074 u108 108),(R Z2863 u24 24),(R Z2863 u24 24)⟩⟩,⟨⟨Z560,(R Z4176 u120 120),Z7057,Z560⟩,⟨(R u124 Z1449 124),Z5058,(R Z7836 u128 128),(R u124 Z1449 124)⟩,⟨Z2257,(R (R Z5590 u39 39) u103 103),Z2257,Z2257⟩,⟨Z3216,(R Z6266 u108 108),Z3216,Z3216⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3533,(R Z6565 u128 128),(R u1 Z38 1)⟩,⟨(R u113 (R u65 Z872 65) 113),(R (R Z4484 u39 39) u103 103),Z7499,(R u113 (R u65 Z872 65) 113)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5178,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2506 113),(R (R Z5731 u39 39) u103 103),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R Z269 u8 8),Z3732,(R Z6706 u128 128),(R Z269 u8 8)⟩,⟨(R u88 Z1136 88),(R Z4659 u120 120),(R Z7596 u128 128),(R u88 Z1136 88)⟩,⟨Z1857,(R (R Z5291 u39 39) u103 103),Z1857,Z1857⟩,⟨(R u113 Z2713 113),(R Z5865 u120 120),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z486,Z4055,(R Z6866 u108 108),Z486⟩,⟨Z1359,Z4984,Z7755,Z1359⟩,⟨Z2150,(R (R Z5513 u39 39) u103 103),Z2150,Z2150⟩,⟨(R u62 Z2965 62),Z6130,(R u62 Z2965 62),(R u62 Z2965 62)⟩⟩,⟨⟨(R u16 Z576 16),Z4220,Z7165,(R u16 Z576 16)⟩,⟨(R u93 Z1486 93),Z5093,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2315 109),Z5618,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3274,(R Z6374 u108 108),Z3274,Z3274⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3591,(R Z6600 u128 128),(R u65 Z71 65)⟩,⟨(R u20 Z941 20),(R Z4538 u120 120),Z7526,(R u20 Z941 20)⟩,⟨Z1756,Z5223,Z1756,Z1756⟩,⟨(R u49 Z2523 49),(R (R Z5761 u39 39) u103 103),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z291,Z3773,Z6775,Z291⟩,⟨(R u88 Z1181 88),Z4906,Z7623,(R u88 Z1181 88)⟩,⟨Z1925,(R Z5427 u120 120),Z1925,Z1925⟩,⟨Z2787,Z5996,Z2787,Z2787⟩⟩,⟨⟨Z506,Z4094,Z6930,Z506⟩,⟨Z1392,Z5006,Z7783,Z1392⟩,⟨(R Z2186 u108 108),(R (R Z5534 u39 39) u103 103),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3025,(R Z6168 u128 128),Z3025,Z3025⟩⟩,⟨⟨(R Z615 u108 108),(R Z4239 u120 120),Z7216,(R Z615 u108 108)⟩,⟨(R u29 Z1502 29),Z5114,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u62 (R u45 Z2332 45) 62),Z5654,(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩,⟨Z3333,(R Z6424 u108 108),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3641,(R Z6638 u108 108),(R u65 Z118 65)⟩,⟨(R u20 Z999 20),(R (R Z4591 u39 39) u103 103),Z7542,(R u20 Z999 20)⟩,⟨(R Z1814 u103 103),Z5242,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2557 113),(R (R Z5791 u39 39) u103 103),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u72 Z334 72),Z3830,Z6815,(R u72 Z334 72)⟩,⟨(R u93 Z1287 93),Z4927,(R Z7704 u128 128),(R u93 Z1287 93)⟩,⟨Z1957,Z5458,Z1957,Z1957⟩,⟨(R (R Z2836 u103 103) u120 120),(R Z6026 u128 128),(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨Z538,Z4143,(R Z6994 u108 108),Z538⟩,⟨Z1413,Z5028,Z7808,Z1413⟩,⟨Z2233,Z5558,Z2233,Z2233⟩,⟨(R (R u124 (R Z3099 u108 108) 124) u128 128),Z6212,(R (R u124 (R Z3099 u108 108) 124) u128 128),(R (R u124 (R Z3099 u108 108) 124) u128 128)⟩⟩,⟨⟨(R Z719 u80 80),Z4343,Z7314,(R Z719 u80 80)⟩,⟨Z1553,Z5133,Z1553,Z1553⟩,⟨(R u45 Z2383 45),(R Z5676 u120 120),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3386,Z6502,Z3386,Z3386⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3488,(R Z6542 u108 108),(R u65 Z25 65)⟩,⟨(R u16 Z790 16),(R (R Z4438 u39 39) u103 103),(R Z7387 u128 128),(R u16 Z790 16)⟩,⟨(R u93 Z1595 93),Z5159,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R (R Z2482 u108 108) u128 128),(R Z5713 u120 120),(R (R Z2482 u108 108) u128 128),(R (R Z2482 u108 108) u128 128)⟩⟩,⟨⟨(R u1 Z195 1),Z3712,Z6678,(R u1 Z195 1)⟩,⟨(R Z1118 u24 24),(R (R (R Z4634 u39 39) u103 103) u120 120),(R Z7563 u128 128),(R Z1118 u24 24)⟩,⟨Z1835,Z5271,Z1835,Z1835⟩,⟨(R u113 Z2615 113),(R (R (R Z5828 u39 39) u103 103) u120 120),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u65 Z446 65),Z3880,Z6850,(R u65 Z446 65)⟩,⟨Z1344,Z4970,(R Z7740 u128 128),Z1344⟩,⟨(R u72 Z2069 72),(R (R Z5487 u39 39) u103 103),(R u72 Z2069 72),(R u72 Z2069 72)⟩,⟨Z2893,Z6082,Z2893,Z2893⟩⟩,⟨⟨Z564,Z4196,Z7086,Z564⟩,⟨(R u124 Z1458 124),Z5062,(R Z7847 u128 128),(R u124 Z1458 124)⟩,⟨(R Z2267 u60 60),(R (R Z5600 u39 39) u103 103),(R Z2267 u60 60),(R Z2267 u60 60)⟩,⟨(R Z3237 u61 61),Z6278,(R Z3237 u61 61),(R Z3237 u61 61)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3540,(R Z6574 u108 108),(R u1 Z42 1)⟩,⟨(R u20 Z894 20),Z4511,Z7514,(R u20 Z894 20)⟩,⟨Z1712,Z5186,Z1712,Z1712⟩,⟨(R u113 Z2510 113),Z5737,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R u72 Z276 72),Z3738,Z6739,(R u72 Z276 72)⟩,⟨Z1140,Z4674,Z7606,Z1140⟩,⟨(R Z1866 u108 108),Z5297,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u62 Z2736 62),Z5962,(R u62 Z2736 62),(R u62 Z2736 62)⟩⟩,⟨⟨Z492,Z4070,Z6871,Z492⟩,⟨Z1370,Z4991,Z7763,Z1370⟩,⟨Z2157,Z5520,Z2157,Z2157⟩,⟨(R u124 Z2986 124),Z6140,(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨Z581,Z4226,(R Z7181 u108 108),Z581⟩,⟨(R u93 Z1490 93),Z5097,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2319 109),(R (R Z5625 u39 39) u103 103),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3284,Z6394,Z3284,Z3284⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3596,Z6608,(R u1 Z90 1)⟩,⟨Z979,Z4555,(R Z7530 u128 128),Z979⟩,⟨Z1762,Z5228,Z1762,Z1762⟩,⟨(R u49 Z2528 49),(R (R Z5767 u39 39) u103 103),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z300,Z3797,(R Z6799 u108 108),Z300⟩,⟨Z1200,Z4910,(R Z7629 u128 128),Z1200⟩,⟨Z1934,Z5434,Z1934,Z1934⟩,⟨Z2794,(R Z6002 u108 108),Z2794,Z2794⟩⟩,⟨⟨Z510,Z4102,Z6950,Z510⟩,⟨Z1396,Z5012,Z7789,Z1396⟩,⟨Z2196,Z5541,Z2196,Z2196⟩,⟨(R u124 Z3030 124),Z6184,(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4251,(R Z7247 u128 128),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1506 29),(R (R Z5119 u39 39) u103 103),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u45 Z2336 45),(R Z5659 u120 120),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3351,Z6432,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3647,(R Z6646 u108 108),(R u65 Z128 65)⟩,⟨(R u20 Z1009 20),Z4599,(R Z7546 u108 108),(R u20 Z1009 20)⟩,⟨Z1819,Z5249,Z1819,Z1819⟩,⟨(R u49 Z2577 49),Z5797,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R u88 (R u72 Z382 72) 88),Z3849,Z6831,(R u88 (R u72 Z382 72) 88)⟩,⟨Z1307,Z4931,(R Z7713 u108 108),Z1307⟩,⟨Z1969,Z5464,Z1969,Z1969⟩,⟨Z2841,Z6045,Z2841,Z2841⟩⟩,⟨⟨Z543,Z4151,Z7010,Z543⟩,⟨(R u20 Z1418 20),(R (R (R Z5032 u39 39) u103 103) u120 120),(R Z7814 u128 128),(R u20 Z1418 20)⟩,⟨(R Z2238 u108 108),(R (R (R Z5562 u39 39) u103 103) u120 120),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R (R u124 (R Z3103 u108 108) 124) u128 128),Z6220,(R (R u124 (R Z3103 u108 108) 124) u128 128),(R (R u124 (R Z3103 u108 108) 124) u128 128)⟩⟩,⟨⟨Z724,Z4350,Z7318,Z724⟩,⟨(R u29 Z1557 29),Z5139,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u45 Z2395 45),(R (R Z5682 u39 39) u103 103),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3413,(R Z6508 u108 108),Z3413,Z3413⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3451,Z6518,(R u1 Z6 1)⟩,⟨(R Z772 u80 80),Z4366,Z7347,(R Z772 u80 80)⟩,⟨(R u29 Z1568 29),(R Z5144 u120 120),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u109 Z2420 109),(R Z5689 u120 120),(R u109 Z2420 109),(R u109 Z2420 109)⟩⟩,⟨⟨(R u20 Z161 20),Z3671,Z6656,(R u20 Z161 20)⟩,⟨(R u93 Z1070 93),Z4619,(R (R Z7551 u108 108) u128 128),(R u93 Z1070 93)⟩,⟨Z1824,Z5257,Z1824,Z1824⟩,⟨(R u49 Z2588 49),Z5806,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u88 (R u72 Z391 72) 88),Z3857,(R Z6838 u128 128),(R u88 (R u72 Z391 72) 88)⟩,⟨Z1321,Z4955,Z7723,Z1321⟩,⟨Z1975,(R Z5469 u120 120),Z1975,Z1975⟩,⟨Z2848,Z6060,Z2848,Z2848⟩⟩,⟨⟨Z548,Z4163,Z7022,Z548⟩,⟨(R u20 Z1427 20),Z5041,(R Z7824 u108 108),(R u20 Z1427 20)⟩,⟨Z2244,Z5571,Z2244,Z2244⟩,⟨(R u62 Z3169 62),Z6238,(R u62 Z3169 62),(R u62 Z3169 62)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3503,Z6552,(R u65 Z30 65)⟩,⟨(R u16 (R Z802 u8 8) 16),(R Z4454 u120 120),Z7491,(R u16 (R Z802 u8 8) 16)⟩,⟨(R u88 Z1637 88),(R (R Z5166 u39 39) u103 103),(R u88 Z1637 88),(R u88 Z1637 88)⟩,⟨(R (R (R Z2487 u80 80) u108 108) u128 128),Z5720,(R (R (R Z2487 u80 80) u108 108) u128 128),(R (R (R Z2487 u80 80) u108 108) u128 128)⟩⟩,⟨⟨(R u65 Z232 65),Z3721,(R Z6688 u128 128),(R u65 Z232 65)⟩,⟨(R u88 Z1124 88),(R (R Z4647 u39 39) u103 103),Z7582,(R u88 Z1124 88)⟩,⟨Z1845,Z5280,Z1845,Z1845⟩,⟨(R Z2649 u60 60),Z5842,(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨Z472,Z3885,(R Z6856 u108 108),Z472⟩,⟨Z1352,(R Z4975 u120 120),(R Z7747 u128 128),Z1352⟩,⟨(R u109 Z2110 109),Z5498,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u113 Z2933 113),Z6094,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z569,Z4206,Z7091,Z569⟩,⟨(R u29 Z1473 29),Z5067,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2302 45),Z5607,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R Z3261 u128 128),Z6350,(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3572,Z6584,(R u65 Z64 65)⟩,⟨Z927,(R (R Z4523 u39 39) u103 103),Z7519,Z927⟩,⟨Z1734,Z5213,Z1734,Z1734⟩,⟨(R u113 Z2515 113),Z5746,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u72 Z284 72),Z3760,Z6753,(R u72 Z284 72)⟩,⟨(R Z1170 u24 24),(R Z4696 u120 120),(R Z7614 u108 108),(R Z1170 u24 24)⟩,⟨(R u45 Z1879 45),Z5306,(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨(R u62 Z2754 62),Z5978,(R u62 Z2754 62),(R u62 Z2754 62)⟩⟩,⟨⟨Z499,Z4080,(R Z6877 u128 128),Z499⟩,⟨Z1383,Z4996,Z7771,Z1383⟩,⟨Z2171,Z5525,Z2171,Z2171⟩,⟨Z3012,Z6150,Z3012,Z3012⟩⟩,⟨⟨Z593,Z4231,Z7207,Z593⟩,⟨(R u93 Z1495 93),Z5105,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2324 109),(R Z5634 u120 120),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3323,Z6410,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3619,Z6624,(R u1 Z101 1)⟩,⟨(R Z986 u84 84),(R (R Z4560 u39 39) u103 103),Z7535,(R Z986 u84 84)⟩,⟨(R Z1788 u39 39),Z5235,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u113 Z2550 113),(R Z5775 u120 120),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R (R Z323 u8 8) u39 39),Z3818,Z6807,(R (R Z323 u8 8) u39 39)⟩,⟨(R (R u88 (R Z1249 u84 84) 88) u120 120),Z4916,Z7692,(R (R u88 (R Z1249 u84 84) 88) u120 120)⟩,⟨Z1945,Z5445,Z1945,Z1945⟩,⟨Z2809,Z6012,Z2809,Z2809⟩⟩,⟨⟨Z522,Z4119,Z6955,Z522⟩,⟨Z1406,(R Z5017 u120 120),(R Z7797 u108 108),Z1406⟩,⟨Z2210,(R Z5547 u120 120),Z2210,Z2210⟩,⟨(R u124 Z3035 124),Z6198,(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4326,(R Z7291 u128 128),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1527 93),Z5126,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2357 109),Z5666,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3373,Z6444,Z3373,Z3373⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3456,Z6528,(R u1 Z18 1)⟩,⟨(R u16 Z778 16),(R (R Z4392 u39 39) u103 103),Z7357,(R u16 Z778 16)⟩,⟨(R u93 Z1582 93),Z5150,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u16 Z2442 16),(R Z5698 u120 120),(R u16 Z2442 16),(R u16 Z2442 16)⟩⟩,⟨⟨Z176,Z3677,Z6664,Z176⟩,⟨(R u93 Z1083 93),(R (R Z4624 u39 39) u103 103),Z7555,(R u93 Z1083 93)⟩,⟨Z1828,Z5261,Z1828,Z1828⟩,⟨(R u113 Z2602 113),(R (R Z5817 u39 39) u103 103),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R (R u72 Z401 72) u80 80),Z3873,Z6842,(R (R u72 Z401 72) u80 80)⟩,⟨Z1328,Z4959,(R Z7729 u128 128),Z1328⟩,⟨Z2042,Z5475,Z2042,Z2042⟩,⟨Z2857,Z6068,Z2857,Z2857⟩⟩,⟨⟨Z556,Z4172,(R Z7033 u128 128),Z556⟩,⟨(R u124 Z1443 124),(R Z5047 u120 120),(R (R Z7831 u108 108) u128 128),(R u124 Z1443 124)⟩,⟨Z2251,Z5580,Z2251,Z2251⟩,⟨(R u62 (R Z3182 u61 61) 62),Z6256,(R u62 (R Z3182 u61 61) 62),(R u62 (R Z3182 u61 61) 62)⟩⟩⟩,⟨⟨⟨Z35,Z3528,Z6560,Z35⟩,⟨(R u49 (R u1 Z849 1) 49),Z4475,Z7495,(R u49 (R u1 Z849 1) 49)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5173,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2496 49),(R (R Z5726 u39 39) u103 103),(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z255,Z3726,Z6696,Z255⟩,⟨(R u88 Z1133 88),Z4652,Z7592,(R u88 Z1133 88)⟩,⟨Z1851,(R (R Z5286 u39 39) u103 103),Z1851,Z1851⟩,⟨Z2681,(R Z5853 u120 120),Z2681,Z2681⟩⟩,⟨⟨Z482,Z4051,(R Z6863 u108 108),Z482⟩,⟨Z1356,Z4981,(R Z7751 u108 108),Z1356⟩,⟨Z2133,Z5510,Z2133,Z2133⟩,⟨(R u62 Z2952 62),Z6114,(R u62 Z2952 62),(R u62 Z2952 62)⟩⟩,⟨⟨Z573,Z4212,(R Z7127 u128 128),Z573⟩,⟨(R (R u29 Z1483 29) u61 61),Z5090,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R (R u45 Z2312 45) u61 61),(R Z5613 u120 120),(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,⟨(R u62 Z3268 62),Z6368,(R u62 Z3268 62),(R u62 Z3268 62)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3578,Z6594,(R u65 Z68 65)⟩,⟨(R Z933 u84 84),Z4534,Z7523,(R Z933 u84 84)⟩,⟨Z1749,Z5217,Z1749,Z1749⟩,⟨(R u113 Z2519 113),Z5756,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u72 Z288 72),Z3765,Z6768,(R u72 Z288 72)⟩,⟨(R u88 Z1175 88),(R Z4719 u120 120),Z7619,(R u88 Z1175 88)⟩,⟨(R u109 Z1906 109),Z5422,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R Z2783 u120 120),Z5990,(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨Z503,(R (R Z4090 u39 39) u103 103),Z6903,Z503⟩,⟨Z1388,Z5003,(R Z7777 u108 108),Z1388⟩,⟨(R Z2183 u108 108),Z5531,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R Z3022 u60 60),Z6160,(R Z3022 u60 60),(R Z3022 u60 60)⟩⟩,⟨⟨(R Z612 u80 80),Z4236,Z7212,(R Z612 u80 80)⟩,⟨(R u93 Z1499 93),Z5109,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨Z2329,Z5646,Z2329,Z2329⟩,⟨Z3327,Z6418,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3635,(R Z6632 u108 108),(R u65 Z115 65)⟩,⟨(R u20 Z993 20),Z4567,(R Z7539 u108 108),(R u20 Z993 20)⟩,⟨Z1800,(R (R Z5239 u39 39) u103 103),Z1800,Z1800⟩,⟨(R u113 Z2554 113),(R Z5785 u120 120),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u72 Z329 72),Z3826,Z6812,(R u72 Z329 72)⟩,⟨(R u29 Z1267 29),Z4923,Z7699,(R u29 Z1267 29)⟩,⟨Z1949,Z5455,Z1949,Z1949⟩,⟨Z2831,Z6020,Z2831,Z2831⟩⟩,⟨⟨Z534,Z4130,Z6987,Z534⟩,⟨Z1410,Z5023,(R (R Z7802 u108 108) u128 128),Z1410⟩,⟨Z2215,Z5553,Z2215,Z2215⟩,⟨(R u124 Z3082 124),(R Z6206 u108 108),(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨Z696,Z4336,Z7311,Z696⟩,⟨(R u93 Z1532 93),(R (R Z5130 u39 39) u103 103),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 Z2364 109),(R (R Z5672 u39 39) u103 103),(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3382,Z6496,Z3382,Z3382⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3470,Z6536,(R u65 Z22 65)⟩,⟨(R u16 Z784 16),Z4427,(R Z7376 u128 128),(R u16 Z784 16)⟩,⟨(R u93 Z1592 93),Z5156,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u16 Z2454 16),Z5710,(R u16 Z2454 16),(R u16 Z2454 16)⟩⟩,⟨⟨(R u72 Z185 72),Z3707,Z6673,(R u72 Z185 72)⟩,⟨Z1114,(R (R Z4630 u39 39) u103 103),Z7559,Z1114⟩,⟨Z1832,Z5267,Z1832,Z1832⟩,⟨(R u113 Z2612 113),(R (R Z5823 u39 39) u103 103),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u65 Z434 65),Z3877,(R Z6847 u128 128),(R u65 Z434 65)⟩,⟨Z1335,Z4965,Z7735,Z1335⟩,⟨(R (R Z2053 u8 8) u39 39),(R (R Z5482 u39 39) u103 103),(R (R Z2053 u8 8) u39 39),(R (R Z2053 u8 8) u39 39)⟩,⟨(R Z2864 u24 24),(R Z6076 u108 108),(R Z2864 u24 24),(R Z2864 u24 24)⟩⟩,⟨⟨Z561,Z4187,Z7082,Z561⟩,⟨Z1451,Z5059,Z7844,Z1451⟩,⟨Z2260,Z5593,Z2260,Z2260⟩,⟨(R Z3233 u61 61),Z6270,(R Z3233 u61 61),(R Z3233 u61 61)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3536,(R Z6568 u128 128),(R u1 Z39 1)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4487,(R Z7500 u128 128),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5179 u120 120),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2507 113),Z5732,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R Z270 u8 8),Z3733,(R Z6708 u128 128),(R Z270 u8 8)⟩,⟨(R u88 Z1137 88),(R Z4660 u120 120),(R Z7598 u108 108),(R u88 Z1137 88)⟩,⟨Z1860,Z5292,Z1860,Z1860⟩,⟨(R u113 Z2719 113),Z5954,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z488,Z4056,(R (R Z6868 u108 108) u128 128),Z488⟩,⟨Z1360,Z4985,(R Z7758 u128 128),Z1360⟩,⟨Z2151,Z5515,Z2151,Z2151⟩,⟨(R Z2970 u60 60),Z6132,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R u16 Z577 16),(R (R Z4222 u39 39) u103 103),(R Z7166 u128 128),(R u16 Z577 16)⟩,⟨(R u93 Z1487 93),(R (R Z5094 u39 39) u103 103),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2316 109),Z5620,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u62 Z3278 62),Z6378,(R u62 Z3278 62),(R u62 Z3278 62)⟩⟩⟩,⟨⟨⟨Z87,Z3593,(R Z6602 u108 108),Z87⟩,⟨(R u20 Z944 20),(R Z4539 u120 120),Z7527,(R u20 Z944 20)⟩,⟨Z1759,Z5224,Z1759,Z1759⟩,⟨(R u49 Z2524 49),(R (R Z5762 u39 39) u103 103),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z292,Z3793,Z6793,Z292⟩,⟨(R u88 Z1184 88),Z4907,Z7624,(R u88 Z1184 88)⟩,⟨Z1928,Z5430,Z1928,Z1928⟩,⟨Z2789,Z5998,Z2789,Z2789⟩⟩,⟨⟨Z507,Z4095,Z6946,Z507⟩,⟨Z1393,Z5007,(R Z7786 u128 128),Z1393⟩,⟨Z2187,Z5535,Z2187,Z2187⟩,⟨(R u124 Z3026 124),Z6170,(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨(R (R Z616 u80 80) u108 108),(R Z4240 u120 120),Z7224,(R (R Z616 u80 80) u108 108)⟩,⟨(R u29 Z1503 29),Z5116,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u45 Z2333 45),(R (R Z5655 u39 39) u103 103),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3335,Z6426,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3642,(R Z6640 u108 108),(R u65 Z125 65)⟩,⟨(R u20 Z1003 20),(R (R Z4592 u39 39) u103 103),Z7543,(R u20 Z1003 20)⟩,⟨Z1815,(R Z5243 u120 120),Z1815,Z1815⟩,⟨(R u113 Z2558 113),(R (R (R Z5792 u39 39) u103 103) u120 120),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z340,Z3843,(R Z6817 u128 128),Z340⟩,⟨(R u93 Z1292 93),Z4928,Z7707,(R u93 Z1292 93)⟩,⟨Z1962,Z5459,Z1962,Z1962⟩,⟨(R (R Z2837 u103 103) u120 120),(R Z6028 u128 128),(R (R Z2837 u103 103) u120 120),(R (R Z2837 u103 103) u120 120)⟩⟩,⟨⟨Z539,Z4146,Z6996,Z539⟩,⟨Z1414,(R (R Z5029 u39 39) u103 103),Z7809,Z1414⟩,⟨Z2235,(R (R Z5559 u39 39) u103 103),Z2235,Z2235⟩,⟨(R (R u124 Z3100 124) u128 128),Z6214,(R (R u124 Z3100 124) u128 128),(R (R u124 Z3100 124) u128 128)⟩⟩,⟨⟨(R Z720 u80 80),Z4345,Z7315,(R Z720 u80 80)⟩,⟨(R u29 Z1554 29),(R Z5134 u120 120),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u45 Z2385 45),Z5679,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3390,Z6504,Z3390,Z3390⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3495,(R Z6544 u108 108),(R u65 Z26 65)⟩,⟨(R u16 Z793 16),(R (R Z4439 u39 39) u103 103),Z7390,(R u16 Z793 16)⟩,⟨Z1606,Z5160,Z1606,Z1606⟩,⟨(R (R Z2483 u80 80) u108 108),Z5716,(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩⟩,⟨⟨(R u1 Z207 1),Z3715,Z6680,(R u1 Z207 1)⟩,⟨(R Z1119 u24 24),(R (R (R Z4635 u39 39) u103 103) u120 120),(R Z7565 u128 128),(R Z1119 u24 24)⟩,⟨Z1836,(R Z5273 u120 120),Z1836,Z1836⟩,⟨(R u113 Z2616 113),(R (R Z5831 u39 39) u103 103),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u65 Z447 65),Z3881,Z6851,(R u65 Z447 65)⟩,⟨Z1347,(R (R Z4971 u39 39) u103 103),(R Z7741 u108 108),Z1347⟩,⟨(R u72 Z2071 72),Z5489,(R u72 Z2071 72),(R u72 Z2071 72)⟩,⟨(R u49 Z2895 49),Z6084,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z565,Z4198,Z7087,Z565⟩,⟨(R Z1460 u84 84),Z5063,(R Z7848 u128 128),(R Z1460 u84 84)⟩,⟨(R Z2268 u60 60),Z5601,(R Z2268 u60 60),(R Z2268 u60 60)⟩,⟨Z3255,Z6282,Z3255,Z3255⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3563,(R Z6576 u108 108),(R u1 Z44 1)⟩,⟨(R u20 Z896 20),Z4515,(R Z7515 u108 108),(R u20 Z896 20)⟩,⟨Z1723,(R Z5189 u120 120),Z1723,Z1723⟩,⟨(R u113 Z2511 113),Z5738,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u72 Z277 72),Z3739,(R Z6741 u108 108),(R u72 Z277 72)⟩,⟨Z1146,(R Z4678 u120 120),Z7607,Z1146⟩,⟨Z1867,Z5298,Z1867,Z1867⟩,⟨(R u62 Z2748 62),Z5964,(R u62 Z2748 62),(R u62 Z2748 62)⟩⟩,⟨⟨Z495,Z4071,(R Z6873 u128 128),Z495⟩,⟨Z1375,Z4992,(R Z7765 u128 128),Z1375⟩,⟨Z2158,Z5521,Z2158,Z2158⟩,⟨(R u124 Z2987 124),(R Z6142 u108 108),(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨(R u16 Z582 16),Z4227,Z7202,(R u16 Z582 16)⟩,⟨(R u93 Z1491 93),(R Z5098 u120 120),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2320 109),(R (R Z5626 u39 39) u103 103),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3317,(R Z6398 u128 128),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3613,Z6610,(R u1 Z91 1)⟩,⟨Z980,Z4556,Z7531,Z980⟩,⟨Z1763,Z5229,Z1763,Z1763⟩,⟨(R u49 Z2530 49),Z5768,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z314,Z3799,Z6800,Z314⟩,⟨(R u88 Z1229 88),Z4911,(R Z7631 u128 128),(R u88 Z1229 88)⟩,⟨Z1936,(R (R Z5435 u39 39) u103 103),Z1936,Z1936⟩,⟨Z2796,(R Z6004 u108 108),Z2796,Z2796⟩⟩,⟨⟨Z511,Z4103,Z6951,Z511⟩,⟨Z1400,(R (R Z5013 u39 39) u103 103),(R Z7790 u128 128),Z1400⟩,⟨Z2197,Z5542,Z2197,Z2197⟩,⟨(R u124 Z3031 124),Z6190,(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4315,Z7253,(R u45 (R u29 Z634 29) 45)⟩,⟨(R u62 (R u29 Z1507 29) 62),Z5120,(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨(R u62 (R u45 Z2337 45) 62),Z5662,(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩,⟨Z3352,Z6434,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3649,(R Z6648 u108 108),(R u65 Z129 65)⟩,⟨(R (R u20 Z1011 20) u24 24),Z4603,(R Z7547 u108 108),(R (R u20 Z1011 20) u24 24)⟩,⟨Z1820,(R (R Z5250 u39 39) u103 103),Z1820,Z1820⟩,⟨(R u49 Z2578 49),(R Z5798 u120 120),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u72 Z383 72),Z3852,(R Z6832 u108 108),(R u72 Z383 72)⟩,⟨Z1309,Z4932,(R Z7715 u108 108),Z1309⟩,⟨Z1971,(R (R Z5465 u39 39) u103 103),Z1971,Z1971⟩,⟨Z2842,Z6046,Z2842,Z2842⟩⟩,⟨⟨Z544,Z4155,Z7011,Z544⟩,⟨Z1419,(R (R Z5035 u39 39) u103 103),(R Z7816 u128 128),Z1419⟩,⟨(R Z2239 u108 108),(R (R Z5565 u39 39) u103 103),(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨(R (R u124 (R Z3104 u108 108) 124) u128 128),Z6222,(R (R u124 (R Z3104 u108 108) 124) u128 128),(R (R u124 (R Z3104 u108 108) 124) u128 128)⟩⟩,⟨⟨(R u16 Z729 16),Z4351,(R Z7319 u128 128),(R u16 Z729 16)⟩,⟨(R u29 Z1564 29),(R (R Z5140 u39 39) u103 103),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u45 Z2398 45),(R (R (R Z5683 u39 39) u103 103) u120 120),(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3417,Z6510,Z3417,Z3417⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39666 ok39666)
