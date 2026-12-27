import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H4_R1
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
private def s34511 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3440927) (lf 891820488761327684) (lf 57349)) (node (lf 3288653833) (lf 1144013269854871604) (lf 107763951239216) (lf 3288653833)) (node (lf 12819226783) (lf 94568469331996) (lf 12819226783) (lf 12819226783)) (node (lf 1990885) (lf 8265096213702441074752) (lf 1990885) (lf 1990885))) (node (node (lf 40133852274697) (lf 3490133) (lf 6051207670890045292552) (lf 40133852274697)) (node (lf 91276186993368266130636814) (lf 1080981571400237142) (lf 8707908129171172032550) (lf 91276186993368266130636814)) (node (lf 14027399367) (lf 7084369466302363254814) (lf 14027399367) (lf 14027399367)) (node (lf 1080992019110461640) (lf 792718755695558664) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 10035389073414974177288) (lf 98966985670672) (lf 81373255860236) (lf 10035389073414974177288)) (node (lf 31339638464533) (lf 900819985864507408) (lf 31339638464533) (lf 31339638464533)) (node (lf 123159329734856) (lf 9371846803936382615596) (lf 123159329734856) (lf 123159329734856)) (node (lf 7584161841) (lf 1130531059349127182) (lf 7584161841) (lf 7584161841))) (node (node (lf 1269907) (lf 10469531676) (lf 114359142055956) (lf 1269907)) (node (lf 4362543129) (lf 11677319192) (lf 4362543129) (lf 4362543129)) (node (lf 12765570287955020955674) (lf 8265006135112823734324) (lf 12765570287955020955674) (lf 12765570287955020955674)) (node (lf 2056435) (lf 15973179502) (lf 2056435) (lf 2056435)))) (node (node (node (lf 1204363) (lf 3457327) (lf 1130534361642156102) (lf 1204363)) (node (lf 1400875) (lf 963875879145463872) (lf 114362363281476) (lf 1400875)) (node (lf 614467) (lf 100066027552796) (lf 614467) (lf 614467)) (node (lf 7852597349) (lf 139651399532616) (lf 7852597349) (lf 7852597349))) (node (node (lf 7453250302387237781643) (lf 3514795) (lf 127552476479496) (lf 7453250302387237781643)) (node (lf 7010555477762724118670) (lf 112155286503440) (lf 7305793459875714990136) (lf 7010555477762724118670)) (node (lf 8560226109437932765320) (lf 109961766567966) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 132507057873069) (lf 1098963530357309448) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 29139004497941) (lf 139646432993296) (lf 7674593209172499939340) (lf 29139004497941)) (node (lf 134702591025301) (lf 1008918473160097808) (lf 134702591025301) (lf 134702591025301)) (node (lf 12544308438262509879316) (lf 8855401020266358947884) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 8892402629997261095088) (lf 1130512368053829652) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 10551960965571011592206) (lf 864780749256523806) (lf 8560226080294565445652) (lf 10551960965571011592206)) (node (lf 1548459) (lf 900819985864507416) (lf 1548459) (lf 1548459)) (node (lf 6510321749) (lf 9371900851529957670964) (lf 6510321749) (lf 6510321749)) (node (lf 8523751489) (lf 1071946881670430756) (lf 8523751489) (lf 8523751489)))) (node (node (node (lf 9463472261) (lf 3473723) (lf 1099009161364930670) (lf 9463472261)) (node (lf 90671650296583557193433100) (lf 1080973874818842696) (lf 130857453863016) (lf 90671650296583557193433100)) (node (lf 8412670172896167502018) (lf 9371864809538799108124) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 9003074085041038983332) (lf 9371909871923351961676) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 95118293049477) (lf 3285391) (lf 7231916385199915925512) (lf 95118293049477)) (node (lf 3288702993) (lf 774706000279355408) (lf 9076734940747651481668) (lf 3288702993)) (node (lf 114912724082829) (lf 8265105202209998159902) (lf 114912724082829) (lf 114912724082829)) (node (lf 13503521126143666995246) (lf 828747552983023628) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 954862087519248516) (lf 112161125400600) (lf 91268994875406) (lf 954862087519248516)) (node (lf 65424633159703) (lf 900805692213133336) (lf 65424633159703) (lf 65424633159703)) (node (lf 12618104419007622332438) (lf 8265006131814288850990) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 16443662517) (lf 1130504671606538262) (lf 16443662517) (lf 16443662517))) (node (node (lf 1400995) (lf 878297596391964716) (lf 6789149499130388987926) (lf 1400995)) (node (lf 4362575901) (lf 1008916274136809496) (lf 4362575901) (lf 4362575901)) (node (lf 1826911) (lf 9371846809433940754486) (lf 1826911) (lf 1826911)) (node (lf 3514795) (lf 1071947981182058534) (lf 3514795) (lf 3514795)))) (node (node (node (lf 4764917767) (lf 3293511) (lf 6789041405042750504968) (lf 4764917767)) (node (lf 130303739076749) (lf 14362001475) (lf 7305793448880598712356) (lf 130303739076749)) (node (lf 44535120453701) (lf 7895981169550786134046) (lf 44535120453701) (lf 44535120453701)) (node (lf 16040911047) (lf 9372026976508780085344) (lf 16040911047) (lf 16040911047))) (node (node (lf 86871016292486) (lf 3391869) (lf 9076680864566774104072) (lf 86871016292486)) (node (lf 131954281685164) (lf 1144008871808172048) (lf 131954281685164) (lf 131954281685164)) (node (lf 62127843418185) (lf 8264952087519248678956) (lf 62127843418185) (lf 62127843418185)) (node (lf 7584211053) (lf 1130538755796418572) (lf 7584211053) (lf 7584211053))) (node (node (lf 963870385950048390) (lf 734173611149213724) (lf 7674593210272011567118) (lf 963870385950048390)) (node (lf 7010591510958326464662) (lf 1144001175226662936) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1761493) (lf 123156980039726) (lf 1761493) (lf 1761493)) (node (lf 16577781943) (lf 16845766704) (lf 16577781943) (lf 16577781943))) (node (node (lf 6912598055) (lf 11678277678) (lf 108862657576996) (lf 6912598055)) (node (lf 4362592303) (lf 1144031961552699416) (lf 4362592303) (lf 4362592303)) (node (lf 1585320401457348688) (lf 8855446061760190873654) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3490065) (lf 1130533260654116912) (lf 3490065) (lf 3490065))))) (node (node (node (node (lf 548875) (lf 3309861) (lf 1044942876092203076) (lf 548875)) (node (lf 7046750217) (lf 954863187500105782) (lf 129754184122416) (lf 7046750217)) (node (lf 4362543153) (lf 95667980976156) (lf 4362543153) (lf 4362543153)) (node (lf 1990887) (lf 8855401031261475225664) (lf 1990887) (lf 1990887))) (node (node (lf 9195012228) (lf 3424599) (lf 7305586267904576503816) (lf 9195012228)) (node (lf 91277957943850287122137102) (lf 1144037459110920259) (lf 8560118009296671146032) (lf 91277957943850287122137102)) (node (lf 13490512009) (lf 7896026205547059920926) (lf 13490512009) (lf 13490512009)) (node (lf 16040943787) (lf 882790748243132424) (lf 16040943787) (lf 16040943787))) (node (node (lf 1204243) (lf 109964249595920) (lf 96766418878476) (lf 1204243)) (node (lf 93089501971846011145191444) (lf 1144014369366392848) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 5839167571) (lf 8265060173910305767468) (lf 5839167571) (lf 5839167571)) (node (lf 132507192107241) (lf 1130537656418992142) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 10478164980977407000588) (lf 1008895937198424092) (lf 134150351650836) (lf 10478164980977407000588)) (node (lf 12953526453) (lf 1080959575597105176) (lf 12953526453) (lf 12953526453)) (node (lf 2056413) (lf 109963242962996) (lf 2056413) (lf 2056413)) (node (lf 2089087) (lf 16846340214) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1597587) (lf 3391797) (lf 1130531063778312272) (lf 1597587)) (node (lf 90068884478223274941366282) (lf 1080969471201927232) (lf 135253084520516) (lf 90068884478223274941366282)) (node (lf 1663171) (lf 7527136358968959959068) (lf 1663171) (lf 1663171)) (node (lf 7852564549) (lf 8855401035659521736776) (lf 7852564549) (lf 7852564549))) (node (node (lf 24740957888523) (lf 3260771) (lf 135249057988616) (lf 24740957888523)) (node (lf 8781505959783715618958) (lf 131948911722512) (lf 7674737348549831868472) (lf 8781505959783715618958)) (node (lf 1053954476615417994) (lf 112160789856286) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 132507057627309) (lf 698136016963354636) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 83418980840614172431630340) (lf 89620801110040) (lf 7674674273965792755724) (lf 83418980840614172431630340)) (node (lf 9002857885867424759972) (lf 14362001424) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14295916693) (lf 9372026947921477763116) (lf 14295916693) (lf 14295916693)) (node (lf 7986913395) (lf 1130533258775068692) (lf 7986913395) (lf 7986913395))) (node (node (lf 122606218043535) (lf 10940039198) (lf 101165136543766) (lf 122606218043535)) (node (lf 1564843) (lf 1008906378532012056) (lf 1564843) (lf 1564843)) (node (lf 6241820749) (lf 8855446060660679245876) (lf 6241820749) (lf 6241820749)) (node (lf 794689) (lf 828753601303609382) (lf 794689) (lf 794689)))) (node (node (node (lf 10000375941) (lf 3408193) (lf 76974940848136) (lf 10000375941)) (node (lf 90673421238057828838834188) (lf 13690830915) (lf 134156257230956) (lf 90673421238057828838834188)) (node (lf 8412670172895966150788) (lf 139648446742556) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7047274567) (lf 139652204838996) (lf 7047274567) (lf 7047274567))) (node (node (lf 774704907278172292) (lf 3178869) (lf 8707655911099364409352) (lf 774704907278172292)) (node (lf 62125695672337) (lf 864777994168942608) (lf 8707800060372300988486) (lf 62125695672337)) (node (lf 121510062301325) (lf 9371954882630858309662) (lf 121510062301325) (lf 121510062301325)) (node (lf 132507192058031) (lf 891797947766325260) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 47832447000599) (lf 548888) (lf 108861181181966) (lf 47832447000599)) (node (lf 93696104703966975552176150) (lf 1008892084880637976) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 14430134423) (lf 109962840309806) (lf 14430134423) (lf 14430134423)) (node (lf 1103514964915290292) (lf 1044920335768289302) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 88255274414894044026257412) (lf 900814488306475052) (lf 7674674279463350894614) (lf 88255274414894044026257412)) (node (lf 499765) (lf 954875276826345496) (lf 499765) (lf 499765)) (node (lf 8523604055) (lf 8855355989767643299894) (lf 8523604055) (lf 8523604055)) (node (lf 3211529) (lf 1130538757541249062) (lf 3211529) (lf 3211529)))) (node (node (node (lf 11208302727) (lf 3457353) (lf 5534689829625983565832) (lf 11208302727)) (node (lf 8707709976289488486540) (lf 15033983072) (lf 8707908128071660404772) (lf 8707709976289488486540)) (node (lf 44535120453641) (lf 6715398556030482104350) (lf 44535120453641) (lf 44535120453641)) (node (lf 15503777959) (lf 1130481580922486792) (lf 15503777959) (lf 15503777959))) (node (node (lf 783713206178758790) (lf 3539325) (lf 9002902895471056437256) (lf 783713206178758790)) (node (lf 7717953587) (lf 918829986595848208) (lf 7717953587) (lf 7717953587)) (node (lf 62127843418129) (lf 7896026213243641315372) (lf 62127843418129) (lf 62127843418129)) (node (lf 62129856913489) (lf 747675606019432462) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 31337759301653) (lf 878296495806578716) (lf 8560117990604973473806) (lf 31337759301653)) (node (lf 9076653869361651826838) (lf 864785690750451736) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 15101239497) (lf 9371900848231422787630) (lf 15101239497) (lf 15101239497)) (node (lf 16577896681) (lf 13154607172) (lf 16577896681) (lf 16577896681))) (node (node (lf 127005875364007) (lf 1008913530592428078) (lf 130852890460196) (lf 127005875364007)) (node (lf 4228309023) (lf 6346391615862070296604) (lf 4228309023) (lf 4228309023)) (node (lf 843877) (lf 9371846814931498893376) (lf 843877) (lf 843877)) (node (lf 3375385) (lf 1130538758212337712) (lf 3375385) (lf 3375385))))) (node (node (node (node (lf 1138821) (lf 3244331) (lf 1071964473856475204) (lf 1138821)) (node (lf 3825508361) (lf 900825489529700416) (lf 107764488110136) (lf 3825508361)) (node (lf 869299194305118384) (lf 9371729701549977747484) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1925315) (lf 9372026958916594040896) (lf 1925315) (lf 1925315))) (node (node (lf 13422895238) (lf 3440987) (lf 9076473698983914684424) (lf 13422895238)) (node (lf 131403519221927) (lf 85763786211344) (lf 8560172052492199690288) (lf 131403519221927)) (node (lf 114912455598217) (lf 7379562407478526738462) (lf 114912455598217) (lf 114912455598217)) (node (lf 7315742797) (lf 936833943771676680) (lf 7315742797) (lf 7315742797))) (node (node (lf 12013707411) (lf 1597456) (lf 114358605185036) (lf 12013707411)) (node (lf 101716973740197) (lf 1080969471201902608) (lf 101716973740197) (lf 101716973740197)) (node (lf 16309215443) (lf 123156845821996) (lf 16309215443) (lf 16309215443)) (node (lf 132507192074417) (lf 747682760227078164) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 103914386137229) (lf 1144021518205829148) (lf 9002758786880050085908) (lf 103914386137229)) (node (lf 516147) (lf 900818886352863256) (lf 516147) (lf 516147)) (node (lf 2056415) (lf 112162266251316) (lf 2056415) (lf 2056415)) (node (lf 1148555360443678910) (lf 1130500274499485732) (lf 1148555360443678910) (lf 1148555360443678910)))) (node (node (node (lf 1409359877) (lf 3359031) (lf 1071984265065775208) (lf 1409359877)) (node (lf 11745452171) (lf 1144021520621748288) (lf 130855172161606) (lf 11745452171)) (node (lf 97926681115943860034904130) (lf 8265006121918684200988) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 15638241477) (lf 117661435084876) (lf 15638241477) (lf 15638241477))) (node (node (lf 42333143965709) (lf 3211625) (lf 8560027915313891016712) (lf 42333143965709)) (node (lf 35737416622125) (lf 783712100156669968) (lf 7674737355146901635140) (lf 35737416622125)) (node (lf 44535388872717) (lf 9371864810638310735902) (lf 44535388872717) (lf 44535388872717)) (node (lf 8855504637150434525356) (lf 698140415009931276) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 99516339626117) (lf 98966985670680) (lf 8707908114877520871436) (lf 99516339626117)) (node (lf 9002857885867424645268) (lf 1144030862041055248) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 14295802005) (lf 7379517380278345973806) (lf 14295802005) (lf 14295802005)) (node (lf 16577880275) (lf 10403102742) (lf 16577880275) (lf 16577880275))) (node (node (lf 999903581552459918) (lf 963857187447791646) (lf 127553416003606) (lf 999903581552459918)) (node (lf 1466523) (lf 954868679756480536) (lf 1466523) (lf 1466523)) (node (lf 6241755165) (lf 105565330604086) (lf 6241755165) (lf 6241755165)) (node (lf 3195139) (lf 891803996086911014) (lf 3195139) (lf 3195139)))) (node (node (node (lf 13221666949) (lf 3547567) (lf 7674476113383164837896) (lf 13221666949)) (node (lf 130303739125925) (lf 954875284275494988) (lf 135256305746036) (lf 130303739125925)) (node (lf 12027736542807803314182) (lf 8855401011470265925660) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 7986798663) (lf 131956428636256) (lf 7986798663) (lf 7986798663))) (node (node (lf 7527046286980775231620) (lf 3342709) (lf 7674674271766769500168) (lf 7527046286980775231620)) (node (lf 106114751783085) (lf 783720896249823248) (lf 9076843028238220197958) (lf 106114751783085)) (node (lf 8707854109071898132676) (lf 95669054717996) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1144046262788374758) (lf 1130531059214909452) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 118209782145171) (lf 117653516083224) (lf 130851414065166) (lf 118209782145171)) (node (lf 101717107957911) (lf 783713199668314136) (lf 101717107957911) (lf 101717107957911)) (node (lf 14430036119) (lf 9371846805035894243374) (lf 14430036119) (lf 14430036119)) (node (lf 13798732086116386390102) (lf 1130534358420930582) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 810742502000967812) (lf 11544059948) (lf 7674737329858134196246) (lf 810742502000967812)) (node (lf 12953559221) (lf 14227767320) (lf 12953559221) (lf 12953559221)) (node (lf 17114603743) (lf 123157516910646) (lf 17114603743) (lf 17114603743)) (node (lf 3195149) (lf 1130511270421233712) (lf 3195149) (lf 3195149)))) (node (node (node (lf 13355835527) (lf 3457357) (lf 7305577260705321746440) (lf 13355835527)) (node (lf 26941189349415) (lf 16107724912) (lf 9002803832771928522790) (lf 26941189349415)) (node (lf 57729259970569) (lf 8264925058224903012382) (lf 57729259970569) (lf 57729259970569)) (node (lf 13282160193960349040712) (lf 1130485978969063432) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 26939175854089) (lf 131954482479139) (lf 8781587002582412951560) (lf 26939175854089)) (node (lf 16308936883) (lf 1008901980485435408) (lf 16308936883) (lf 16308936883)) (node (lf 62128917192721) (lf 8265006130714777223212) (lf 62128917192721) (lf 62128917192721)) (node (lf 62129856716849) (lf 1130500273023090702) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1261021641035644936) (lf 819744752848519196) (lf 6789077440436839301140) (lf 1261021641035644936)) (node (lf 3825655861) (lf 954857684640038936) (lf 3825655861) (lf 3825655861)) (node (lf 123159665344712) (lf 9371954891426951331886) (lf 123159665344712) (lf 123159665344712)) (node (lf 16577798329) (lf 16845946950) (lf 16577798329) (lf 16577798329))) (node (node (lf 1035923583015338118) (lf 819754099167117364) (lf 101166210285606) (lf 1035923583015338118)) (node (lf 8523341855) (lf 7379409283991684235292) (lf 8523341855) (lf 8523341855)) (node (lf 942183) (lf 8265060184905422045248) (lf 942183) (lf 942183)) (node (lf 3375389) (lf 1130512370469748792) (lf 3375389) (lf 3375389))))) (node (node (node (node (lf 1138823) (lf 3457325) (lf 1130538759554515012) (lf 1138823)) (node (lf 7046897713) (lf 13087801408) (lf 129754720993336) (lf 7046897713)) (node (lf 106115624272048) (lf 8855247889082935050268) (lf 106115624272048) (lf 106115624272048)) (node (lf 1597603) (lf 9371864833728054919240) (lf 1597603) (lf 1597603))) (node (node (lf 11476770955) (lf 3375457) (lf 101164197019656) (lf 11476770955)) (node (lf 105015105872015) (lf 98959536357392) (lf 8707800048277673082928) (lf 105015105872015)) (node (lf 15638077641) (lf 7896071241543333707806) (lf 15638077641) (lf 15638077641)) (node (lf 7315693613) (lf 1062934733338279944) (lf 7315693613) (lf 7315693613))) (node (node (lf 7748434236364146507923) (lf 123156241842192) (lf 135249326424076) (lf 7748434236364146507923)) (node (lf 103916265447589) (lf 1008916274136809488) (lf 103916265447589) (lf 103916265447589)) (node (lf 1744981) (lf 8265096202707324796972) (lf 1744981) (lf 1744981)) (node (lf 132507057660081) (lf 828747553519894548) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 990895282651873420) (lf 810737553727979550) (lf 7674728321559367811092) (lf 990895282651873420)) (node (lf 417819) (lf 1008905279020367896) (lf 417819) (lf 417819)) (node (lf 1728667) (lf 123157382692916) (lf 1728667) (lf 1728667)) (node (lf 1040497) (lf 1130512369127571492) (lf 1040497) (lf 1040497)))) (node (node (node (lf 2483134469) (lf 3522871) (lf 1108013062084804712) (lf 2483134469)) (node (lf 26941055082509) (lf 13423370312) (lf 129756331606096) (lf 26941055082509)) (node (lf 97926681115943859833552900) (lf 7822320292945868685340) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15906676901) (lf 8265096220299510841420) (lf 15906676901) (lf 15906676901))) (node (node (lf 81000834017446539126980612) (lf 3260781) (lf 7674593206973476683784) (lf 81000834017446539126980612)) (node (lf 7583703087) (lf 954848888546885648) (lf 9076689904751377694788) (lf 7583703087)) (node (lf 100344237589254090412032012) (lf 131951999451166) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1957999) (lf 747682759690207244) (lf 1957999) (lf 1957999))) (node (node (lf 810733704834072708) (lf 105564055535640) (lf 6789077437138304417806) (lf 810733704834072708)) (node (lf 31339772698647) (lf 783712100156669976) (lf 31339772698647) (lf 31339772698647)) (node (lf 65426780905495) (lf 8855256906177794457646) (lf 65426780905495) (lf 65426780905495)) (node (lf 7852679253) (lf 747682760361295894) (lf 7852679253) (lf 7852679253))) (node (node (lf 352291) (lf 1144003926154002462) (lf 135249997512726) (lf 352291)) (node (lf 2056347) (lf 1144019866924613656) (lf 2056347) (lf 2056347)) (node (lf 15101304989) (lf 9371810780636921724982) (lf 15101304989) (lf 15101304989)) (node (lf 3318163) (lf 1044926383417786406) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1543577607) (lf 3293509) (lf 78074452492296) (lf 1543577607)) (node (lf 103915728511117) (lf 1144026468625399884) (lf 8707610890496253411364) (lf 103915728511117)) (node (lf 1035937878814244998) (lf 6420241643651337650206) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 16577798375) (lf 8855401042256591503444) (lf 16577798375) (lf 16577798375))) (node (node (lf 9961448974183116652550) (lf 3449251) (lf 7674728314962298044424) (lf 9961448974183116652550)) (node (lf 105564995961004) (lf 11543085072) (lf 8781713142954398154832) (lf 105564995961004)) (node (lf 8707854107422429315212) (lf 7527082324569524437036) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1144046262788341934) (lf 1130534357749841932) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 118209782145159) (lf 139646432731160) (lf 6789140487533087719438) (lf 118209782145159)) (node (lf 135802102669463) (lf 900806791724777496) (lf 135802102669463) (lf 135802102669463)) (node (lf 135804116066455) (lf 8855355985369596788782) (lf 135804116066455) (lf 135804116066455)) (node (lf 16577880247) (lf 16845668388) (lf 16577880247) (lf 16577880247))) (node (node (lf 8412526040113556504708) (lf 1144008871808360492) (lf 91270471270436) (lf 8412526040113556504708)) (node (lf 12685058205) (lf 17046683672) (lf 12685058205) (lf 12685058205)) (node (lf 17114587295) (lf 8265096208204882935862) (lf 17114587295) (lf 17114587295)) (node (lf 3375377) (lf 1130517867491098672) (lf 3375377) (lf 3375377)))) (node (node (node (lf 7305658333200028598407) (lf 3375445) (lf 8781316786604770230280) (lf 7305658333200028598407)) (node (lf 61026184060943) (lf 1080980471888609364) (lf 8707691956389057855526) (lf 61026184060943)) (node (lf 114912455614661) (lf 98966650126366) (lf 114912455614661) (lf 114912455614661)) (node (lf 16175145189) (lf 1130493675550572552) (lf 16175145189) (lf 16175145189))) (node (node (lf 44531361882121) (lf 89620801110032) (lf 9076842994153359736840) (lf 44531361882121)) (node (lf 8929043885775664726162) (lf 954862082686615568) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 123709085556937) (lf 7822320301741961707564) (lf 123709085556937) (lf 123709085556937)) (node (lf 7584194641) (lf 1130511268139532302) (lf 7584194641) (lf 7584194641))) (node (node (lf 237595) (lf 900827138327379996) (lf 96766955749396) (lf 237595)) (node (lf 3825655833) (lf 1144008871808172056) (lf 3825655833) (lf 3825655833)) (node (lf 778315) (lf 8855256909476329340980) (lf 778315) (lf 778315)) (node (lf 2007225) (lf 16846225512) (lf 2007225) (lf 2007225))) (node (node (lf 3825524773) (lf 12080930868) (lf 130853024677926) (lf 3825524773)) (node (lf 17114341567) (lf 8855148809891132719132) (lf 17114341567) (lf 17114341567)) (node (lf 942147) (lf 123158187999296) (lf 942147) (lf 942147)) (node (lf 3490077) (lf 1130533261190987832) (lf 3490077) (lf 3490077)))))) (node (node (node (node (node (lf 286725) (lf 3473695) (lf 1130512371275055172) (lf 286725)) (node (lf 7046832167) (lf 864791194952532022) (lf 108863462883376) (lf 7046832167)) (node (lf 17114325167) (lf 8855211860285916020764) (lf 17114325167) (lf 17114325167)) (node (lf 1876163) (lf 8855392024062220468288) (lf 1876163) (lf 1876163))) (node (node (lf 4899086345) (lf 3539285) (lf 6124994647185017716744) (lf 4899086345)) (node (lf 91277957943850287122169894) (lf 1080987066810892384) (lf 9076843010646034153510) (lf 91277957943850287122169894)) (node (lf 128107132035271) (lf 7379517371482252951582) (lf 128107132035271) (lf 128107132035271)) (node (lf 7449976939) (lf 1130500272620437512) (lf 7449976939) (lf 7449976939))) (node (node (lf 10035389090457605750796) (lf 100066497314832) (lf 82472767504396) (lf 10035389090457605750796)) (node (lf 64325255864357) (lf 918834384642424848) (lf 64325255864357) (lf 64325255864357)) (node (lf 131955422757064) (lf 112161729380396) (lf 131955422757064) (lf 131955422757064)) (node (lf 62129454063665) (lf 1130533258372415502) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1269899) (lf 13087506460) (lf 127553281785876) (lf 1269899)) (node (lf 106115288719541) (lf 954858784151683096) (lf 106115288719541) (lf 106115288719541)) (node (lf 1827037) (lf 8855301945472603127860) (lf 1827037) (lf 1827037)) (node (lf 2056427) (lf 16846274670) (lf 2056427) (lf 2056427)))) (node (node (node (lf 1335435) (lf 3506479) (lf 1130537660177088582) (lf 1335435)) (node (lf 3154485291) (lf 1008911880586788928) (lf 127556503011396) (lf 3154485291)) (node (lf 680003) (lf 7896026204447548293148) (lf 680003) (lf 680003)) (node (lf 7047258181) (lf 7896161336625625464904) (lf 7047258181) (lf 7047258181))) (node (node (lf 1155085) (lf 3539297) (lf 129751499767816) (lf 1155085)) (node (lf 8781505959783715651750) (lf 196624) (lf 7674728341350577111096) (lf 8781505959783715651750)) (node (lf 1663051) (lf 7822320294045380313118) (lf 1663051) (lf 1663051)) (node (lf 130307900154029) (lf 1130537656016338952) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 46731190542357) (lf 139651063988240) (lf 8707610877302113878028) (lf 46731190542357)) (node (lf 103915996881045) (lf 1080976068271767568) (lf 103915996881045) (lf 103915996881045)) (node (lf 12544308434414017740820) (lf 9371909854331165917228) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 1085498367919390896) (lf 936833944576983060) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 10551960982613777399830) (lf 864777994370547742) (lf 8707908119275567382548) (lf 10551960982613777399830)) (node (lf 1548443) (lf 918834384642424856) (lf 1548443) (lf 1548443)) (node (lf 6510321741) (lf 8265105214304626065460) (lf 6510321741) (lf 6510321741)) (node (lf 8523620417) (lf 1107975678689460260) (lf 8523620417) (lf 8523620417)))) (node (node (node (lf 10000343173) (lf 3506491) (lf 1130537662861443182) (lf 10000343173)) (node (lf 90673421238059478307651620) (lf 1144024264971190339) (lf 134155988795496) (lf 90673421238059478307651620)) (node (lf 7822338331541218279556) (lf 117658213859356) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1892455) (lf 9371954907919625748556) (lf 1892455) (lf 1892455))) (node (node (lf 112710479093893) (lf 3309935) (lf 7305703361494888349704) (lf 112710479093893)) (node (lf 7583703085) (lf 783713199668314128) (lf 8707908145663846449220) (lf 7583703085)) (node (lf 112713566560397) (lf 8855401012569777553438) (lf 112713566560397) (lf 112713566560397)) (node (lf 140203907735787) (lf 1130504670935449612) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 1237015) (lf 112155286855704) (lf 96766553096206) (lf 1237015)) (node (lf 93694038668630720082395158) (lf 918820090991050776) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 103367511432038389123694614) (lf 8855301942174068244526) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 16443547861) (lf 882790749182656534) (lf 16443547861) (lf 16443547861))) (node (node (lf 1466531) (lf 810742501865848876) (lf 6789194535126662774806) (lf 1466531)) (node (lf 532541) (lf 1080973869248479256) (lf 532541) (lf 532541)) (node (lf 6510338135) (lf 112162400469046) (lf 6510338135) (lf 6510338135)) (node (lf 3547567) (lf 1130534359494672422) (lf 3547567) (lf 3547567)))) (node (node (node (lf 4765048839) (lf 3342663) (lf 7674485120582419595272) (lf 4765048839)) (node (lf 6936768500368374268044) (lf 14362894422) (lf 8560172045895129923620) (lf 6936768500368374268044)) (node (lf 57729259987013) (lf 8264916051025648255006) (lf 57729259987013) (lf 57729259987013)) (node (lf 16040911015) (lf 698134917183275016) (lf 16040911015) (lf 16040911015))) (node (node (lf 95667109314694) (lf 3416479) (lf 7674737322161552801800) (lf 95667109314694)) (node (lf 1466419) (lf 819750793317302288) (lf 1466419) (lf 1466419)) (node (lf 44535388905489) (lf 8855247897879028072492) (lf 44535388905489) (lf 44535388905489)) (node (lf 62129856946257) (lf 10403037198) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 963870386419851398) (lf 711654507528044572) (lf 8560036925811680657422) (lf 963870386419851398)) (node (lf 9076653869361651925158) (lf 783720896249823256) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 15101255881) (lf 131953073193006) (lf 15101255881) (lf 15101255881)) (node (lf 16577650871) (lf 12349300792) (lf 16577650871) (lf 16577650871))) (node (node (lf 3691307015) (lf 13087653934) (lf 114360215797796) (lf 3691307015)) (node (lf 4362592287) (lf 1080987063388209176) (lf 4362592287) (lf 4362592287)) (node (lf 15101321425) (lf 9371954895824997842998) (lf 15101321425) (lf 15101321425)) (node (lf 3522833) (lf 1071953478740197424) (lf 3522833) (lf 3522833))))) (node (node (node (node (lf 548883) (lf 3211559) (lf 1130531062973005892) (lf 548883)) (node (lf 3825606693) (lf 963870381587324982) (lf 130853695766576) (lf 3825606693)) (node (lf 11806208975238779568176) (lf 7895990175650529263644) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1892547) (lf 9371909865326282195008) (lf 1892547) (lf 1892547))) (node (node (lf 109960357789828) (lf 3539287) (lf 7674521149379438624776) (lf 109960357789828)) (node (lf 97318524510375) (lf 1144037463741677664) (lf 9076626843361478115376) (lf 97318524510375)) (node (lf 128106595147913) (lf 8264961087021922041886) (lf 128106595147913) (lf 128106595147913)) (node (lf 9224444023324234301610) (lf 1130511267736879112) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 1543675923) (lf 112163272884240) (lf 101164465455116) (lf 1543675923)) (node (lf 93091568025198314593337380) (lf 900825483422728208) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14430150867) (lf 9371864818334892130348) (lf 14430150867) (lf 14430150867)) (node (lf 132507192107217) (lf 10403086356) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 10478164998020038606868) (lf 1008913529384468508) (lf 135249863294996) (lf 10478164998020038606868)) (node (lf 105565532897460) (lf 1144009971319816216) (lf 105565532897460) (lf 105565532897460)) (node (lf 1810587) (lf 7822320306140008218676) (lf 1810587) (lf 1810587)) (node (lf 8523800687) (lf 747687700647411739) (lf 8523800687) (lf 8523800687)))) (node (node (node (lf 7158066364012550996100) (lf 3424565) (lf 1062963871671484496) (lf 7158066364012550996100)) (node (lf 11745468587) (lf 1080971125838446656) (lf 114362497499206) (lf 11745468587)) (node (lf 1728707) (lf 105563585773596) (lf 1728707) (lf 1728707)) (node (lf 6778560549) (lf 9371909869724328706120) (lf 6778560549) (lf 6778560549))) (node (node (lf 15944059559941) (lf 3309923) (lf 6125057697579801018376) (lf 15944059559941)) (node (lf 8781505959233624260750) (lf 139646432641040) (lf 8560181064089500958776) (lf 8781505959233624260750)) (node (lf 1679437) (lf 7896125284738862252062) (lf 1679437) (lf 1679437)) (node (lf 130307497500845) (lf 1130481581190922252) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 99516339626131) (lf 86865915133976) (lf 8560172032700990390284) (lf 99516339626131)) (node (lf 9002857885867424759956) (lf 15033171984) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 117112149942421) (lf 98967723868206) (lf 117112149942421) (lf 117112149942421)) (node (lf 7852679219) (lf 1071941933398343700) (lf 7852679219) (lf 7852679219))) (node (node (lf 855771350710796430) (lf 10603749406) (lf 107762206408726) (lf 855771350710796430)) (node (lf 1564827) (lf 1080963973643681816) (lf 1564827) (lf 1564827)) (node (lf 761941) (lf 9372026952319524274228) (lf 761941) (lf 761941)) (node (lf 7584096321) (lf 1130504672680280102) (lf 7584096321) (lf 7584096321)))) (node (node (node (lf 11074117765) (lf 3440961) (lf 6124949611188743929864) (lf 11074117765)) (node (lf 90673421238059478307602444) (lf 13691805772) (lf 135255768875116) (lf 90673421238059478307602444)) (node (lf 1630279) (lf 8265096193911231774748) (lf 1630279) (lf 1630279)) (node (lf 7047274535) (lf 123159664394326) (lf 7047274535) (lf 7047274535))) (node (node (lf 918820095354028164) (lf 3228021) (lf 9002803816279254106120) (lf 918820095354028164)) (node (lf 4362477585) (lf 900806791724777488) (lf 9002947965552190685254) (lf 4362477585)) (node (lf 130306155323533) (lf 9372026940224896368670) (lf 130306155323533) (lf 130306155323533)) (node (lf 140203907735727) (lf 1130512367516958732) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 47832447049751) (lf 1597464) (lf 114358739402766) (lf 47832447049751)) (node (lf 93696104730989123407757334) (lf 1080949679992307736) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 14967038151) (lf 7822320302841473335342) (lf 14967038151) (lf 14967038151)) (node (lf 2023543) (lf 1130531059885998102) (lf 2023543) (lf 2023543))) (node (node (lf 99517413499013) (lf 900827139401121836) (lf 7305793441184017317910) (lf 99517413499013)) (node (lf 4094009373) (lf 1008918473160097816) (lf 4094009373) (lf 4094009373)) (node (lf 6376054815) (lf 9371864823832450269238) (lf 6376054815) (lf 6376054815)) (node (lf 3227913) (lf 828759098861748272) (lf 3227913) (lf 3227913)))) (node (node (node (lf 13355786375) (lf 3375437) (lf 81372987424776) (lf 13355786375)) (node (lf 8707709974640019669132) (lf 16107044899) (lf 6789194543922755797030) (lf 8707709974640019669132)) (node (lf 57729259986953) (lf 7379481342685233922078) (lf 57729259986953) (lf 57729259986953)) (node (lf 1908841) (lf 698139315229851656) (lf 1908841) (lf 1908841))) (node (node (lf 9346855575561) (lf 3359103) (lf 9076689871766028861448) (lf 9346855575561)) (node (lf 92487031301390908245950482) (lf 11677319184) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 62128917192777) (lf 8264961094718503436332) (lf 62128917192777) (lf 62128917192777)) (node (lf 62129856913457) (lf 747682759824424974) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 31337759301641) (lf 783715955829489692) (lf 8781478919489890746382) (lf 31337759301641)) (node (lf 9076653868811560468630) (lf 900814488306286616) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1843413) (lf 8855401021365870575662) (lf 1843413) (lf 1843413)) (node (lf 2023669) (lf 16845930564) (lf 2023669) (lf 2023669))) (node (node (lf 127005338427527) (lf 1080959579020197934) (lf 134151425392676) (lf 127005338427527)) (node (lf 8523341879) (lf 6420178592157042720796) (lf 8523341879) (lf 8523341879)) (node (lf 876645) (lf 112163071557696) (lf 876645) (lf 876645)) (node (lf 3408153) (lf 882806692436803640) (lf 3408153) (lf 3408153))))) (node (node (node (node (lf 1204357) (lf 3375405) (lf 1130534361507938372) (lf 1204357)) (node (lf 7046897701) (lf 900827140743299136) (lf 108863999754296) (lf 7046897701)) (node (lf 869299194305118384) (lf 7379508363183486566428) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1925283) (lf 112163608428616) (lf 1925283) (lf 1925283))) (node (node (lf 13422895236) (lf 3473755) (lf 90169080578056) (lf 13422895236)) (node (lf 131403519221903) (lf 86863432056848) (lf 7674737344151785357360) (lf 131403519221903)) (node (lf 15638012101) (lf 7527136360068471586846) (lf 15638012101) (lf 15638012101)) (node (lf 7584194637) (lf 1130517864806744072) (lf 7584194637) (lf 7584194637))) (node (node (lf 14161191059) (lf 116559171977232) (lf 127552744914956) (lf 14161191059)) (node (lf 101716973740181) (lf 1144019866924613648) (lf 101716973740181) (lf 101716973740181)) (node (lf 14430134419) (lf 131952938975276) (lf 14430134419) (lf 14430134419)) (node (lf 132507191877809) (lf 1130494775867523092) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 846763051944411276) (lf 774708756708950046) (lf 7674674278363839266836) (lf 846763051944411276)) (node (lf 516139) (lf 918833285130780696) (lf 516139) (lf 516139)) (node (lf 1826971) (lf 8855355988668131672116) (lf 1826971) (lf 1826971)) (node (lf 1148555360443547838) (lf 828752501791981604) (lf 1148555360443547838) (lf 1148555360443547838)))) (node (node (node (lf 2483101701) (lf 3408183) (lf 1130534363923857512) (lf 2483101701)) (node (lf 15772016811) (lf 918844280247222307) (lf 134153707094086) (lf 15772016811)) (node (lf 97926090784102505085681668) (lf 9371810766343270563868) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15638241445) (lf 123158993305676) (lf 15638241445) (lf 15638241445))) (node (node (lf 42334217707533) (lf 3228009) (lf 8707601867903835865096) (lf 42334217707533)) (node (lf 26941189365777) (lf 810733698323546128) (lf 8560181070686570725444) (lf 26941189365777)) (node (lf 59928820162573) (lf 116558836432926) (lf 59928820162573) (lf 59928820162573)) (node (lf 1080994218401956012) (lf 10403020812) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 117108525670533) (lf 98960543219736) (lf 81373390077966) (lf 117108525670533)) (node (lf 1499191) (lf 1144046255204073488) (lf 1499191) (lf 1499191)) (node (lf 134704470204565) (lf 100067235512366) (lf 134704470204565) (lf 134704470204565)) (node (lf 16577880243) (lf 16845553686) (lf 16577880243) (lf 16577880243))) (node (node (lf 8191210140077751713934) (lf 1008913529518686238) (lf 129752439291926) (lf 8191210140077751713934)) (node (lf 2056371) (lf 963875879145439256) (lf 2056371) (lf 2056371)) (node (lf 761885) (lf 7822284278442500816950) (lf 761885) (lf 761885)) (node (lf 3219847) (lf 1130512369261789222) (lf 3219847) (lf 3219847)))) (node (node (node (lf 13221798021) (lf 3178821) (lf 8559919828922833928200) (lf 13221798021)) (node (lf 103915728511141) (lf 963882476215304227) (lf 6494001601647080685604) (lf 103915728511141)) (node (lf 98531217821732469624815622) (lf 9371909845535072895004) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7986798631) (lf 139653010145376) (lf 7986798631) (lf 7986798631))) (node (node (lf 918828892453707908) (lf 3162487) (lf 8560117987306438590472) (lf 918828892453707908)) (node (lf 132503030849709) (lf 864785690750451728) (lf 8707908152260916215888) (lf 132503030849709)) (node (lf 8117504253868195217548) (lf 7895990184446622285868) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 9372026984762366017710) (lf 1062934733606715404) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 100615985488007) (lf 131952334995480) (lf 134149948997646) (lf 100615985488007)) (node (lf 105015777091751) (lf 810734797835190296) (lf 105015777091751) (lf 105015777091751)) (node (lf 16577650839) (lf 112161863598126) (lf 16577650839) (lf 16577650839)) (node (lf 13798700558169410289718) (lf 1130537656955863062) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 1026919682631049378) (lf 13087637548) (lf 8560181045397803286550) (lf 1026919682631049378)) (node (lf 12953559213) (lf 14362001432) (lf 12953559213) (lf 12953559213)) (node (lf 15101321375) (lf 131953610063926) (lf 15101321375) (lf 15101321375)) (node (lf 3244301) (lf 891809493645049904) (lf 3244301) (lf 3244301)))) (node (node (node (lf 11208417415) (lf 3178833) (lf 7674512142180183867400) (lf 11208417415)) (node (lf 26941189349391) (lf 17046986878) (lf 9076590809066900946982) (lf 26941189349391)) (node (lf 57729796874249) (lf 9371729702649489375262) (lf 57729796874249) (lf 57729796874249)) (node (lf 16175145191) (lf 10402988040) (lf 16175145191) (lf 16175145191))) (node (node (lf 44531361898505) (lf 10938941456) (lf 9002947931467330224136) (lf 44531361898505)) (node (lf 12282388627) (lf 1080959575597105168) (lf 12282388627) (lf 12282388627)) (node (lf 12396716465226405969936) (lf 9371810775139363586092) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 7584194665) (lf 828747553117241358) (lf 7584194665) (lf 7584194665))) (node (node (lf 1261038683667218452) (lf 819740898585133084) (lf 7305586274501646270484) (lf 1261038683667218452)) (node (lf 31339772813337) (lf 963864884028997656) (lf 31339772813337) (lf 31339772813337)) (node (lf 778333) (lf 7084369478396991160372) (lf 778333) (lf 778333)) (node (lf 2023609) (lf 13959913552) (lf 2023609) (lf 2023609))) (node (node (lf 1035927981061849222) (lf 819754092724666420) (lf 114360350015526) (lf 1035927981061849222)) (node (lf 12953575607) (lf 7526983236581629083676) (lf 12953575607) (lf 12953575607)) (node (lf 843811) (lf 9371864829330008408128) (lf 843811) (lf 843811)) (node (lf 3391773) (lf 936849887965347896) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 1204359) (lf 3506477) (lf 1044943975603830854) (lf 1204359)) (node (lf 7046832137) (lf 954868679756480547) (lf 130854232637496) (lf 7046832137)) (node (lf 106115490054320) (lf 9371756723147742019612) (lf 106115490054320) (lf 106115490054320)) (node (lf 8929278100447367282850) (lf 117661166649416) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 13624254603) (lf 3408225) (lf 107761266884616) (lf 13624254603)) (node (lf 131404458746023) (lf 100059182202896) (lf 8781587024572645507120) (lf 131404458746023)) (node (lf 14027399305) (lf 8265006123018195828766) (lf 14027399305) (lf 14027399305)) (node (lf 7315497005) (lf 1130533257969762312) (lf 7315497005) (lf 7315497005))) (node (node (lf 1220629) (lf 131952334995472) (lf 7231862344203410636812) (lf 1220629)) (node (lf 103916265447573) (lf 1080973869248479248) (lf 103916265447573) (lf 103916265447573)) (node (lf 64327135043605) (lf 8855392013067104190508) (lf 64327135043605) (lf 64327135043605)) (node (lf 132506789224625) (lf 1130504671472320532) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 8117414155484147122316) (lf 810734798842003486) (lf 9076680871163843870740) (lf 8117414155484147122316)) (node (lf 11584834534455200006170) (lf 1080962874132037656) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 2056395) (lf 131953475846196) (lf 2056395) (lf 2056395)) (node (lf 1040481) (lf 1044925283906158628) (lf 1040481) (lf 1040481)))) (node (node (node (lf 4630618117) (lf 3359035) (lf 1130538761970434152) (lf 4630618117)) (node (lf 59926672416805) (lf 954873083104755784) (lf 134154378182736) (lf 59926672416805)) (node (lf 125907840344261) (lf 112160655638556) (lf 125907840344261) (lf 125907840344261)) (node (lf 16443547845) (lf 9371900864724097204300) (lf 16443547845) (lf 16443547845))) (node (node (lf 95118293049483) (lf 3309933) (lf 8560036922513145774088) (lf 95118293049483)) (node (lf 35737416622097) (lf 1008892084880637968) (lf 8560226106682844512324) (lf 35737416622097)) (node (lf 100344827939109294114947084) (lf 139648580960286) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 62129856929839) (lf 1130494775330652172) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 954848892909928580) (lf 105557613084696) (lf 8559964868217642598414) (lf 954848892909928580)) (node (lf 65424767508519) (lf 810733698323546136) (lf 65424767508519) (lf 65424767508519)) (node (lf 12618104422856248672326) (lf 9371765740242601426990) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 7852433461) (lf 1130494776001740822) (lf 7852433461) (lf 7852433461))) (node (node (lf 417827) (lf 1144001175226966046) (lf 6493992586751244533782) (lf 417827)) (node (lf 9224227824150015983770) (lf 13422362648) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 14832804045) (lf 7527172402059630149686) (lf 14832804045) (lf 14832804045)) (node (lf 3350935) (lf 1130531060959739942) (lf 3350935) (lf 3350935)))) (node (node (node (lf 2617319431) (lf 3162439) (lf 6051171642093026263048) (lf 2617319431)) (node (lf 130304007577741) (lf 14227767363) (lf 6789194542823244169252) (lf 130304007577741)) (node (lf 8486466154191170060422) (lf 7084324430306089467934) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15638257863) (lf 9371909876321398472788) (lf 15638257863) (lf 15638257863))) (node (node (lf 96217938911371) (lf 3187075) (lf 8560172030501967134728) (lf 96217938911371)) (node (lf 131953275027628) (lf 954857684640038928) (lf 8781713156148537688168) (lf 131953275027628)) (node (lf 8707854109071898083468) (lf 98967589650476) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1144045712696983726) (lf 1098963530625744908) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 819742003734659206) (lf 139648916504600) (lf 8560027918612425900046) (lf 819742003734659206)) (node (lf 100617327796375) (lf 10603446296) (lf 100617327796375) (lf 100617327796375)) (node (lf 9076798001593970114710) (lf 9371864819434403758126) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 17114783975) (lf 11141341222) (lf 17114783975) (lf 17114783975))) (node (node (lf 1368103) (lf 1144021519279570988) (lf 96768029491236) (lf 1368103)) (node (lf 12684992669) (lf 1008922871206674456) (lf 12684992669) (lf 12684992669)) (node (lf 1144037465621446814) (lf 8265105215404137693238) (lf 1144037465621446814) (lf 1144037465621446814)) (node (lf 3408145) (lf 1044931880975925296) (lf 3408145) (lf 3408145)))) (node (node (node (lf 1122313) (lf 3391829) (lf 9002677715489687502856) (lf 1122313)) (node (lf 25841409253391) (lf 1144030864524427348) (lf 9076626837863919976486) (lf 25841409253391)) (node (lf 13490512069) (lf 8264952079822667284510) (lf 13490512069) (lf 13490512069)) (node (lf 132506789388489) (lf 747672307484549128) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 44533509398541) (lf 86865915133968) (lf 78074720927756) (lf 44533509398541)) (node (lf 1482805) (lf 1080962874132037648) (lf 1482805) (lf 1482805)) (node (lf 132505178579145) (lf 7896107278036934131756) (lf 132505178579145) (lf 132505178579145)) (node (lf 7584194609) (lf 1130512367651176462) (lf 7584194609) (lf 7584194609))) (node (node (lf 253979) (lf 918820090991370268) (lf 101165002326036) (lf 253979)) (node (lf 4362543157) (lf 810743593928343576) (lf 4362543157) (lf 4362543157)) (node (lf 778267) (lf 105565196386356) (lf 778267) (lf 778267)) (node (lf 1908921) (lf 15838576667) (lf 1908921) (lf 1908921))) (node (node (lf 2617548809) (lf 954862087988478004) (lf 134151559610406) (lf 2617548809)) (node (lf 12819292335) (lf 9371657643955939688476) (lf 12819292335) (lf 12819292335)) (node (lf 106994141370981130044981282) (lf 131954281152576) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3522845) (lf 1071957876786708536) (lf 3522845) (lf 3522845)))))) (node (node (node (node (node (lf 90119) (lf 3490079) (lf 936856485035114564) (lf 90119)) (node (lf 3825524745) (lf 12214362166) (lf 114361021104176) (lf 3825524745)) (node (lf 17114325151) (lf 9371720694350722990108) (lf 17114325151) (lf 17114325151)) (node (lf 1876131) (lf 9371900858127027437632) (lf 1876131) (lf 1876131))) (node (node (lf 4899151881) (lf 3359063) (lf 6789077433839769534472) (lf 4899151881)) (node (lf 91277957880799342247591950) (lf 1080987068958376032) (lf 7305739412282139934768) (lf 91277957880799342247591950)) (node (lf 114912455614601) (lf 7527091324072197799966) (lf 114912455614601) (lf 114912455614601)) (node (lf 16040960235) (lf 828747552714588168) (lf 16040960235) (lf 16040960235))) (node (node (lf 10035389090457605750792) (lf 105564055535632) (lf 90169349013516) (lf 10035389090457605750792)) (node (lf 64325255864341) (lf 12214255632) (lf 64325255864341) (lf 64325255864341)) (node (lf 131956429430988) (lf 7822338316140471222316) (lf 131956429430988) (lf 131956429430988)) (node (lf 7583965233) (lf 1071941932995690510) (lf 7583965233) (lf 7583965233))) (node (node (lf 1286173) (lf 954852741669879836) (lf 129752305074196) (lf 1286173)) (node (lf 12416639157) (lf 963865983540641816) (lf 12416639157) (lf 12416639157)) (node (lf 1810643) (lf 9371810779537410097204) (lf 1810643) (lf 1810643)) (node (lf 958573) (lf 16375832692) (lf 958573) (lf 958573)))) (node (node (node (lf 1597579) (lf 3162419) (lf 1130538759688732742) (lf 1597579)) (node (lf 7181017131) (lf 1008913531800387648) (lf 129755526299716) (lf 7181017131)) (node (lf 1614019) (lf 8264961085922410414108) (lf 1614019) (lf 1614019)) (node (lf 7852630117) (lf 8855392028460266979400) (lf 7852630117) (lf 7852630117))) (node (node (lf 15944059559947) (lf 3162467) (lf 130851011411976) (lf 15944059559947)) (node (lf 8781442908838841073806) (lf 116553869885456) (lf 8560172056890246201400) (lf 8781442908838841073806)) (node (lf 15772262603) (lf 7896107270340352737310) (lf 15772262603) (lf 15772262603)) (node (lf 132507057823949) (lf 1107970729612066824) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 46732801155093) (lf 89620666875928) (lf 6789194529629104635916) (lf 46732801155093)) (node (lf 134702322458773) (lf 1144026463994478608) (lf 134702322458773) (lf 134702322458773)) (node (lf 12544308438262509764628) (lf 8855446056262632734764) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 1085498367650955440) (lf 1044920335634071572) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 10551960982613777399822) (lf 900806791725080606) (lf 90170020102166) (lf 10551960982613777399822)) (node (lf 2056381) (lf 12214255640) (lf 2056381) (lf 2056381)) (node (lf 794717) (lf 8855401024664405458996) (lf 794717) (lf 794717)) (node (lf 925793) (lf 792724804284579878) (lf 925793) (lf 925793)))) (node (node (node (lf 11074084997) (lf 3350935) (lf 5239505895649074839560) (lf 11074084997)) (node (lf 90673421184014633310388236) (lf 1144024269602144328) (lf 135255500439656) (lf 90673421184014633310388236)) (node (lf 8412634141899923931268) (lf 123155772080156) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7449944167) (lf 9372026965513663807564) (lf 7449944167) (lf 7449944167))) (node (node (lf 112711552835717) (lf 3457393) (lf 7674638242969750470664) (lf 112711552835717)) (node (lf 35737416605713) (lf 810734797835190288) (lf 9076843027138708570180) (lf 35737416605713)) (node (lf 130306155323589) (lf 9371909846634584522782) (lf 130306155323589) (lf 130306155323589)) (node (lf 132507192090799) (lf 882790748511567884) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 30238650343447) (lf 112163272884248) (lf 101164599672846) (lf 30238650343447)) (node (lf 93696104730989123407855654) (lf 10469212184) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 14430134471) (lf 9371810776238875213870) (lf 14430134471) (lf 14430134471)) (node (lf 16443547829) (lf 1130511268676403222) (lf 16443547829) (lf 16443547829))) (node (node (lf 1351717) (lf 819749701120606252) (lf 9076590800270807924758) (lf 1351717)) (node (lf 4094074925) (lf 1144024264971190296) (lf 4094074925) (lf 4094074925)) (node (lf 8523620447) (lf 7896125297933001785398) (lf 8523620447) (lf 8523620447)) (node (lf 3383707) (lf 1098969578946330662) (lf 3383707) (lf 3383707)))) (node (node (node (lf 9597689991) (lf 3375433) (lf 8559928836122088685576) (lf 9597689991)) (node (lf 8707709976289488486564) (lf 15033720928) (lf 8707745998485074772004) (lf 8707709976289488486564)) (node (lf 40136939708425) (lf 8855211861385427648542) (lf 40136939708425) (lf 40136939708425)) (node (lf 16577781959) (lf 1130480481410842632) (lf 16577781959) (lf 16577781959))) (node (node (lf 95668115988618) (lf 3441021) (lf 8560181037701221892104) (lf 95668115988618)) (node (lf 3691421747) (lf 864786790262095888) (lf 3691421747) (lf 3691421747)) (node (lf 62128917192781) (lf 9371756731943835041836) (lf 62128917192781) (lf 62128917192781)) (node (lf 62129856946225) (lf 16845488142) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 7896026205551422750854) (lf 774708756574732316) (lf 7674638246268285353998) (lf 7896026205551422750854)) (node (lf 9076653869361651925142) (lf 810742494416699416) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1843415) (lf 139649654702126) (lf 1843415) (lf 1843415)) (node (lf 140204310192311) (lf 16845832248) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 88859811120685952352403462) (lf 963865983540813870) (lf 127554355527716) (lf 88859811120685952352403462)) (node (lf 8523358271) (lf 1144037459110920216) (lf 8523358271) (lf 8523358271)) (node (lf 15101305041) (lf 109964048269376) (lf 15101305041) (lf 15101305041)) (node (lf 3227925) (lf 1130534360165761072) (lf 3227925) (lf 3227925))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3326247) (lf 1062957274601717828) (lf 77978150488493595035746308)) (node (lf 3288637449) (lf 1008906383028650038) (lf 134152230699056) (lf 3288637449)) (node (lf 106115691389105) (lf 8264925057125391384604) (lf 106115691389105) (lf 106115691389105)) (node (lf 1892515) (lf 8855446067257749012544) (lf 1892515) (lf 1892515))) (node (node (lf 109960357789828) (lf 3359067) (lf 8559964864919107715080) (lf 109960357789828)) (node (lf 105015240155303) (lf 1144046255204073539) (lf 7305793455477668479024) (lf 105015240155303)) (node (lf 14027399365) (lf 8855256897381701435422) (lf 14027399365) (lf 14027399365)) (node (lf 1941613) (lf 891797947497889800) (lf 1941613) (lf 1941613))) (node (node (lf 3422740499) (lf 1335312) (lf 107761535320076) (lf 3422740499)) (node (lf 93091568025198314593337364) (lf 12885426192) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 16309199059) (lf 116559775957036) (lf 16309199059) (lf 16309199059)) (node (lf 132507192107185) (lf 16845537300) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 10478164998020038606860) (lf 1080949679992627228) (lf 9002749779680795328532) (lf 10478164998020038606860)) (node (lf 499755) (lf 819754091852234776) (lf 499755) (lf 499755)) (node (lf 1827027) (lf 7896107282434980642868) (lf 1827027) (lf 1827027)) (node (lf 14093884494345342271550) (lf 747687708499165220) (lf 14093884494345342271550) (lf 14093884494345342271550)))) (node (node (node (lf 1089541) (lf 3506485) (lf 1062977065811017832) (lf 1089541)) (node (lf 11611234443) (lf 1144019869408149568) (lf 127556637229126) (lf 11611234443)) (node (lf 1613893) (lf 7822284264148849655836) (lf 1613893) (lf 1613893)) (node (lf 15906709733) (lf 9371954905720602493000) (lf 15906709733) (lf 15906709733))) (node (node (lf 24740152582149) (lf 3342691) (lf 6493992579054663139336) (lf 24740152582149)) (node (lf 1450033) (lf 711654505045000208) (lf 8560226100085774745656) (lf 1450033)) (node (lf 44535388921869) (lf 8265060166213724373022) (lf 44535388921869) (lf 44535388921869)) (node (lf 1080994218402152652) (lf 698139315498287116) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 117108525670547) (lf 94568939094040) (lf 8560226075896518934540) (lf 117108525670547)) (node (lf 9002839869819446395028) (lf 16107044880) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 14832803989) (lf 8264952088618760306734) (lf 14832803989) (lf 14832803989)) (node (lf 16577896691) (lf 1098963531162615828) (lf 16577896691) (lf 16577896691))) (node (node (lf 999886538786652302) (lf 13087522846) (lf 108861718052886) (lf 999886538786652302)) (node (lf 2056383) (lf 1144014369366392856) (lf 2056383) (lf 2056383)) (node (lf 6241820701) (lf 7379562420672666271798) (lf 6241820701) (lf 6241820701)) (node (lf 3162371) (lf 882796796832153638) (lf 3162371) (lf 3162371)))) (node (node (node (lf 13221601413) (lf 3473729) (lf 6493884492663606050824) (lf 13221601413)) (node (lf 97318390292645) (lf 954875276826345507) (lf 134156391448686) (lf 97318390292645)) (node (lf 56630687899719) (lf 8855392004271011168284) (lf 56630687899719) (lf 56630687899719)) (node (lf 7986864231) (lf 131955757547606) (lf 7986864231) (lf 7986864231))) (node (node (lf 918828891447050372) (lf 3277173) (lf 7231952413996934955016) (lf 918828891447050372)) (node (lf 7583703057) (lf 10603446288) (lf 9076734941847163109446) (lf 7583703057)) (node (lf 130306960629957) (lf 6715398563727063498796) (lf 130306960629957) (lf 130306960629957)) (node (lf 140203773485231) (lf 936833944040112140) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 100615985488019) (lf 116559171977240) (lf 127552879132686) (lf 100615985488019)) (node (lf 93696104730988573316399126) (lf 1144000075715018776) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 14967038103) (lf 8265042160611307880494) (lf 14967038103) (lf 14967038103)) (node (lf 69826975260759) (lf 1130533258909286422) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 125906229502117) (lf 918828892922937388) (lf 7674728322658879438870) (lf 125906229502117)) (node (lf 499757) (lf 1080976068271767576) (lf 499757) (lf 499757)) (node (lf 8523603999) (lf 116560447045686) (lf 8523603999) (lf 8523603999)) (node (lf 3326217) (lf 1130504673351368752) (lf 3326217) (lf 3326217)))) (node (node (node (lf 10134610055) (lf 3391821) (lf 6493920521460625080328) (lf 10134610055)) (node (lf 8707709976289488437388) (lf 16107462768) (lf 8560081975002093977638) (lf 8707709976289488437388)) (node (lf 57729796874309) (lf 95668115193886) (lf 57729796874309) (lf 57729796874309)) (node (lf 7047258185) (lf 1130484879457419272) (lf 7047258185) (lf 7047258185))) (node (node (lf 26939175854093) (lf 3383707) (lf 8560226073697495678984) (lf 26939175854093)) (node (lf 12282405043) (lf 954858784151683088) (lf 12282405043) (lf 12282405043)) (node (lf 53331750363153) (lf 9371765739143089799212) (lf 53331750363153) (lf 53331750363153)) (node (lf 7584211025) (lf 1130494775464869902) (lf 7584211025) (lf 7584211025))) (node (node (lf 31337759285257) (lf 810737553593761820) (lf 8707908115977032499214) (lf 31337759285257)) (node (lf 1515577) (lf 918828887084204056) (lf 1515577) (lf 1515577)) (node (lf 1745097) (lf 9371909855430677545006) (lf 1745097) (lf 1745097)) (node (lf 16577896633) (lf 13288128539) (lf 16577896633) (lf 16577896633))) (node (node (lf 819750800901554310) (lf 1144009973803499566) (lf 135250937036836) (lf 819750800901554310)) (node (lf 4228243487) (lf 6715326497336932417564) (lf 4228243487) (lf 4228243487)) (node (lf 827427) (lf 7822338327135587500096) (lf 827427) (lf 827427)) (node (lf 3424537) (lf 1130511270958104632) (lf 3424537) (lf 3424537))))) (node (node (node (node (lf 1335429) (lf 3391789) (lf 1098986071620747332) (lf 1335429)) (node (lf 7046733833) (lf 12886237248) (lf 114361557975096) (lf 7046733833)) (node (lf 106115624304824) (lf 98966515908636) (lf 106115624304824) (lf 106115624304824)) (node (lf 1990851) (lf 7822338331533634011208) (lf 1990851) (lf 1990851))) (node (node (lf 1006739467) (lf 3539291) (lf 91268592222216) (lf 1006739467)) (node (lf 131403384971431) (lf 94560952975376) (lf 8560181059691454447664) (lf 131403384971431)) (node (lf 13490495625) (lf 105563719991326) (lf 13490495625) (lf 13490495625)) (node (lf 7584194605) (lf 1044920334828765192) (lf 7584194605) (lf 7584194605))) (node (node (lf 12013723795) (lf 117658683621392) (lf 129751768203276) (lf 12013723795)) (node (lf 99517816152213) (lf 13422362640) (lf 99517816152213) (lf 99517816152213)) (node (lf 16309182611) (lf 139649520484396) (lf 16309182611) (lf 16309182611)) (node (lf 132507057856721) (lf 792718756500865044) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 990878240020267148) (lf 783715955963707422) (lf 9076626827968315326484) (lf 990878240020267148)) (node (lf 516123) (lf 12080021528) (lf 516123) (lf 516123)) (node (lf 1728715) (lf 9371864822732938641460) (lf 1728715) (lf 1728715)) (node (lf 1148555359906676926) (lf 882795697320525860) (lf 1148555359906676926) (lf 1148555359906676926)))) (node (node (node (lf 4630585349) (lf 3424567) (lf 1099005862830047336) (lf 4630585349)) (node (lf 8633859947400709554314) (lf 918844288233209928) (lf 135253218738246) (lf 8633859947400709554314)) (node (lf 97926681079912863791333380) (lf 7527172387765978988572) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16443613413) (lf 131955086458956) (lf 16443613413) (lf 16443613413))) (node (node (lf 42334217805837) (lf 3309929) (lf 6494001586253917896712) (lf 42334217805837)) (node (lf 4362477615) (lf 819740897712504848) (lf 8707755023276515573828) (lf 4362477615)) (node (lf 59928551661581) (lf 117658348077086) (lf 59928551661581) (lf 59928551661581)) (node (lf 1067481769849749676) (lf 16845471756) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 117110136348821) (lf 100066497314840) (lf 82472901722126) (lf 117110136348821)) (node (lf 31339772796967) (lf 711654505045000216) (lf 31339772796967) (lf 31339772796967)) (node (lf 9003002017000365523092) (lf 7896026214343152943150) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 9224480056519836713138) (lf 738675561106538518) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 303139) (lf 1080950779504255006) (lf 130851950936086) (lf 303139)) (node (lf 1400987) (lf 1008911876090232856) (lf 1400987) (lf 1400987)) (node (lf 15101305045) (lf 7896071254737473241142) (lf 15101305045) (lf 15101305045)) (node (lf 3227907) (lf 936839992360697894) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1105927) (lf 3195205) (lf 5460875831733246869512) (lf 1105927)) (node (lf 97318390243469) (lf 1080976068271767587) (lf 6789149506826970382372) (lf 97318390243469)) (node (lf 1035945575462789314) (lf 8855446047466539712540) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 6912794663) (lf 139654083887216) (lf 6912794663) (lf 6912794663))) (node (node (lf 1171471) (lf 3211639) (lf 8707691939896383438856) (lf 1171471)) (node (lf 132504104607919) (lf 900814488306286608) (lf 8781695128555888640080) (lf 132504104607919)) (node (lf 8707800064226900869260) (lf 8264925065921484406828) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1080995317913796782) (lf 1130533258238197772) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 118208171532423) (lf 131948912074776) (lf 135249460641806) (lf 118208171532423)) (node (lf 101717107859607) (lf 819741997224149016) (lf 101717107859607) (lf 101717107859607)) (node (lf 135804116164759) (lf 7896125293534955274286) (lf 135804116164759) (lf 135804116164759)) (node (lf 17114783987) (lf 11006148635) (lf 17114783987) (lf 17114783987))) (node (node (lf 1026915284114751620) (lf 963877534184423468) (lf 8560226081394077073430) (lf 1026915284114751620)) (node (lf 12953559197) (lf 15033171992) (lf 12953559197) (lf 12953559197)) (node (lf 17114587351) (lf 139650191573046) (lf 17114587351) (lf 17114587351)) (node (lf 3211535) (lf 1130512369932877872) (lf 3211535) (lf 3211535)))) (node (node (node (lf 13355901063) (lf 3211601) (lf 8559955857719852957704) (lf 13355901063)) (node (lf 26941189316623) (lf 17046683715) (lf 7674674288259443916838) (lf 26941189316623)) (node (lf 12101424440460528091144) (lf 6715425577628246376478) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 132506789404873) (lf 16845438984) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 44533509398543) (lf 89620666875920) (lf 9076734907762302648328) (lf 44533509398543)) (node (lf 16308953267) (lf 1144009971319816208) (lf 16308953267) (lf 16308953267)) (node (lf 12396716473473078722576) (lf 7527172396562072010796) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 62129722695761) (lf 1130504671069667342) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 1261038683667218440) (lf 864780749122306076) (lf 7674521155976508391444) (lf 1261038683667218440)) (node (lf 4362543159) (lf 1008900880973791256) (lf 4362543159) (lf 4362543159)) (node (lf 761939) (lf 7527091336166825705524) (lf 761939) (lf 761939)) (node (lf 2007273) (lf 16846028880) (lf 2007273) (lf 2007273))) (node (node (lf 8486322024707295297670) (lf 864790095440904244) (lf 127554489745446) (lf 8486322024707295297670)) (node (lf 12953575599) (lf 86871887822876) (lf 12953575599) (lf 12953575599)) (node (lf 942187) (lf 116561118134336) (lf 942187) (lf 942187)) (node (lf 3440925) (lf 1044936279022436408) (lf 3440925) (lf 3440925))))) (node (node (node (node (lf 1335431) (lf 3359023) (lf 1130531063107223622) (lf 1335431)) (node (lf 7046897673) (lf 954868685058244672) (lf 135252279214136) (lf 7046897673)) (node (lf 565315) (lf 7084369465202851627036) (lf 565315) (lf 565315)) (node (lf 1876069) (lf 123158724870216) (lf 1876069) (lf 1876069))) (node (node (lf 11476787339) (lf 3440993) (lf 108860778528776) (lf 11476787339)) (node (lf 131403384938639) (lf 105557411430416) (lf 8707908134668730171440) (lf 131403384938639)) (node (lf 128107132035209) (lf 8855301933377975222302) (lf 128107132035209) (lf 128107132035209)) (node (lf 110016382146554406048989228) (lf 1071941932593037320) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 15944596496403) (lf 131954482479120) (lf 8707601870102859120652) (lf 15944596496403)) (node (lf 101716973625493) (lf 1144024264971190288) (lf 101716973625493) (lf 101716973625493)) (node (lf 12544308438262509879364) (lf 9371900847131911159852) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 1085498367919587536) (lf 882790749048438804) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 1302559) (lf 819744752982736926) (lf 7674737328758622568468) (lf 1302559)) (node (lf 1564861) (lf 1144013269854748696) (lf 1564861) (lf 1564861)) (node (lf 1663131) (lf 139650057355316) (lf 1663131) (lf 1663131)) (node (lf 1040449) (lf 1130531060825522212) (lf 1040449) (lf 1040449)))) (node (node (node (lf 4630683653) (lf 3391803) (lf 1130534364192292972) (lf 4630683653)) (node (lf 59926672416781) (lf 954873085252239432) (lf 135253889826896) (lf 59926672416781)) (node (lf 125908377247941) (lf 8265060165114212745244) (lf 125908377247941) (lf 125908377247941)) (node (lf 16443547813) (lf 8265105227498765598796) (lf 16443547813) (lf 16443547813))) (node (node (lf 112710479093899) (lf 3162479) (lf 8707610875103090622472) (lf 112710479093899)) (node (lf 62125695688721) (lf 1080949679992307728) (lf 8707800059272789360708) (lf 62125695688721)) (node (lf 114912724082885) (lf 7896161313535881281566) (lf 114912724082885) (lf 114912724082885)) (node (lf 69826572574767) (lf 792718755963994124) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 954862087519248530) (lf 109962102112280) (lf 8781325797102559870990) (lf 954862087519248530)) (node (lf 65424767508503) (lf 819740897712504856) (lf 65424767508503) (lf 65424767508503)) (node (lf 12617996332616565440534) (lf 7379562416274619760686) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 13724904574675183108148) (lf 792718756635082774) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 1351843) (lf 1144021518340046878) (lf 9076536757075279380502) (lf 1351843)) (node (lf 4362575925) (lf 954873077803057176) (lf 4362575925) (lf 4362575925)) (node (lf 14832803997) (lf 109963377180726) (lf 14832803997) (lf 14832803997)) (node (lf 3449251) (lf 1062940781927301158) (lf 3449251) (lf 3449251)))) (node (node (node (lf 4764803079) (lf 3211591) (lf 6124958618387998687240) (lf 4764803079)) (node (lf 103915460010125) (lf 14228676692) (lf 8560081973902582349860) (lf 103915460010125)) (node (lf 1035945575395639430) (lf 94568603549726) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15638257831) (lf 9372026969911710318676) (lf 15638257831) (lf 15638257831))) (node (node (lf 96217938911367) (lf 3219847) (lf 8707745983091911983112) (lf 96217938911367)) (node (lf 1080969475564880044) (lf 1008900880973791248) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 1712209) (lf 7822230229749414133804) (lf 1712209) (lf 1712209)) (node (lf 1974385) (lf 1130537656284774412) (lf 1974385) (lf 1974385))) (node (node (lf 963857191810515078) (lf 139646432993304) (lf 6494001589552452780046) (lf 963857191810515078)) (node (lf 135801968418967) (lf 1008893184392282136) (lf 135801968418967) (lf 135801968418967)) (node (lf 15101255893) (lf 116559910174766) (lf 15101255893) (lf 15101255893)) (node (lf 17114783959) (lf 16845684774) (lf 17114783959) (lf 17114783959))) (node (node (lf 3691372583) (lf 900815593925050414) (lf 101166076067876) (lf 3691372583)) (node (lf 1564735) (lf 1080980466318344216) (lf 1564735) (lf 1564735)) (node (lf 1843297) (lf 8855401025763917086774) (lf 1843297) (lf 1843297)) (node (lf 3440913) (lf 1130531061630828592) (lf 3440913) (lf 3440913)))) (node (node (node (lf 4899020805) (lf 3424597) (lf 9076464691784659927048) (lf 4899020805)) (node (lf 61026049810471) (lf 1144030862041055299) (lf 7674728331454972461094) (lf 61026049810471)) (node (lf 128106595147973) (lf 8855247890182446678046) (lf 128106595147973) (lf 128106595147973)) (node (lf 15638241481) (lf 747682759421771784) (lf 15638241481) (lf 15638241481))) (node (node (lf 44533509398537) (lf 107213926793232) (lf 6493893502061884063756) (lf 44533509398537)) (node (lf 64324987412517) (lf 1144013269854748688) (lf 64324987412517) (lf 64324987412517)) (node (lf 132506252353741) (lf 8265042159511796252716) (lf 132506252353741) (lf 132506252353741)) (node (lf 62129722499121) (lf 936833944174329870) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 1286299) (lf 918841536836894748) (lf 107762072190996) (lf 1286299)) (node (lf 35737953542169) (lf 819750793317302296) (lf 35737953542169) (lf 35737953542169)) (node (lf 680011) (lf 7822284277342989189172) (lf 680011) (lf 680011)) (node (lf 135256306679992) (lf 15838961772) (lf 135256306679992) (lf 135256306679992))) (node (node (lf 7046750245) (lf 1080962874132160564) (lf 135251071254566) (lf 7046750245)) (node (lf 12819292319) (lf 6420241642551826022428) (lf 12819292319) (lf 12819292319)) (node (lf 1892581) (lf 139650862661696) (lf 1892581) (lf 1892581)) (node (lf 3359007) (lf 1130534360702631992) (lf 3359007) (lf 3359007)))))) (node (node (node (node (node (lf 286727) (lf 3522847) (lf 1130517868833275972) (lf 286727)) (node (lf 7046897703) (lf 13087719478) (lf 127555160834096) (lf 7046897703)) (node (lf 1581121) (lf 7527055294175667142684) (lf 1581121) (lf 1581121)) (node (lf 1925351) (lf 8265105220901695832128) (lf 1925351) (lf 1925351))) (node (node (lf 79791760533807327459983364) (lf 3408215) (lf 7231799291609604079624) (lf 79791760533807327459983364)) (node (lf 91277957943850287122169870) (lf 1144037461594194016) (lf 7674674293757002055728) (lf 91277957943850287122169870)) (node (lf 15638012103) (lf 100066161770526) (lf 15638012103) (lf 15638012103)) (node (lf 16040943819) (lf 1130504670667014152) (lf 16040943819) (lf 16040943819))) (node (node (lf 10035389090457605734408) (lf 109962102112272) (lf 91268860657676) (lf 10035389090457605734408)) (node (lf 64324987297813) (lf 1080963973643681808) (lf 64324987297813) (lf 64324987297813)) (node (lf 131956429430984) (lf 7896125292435443646508) (lf 131956429430984) (lf 131956429430984)) (node (lf 111225344864161882050265136) (lf 1130534357884059662) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 10478020865789331144716) (lf 963859940924637212) (lf 130851816718356) (lf 10478020865789331144716)) (node (lf 12953526455) (lf 1008901980485435416) (lf 12953526455) (lf 12953526455)) (node (lf 1810635) (lf 7527172400960118521908) (lf 1810635) (lf 1810635)) (node (lf 1711431637323710524) (lf 16510050422) (lf 1711431637323710524) (lf 1711431637323710524)))) (node (node (node (lf 1335443) (lf 3375413) (lf 1044949473161969744) (lf 1335443)) (node (lf 7181033515) (lf 1080969474624847936) (lf 130855037943876) (lf 7181033515)) (node (lf 1630403) (lf 9371765730346996776988) (lf 1630403) (lf 1630403)) (node (lf 7315693637) (lf 9371900862525073948744) (lf 7315693637) (lf 7315693637))) (node (node (lf 24740152582155) (lf 3195235) (lf 134149546344456) (lf 24740152582155)) (node (lf 8781505959783715651726) (lf 117653515730960) (lf 9076680890955053170744) (lf 8781505959783715651726)) (node (lf 13758980235) (lf 9371846796239801221150) (lf 13758980235) (lf 13758980235)) (node (lf 132507057823917) (lf 1130538755527983112) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 46732801187861) (lf 85766403489816) (lf 7674638245168773726220) (lf 46732801187861)) (node (lf 6936804533563976614036) (lf 14227767312) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 14295916741) (lf 9371954890327439704108) (lf 14295916741) (lf 14295916741)) (node (lf 1085497268139327664) (lf 1130531059751780372) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 86441664369572064459407374) (lf 918821190502998046) (lf 96767089967126) (lf 86441664369572064459407374)) (node (lf 1564851) (lf 963870381587218456) (lf 1564851) (lf 1564851)) (node (lf 6510321693) (lf 9371909858729212428340) (lf 6510321693) (lf 6510321693)) (node (lf 925761) (lf 1130500274633703462) (lf 925761) (lf 925761)))) (node (node (node (lf 13221568645) (lf 3375425) (lf 5460866824533992112136) (lf 13221568645)) (node (lf 90673421238059478307651596) (lf 13690830883) (lf 130857722298476) (lf 90673421238059478307651596)) (node (lf 8412670170696942895236) (lf 131951865233436) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7986815079) (lf 123159530176596) (lf 7986815079) (lf 7986815079))) (node (node (lf 112711552966797) (lf 3482023) (lf 8560081958509419560968) (lf 112711552966797)) (node (lf 62126769446957) (lf 819741997224149008) (lf 8560226107782356140102) (lf 62126769446957)) (node (lf 114912724033677) (lf 8855446048566051340318) (lf 114912724033677) (lf 114912724033677)) (node (lf 140203907735783) (lf 1130511268005314572) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 47830836387863) (lf 1335320) (lf 107761669537806) (lf 47830836387863)) (node (lf 93696104730989123407855638) (lf 963856087935844376) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 16577650899) (lf 7527172397661583638574) (lf 16577650899) (lf 16577650899)) (node (lf 16443416757) (lf 891797948437413910) (lf 16443416757) (lf 16443416757))) (node (node (lf 3557138469) (lf 864785697394393132) (lf 7305739397988488773654) (lf 3557138469)) (node (lf 4094074909) (lf 13690830872) (lf 4094074909) (lf 4094074909)) (node (lf 6510338079) (lf 8265060179407863906358) (lf 6510338079) (lf 6510338079)) (node (lf 3178761) (lf 1130537658029604902) (lf 3178761) (lf 3178761)))) (node (node (node (lf 10134560903) (lf 3408201) (lf 8781289765007005958152) (lf 10134560903)) (node (lf 8707655931444491223180) (lf 15033172035) (lf 8560181053094384680996) (lf 8707655931444491223180)) (node (lf 57729796874311) (lf 9371720695450234617886) (lf 57729796874311) (lf 57729796874311)) (node (lf 16577781927) (lf 698136016694919176) (lf 16577781927) (lf 16577781927))) (node (node (lf 95668115988614) (lf 3473789) (lf 8707754990291166740488) (lf 95668115988614)) (node (lf 3557187603) (lf 900815587817930768) (lf 3557187603) (lf 3557187603)) (node (lf 53331750395921) (lf 100067101294636) (lf 53331750395921) (lf 53331750395921)) (node (lf 7584211049) (lf 738675560569667598) (lf 7584211049) (lf 7584211049))) (node (node (lf 13745439023113) (lf 774704902311346204) (lf 8560081961807954444302) (lf 13745439023113)) (node (lf 9076626847213796245654) (lf 819749693805658136) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1761481) (lf 8265096203806836424750) (lf 1761481) (lf 1761481)) (node (lf 9372058511608756486326) (lf 13153894427) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 100617059360903) (lf 1008901984982138926) (lf 129753378816036) (lf 100617059360903)) (node (lf 4228309039) (lf 1144046255204073496) (lf 4228309039) (lf 4228309039)) (node (lf 123709958095056) (lf 8265042170506912530496) (lf 123709958095056) (lf 123709958095056)) (node (lf 3326229) (lf 1130537658700693552) (lf 3326229) (lf 3326229))))) (node (node (node (node (lf 1106053) (lf 3408169) (lf 1130533261996294212) (lf 1106053)) (node (lf 7046832165) (lf 1144014371850010678) (lf 135251742343216) (lf 7046832165)) (node (lf 106115557171377) (lf 8855220867485170778140) (lf 106115557171377) (lf 106115557171377)) (node (lf 1990891) (lf 9371954901322555981888) (lf 1990891) (lf 1990891))) (node (node (lf 109960357789828) (lf 3391835) (lf 8707538817509052563464) (lf 109960357789828)) (node (lf 97318524477583) (lf 1144046259834699888) (lf 7674728336952530599984) (lf 97318524477583)) (node (lf 128107132035269) (lf 9371765731446508404766) (lf 128107132035269) (lf 128107132035269)) (node (lf 62129722712141) (lf 1130512367248523272) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 10134659219) (lf 548880) (lf 108861046964236) (lf 10134659219)) (node (lf 93091568025198314593222676) (lf 1008911876090232848) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 14295916691) (lf 117659287601196) (lf 14295916691) (lf 14295916691)) (node (lf 132507192074449) (lf 738675560972320788) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 85837127663780156267462668) (lf 1144000075715338268) (lf 6789149498030877360148) (lf 85837127663780156267462668)) (node (lf 499739) (lf 864790088797028376) (lf 499739) (lf 499739)) (node (lf 1827019) (lf 8265042163909842763828) (lf 1827019) (lf 1827019)) (node (lf 1148555360443678942) (lf 792723704772952100) (lf 1148555360443678942) (lf 1148555360443678942)))) (node (node (node (lf 872488965) (lf 3522869) (lf 1130533264412213352) (lf 872488965)) (node (lf 15772000427) (lf 1144019866924638272) (lf 129755660517446) (lf 15772000427)) (node (lf 46734412161093) (lf 7896071240443822080028) (lf 46734412161093) (lf 46734412161093)) (node (lf 16443580645) (lf 9372026963314640552008) (lf 16443580645) (lf 16443580645))) (node (node (lf 24740957921293) (lf 3178857) (lf 6789140484234552836104) (lf 24740957921293)) (node (lf 3288719405) (lf 774704900767711248) (lf 8707908139066776682552) (lf 3288719405)) (node (lf 59928820162629) (lf 8855355976573503766558) (lf 59928820162629) (lf 59928820162629)) (node (lf 1080994218402152620) (lf 1130484879725854732) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 117110136283283) (lf 95668450738200) (lf 8707800028486463782924) (lf 117110136283283)) (node (lf 9002857884217955877012) (lf 17046683664) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 16443416773) (lf 7084369475098456277038) (lf 16443416773) (lf 16443416773)) (node (lf 16443662547) (lf 1130537656821645332) (lf 16443662547) (lf 16443662547))) (node (node (lf 999903581552459926) (lf 954852741804097566) (lf 114359276273686) (lf 999903581552459926)) (node (lf 1466539) (lf 12885426200) (lf 1466539) (lf 1466539)) (node (lf 761933) (lf 7527136373262611120182) (lf 761933) (lf 761933)) (node (lf 3187075) (lf 1130511269750145062) (lf 3187075) (lf 3187075)))) (node (node (node (lf 11074183301) (lf 3522881) (lf 6789032397843495747592) (lf 11074183301)) (node (lf 97318390292621) (lf 954875276826345539) (lf 135255903092846) (lf 97318390292621)) (node (lf 47833655336967) (lf 9371900838335818137628) (lf 47833655336967) (lf 47833655336967)) (node (lf 7449927751) (lf 139652339056726) (lf 7449927751) (lf 7449927751))) (node (node (lf 918828892453707914) (lf 3309941) (lf 7305739390291907379208) (lf 918828892453707914)) (node (lf 62126769446929) (lf 1144001175226662928) (lf 8707908146763358076998) (lf 62126769446929)) (node (lf 121509793800333) (lf 7084333445201925619756) (lf 121509793800333) (lf 121509793800333)) (node (lf 140203773452463) (lf 1044920335097200652) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 118208171532435) (lf 117658683621400) (lf 129751902421006) (lf 118208171532435)) (node (lf 101717107957927) (lf 774706000279355416) (lf 101717107957927) (lf 101717107957927)) (node (lf 16577650887) (lf 8855337970971087274030) (lf 16577650887) (lf 16577650887)) (node (lf 69826975031351) (lf 1071941933532561430) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 125906229436549) (lf 918841537910636588) (lf 8560172038198548529174) (lf 125906229436549)) (node (lf 499741) (lf 1144026463994478616) (lf 499741) (lf 499741)) (node (lf 15101321431) (lf 117659958689846) (lf 15101321431) (lf 15101321431)) (node (lf 3178765) (lf 882802294390292528) (lf 3178765) (lf 3178765)))) (node (node (node (lf 11208351879) (lf 3440973) (lf 7231790284410349322248) (lf 11208351879)) (node (lf 1433647) (lf 16107044931) (lf 8707655927592038826022) (lf 1433647)) (node (lf 44535120437257) (lf 7895990176750040891422) (lf 44535120437257) (lf 44535120437257)) (node (lf 7584161865) (lf 698140414741495816) (lf 7584161865) (lf 7584161865))) (node (node (lf 44531361898509) (lf 3506559) (lf 8707800026287440527368) (lf 44531361898509)) (node (lf 12148170899) (lf 963865983540641808) (lf 12148170899) (lf 12148170899)) (node (lf 62127843385361) (lf 105564659515436) (lf 62127843385361) (lf 62127843385361)) (node (lf 7584210993) (lf 792718756098211854) (lf 7584210993) (lf 7584210993))) (node (node (lf 10330428896601853558792) (lf 810733699330375708) (lf 82473304375316) (lf 10330428896601853558792)) (node (lf 35737953558581) (lf 11543085080) (lf 35737953558581) (lf 35737953558581)) (node (lf 1843401) (lf 8855446057362144362542) (lf 1843401) (lf 1843401)) (node (lf 2023657) (lf 13288824902) (lf 2023657) (lf 2023657))) (node (node (lf 1035927981531652258) (lf 1144021519413788718) (lf 96768163708966) (lf 1035927981531652258)) (node (lf 8523341871) (lf 7084261378811794538524) (lf 8523341871) (lf 8523341871)) (node (lf 876647) (lf 7896125303430559924288) (lf 876647) (lf 876647)) (node (lf 3473689) (lf 891813891691561016) (lf 3473689) (lf 3473689))))) (node (node (node (node (lf 1597573) (lf 3440941) (lf 1130537660042870852) (lf 1597573)) (node (lf 3825606665) (lf 12885450816) (lf 127555697705016) (lf 3825606665)) (node (lf 106115624304816) (lf 8264952078723155656732) (lf 106115624304816) (lf 106115624304816)) (node (lf 1990819) (lf 8855355999663247949896) (lf 1990819) (lf 1990819))) (node (node (lf 9597722763) (lf 3318163) (lf 96766150443016) (lf 9597722763)) (node (lf 131403384971407) (lf 95660598820880) (lf 8560226095687728234544) (lf 131403384971407)) (node (lf 128106595131529) (lf 7822284265248361283614) (lf 128106595131529) (lf 128106595131529)) (node (lf 62129722466349) (lf 1130531058946473992) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 14161207443) (lf 117653516083216) (lf 134149814779916) (lf 14161207443)) (node (lf 134702322573461) (lf 954873077803057168) (lf 134702322573461) (lf 134702322573461)) (node (lf 8929188018558074372242) (lf 7896161321232462676012) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 132507057856689) (lf 1130500273425743892) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 990895282651873428) (lf 783713201077731358) (lf 7305793440084505690132) (lf 990895282651873428)) (node (lf 417835) (lf 963869282075574296) (lf 417835) (lf 417835)) (node (lf 2056403) (lf 117659824472116) (lf 2056403) (lf 2056403)) (node (lf 9408965512754617893054) (lf 891802896575283236) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 1409392645) (lf 3473719) (lf 1130537662458789992) (lf 1409392645)) (node (lf 1417261) (lf 13422362691) (lf 127557308317776) (lf 1417261)) (node (lf 97926681115941660810297348) (lf 109961632350236) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15906676933) (lf 139651667968076) (lf 15906676933) (lf 15906676933))) (node (node (lf 81000833945388945089052676) (lf 3244397) (lf 6789149491433807593480) (lf 81000833945388945089052676)) (node (lf 3288719377) (lf 10469212176) (lf 9002902928456405270596) (lf 3288719377)) (node (lf 100344827939109294114947140) (lf 123155906297886) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1080994217999302828) (lf 738675560435449868) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 117110136283269) (lf 100060054863896) (lf 6493929531958414721038) (lf 117110136283269)) (node (lf 31339772796951) (lf 774704900767711256) (lf 31339772796951) (lf 31339772796951)) (node (lf 1761367) (lf 8264961095818015064110) (lf 1761367) (lf 1761367)) (node (lf 2007157) (lf 747680004065943574) (lf 2007157) (lf 2007157))) (node (node (lf 319523) (lf 1080971123556745246) (lf 134150485868566) (lf 319523)) (node (lf 2056363) (lf 1080969471201902616) (lf 2056363) (lf 2056363)) (node (lf 15101305037) (lf 8265006136212335362102) (lf 15101305037) (lf 15101305037)) (node (lf 3293443) (lf 1130517866820010022) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1006706695) (lf 3227973) (lf 5534662808028219293704) (lf 1006706695)) (node (lf 130304007577765) (lf 1080976073842098252) (lf 8560036937906308562980) (lf 130304007577765)) (node (lf 963880284776317062) (lf 9371954881531346681884) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 16040927463) (lf 8265105231896812109908) (lf 16040927463) (lf 16040927463))) (node (node (lf 25840603766799) (lf 3252619) (lf 7305793433487435923464) (lf 25840603766799)) (node (lf 132504104607917) (lf 918828887084204048) (lf 9076843033735778336848) (lf 132504104607917)) (node (lf 8707854109071898132620) (lf 9371729710346070769708) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1144046262788374702) (lf 1071941932861472780) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 118209782210711) (lf 131954482479128) (lf 6125057700878335901710) (lf 118209782210711)) (node (lf 135802102669479) (lf 864777994168942616) (lf 135802102669479) (lf 135802102669479)) (node (lf 135804653068487) (lf 8265060175009817395246) (lf 135804653068487) (lf 135804653068487)) (node (lf 16577880279) (lf 11007123492) (lf 16577880279) (lf 16577880279))) (node (node (lf 1026919682161262724) (lf 1080971124496269356) (lf 8707908120375079010326) (lf 1026919682161262724)) (node (lf 12685058221) (lf 16107044888) (lf 12685058221) (lf 12685058221)) (node (lf 14967038111) (lf 7896161326730020814902) (lf 14967038111) (lf 14967038111)) (node (lf 3244303) (lf 936845489918836784) (lf 3244303) (lf 3244303)))) (node (node (node (lf 13356032135) (lf 3244369) (lf 8707529810309797806088) (lf 13356032135)) (node (lf 61026184060967) (lf 17047249022) (lf 8560118003799113007142) (lf 61026184060967)) (node (lf 12101532526851584983048) (lf 7379508364282998194206) (lf 12101532526851584983048) (lf 12101532526851584983048)) (node (lf 15638257865) (lf 738675560167014408) (lf 15638257865) (lf 15638257865))) (node (node (lf 26939175837705) (lf 107212852920336) (lf 8707908112678497615880) (lf 26939175837705)) (node (lf 16308920467) (lf 12080021520) (lf 16308920467) (lf 16308920467)) (node (lf 101553901350691461164236816) (lf 109962706092076) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 62129722695729) (lf 882790748645785614) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 1261038683667202056) (lf 864776894858919964) (lf 90169885884436) (lf 1261038683667202056)) (node (lf 35737953558553) (lf 1080958476085461016) (lf 35737953558553) (lf 35737953558553)) (node (lf 778323) (lf 8264961099116549947444) (lf 778323) (lf 778323)) (node (lf 16443580601) (lf 15570526312) (lf 16443580601) (lf 16443580601))) (node (node (lf 3288653861) (lf 900818892459933748) (lf 129753513033766) (lf 3288653861)) (node (lf 12953575583) (lf 8264852999531353325596) (lf 12953575583) (lf 12953575583)) (node (lf 876611) (lf 117660629778496) (lf 876611) (lf 876611)) (node (lf 3473693) (lf 1130531062167699512) (lf 3473693) (lf 3473693))))) (node (node (node (node (lf 1597575) (lf 3440943) (lf 1130533262130511942) (lf 1597575)) (node (lf 10920724719606016802824) (lf 963875884313002048) (lf 108864805060676) (lf 10920724719606016802824)) (node (lf 581699) (lf 7527091322972686172188) (lf 581699) (lf 581699)) (node (lf 7315726437) (lf 131954818023496) (lf 7315726437) (lf 7315726437))) (node (node (lf 13624270987) (lf 3473761) (lf 114358336749576) (lf 13624270987)) (node (lf 131404458745999) (lf 109955994812432) (lf 9003056039848619868208) (lf 131404458745999)) (node (lf 15638012041) (lf 9371810767442782191646) (lf 15638012041) (lf 15638012041)) (node (lf 132507057873101) (lf 1130534357481406472) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 46731190509587) (lf 139648916504592) (lf 7231871351402665394188) (lf 46731190509587)) (node (lf 134702591025317) (lf 13690830864) (lf 134702591025317) (lf 134702591025317)) (node (lf 12544200348022960848916) (lf 8265105209906579554348) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 1085498367919587504) (lf 891797948303196180) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 10551816850382935736334) (lf 819741998096760862) (lf 8560181044298291658772) (lf 10551816850382935736334)) (node (lf 1548467) (lf 864791188308672536) (lf 1548467) (lf 1548467)) (node (lf 9224371956932425629850) (lf 7896161325630509187124) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 8523751521) (lf 1062939682415673380) (lf 8523751521) (lf 8523751521)))) (node (node (node (lf 4630814725) (lf 3440955) (lf 1130537662727225452) (lf 4630814725)) (node (lf 59926403915789) (lf 963880277192015939) (lf 129757942218856) (lf 59926403915789)) (node (lf 117111747289221) (lf 8855355975473992138780) (lf 117111747289221) (lf 117111747289221)) (node (lf 15369543845) (lf 8855401037858544992332) (lf 15369543845) (lf 15369543845))) (node (node (lf 112711552835723) (lf 3244399) (lf 6789194527430081380360) (lf 112711552835723)) (node (lf 4362477613) (lf 1144000075715018768) (lf 9002947964452679057476) (lf 4362477613)) (node (lf 130306155323595) (lf 8265096195010743402526) (lf 130306155323595) (lf 130306155323595)) (node (lf 110621361578709332567834670) (lf 1130500272888872972) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 954862087049461892) (lf 109964249595928) (lf 90169483231246) (lf 954862087049461892)) (node (lf 30239992635415) (lf 864776894657298456) (lf 30239992635415) (lf 30239992635415)) (node (lf 12618104422856248672278) (lf 105564793733166) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16443662549) (lf 828747553654112278) (lf 16443662549) (lf 16443662549))) (node (node (lf 1368227) (lf 783720904101576748) (lf 6494001593950499291158) (lf 1368227)) (node (lf 4362575917) (lf 963880277192015896) (lf 4362575917) (lf 4362575917)) (node (lf 14832738461) (lf 7896107283534492270646) (lf 14832738461) (lf 14832738461)) (node (lf 3482023) (lf 1130533259983028262) (lf 3482023) (lf 3482023)))) (node (node (node (lf 4764852231) (lf 3227975) (lf 6493893499862860808200) (lf 4764852231)) (node (lf 130304812884133) (lf 14362632278) (lf 8560118002699601379364) (lf 130304812884133)) (node (lf 1646665) (lf 7822194193255813709854) (lf 1646665) (lf 1646665)) (node (lf 16577847527) (lf 9372026971011221946454) (lf 16577847527) (lf 16577847527))) (node (node (lf 783713206178758790) (lf 3375485) (lf 9002893888271801679880) (lf 783713206178758790)) (node (lf 131954281685166) (lf 1080958476085461008) (lf 131954281685166) (lf 131954281685166)) (node (lf 53331750395977) (lf 7896017206044386557996) (lf 53331750395977) (lf 53331750395977)) (node (lf 62129856946281) (lf 1107970729880502284) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 963870386419851410) (lf 139651063988248) (lf 6789149494732342476814) (lf 963870386419851410)) (node (lf 135801968320663) (lf 1080950779503951896) (lf 135801968320663) (lf 135801968320663)) (node (lf 14430150857) (lf 117659421818926) (lf 14430150857) (lf 14430150857)) (node (lf 17114783927) (lf 11812429872) (lf 17114783927) (lf 17114783927))) (node (node (lf 3154436103) (lf 918829992434565166) (lf 107763145932836) (lf 3154436103)) (node (lf 4362592311) (lf 1080981565829988376) (lf 4362592311) (lf 4362592311)) (node (lf 6510321745) (lf 9371909859828724056118) (lf 6510321745) (lf 6510321745)) (node (lf 3457297) (lf 1062946279485440048) (lf 3457297) (lf 3457297)))) (node (node (node (lf 1677860873) (lf 3473749) (lf 82472499068936) (lf 1677860873)) (node (lf 61026049777679) (lf 1080981565829988419) (lf 8707745999584586399782) (lf 61026049777679)) (node (lf 110514274869385) (lf 9371756724247253647390) (lf 110514274869385) (lf 110514274869385)) (node (lf 16175145161) (lf 1130494775062216712) (lf 16175145161) (lf 16175145161))) (node (node (lf 10035244958226898321416) (lf 95668450738192) (lf 7674485122781442850828) (lf 10035244958226898321416)) (node (lf 64324987412501) (lf 864791188308672528) (lf 64324987412501) (lf 64324987412501)) (node (lf 132506252353737) (lf 8855337969871575646252) (lf 132506252353737) (lf 132506252353737)) (node (lf 7584161873) (lf 1044920335231418382) (lf 7584161873) (lf 7584161873))) (node (node (lf 1302683) (lf 10940022812) (lf 108861583835156) (lf 1302683)) (node (lf 3825639449) (lf 864786790262095896) (lf 3825639449) (lf 3825639449)) (node (lf 679963) (lf 7896071253637961613364) (lf 679963) (lf 679963)) (node (lf 2089211) (lf 16846258284) (lf 2089211) (lf 2089211))) (node (node (lf 3825606695) (lf 1144013272338382900) (lf 101166881374256) (lf 3825606695)) (node (lf 17114325175) (lf 7527046286976412385308) (lf 17114325175) (lf 17114325175)) (node (lf 1925349) (lf 7896161332227578953792) (lf 1925349) (lf 1925349)) (node (lf 3408159) (lf 1107986673805738040) (lf 3408159) (lf 3408159)))))))
set_option maxRecDepth 524288 in
private def p34511 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x217aa0fc5ff0da90c6e18d831307755076341869ca8370a3c9ad54198c16183401544cf899e130c2cf54178c9e1142453c7550c35216646e88a70bf51ee63dc885891a7236c469541590c21b0444b88c2a82709dc360541186ae07caa07c41d006a10daa06c6850da9502e38486570da950062129400a8131c2436a54078fc21ffa9d4c233077521569d48854a8030144a0054058cba4d7aa01c1bf03e550062498446a7ff10142ec81aea7fb003c00f863b0a5e111a9fdc53102754fe612c824f07754fde996885ca7eb21849fa86708a9b163c26845498a9a15242cf53f5912e22d29f9c25903224f429a0c07726814fc6396863b0c354fbe31d852f273d1b6621286d886d3194429c845286cf0d9c1d383688faf235c3eb53ed8026003c0ad53eb801e057222ac42708a94fa624f8090a7cf01c422c43318eba1d7c0af432d86620e7c196532b80ee4caa9f2c54f08a91d462fd8751114e237446a53e38b12160c1ff879282c7010404480190199057e0b1801b02bd4d763af935ca7c34f849f191e50422485a9f1c215043a47729f0d0a12132084c84953dfa0d6429c1839092a7bb06f402581d0a7b70dfc1b8837b173d4f6608781388d6f008405e92f68d671adc2ff86b2a7af239c40cc8c710314f561118286a7a718fc0ec53d1812e03220d8c3a3073a174c0d853cf816644ba9e6c3fb06c14f2e087815ca79313c42748e3290b722bc46d885b08a14f1e087813ea537025c0715299812e033294bd29925361b7c94b530782fe4c1c2cf53c382fe160c9e1537f87ea4dfa9e2c0e3045a025c135483591b220d29e1c0e3036106660be8198a783025c06553bf830605f4065450d8a1a1cd29dec09701c14eee0e0822d00554ee61fa8410a76f007430d53b58caa114620f8450919b107c03184529183230446653b385da0eea9d8c05102754ebe0df86630c354eb608b85490a2d4eae331806903e14e3e032938ea75323743e453a7a73621ca9d2c85b11b61f1a9d1c01b004203829d0c22b05412396472887d91b221f29cfc425092a011c223539d8c361e04398859e886b107421a539b91b6216a9ccd399273647d40fb91e4a737083c10191d8a733476c90381fd23dd4e5e2c5859d09a54e56033808a954f2a9c54d814b15254e463c09390a7271074311846d08694e46397859ea71f08ac04e80dea71b4e3407d80ed22954e3687d80f522214e2e087813a81a717642028794819f033c00880d2a713139c08147658efe17543b28792a70f05ec1f4814503454e1633f84fb0e4d4e0e1fc877f0eaa1e4a0d7c17f035d4e062e8937ca6ff08ac16882a6a6fb1dfc1fc8794a6f7172c0bd8147034214fe29f93798f7a20029bbccc90f32331a9bacbe30f322f929b9d3731c1e1e6470653738f4e1e74730441b97c61e9c5da414185aa1c7a09ec13d0026050220cc1bd008a18f418f81d68127106c1ce84188123024c00780908f67014422147b1801a1ecc3d853718d0e12a29b7c09b0982033222ec07508b94db63bf87550f26163439a531985a24c629b5c89d0fdb23643f6445d884e1564332845ca6d3100c3cb53678c6211029b2c6330d014d8e0df81f0a6bf06fc9af5361837e19a40f8535f86aa07ca9aec3ff0f214d6e0df865d03e14d6617a83baa6af16ec26b535585da0d8a9a9c051027d4d4608781608f2f1dfc3cb41ed837e07b222bc42708ad4d3e21281bd00a600aa266c637099a110223ec47d26913c1e45788bd91b622f23dcc7b9119d3c167838f050b3d4d3631f805308894d2e44b885888af15442408456a693196c9a247e782220eea3ddc7bb0fcd02860c180a085170a3414583baa68f109c22b5345884e11629a1c6610cd20a8a9a0c42726814cee2e38d108ffb4cec3fe41f58efe07d433186670f2d4d063348458a67f06fc0fa533d821e056a973c5b925cd4cee4768898825b04cc096802aa67308ac1535337884e1172994c17d26514cd61ea8416a66716dc27c84d2a663142c29a532f90ae1f4e46b87d2a64f05f499348b791ae22da417c5b709a51f0e3e1882ea65b237442a532b8cd207ca442c8ed110922263f0889a902b238c40a47bd8f7a2222994c5bf264f0f540cc532587a633fa974c5bf25d14c8e41588d90fe91e463bf8790a643215446e88b0a63f05fc0c180e0a63b08ac151531b8bfa17fc36848c580fe425a3dfc7bf11894c661e98410a62f030c0cc53158382070c1dd4cff845609a2163c2c716360b1467f5313894e167a988c1fd23d94c3e03680e0914b0f7c452530d8f7e1f7c08147f390921f8647187f28f831f043f0530b87ae098a984c0dd03614c1e08b81ae9053238c4145305885210ac2cf53038a1214fa980c0c5039609aa97fc31125f14bf634a8246a5f70bb497cc22b07ae0eea167c1790b66062a163c2c7059e2b523e2c7c5110a14fa97bc199032a0f6409f4d3187c20f7c69848a585ca0d1a36cc63b088d1b5e36b86070db1039e06b914281cb039400c80e6909f1f0c42747af8f5e22942fd4821918e208240ec8ed10394bd6087802aa5e705fc0d848e191c62382978c84725df23b43fe480591422012475c8ed11d54bb61cf8362a5d70f5c13252e982fa031c973c3db03311fe63e087f8a5cb05e4057818d25c7040c970c7f311c61f6a0cbc17d032d4b7e0bc85a70782062a96ec4a509a1) (ReplayFast.packedGroup 6 0x9a2a56c49d29571c6c34054a98c7e0752a53c25503a952960338088a94701140e854a180d20222a4fc06b09160232a4ec3d9293716fc0cb44db8526038a26ac4d50b0e136a46dc29d11b5216e1fe83648a5b192442d45298a5a14a2a4cc62326424c228efd1df227d514e01d84b109e621d4439932d2736515aa10c05f27ce09e4a10526785da0c9a930c66726c547a6119861aa3c322c433851dfa3c2017c8f1926700d249848f4945308be47b424f84950ca247948ef845110ba4cb498488a12209525e9fa8450a7ef4fdc9f351e9a3c2017c8f1926724c201a422f91dd093e12548f291df0c92188c22882192736476c45788dd0ce21ba48f454898c0e1ab204cc689013208d28f0d48923c1523e98484b1291d4c869908670a92b0fdc20b5469a8d24c22997c627012a00ec11e80b9265e10d2a49c4af272552469c9948fa8d213ca933d267093e4982933d48924c2478c24a91d908be499c8f08063273622bc8f291df0c461bfc338548d828a373aa45c61f0dea19c21a8c35102c152262449260a90f214c9cd8062a90b1014a41c5d925e551e62db84d0a7e304bc08c530980764fc2930d261261251e48d254818c5210daa3cd479177536fe6418ca5028a36fa641c149028e320aa3cce1b0292051c6de947919414c5e2988446a6134c5c3bd9308a8e3011c3188444a613477498b946124c246948f1947127de50048f5832d22ee05a4984547f8b1e179a933c64b0caa499aa3ec3d5032d51ee1fb81aaa8f30ff40d5547785de0462a3acd5f029634ca471c8e324be4954101925aa8e716fc0ca5471a3c211848ef546fa7ee114aa36c59509a551ae03488dca8d321dc42b54678ba606b2a32c8af0ce1518e29986d8a8c301ac9a351bd8e9e46f2a2fc06b11ad51762ec81b2a62f478ca2e806b262d51768f19347262d516e25380a09f333e5c7cc859ea8b312c421a5457886a17a4228543f8e121a02930c06724c24e540218047002605740b083fd25e616342c185d30ae2498e3ba8534a4c3478c9ca80470082498458a913f01de4412930c067268e498c933846d24c150ce330845aa74f19243818451274e13d29f8c4b12725498e233846124c54c5e8f2846723c14c261828b94a5fb174c97952f78b720f640cc52e58b720652476c5d10b6e179a471c8e324ba07fc92b48e3840e086492948dd8522236e331936291b319a422d48d78cb6116a463d305287d22b60be92f691570f2c97248a9892650da0fac1bf03e922961e692fc8bd710942f548a18082022244bc065011122563729432912710949f84369883e0da20c5c1790315067e0bd819e834b05ec0d248918b7e4c5a0e4c1b5039106360bc818c831f05e40c7418782f2061a0c4c179031110c620e8430886710742194439883a10e2440c36f1149069e0bd81a6834705ec0d141a182f606820f2c1b703c9114e20f845290a31004984483990a220e2403c851100d1fee42887fa8fc721443f14845914222023e6c8450f991ede44b87b690c3225c4304871918e21c2434c8c710d11f7e46387de90572364415483d91c620f23dac8e30f6921b6471886c907f23b441f483191da20c2114c8d7045121de46b88768fa323743e842eb91b60baa3d6c8db0f5917ee45685fa911f22ac2fd488d915217ea2c0c8950b01210e44885809083224c2c0483f911a160241ec88f0b010e6e421839a904b20fc1cd481190820e6a3dac83d07350bae41282ea84532044114400d8f6a00323d6c7ad00191ede3db800c8c1f183c35754178cc211529f3c05f282d4f4e21393e6a76b06f49e9450d8f0214329d6c42b2759018e03193b4a6e310a49b847b3884a1eca98cc3f52631115e03a8456899b10942665367884a4d9a9afc07326bd4d9632e9364a5cf05f497341198302046239ac7810e6908d60e082348f1f1dfc3c747938efe1e4a3cac77f0f2907be0df81ee895310a4254419382fa064a0cac17d0329066e0be819a83b306f40ec41d7837a075a0e9c1bd03a507560de81d4888710942214449884a1122345c7830d15116e213845a85f3070c17c45178856145a0e8c1bd03a106b60bf81ac836705fc0d941ab82fe06aa222c4250889110621284408ab319942ac540580e65012a0dc06f28351d961ff876481a71dfc069534d884a4d328abc05f00c6455a2f5c4c7088907c6015860b03e109b62f586c084cf099c1d0826c88ff11fc9a254558dbe19c29d5c02101914bee035829b8cc24d1214ac3fb25f507ce03481bf2756198c14a829b03e5514e0349410901b211440654518086511aa27c4a709ad07ce0f9834f869e0eeaa26c047092a4e52a25c1610042038a9b4c5d526d1512604f80e2a88f01a40475445811200440714357837e0d5c33381eea88706fc0f981f1069e0a2a35bc5bf0d6d50460df9410a7cb19949f2487b91c621eaa20c7f3081550fe9c8859f022e145a21bc41d086d50f63248450a65706fc1aa932aa877026c2cf54118cce5042294c5290b3d156621380750ab2116a22cc65b084e01ac22c54398e221a02a1bc047011d50d6314851b0e7922fe46b88bea86708f431384b5283950063189400a86317442f354018a62500241dc8ed10760e6aa17c3f9082d50b631686850e121ac2a15c1bf265550a63b18366a84f010c0474447884a111aa12c27f28471144a10c0d90fae)) (q (ReplayFast.packedGroup 6 0x3e7c4e68fe3054606fc01589691da63b5cae68ecf0f2a276c3c587851dbe1da476d4ed3884a12d47b449699f3e05f44b48ed3016223f27f1cf9f2b96060c0bf80e90302060c78281bf2b8d3e7e7cf95c91da53f7e7778e9907460ed4134859d03020eac2c5818309b2109401581bf05463f5c78295cb1f3e574c7694f9f847208f47cf4f059e0a09e413a8fc09e0b16742c9858b0b323bac13b8f049faf060c0bf80e89ddf3a641d183b504d216740c083ab0b16060c0bf8fdf1d7a3f8c7c78fd7047e1364212802b037e0a8c7d295cb04fe03a47774e9987460ed4134859d0302162c0c18e991fbe3af4aeb8f8f047e3f5c81684d89faf3e3c11f81810306273425984b51fae3f3c212802b037e18147d28445092207ec74055d787460ed413495ceaba73ae47548eb704ea08ecae555cf8302060cae94e999d320e8c1da82690302060cae7823b047a3adcae9c1d5037a180c01555cf87460ed413495ce939b06040c189cd139e00aaae8d5d1096612bc76255d19d9a12d480255cf8302060c4e895c793a600aa816c42513a200aa815cfbd092e403680681f7041a39f2806cf8d040239da7decfbd041e080c7c64fbd9f3607dc7dc4e9987460ed4134818103063b4c74c802b037a3e7c11c89d09d330e8c1da82691d323ef4ae381f71f3d3a662ce81810b16060c0df802b084a180c26c95cf1da63a640ea8f9e9d33109480686030cc608e44e784b12056083c816870f041a1a0424e8e98ab9f162c2ce842509b2573c11d89cf2ba65744aeac20f1d9d57462c5859d084a136411d89cf2ba63b1425795d11d99574e11d8425096a12cc802820f2012574638786fb13ad573e30184252b9e08f44e784b503aa3e52ae6c3a3076a09a475e8181030657340df802b041e180cae7c1d51d6d573675e82031d71572e0c08183138226fc01555c984763adaae3c60303a957160a381a0ab8719a403b94f2ab830c7c0e955bf816a0632adec69f0d4a186aaddc835109556e62de809f012e167c1d28198ab6f169ca9a4155829e055401555b5884a10a426855b3858201fc08355b187fa175c0ab81aeab5f169cad348a387fa054c0d547e38fc6228aad6c2c10106041aad5c19b28c61352ad4c63b28c6111c125c0c303350916125838d0489569e1e580af0319569695d90ed08ca4b1aacfc46108de433a472c5ab0e761e1c47292688a8f151c2cf52698a12148292cc3bf0562567a859d0b324d2082492c55a388060aa63ae85d50f250a9615483a905495686157959f8446091aacec6cb2b2d566e0158613095156662e8959788061e52acac71728021342ac9c66703dd564639d830cab1f0fe4208558d838e0c22ac5c06f03d9562605a8246ab0f156446c8362ab0b20ac185558387f21052ac0c63903a954961e595250e761fec4749566aaff044cabec7310a2d55ee1aa8073267955e61e88414aaef20ec4098242aaeb0fd4ab9c389082955c61e282e506e2071c1848817049555be31c81d2aadb1d7c3c948338f6a20cc1a14823900a208aab5c1dd050155a61ea953891db13f4476484587aa1052416c81b0ff2063a413c3f505aa105a2bfc30d104e20b441d88450afe1482ab3c69b0b5e1e1a40bc82b102d5596365935caac70e4418655618b9e179a2bbc5770a414f360f393ccaabf1edc447555d8d4e1a8430d555b85ae50baaacc2ed0655555e2c784d6aaab18dc2235553906a2002aa8c66303dd553e2dc8196aa9b1b2c20182a32a9701bc153554990b22172aa3c1fb24d955163fd8882aa87098c31c81d6aa5b0f4c168952c868b07741a2554180de00aaa9fc821106d54f618e804f03ad54ee1f983870821204617281dd10222084141553987e60e1c20a55378cca1152a9ac121031554ce2bc84baaa6304d40cb552f8712024aa96c3f5082d54ae08d95298b7251f2a93c2fd0491210642084b6aa4b0f142d480b5024e063aa7bd31b29ed548e32e81eeaa4354740b7551f8952167aa8ec7e10fd5546e02781d0aa330e1c04955178c66074aa8ac5b9264d544e6898e35016a311aa88c1d303a217f40079362aa1f16e40cc550d80ea4d1a9c4c0b301ae0acc0d293892a171f7c40155098c66541e02281d4a8bf122ca2f52f580da4bd2a82d4e70775540e2e88792aa0301c414d54818a365202a7fc63f091a17aa46dc06f11b553f641d8813048d53ee3878680a9f318f40e954f78cae1a02a6dc63f29b5534e02794d2a9eb175c97954f38c7e014ca594325809e18f419281d6a9e3221c29d54ef809a110a98bc47b262d53b631f8053089153ae04d9370a9d308d41dd54e78d1208d2a72c59f29c7044c28b54e1851e0b6aa6fc10f063a04faa6ec31f03ad536e02984468a97152c2a2859ea9b314c43d954d78c62123c2f554d580a652d2a31c05128c517ae02685ea908321c442054d38c66534618e81d688fb01dc23e54cf8c5610d2a2cc62b28b1533638d848f0d011a2e252868aa9970bb41b254c98e360b82a63c253288617f40eb81d50622093414583bb06a607b2129c25306320742a62c24d07754e96327805d005e03e49d28450a987015c9f393a5a74a021a12ec31904b9530643e8842a97f18f40eb54bd85da0fec1b254bb8bfa4d12a5cc3d719fd52de31981d484bb09740e854b58cba18cca59d40326c6075c14a81d4a96318fc0eb54af8752) (q (ReplayFast.packedGroup 6 0x174519940528223cd41b48fa2949b085c7af4a3380c63e32054cf5f0906574c24388550152017402d80591f623d1ca0282171fdd02a67af8239005e120cae895d3090e21540438201042e02a47d88f971fde5014a698f4702ce3c7a054cf5f05860afc1578217040208e424195d12ba6121c42a829b0302060c20f84f310e64e6c22886430c9e02a4212934f1f1a3e84af28f9281533d7c11c82372ba6120c2438855053616742c584d3285a404405487ad9f423feca698f2a815300bc1da83a302fa0eac0b38a330152301c6148c3f0e12104c15194051e9d02a60c0817f0152048c08e843310a61eb45268a550abe1c240ae8f4e9467046c0be8c3502463b6a42ac59d030205f42c5818302fe3b3c74a9027203600bcae88469083e0174af7885504723e6c0de934f09a612848048c35146628d4054802b009e3c9408f87c9010e080410b81671f722bb47fa411fa65a1ec408f843290ab3b3c74a902720365744af7805d08d200bc2ce818102fa162c0c1820d1f3606f49a784d30942402461a8cf5146a00ac02781cb1e4a361c0908127010e215421955ef8302060c2589009269e5722243d5d3090e3ddaaf2c1bf2b99121e2439348abbb1dec74255cd8c5a0ec42cc86850c361ddc3b887349f833d7c10082170ef63ea276bced70d0a3ed638486ac9dd73ed47d68f8d096208e467a4483aba6120c7bb4edf842e3fd2576cedf1e91120eaee8f5f053618b438a848315da12643404aed9d3a0ed41d5865d1cfa0a8c13b877b2bc9120e5768f5f2b9a5774241865d0cb63baa241caed1ebe57341da95dd07560a9c14d87150c5a120c9b18eeb84023ae47e08fb128423baa241c4830d012bb67af83a3076a2bb4131829b0e2a117c0c18181269e18b43bd86810cb6085c7f784651fd557b61518fd6a91318b4a448680abcf00bc01a8ec4ab9b0e8c1da8aed04c60a6c38a95dd03060ed41d5817f01d20a8c24c936495db577414d95e72b9a2bb2af5cf6908ca3dbaae6d31f1ebe57341da83ab054e0a6c38a95eb26b63c12af5cad105862bcaaf4c20d042e3e4aaf3c715098a1aca576d5dd1cc60a6c38a862d1ebe06040c186af0c22184c303802b15da579c73e81ff201a570474255e7abba0a6c31687150d5e181c1da83ab1cd52bb61da83ab15da39ae98f82a726c52bb674e83b5075639f415182771fae399c076900d1d423a242c58599009e39ac29a851b15d9579674283a30756104c37784091a85578e1c2832a806700cc0178eb6abc355b436855dfaba63ddaaeed5d31eee1dbc14d870b0d0a164c1d587932bb7195c36855d9812a508a802d5d908e211cc80255d99d2211b474455d7816a2b42ae9cf5f043639caae8c0fd01ee3b32ae6c0f101ee3aa2a10c09501da5082229c05d08a5572e0c0817d009e04eaae3c685275d53460fe8f8ea83306040bf855102b9498e02e805b00b23f4c7d2932b1e79405610e82151f9653447c74fdf8c6e123426284449f3f06040c194189e5b09fc6a94f238f163862788c3b50756060c0bf86570cba0a8c0744edb8b1616649318e149d33181c35a4d058e2a1a0214dc29b1ebd273607d84b115ad0a6e14d8f7c92d3025407680b885370e8c1da826912d23a644e68e731db6011c7b4858b0b3a011c26c8043008a08f425a8d0505363c8c07d8ad6853712d42c5859d09b20e8c1d8849b053633d478f84631e4a1dd4197877b1e593416788849b053633d46828f6f08c63dda788cd05008a3ef446d938d15ad3416023804500861dd40be8bff0746162c1d88599065e14d466c81271a093b6e7318047008a010c7cf8eb7041e3b3c3ba8ead1d6e3b141d1858b0762166476d832f0a6a3f7a4e6ceb31d3225a41d183b504d23c4480a89cd2b8e086c98f8efeab8f086cae3900900a657261068f9aab8f03dc232932e939b273410d901aa05b12d42388434939b03dc2ce858b0cc24d1422f847909b2273498f823d1dee12d456b49cd81ee4cbc4e650159e224054259821b204d3c461068f10a02b03dc11e83a3076a09a42ce858b09ae2b5a796c58b0b3a13640be85990a6a405466c8bff1a0a1cec0938f2ca02b12d4ae88feb202a3c7438783051f8b1a4c6714f11a05a01ec806823d12d20e8c1da82690b3a06042c5859903064d3c027863309b2085cae395c10a6a08047d68f111f8a12d428d8d04ab8f08047d4502d842e3a6432b80f712d20e8c1da82690302060c46d93632806571c9a79517205a1b149b2838508be3bcc7f5932f896a4cbaae3c77b1f2540b600b83a30762013c3199517275e40b43a0832aa05b0ec42cc9411205922ee45d934b086940b6ae087349fc703841534fdf8a360c1c66e4eef9dde014c0238e769ddf3a240228f949d330ed41d58e99263e0a9a76fc35527d93b4e0c0817f02da059c7c98f3506aa056a74cce991da63b7c7774f0f80a23c3a777ce77201a086c9b1865d1f353b7e7698e99201a083410793630cba3a52769ceb30b1616744b4804709b20e8c1da82691d323e7c0238edf1da63e5276fc047041e07dc68184b520124d6c7d64e998b1616740c18181269e13644b4804507460ed41348e991cc6080475c93630cba086c7674e99847a3a64769c4b51a053a6674482011f5a4d8c32e89cd843640224b4c3a3076a09a4ae78e9907460ed413481810b260eac0c18eef1fbe) (ReplayFast.packedGroup 6 0x9b614d826d090e198c2f48705204e2154a014705806609b42f484870cc63d7c14d94030e0a18e402281d704320e147f947058bd23d7c10791e28bd300cc13681bf0f8e21cc47285e908ce11b480045e991ca21cc13684870cc64d8c1378f5f0bd203ec35c8033037e1f1c0ed870520021eb4324805f2bb11c160c1818104da06fc382802b1ebe17a407d859d0b1600cc3e384d30962242a382cf5f10e61c0c14d826d006606fc3e384870cc6500c42a85e901f6523c38248e59ebe21cc1368033037e06040c184270056011443ac20f1ead1c16022870490e70a6c136859d0b1600cc0df87c709a6121c331940310aa3d7c2f480fb201212c458f48558cc61a142c983ab10a917a613684870cc60a6c34285930756500c2f48ecf10ab1c24af045e99ebe09b424388db1d5203d401981bf0302060c2f48045122200aa2f4c20f1d6d121e7b9803304da0ed41d5818302fe121c0228f9f1fc64d8a243cf5f006609b42f48487037e1f1c1da83a304c616742c584d31a061c1425888728e0b40241078f94890f08dc0548705037e1f1c243885508da3b3c11c8f9a90ab06fc3e3848710aa21ceaea8eb690ab03ec11c84b11f363e84a348a548e0b3b3411c91e2890f121c76245e9876a0eac136865d1cd5122e3b18364800b12c40024483824a239223fc1231e1510ce7ab820b1ec509b624183b504da3d7c14d83ab054210cc7828fbd0d0a502a219cf5f0bd20eac1da82a108660e8c1368263006605f4245860d137e25ac11c80b51f2e277c23f939689173d7c219826d00661f1c245845f1f7a16742c9858b0b324d2438247c78302060c21280470055122e7af85e9076a10cc1d1826d04c600cc2ce85930b1616642698fbd0f8e122c382c7051f611f1e7de859d0b26162c2cc93491dd61c160fb8f988bd309b42f48f5e886709b47af84330bd33ae40fb8eb688670eac1da84830542167421983a304da098c7b980331ebe0a6c2c587050f8e134c2f488550472273242ac0fb1f1a455c7738655012a09d4a1147c787560ed415087050302060c0238f9f0056184c3e38f0528123ef23e3d02b13b91c160c0818308c217a40238f9f0056184c38294091e0a27822f4cf951dee3eb411c827519a1120e1368f5f090617a47de470587460ec422f84672aaa3e6c2978531047240d4792832f060e270a2f4c29b07460ed41368263006618b4788942d0e124e5c24b868089070ed41d595ec8867120c1d183b504da098c14d859d0b1610942698f5f07563f5c21982a2890f08e47ca448387460ed41368263053616742c5842509a63d7c1d582a113c63c14219d42d1f7909b67b9818303024d3c2ce858b09a606f40198045005609b47af8eb3030606040de804500564d3c7b484b108c228d47ad8203093e3dda136c4271edd02a602295ce8067120c0198e911ebe574c2438855042e1dec7f9403384da02a40c0818300664d3caf340a984da121c2198ec908d23d7c24195d1015212ac14d95d310aa18b42f4864f1dad17a602e84510402083410b88631d723adc76087cd29a650140438ead02ce3ac2219c26d015212ac7af95d30906121c42a829b096210cc80084690e0a50b4100820d042e3eb42f48f948e0b3d7cae98483090e215405484b108661c14136900108d20a6c1da83a304c61f1c3848201042e3eb42f4cfeb29a650142f447c787460ed413181bd030205f40c18c4714e200ac02781cb1e3a366c0908bd68e0b1c147af443384da3d7c24180a90956574c243885505360ed40c083a302fa060c9a78263285a10cca8986f1041a3e82219c18303024d3c2ce85930b16166421984ab285a0eac2c98795030606049a7817d08d21f1c11c80b51f4231243c5900d2bd250447d147c78cfe33da136c0a91ebe0ed40c083a30306398c07d84b11d124d3c1318e7704722b62054c29b1ebe574c241848710aa16740c0858b030602a473187c71cee4d3c2698e8910e609b2002c461007613cca298875000a1f4405c48738e121c1471a426d9d1a118401d80fb030605fc74e86f10c9e508452a8e6710ea21cc074932d117a09bc13684348f8f3d7c0548e63090e3a34ae9848310aa0ed41d185930b32071411c8263041640347429405282239bc2ad8ea50a72343a054cf5f090e16740c085930b1616640c180a908d211bc800934f086708347cc40a99ebe120cae9848710aa02a410b877b1d8102a67af820d015200bc7af84832ba2574c24388550b3a0ed40c083a30b26162c2cc81830866098c7cc805d042e4034af48a33037e5014a0888631e6a156c7d187cd0a72021c4ea8d071da600ac787939688673d7c24195d3090e215421982170ef63fba219c4831ebe5744219885f10ee1f1a3d6d0110f5a3bda3e3c70509e510ce24180a91ebe5744ae9848710aa085c21947ad91b63eb2219c77b086517a68088f1d1e86059c9d2443380ba060c0c0934f005e3fac1008fa90f5a1f2443a80870866215c3e989691de6236c52a8ffa8867060c0c0934f1fd605fc21a84330bd2146422995cb0a6e3c640ae81671e7d1eb69969456815300bc7af84832ba20a6cae9848710aa18b42ce81810b16060c11b823901521f243e387cb265a4e6c43b8a4d14664d3c269942d030606049a787ad14ab1bc427947ada0221eb47fd94812b824102519c59d0b26162c2cc8f991f26)))) (q (q (ReplayFast.packedGroup 6 0x17ce2f98fdb042a3e3a2f9c21b2b9103663428875076216642f4866311ca4d7c3e6821b041a406c77f8f491f36107c02e80f10c7207240198ecf003e003c0178095275e075c0ea831d063e08dc792873502ce042c1ab826f01b21f543eb87d10f62217c3e589690be633dc04384ab2012117c9a647cd90ea23945268f3d1fa63f6c93182150c923e3c22886390392218c019826d1d7a1f34007802f010e40540b38f1491cb239410e821b1f95239676f8fda90eb1dbc43a80a91ce619747e0487590ea0724019800f296e18b40eb801f0ef606f431683a3076216643ba87350656186c350829b0ada572a0e4c04b039121d605488751d0239dc054820b2bb921d643a8f8f0ef657a243ac211041a1dec7e54855876a0eac1ab954b282120260298e6e805b00b47be47ad91821cf2219c7ad08663ae23d6ce850f5a3a52016c0a907460ec442a8ea10c7239bc12b804f03a60cac3ba880913be00b2404c8091d2a39f41038e84805b1674756858b1d4239bc029804b09a600b4007804f04ae071442a80a911ba3a9473188751fe60874813487590ea3bfc10e8ef290eb21d42ce858b09a605f402b88e51fea3b3c8048f25012a12c420e846f02da291c61d8087023e1f22472c8750b3a162c269817d043a23947604e6390ea00b47488eef1cc63a742588e950dd24014a484ea584ae1c5c3594ea190aa02a41d1859307560ec45198ec51cee3a143d68e950e2e1dbc3ba8ed30f2e3a941948ea11d3a1e2c1818d9c9d8b3ab405488551466164c1d58ec91d723fcc38b876f1da63ffc3cb8ec51ff53b2675680a910aa28cc2c983ab042210cc8f187170ede3b4c3cb8fa31f423b163c586ed1ca928ce7648e771cfa07e474248559d5a02a442a877b1d8921562ce858b030605fc73782570096003c02984d30d66215416a8a328e0b01443824ec59d8a39ca3dcc7b928693b4e331829128193b360548e729d5b02a473987191d9a18e47378257009e074c170838907460ec419587751ec608747bb480990123ab2766cec50ef612641308ec99d9208441028f8c9d933ea40fd8f929d8b3d5c10a8f769d733fd410a8f92886708742194ead9fea08247d44809843a08147dc47ad8426087473b44339d2a08447cd42618e2e197414d41c98c7209840ea40a98152202438b81c90cba127c14d41c98f5a3d6a054c7ad1eb601a40e48f5f006602a421947ad83923d8c0ff81f90f5920260e48f631eee084c10c87ad9eae0c1c7af448784fe51d463641c98392121c3d6806900ce3ce479e82030ef63d223d6c487039200cc020808f1f3e02a424f8ead26be3cd479e820f1e9102a613080a8890f0c1c0e4818102fe3cc4033815b06aa3d5c3bd8eb8860f011473741c9890e00b402380450082010c76285ff0c0e1eb411b86a11d663d5c7b4862b1d123dcc2588307039220249a594cf2612117c3408f76860f3c2c18387791f091eb6243800f00823b143038045008e3a24764859d0b161eb2764c03307461c5c42a88271d913b16243800f0082011c2ce83a30b16060c0bf8ec51d12134c7668855104e28ce7b980df14653b362ce80470b16010474487ac9d8b121c00780451d8a3b34a96936301223d5c24f8eb89d9b024422f800f008200cc42a82df04de3acc244849f09363dbc7bb931f1ee601843248ee301de5762762c487008201140078ec510aa3b32762d52d0122127c762838703d93b362fe8091090e010402386ad09364e5a243c48701113b269b18ec49d6f04ec19749dd8302060c308861300551eb626986b2890f024422f8eb7112e3a2403487ad076a0eac7628717090e0aac16d825b1ee601ac03489dd1d6603bc7714ec59eae3ae67ad81fd1eed3ade3d6808900d21dec7564eb18a72357a756cfbd1fb653447d247ad8c7239bc0ea8261006601a43bd87ac9d53197c36a4e8d8c0e1aba744c49b012139be12b95809cd718f4a6e4e678ef60caa4dfc633295525ae4b580af137d361e1da83a302fa060c06580cf0096099267bc46508a133460c08183037e01dc0154c35852603924efc28f13bd301e039835503d92bb62e681a493bf060c0bf8c0690ab060c0bf89df10aa2bb41478c0780de03a2576c9df10aa1c5c5768e731eee08247ad4aed80ca4c7a42ac9df10aa0ed41d5803300de0a8c0bf80e4949b3f6c2358fd293bf21544ef87190e2a09b45768a4d0066003c0488e731eee11c410d8fdf1f9d2bb61d585930f2a0ed415384ff161a3e047718aed04f23d7a576caf10f462bd2526c3b507560a9c7af8ee31d663e047bb820328423d6c4ea8f6e93bf277c7b94a3382fa3b8c75980ef11c9277e42a83ab0b261e547718eb301de2c343ce8b2e93bb3b8c7598f6f1f023d6c04a864f00be50924eac07726c1273640c884c91cb2adc56c80b5163d21d643a88e501d603bc74848e59cc603cc76648759cce3aa407c8efc90e7119c9d348558e121c3401995df00d21eb67af8f7704063d6a382c18102fa4fea2f4c5e91f4a086c7dc45e9840208247ed4487803a007c32b95cc858718b432b943e853718b4340426d80663d7c75980ed01ee3b8c0328e72806700cc14d804504da21d47af429b811200ca136cf7704da00cc7af829b076a0e8c1d5862d0e2a127434086570cba3e7c15180451fae098c78283b507560a8c66883a307560b0c15f84171a85) (ReplayFast.packedGroup 6 0x5156115934ea8a70f841f18c70998f035c66341f583ea01bca41544b86ea102aa0fc5fd283d50fe0518e94a85b198ca12c07326c5508e1ba8dd0a8333a843af9008a8171e9c5415409875e0e841da91e8a7f7036c01553f3835e4c1c0b04ddb9752376c0a38c8aa7cb05248d453bd85e21cd23dcc7b91e394ede194832b276b013c0ea4a8599d60ddc5ba4a8395062a1430d536d85e21d049b653698eba4da27cdc2ef005519f635581cd0cfa1d147cd53a78e8a1df29d2c3d725f24c54178861a890f121c6fc515d83ba457219fc281067e067a813c5ab11c21e1a243ce531b323fec243936105b2409a9cbc5bf03354e363f08f9ea04f4d8498f8385204d4e26095802aa6c31dcc73e534f854649c415344a7894a129c11a5339a66e12828f9d23723c607f48f9526f832e49bc0cc51e9a62a47a41dd532f87c60f7c645531f85760b1466a5317809652da97fc06f282149c60379402a4df012406652638332065c0249298a493350415b91431a8236dcac581dd056e47ba91dc67f0e39458e0ee9140890f121c6fc4ff3a4de1e149384487890e3fcc38682570e2e0b4c06980e52002458c1ff9167a27e453410a81fd20b23fd48a051638ee61e428abd38d221248140779142a06303e48844ff3a0623fca815c7cd0c3600940714ff38d1a0e140698ff32056100c99c4ff38efe0394201822b1fe655349de50418efe176420292f31f624c54012809d0c3640e617883baa0631b2c1c2902b8596409e804900ca037035c0d2400b801604a2806c0e5228640066b080d7196d3ec60d792f300da038a7c2c0890941121e33f8fb105960e1436e8f852412400438e80d301ca491c8a7900d0eba0d5c19891f7090e46ca806d23f248e191426e83c306da117c3c8878f07520f742c1840b109221343f087df204e492431084810ce240ac91750019f620e143899551247247dc91f9009186a07f48a791e701de095488a4f858cfe0b2c3c29001201a0eac2c987930eda3e12806c67f1f620b2c1e186dd06da117c806871d01a6039480d83a907ba102c424884d0fc21f7c818876d06ae490c926915323f61914731827f206b22bc45e8e76a063137422f878f0b06409c921924d22a612047319233205722bc9cd93e6a04f0f5c18f832104d6065c0518e95020e01fc5a4501b8efe40443c8876d06ae47ec92181fd23d54056978840aa01b19fc7d88713201940461eb8311298940361c29551201230d43bc91fb2476490c8a981fd01de47ac12a9116a01317642028ea1035e4bcc3ae806d289540160108160a0033ec41c2871f2aa2483418f93989fff019419a4ffb9fc637e27fac06903d93fce11583d7005a4bfc1314fef86220eea3cbc5d9080a1e5a09ac13503353fae367861a9fc71e9c7284ee78b7a3b9a7cac69b1f293f6e117868a9faf172c0d24fd387c606927e7c7e11d013f2e1ed80c704d13f0606b8fbd828a067a7dcc6cd0d153ec636582d30e3d3eb61fe83ba9f53012ca534f1187b23c427d2c14b1f47172c0d14fa18b2a13427cfc5b32b4d3e6e21d86409f33186c7cb81e906c51ce639c88589f2f1d643b0861a9f2b02cc123485b85da216a7c7c0a301fd3e361ec81969f030f5c16981cd045609927bbc0b32b653dce36286c90c353da62df95aa9eb71c6caca4f4f87da4e227a4c46128a53d1e24e944690e703d44394f4382fa56e279ec4292b351ade00886b69dbf1d1c76f4f398b864c0a731c6451cc533de02e8cf689070f242414f358b965712795c0ed265d0d461e3953485d718c4a66403980725162114c11506a106ee0dd82ea837306e41144eeb87963baa74ac3cf1d293c9601f94ce9e3f01d4a0c4f1d807a520278ac3cd2acd3c462de95309e1f014498b425d80960972782c42727c93bfe02493f286d301841b44efd87ee4bf2360c6e50c9e09e434186c0912305f4448485182fe2142668c42719a13bde02994a89de7125ca3848d980ee2362777c05327693bae2d895be9dcf065c0cc809702593b7e17681352bc53b6e2d58123079e062a76bc4d109aa165405185350236061a769c7590ec256f2767c5d107fe1e4a766c3bf058a102a764c5bf2b513b162d695a69d0316c47404ec18b12066a75ec75f06c93ae636580d28a7f14fc0d14eb1834a542c0824ead8b96051c0d148ab859222aa752c5d30bcd3a862ec84050f253a7615182a7012e550274ac5b303193a4627481029d0b0fe46f24e818162063273ec4030d961e42453c75b114d0d2e20285d901a61e4c36388a6866b1014a2e42b187be0ac4111840b07360cd4140434986960e441a44e778d061afa12fc63904be0752731c61f28a9116624b84589b0b01a44544d0580ce4d42559cab31a0a086c104915c9a0b459c10091629567417482f820320c9293615b83ef050d17a60c081830bd1215613f8854948f13143564a2b80da0592472c409145521d66c187991b09218e35480ca90ab0d0469947d78c5a34123eac06f27791f3600f93b68f97164c1d587948be717cc54c8123156517ce0938125152117a60de804b005511e6311843481b311e4262934c805b3df401688751d9a17a42f981c9006601dc43a8ecd0be6072401988e50bd201bc03983b50b260eac2cc87cb0436406c7a48eff01b2215415390310ab640e413c8eb08f9721d476685e90be6072401980730f99)) (q (ReplayFast.packedGroup 6 0x51c83f537584ae47da3abc98b0eae37e282bc3cf059d1d5e1c49056837314443ab8741277900360dc800ca0af024c20883f707e60b5cafe937503b607bcac9958b03da3fd432e807320ae4ddc06b95fea6eb10441f982d72bfa0b5c20883f726ea4ddcaff961b81ae458a9bac2d708220fcc06a96011ae20774804837926e942463a78149212110464c584111bf158662c48f8caba74d7c93881aaa88b4bbc0cf4f5f88c6438a208c389263210424efc2ed06c110464c589df08220e247af8411288a0e14ae9538f80fe41fa7afcd41056e326c06b83d71ec249247af914305da0eec5da938f11893ffe0338ffeac2f13a425d5615856e077485a561391d21e1a865c2510775432686587852191218e4318262ac2306bc03692f2ac1f02244508043032558362c681aeabeb47bc8a1827f2415459694d81aaa1fb417c87e80f922c957467e68e8704323a5a7e6ce831f9a08747ee504da0be413407790c4aa630b8c3da44119316277c1eb84111bf14046020808a93bf5744a22898b07120e146a081db03da562c03981ab1936035c77289df202254c2a22d5d1070a5112760c3d72022095418e8ec0a88b57444c583891a8236dc0ee8bb500fe4254a228c9b2c12035c8a05445a88a52940338011002657d40b05065a0b641841099064a0af415c804960b867a4552b04c0650112004406f560780ca4a6ab02cb5d19820de40a491c0a7db46a484c93ed2949580e74a92e101fd58063cc8e50abff35bc3cc8d70abfb37843cc8de2abf757ec108820523b157ee84a81f92125579eaf38207040a4282af3d1f5043a4252a90c3cf2a420b3aae8d5d12bcd57e618a83baabef20c43f853c5a81a4f12afac5d71f6151160d5913b80ca511282bd0572272087489d55f386f240228fdc78523f557c610991d8abdf07741bc90b693bf277c77155ed80de01cc89a55e985da1d7c1b155e7931637e23cac6b90f29379e0408de6abcb019c0b055e387e61052af0d5512b261e42aefc87b0fd557760098160abb307a415146bf8bb21afaaeac2a70542198c0349402aba707b4ac58073035557461eb8414ab9f006406555cd80860cb2ae5c8310fd1262e203898aaa9b100caa64fe38ebe3a824c5c98b1fc5572620092f89f031a9c7c0498b8f3a262aa2bc0c104c5262ea2b898aab8b1d8c0ab8364ab8305141a3498b8f3a262a09ac5bd026956fe2e69386a8cb1ebca3255b9801e07b2aabc2ed29020a543c09556ab570a041cb83429317394c4c582fb021a0244072900120b256a603f80831781566e03f9098a8af0b4ca2b8e52984b2d241bb8c24ab2b0bbc19455819032200aab3cc6320363352aabc2ed052a0fec3c18f98aa9b1b3c36693a4aa971ae49ae55418d52099a1a5c0d30d860d2a92cc4e32b59273676689cd24b10cfe06b833eaa6b07141944dd9a8823a0235dcd6703ba37620fac4050bb207d2113c2270d760a1aa98d1672a464502a89c3a904d553761e08e80a9a3132c38f54cf838a0cb2a66c1c31f3553161ba8a0ca957100c2ec80d305264bcaa54c5832aad529e1699456a9231e746b8548f89ba0412a41c783045e0eeaa40c3d7039a1d14194433f82f64bbc40e833f1075406e2e6901aa8eb1e7472947f980ca0232158c3c30fe21f843fc881d10920ac2a38cd251f3e3152663c7a7198e35ba9cbc0c7272d2fde5fb80d718194c3698688029037040c3e0c7c1103551a68208e4aa8bb0b64391545998c63e7c5fb53fb99aa3e7c6064a85950a33aa978d2f103454f96171883aa6730fb40d2524d83020bbc97c524785020d361cb834ca48703749fd424b8262092a820c0d707da3f5a81ac10d1bf140268a2958b23e13dee0578f9f24b23c1e40c87f69cc7039480091449caf035419a4a859f3e30924c5c0d3080a176419b8a849313034c361898b13120d2a086c10d1ca636642438fe3044a395c80080e50cfe45348a28e6322aa159c0af9135067a0e045d44e638eb607bc10391409caf394c6cc84871fc6043411290089a3f1ca43dc4bcba5e6025c7d84a858d8e1b0c1eb84050bb205fc9798fb12082025c1eb86a7039a09aa395d38d0ffd1afe1dd8337a5e602747d842c5825604c4015422587fe0bb433f936d26ba1d7c9d387650d861b1c750836306ca1f349d7802902b906ee77b8326821b3f8c72984871b320b1408682ad0d963ae49ae932f078623a44279423081504361698e7d0eb61b2cacb85831d724d74997936908064db433f826f0dba0f0c22f8331150a1dac2b6810d03761e1411283370d3e1a943e694030d7e4edc1d082ab01c2008c01295bc8d7f1a9434f87cd03860ebcade82ab004a038219bcbcb1b8e38f41bb93e4844b1c7427d849b179601fc85141bba48649348db81bb0f0e16ac5ed8cbf028e395a0ddc645206a398a086c2d3055a09bc36e83c308be12ac78a869b0166347c08686bf06520f6406794232215043690c9247236648fc11286450c4219c419b872b021a06ec4574d1f85a60ab413786dd08be0b8c17782250e321afc1968d1f0276003c02180512671347e1d7839f033249bc00c809728060aaa35fc30703924124889821d221508969238f7b247e53f432286210ce2089478386be950b347c6758c63150a052c8d442c58d9619fc39294571a220b1424d91ff240e087484b54579cfa1d6c365935d0806) (q (ReplayFast.packedGroup 6 0xde418bc8010fda05ba09ac10d07b2588c0be87371ac20c5c253877f07f2563c98a82ad0e1a1c64800937d0f22160c2c7872d2c8a088c09a89b32c9632b434f963c826b088c0be83d90efe4c54346873707da1e5446f8769014602cc09a86350eb61a7c44984d2894f04341ec9623094e32da31ace390b560f343c344a7821a0f64b1187371ac20c5c3469645094e279c05181350166035c11182b32bc618d435d82ed07e627a4401880110421ef414081db06c6277c3a5872d02861d8c3b08c250b7e1a7c0cd87cd279530967218e391c7a173498146bb81ae088c15995e31a321ffc40183cd11c220843c382810b561aea4f3c0d704460accaf18769879a091c409881925de239c0d285730f0d129eaf1873717ca2d741e6901b0e8e1ffc8138bda862f104408683d92c4605f44f380a3026a1da43bf83f92c8a02cc6128cad0b7e066c18b83bb094e135c26c84fb1d9130964f3810d07b2588c6b0841101461da43bf83f92b1e0ab4b2280b3044640040be87950fb22f5471985bf198e066c27d831709ae293625383ba8ed304341ec9623196e279c52680b31ac2088c612810d17aa028c06b83d92c46578c73182ed07e627a440187df10420a0414381db0d720d8c3b4871d09ba01fc0824e6381ae346440188010fbe208441a82870d72371c663867f1bcf13ec38e4dc79bce371a68cd01b1f82378a663c07f291e3da2526cc25021a35845ea83d92c46578c4f384111a4e104408683d92c46559c4008835100620843ef87ff11c2028c09a8d190b56318c06b873702fa01fc08284dd198e379c67582ed1cc60a0452681db0d720d8c3b4871c9cc713740518221071a0eec3c385890b3612cc26b8d089bcf05140ee83792b55331e1f98ceb03ba57ca612c2b71ac1279e04982ad021a35841ec9623184a1d0404982ad082204346b083d92c4605f43bf83f905524c548008bd513ce088c66389b32c7a1b0c9ae95e102be322c0ee9604998f1e543ec8bf693cf318c4f39468984b578c5ea8cb701ae279c4f44bf780fe03fa4f4d01b1ca5279e03f950b01fd262e021813a93130aec1598cf0914b033c88a441b9e0e091a167c1db06c5043662282cf1ac20f84208931f078205e40869645015e088c7cf8f7b114a20ec3fb879d0f0a0b8c40c920d222e106c12081c5065a3bfc8a989e71ca50b3e1678df8914b0f2c3f88813030e262c120441b87960ca419581c502362fda167c41b07a204342088989114a0bb4194832b038a046cb2083cf13d20b3c3fb88191fc6590c0578c0d84460902452c41b13120f440869645044602bc1e584112c8205e47cf87f10fee206412088a5038a378419483e727c927a6ac193769313106c1e8810d13120fdc20982ad13d20bb4194832b038a046cb2283cb015e088c5fbd63f030d27a61e8841b13120fdc20982ad021a05e41e79645015e088c7cf87f10fee206412081c506520b8c41d83e71ba1262e08d94ce93130f440868411082a54e41d383f92c720ca419593b703ba071402785fd0cf22fdc0f79009112e450220dc3d1131610449fd87f50fda2e1c1e8810d0656046c20a953907ee34dc638814506f201fc0b742b187ce20ea086d163021a30c415887a718a90ac6086916305f630c41588789206a1d143a3841b055215c220dc98907fe309473142b198621e7462b410da2c61cdc2089659021a0b74606964123fe0ac48a189e9015e44249e88049008245e484b816d083527a667887a71a490ac606a80d7290a331c64d410da2c65964086964504460acc05789e70f1205e417d8f9f206a580c3f8881d13d20f8415882872a9637424f4cde71769279e06a9485200104363c4841105f635044f389e9170e335498f810d015e3534040874506964004b015659a2c6595ea3a8df8acab33c4b29c79d1a4d3c962578f24aca30fdc979564f89de041ab26c7f50fda05c2b25c3cd1e2a4f5c7ca56498bae055c0d9564787ce0fbc6f1479587da4bbc40e81a5050e17043ca433fa5de0cfc80d8de2ac8b10446885377ac86578cb2093772c8a315c3cc8c54ac8b088c0578f9f0fe21fdc97788192036229473056439a4e1e646925641857a0acc692563f9e0e09025fbc0d717ee0acc6314d6f842649b2606cc0d19aa35bc9fd85b3079e1a54b09c7fb2c25458e1e8962322c5582e0579602abc70fb41f78cc8a2c70f44af183d12b06458aaf6cc57015e349aaf3d0b72156084c85d516381ca104480095e72c72458c0f69593228a582caf6563d8e8a186c45386c70f21579e69b8d7107d635c463893fb280e2bb2804d5e7242e40241049098ac771fdc40c8244ac732a146f18c8b28b31fc41f792ef20352fde5fb80d728b2318c1e787f7015e088cb1bc819048158ceaf3909923e2082490b562b856e0b0466a55cf8a12172c29f551daa3a05daaa3c5ad2c65383616582cd1c19497645080412b9d494e929925d2a8e431a929d62b0412085492948b3916e22cab1ac5ad078258ce091818aac6307f48f8562f85960adc6a0562d80fe5852865c3d70622432ab15d0ad03fa42d2b14c12324d1515e1eb81cb28ad589e30586110da1589600b80290275588e1fb8414ac43198c369498b874e10523abc01903d910464c584110eae0fd46fc561f879e3a02b0ec2170436080493b55ff81ca44d23abc98b08221d5c1fc8df8abfb) (ReplayFast.packedGroup 6 0x8400980caabdb00840654e91857a3a42813c5c9204d578e34687370f0d376615d8dd898970494625556d872e0b8cab6430d824e0c32369c5fd0da557761e98416ab8b0f7c1f28de2ab77051c0b95585ab0a2092ad9c127220156ae32d861aab530e7c1b2559781aa56461fe9648aaf320ac41241db87d220c49778343033e076c06a82a0984b30943fa476182fe1dfc20285d9290a034c15481af2c22058408a83bb052f0a5c3b04e578722050c72b8286aadb0d8c0ed8282aacf1cdc3be554b83ce0a82a9ac2652a17012ca73c63303ad143617a873f0a1952fe02281d685130b04b05428585120e4c142515b8422456a440d4bf1101533e0939590a97f56ec20554b1878e16b4093818aa923010c09c4fa587d23e92a2ec3c928ba3e7aa47c0af2c763e7aa34c0532961517609093fb8fea20ac18453ed8296172c1a3955303454ea616a93b886eb0dd46bb837b1b6d0dd61b883751b010c36991830ca6c3004c00d80888e871d0c30d531f8b660f3cb098e94a493012ca5f5035ac62485a7f5c04b00920c9a764c0f3212d383e091906a8d9b1b347f54e07944a57740664cc9801e04ea576d38b20992a16195804f06511f5615387d50545289600c800f019927360128017019114fe2e683f10345122e1f88aec821b04342458ffa88235214200853f082d043608684111d72394c3ce8df909170e2424544878802121a3f9c5bb09b2165429a448ba7f6122c7fd453f8526034a245c411021a3ae49fd9656890f583c06e8067035510463f98ffb090e0e1408684872aca1fcc086848707f60bb42088e530916517408682ed07f60f640be90091e22394c20883f10b9a0fec17693a9150e28943ce900d1c020ca49db8633274e1d2c3b1853f1c0d122ea2e965527521e742e683f118623e7c3f892ef1d5a068c703814309151fce086848707f60f441c18414890f121c9f68ffa890f37443f98f1127da40d408682fb139a1e24365848726d215c24e6d03506da4fb42089249150a33241b682fb07d2383c766884710964bbc3f693a9028a56fc4e681749c1f2ed47648e0f028a56fc40087ed02e92a16086841119e2318cb2a83c3265e102c365884725de4c7a3f9d3ed206a0db4208936119d636dc542932f0fe63b329b0d03527da04349b084112caa33249d483e9291e56fc72953ed871240d6a3493ed0f120bec81a9423012256a484c531f87d2565c2ea931ea91f1ffc97787e1108e3e7c5a48c3106ee3b32a34c10d27da100cabc53eda7f64fb4664ccc928bb1e7464d53eda7f64fb46f1879d1b6d4fb6a1193a9028a01fc9f65423a84636dc1bc8bb4a7f704341e883f508294f9603982aaa7af0de48d453c9a79239429e8cea30f0a3a6a9e6c231017a516a9d4cbb50f3a2f929c4c7df2b654ddeb008e52a63f3e94725524985960b046784cc182920514660520daa16067a8b1c7ed1001454e25184d882a7054c9e641cf8262073c196512780e60a92512ca250f3a2a2a543ca230f3a2a1a88bc1c1037e0a8a87ed553068541361938cc703a940e631c86aea04f1d3c3c6500d85da1d143a08f98a0131e0c9d4414d82a605340154fad8f0240e277fc2c1059a349271cc2a705420cfe3319402821b04341c28e3908220b642088e39067e1e24086962b05f63bfa7bdd0a1212a07f48494f69801e038a77fc9cd212e121c04849cd890e56a219fc411021a58ac7b483d126e60f6418c82d9067e4424af68eff13993da6208962b067e38e416c910926e659540578f691dfe394a7b4c41105b20434b1582fb212e2734048831d090e064c3ce8c309dff03ac3ce92488ec30274a73433f81460cfc7b48f7b082258ac16c87610b7e058c77f90969ef7160c1fb8bca9ed338e4208810d2c564dcc16c87611f1a0c744e68eff9ca61e74764c07f1769273684b80911fea19fc9cc476188221d84b2a810d05b2591cb1580a306da033c73190971d92483477f868d0996273490280f324913bfe3c292089d930c7c3bb91db042a481a731c8a1008200640644761a922350235fc07f17510cfe208810d2c560db471c93730ec2514cb2a83bf1d9a211c97786bf04460cfc71ec79d19911d866a08cf11c1e326cb23901b01ae1d8271cc3890219371e82690fd01d603cc893424b8b7e0f641254d718a26167a29fc509028e14fa68cc801184b1fb40b946b79e220f640be85bf11221adc9c48f8c93cf0ff4ae249b38e6e54d235fcc711ae22e1cadf8d36826b0ffcab6410d826a26cc4f38411021a309435f86bb05b2508c8ff46bf82fa0f643bf840505da1afa663c3270c7a0caa612c13508221aec16c900c93d31acc90449e79ca61e744d9c1351bf126261e6824711274f5c3c3476985da3eb23b0c2230d761ffc40188150fbe2084081828709ba1ae4a2e868d079a091a396c39b20351c3639b874b0ef91aee98f89891a8104d6049841105b604341ec95830269129e1bc9138873720141cd41c5865218e49db4135826a2f540e2810d07b2588c208841518e20e9c1f993b7191617f40ee837903de47c20e2c10d07b2105425380d7021a0f64b1195e32c8a088c09a84112c562f541d383f3065234640e287ff100620041e68815104220d431a82411b8e028c99444a7826a2f546b885cd021a0f6403f84a7082918d6059869b0489129e1d383f3065634dc08d8145270e))))) (q (q (q (ReplayFast.packedGroup 6 0x21ca0d3c3e9034d56de1ea96229f7308cc7dc4edf87b23b7a28ac3c72b6d0bde17b8514ac330ed4016868d074609a208fc41d023d20461f388109d3b445c74e558780ea561a7f7c17d063a58647f7569d87b20b14a66832ead370e741b241f1837e07c2b4cc5c50b8e170c6625697a51e43142329292ad2b14bc19556938b8a171c567569187c63ab2b47c07327952bbe5778ac2a673035c99c568dac3e3012b1bcdc701e203b407a9050a08b03f407d9044a52b006400780c8a06b19a430d4f699ed258dc82c80f721f53b26764903520b203f48a55291a522119494a568b8e8a073432050c7a18e430423190c2ad131a6c8975687874e0e7419456858042004c0665683822604eab3cc1bd2cf15a0625084250876186ab3fd2531fde3f7474195d184123e9a7e6d5d11f994ee61e893b885df143c177567d810205d2b3dd097240e08248f7476982fe1da2ae8d5d1042e086c7fb561d858a065a85ad61d216959e60e08264acef18e435a4b25964a137c58e5675841608348685673a69a11043d9863b065918be3178633065149b69368442ace318c4223504fa09e42fc07d90d09a770fb469d526d87b204c40268192a06349b4818561dac3a59c41018219216d59c6b0e90bb03fe434ab37c13b209959b61ec94cd06560ca40de82c4acd716fc26853f181622fa2222c445002a186a177c2ef27e104be0978534aa0f18e4a834e998bfa3a62577cae31f4a2bba81acec901e203d484f4d3da06a4772585c011001e037a573cae705960adc69e4ae796160ad457347978f2e10142ac81aeacd318dc220563781e203b4824525fa4be58dc88880eb213d58de07780f32091579e03595e5808a0232aeec7fd0345497e8a590fb01f24162764d1431d9248127f7c3191fdd495e92b95dd24be07f410a95e6abbb495c10e82072bcd497e857820924a9495e92b925f03f20844af3525fa4ee07ec8695257a4be495c10290b0a4db49b488880f7213d49b607d80fd209140c69029031212d42d6ae0926b24da087485a55c1ab82431c10390beab8308241029288a7f3182428b49df80da01bc4ef4ae583f2476a15fc2bf15c947e61ec817d1f374c547cd83ba999f09e413a91f895cb4fe466782c115c90afe16582beaa0b077493a4d4789da139c6a3434587ce0d12568c0832c290afe15a82bf15a1523e2e1853aa00b006480253f9856e0abc5694743a962501c7d2427b87da05ec13d41a78b96052c0d3473f8e7e1d0a9e2c39d0f254dde1f68eaca0030abc800435d82fe0d740d9529f902a090a800c2230505315677b956f27ba13521acc359292909ee97788311076067c13d8342866f394419b87a71bf11afe0e38d80866f1afc9bb83d507f255cc9bb83f90d7e0f5420b86bf066e40041688c54a0034ddc35f833707aa0fe480093890552057c660929f23494e269ee951b032540061c39000902f205c1844ddb87aa50ba660ccc11bb545a61f495c0a2b716f40cc5001a6ee1afc1ea95829c1b58c48ad861a86bb0d741dd4a2ba74628aa62ac0e520024ba48b4476180420bcca824337a6ee10147f1877f0d7e176462a94951c1a06bcb08817d1dfe04549c483d90ec20eec97c8336a713508c1c591fe9ff7008477f4c55a6ee31549c44eff880a3f8c760c2a902c10d761ae8efe91030f7c4404c55a6ee3a84069865f080a176435f817d07aa588ca42961129560d6462a8ec127890d6675083d52c4610142ec81af06b25844a4280d302fa1dfc77f83bb052e4fe40c982a926a11afe35f8ffa9ed3442484b80eb22852f8e0088f688d7f1afc5f1937728e30fe4aee545d8022003c07042f983ae006c30082f8a7db4d84af253c9808a02229d1c0210036037a8b4c5052792452a8adc7cd004a037a832d065043a456a8acd15922d208548325389a9560b7a8b3c1c3004e00740ae836a9bc34e8c17c46bf9ff60ab45f1937707f20b4415493ed27120e1caf0815f22ce095c3b987930b8240040729135229e45048aa83411bc2322c69b86bf0df20fb47585167a7da4e241c38be305a24004072877b22cd4fb69bb8be305a250629c4d37717c60f4cac1529fa53e344277fc1151dfd4a7e0e38d989dff1ccc17c4da987d24fb262ad4ab05b52f8e0868d9917c63444a478c4497c704345f18da906fe3152777d3890fed34963798785253d315677f8c5517c636a469294711dde0f3ca2e80af0fee0e5cb1b539787b64e5a0edc14503b5599e0b79163033d523e16681c70d2a523a813c3eb204d599606b8eb0a0370fbc80d4c4b8242312a777c1c71a491fcea7c956f27ba3bbca8d87f2acc70fac2e68145062f0c5c0d156618ec60572b2fc2e506190efe1de83bf19c159760269298acb709c41a1539d8cca4e72b2cc4e3020d595e0929268ab83200441a95c0acab0fa41f88de2ac97088c1e287b4a92b0f54a4a4fcb8d523f2aae0c2e506e65702b24c49b284d59161e48786ac870044010813e85fb20543da82fd04850b3e3ff88030f6a208417182cf050133066608bd4ac831294754488186de2202b1ec6e7240d58ee31c86ac861b0f1c18694b0ac73501c82056318046007406f562b8042006c071561387a654e21a3c373068d58161e3812127f60d42a67c04902714c8e1e394b12646533ab01c2f506c50c2e172830a8a2b145439a5601a216485407d91feabe7) (ReplayFast.packedGroup 6 0x40e47bf47af8936023a003c6210c72001c7bf86df1ef1001e310863d0c72180c30e865100120e942c481bd000e40bc807903f0ce222c4457932d27365bb41b493e71e523d34781804f021e01b401580971daa00ec21b851903324e2a003c009000e1dfc2b3878b1c5d001e31e861d0c420024003874d8f0a40da003c6830ca2107c3bf8671115e4e6c45e836927ce001c3d787291ea63c2403688d10e9a38bc73b849b04de3a8c9b188e584123f1a468ce2908a6126c75140078ca219c4457939b000e50f2465d3210869232636f868311e22a3c540874d28c91eee3c586e1151d188624c862111961eec319885500120edc1d6877f11a21dbc9b282a311921dfc4728e67963a01fc5e248e58d7a2c6c15b878b1fd12346339863300121e0c3c081bd0c36242403f893e919718cc42a8f828f771c6c40685028c431eec3108715207207243c1877f1cca232caed8e830c6600243c183b70f020eb40de8e9f284239a433b861b2056005c9a794e7070a3a1c74183a52a761bbc47248cb9d0618cc00483b7075a1dfc42a93651d3e39fc1518277119335443cc8d4e8c4318843ddc49d012118863ba93d080171e2c74f40098c420024a34845f29b650043dd40098016002445ccf711cea11947b548558cae53ea406c4d10b36162481c88bb09b113462cd858909a6072426847bb874a0ecc3a38e668c4318847bc47adadb63a3c2318e8a8c4300240058f7108d639d21b5c02f269901d637882771ac5002e22f80908013117c00495e706d5002603a95ab08be06f4310900b0c7e51a49a690351f7619b4404802f205e0024312800b206d19b6ad581bd0c7e17ae81a80d99f7608047ee402f8b36162440488cd09ad002e18f82051fed002631095ab00ea402c31f845f0bd63b4401796d70cc240cc06c902f0d063bdc0de90351f7606dc2c884270b121e0c2cd83b9273a40eca6d8519269a12ac321946905f608dc787852f1e4e40dc394873d1192234400487af0f76020400540099192232c3d787d3001202e2310c07508be11cc336866f043a082431093411f5d1886213844b0f06166c1dc85910b1206f40298ef70c7e51a4b6b934d29b608dc81a939d05f6198425585192dc23eac7e48fc31cd650747e388b90e521eb22fcc6830dbe1a722fbd00f20723f421b5c0752b56117c74b8e8b28d2536c1b586210e8e3a8a1b5c0751d165b5c3308e9f037a18fc81a8e7f08be536c28c934d095651a417d8ef7046e56ac74b88550bee17e41b58e930dd214bc751873d119622dc34e880c86d721542fc80751d1606f431f90351cfe117ca6d851928d20becad58e9706d622e446082070e7a3a1c18f8ea290ab06f403a8e8b0c7e40d473f96d70cc23a7c2c884270b121e0c2cd83b9273a3a9cad588551d2d23561038e8690ab06dc22f94db0a325b5c321946905f614bc75187290e7a23243d78683101b3a6c10188091d050daeb6b86611d3e4d342558ef7046e18fcad58e97076e0e9406c85eb04d23a6cb6f941c80eb109c3c183b70b361e041dc8591075a16241d981bd2de611c44069035273a186c33088d500ea01c40358e7106d60aac7348e7f1d4e215474f48d5ade611c40de880d206a117c23695e71cfe06dc3c08783084e186c3308e9f0b2216242cd83b9273a3a9c74986430c46107422b93471ce214dc1a093d3040e3a1c3bc8ea30e521d4c46a88590d0640e474d53d39cfe080c741480dade611b4238845f0bf6579c74945fb8c7a18e42fe8623083a0eb41d993d32976015403a807700d639c473f8e9b1d4639a432596e71d3e1a0c13f85fb1d4e1dcc1b096dc8bf706dc39483410bf620340f256f39ef256ae0de86332b555b9e3c1877f0cc25b9cb78c7130da15b763c0877f0cca5b7281ac7830f02109c81a46918d22000c42c5695a9b614c4b4a56ef8e061ba47f254df809e537ab76c4631e39291e3c186dd0e061bdc7498a471d355bae3118471281d53fe02983b7074a53fab74cfe90e523f9ab73c783076e0eb43bf86612a020a8436d54ffa9fe3f7c13455ab8f061e0421395aaadcb012c12a9298a0731c6481c502d805e187c81656e3896a10d2b70cfb71f5e3ecc06c8fbea0731e0c81c56df8f061b7436f8e9b2073095c81c56dd8a9e1d9ab6dc46b08e2400a787c63f1e1d5b662a8950cadaf1e0c3c081bd084a18fc30d56d5a03a402c2328e96ada7188c3109016ada3017ca1e55e580d25792b67d0051f615b361c493a896471a5434d8b22ad970f540c9400188c212bc3138451000210d2a36c5bb28da14d2b64c31d27b95b1e7bd82150412476213dc3e3077a0b94205827b108d5b160918c252a8d5b0e1e982d7082d5b063548722aa9b1dfcaa656bf87f21e4ab5ec5d307ee06bab5dc145270e0dcc68c56b9809609540ea85fd2849492618f9248ad6f019ca1354c587620eac1b045578aae54da98bd4c51445233612a8ef69177095498b46558caa233244ac4b5007622ec44a52338f0a48cab5ad5fb2d6747748f881fb21315ac611f90a2ad5f10140d756ad83f242e2b55d0b903f24342b54c3d522b55a9e20a953907f21d9ab52cdab0e763972b51c3371655332600d8cc8ad43415ca0381a2ad3f0d44a038eacac47100c3c851598cb611520c5c3c7031541968329158a5234a44238846b251957a61c295e8844b0e14112487380be)) (q (ReplayFast.packedGroup 6 0xbec68f405589ea072400384d11ce21e0c31c86b5046e0014311844b0012384c250864f086a4cb402a40059da23f7407d80048c9f39c431c81c9007a00ec75788e51d7e54f410c8ec280ab0114327800910ba114402a808890c3001c26884f50e3a1f3600487830f0206f431987cd0c3628e452584af096219fc3c186ad14e23b543788fa91fc11f3631980090f06197433986ad0e1201d47d48ed5096219dc7094075876e0eb415180748e1312bc3718e3480eb3efc03a8fe089eb001c26880090f061e043bf81bd116a402c31984f5201e1ab438490131cd6186c32c86751cba406227ac8b52016001c80387830efe13d436e86e32bb6404a27ac4f52026193c0048ef911862184228805500ba3c3a27ac4f50d1a22d48058633000e401c2688783076e1e041d281bd0cae186c00b81d50f9a3b1c13484b30e22295a3e6c8b5201618cc3c087830cae236c7d787cd1f523f441008f0fa7923a2a77cc8b5201618cc003900709a200243c18781037a3b642598ec71f523f4477c86430cae19748098faf0d06504a77cc7830f02186c51c867f14e13b6671a8e13149619d430d44f5916a402c3198007200e00240de8ef91e1e217c43b84f51db23f447d48ec69e1f017c3c187810efe018c22893e71f5e190c80993af1e131b44735c67f147113d607a87830f021dfc43b88bf09ea1b0480986570c3639863cd8a76916b001c80384d1001219247308ef92da2218445a8e6b1fa239c4a45900e9db312cc07784f29ce31e0c31c82570d6939ae004821904361c0c7f68e8b08325b4c3384e619cc23fb410e8cf71d1539863358007089600243bf8cf71d1612841048faf00de504446d9019202639763c58e2099ef011444b48e58f061e040de81c90c723b4430d86750d591eee3118629206d1b9e12a81628d23001c7ba462180765b8a000c8b1115e4cb49cd80008c3b1424a6092688bef12bc2588f2903923aba296ce9b04363f82003c7bb000e3d9410e82071cea232c7ae4007800e1dcc7c44453ada619249fa400ba6c204fa003c6e70016001c36e86510c42107c0048779093623942298e971d46188c33888b1115e4cb49cd96ed06d239b4738953d29be14643484453800e002c37388e50ca2188400484532a7a18747bc8ed9116222bc996939b281e0da428c94df1e65114e003800b0dce23943bc86510c42002429690371e4e1ca478e885327360da42298f4b0a6e1ee417d8785205e18e42fb81d71f76004c007835502c114b602e86510012188c2968ed891cb1de4310900b09363a2c80b8785201e40e410d8fd08dcf002c0038f6b0ef21b743288621001239743738e610c46239428c94df1cd63a8c76c88af273633da76cc6dd1cef00243384cf78ca233da735c6230dba194428d8671115e4e6c67b8e6c91cb398431186210dba397437387790ca2107c00485890b2e1a44a9e85351cd63a8c73693211e391a4600485fd0c724d7c21b88e51d4510de31187290ce222c499696eb086e10c43488e9a9cc3188436e8e5d0dce1de400485890b2e40dc74b8e611cd614d4a9e86390f0a40ba735cbbd00fe2c5a730c5190a36537c7934e5d9ef2002432886230ce222bc9cd83691e65002e3dd8e5d000e1b7432886210012188c0058e610ce222c4457932d273622f41b48f410dce3a1c7e68035041240e438984791f563fe47fe84b51cee3b0c13796b89cc31b743288009043a19c4457939b06d2398473a400b8c461b7432880091cd6087433888af27360da47308fcd0e26002a735c6230dba1944004878b0ce23ff4457871327363f341b486e71e8139863738f329cbb18848058fed043a081c7458faf1197126caf24007800e1eea2fbd0391fba0024429939b06d208047a586e71d2d001e003865100121e0c2fb90130c46397481e81c90c7240e43568ed91fca12ac01d870111953976311865100120eb43798671116222bc996939b06d23d443738e9f08a600d4816821b0a6e10d476c8fe50956012c12a82e1019a4f740678845070640126d5cf03201e017c311949691931e0c3bf82912c4117de32880090f061dfc98d86d10cc6232445785f71f5e188c33886f30e023efc81c8fa68bef194400482030bee19c437982091d1223c674d90391d0517de311861f0bed2326310800927360da446486230c3e5b4c7d78f45201e1de410186e720725702464c00927360da432888c90406081c1048e891d063a1c81c877927a123260048faf1e761b9c73f821b1f4e40e47d48fbf1d761bcc990902c8dcf011424d9394800f1eec3738621000e17f43a580090b121dfc2cb88c90efa54f429a878b1c5e39742b78be71cc21ea470883891b565a940928f2e91931de400483a5075a1dfc3c58e2f0ade39843d484151c211eee3108f78800f188400487830f021dfc0de80070c361f34478877911921e2c3dd8a45205e126c78448c98ca2107c004877f1cd6187c4644e6b8ef218843d78fcd1e1e40e410e8ff88f5f005c3d748f1837a1e043c1861b002e075c3e686510c42107c004877f1ef25b4c46488f11cd61ebc787ce9b1e1340e47e64e6b8efe002420f86512da6232417d831d1cd6002478748f18efe002420f86512da6232417d88f1063a3c24787cf7f0dd640e478b8fd11a3e3f9a784c77f1cd71e2c54748c98dbe23242b38a4091e3188403d8fcd11a3) (q (ReplayFast.packedGroup 6 0x72431c8e71206a1952155c003084e00ec26e84d10f060edc3c083ad037a40bc80581c90c7239c476890350c363f742588fbb0cc203ec81982a304ee2ba2001c5fb000504663c28fc680070464213803b00121e0c3c081bd1d2e3a7c745861f0cc21074257861b0c7a3a8c1558e65086e522c45888af265a234ca498f1d0862000c73687390bea121473f82031d0609549ee831d11a91216330942b00ee0ccc99b85370a9e1d4c75344379d2e192c3238e7f1d4e01dc46e94111f990aae25786f50c3e4c2442b932d116e22c433885ef0c961a7473f823d00ee23747414119807600242fd8e971d16191408c8e83055639942429308855700ec74584af0d7213742688009076e0eb47d496e50bfa39a47098567266e01dc73f82ab1e59046601d85fb1d1612bc20e8e970c8a187c37186b90d1a109c26e84d100120edc1d683b30b2e0ab432788950e42356473286770546012c7e680712656504474e877902323a9c751831d086e1cec6c945fb808a17ea33bc2ad0d720edc1d682a713aa356413c86e68bf701ac04445f184063eba242d32d1162522a01dc0051eea121401d85fb0be240722fdc6332b563a3c24e88550e9a408201dc4851eea00ec00285fb203a1ee400287090cee00147f8803b037a1e043c186330c3600148018217040a3f547d9880d28363ea477d8ecb096a03ac48547099fe21c244df82171fa91c267f8865d040a3eca2fdd5ab1ef212162fd8f750fa621842428e9f0f763a0c3848452890b121497d8f8290c300147448e8e8fa73dd401d80050fa621843dcc7790f712186002821d1fe11f4e2fd8f751f061eec384821b2ba11eee3c1877f0cc25bc22fdcf750cd617ec3dd87d31f9a3dd401d85fb0fa61b7c32287bb10c208747b248618076187c00491e11d1600ec30f868d00124cb43108e651f5218f49e847d389ea1eec322803b0dbe187c00487d311624cb47b087790e1221cc7458ea30c423c7473288611cd921ce3bc932d0076187c00482091f5e3f1c3108f1d1d763c4c430c2552d911f4e01d861f1ced1eee002852d09361d323dcc78520451d3602286b900120edc1d695e50ff23ecc77d82ab04fe35222fdcf7509ea14b42fd821b1d151c26334807709024d122fdcf7509ea191401d86df0c3e002444a8709043639949248ea32642002478e8e6d2a7a12042fd4709855a19ac7e6464f84de09dc4ea8e7e89eb00147b8403b800a002427a9003203e18e481c8fd50c9e40743848e8f008a075c17d803b20421bac10c8ff108320c7481180071e4100ee3848e8f2a0e08dc0e48ecb0076193c80e90391faa00243858055095611e442b87d312d23bec46d82031f651c26327901d20721b4610d8fd48c9f40e47ea81c91d9618e43c18781037a1c543278e8f01ee08047d9865d1222186a348d5db2041193e7ea8009076e0eb4022849d1e8e21547d99021054609dc3778d4e89eb06f4ad584f5205e18e481c90351fba3eec10085f18a5a3a5a27ac8d109e914b624295e689eb06f427a90350c724d04242852c89eb3d84229c2031eb9112e3c19676800f188c78e87b9265a17c48f040058d2200243c187810efe06f400280070c66195c784861a86d31e0c7da400789ea0da425784b1000e40bc0e48ed0800f001c00284f506d212c43c187810efe1c2422581c90c723afc32a8eab275e3984439444b800a001c27a836909621c2432484af08961b740048daa800f001427a8369095e12c422586dd000e13440048e71205e3b547d496e50c7a3c0c22996d08897001c268877f00aa40bc76a844b26363ea2225c70909ed0da600284f5000e1344225800906d20154327902f0da213dc7ee88db0dfa3eec70b81ff09423fdc20c874c8da3015481788c91f76189c004877f2636018c7d4885d1da24cb4310464f800e0da426886ff1c6913de3c183b7075a1dfc36886d70cc60a821b4c00509ea001c26880090dba0da427b81c91ce23b443278eab0e13236c3848fa7043633dc73f47098412080c67b8e828cab3afc1018eba89ef0da436e800509ea001c26880090f061dfc393870909ee193c32a96e51d76082467b8e648cab0edc1d68eed1d56081c12a8ef527ba3fbc067464f8c4619249fa96d089ef40bc7688fa90c7a1d321b4c6dd000a13d400380090f061dfc07784f70e4e1c24327902f1e023eec31386210526214c9cd86550a6e1b6c32f903b06d23d2c3dd87cd8ef21d323ddcfbb075a0ecc7fb8363040a4fb474b464f89ea002432747098522198c36d44f789ea1b74077803b000a001c26880090c7239c43278fdd01f613dc78088db1f7513de27a800709a200242c4877f0b2e08040ff8e971fee1064a9e87bb206e14d479384350a36215c71d88770f3613da077c05f01de3d22373cf011de2080c776464f8c92526203ac67f146900167c1800709ea13443e680050e12015481786e91c6a001c26884f508961f3400280090e12015481786e91c3e12842588ed50dce01d403488a080ab1e0cb1d4005800e134427a844b0f9a00243c187810b12165c0de86dd10c2072431c86b51ce208dc00280552aba28e452584a109623afc10c8ec32a7a106429a85f71dba146c52e405589ea072400384d11ce21e0c31c86b5046e0014004860b00aa12c475f82190436080c7618e651d7654f420c80450cce17dc76e81d71dc2) (ReplayFast.packedGroup 6 0x25e2242c01f002e023a228c427084a114490f846724451146230846d245910e62388f5e88630b4ca5c436b87a25b321b4c5c30ace298a1a9c7f510fa147a1a7c3d1082d0c7e75a930485571dfc2e893048233146c21c40fba61211b499040d986a60d3a03ac3d5104d018e94890c680ab0f54773403b8c4e1882004c461290e3c92003c6850da61ab2002c05300063344ae14003800651a41d283b3000e00142469694800f001c002c0051ee9001e00180070f0610943c0863f275e51a418f80531fbe002481e878520850026001848d269a12ac0298fdf00765b5c00386670c863bdc11b800900aa492c379861f0bf222cc33840558012000ca34831f000e014c7ef848d11964f443bf878b1ccd00ee00196d7000e19747bc4007800a000c77b800729fe00ec3bd9028807700140018ef7000e53fc7db82031fb1001e0019469063e0ab43bd8f7900761234003809111e21e14751400780061dec7bc8809000e000ca34831f02321dec1048f788077000c0028fb706d612541048e92800b000c002802f892a0242002c005000600bc01d805500c656ac3368809205d018e00196d7203e4074404865d1faa08047d940558076000c017800500aa407c40486d080ab13740018369000651a401d81bd0c7e40d433584308077000c01780050c7e06f474d8e8f101256ac01d402f805e018c26e8783000610943c0863f00aa4ebcb6b86670cba1dfc3928075043640cc81d86f1086d01d626e87250efe3f747f28fe92dde10da031c783000610943c0863f00aa4ebcb6b865d000a3bdc74d8e831d2e0724b778e6501f60aac596405580065b5c31f805500c63a0c52386f11d2e195c74f406380aa018c38186f101b2000c03a96d680c7015400196d728d2018c2188fdc80c7195c3768fe480ab000cb6b800900aa134424284511fba3e9c031885f10ee13d427944518012000cb6b805509a2114403ac65700e90aae35482ab26991146242805d00065b5c321800904023eec7e1845110be21dc52a84f58956124c9a644d1876e0eb47418e7f1d2e195c1518e9f04ee352433a8d62890b001407e80f91fc2072475f40558cd6000ca34843127a500ee7418e97206a1212002c02f000a00ec02a8e971d06121401d800500aa3a5c37a80030d1a00bc26e96d70c7e10943c187810efe4ebc33387211d3e3a9c21bc78b1ca9015602a868d005e00ec26e84370e4e13da02ac68d076e00bc01d84dd075a01543908437054e358c59682b71ec110de0018053112d00ee001802f000a5b5c32180090cd656ac32b865d007610dc225c497012110de7478e831d3e39fc3418277282a018a017c00309ba00bca76856d06d50da623d836a81b33f941008fc280771bf43718fdd0cae3f92002c4dd000600141b480d900065b5ca348005092600ec331843081b3000cb6b803b0cc6001424980d8886301ec1db83b9075a3f3410d967e8077000c00284dd00760da601782ab8ada53b202ac6f50dc640ca01dc003000a11ec26e849300f61a34b6b86431dee00241db83a504d21c8401d86fd043608047dd86671f9a492480e9037206640ec20f805d0c4a1a0c394845114d6552201dc003000a124c26e868d0e423bdc1db83a504d211ec03d96d70c8651a400483b9075a3f547f28fdd083e017434186e30c3e11445358fcd2cfe217492486672dd22162002c0030d1a13741b596d70012001401d865d0e4201547f286e31c3d015607e86fd163500ee7ae82011ec1001600196d70cc6195c0028f78800713d4001866900ee4d042b39336800b08247ae4003800a13d4ad5800300763eec10287cd1fed00ee0028003041208747d587790231001627a95ab00060aac8178005000f08247df4005855613d4003903d00ee23740024007800a0aac807803b09ea56ac81786e9037a0da47df90350c7a40fc03b942b0cd2275402a84b11daa012c004825503a24cdc17d85510a9e52f418e800686d30aac27a95ab205e082400142ab80aa13d4ad5803b09ba13440de81c90c7239c481a82ab0962195476842ab837a13d431c9035007613742688e712b5610dc8054055807613742688055201e39c4002405589ea56ac001803b09ba13440de8055205e18e473885ea80eb08047dd4055800600d401d862327264cb445884f5000600ec26e84d10012001410e82091ce23fe47df877300ee2374925903d0c8e1ba43384005800a13d4ad58003037a3f747f082090c7240d47d3400589ea56ac2138003007613742688781037a086c100902f1f76015422586692ab9000e01d84dd09a2001400487830f0206f400186332b56400c1558075203e12bc76c4075800a56ac80186330076137426880090f061e043bf81bd039201541b48ecb204212c403a861b0cb219d479190248557001400195ab05563f5401d84dd09a21b7437e8055203d0aae00180052b563a3ca848237200618cc01d84dd09a200243c1877f037a39c47d4901f1d96189c257862110ae22dc15586dd0dc61a42155c7830f02507481086570e22295c30d400389ea000c21882aa890b080c73f4431886212147bf4007800e17da242c4270076137426887830f0206f431c8e71206a186c3308fe504063f0a218c03b09ba13440de8431201e18e47389035086f17c47e844318012191401d86e90c4619c4458932d2612137426881bd1efe)))) (q (q (ReplayFast.packedGroup 6 0x413416b891c863f119c23990d68557187c32385e30556009400b84fd0196298c27f84dd090a0c7c33b86908c8f0aac014801f1d4a179c2e78983135a15ac279815d1296234c4e08a5c8c3f191c2f1856f090a037c9c0861f0cef109c21288b911a24c12323c56f01be4e0430586030c3e1886340845089e700a400b856b02750aae1558a7101be4e0431042ab82fa0aac98285e301be13cc16b864689e705f415593050bc6037c279864794d61c92279c17d05564c142f19515002e009406684f30c2201d411a801f07aa065c01484291cde3d6c0f88647081a193e00f80170112495a323c01702fa00a4422831b0ac715ac09f42abaa2a005c01283ad0b225b0c2f384fd0199037e308860b0556158c53480df0c8e1b5450c856314d2037c32385fb8f3a29da2fcc5f91425134e1fe81ae81bf0aac06f856314d213f427986a9084a10a42db89cd09a5037e2b18a690556037c32785fb12fa28c416b890b139e02bc33b85b5150119de4858025002e032c4be801f128a19dcb12808900fe411a518c0df0c9e17ec4858025002e032c4be83cf0ac629a45408093206216d41b6807b14a223944a2464f8556158c53485e50bc61c4c3279305075a0e9420b45fb8556037c308860b0bf60b5ca9694710db51b9e10681f7041e42ea2fdc9830556037c3088603003e005c212802501a21ad453c871111ba075447b80b10dce17ec2578a308dcf005c30181d50c221ad401280d1084a1b9c89748f7802e180c0ea86110d6a0094068842511ee23f434d86e694f329e41554a818556158c53480df0c22182c30194310db60b54a9686b514f329e43934a6385ae298a53cc71114d71dec04940df81be2862531c01f00664c141d283b714af000c1314a55a4aa496c10090ae948b49ac0fe9288946344ac88f81fd22351b9e3738a3103fa4994258911c94634b0c25891308dcf49fc25891228bf7005c30181d523c610942fd823f139e12d493e81fd257517ee89081fd2259037e2b18a69002e009406580df063e24442fd8a4a81bf1e7448884dd004a005c065856314d20aac00f8a3114b21b2c2b786e701be022c92f4a318ac629a42b784e314710c7e88885e50bc63acc18f48f791ee009400b80cb1216184430188fd0d6a02d4b4445638f36158a503ca4b09be28e24afc427003e005c212895e936f4054b48495f8cfe3e124abc79b14891b5603a86da8ad31e6c4af45638556069453b455b8f361ea451842abac4e275c36a84dd2c4e191c155855b13050aae15584f28ab715bcb1386d5140e156c3238427084a28e4270856b0cee58948be846122fd156e52b8563148215ac4ab8647084a29e4b1281230ab5158e4db86470052007c2b485632c4a255c53c815d1502048c27b4a07ac4e1744014801f11a91ab6058812322010aae30886030d1a1ab42db802d05551b5636a9627002e0094503864701922952357c6110c061aba52ac6110c061abc3bf85d114aa16dc2f285f78bee48e252ac6110c061abc2148425260a13642fb8f7c940f275cb1346d594e2184430586d52c4e281c1e98a4785a250ba503c7a71431247600f80170ade022c48e861f0856138c2778a56923b242448e890b09c210aa4f1c00304c92346213842511a11eb63d696d48c3f187c52045f185a217c24ebc96914d122ce2d388b288a311442138425244248ac23192369383048c8b749698f4a25a24dfc2ed209925e61f4814b2b9d25a60d28a708857109c212842b2b4a118c478c46b21b110ae2138425256210e496341a5834a1b9c4d686e7004a007c070842b005205744a5891111a644d406b89e30d9639f49ae8773140e0ddc8d448e5aa8e048ca8e48d59dfe5aba469ca63028e252a39cc4030e712346af58e72918710141544619a5de3e920d2c61912221b9c50c89ad1186180c00b88d105ae075416a82d7055a278c4e980d707da088c7a781a51d62292c4018083104228e414084fb03f6478a468c025003e038446889e301cf0adc07348d187f21b2c73e8739054a50441d0958e91970b0415b89c091930b4c7d846e7804a1b9a461c5c7135922d609296ba9167178444485148ffb1ff42f0461990b2244426e86190c22182c213801f002e18542768a390cfe0224b4048af82fa16fc982487787da5a7a439c67f1142128242cc859149521861bc81c705ca581242cc4e71221215e1f69664901b4bbc99c41a5834a035c4f147d3800652ca373c5d90dcd1f361f0840a8a4352c4aa285208f7702140bb455b885e45f2215c2a9080a109c014801f08561d942ea875d02b6156a3dcc73b23111d4e0a2916e8e9b55e418447398d960a9a371c3d10dc51c2617683ff1d791bb623290a08dcf3ae42028fb08dc70bb41c1832a8da70bb41c183f306c11b461fb95728d3b19fc393469192f228d405a89ca8cef294409189448cdb0f441c495828cb30ffcaf4465589ba59aa327c01f002e4efc019464782fa16e4155463d85a24c92310c79914ed187e3cc8a448bf702c44c145f98f3a29122fbc5f714ae1a6c4eb45f78d261a544e745f587ee53d22f8c3f52741153e305854e8bdf102490145eba4221024900459787a6556a2a8c6110c16180c30a855115061e6454545518f361e94547454f8c061a02265c7a514e1096e265825b019913de0a3916e89eb51bc23c44f38b6e56d2268c17d0ade) (ReplayFast.packedGroup 6 0x26f4839816b232526f60b4816721a126b62788cb89323043458c4983854e445c35a40cb8032003c065497d984a415a2d8c5c7116515f62d5883c831316c40918189085e1fdc3fa887110fa12e42be851e92d3100497e495f8802005a4abc1c72349252e1ea85b92a1e252c0cb4677a5e6584433b494bad7a242477e42fd85fa591248cd26912323ab201fc22b054233fc01f8262928b1744b5f40178ba64bf400b81ae927f0f8c491cd19034514862d681270a4124760a395ce923321f4400491186aa3fd219ec82305090ce619e833924e50cee8e2833b237d153e19b891886030c042a7490b8c92188c2318670817308f405c4909812e012400b48fda5e623de1ce81988c43181c1c282ed0c1217f431048e38ebe3b3a469c071268d234691e915501e642a2465c0ff25c20632457c77f080a4c1a453c5c72bba178244ac663052203640f74017802e4bd202ac01700a9111600b844490e7005cb0e4859802e59b23f1c0172d391ebe00b94cc8ed3005c7cd473f802e47e2162c01705891cb600b873e829b005c0a646d5802e4032366c0170d991ade00b86b68d6b005c92146b1802e5532357c01727491ab600b91e88d2f005ca04434b802e0d2a348c0172aad19de00b8ee68c9f005c4534647802e3b4a315c0172ab9188600b8f988c3f005c7b9461b802e3e5a0aac01702a9185600b95bc825b005c0964611802e4eea305c017275d180e00b861a8057005c01545fb8baa1d743c745f9870a4d522f4c04f2969176eaaa84d7088515a602384428ab749841b281ec8aa315447e28cd88aa31a6c34a8d928a9f05a45c68b5302962e5a279c20f03ee3eea268c0031eb1132e0fb820d1cfd12167278d5f0d7a393223fc39d032d06260918188852b005c1fd822b05da0a5492681832c323fac01589df2a9509161d783a1064d06d60e3824481a346a484c816722f500fe00b86392b8d00ce00b85e9006500a600993ea804b59ec01290a1040247d2012c21b0406425200fc1b50c5600fcaaf401781a2005c53489690ab5005e00f8017004a1dfc2c485910ade022c33b80d10bf10096242847f0b6a16dc2dc8029002e04ec01280cb1222260c52e894b0d5a292a242c0d10ba217ec50c447fa60a179c0be854f0ad619dc2b784f3147a134423f893e885317443c741f18b1216442f341d981aa0762068c0d103e108a61f98228884f0e0c9aa41d9999e57d206fc3f72d85034606882d7003e182c1e9953b01be4cfc301801701260e240eb81a58ef64e6206fc0d107a654ec06f860b07ea5152074c7e30bc103460688a690996034453481a5090a15a407481d909ba16943cd899113b6569c212c0af1ddd0da61e5954684530e0ca6540e983b2137407480d114d2109c00f8017084a16942ed81a5045216fc45784fb090a170404589570bc2227c4e987df06d21c5438c82c100c50da6214842509b2028cad642298bb6034453481a50452037c3088603002e009435a8485019a185430f867f06d205043cd85508c3f076406885008c2b0f5401480170da204fcb6545db8bb60fd430a82290b7e0f540148017032e55cc09f45db8c2a0764068822901d222bc28385bf07aa1844014801f002e009411a80e3032e04fc2ed85d728f61da40b045db94d225a42b385da8c2b034428281d88bef0fc4756455194b226f44ed8f4f13dd08a60ec80d1045215b4283422987aa16f4993817d01d24c140688a690c22007c01281a5104e08d42a883d502fa0fdc2eb95b722ca08a41dd45518ac2176a2a7c01f0f5d114647184510416083c0fb927688a329140fc8d6e83e307c40688550885705ec1f8872c85570fe43c841f181a2275a0ecc42503e2109c21582ab09aa076400f80170c2a1c5c7c2442b83b210ac213801f084a21ca215c1f1002e00940648429084a1abcb3541d99472076430586030c410aae21286af09a907660f884250556005c01280c909aa28e40688a69034a007c242808d01a229a42768603084e005c212845108560f4438b877b03b25a5cb3a91e2855728e40688a69034a07c421484250b7e0f54b3582ab08a212163cd89228557007c155445181a229a42768427084a10ac38b877b2d2e4ea446541f181a229a42fb8a070bee109c00f8017084a07c424292c9257a0234228846521dd121630886030d69114651a89cb002e009406693cf121107c60f885f701be1a3438e84510c3d07c634680df03e21c8c2fb854e83e317dc30586030d02005c30181d523c6007c014802505aa07c42fb808d01a229a40d2848512ae020c3bd96aa8c3f272c51a8697148117de308860312be1ac430f85f68c4f189c44a461f81a2216453446158cfe037c392448592161a6c47e42aba84e065a074c77f01a2398453440e1876e278a068c2ab0ade12142b280df0bca16e42db93810c16180c014801f002e009406883890ef60e1c0eb816128065af49cc80e101962474525925f05ae23da068c2ab0c06005c04980d107ee10541e981d51dfa0fdc2b7860b0c06007c01293c305aa0a3c340864e81a30aac049856f090a16e42f285b70c16180c00f8017004a185434082d705aa0344074925f122118562b2861f055617942db80df2702184430586030c2a1df4b5383d30d6a1c7448e461f8556024c2dc84f30bca16dc2da80df2702180c00b86150e921dd41e88415074e)) (q (ReplayFast.packedGroup 6 0x1de475b48f9865e1de4193476b8ee61dac19648f58f3a29ca479c5d3035d23562e8959c847b278c88a823b847a441411d91089173171c9c3433b82fe0cea431c1430a791ee61f183df13391d4e36582a28e871dcc750433b8efe101498a43398e860ce419d91c286730d0419c926a8e874a2c19c91c48ac7171c99c44f383ba0d0a229c1bf037a114c7ee8f9103fa3e9a229c1bf037a114c2798f9c834b024c0df81bd0349116e10190b0861b42fc0fd926a81530c3413e8605002a0074013861701520f5409c856b0ade1d24045893d088e275c22d80810f71116e00a80230192009c09c893111e624944ed95b3129902a613e9539061a181400a801d004e185c2b7808b0ad615943a4813f088e24f40b089d712825af4a8a8743010202a4498430d84fa005401383d3061a16e42b18196861b09f41e9830d08b502a6a9c8925126a02a4172836d264615ac4a6445b804e005409c827d2a72183430281c1003a185c0e1856b0aca15bc3a4893d02c2116c223808b11725af44eb95eb07760fe43a1808112b61e644a94743920223cc48188f8861b0f4c00a81c1037a008c16b88632cf109f650a830d129e09f4479430d8c0a00540138617027215ac3a487430ea625b44fd8123061a23544ff47538ea6049409089848ea7007401391890e7624bc47188d502b628243a989ae8f73240447a891302421ee2483c79d123d09f600a80270ad604fc2b785650f4e24042dc819707b60074306845b0c0a00542238027115a008c48d89130116241c066812509fa09f24f7c69b090527861d28196929f15bc30280150ad6111c013813f0c2e1d2400e808b127a275c04089390e861e744a785d112b5275e0de909b20d64f7c853851b13f524f600a8027027e181430b8749127a27dc51d81250f71270e2e9801d0046519c4ccc1af0802038a4c3c3db0199253e2dc856502fa005401386170ad6179c09f88ad0a2e065c1d283db26de167a3a1c7431299235600e80270ba6235249fd6c71ef647d40fd91e4922b1d3c6d44903922a23d42d9969f07e20fa448f88e3120524be3ce8a7a925b183400e84ff268924661729322861b1d0c013801502720c344b6897512c20f8c2d5873b123215944c3430d93f21cec30286170a321d242d694b10fea21f4934830d0aca287a186c1bf232206f48c694b10fc221241e3837d061a0e440fb840a8e8724c449289390e76275c3ce893511c6256a215c5cb028e24fa13ec27d08564674237919688571194234919884fb41c4837846120e509c60ee91c0815302a413e893904e24c543bf879d12b509c613e893907be24941e3817905ca2664013801513a204e40df801d0856256c202840302b624a44978743129a15844a7814b1f4a09ec3ff87b504e247023a1c1bf024e1d0c8c79171129e0d043ae9194885709f43ce893884fb24941e382e51332009c00e892d07ba0fdc1fa83f902b6256c49485cd125e06fc479963108564ce406b880522be44e4477827d06821e32496c9d101524c543bf895b004e005409c8f1b124a008c3cc841312a60b5c064892d11e602bc761499986e227441bc8930815305f44e889c3004e00740bf815b002a05f409c80a9126a25c44f8837f02423c62054c17f015224c44cc8379028a3cfa054c1bf037a28cc0548027002a05f409c81c1003a0dc47c98f19038e24b4450826a93870eac0bf89c293a3005401381c3037a0ca419387470275270e0df801d004e070c50949659352035c4f04941802a008c064949b019924b64e1892d02422592004c9d1001225040df8015038606f401182c10d5a03240be89df140e0fcc1ea8361262a5294afd8f6493bf277c4f74a07837e00740de8a0723ba2284afd4a0785c200540df801d037a281cafd81f90426023433f91f4940f06fc00e81bd11425aca356c1bf037a441488381f9221500264a0860d0c0a06fc00a801d037a1ab475a9105220e3acc1608a0703fa07ec51882e122264124a4f88a9295a1c5c887910d2222002488a46ad870e00740de82c1140e0b843568a391142424a51cc1bd037e476410491e50e2e1ddc8f3878523d51ab600a802301920e1c1608a0705c21ab41ec81bf038e28f451c81fb23ea1c5c3bb91fb23ed28f60df801d037a19ac45096c6947327d450382e1002a007404490a10e224d744ffc79d13fd1ab600a802301920e1c0be860d0c0a06fc00e8617038606f41608a0705b20fec3568f591eba07ec4508e74946b171c2e68e52847f44fc11f914e94270d84b30836293c708f48f38239241108f611f823d23b525064f189d10582281c4e88941037e005400e81bd142525060598015003a022451a83f3081e250403f8e751ce64c524a0c0a313b64ca44a04a35802a007404480b3037e06f41708a3501f2020c03f893d128213ec33f91f2946b06fc0de8f7b21261c5cb584a3187e62866207931494270224b594a07837e47bc0de91db037e4e640fd93e9212d27be0df81bd23ba47c40fb91fe93c706fc00a801d037a0224afd49df837e06f457291ee93b72494057892c868f0b941a349d786de597a01fc3fb04560a9c0be83db07760bcc17a803f0176030401549d38d6a5212275c4ed09d62cb24e7cdc72c6e411483180f721fd273605980b11809272e5918ad70d262b7a4e0cbd709e22a8a4dec9bd211647240b69174937b) (q (ReplayFast.packedGroup 6 0x3ea01dc05900be00149148037248a188c7c3803d11ba493c32286df135e012c88c93210075017e01b9245243a242c522403d806e491400292291f0e3e2400c800f00de01a403b9155215248d410e921d04a6017c12a824d2232225401e803a80bf094c0e881d5062217f42ff828b03de08d406c4059800a48a401b92450c463e1c7c48091215200d410d821d04120854907921d23fa47b401780572496016433888b1265a11e401d84ab2232012c12a8a25135d01667c48f87006e491410d920f043a487410491fd042a47b402b86f32495015e31c82571cde074c008800f06320c44a21828b0c0e08d406c81ec805f00dc0179244807b4fdc9274037806e4fa4854403794a207fc094923d27d2017c02c921d215203ac01b918b000a48a49f490a9247a11bc02f8059243a08448f680b9007a506c45d91552232015c04a84b1010e1f2499687d1086a02dc2f6811e80bf48f485480fd11a2506c9074059a7d242a4a0291b900b20014914846f017200dc8c5803d010e1f249968f1d00bd02e69f490a9006e462c0b68167243a50148dc4037817204a491e800524523e1c03d803508de00dc8dc8059041a47b4a6985e9064a4874037925102d6234431480870f924cb421a84af0962492c0e49118841b08445284037a80a487432e8037284904a624c865d0eea49443eb8a5c8173127c854405f8eee494201bcf871f12084410b91ed241e013ca5b94e7051a0c5497c4005800a02e401b805f092a42a2075c217241d017e002805f01735004922405f80be001410a853129da47b202fc037000a10ec10a91ed2a7a017a01bc0050172487401891ed042a07f4854945123f900c631f953c800b00dc9228005243a00c405cc21d040e42a429791fc8063001490e8037248a1254522402f8c9202e491a4005800a483c01b924523163e1c7c4802f23fa04a4854820d006247b4029863f04a628cc4d78fa903aa48d403780732232093423591552372225407581670c49083601791fd025242a401b8215248904a60238495288d00be01b9245041200bc85440f3842a42a205cc64b0c8a47f4927807711b9017e10e921c800b017c8f680b9092a00148aa80530ff102e605c90a880bf00dc1079244800b00dc9228005041e47b2002c63f00a600dc9228f87017242a40798069000a1f4c91a866300be493caf2845f287a508442f9119117e0724360924a81e700dc922820323f902e601b821b248900de079920f006e48d422c90a908fa296201bc0f3241e04a48aa918b04f248f4a6b848f223200dc05c8ef3269a42a410691ec8173535c88c809501da123c31884ab098a492c05c87cf117a2154360924e84f303cc907863104f2124c1758047088e14bc8fe81f723da27ec161874708950bae079920f21521dec10b921c84f3124c09480f3241e455407a827905d614be023944685d7455490780f50c6642a213cd155241e493c13c82a515d503ce07990a91b0a4fbc8fe92510f0a492c40491ed0ef607e490e40f382520bac91e849322aa03cc29792350c6711a458a4625a986493a297cf870cb61dec90e8205042247f48f680771389112e925878524a10bae3bd921d089642a4175865d03ff08148fe4129a31607fc036806500de46e485491fd02ce042c01888a923da0804907800f29ce0beca5b82371cde492c24993fd29b64d3431992510a3212ac92786250dc204a4a0e88b70fc907fe52591ed00a6124ca6d852f24a2298c9078f87141247f43bd81ff2439298e7378a5d8f0a492a52cc20123f9292e52591fd2836483c52c820d286e42a252cd41b241e125c10690a891b7236c9274a518ef64872525c1fd248a22a652580651151292e0fd90a8948b0874854490ba8d6493c322921d042647b4183924b0dbe1254244849b245248d491e80018002242a520c75905ea0d9251ec09b09824dc251dc2d319fd28e6009800f02c118ce32b86332871099e133946909a91b561c286d492830ab44a0476b8ed602a2457c5d9115d28ce00195c28bd3000c2f446d187a21b42518c17f2b91046601e8118887311b421c4a138b8e3d3a504c00329a9281e02194a4884f0fcc213449f893e5142384c3850e1127fe23396d0876f0ea41db49fb8c6652fa070c3a501c127e63518fda93ef000c73c49f5ac224fca4f8c5bb1dad0e461c8956c93db0f9c923411f807a047a3b0c1810ec127ae8028e068dab0fec36a487387b221ca4f1c6fb1a4922061de888093b7000c86549d7879a3e524e8c0b324b11a461c28690938b5b5ca7949af8006531a3cbc5d90f2d1a5e788926c876f0edc34b498585ea1cd24b8c3f9055125b61158fca92070acc481495b837e459a47fca15056a0b2c47f49538b6607040de8e9506a2028c98589f4929b253400a801d055a02244a0494d837e005400e81bd03fe082c10b8089215509de4f5879913d907660ec95f522a209dc8a04941837e06f452a81f7041a42da49ed31123f9078e0df81c103c524c64b880af138924be1e38e80924b0b2c16089c6923f145ca8f491b8a4e4eb2489c40d2289240e2b180d7261924061a091408ea704844be41e388061d4a006c1dd03c6003247ac26b0e32098a3b5c5d10ed64f14480427d880e09f447a839d120123d647a85d1080e09f43c9876b802a009c0de856b02761daa480c9d1002a009c0e181bd0ad6) (ReplayFast.packedGroup 6 0x5212fc3e703ba0adc140425d8842108c41e425380e2235a09dc0492bda04ea128c5d3029a06ba11ac4c52cd1086e354863c843302cc11182b31036275a10bc9911b1d08363cc87a51c5904e600a8139027e02ec8ad41fd83fa08345a08127177908360908125187107fe1b8837f174107f66098b910246362a004c009121107de004895e802f002400b403f801200fa0f9c00913a5078e004862083a7002433b41cb8012252a0e1c0090529015600480548383002443941bf80121f8a0dec0092d01069600482c482b70024396414d801205320aac0090da904b600486cc8253002435b411f80121ad2079c009069503ae00486908153002432740778012191a030c0090c55015e004861e8077002430d403980121f1a015c00902a9009e004861480470024096401d8012180a00ac02b001300240d28039129a018401d80610152005402b876a802b00e40308077015224e400a83850046009c4bf4015837e005400e81c301122414492807f1462132c4fb4027940628b41f580090c1a00740138617037a26840ad81450b9a56fcb5087ff02461f8450e89531d2a15744e38239143e1d9c8de4023815201dc1c28a031272018401c801d004e008c20089a102b605140df8015003a06f4044890500fe420c0fb908080ef018401c82cb007602a413e8057120d008e0548009002a070400e80230e7e1dec2294057802a070400e80230efe100c39f403b801200ec0f1805680c323fc01cc0390aca01da01cca5f00c200e403b80a901e60e141b6811b142a1ee41e1840b108e212c97787ed01d624a44ce814902e503ae7d29691126901de53287a91429018600489de807303cc00481bf037a047c22880770076015c030867f142a03ac01c96b727fd01de079811f001206fc0de8451002a009c2b580770275047e08f93ff138600ea08fc01d004e3bfc08f8385015200ea08fc027003a03cc77f93510aca00ea079c01d004e03cc08f803b00c204a41ce8ec08253018400e80270676056a08fc0f3003a009c054811f070a15940b0411f815200240df81bd08a203ee3ba832c81e706f40df8009273200240df81bd0ef61dd43b7832d06ce0ce40548a030f522832030c3ff00c103be85980ef250207ec87b40ef842a07f485e40eb8f524c5a03bc015003a008c05487750ef62162030c7650ebe3f8c4ad4059838e58fa02bc6130c1a181430b80572816288a02bc7a90f4a289a01dc03b150d002602b807705ae0b5448686130c1a18140df80150c2e008c0778e0d0012016406480eb00c224c4b0d896a80c33acc030840d0d5903ae00481bf132626544b080eb13390166486805700ee03bc30b86050c260b543068e0d07aa25940df81bd228244fc02c81f9122503be486805700ee0b5c00483f702fe0b540df8015003a06f401180ef01920184498896b03ba3d7498a840f01125ad2077c3f702fe06fc00a83d5262a16442688f5d035e07eca528e7481d702bc0ee910681730b943da4077942a1ea403b8a64816f052c89a40878ba623547d840778aca01dc2e98057121a007401380231386058400483fd119101de03b827d0b7224344a785651f1a046c4a389a914be0e042154077921a01dc4d08939002a0074013856f0aca022c5088a1f02ba0204afe4077816e16e42e985e70ba616e40be80570c2618343028015003a009c30b84fd0e3624b427f80771386021c222808b14221eb42cf85490a52145a05bc90d12ea24e400a801d004e15bc0458a110ad6020409d8e0f1439021e2dc80150046065c4c392e480ef005400e8027004613f479e405780ae29b2030ceb514321ab202fd3ad0b3d015e02b87a71429015e02b83d10f4a02a42a740599dc63b9498a4057921a184c3068605037e185c3cc87a5066e015c20a83f307f20fdc1fa8a0f137209dc706961a80af0e24054403d8ba613f42f3403b8f521e6c5164039837e06f452a8941061900deaa895930f1d00be39286850e4d00160e587ae800300149148037248a000422f846308da11c491a923d21524d04296893c8003016401b92450002492c017924f007a42a401c86e9007500f601e91fd006e49147c38f890436087410a920f243a015c8f640398002492c01e91fd00b200dc9228005245201a402f91ed041e084c907921d0912126c91a923d1142446401c80ef10a645549cd828f287a244403091b880bf0004925803d23fa01a402c802f249e00dc9228f871f120c1c0e48639008a541c907911903ae1f4c12f8251043219a490e923513b60364a108ff50532455201ec037248a08240fe8203215247b4183920e805f00dc922802f241e00f48fe820903fa42a418391ec807b00bc9078037248a3e1c7c4805f00ae51ac07991ec805f00dc9228f871f12086c101820f043242a48fe91ed243a011412f81f2800300dc9228005245200bc907821b0406083c10c86f7215247f48f6921d00024464795862711b64552000c0591f0e3e2412e81f3249e0004244923480030164000803b893648f2000c037248a19140028001245100be02c8005245200dc9228623005e47f410481fd040e42a48f6921d008a1064244849b112e494491a923d22aa1bd425789ff01de217488c932d04aa4f7408c831d231500be02c8005245200dc9228623007600bc8f68215215201a4a3588a10936493c88c923d0dbe)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xd26168838927710a2e16b953a84bb1994145418d8cf61c9a01ec03d088a29d201ec42b0f4a0fac215803d0b86171c23a89a312e226c201ec18d07d609741c7803d02f210ac2d38421084616044038a611f4a26aa12ec475007a05e421585a704ba221c750874b0846107c1a4428ba66e11740388334831b0fac01e842b0b4e05e450281351fc61d942e0825d110e0a2c53781350b82163c2c6875f27c64d741ff8e7d0d8e1b0c0c6428b870e24ec510828b1345063601e842b0b4e0f3c210842302f220fc3f8818d11be226443c847b08fa1cdc3c3841d091e007220ec68d0e6e028c01e842b0b4e1074211863b09b2178428e84b3149d123e52094252c0511f63be8679130a007223dc15b0efa19e4286801c86930d242a1425f81ae097a146c3f70bae0a342fa41b38bae00ac0d94479817a030c00a4475880a0aa453044598bae142c2de817d035a4bcc47e802b075a50ea01ec03d088b1e6c215428d801206ba01ec03d14ea0a341f5c7a908550e6616b9494872b144c0a7812b28ed0e3e4b88a1683471b1c2fd40558802047c0d5403d9292260421581a3007a01543d48a1680ab050c0a3805486732274175c7ed02ed015620e841f13560fdc0d593ff035e160ca3e82eb00aa01c4298921e85d71e6c53e41a3885600f40d1833908b226acadb836d07ee0a3c3cd841f0846170c29e8887105229f42d287a50b7a3c441758a8d28fa28041c783992d86046c18481c713b1068e21584590f52170c20e841f134616943cd82eb145e3db47b3847b03450ce622c83390f5225da19cc9630b4a0ce44c785d9083e108c2e1853d111620e47f196bf12e61d2c1f58395068e1b444b743398672111222cc5c302f61694175425f8446097a0e9c3d507ee074a225c14d1a0900f6215879b00790a3e3688358807b0a3c4c0803d084216ac2258a891376170c3d287a9151a28bc1ea83f70da25b0c50089d92712071c092873b1eaa1872225c9ab0b561074211841f1d421d2c21587a50f52523c443887b0a3e046c092844b1d72285c229c4050bb22f2cb65444b94521b444fe442b807a299a1a4c14327fd0cee0ee8348807b0cec53a803d128a0fe42158773108910ae4c0844b067610ac2e5845308b2051c4ae445988b216b40bc82ea88a7172c22c85ad02f200f423e8944885726ac19d8a75007a116420f96bd028616b420e8423128a1d2c2a0888710f6147c0918948867700f422c841d0846112c2e4833b02f216b423a8879085611141f5851f0a3a050c3a7811b024e1cdcb5e899f0dc6266a215c33b07e2112c2e484590b5a05e412e87ff1d5a11d443c8185083a108c22283eb0a3e050c0a5874b091d0cee4c0842b0b6e11e4229803d08b215bc20e8423039651f408d84af134a23ec28f892b067621fa257c03d085616dca3e811b08f2112c22c841d084605ec23a88790a3d10ae225803d08b210ac4bd81cb134e0a3c4a1442b88f2112c2e4803d08b21074211842b02f612bc435886f110a21f425885b928fa046c28f44b1807a108c20f896310c65af2257c453007a107421084b709721a4c34d80a32a2a26344b380df12c510ae23c844b0b92114c01e841d084211d4215886b096e12e4346869b014654544c6896707a60b5ca5796c288f316ac22c445388b216ac2b78a3709ba11e4a188a7509ba11e422585e70ba6170401e8459083a108c20f84af08a651f41ea811b2a72147c43c888508ea14ec0bd874f133d114e4b1892702f6114a257c03d08b205e425783eb05d60fcc1c395390e96050cad444af883a108c210817910860fac43e874f0a3e048c49b448f807a11644938937024e08a4499447d8e960faa23cc5b71492138c4874475884610842e4883e88b315ac52d4453828e0baa1f5c423083e0faa228c5e30b7251f4a8a817d0efe4e0451e85288897159453044458b920baa20cc3e7028a035c20c442b883a108c21085af085500f601e8a16886b129400e442b8d26210219cc17913010bae211841f05d5068ea4295010f2d00f60d18a49085616dc01e856514c226ac19c894888571e9c537433b90d20cea20cd20d02090c461ed92e70176065c06081f68347068c3ce856b14fa15bc521895d124216a420e84230842138c19d886710da21ec25b87850a39068e2b581a3062225221f5c25d29e10c464c0831114b5068e0d185b90ba21dfc2b287a7095629fc09a8955067226d4069840506974ffc4fa900526e1068e2e8959d0b5e15942b78135010e0d2c1f183eb12a224dc2e5814b03450fae1f18339147e2794505891709c60cec06b8145288a21921a5c5d12b3a15bc49589a511f6265c271834a810f10149ff9005010d0d2e15d83e10ba256741e1834b08160ddc1be899f13e610145e592f6869716bc2b7841d08422124426886d10d212dc25c869b01460cec97389c88677107420f808108e90ce62e5828b26f25a42192c3c106fa51041a843198292220218ac5b907b64b9c004819686231074211830d8b5a048c1a99634860f1d3c00042eb84ba221c29e42c586a63b6a161c7e12c3d0a662db803c852b174c2dc85e6851f172c0bd8423084215f414741a382f6108c2108581100e068a147c88705150a3650b897114c10a2e211841f028e14f20bbc07f06fe05da13ec5230aea149213ccd6301ae32e213bc22b073e0bcc1328a3b0096) (ReplayFast.packedGroup 6 0x3b6c04080af020102862d987991156348a029c00d188603cc59480a500a6039436b8485196a1434050838722d602ac3ff87e120ae05a40b6913d20ce00a42b793948157122c72740a182be44f40a28ddf0f323772029cb29014a16dc2e89381128a04d42b783310cbe3aa4a9b940d0d121a1c0298e950fe21fdc97787df023a02aa029c0e5026a2ca405180af0142136465a80531a42334c674841919f5014e09a83f90efe0f4c1358037012251a4029807913ba1da2055cc6f1986329415e8522814b16dc59485d31dfa5af4368853d00da15ac2f380e30dae121409e84f90022461c04581fd01024292006ce31001a03cc62180ab06d62ca4b0f80b10fe21fdc05292ef103232d41438d0f09960b0431a428791aa0a2c113ce4f2b7e373a055ce311652587c05887f10fee4bbc40c80a5044e32d4143828b015614bc6b6850d09150a2e1e9828a850f11446ef8d6d07d23f02113cb290ba204d465a811d8a1a357c6e783ed1f7902ae669901b1a4502961fb86d12d8615ac067813d0a9e4402006c00d188603cc0528e311652587c3f887f725de1f7c055811d1986397cadf8ddd070e4c6469089d10ade38a208ecb290156587c3fb88710fe24bbc05885b30d261e642f68cc50af24e1c6ef838726321acc45240abac3e1fdc43887f125de02c42d985d1026a39342f68579196a4e1c6e740a581e62ca477e96bd0da215aca968551016202bc683400d9652310c07985c1001a172405884d10a161e642c08d6a801b00f459485d1270204d435c85e91c7e294c6aa8cab1b8a0af41f680d7028a067c3ff88030fc220847cf8e9520ae0a141438227014a02ac08e800c8bd3174409a8b290b66587c05887f10fee4bbc4388cb50bd215e472685ed8d26585a2f4d339270e34d22e0cb29188603cc2e983f71dfa5af4368856b0aa202c42e481352d9d154609e85c10d66033c88a9101024215422e0c3d32a7228e444b93c10b81172671f87991c81170603f90488b03406c3cc87ff058638fa2a7c1210246367a2a1c5ab0e76591210dc36b05aa0f4c354822b043654d4393454185ae563a29ec5d1026a25149c08efd2d7a01b480284db0ee6024a080d2e1020114ee27f869c8a5f0acc11189d6831302c42718188886310040bf86a907ae08ac1698f8108623eb407080c500ae49344c1452d81025962292c3e9028a048cb5042c99f3e02bc16487f70fbe148e040964e8a274b8c74a44b1965212c46fb83d50a2601d40728cb50a1a54e40af948d2269144e0799529023610841ea8b290a260fd465a884506da54e428e8e5f1ba601fcb31451d8f32393a289c4211652134407286d7090a4544286c0d71abd142e72f8e4109d2397c6b68e41057a16bc349810289a333143cc8cc2898b53bc3d992e488330af404084ef0831040e06b81030fb21f6c977886d2a664ce225cc3d9083912c607981cb1bed10ee2d9835081e703cc725442b85a625b2212c7a71c990d1e1f3834683830b4c11583db080205fc7c08fad28ae015c153898301ba036c0e0924c84bb031caa041c18b120702079c0f3096107d620285d92c224ffcace8ffb1f6106f6172834481e7392c21580f3098a3ae422240f3885613141478bd301e61e942ec96bf0e963f8c6b58ddd0da213446d287f105ca0dcc418834481e71764b5f875b01a64e0c59480f30d86097433c81f509ba139c2768e311c36009c21d81bd09aa3ffc45041f59abe2ca41fb8fe303ea034c21285d92d7e169462184b907a6142a25cc74b0b4a142c16b958f06da365c25c8dce8a17365c6e788611a1d10961c484b7069e1c4c286850b084a334a285c50b1b9d14366058c230a170de4a8244d19b4a145462844cb838e365a262c79b1c9d10962128f9e89730b9428a95f7068912de16b834e8857392c21584b18f5237da257c4e70bc111d63cd87a91c1510ae7258475085612cc222442b965211d421584af09621e6c5f044b180ea54b416a85c70f36348c6298f9f0fe24bbc9c395191bbd10ae23a84b1085612ce1fa86cb05aa588ca17809307421ce497f82a288eb11d422244af8f3612ba23acbd308ea165c59484b3196a343c6af83d5285e0ab42b180d707da088c40187df10420a1c35c937d0b064c9c0518bf68967165c5948cb51a1e357c2b187ff0fc256bc621447597a62ca425884b308ea0ab416b879b1ada348c2b180d7142601fc4018e410fbe3e3c9944475965212c4259879b08e912ce25982d7096212dc5a38b8517c22dcca2c8f9e896f12cc16b84b1055a1e6c6b68c531a46035c03f960a89672f4c25885a50f3635b462985630ffe1f841a8952f1b4d12c63cd8cc4895f1e9472f448f8d524e1223ac3d5165211d45c28be101ae0fe4a9d80e5174e578422e44759abe0f54a9d815f2a762ca406b80e51b9e051415b913688bb0adc8ae445381ae0fb403f82b71d61114680d95bf1a6911163d28e4c88571e946614423ab1607b4039947a884354a4a8a85b902fa1dfc2e89381128a50c451e84512afe167a20fc2292d1e109a20ec5b92a1e065c024809787fa094404b92fc87ff018413b43eb8ffe20043da88352cb50d6eab3878686b345a49c3411586b604541f5429787aa52142ec84050efe05fc2cb937d2b6e0d6420882970636114a1f5c07302c10e3e11584030d960b4c73e931d0faa1ccc33380611475)) (q (ReplayFast.packedGroup 6 0x198422d807f28d2075c328806317c6031435b8ab28d2341ec3c290768cd3024439287270cc21aa4b3486910c4a01fc328c13d03fa1b0415b906c8c57159c01a897107a6177432880910a0e13ac31589d5041a1894a9c959303da4ff43be462b89d6177428380910b8201fc31546518ace00d44b885dd070e0244334850709d61944ac58ec88ca3024432886b48d6f03b435b4651812201fc32846698ace00d40488779070e25c42ee86f72b16141c27586688def170449f807f04ae1bd68518785214d08be65d80d71ac900be01785010d521c7c36d85ff045e09a413280c503ad08362ee820d0f3638ba376c6ed21a207ec93a46ed84225ab20fccd3d03f2081caf841f9a3ca07e48fa46eb82d641aa374c2d104560f4caa1863c867b077419e46e78c021b9630486808dc74a5c36f92d30dd64b6236fc6e50dee4b5231ac1810fcd04e62b3813888b701fc22d402f8e4a00bc36d425d9702035c5ad4139806a04e416b8093006a04e41cc89712a5a00d416b86df0d524e5c7e5825d2a7a08bca6985fd0c691b7e0728091006a0b5c2ee85011d911b563cd8c728d9b171c3fe85628d831e6c6a8445ba4a61b9c22d90aa8d6f414c101904a8d6b1a7404186a32c2a1ab63cd8bac8d471e6c5c5469d8f362f12348c4e709da351cb168dba82734ba401a8139071256dc1a485dd0c661414072866882734ba401a85dd0c661414a96866901ca58ac2eb81388cd317d48a587a504f1194686290b9040643b2308d3a3161604fa2a8c2690c72098a0acc1e702b250a227ad3871a6500d601a87a9161913263cd8df2806b00d422fc7a906731e6c6fe406b824a0ce42f040358f5200d42ea959d11860aa42fd867701ca13d4035845f0ace1202035c6a907520e742ea877f09f61c4c3878e8504d2453406284c9098e13048a3866908c611c4308914900d6416227ac0350baa567446180e50f5219dc2ee860d2296159c2804035806a12663d487a5162100d601a848d8f52123201ac75d0bba230c24c80012b4614dc3d486770d22039425584f5006a141a24cc4990c661774282848d09eb230cad1845e89331e8c3d58e550f56177428286331186568c13c8550891b1e6c3d28e10890313b46f2445f81ca19dc8a5405d9b6636bc2178dac806b117c24d8481091a126482c9149228e453402e8651006a13d2348c4f11bf519de33b8c948d131aa44fc871f0ce60072343c3d726011a16176876307f60e14a65832b150a4e2a2c2c5851f4119ee0ee8b0109be2c0a33bc0d71a7d13ae27584f11c3d099e06282668ce319c433b84630dd919de9168471213919c690f922308d6426a334c1811ae1199e1b789188c23184405f80148be717cc55c8aa502422be2332d4db2aaa09aa331cb2d09ca2c7a327c5c71599192e06b8d5c8c9349f486c82052545191e2e38ca88c8b1aac351801c8c23184400a463f812201e231ac6db0e3d18ce27884e71c6918ae86890b9040e43b2313c0032bf11896ad2843911e24ac2311c4ed1c41188627684e71c31187e2fe87488c231844a2d461d89da139c70945118a221cd2291c0bb0a45186e2738e368c2f139c5e3461581164e5403281ac8c270ea4b0886108c1f175c20092f3035e053c08f460d89ce37aa302c79b193d180e36593688bdb1e6c5b045e98f361e9466545c98f361e9459945c18f361e945f3413987ee58441ed80e31796004409c96ca8b031ea43cd8b128aa303948a541118036003c09f404381521b1c155400b8086002a010c021022253a22a7c0570e4514f605496228a47030400a451d8eaa04b208bc731022e145a286c3852979142e03f837f02e913469ec917a871f08ac3bf8403071e0eea265c6010c1d021e0438e090f32382a258c5af0d26040e274810285df11e4994421b84360bba02ccf9f015e0162249c5c71969123e0ee828513da1ae43a582aa8917501cad744518b06498a212d4592c3d10663d28336871b124c38e403d8fb21f6c3ca87e1071a3a02006cbd3001a03cc01e879d1c9e1e9c46a8e4c86b705844f5810f25c9089e39e88c1044d0c463c09358820316e418840878f3a1e9c72f403d81e600340438100803f00f400f42ef807a223a113c03d1119086e01e87b6829b00f43d840a1807a1d42043c0a10f3a021c727411d845a0532050c3c30f3a357c7278b2911c60aec0508cb5023a4bbc423840b06ee373a043c8e3010d0406212800c81430f8c1f08c6e80a70f6c20e400d97a612c46fb80f3001a014c05082d509fa086c46a82991652310c1b581010fe24bbc65a9519044d0b269d5815c850f1c9c346807706b504062d983511f3e337a055c2530e490286079856f01e6310c006805305322ca40508cb50a1a040405587ff0fc23e7c76d856b1a2d04062e881351a1e1cac08e40a189fa0a642db83d305ae0284ac787731289029616b848e814303941e982d70d520a2c391872702be195c36d845503de024434492dd00f2273c13280c5017e542ca6d82ef0029014e079800d1886014c2b78b290142029428e8e4c814b39342e89383270204b44a28135079e02942b583311c362ca408082c91a1d040659480810ede0f3c98c82d10d560db43b689e30122239484781451bad02965948ca5191202041bc88e50ad632f2050c5b70ba63bf429e80d50ad654b42f384dd09f2028472c8e291a42) (q (ReplayFast.packedGroup 6 0x14b23d7d3871a763ab227ad6990b46382c6298cc50516377c1f4814509be5a8471581230ada396a279c38324cd13260e78c86872f410427a43478292051c563424d8f4a311a10cc3e7043109161268244862305241a3430997f20d4463e42a187ae08ac52b8a30823b047442d4277872e0c22019c03306221a9c03080572bb100ce169822b07fa0f6c0be8a3b04ca038405d803307760a8406e827687ff139c2d18f77077301ac68e421986f213ca0e7c1490b61070e039935a82b303ac1dc81c281d31ea410c80e907fe568c26441518ec60fec0be83d9070a078c17681b90a1a0564804801d02a2055466381cf002a0ca43a8c23106450ffe1ff80e912e21e6c3a845b180fe0de40ba43ff8b620ffc10c45b18432180c07485b10b931e6c5e745b184320b541fa80e90f364cd4301836b1b2a0b542d28c410b6232c43d7802f1b96218468540e981d2189c10c80e907ff180c30d40e98bba03a43e083ff11861bb225dc4bb1eed0ffe4b887c10bba141401786b30b920ffc34d92388f831f0410c86030f451f1e3cd8aaa8f831f0410c860308bd1f0607482190f821e6c30182d5292a312477587f70fbe3ddc59747c1843200bc301876a8f5f0e1ca9d839f13cd03a63d780e88f6f020c85640e981d21e8e3cd8bd88bd30f2c5d28b9517a20b94093958c836b0b040da40e98432568c074860501d217a410c80e9005e0dac3d187ab09ce1e6c3e08c7e8f571e6c56747a38f36319a074c2192b46177407486ed01d21edc3e382190f46139c7bb87df109a1eac1f183811d991e5e3d487968f471e8c19c47c7805e076e3cd87a919e503a60ed87b709ce171c01783ff01d23ddc2e387d925de4e1c106c7a51ba503a601783ff0166139c2d19519055a03a42b3820c87ff17743cd83fe83b7086416a87b7005e01d4a8c83f5069e033c20b809307420db43cd866322120b046728ced03b65a323e0c69b0ca1076e17281db0fe11ede3db85808f7317cc09e91008f6f17243db82188c371e6c30d47b785aa54641fa834f0ac204e23d8c79b16111ebead182188f5b139c566467587f64eca152c6c90ce907ae0f582a48f57180c6fe46058f5218123cbc79b1865070e1c281c28f2b171c45a4779a70e374a3b4c3511dd633923a4cdd51b3a1cce0a283e90cd115ee2728cb885630b942bd82b08e570f9c0ee900087bb1e6c55f421987ba25c43cd82191ac9194605982c11eee1f040da42198b4a0f744b8879b043238da1ffc4191a510866017879b07ba194430d83ff0bda2de455585d70e5608621ffc3dd0f36194430d874907fe1ccc3cd861b07ba086406a85f519751cce01783dd157e1ccc56743ff805e2b846338c050bae074c3688d1d19ca049439d83ff02ed1d261ee879b0ca2186c3b4802f030a198c74a87f710321de429783cb044605e45678b090d360fdc1f3841b0e920ab41a78afc8ef300bc3b5c79b1a291da6017876b0bda2de43b48aaa8ed700bcad88acf18ce14bc3e08f768ed3565c10c4651805e1e6c3288b7914262aaa328c79b005e186c1ee83ed0ed219445848a1319d91da61c3876307e600bc1f685c702f61b3445385e115c2050c44d8223079a54c41b2475789ca311a3a8c7a51c89106e77580b508351d261e6869b1dd602d43f887f7263e20ec40c95268e7f25c465d452d879e5a8474a811b01460cacaf1826889bf137c4534229845204f2074c0e90a591cf61bc833a8e73071c120473387aa0fdc2eb81d32ca22f8c94c86d1035e4f1c0c9473181664fc22e2c5c5197513d627a8b808e5b0d941cf84148ceb19d4392472b81aa594237ecc651dd62fe237bc6f7016202cc5fe46f7abae2ac236fc0b101663002331c9cd157e02d4570422f845e2cba310c621164918ce37e86de8c4f18cc33143238646189a021c607008509461fe82508ddb12349b944198dba106235bc02f00190dbe03288a083c70fec0f141198c52046213dc36f04f51ad6200898283870f5c0e146898b4e17821eec7a907b9186e30d8b2e8cd30484b5043dd87ba18363068b0c87bb1ea41ee83388ca71e6c6f4462b8f3638121eec5a50c562ebc64a82a907ba1d946d88651828a229a324c5c7192918ae3d488c30671187e0918d7c8aff2e941b78b948af31cec1b982e5024a15fa25dc5a30fb61f7c436889f097615e42f045f1965a2bac35e8b2e8aef1af46fd454d963e1a6c56c450781ee4262019c22b00650be617c8e3885eb1e6c58e402f8ac200ba01ac79b165d00be283803505ae54bc01a85072d860fcc1fb82f5005e04e6b49879b15562b3c5988afd116a2c22031d58b00c5009609c80248a0f00bc01a89710b9113ae30f877c80c756443ab806287ff1fac3f6887b113a15dc2f042f592e200d2136c1ef2aa2197438f42578fda22742f041e9a6d659f2019c1e703d200cc1dd403f85a217c40f3803e805b00b4136868d1b0d07a617a81e907fd04e69e493988143160c2a64063ab2256e40d9402f806a54b42b38561006a25c41e985370bba00bc3bd87750ede024c16b80910dae141c275820d00c61974a9c81ee80c71bb404191e3217243d487990f104ae536c0db86530e5219243c5862921de1a0c050402f8ace158409c803512e20f4c2ee862b05ae0a2c0498389005e18242fe80632aa21c94344850080c717f430480910bba1ad433485010d12) (ReplayFast.packedGroup 6 0x19ec574413f8bba03a41dc8225072e177407483b9052e04fa1cbc03f072e15ee3d48dea8a0b207c41a873c888b051c1a84397888a0e5a26fd53f0e550e5e1dc8397007e177407480f31fc616942bd8dc2872f0ee433684df0bba03a4079803f072e0ffc2d2850509ca30ea282c03f1b21137e01f85dd01d203cc1cb83ff0b4a137a1cbc03f0772177407480f30b86584c27a86270a0a1acc1cb88b324722ffc34a8c3e8b471e946e4457b829230ec6c884e586e60d4226fcd75183e13261bf8350872f1e946c94351872e0d42257c5750f89111633683b887ff05240a38c84827f0f541c393a9027d0ee601f879b1c6d0c263f685b0841b572c2d8403f8f5200fa08ec37d077a102a01fc7a5023a37ec01f811d041a0a3c138420d8f4a0ee401f811d01d2083472683091fc61b449ff8d9b0eae374c0a187488613170c3688308841b047431385dd01d200fc07985c307723a843a5811d0b46178444c889d10621fb47f18dd30292073c55e88b306f22bec19d834915e500fe3d2811d077208346fd87a519721e94074803f0d6600340a3956902be344c34d91b2807f168c07485dd01e6189c0a385c70efe1784453889907da0fa49778dd31e6a035401f827915e508361dc811d041a1e946fd42498f4a3272106c20d01d211142e185a304920ffc3f0889b0af617821ffc7a50df9092622284af0cda09221c9d35d0cb250b4384424989ca051c2d1875707fe344c6cd83cb0fee5a7c40c8393049112be3d2866d0b860c2612685a30bc2226c3f088b31dd6338a106c0e9088a170c2d196130cda083418487e1113617842728bf918fa11ee3e48c8c86131e94184420d8b46051c10685c309ca1de43ff87e107ff13942d1875706a2366a106c8a707d208321dcc11d04e10e5e0908c2486070f44a9c42718f4a1e6c72a411d823a07d40748271001a170c2ee811d0b460e5c3658e7d0c1a1d2c2f08899110a4d741988303235e3ce41dc8500872f03a4138800d023a0ffc23d815f06060e5c56480e50cee44d21ffc3ff00190e5e13885a301d20034181860d072d11ee2ee822484e3047426f80e9001a11ec03a85c307f2168c2ee86210c1608941c4815f2bc209c4257889d0fda1322138cac704e22b0a305c62107f2168c2ee82250712057caf0839709ce2c141388aea88f7047426f8075023a194426f85dd01d200342e185a308f604fc30d8899113a20c43f684c9158e2b1456182e5043111ee32884df0bba03a400685a3027e0e5c2738af7160a2bac1728fa52aa608621cbc5c30bc2229c44c83ed25de0e5c577413f87aa0fe43bf875f26ba0e1c145860b27c61b0c363876108f600a40ae813f144a066a328c0e9001a05240a386210d964d746434621828e05240a185dd190e182e1fc875f26ba04d41c395190d861b1c38887130b1a0d9c520847b08fa2754a35860b0ae218ec250461b8f5a178226fc66d0b2e033c074800d09be13d40af91030966186c3988acc8c37039437b913501ae2adc57b8749160913d61fc875f26ba54e41c384ad1cfa1b1c1cf942506c5137e0a18149028e321c256c3f90ebe54e41c395a887ff32540a385a31a7e35ec1f68ead09be1ffc6f2887b06460ee62b68df4860705240a38c80844b1d7c9ae8225070a1b0c363847b0ae104e61578c0c823b0c0c09c811d067203a41ea86d12a720034256879b0772139c57e8ae113de2cc21dcc5c30b46178444d889f10f61f7c1dc83ff06463ddc57e43ff9b420ffc59843b999ca0ee457044bb838e07748ec44ad87aa0fdc2de96a924c627ac0d54139823a0c0c19c80e9001a0f54b4c813906d60e24256879b0c36198c27386210f561ec427a867f0ada051c1f487ff16622384ae7870d1e2909c61bc8270895b0dac1ea8edf2a760ab43cd84bb09ce2b3c5708b3109ea2bd40bd83cd0d3614243ff82230afa20542568246827303a400683d52d321e6c328866309ce18842b681388cc7168c2f084bb0ea60db49d4461b8b46319c570861b19d919461ea83872a764ea415684bb09ce2bf457a8ae109ea0f140e382230d364a7c3ff44bb8b46178444c889f25de1f7c25d8f7709eb2b3c9bb8af48977319c5708cd701ae3cd2181c11d067203a400685c30f36198c181836b09ea3a541ee8c050d36139c25d44f58b461fdc3f08819113617842738ae115ea0f3434d95a086070c0c1ee8c0518361a6c27386508607168c3b487e111361784273862115c22bf4a92856d1661092605a869b263e0924090830312f90c8e39d965680670b4c019411d81d213d43e0833880670ff41ed817f045600ca01dc3d702fe0ff41c282ed2ab22a14194948329020c8c01d811c8f83168c1cc828b07ee003425b85c30f361f041ee8c2709ce095e12b81ce8f831f0427387b115fa1f260a487488f83170c2d185e11166226c1e78fcf15f91ebe0918da08c37051c1f484e7114d14b640288ef204d13d607485dd0f3613d4079833907b603a4b4c85a3051614b49d4836d0ea6186c2f04753913a1fb43a98c8f039e1eaa3a9c89d0fda22649778147270e05d403f8b088a5b03a414596990c36168c2f0889925de1ebc65d44f58f365a6429684f48e930dcc3a9452d8f3614b419c828b06d632ec3a48c488a5b1e6c19c85a307a60b5c1458cbb189235943a481470f5e0fb425b83890ffe0e9c1d487e111c2)))) (q (q (ReplayFast.packedGroup 6 0x1f062d287bf9d5a20043f687ff10f624743dcc74b0a6e1774add926906da1cdc3d6c77d0cfe15c23b4c7a90f4a2eda39fcc5b192e0da45f74339801a1cfc19c81cf12e200d42d287690f36159c710479f8ce61c4438b868b00391de63cd8cba8d7b1af465d473f8672018439f47618e461c943a9c673004d1cfe3cd873e8d7b1af465c4339801a1d4c0e787a906721adc3b0476d84460abcab5476989da1b323b0c7650bf61ae46778baf1b6222e4411872a8ea701843d48c948e931e943d48dfa84931ea4124455b939627a20e7cd2b039e156a39ec4ed0bc1073e33681ce8dfb0fa432fc14b114d156e3cd8d64844b1d9411245418ab61b4a19dc539000109d644495ae80c31d2436880611a55073e3d48d3e80c309d457b873d04ea1ea437e85dd039e2e3c0698ea10cbe176409a93832b262e3415b81dd00c210645cd406187a6150416b80610eda3fca0e7cea10bb21d4c35b874b0bba04d43b084191af20de40a481cf2b960cea3b0c3d30ee615023a9c5dd03ea1d4a3a4c2750f5235ea39ec27515ee09d43d486fd0e7a101415485dd0e9203cc3a687570832338a3abc5a70b8656bc3f0889b09e217823a9c4191b051d363d28c188e9307d437e473d851e35ea398cd9b0f3e3672278c4f11b350af615e82b319c51c365f187f88897112c384d60728f51c1e3cd8b9c8dfb09d437bc79b1b391bbe57b84ed1b11166e76d8df4831b13ec0c64275a83209d2146c5bf28fa0a340cc42758f5209d21f5c59b149909d63688338845b08b4a2d427382f605141f5819f04ea09cc41946ed87c626da374cfe30dd91b3e2d9832482b71d7c9ae877d0d861b1c0ad46a78d961c9233dc2e507ce1d32331d56f2a2e1c7a32cc8930485191e04290ae886b052c87e81a685fb0b940ee8fa5029643f210ec3c911c20bf2103c4d526ae10f421a42058c8e0814103821d21790816940820521ed191e95790d5041249e230cc1c718c512be63181c718f507b60f6893e82e704840b984af06a117a60ee8d60895f12bc3f444e98036003cb3744db90464f521a2c5cb1c9509ee30386cf0a79086e0a2827a83c30b9440888250f1620d41a241df83be078410d4425966a052c59e441b82962e921a5c8e3069501ee33c8056807b1b2c73e875b269d00de01e8bd5006e01eca968bc70836037c14582d7012654bc2b2836d001a2d6c5d2861b1729106e06f8b5b0ca22d14551961f0fe24bbc5c08bd9208225c4006433d97b22e943a78bd280f700dc5ea803d00f60b5403a80cf067a2db45508b43015e0b04884433d96de01ec03a8b450ad63bac3fa882b06d60b54049836d070e17a203dcbc709d2033c03d8647084a0cf420d8b3916a21a6c368931f0ad62dec39d8b82867b2cdc5a786d10ad604f419e441b89b615bc04890490d36106c0418b4089b72a4c368856b0f7110965c085cd09b62cdc2128a9489b7136c548869b083513a60e5864716de2a8c5ad84e91701106e1e582230836186226dc4db267118661118a9107961862323c6470ca310845ec464780f62d1474a87f710322e045b7852f1545106e159841a8c330abc20d403797aa00f430c80368a5b14b47d24037806e2f1a313c6790d4e1c9a310c3e1056a512a01bc037175d148639d8520806f2f5401e879d006e2d6c0fa8bd8806f2e040ce8aa301ae188427f80e501222eec5ec80830ba2238c01b8ba503ba4172310caa301ae0674072862117b217444718037174a07748b0462189c615bc5dd461d874208c493746198c322eba30dc2e5122918663ce88d517b118363ce8bd88b474dfc3ea945d0dd113a680d84dbab0214ba1a6c34d0dde58f21a6d20b0e02490219ecb652b662dc215ccb3f1762049c5c7403d97aa182c01e8bcd0f322f3c4718ba308422d0c336856b17262f24141c371123100f6305803d0d662f5c349879905060f540e5842116c21594a9c8be102be168c5d64283819e445403dc07b016602c459b410383ba2d9a03dca91016a2a5201ecbc717ae16bc3498799007a54540e58421014654b40818b60807b00f4a96807b16c22e2c5558b4d1dfa0af427480b101aa144a03dc3d327020fe42e889450d720a0ca38841506ae01ec59a8efd2d7a58447f188c3200a136a03dc2ad09d21a4cb0f80b10fee1f7c3df81070e0e01ec335820926ea24fa141c3f915222a4c7f1866d0ad6105454d8a99154a0db448c403d8d2616bca96803d02062aac0588b4c807b4e041fc86b905060ae401e82bd01ae238c4b88b3d001a0cf47d242b99672587c47189710fe22df430c8b84850725143a593810d72067454b83ed11c625c43068a9b154e200c40082b903ba208441a834d0505040e5c58aab057a040a306c8e312e22a6c7d28b288a8f028ca8a4421928a17449c0877f02fa16e4a8a8421286228f42a3403d81ae0af4058803d1d2102e61e480b88c172ebc3d38bd68b47052c8d9434b81a6230c2dc834a8af70e5c5dc87a717cd0e5e3cc879d176d00fe1a18397077200fc30685a30af60a3c30588b925de22642e386270b4a1782306c03f0af655a41cb460b8f4a32ba1a5c5d9080a1dfc1a54343807e15ec09fc03f07720e5c14b80e9001a04fc33685a5068516c68b181ce868736441ff86471b8632a41b982e507d23e941ac8795114e20043a587ed106a39f41a185b10ada142c59345b18c3a) (ReplayFast.packedGroup 6 0x2e2a17ec79b16f109ae1f682fc84670774135411faaca08cc08f430b838e2fa217cc70f0ee20aaa09bc79b026d0bc63cd8b4c85730ae430f8121024a30b214ec14909c90a4e2848520851b0e849a74233846600f209bc137180909ee0938bd084ef15dc6fe42758aee34fa135c3e90869097e1f3876c849716b4b1442498b560c8a116c25f006d08961ea828c840f171c1a241fb8b4a00da021c5fd0085078e0e78d2c83b70bec10340bf817e08b20e6c3af05f106e61e4857880d716840354021830200820d2c2e51ba505561e281c702a9056613b824082ab0dc418541518d7a31b209bc1c71835047e36586a7023e18b429e412f8b3a0faa096c48b2081047e3658722815301b489340898b8e1712017cfa517490096012808905f6081ca968769294e1e8a012c08905f6081c054802501d605642c982d3026a1232012c089007e0094017815f0152009404486b705f6081c08f82d3294e1aa49c28605025e02440a3808520fd047e04480a9004a1adc17d8207091a1264124877f08064db40a38f3100fe41fc048867d04f604b44fc86ae8153022417d952d040d02263d48089039a0d0c17d820706d62eba044c1cd05f6081c04485dd0f46100c36585fb26da39f43ad80271f7202a433c871d09f615c478881368113073408f87a905f6081c2ee802506d63c44a4e811b037218140a885c702f618ac23a85a50a121efc1f883e9011236e444387bd0afa0e140aa887b113a128c3d6851f0bc201dc216865482a314dc0a887a90b8e0dac0d283e9028a0de449141b99e22100c36585fb0449047e0e682fb040e06e408f81378e8e16ec20186cb2b3a39f43e5936d0b1a163c3ad80271f7202a433c843d0a6a136432081370ea2032208fc1cd05f6047c10341b98f520bec10381cd03f606e42ee836b03c6076c20186cb044b39f49b6875b004e1dbc6f3857083b7051c2d285c70f2e076c315812306d21fc43fa88850fda21f43dc930283c7171c17d820706d617746ff8c2f08ea14941128db483730dac30181db0f520dac3018797037214dc2d285c70c560da43f887e125de226c45c85e109ba06941c281e302aa1d8c01386850efa0e8433c879f0a9d06963cd81a483f700940e682fb040e0dac30285a508061b2c9b4959d1cfa4db40d9858d0b061d6c0138fb90a7a19e43a2871d09ba13ec2ab80910bc2226c3f081fb087a14d4338811b19224b7c5f841fb8f521cfa0d2cdb90c0636d2044c3d902fa36e4702838502a205541fd80891c1608c40a381a51e72079c3a585f883d715d49bd41d587e20fa45d641cd85f6081c3a483d12ae906fe2d888b88367170c249415380524132012c2fb040e00940a98eb9086206361dc87a282a7009417d8207031a10041a4848d0efe49340bf822b07ae3eb431780eb005e054c21f81f2831b0bec1038025069200fc3b44153880205fc11583d71f5a0d24246877f0bb2034c3588ea1249a1aac0e6876f0a2e5a2c267826a825f1ea4329402585f6081c0a982fb040e009475c811f86d6117a06ec2750d11009617d8207004a52ac1384025804a16ec3a382fb040e10042ee834f091a1ba4069936d025a10fc21e9485023e143c097408985da19d40018328804b0bec1038089031a117c0fa94ab05f6081c06e848d01a63a8414e876f0049063617d8207011210041b583d10712104c14980d304e1054e36881528113022417d82070da20b8475c845e81130bec1038401069e02240a9c03f0f361da475c87a91771022617d820708020d3c2ee8089070a0bc41ec81b304964f340a98eb903b6160416085c1031a06fc0f58487212e476cae981fb23dd06360ea8639031a15c22e0c5bf07b21d143a083210c2e1ddc02b94d103350bc617d820708020d3ca4281ab25e612342c085d70d8d022617d82070bba02241ec81b30b820bc42b845c188020d3c0a9d4850919022617d820708020d3ca4281ab25e612342c085d70d8e0bb40a9815501123b2427d85c082ab078c3a2874102aa0edc01380570d151b1e51c90050192455c7b484fb272910fe2dd843f026e4cc429a8a392c1918be3a2812d01a5185e3a287410eee015c39242f1854a4e143a082f1038917062ee8570872b18bc9db408981124f24ae6433982d21baa152c4fb054a009c0c6854e84bf185c55141eb8d9207aa0d9c401072a092c08f93cd0365081e19c81cf00c2081c1e886c70f8a54e42e085ed0d5a1de440188212a5e0b5c3cd8aab04be2de23e2c66d040d1d9e30085fd0ecd1e4612e8aa28ef33e942b18a9a8d8f081c1e8953900c2081c19c86c7028e19b429b815f01ca44d43cd822e8d8f19b43bc46c38f36323a2cdc3f9069e4db41c482ab0d861b1c38893a70039081e3d48baf0e920ce40e780610f520d0c64a83ed028e3ab43ff87e10b36169445384dd0f221aa43cd87470f8a15b41e78e9513e2028c21e848116264d5c252859529521d1c054878f277a1b1c103479187da051c1a185a5114e137475687ff0fc2170c29b879b0e8e1f14b508e950236028ca368dfd087a1d1c2ee822502be46dc293878523661a7c05493bd004e1b1c3c883a7073a3bdc47c47c59e2230aa3e0c6b90a59166e64a87c107da3ab43ff87e10f8a166c61647c59d5a1ffc3f08edb18551f0664a83ed1d5a20043f685dd0686527408d95bb0f8218ac11283791b65)) (q (ReplayFast.packedGroup 6 0x50a43869511215d06ce05286b7006a08b40d9424d878e00bc12682fc814b02943cd826b805e3122052c035005e09b413580a50d8213b401e86a284d709ac136c035045a0b5c14580a50d5209b4146879b05090a36048802f0f922b4434e4285805e1ab46e084ed007909e694a9010845b08643fa87ed0fee20640178279045a0bf213cc3c7049b0acc11180af0e7106d601a802f036a003435b824d020609ae01a81b3805e08643fb87f5103220ac3cd8b8b19ae048405781b3061d093601782fb049a0bc41a281370b8e01fc22984dd18aa095e84985670121093601782190fe21fd497787ed0ac617b4116c12102ed08662d3802f2b4e145417e41b5805e06d436a8103005e1e6c2d3843d171506d601a802f036a0bc41a281bf828e41048b1850a836b00d401782fb0b4e06d443b81bf041b0a2c19141b5805e06d42f641bf8b4e00bc096887705f906f63cd964b1809062ead394b11a39040e3cd8c1081bb170c39e4035805e00d205bc79b166100be05b802f0e9102de05b8fe3051e00bc2ee80dd0d6e040c20c802f016e0a3c7f180dd0d6e040c1e980d30d723a842ec83f90efe0f24a96818b036a303c1068dd2836b145409081a585d61fd20c5c74b05f62e245a58bab056e07740de8179106e20444108221050a03541ae40dd816e3f8c1478971005e17740068103083200bc05b828f1fc625c400680dd188e1f246e940dd805e02dc1478971001a3f8c08185c313822d2c06e8b7682071e9455e8aa90f922c1a05bc0b70bba1064081415b82960fa42d288a68207040c4b8800d0b8602dc0178dd302b62d7c4d685a504ad056e01781031ba625c400680b7037e2f5a0aac56301ae0fb426d4103aad2040c1e9942f05a21adc0179613075e0faa081c0b712e200bc2ee800d020604fc20c8c47086a374c7d287c90ffe4e345bb413f87f20e1c9ae875f2a3254e414892ec820702dc2ee841912e2003405b802f0b4a04fc081843517f1040e0aa8c030206303a0aac29d10ee04b45bb413f816e25c401782fb049a2f5c25680e504f2048401493d92265040e2b187ff07da05ec0d2964a816f1e9405b40bf80ce057205bc02f165900f62e188b2805f0d6401780df017e0d644b8800d005e3f8c06986b91d421d2c75c8297007a02dc604820d184102de59b8b3d016e2ce201ec0bf06b225c4006802f1fc6034c35c8ea10e963ae42d381030a2a1f243f8881d1a6600f4673410382062d8c5be81552b5d040e5b780b7174902fe1ac802f01be0d644b8800d005e3ae47f180d30d723a843a58297020602fc0ad813f155d056e0178fe30f922c12081c02f1fc6034c35c8ea10e963ae41ac829702062abc558813f816e2ad2081c02f1d723f8c0bc83c715362a5c1c28a94816f137c0de403d8242088c1e3837f055e071c2648e57031500be05b835907f200bc16a942f074200f205fcae3152e1f24558402f86b20fe405f96c3005e25c409f8103001904fe5638ac315822ab41e4815a817f0d644b8800d008600bc1fc815f2bc202fc0818ac715862a4c56083c903ba052479b8384817f003405f810395d609ac58240bf82be03942ee8a93027e02940118570805f00bc05bc4f506b100be1ac804307f200bc36582d5051a50ba017c35912e20034017815f017e0d642cb80e507f2578405b80d7228244d40a38425025a040a05fc3590b2e25c400683f92bc202fa0aac0af0fee1fd440c882b02aa06ce3c281b482b705e41c240bf843231b2017c35907aa00bc73e8773275100be1ac897107aa00bc0ad815f036600341fc80bf2bc208b463680b7816e06fc69940b781ca1e4405b8b7c845b086499c88010fda128c0a3850a843308b4643820d85ca05241068218845b03943c88b55169e0f240ee8ee90709056e9ae83872a761c440ad40bf86b203940178971001a0fe402182d70516057caf08023007e1e445c0803f09461172011c0bf014a4e5c01184550c7d00be1ac8971036600341fc83d5008608b473e86cb2aca0b549d487550ee2050408f802709ba16942f0803f11324bbc0178480845b0d641ea822d06b254e46368d331aba1e545c0422d845a0d644b881b3001a0f54a9c84750bbe124c1f68499094604943df44a384d62e9224ccbd1037e3732249cc8716b632cc62e83e7044606e223ac47509032d6c0358cb2845b0d644b8800d07f20b5c14595e1091a00fc11685a509022df437e8b50891b177405285708903039401f822d0b4a1e44366845d88ba2d521acc1f50f522c343d48649090239f4ab2874b175e36c41ac8c9489031ea42468765001a19dc5d78d3f192a3cd42d287ff090221ec2b682491be9123607287a90cee0bec5d78db106e60e2c8a2448b88aa54dc30484ea8903120436641bd86e206f223dc3bd06f61f3223ac5a50d9906569ee951b032909ee090827a861f0f140e3837f061d062e9fd818a888b0dccb2f443f87920e1221ec37f088910d623d8b5e885b1e9463e44138f4a2e6a1d7c4130f4a076c1d7826b0f922d7a209c7a503b6170c64683af17560fb40a3866887d71e9469c8b890f92303a1c2c2af07090ebe6078c191ba609ac5fc4385838e088c1f382e506e255dc3c29584853b169c5c48d39053a073a1b4c39f2d3509ae1b8826a8693051c0a486c2868b1e6c5fd43438f36309a191c6ad0bda1c1c1b8861b04d6) (q (ReplayFast.packedGroup 6 0x37c2178c02319c10bae0118b9885d3008c6d142e780463602168c02317510b3e0118be4857b008c5a442b980462f02159c02315b90a9e0118cea854b008c63142a18046342214ec02318610a5e0118c56851f008c61e428d8046305a145c02315750a160118d568507008c6a0428180462f5213dc0231c8509c60118d2684db008c58c426b80463532128c02319f9036e06d825084c7015c1db82a684af174c97e8f43002d09363cc8c9c847f1e043c1801c846f0e041bc8afe843f087c116c4032a05087e28e9598843b47fc283910a84330e74a57420d8b723e320fdc0231ca107ae0118c4483d3008c71e41df8046594a0edc02328e9075651a8fd2804f16fc23c8015004e06620e7c4c729dd06fe85f928701f244920dec0230d7e33c20dac0230d7506ce01184ae834f008c1df418d804633c41608b0e8317008c70e415b8f3a38820abc4550cb6122a086c023021905560118d988283519c0d7839d24c504fe0118e46826f008c688412d8046374208fc023196d040e3d3879d199503a60bd83c905ca0e6c0d340898046022206ec02301ae358205bc0231ac102b60118336814b008c5788cd51a6e0b04ab84089838e33aa035c0232d45018e0118b2a80c3008c7294043804637e2002c22b07ae0a840028262807f01fc857403d824a0484627402f857230aa013c3a128b5009611582d10b45008e01287a9004600bc6bd4023804609c4336802707a600fc011802f0e6210b42088060804f009c01f8023005e1cc4216803d12e20a3c021800c804f008c013403f804600bc398806307a6291c011802f0e62018c01381cf056e035c4b8800d0ac6200c4108801106a02b4b09803e80c7008c013802f0e6225c40068063039e13c40ad813f007f00bc01f4063804600bc3988971001a00f420980270b8e158c06b82bd25de055444c86b9055613c43a581eb0bc1010e3ab874c807f1e946bc403d805e1e946714027805e1e9457d402380460dac0ed4023804600bc37b40238046022403a81da8047009c0178cdb0046529c0e74023805e009c66d826f007a01ac072808907f2010c4b8828b091a057caf08022804f01ac0178c7901120f541fc802f0086009c0e78e7d0d960b54ab2811f27521d549a782f9076e0504352803d807e2e52013c03d005e284c013803f1725009e04483d5046e0acc0aa86b926fa160c05382ab0eaa01ac13780e501ae010c017802700c6240c26e923b0ddd018e013823e807b02241ea806b005e193c56285a512e2003401e92ef11321784377856d2a72018a044c02f0b2e009466d806b004a02240178971001a12cc0e78c79005e0292056c14b091d02960968c14811300bc0128af680d700bc75c806080c700f440087bd005e2bdc2cd874b160a052c79c8b26807b3e94582802f2aca0e4c57b403586fa213c3e19563023900be01a802f04e100d6017845f006a0b5401e806307aa5254a9d80b7014a003435b80e90b7e159c17d83d5014e5254081802f01ba022403580ac81bb13b406e40ad805e04da052c03d006a0b54031949507aa54ec05b802f014a10ac1dc85c903f617b435681d509ce197a052c02f031a00d416a8063292a0f54a9d93a906da02b401e80b7005e0bec2df9385014e1a340528483026d02b601e80b7005e02b43d140b7805e1f1c05b87ab0f2a1ec2031c03507ea5b0c017806302ae00f42d2818b0fea1fb401787a304f605da0abc03d0b4a00d416a83f5005e0f743e380b7078e0ee41bf84c911ca050c04282f5054a055c1c38a40831700bc3cd818a82af00bc1ee80b705061ec209bc79b1c9100f6017803d08bd040e048802f05fa1a740e382c10f6d00f601a8075007902b6017834901ba169405640dd8f363882056c1e901b9029629b815f005e0bf42f686ad038e0b040a591ba807b00bc01e845f2a5a00d201ec02f08be00f42b0800c80c71e6c624403d8f3600d4031826b0b4e0864052856d005e1a74311803c80c70b5401783dd15561f24a8c87b0806b00bc22f802f006a018c1dc86a2814b222406e4035805e018c1dc803505f6029405683d501be4e242e482fd0166071cab491050846058c08140ad814a037c031802f077200d42e482f1125e3c1c12640a5805e018c1dc82fb014a083435b40a5805e018c1dc82fd005e018c1dc80350b92284c2f64063805e04dc052815700c616fc1ea803505f6029c0e380ad044a51f499488910d4602f403f844b2125055e3cd8cd6815b04dc052802f05f6018c1ea85bf014e00d40e386a300fe095c0564137a5d2018a052c0630b7e0f5417d80a7014a56dc112947d2652224405e844b2ad2108c3bd893e820700bc0e384bb212601fc35640a585f6018c1ea85bf014e00bc052800d0ed600d40e3810300fe095a081c22305660f1401785ed02f60fb42b180d7070a1ab41f983870ec60b3a052c79b006a018c17d83d50b7e029c01780a5020606fc6334103806a14dc056c1c700fe424c048960909f6477a053d3dd2a36066a052c02f0bda0bf44ac817b20820fb406b83c50566088c0e385a50ffe200c0aa88150f6a0874410813905ce0ba434186990502029c05681de80c700bc0d98103036a029400681b30d6e00d401782f107ee0bec09b837f056e01fc0ab806306860b941f381dd043e08b40de880e845b39eca518f8a82af055cac883870ace) (ReplayFast.packedGroup 6 0x3792003c0c71bca16e418d839d032e543c1d486dd043e02741fa83770126001c1a4815b04ca534c37d86f3240d001e36e80070ef60d321a4d2090e021dec91f431b8dba087c2dc817d06920f5404e95292a2a211420b83772a5a49bc30e86b302b63dfc18d856b2c850dde15680a306ee1e6470c8b1d0962329a1bbc7991aa10d2606386dd043e1e646f4421f8b72174428185e682b71a4c34a8cf4818f1e9c257818b02b6238c6de8d31018e30dc1e0821f006e0ddc2b58565001a0d2458b8d4b1bb2385210fc0c7186e0f040c5815b11c636f410f856b0aca389400683491785087e476818a818f056c0c5821f018e23b45e1421f82b6062c10f8036895f1e74710818b11aa12ba259c41d08eb0e2c84c41a98d5206a21ccc2df02020b8215cc399057107f608d952903f9101e091964d2a8d0ffe1818dbd02be4f5a1a4c14906ee5b1219cc4550c12181c00cd3470032006c48f431981a20ce40e9430986f235ca163c13d024e0c22145c0cf00c60a2c09e82c6861300dc8bd82eb87020dfc17342c7a202049e23a82bd05d6049c1a442b387fe47548e6846323a10756165811d051e0df41de86ed0566003208ec10d02aa03741f183bd06fa0b1c08e86ed108e003497781d5033e1d940a2812c858f0aec05b42b38c06076a10fc4af0ba256742b2800d11c60d2c6df83c31b7a0ddc203821f15ce1bb210fc3c31b7a0ddc1ef8acb18d60aec20583091095031e3d380c70aca00344718dbd1d424ba4159874b0532366c1638318818f0f0c2b2800d1942238c6de8377080e1bb457382ad11aa087c16380c704560f6c2a844af8f4e387a0c2c18503fa415a241c6e309061bfc37c929c895b0bb41f985408947550c10c424387a213ca0ddc5b30fc2090c82b8e950d1a046c05181bb09a90f1e24c828b21f50e160aa81c7026d0a769ff806d29090a3614e82e707820a3214ec3bd078e0a72044c0890709126606e811e892f033c145910a831b0b2c0c642a1819e4424145c6df05160a82249c18502421342178c18905e111d623a81548487238440a83cd0f0e26cc121409f813e14a2120d097048245e2222d3432689107e8d6816722fd10662b5844287ff1114236846723950f160a38149190d0ebe20c83ff1b890bde2d9841e831f144417b815c82ef04940bb4159878a05640c7428f821a0552145c28f075e02d4145428f816602bc1474489965a1e9c24442739b36048413944898f322c4a18ac5b9062a49ba22fd2a325521194868442b8ce619e411f44038a0a097a1dcc42b07720ad4201437b86f60baa228c48928c110e62bf93db171d0c7e1ce951285070a0c3128439063d112e78f8192889346c40b39182865f53b41978637089111168ea91d308c2473a20cc3ff028a32aa17ec38106f236ba141c625050611bc23090e48507436c23492b284ef106414183ed05f909d613a82771a89108e2c3947e86a31154a9b8661085109ce6cd8125189905ce0b9857306a1086e139821a8733238c5e242b38ba210141a59611025106260c4813718020acc2b2856b18c20a4c62f42b38ad6300417d813d1a1a04842b794b10fe21fd497787ed0566108c4718565073234042fb8cfa884715940af84f719d1107e1f8969e87330dfc3dd42b38e7611120c4cc01056615942b7856b001a06241498d1a83130a641cc841f0846062456c4423834a2b6a20fc1a515ad0e6656a81a58242069482b42b3980204841bf82b300fe547482b415387e60e1c1e882ed083e054ca654343816e0b5403542af879620b41234285821a018a0acc7f70fea2064415815884df5ad49ad93e08387539c0e196b4830f041c970818684834d84a484225815e144a0f0c5fd1d19074e068907f02da45ba0e5c147029232320d4c4fd0e4d064e7858e7302ce3cc2052c3c504460abc0e388170481027624b809d0352089401b85d703a656c40e583d5073202b4413828506860fac059869b014a1b440f140a5824a029204ec26f035217d41fb85d7035e074c1ea817d17c63ec45e5809d032606649e38589063610520d4c1cb0502072c031849900fe56dc1b683d507ee105c156956908be40141cc84931f62160c93781cb035251f40878451004e01cc993844b0bb2128c2118137025a088c1e681dd1cf6078436881548947124c0e580b6893355a422f900509260fdc0e58fb10bb2018222fc1cb0932117c1404499aad2072c096445f801a052424b947b07ee124c0d78583264e4a6c03787090396117c03f90828733072c24b83990159124e249949488a355a41fb83d514722244a3d8451035d125e0e5806289270b540e5806a891f4864851848d82da4612245c6310c6e1c9a224c0510891120e31986e30de21c0c96d4297853a1e7414b4481892e011c22340238046514a23ac0231895117e01185e888bb008c30c4037804600da10bc023042d114e0118cc086eb008c1ba443d8046595221ac0232b8910b601194228857008cb1744238046591a20cc023265d104e0118b5c8823008c5ba440380462bc21f5c02319a90f760118c70877f008c5c343b980462c3a1dbc0231c650ebe0118b208737008c69b4385804635da1b5c0231b6d0d760118de286b3008c65f434980462f6a1a2c0231c010d0e0118d66866f008c65643238046322a187c02318f50bf60118c9a85f3008c5da42f58046))))) (q (q (q (ReplayFast.packedGroup 6 0x67c1e482fb0686033c16b82d5041231548f180f921264d84048949122ee049c2af913b23bd04e6057813881f303e403f8411057a04e609c8f071f3d08260cf82fb019e0b5c27d87190122020c84987f329f2546c0938690833f0a140aa40cf854e0a1436e82d505ae067c06783cb054e10bc14786df038e0822217c2f1006d0a9e15382d70796067c067844d085e09c436f90510ade0dda217c4ff07960b5c0cf80cf0dbe10bc01b444d9dfa0b5489d42a785ae0f2c0cf86df019e09c482482a7087715bc04843c785aa5822104d1052a22545ca5191072226082482442a785ae067c16a80e5019e0f1a138c07f006d067e01b843b050a0d0c1e582d5055a113406b819f00fe027407f810501461374b6596a90016184492f419f8686035c1f682d70fb21f6c977881520363ab40cf800d028a0a9c3b2852f04e10a9e29782a6889b0aa421dc09d05ae5454b428a2502c600dc03f8565001a057483f956907890f2e01b844f05ae0b5415683b71a0601fc22680cf18760f2c057843b19523bf489d9048889b0274a8a80e51952035c226444f85aa354a226c07f02c6416221dc0d701fe232c3ec8573101910be04880812091101e2fb88010fda051c0ce81c385ae0b542b78091010241fc0ba815f00520db418181d103864f821ffc219028e15bc10d809107d3020483f43c185aa03921c8c3f3072104d63628134877b0214472423f87965622109c14b25e218820f7c2ad24961c5c74c877d03de1cdc93d9283042608fa1ddd6b52a464f821c7c3a9073a128a003c477000d0df6337800686f711c400340838106001a03ec07d000d0dde271800686b313bc003435188de001a1a6c46d000d0d262358006866711a4003433188ce001a18dc465000d0c562318006862311840034307889e001a15cc44d000d0ace2398006806b0ef401a42a9813a047a12bc383095903a61f480e8826704cc12b429384561872141c77f091109b608e835081b7036c4b4426b856a11ea08bc555022d098e3188480839b0e9c0e6423f879a19620dcceb9071d068e2d581b8826b08fc357411d8aca1584461806b0eba0004131806304d617540d1959d026a0aa40728499073a0a0c08e8111267a4cfc4809134823b09b40cb91330b7e00dc08e830f024a0d62141c32303aa0b42136c13d024e44ca135c5650509098e4b8804283f719fc2b781fa84a315ac2f285e329c9091611583d307ea0eea10dc09d0aca55a40af40818102001a10cc037043213f45eb87990ca108662dc95610432194419995152a52012404e8421001a057c2b7856b16b6001c199814b060e1d9c782876f088e0aca10cd569174906fe3908483165903de0df80f7209d085e07395010e49084616582cd056e350a047c0130036023a0c5c18b000d05460a88147090907fe270800683fb00f460d41d38242048c66e40c9a5e606bc4fa80c900122782064d0051472032207bc0fd01ee44a20c5c45f2b3e433423492a0810b0214003418985d60dec17c41859482098a0b2c48b088d056e338800681cf1284141800681bf10bc00340c785ca0f8c1be83bd0435029600380910c8d001e0638de50316029406f8007186e1b442b58184814b02946c48bbb01be001c21d8c36814b029406f8007186e3a5405180e702ca3b6c58b961f1f3e385467c879902b638920b2c007186e037c74a80a3006e2ef454f8ec516d61e645e1815b896e0b5c354821881cf039c05283890316001c61b80df1d2a028c82b811b07a205e40ad8037178a2ef454f82b90b6e17444a283f912e24e0c3ad8ec51b7a0d3c0068b6b048a3e942e585090c8a1a1c33287ff22a615f20adc0a50712062c0038c3701be415c08d8edb1c4e25144718971066236fc04881d281cf037c0c58007186e2d6476d816481bf2eec0c580df0fea21f43f892ef000e30dc073815b031231dc1e783f72d7a15ac0a181fd027a362c20396c504960db43c28415091a0f4cab7821122ed062607383890da214dc1818c8307fd039e06f80e71b1a1b446c683d1071254e46df83fe81bf1fc4977818b01ce037c5dd8e1b02b73e942fb815a81bf062c0738007186e037c5df856b05262ef206fc18b01ce0bec0038c3703125af406f8e211fc636f451c874306e6124a06fc7f510fa037c0c5856b01ce00343cc82491c4906260c587f510fa039c652824902cb15ac651415b9b7a238c71040df814a039c06f8007186e2ef41498bbe81bf037c0c5838705f6001c09e81fd06fe45ea073c5650315037e06f8dbd03161fc4977815b0ad6039a0adcdbd05ca001c61b81ff2645039e0c58e15053215946518fa51c45037e0038c370b6636f417284ab006e0dcc99184ab006e062c3f8883101be251446a89710e9615ac6a583111c45037e25580370dba1fc49778007186e029471395bf1946037c4308188814b15ac0c5408dabe6533a003c08d04da02b40ad80070b7e51f408d9327014602349748251042e0f5403a953904d636f41b882e5014902360ad8007084254a4ab492e91b7a15940068e210e9e00043b387730ede02449da93e0800f056c00380e703165454a94804905ae2894046809d19425a14ab485651b7a00340b2814b006e4e3c58a40e7813a328418a83d5000e209c04e80e501ce2c5218ac00707aa209c6a4421fa2860c548d340079c3e001c0c5415b818e) (ReplayFast.packedGroup 6 0xb2c0e2c43927b60c2202bc2170e4a122c02b41c389fe03e20ddc2ad1d91069615b82c107d5068e1658042830b0fec7eb8fa301aa050c0c241a1a1c20c44875419fa5824b3418d90f482f348dc1bd922082b343a418890f281d303a46fa4153856e34fa07cc2cb01f1052e83f81398a724272097c12f24460c6c916412f86920dec90f40f9859a37ea074c0df1bd5033e087925300e60d54603957b067e005411886b4816b003c22340a5a43642940b591b481131e6464740778eea0e5202cc56b0ade5552010c02105aa2bac02c803f00420b545978063128a0fe447195e1160a024455180850ee657ba02cc02105ae0b54156805900ee05ec1f88ad9163e2bac2a683cd044616bc0448813103220ec4738f15014a55a455b80b5055e0bfc1818af6814b008403b817b05ae2b6416a8aeb00b22c7c156854d079a088c044881911ce033c2d7881311d620741f8883b014a1e2c35c8f150e6e0b8c582843f03ba2bdc0f783d1038a564c1ca82051d121c72067c38707122c1421f8af6814b17341f8878d0e561d2c582838707210226031823f048e151c55b407780b2008416b82d515d6018c15683ef15b22b3458f854d079a088c04e8efd0b5e2adc06a8179016a08fc157898929fa204c17f881d15ee097c1818b0480b300fc010806305ae0b5415685b7053213f42f38acd00c6173c5758ad9154602445948147010a01640af8b0506f20774848908506ae420a02cc059044616cc43b85f715ee1ffc1e8838305da06ea02cd569156d00fe010856f00c50086067800b09fa16dc01f85e700b2008406b800b05aa17442e78d65080e003201fc021019e002c14c82d50f2100860058565019e003404480590042002c27e829905ae0b5407480f907e604e417683d1070604bc03b80a5007e029c2748243065214cc417407781120b5c16a8257252a01da09ccb7b167602645b240f981d20164067800d0112002c14c82d705aa057caff814b084a2df404c8b6681d3033c0068059028e002c14c82d52bfe033c044800b09fa0a6416b82d5014e108c072882f289a497a053c029252a0b22044c00b0aca00341ff8059819e002c14c82d500b2097403f80890aca00342b780912ad2086c1e2907e81130164067800b05aa13f416b8423007e02240488e63092a4cca044c0d524be4a54137840f0ef654e40f64059819e002c14c82d705aa016410c8421078215940068089108a0fcc0af80f9014e03a464740a7814e317207ccc6901d3052425340a7990e05243a784028113033c00580590842008414c8089071231fa044c3870016016410c80cf053200842b2800d00fe057c2b78773071202448488c7480b30224067800b053201645fa40a582be00a49e589be81130b5c067800b0532317203bc3d1019e002c27e82990b6e0b5c16a83f305da054c097807709ad0166144807f16b500fe77b9479039220ba010c00b019e0a641e4802100b2029401f8219011100fe052802100b2088c067800b053200fc64383e70ad6068c65940a58042016411180cf00160a642b2803f02be003406b809901d202940a383c12269029610c8b3c80b3033c00582990aca13f401f815f0042003416b82fb18aa0b5402c80a516fa071c0a591a4814b033c00682d7001613f417d8c55028e255a02cc0cf00160a642b284fd007e057c010800d05ae0bec62a82d516a231a40e3807f02920164840403f8042002c067829905aa0ab4ab4803f014a2d445f581c706fe04842d980af02b1029601f82d51702008400588e32ad200fc05285b32b4e1fc497780cf0aca00342e5829905aa051c0d08407045d02960058565001a0b5459c8407182100fe0058021019e15940068299007e0fb404c80a5028e3ab440087ed03850296ab48b44813316ccb1c95a6807f008400595690792033c14c803f01132cd40e38138807f002cab483870042033c2b282d709fa0bec62a8299055a00fc185807f06fe42bc02cc3c723bd00fe11183c900b10086067800b0aca003414c82d705aa00844719569180200fc04481a5169d02262d9887720821ffc3f094b10ad62dc201fcc5916c60bdc66b4021819e002c2b2800d05320b5c16a8021199a31645b183730b961ccc30d8c010842335a010c0cf00161594006829905ae3174010837f06e22d9a010c5cb01ae0fb40108b67028e19a403f83172a563002010c2e50465002e06780f90b7e51f416b80f907aa067c17d80cf0b7e029c04e834305aa046c01084110826035c01f80890cfe15b4005861120c9022604e841302f6071c1a1822307920db433d838705a100fe1a180f9013a008420980d7033e0b5c20881c707aa0bec06785bf014e0b54048808301ca416a010c2d701f20f540cf82fb019e16fc05380a50016008401f8083082a0fcc0448373213100fe041811b07aa0bec2df80a7054d008607c809d033e0bec16a80a50c22044400582d707aa033c2df80a70686082401f840d26520bbc08f84fb01ae3b9401086350d3e02641c692dc84130dfc0cf403f807e035c8a240a58ada082201fc1b3007d022617d808906fe0292104c0830122046c16b80f907aa067c17d80cf0b7e029c04e834305aa0a9c1bf8208854f027417d834306da0e1c08f83ed01ae599c0a2808921250826857845d01ae039483040f981f2067c17d81c705ae104436e82f081f3)) (q (ReplayFast.packedGroup 6 0xf72079d69f01e503c60f1830f05d20ad437640eb82420a3a070d3910ef9034e010951881970244818403f807e2da2059d22b24420c5491b4099806e0a0406588ed008b0a04065803709fa0a645ec8bd304322d140228b6f154600dc2d983cf16b60fc401080992b4e2e043f887fb25de23a429f80b3070e0a1c33986790309011601b829916b6008427e96c10d7214b40228ba481972f5c3cc80aa815f18b407340ab97b202ac14080af045a1d2c46a88e3023a03842b580d301950386057822d0ede56642b7877301260a44048963281a71e9c5d98b9f16ae25e45d840cb97562d7c5ef897917b902be08e800d11c602bc059c41b16b502be3c8811d11c6057caff40ab97b20a0401b85b728620a0408e8037080a238c2db85d90efe02ac25e89f481570a0420295030ede0474069856f282e0236048815a808b0f4ca9d403f967e02bc54e4033804a1402016c1f501b5009627d803709fe0a140318033007e00b40558045013a5464046802500fe02c6058838523b502c6ab794f929464322046c03700c61264072807f0936417a012c09d004a1c2c0704045806613ec01b84ff007e02ac03180b1011a028c03f83d3050a5b0c1d4838f212e011447a408d806613fc27d80ab007e00dc1428063051e442492e808d00fe00dc836812103d502c61508062806713fc27d80ab0162010c0be806309ba0a1401b82eb01d603d405983db045606e4065840100660e2c21a80f1109a01fc3ef8105217e0354aea40cb80c607540f440b389fe13ec0558043050a00dc17580eb01ea03dc065884d09ba02ca065c1a7019503de14280370d96069c17586630c063ae48ed800d0dda06ca07ac0eb09fe0a1427d80b1006e0bac055804305a61c640d380f50c063ae4ace800d0b061bb40ca8337054a06cc34d91e681eb13fc14284fb0156010c07582d3034e00dc17584dd01662134065c40b00c30f9403040b3806e018c3ef807f020e04dc05980ca81d713fc14284fb00c600dc17580ab008603ac24c80e522864514389838b03aa4d740f440f18786102a075c4ff050a13ec0588063006e0bac055804309ba0edc0aa80b704d601fc426884b0fbe1fb47bb8105020e04dc06a80a307b605dc09f85bd0336046c0b78143066a076a065c79d04f502c627f82850156018c27d803705d602c424b91ff05a61c6490c80eb22164974065825504dd03ae01b806300fe42642489211096a0eda058c4ff050a13ec055838b0cfe03c407581eb006e018c03f8285051e02c409082f504821e74389935d04f503ae142838b006e0a3403180eb24ba036603f8e75212e39cc12a8259049e036449f40eb89ba4424389935d052e01fc075828e81e313fc14284fb0ada0a2a075c121030d009604e83f50049036e0ed8042815713fc03180eb015613fc06d40e18c7a0f54070822b0182091413281d7039a18046f040db80c654b406d40ed80c603ae15b80b681b70b0409b40ab89fe02aa062c1d507b902ae0d1806280ab070402a860f13d5002616582c1001233ba03dd5b1001a015e0bb95df0491002616581a300120404615800902fe0014075807b00ae3b6c3fd88e9059603e4055868d0a8635ea055c0570a32068c0048101027a01ec091807f055a02ac83b853b012102ae76d87f510fa1e141258565001901ee0d18009015600dc27e8005055a0b2c1608b690d5210c413380da80af0b2c02182cb0ad637d2004c2cb02a5001600280090386077402b842d00f6225c84c8005001209c427d80ac80f70a1402b818d085a001400482ad001e01ec062821d093a4f2490b820f23b90316216836f018a012401b82c701a2157c51c407b801e0f6c060960f0439015e0ee842d000a00248a280f101da4264885849d0082485ca50820323e1001603d842d000a07748a280f52429001603d81dd000a0dbc03d842d00ad001603d842d031a0ee41568005112e077407b4005885a0044007945d000a0e2cb0040ab85960b345db407b8ade002202bd21501fa01ec84c4009812201ec02b80370102426400483770155002600481ef00ae00dc03d82cb1bda30a41e783bc815702440558057006e020484f4009871606a404880ab0376015c01b82ad052a16e40409031213e0834ab0837700120ebc83f41ef8ad606a60d481dd850a0e2a055c0ab0ad60b2c02b850302a602ac0d481dd00ae00dc0408091055a23540f7800d045e4d349b3966908861c7c007833f08b508be6d88deb1bfa037c3a7877321c107be2b280aa83bb0b2c6fa41a980ae00dc040807b0122426209ac565147102ae280805780f6024402b8083050a11d202bc0f901220ab427e81bb00ae54042b280aa80af0ab40488135057e13f40dd805700f6072404881bb0c1249c4156877b01ce3bdc16582c108b62da209ac09109fa06ec03d82ad026a0e2c2b281a904a6072690992150666426209ac2ad09fa5b0435c81a90cae02440dd85650c4e00340e4808105960774739813483bb15940068081012213f40dd807b03ba07b40a482b71a5d07b63bd9084826b0a7c09a41c985962e7c15b8b7f11aa10c45dc852d16ad01ee156842d03920b2c0f781ed173e0b3415b82c1176e2dfc5b484fd0aca235421896c1001a2ee43e08b5680af1d8403d8056842f1cd400e420981be426a0f7c03703db0b2c1bc8db083bb159414c8a2a8393) (q (ReplayFast.packedGroup 6 0x64021804b006a010c09f8667001207aa025c79d06b900d6021801903d2018c00c81d50c19006602582ad00a604740068063050a00d400c404b80a607d4025802500c619fc14086a701ca1264021914305760312029c3f900420d3c031811d0dba51c4a1783d50132049c09e82f1058245e2025c11d0ae100d60fa8285023a0034031828103aa32cc18785ab0e76595c09280351105010620480410bd60c6c84b40418bde4a12016c021012500ae46c80f280130024016401985ce012c17c4009852a002497480411e2202742df8019032e2244a8780bd03ee0afc16c8017074e053c03285d302fa4dbc27c84fd0b3e014ca33802b118e4eb43008609276e54f434080ce80a700242df92e900ca0064448950f017a065c00b8041025202740fb82bf05b20e9c20e806f00a5010600485bf0032065c448950f017a07dc020946701c615ac08840418ad64f1a00cc00925d2174c1ce9611035e006406182948033174c1ce81af001251cc087829509fa010400c8011013d006600483d928e60e742e981af021e019cb0881b101c60a5427e84f90b7e4ba40ca83a100ca174cb08844502b60704151865d0fae08f468981770df6425c0ee92008013002400c828480a7083c03b90b480330024106812b09720f64a878037013a0194029801900aa040429180bb00ae519c06a958b012e47fc84b816b043d015e032809d00e6015c04bc005046e47c4100909880af019484b81b9043901560298009041a04c425c83d92a1e16e404e817d0416032406689eb1ec2026c2a44019801212e414a805300ca0f64a878019019215944f54019841a0c741898321026204ac78883d92a1e174c05d861325d6053c19780190ade140a00cc5b902fa15bc2b287150d42056c00c860908a9014e032800900a60a543bd856f0aca1a5c0ad84570241014e00483d92a1e0834095809d026212e4020805505b2095403283ba8097015c1a24041813a0e62004c037025e05c402081b900ca174c04e80090146012c1fe841d00a6025c97e81af073e064402680d5028603fc3ee87ed02ea0db4117404b8716071484c4041813a04bc0048171006e0bac025838b23fe01fc84c809102c60104a5083db04aa07e4243867f05bd012e01b809d05d604bc0b8804b2b360dbc45188a080970ff404e812f001205c401b8135035601fc02580d927ba06f4849404b80fe0274004804b01b203040aa40d98ef60362060d3dd2d0a0b6484981f3038d012e03f809d0182012c16c82e1212655940aa81c7838e077a0d5c171025e0ff409a809d0012231401b413586de0104a5281aa825f07340b88037013a018c2dc8065045a0044060804d009249bc0648231073e04d4097856f052a115c3bd815a825f018c097822fab6216e423f809d0ade561c14a815b2992425c0b69178825f018c8ff812f213104d609a8062845b018c03285b9039a05c401b809d012e0e2c10e8a2501924a641ad81b108b24f1c0cb421d80c602740808237077609548ff41cd806e073410e806284170afc94c8968839b00dc04e806300ca07341ed8053096607161c081c4839b018c03285b902e202749ee8a25057e0324849896908020a4cb2e856f21360ab4222815b213a0c4484f81ef05465014105909882e3027401692e70b7201940ca8171039a08bc1169049212608e4570879d15a508be1a5802c845b00dc10ec56f010907360b8802d25ca543c1ce92e70192043c0338065013a087411881cd25ca543c1ce810f00ce08b4117920084630b842ad422f845a4814012831b08ae480a116d2e52a1e0e740878067025f0a5438d802508ae04ba10ed2e7013a425c17081cd213e1c6c012845702b505c601692e525ce03242e985b911fa03540a1811b006e027400481b902e21fbc3ef8105039b137414a41b98ade0202016c063015a0274016414f8b720eb41d28017032d05060dc81cc819316e42e98140818716e42e980c308f2130404b810f029e11fc0644133a50a42fc1a49288813f543c1d2839d0ba616e447e92e502fe005c04f88ac80cf4d4c295813280cb01940338a0711424b92032c5d328ce06bc032839d2c1d083e04e838b063a1dec92940eb81d607aa0f7c70f0a05070632b868129ee1dbc0e041e186b20ddc71a41c3838648820e9c1d3251d07360e692bc83bb0c6c90141d3a18a0c6c94941cda5920c6c87741c3a13e0c6c91541c1885208b4a0f41bba1360ccc90f41b983720c4419990dc83734ad41a890e6836737fc39d8d7e835332640a28db4834f426c1a690a0834741d41989070833746048c182b320d506360cd818d06a20d34869419ba54643441bd92ac831b433415992a483130d449114187a3aa0d448e740af81be488200ec56f09aa20bc0f084cb094a1154057801c81f71dec07d4185863647420bcd1cf23a60c6c846415982b24b2c879831b257d05de8519225063648ba0acc159256e0ccc86f415986a205620b7c3810779054e887911106664122090c8d328cd041e852923106920c6c92092270ad659c207ec179213d03e60e98c0081ef0df413940f5888218ecb3480f50ad21bd207ac0810be503ce3698559084d02ce05980f324460c4491640f3869a0cc490f40f1a426484418a92168047008cab2806a80470e4c0c4878901563f8c0f583930086008c2d9828d0eca03c419280f3056a) (ReplayFast.packedGroup 6 0x489409b9281036e016c100807d01de081494e94db0062233403391a322621154a8688d3282e54dc32191d722da040492583410216025407f4137a44a18c48ac9349001e019c2234097812e04d686e809b0269025e912808505663df401b8097026a019ca6d821523c504d603280b5a68e11542fe80b4812f01dc04e84bd012e047c2a2934708aa006c9fc4131834641ca024c04921d60acc966412f833e06841a88333257104b61a4833120e504ae677879d1a29025e04b809d0a4e047a094ce3701be3922093c13d063104969d6811e8243460c8bf831522f9015618d8054823f167c001c3a50005041e8d78107235904763ba8679042d043606f8c84820f0c448d54105889600da081d08b210e0d34846407182fe02c40d7807111a61004a24854a82034a048b6827f25b503fe0a6880b03c903de0358183262503ce70180df1c690016083800481db0704002401d803a001202cc059000903ae10d800481cb094400240e38832001206ec26d0009036e211800481b323cc00240d7841a001206ac4c50009034e2108004819f50c400240cd852a0012064c4290009031e14c8004818b238c00240c3928a001200bc017000903064b48004817b54a400240bbad7a001205cd50f000902de47680048163519c00240ada5ca0012051c1b10009027e9c08004813b178c002409b8aca001204bc5b5000902262e9800480ff13f4002407b8bce001203bc5e5000901d62dc800480d716dc00240678aba0012032c56b0009018e031806521ea0d3487c406586f60d4496b4063a58a438415992c080930cc41a490f48007001421d8002808b015c0484003800a000c024856b027a159402b83ad0efe019c0318065082a01143bd80811d2e03dc73640658efe0192031c00500ce015c27e8063006d019e0028003009215ac09e85f31e19015e2b780048007012400183ad076655cc47c80050ad633242b7877f2c92015c14180658af6018e0408e7480af0014b24856f0aca13f421594d9268e056a024c005075a16240cc80571e2215bc0e780632ae6012421580911ed639d41bd8f78809300142c4819702561594033856f033201243bf8065010d019e0028591075a10740d7961102c101963bf8283004a020403293951ce9018e002877f0432018a02bc0050ad600142b7805680cb051c7994057800a16240cb81110aca4d1c00285890332073c2c883ad032e01249e381af02225924b21800d00ae0864a9c8415082e1dec12d803500420d1c59681790de63d3202bc05702b5018e01b8bd909fa0e5a02bc3ad07661dbc3bd83650086015a030c1f10009015e7f88e8706363fb2025d54f0009010e0e28438804b040c1268c9e804707840128b1e800b001403140198eb2580a005c311211100160868019050202b4002800b01d6008c056800500860f4c41380ec808700640868281015a1b7402182c105e1010e00c828101d6043405680050016008e03f82408033001404e801909320394056800b0dba5464021802322863b2404881fb1fea4534101914080870aa40024019800a01d405640058086076c0568019000a012cab2828101ca126403f90590ada0242002c0ad03ea02b408e800d000a0f0c02b810d06ea102c42392ef025a3e9408f405780c20f8c1f083df00ae3ae4ab28322806b00d4032821900d6019c0068077028e024410d907e80ef01ac0328067004208640068421006a027404895690436022403b806f00f60de40f6408980de01ec1be8ccb06f242443b9908480f702246e94077a11a01be0a48089039501ae2b7806480cf15940324035806a01fc1404065804201aa01ac07f043100ce284830c804b07fc0f08b2c80470084a8c8285004600cc51a8063004205ec0ce802509ba10f4140808100ce1ffc3f08065006a088411584991d6201bc05c82b7073501be15b81e280cb019409b4067a70e04b2032c28100c60b04012806301020a1401080b0806b1aa41e98fcb04d250fc0f54023804623540ce803500ca018c3c4804303aa02aa032c8d500c61b2c16a80750c060aac049828103d6114c006874b06da05cc1474035aaca008e012802309fa174401a85b9084201945868aeb11c62c7c01b819d160a051403380c715ee3c4434b8b2701be46aa033c17d0efe057c2a985490f1e1e4ca7588f680cb008c471802309fa00d401b819d01ca00942b2856b001a057c2628147235644d406b864b01be354a01ac035023a00342e58023004a019427e84dd00ce0f8c03b806f1aa501de01184fd006a019408e800d00ce01dc60494dd0fe24bbc7d288e31a6501de1f185cb004a1374037c0d70576020c75840679a7e37ac615904105861ffa032c02311c62adc01a8aeb07da2c3458283cf023a00342e58212806b008c4a287730059008e0328063033a009403381eb0b2e0434011827706ea01bc140808101d600d4a90814506d501be02182bb03aa0efa033c06525d200ca032c02500c6137406e806f00ee019c05b83cd04460a04031802509ba02040328105021a081c3ec81550eca0ac4096407780c60ab46ed81b480df018c01284dd03d6069406e822500cf0fac99d841100cb020442b405787ba012c1cd40558ef64262029d1ad23620c548d5404b9fc6036c069806a806b07ac367828e80330a140aa8043027e012c01a806300321e7403d82ce8097)))) (q (q (ReplayFast.packedGroup 6 0x5c0b893fe802f026c013802b0112005c01aca39035a06bc2008be2802f019404d80570042009c00b802b011200b4030801f29b6007422386d92aaa110c19680c7006a4c6c01c961110a20c7c16e80cb037d00e60458043028100d603586010112130c26789f5275a145c200962b0359005e044806129b60144a3187b3088e5554300801729c6133a00bc06b289e005c1ce9687017204f2015c027011200b402b802a805b015c032810126cd00ae04483fd01de06ba013c06500ae00d401c84470db259c403a80cf003e007404d802d0efa1d9c013802b0019009e01c84470bfe17f4aaa967101aa059438e86db186a0fec148836101220bcc03c80268073013402880ac806b007c02b806529b6007401a80db00721dd43b782632ce24d9ca0080fb03920134035804300f6135c2c689850ea500e601a802d01b6007400f805700ca00e4026804700a2054c07a812d00d602ac26b86a90f3a00fa01cc035003a007c02b8065088602dc0488083028900b604d8029005900d600e801f00ae0194a6d809b006a013402380510052517492f8b2d161a00e404b917f20d60ccc8c0403980ae04b43d080aa806b007404d800d003e015c0329671088601ac067802d005700ac012c60b028e0092016c05700ca59c4077402ba35a46c419891ae80430084382805700ca536c04d817f02be0e8c1d883271e623c2c7ab83011ec5008e0068f3106763dba010c18102fe015c03294db0136008401480bf2ce210ca010c7050b260eac2c583b1003a015c03294c506ca1dbc010803900f6064c0744021a9b601a4219401f8136019402b80b4803b015c04d8065004602d40158045003a007c02b8021020500ae011809b00ae4562010c02301260084022801d0176007c04d809900ae0194006802b03960d1c01a8359137a33240379433013d00ae02b809b0046019401581568047024c0108045003a02ec00f809b0132015c032802301ce1dbc061812f001a00b4005806f2ad208a2005c00b239a0614845400b80160ccc1a891ca805b062c4de802d00b205b4005402d82d600b2011c0930042011400e80bb003e026c04c805700ca536c01e876f280203ec06180bd137a0034011805900de0fcc3964059a2e60ccc834403d80ae0194a6d8045003a007c04d8099025a0144a3184470efa00f4ab480d30ecd00f609e93b107a25652016c53902d241c2011c27306b217ca00ec057012203ac00f80570136019406d802d02a204f4011806b00f602240af953907a6029c00e805909ad007e04d809900ae01940168093024e03ac0488151027a05e41cf839d07460f4c16d801f29560304a708503010a09cc3cc803d0f5e07f2042c0572db2000c03b809d013602141b189f5097a02568be917f063641aa042c077013a015c032876f022e059c25e811e803f026c093815f005205e41d1839d073e03ac0328151027a015c0488077013a026400f83630ede045c08f8167097a038a00fc17907a6049c0a8809b00520744016809305b603ac053815f001a019409e805701225b6404c835f29c2079c46e815d0212058c3ba967104c200c407c9177010a4154853907920e2411c83e906f0e5219343418307012a007a07cc2730d2a03e20b1c1270136019402b80912db2058c0bb4179824e026c20a953907ee057a0bbc05702b5054604d86d10606057a093c09b0132015c032815107ea211420a809107a2049a0a8c057005a140c03b809b013201940bb815101a619b404f875b2b0604f4a06941f2c820f4c18c939f04f213620a8c09b00ae02ec0168151013105de05d802d0136026402b80c302a3024436b80a502a20fa42f8416786325b640ad413181020822037c14700dd04b6098812c82c700a40af835f0db21df20a0c14102c64aa415992aa82c70d2419992ac826304c44de816702da0ccc8e34083810602145ec879d153905568468331211504c60968141137a05a48468331211104b6098812d233e0ccc8d040ef82aa51340b180ef00ca04fe1aa94db127d03d601b967301ea066a077c155289a0194a6d93e0804700dc01180ef213d016602c84cd027d05d62cf8173918e045c3be412d826204b4159919c82e303140b1404980924b5c87c833325a1058e04d817101b6058a0b8c15500ca01ac51c844282c7058c0aa80651472176a0b1c15500ca0134a7784470c024eb4030809b02c6133c044815e82c705fc0af4155adb202ca081c103030e0dec15991cc8017002c843414f81fa0acc0c4414d86660d248ea4145a13e050e85083312139050686890cf0662434a09fc029026f022403d40ff81fe074a09ac1bb06220d4484e410b86560cb41eb950881430284080c06b00f503fe07f831106a2430a07fd0c106664a32077d18102da485204bc0fb0be500c6018809701de050407f804d00ca59c207fc0ff00d6025ca54807a81ff00c404b814101de01949b340ef812e00c407790e721de0cc487b40ef81de0acc19992ce81df4b4c1a492c8812f00c4851809701dd016e03b809d29b214c426384bd00b6047a077d22f069248fa04bc097006205da074c03700fe182a04bc6312802026c032877b0882123c03f80990c1501f603280e880cf01dc04e84430882004430085ff123612a408f405b80a2044c4569682806300c402d90a306f648fa02dc09b22b100c604b81352682) (ReplayFast.packedGroup 6 0x8a004c00b000e00140be800928e6004c260802a80130014003817d0016004402b809b00ca002426080b907b2055c013815a8027001c0058011003a015c04d806501ae055c0788121005203a2004c007013a0014035811f0016000c04d80650011002e022800b0136015c8ac8011002648c4913831b2149004e003876f0026002c0648005003a01fc13a87a70035004e02b8005000e01fc373876f0016032404d8057000a001c8ac801d00fe004c00c84bf012200c4074848901024294370801b886e0002009c09b00ae0014003807f0006007403285950b324eb428b80e50026006c04580238632182a00cc003013a01ac08f80f702fe0eac0c083b500464c3c9f2815c8017015c002800700fe03b2003c00b000e1e74055400b800e00745d74007800a01ac04d800b000e04dc0af4007805a002c00c80730136045402b8011000e4564022877502b21dbc002878500621d4c063818e805b001c00c865d00ae0044002829b0141006606280570022026c0039159001601140c5876f0eea001400e8065005a00649aa93ad005e0e041bf8874805f01ac339875325ba11f2016c0c500ae004400380450ede1dd4002801d00ca0e9c1fd802d275a00bc16f8489042203fa017c0070ede001403580110ce61d4c96e811c805b261437385850d521c5c15f80fe804f0444a13400b808a015c008809b000e45640c5800b02d61dbc09781390019001e0088057000e039cb6c81030066015c04d8011000e02ac3c480e711b254dc03183670679001e00880570136114405940058022015c04d8037000a00b4003802f00ee009c2288033831a05ac0d3909e805f001404d845100660274017802d000e001401b80570136019419c8f6302d639ca019c137005a001c02b809b000a00dc00880652a6e23641b383af001a051c1a38cb306ee02ba012c025010d00be0018060805b015cb6c8004804f015c04d800511b21dbc1b388d728be00dc00e806500ea01dc66480d1004e26f2003c09b000e015c8ac8004800f00140088057013601940038103013a01dc0018f310671002607281132afa0382003c00501361142002c057001200140088107006e026c0178007005a00d40068065028e0524659803317da03143ce8bfa806b00b400380390ede001401b801100ca00f401a803b10b604f201ec09b001900b604d800d006e015c0328147029200b401d810d196500ee01c8057003a004401b80090ede00ec0c5812f02d614e401390e2807700e4003876f0eea001400e805700ca023c06c898b00020e9c29c810b0086484a016c037028e001c0178005005a0224269402d806e015c0328cb301be2fcc1e1816e800f00bc004803700ae026c03280cd001a051c659800701be00b2003c039001203340328037013600340a38cb30ede0014008805700760ebc2d58006807700443b7809b001a033403281471966052402b85a9000e321a01ac0350a724a840b49196806b4a9c0b4919a800f1424335836706d200d428f887f10d2001c24f804a800f062c097816b0a72001a01ac11b009500be0048037003a026c01780cd001a051c64a402f803a026c6fb8057006e00140048039006a00bc00e8065007500be3ba8011003a015c032811b02d200bc0c5810b074e036201dc03702920224269805d1b6636bc60e85090b520b1201ac037003a015c032803b028e32cc5f78123006900ee01c876f0eea001401b801d00ae026c03281a9185e37bc6ff836706d2037c0918edb0fea21f413e81b32ab21434664935a807300240088057016500d60a38cb317de324c28485ab1db6037c1a9402d875e03143ce8cb08013004402b8009011900a60b480528013015c281809b001a001401b801100ca1dd43b781ef0e2a032404880a5006200043c592330a7204a48d540058022007402b809b00ca00a4022802d021e056c3ba876f0a0607bc38a871b019200c4002815d02c2002409e938b0276013c11d803b0255001602b815b0ede0324000803700ca003c039806d015200140ec878b1ad2356c0988af4805b00b402b8011006e00a4022815b0eea007404d800d012a05b4853909d21360ae401a871b008201f201ac76f00021ca41829435119e4d2c08c851b0c5200dc02b80650702522450d80f300621a3c113402d80ae0044022815b24220154909402b800601dc04e809b00ca05cc08f402980ae024402b8011026a015c00881c2804f0bf41bb8236804305548444017829a474c15991d08023008400e80570136019400b805b0022009c015802904c60c64074402b806e15a418c4029802e000c03b809d0042026c03284bd0b3e00a400985172afa1cbc3be4029802e000c010809d00ee12f42cf80650136015c008802700b6007422386010a2e006c045831901561e745d74027800601dc04e8029088e110c30084bd00bd004600b800300ee027401080570136019400883fd035e009c03384bd02e9009e0018077013a015c03293670c6201fc25e859f0dca4eb2008c017013a015c04d8065002200d4b38401180ae005c04e80270042016c03281cf015a08d400f94db003a026c015802d0022003c51c8998805b005c03b80570136019422386d908861df425e8767115e4ffc14e8efe80574bcc05880a301820e9c18f8a3915da0afc16c80430265009e0238614802f015c0138089005a)) (q (ReplayFast.packedGroup 3 0x5c010400180ae00143bd80012db2019404d8451268e003c22a85fd088e002c03b809d0006001c03f80dd00e20024012400ba36246ac1bd907e8013015c000809b000a11449a3800f08aa17f446c877b0712075c49f4007a68e003c19c818302fa06040828cc900290006002877b00ae0004022815b0e0a016a000c0570122001c002877300021dec02b809b001a052c004809901d1002620f83490891001e002877b00ae026c032804502b6001c03b809d1472057c223844302fe180425e8124800f019402b80050ef6011409f815a800b015c008800b011a001c002809b00ae002400e807f00ca1144b6c93471992) (q (ReplayFast.packedGroup 1 0x244001801f02860ccc159922c8007019402b80050ef6000404894db0ee6026c8f1801f0092003407780030a72438c10a92c6800f03f40a781a68007) (ReplayFast.packedGroup 0 0x2b8003000200143bd8091000d000e002877b00ae)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34511 : (runProg 6 (evenMask 217) (s34511,get4 s34511 0) p34511).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H4_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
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
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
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
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1478 := (m.upC 28 0 [24, 12] (by decide))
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
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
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
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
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
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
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
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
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
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2644 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3958 := (m.poolC true [55] [16, 32] 0 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4484 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4589 := (m.poolC true [37, 38] [16] 0 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4597 := (m.poolC true [37, 42] [16] 0 0 (by decide))
  have Z4605 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4633 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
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
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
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
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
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
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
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
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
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
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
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
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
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
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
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
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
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
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5977 := (m.poolC false [3, 18] [12] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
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
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6117 := (m.poolC false [6, 18] [12] 0 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6241 := (m.poolC false [10, 18] [12] 0 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6293 := (m.poolC false [15, 17] [12] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 34] [12] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6329 := (m.poolC false [15, 53] [12] 0 0 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6349 := (m.poolC false [17, 18] [12] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h16 h20 h39 h62 h64 h72 h76 h80 h84 h103 h108 h124 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u44 := (R u108 Z2242 108)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have u126 := (R u62 Z3158 62)
  have good : Claims4 f s34511 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3463,Z6534,(R u1 Z3 1)⟩,⟨(R u20 Z995 20),Z4467,(R (R Z7424 u16 16) u80 80),(R u20 Z995 20)⟩,⟨(R u93 Z1593 93),(R (R Z5094 u39 39) u103 103),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2508 113),Z5733,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z159,Z3713,Z6765,Z159⟩,⟨Z1169,Z4680,Z7618,Z1169⟩,⟨(R u108 Z1849 108),Z5247,(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨(R Z2677 u84 84),Z5982,(R Z2677 u84 84),(R Z2677 u84 84)⟩⟩,⟨⟨(R Z375 u16 16),(R Z3998 u72 72),(R (R Z6902 u16 16) u80 80),(R Z375 u16 16)⟩,⟨Z1321,(R Z4839 u72 72),Z1321,Z1321⟩,⟨(R (R Z2078 u72 72) u103 103),Z5472,(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,⟨(R u64 Z2858 64),Z6148,(R u64 Z2858 64),(R u64 Z2858 64)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z4159 u39 39) u103 103),(R (R Z7194 u16 16) u80 80),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u20 Z1430 20),(R (R (R Z4971 u39 39) u76 76) u103 103),(R u20 Z1430 20),(R u20 Z1430 20)⟩,⟨(R (R u45 Z2312 45) u61 61),Z5603,(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R Z6334 u16 16) u80 80),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3540,Z6588,(R u65 Z28 65)⟩,⟨Z1042,Z4531,(R (R Z7445 u16 16) u80 80),Z1042⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5130 u39 39) u103 103),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2524 49),(R (R Z5767 u39 39) u103 103),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z244,Z3763,(R (R Z6787 u16 16) u80 80),Z244⟩,⟨Z1195,(R (R Z4742 u72 72) u76 76),Z7688,Z1195⟩,⟨Z1867,(R (R Z5269 u39 39) u103 103),Z1867,Z1867⟩,⟨Z2764,Z6018,Z2764,Z2764⟩⟩,⟨⟨Z471,(R Z4047 u72 72),Z6963,Z471⟩,⟨Z1349,(R Z4871 u72 72),Z1349,Z1349⟩,⟨(R Z2159 u44 44),Z5495,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨Z2889,Z6200,Z2889,Z2889⟩⟩,⟨⟨(R Z746 u16 16),Z4210,Z7266,(R Z746 u16 16)⟩,⟨(R u93 Z1486 93),(R Z4992 u76 76),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2330 45),Z5637,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u64 Z3273 64),Z6386,(R u64 Z3273 64),(R u64 Z3273 64)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3594,Z6690,(R u65 Z62 65)⟩,⟨Z1116,Z4576,(R (R Z7475 u16 16) u80 80),Z1116⟩,⟨Z1759,Z5164,Z1759,Z1759⟩,⟨Z2574,Z5806,Z2574,Z2574⟩⟩,⟨⟨Z290,Z3823,Z6819,Z290⟩,⟨(R u20 Z1213 20),(R Z4769 u72 72),Z7746,(R u20 Z1213 20)⟩,⟨Z1954,Z5298,Z1954,Z1954⟩,⟨(R Z2810 u39 39),Z6058,(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨(R Z511 u76 76),(R Z4086 u76 76),(R (R Z7069 u16 16) u80 80),(R Z511 u76 76)⟩,⟨Z1380,(R Z4911 u76 76),Z1380,Z1380⟩,⟨(R Z2213 u44 44),Z5537,(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨(R u124 Z2976 124),Z6252,(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4316,Z7321,(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 Z1503 29),(R Z5016 u76 76),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨Z2382,Z5671,Z2382,Z2382⟩,⟨Z3337,Z6434,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3649,Z6737,(R u1 Z103 1)⟩,⟨Z1140,(R (R Z4627 u39 39) u103 103),Z7522,Z1140⟩,⟨Z1819,Z5216,Z1819,Z1819⟩,⟨(R u113 Z2613 113),Z5865,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z3874,Z6846,(R (R Z348 u72 72) u103 103)⟩,⟨(R (R Z1253 u72 72) u84 84),(R Z4812 u72 72),(R (R Z1253 u72 72) u84 84),(R (R Z1253 u72 72) u84 84)⟩,⟨Z2042,Z5438,Z2042,Z2042⟩,⟨(R u64 Z2842 64),Z6096,(R u64 Z2842 64),(R u64 Z2842 64)⟩⟩,⟨⟨(R Z562 u76 76),Z4122,Z7099,(R Z562 u76 76)⟩,⟨Z1407,(R Z4936 u76 76),Z1407,Z1407⟩,⟨(R u124 (R u108 Z2271 108) 124),(R (R Z5561 u39 39) u103 103),(R u124 (R u108 Z2271 108) 124),(R u124 (R u108 Z2271 108) 124)⟩,⟨(R u124 Z3034 124),(R (R Z6304 u16 16) u80 80),(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨(R u20 Z943 20),(R (R Z4390 u39 39) u103 103),(R (R Z7402 u16 16) u80 80),(R u20 Z943 20)⟩,⟨(R u29 Z1555 29),(R Z5046 u76 76),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R (R Z2457 u16 16) u44 44),Z5698,(R (R Z2457 u16 16) u44 44),(R (R Z2457 u16 16) u44 44)⟩,⟨Z3397,Z6476,Z3397,Z3397⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3495,Z6546,(R u1 Z14 1)⟩,⟨(R u20 Z999 20),Z4486,(R (R Z7429 u16 16) u80 80),(R u20 Z999 20)⟩,⟨(R u64 Z1624 64),(R (R Z5107 u39 39) u103 103),(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨(R u113 Z2512 113),Z5739,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R (R (R Z188 u72 72) u76 76) u84 84),Z3719,Z6770,(R (R (R Z188 u72 72) u76 76) u84 84)⟩,⟨Z1173,Z4707,Z7637,Z1173⟩,⟨(R u108 Z1853 108),Z5252,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R u113 Z2720 113),Z5990,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z406,(R Z4012 u72 72),(R (R Z6934 u16 16) u80 80),Z406⟩,⟨Z1328,(R Z4848 u72 72),Z1328,Z1328⟩,⟨(R u45 Z2084 45),Z5476,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2867,Z6160,Z2867,Z2867⟩⟩,⟨⟨(R Z693 u16 16),Z4170,(R (R Z7199 u16 16) u80 80),(R Z693 u16 16)⟩,⟨(R u124 Z1452 124),(R Z4975 u76 76),(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u109 Z2316 109),(R (R Z5609 u39 39) u103 103),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3211,(R (R Z6344 u16 16) u80 80),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3564,Z6608,(R u65 Z32 65)⟩,⟨Z1065,Z4539,(R (R Z7451 u16 16) u80 80),Z1065⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5139,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2530 49),Z5775,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z255,Z3771,(R (R Z6791 u16 16) u80 80),Z255⟩,⟨Z1199,(R (R Z4747 u72 72) u76 76),Z7697,Z1199⟩,⟨(R Z1920 u103 103),(R (R Z5277 u39 39) u103 103),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2776,Z6030,Z2776,Z2776⟩⟩,⟨⟨Z483,(R Z4054 u76 76),Z6984,Z483⟩,⟨Z1355,(R (R (R Z4877 u39 39) u72 72) u103 103),Z1355,Z1355⟩,⟨(R u108 Z2166 108),Z5505,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R u49 Z2895 49),Z6216,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z768,(R (R Z4222 u39 39) u103 103),(R (R Z7296 u16 16) u80 80),Z768⟩,⟨(R u93 Z1490 93),(R Z4997 u76 76),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2334 45),Z5643,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u64 (R u62 Z3280 62) 64),Z6406,(R u64 (R u62 Z3280 62) 64),(R u64 (R u62 Z3280 62) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3615,(R (R Z6716 u16 16) u80 80),(R u65 Z66 65)⟩,⟨Z1120,(R (R Z4591 u39 39) u103 103),(R (R Z7480 u16 16) u80 80),Z1120⟩,⟨Z1763,(R (R Z5171 u39 39) u103 103),Z1763,Z1763⟩,⟨(R u49 Z2578 49),(R (R Z5822 u39 39) u103 103),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R Z294 u72 72),Z3842,Z6824,(R Z294 u72 72)⟩,⟨Z1217,(R Z4773 u72 72),Z7771,Z1217⟩,⟨Z1965,Z5306,Z1965,Z1965⟩,⟨Z2820,Z6066,Z2820,Z2820⟩⟩,⟨⟨Z522,(R (R (R Z4091 u39 39) u76 76) u103 103),(R (R Z7073 u16 16) u80 80),Z522⟩,⟨Z1384,(R Z4916 u76 76),Z1384,Z1384⟩,⟨(R u108 Z2219 108),(R (R Z5543 u39 39) u103 103),(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R Z2997 u126 126),Z6270,(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨Z908,Z4331,Z7345,Z908⟩,⟨(R u62 (R u29 Z1507 29) 62),(R Z5022 u76 76),(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨(R u45 Z2394 45),Z5676,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3352,Z6444,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3656,Z6748,(R u65 Z117 65)⟩,⟨Z1145,(R (R Z4632 u39 39) u103 103),Z7552,Z1145⟩,⟨Z1825,Z5223,Z1825,Z1825⟩,⟨(R u113 Z2617 113),Z5960,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R Z352 u103 103),Z3879,Z6853,(R Z352 u103 103)⟩,⟨(R u29 Z1261 29),(R Z4817 u72 72),(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z2046,Z5448,Z2046,Z2046⟩,⟨Z2846,Z6117,Z2846,Z2846⟩⟩,⟨⟨Z568,Z4132,Z7122,Z568⟩,⟨Z1411,(R Z4955 u76 76),Z1411,Z1411⟩,⟨(R u108 Z2279 108),Z5571,(R u108 Z2279 108),(R u108 Z2279 108)⟩,⟨(R u124 Z3080 124),(R (R Z6310 u16 16) u80 80),(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨Z980,Z4404,(R (R Z7407 u16 16) u80 80),Z980⟩,⟨(R u29 Z1565 29),Z5058,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u49 Z2490 49),Z5716,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3432,Z6488,Z3432,Z3432⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3521,Z6554,(R u65 Z20 65)⟩,⟨(R u20 Z1003 20),Z4514,(R (R Z7434 u16 16) u80 80),(R u20 Z1003 20)⟩,⟨(R Z1653 u80 80),Z5114,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u113 Z2516 113),Z5749,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R (R (R Z192 u72 72) u76 76) u84 84),Z3737,Z6777,(R (R (R Z192 u72 72) u76 76) u84 84)⟩,⟨Z1181,(R (R Z4733 u72 72) u76 76),Z7646,Z1181⟩,⟨Z1857,Z5258,Z1857,Z1857⟩,⟨(R u62 Z2742 62),Z5998,(R u62 Z2742 62),(R u62 Z2742 62)⟩⟩,⟨⟨(R u65 Z440 65),(R (R (R Z4020 u39 39) u72 72) u103 103),(R (R Z6938 u16 16) u80 80),(R u65 Z440 65)⟩,⟨Z1335,(R Z4855 u72 72),Z1335,Z1335⟩,⟨(R u109 Z2121 109),(R (R Z5483 u39 39) u103 103),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2873,Z6182,Z2873,Z2873⟩⟩,⟨⟨Z714,Z4188,Z7224,Z714⟩,⟨(R u29 Z1473 29),(R Z4981 u76 76),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2320 109),(R (R Z5617 u39 39) u103 103),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R Z3259 u128 128),Z6356,(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3572,Z6658,(R u1 Z37 1)⟩,⟨(R u93 Z1082 93),Z4552,(R (R Z7457 u16 16) u80 80),(R u93 Z1082 93)⟩,⟨Z1733,Z5143,Z1733,Z1733⟩,⟨(R u113 Z2551 113),(R (R Z5790 u39 39) u103 103),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z262,Z3794,Z6800,Z262⟩,⟨Z1203,(R Z4754 u72 72),Z7733,Z1203⟩,⟨Z1937,Z5284,Z1937,Z1937⟩,⟨Z2783,Z6038,Z2783,Z2783⟩⟩,⟨⟨Z502,(R Z4070 u76 76),Z7022,Z502⟩,⟨Z1359,(R Z4888 u72 72),Z1359,Z1359⟩,⟨(R u108 Z2177 108),Z5522,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R u113 Z2933 113),(R (R Z6234 u16 16) u80 80),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R Z774 u80 80),Z4231,(R (R Z7301 u16 16) u80 80),(R Z774 u80 80)⟩,⟨(R u93 Z1494 93),(R Z5005 u76 76),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2338 45),(R (R Z5655 u39 39) u103 103),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3319,Z6414,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3620,Z6723,(R u65 Z70 65)⟩,⟨Z1128,Z4596,(R (R Z7486 u16 16) u80 80),Z1128⟩,⟨(R Z1788 u39 39),Z5179,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u49 Z2589 49),(R (R Z5828 u39 39) u103 103),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z298,Z3849,Z6831,Z298⟩,⟨Z1229,(R Z4799 u72 72),Z7785,Z1229⟩,⟨Z1971,(R (R Z5423 u39 39) u103 103),Z1971,Z1971⟩,⟨(R Z2834 u103 103),Z6080,(R Z2834 u103 103),(R Z2834 u103 103)⟩⟩,⟨⟨Z554,(R Z4099 u76 76),(R (R Z7078 u16 16) u80 80),Z554⟩,⟨Z1389,(R Z4923 u76 76),Z1389,Z1389⟩,⟨(R u108 Z2224 108),Z5550,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R Z3020 u60 60),Z6280,(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩,⟨⟨(R Z930 u84 84),(R (R Z4338 u39 39) u103 103),Z7362,(R Z930 u84 84)⟩,⟨(R u93 Z1527 93),(R (R (R Z5029 u39 39) u76 76) u103 103),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2411 109),(R (R Z5682 u39 39) u103 103),(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3373,Z6456,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3675,Z6755,(R u65 Z127 65)⟩,⟨Z1149,(R (R Z4636 u39 39) u103 103),Z7575,Z1149⟩,⟨Z1834,Z5230,Z1834,Z1834⟩,⟨(R Z2649 u60 60),Z5968,(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨Z359,Z3958,Z6859,Z359⟩,⟨(R u93 Z1287 93),(R Z4821 u72 72),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2050,Z5459,Z2050,Z2050⟩,⟨Z2850,Z6124,Z2850,Z2850⟩⟩,⟨⟨(R (R Z587 u16 16) u44 44),Z4142,Z7177,(R (R Z587 u16 16) u44 44)⟩,⟨(R u20 Z1415 20),(R Z4959 u76 76),(R u20 Z1415 20),(R u20 Z1415 20)⟩,⟨(R u108 (R Z2290 u76 76) 108),Z5580,(R u108 (R Z2290 u76 76) 108),(R u108 (R Z2290 u76 76) 108)⟩,⟨(R u124 Z3087 124),(R (R Z6316 u16 16) u80 80),(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨(R Z985 u84 84),Z4422,(R (R Z7412 u16 16) u80 80),(R Z985 u84 84)⟩,⟨(R u29 Z1569 29),Z5063,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u49 Z2496 49),Z5720,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3451,Z6500,Z3451,Z3451⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3531,Z6564,(R u65 Z24 65)⟩,⟨(R u20 Z1007 20),(R (R Z4524 u39 39) u103 103),(R (R Z7439 u16 16) u80 80),(R u20 Z1007 20)⟩,⟨(R (R Z1657 u80 80) u128 128),Z5123,(R (R Z1657 u80 80) u128 128),(R (R Z1657 u80 80) u128 128)⟩,⟨(R u113 Z2520 113),Z5760,(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3758,(R (R Z6782 u16 16) u80 80),(R u65 Z226 65)⟩,⟨Z1191,(R (R Z4738 u72 72) u76 76),Z7662,Z1191⟩,⟨(R u108 Z1861 108),Z5262,(R u108 Z1861 108),(R u108 Z1861 108)⟩,⟨(R u62 Z2752 62),Z6010,(R u62 Z2752 62),(R u62 Z2752 62)⟩⟩,⟨⟨Z455,(R Z4030 u72 72),(R (R Z6944 u16 16) u80 80),Z455⟩,⟨Z1344,(R Z4863 u72 72),Z1344,Z1344⟩,⟨Z2136,Z5489,Z2136,Z2136⟩,⟨Z2882,Z6190,Z2882,Z2882⟩⟩,⟨⟨(R Z721 u80 80),Z4202,Z7249,(R Z721 u80 80)⟩,⟨(R u29 Z1478 29),(R Z4986 u76 76),(R u29 Z1478 29),(R u29 Z1478 29)⟩,⟨(R u109 Z2324 109),(R (R Z5627 u39 39) u103 103),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u64 (R u62 Z3266 62) 64),Z6368,(R u64 (R u62 Z3266 62) 64),(R u64 (R u62 Z3266 62) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3579,Z6666,(R u1 Z41 1)⟩,⟨Z1107,(R (R Z4560 u39 39) u103 103),(R (R Z7463 u16 16) u80 80),Z1107⟩,⟨Z1737,Z5150,Z1737,Z1737⟩,⟨(R u113 Z2555 113),Z5797,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z270,Z3814,Z6810,Z270⟩,⟨(R u20 Z1208 20),(R Z4761 u72 72),Z7739,(R u20 Z1208 20)⟩,⟨Z1946,(R (R Z5288 u39 39) u103 103),Z1946,Z1946⟩,⟨Z2787,Z6050,Z2787,Z2787⟩⟩,⟨⟨(R Z506 u76 76),(R Z4078 u76 76),Z7057,(R Z506 u76 76)⟩,⟨Z1368,(R Z4907 u76 76),Z1368,Z1368⟩,⟨Z2209,Z5528,Z2209,Z2209⟩,⟨(R u62 Z2952 62),Z6242,(R u62 Z2952 62),(R u62 Z2952 62)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4250,(R (R Z7305 u16 16) u80 80),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u93 Z1498 93),(R Z5011 u76 76),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2359 109),Z5662,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3326,Z6426,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3639,(R (R Z6733 u16 16) u80 80),(R u1 Z90 1)⟩,⟨Z1135,Z4620,Z7496,Z1135⟩,⟨(R Z1814 u103 103),Z5208,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2603 113),Z5839,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R Z323 u39 39),Z3861,Z6840,(R Z323 u39 39)⟩,⟨(R (R Z1248 u72 72) u84 84),(R (R (R Z4805 u39 39) u72 72) u103 103),Z7808,(R (R Z1248 u72 72) u84 84)⟩,⟨Z1975,Z5434,Z1975,Z1975⟩,⟨(R Z2838 u103 103),Z6088,(R Z2838 u103 103),(R Z2838 u103 103)⟩⟩,⟨⟨Z558,(R Z4117 u76 76),Z7084,Z558⟩,⟨Z1396,(R Z4927 u76 76),Z1396,Z1396⟩,⟨Z2235,Z5555,Z2235,Z2235⟩,⟨(R u124 Z3029 124),(R (R Z6296 u16 16) u80 80),(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨Z934,Z4367,(R (R Z7398 u16 16) u80 80),Z934⟩,⟨(R u93 Z1532 93),(R (R (R Z5035 u39 39) u76 76) u103 103),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 Z2424 109),Z5688,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3392,Z6464,Z3392,Z3392⟩⟩⟩,⟨⟨⟨Z139,Z3707,Z6760,Z139⟩,⟨Z1158,Z4660,Z7583,Z1158⟩,⟨Z1845,(R (R Z5239 u39 39) u103 103),Z1845,Z1845⟩,⟨(R u124 Z2665 124),Z5976,(R u124 Z2665 124),(R u124 Z2665 124)⟩⟩,⟨⟨Z366,(R Z3982 u72 72),Z6872,Z366⟩,⟨Z1304,(R Z4831 u72 72),Z1304,Z1304⟩,⟨Z2067,Z5466,Z2067,Z2067⟩,⟨(R u64 Z2854 64),Z6132,(R u64 Z2854 64),(R u64 Z2854 64)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4152,(R (R Z7190 u16 16) u80 80),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u20 Z1421 20),(R Z4965 u76 76),(R u20 Z1421 20),(R u20 Z1421 20)⟩,⟨(R u45 Z2303 45),Z5594,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R u124 (R u108 Z3094 108) 124),(R (R Z6328 u16 16) u80 80),(R u124 (R u108 Z3094 108) 124),(R u124 (R u108 Z3094 108) 124)⟩⟩,⟨⟨(R u20 Z991 20),(R (R Z4438 u39 39) u103 103),(R (R Z7419 u16 16) u80 80),(R u20 Z991 20)⟩,⟨(R u93 Z1583 93),Z5069,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u49 Z2502 49),(R (R Z5727 u39 39) u103 103),(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3456,Z6516,Z3456,Z3456⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3464,Z6536,(R u1 Z6 1)⟩,⟨(R u20 Z996 20),Z4470,(R (R Z7425 u16 16) u80 80),(R u20 Z996 20)⟩,⟨(R u93 Z1594 93),Z5098,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2509 113),Z5734,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u20 Z160 20),Z3715,Z6766,(R u20 Z160 20)⟩,⟨Z1170,Z4694,Z7621,Z1170⟩,⟨Z1850,Z5248,Z1850,Z1850⟩,⟨(R u49 Z2682 49),Z5984,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R Z377 u16 16),(R Z4002 u72 72),(R (R Z6917 u16 16) u80 80),(R Z377 u16 16)⟩,⟨Z1322,(R Z4840 u72 72),Z1322,Z1322⟩,⟨(R (R Z2079 u72 72) u103 103),(R (R Z5473 u39 39) u103 103),(R (R Z2079 u72 72) u103 103),(R (R Z2079 u72 72) u103 103)⟩,⟨Z2859,Z6152,Z2859,Z2859⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z4160 u39 39) u103 103),(R (R Z7196 u16 16) u80 80),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1440,(R Z4972 u76 76),Z1440,Z1440⟩,⟨(R u109 Z2313 109),Z5604,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R Z6336 u16 16) u80 80),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3542,Z6592,(R u65 Z29 65)⟩,⟨(R u29 Z1044 29),Z4534,(R (R Z7447 u16 16) u80 80),(R u29 Z1044 29)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5132,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2525 49),Z5768,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z247,Z3764,(R (R Z6788 u16 16) u80 80),Z247⟩,⟨Z1196,(R (R (R (R Z4743 u39 39) u72 72) u76 76) u103 103),Z7689,Z1196⟩,⟨Z1871,Z5270,Z1871,Z1871⟩,⟨Z2770,Z6020,Z2770,Z2770⟩⟩,⟨⟨Z472,(R Z4048 u72 72),Z6966,Z472⟩,⟨Z1350,(R Z4872 u72 72),Z1350,Z1350⟩,⟨(R Z2160 u44 44),Z5498,(R Z2160 u44 44),(R Z2160 u44 44)⟩,⟨(R Z2890 u128 128),Z6202,(R Z2890 u128 128),(R Z2890 u128 128)⟩⟩,⟨⟨(R Z747 u16 16),Z4211,Z7278,(R Z747 u16 16)⟩,⟨(R u93 Z1487 93),(R Z4993 u76 76),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2331 45),Z5638,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u64 Z3274 64),Z6394,(R u64 Z3274 64),(R u64 Z3274 64)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3595,Z6692,(R u65 Z63 65)⟩,⟨Z1117,Z4587,(R (R Z7476 u16 16) u80 80),Z1117⟩,⟨Z1760,(R (R Z5166 u39 39) u103 103),Z1760,Z1760⟩,⟨Z2575,Z5810,Z2575,Z2575⟩⟩,⟨⟨Z291,Z3824,Z6820,Z291⟩,⟨(R u20 Z1214 20),(R Z4770 u72 72),Z7754,(R u20 Z1214 20)⟩,⟨Z1957,Z5299,Z1957,Z1957⟩,⟨Z2815,Z6060,Z2815,Z2815⟩⟩,⟨⟨Z512,(R Z4087 u76 76),(R (R Z7070 u16 16) u80 80),Z512⟩,⟨Z1381,(R Z4912 u76 76),Z1381,Z1381⟩,⟨Z2215,Z5538,Z2215,Z2215⟩,⟨(R u124 Z2986 124),Z6254,(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4318,Z7332,(R u113 (R u65 Z876 65) 113)⟩,⟨(R u62 (R u29 Z1504 29) 62),(R Z5017 u76 76),(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨(R u45 Z2383 45),(R (R Z5672 u39 39) u103 103),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3339,Z6436,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3651,Z6740,(R u1 Z104 1)⟩,⟨Z1142,(R (R Z4628 u39 39) u103 103),Z7525,Z1142⟩,⟨Z1821,Z5217,Z1821,Z1821⟩,⟨(R u113 Z2614 113),Z5954,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z3875,Z6848,(R (R Z349 u72 72) u103 103)⟩,⟨Z1254,(R Z4814 u72 72),Z1254,Z1254⟩,⟨Z2043,Z5439,Z2043,Z2043⟩,⟨Z2843,(R (R Z6110 u16 16) u80 80),Z2843,Z2843⟩⟩,⟨⟨(R Z563 u76 76),Z4123,Z7101,(R Z563 u76 76)⟩,⟨Z1408,(R Z4952 u76 76),Z1408,Z1408⟩,⟨(R u108 Z2273 108),(R (R Z5562 u39 39) u103 103),(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨(R u124 Z3035 124),(R (R Z6306 u16 16) u80 80),(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨(R u20 Z944 20),(R (R Z4392 u39 39) u103 103),(R (R Z7403 u16 16) u80 80),(R u20 Z944 20)⟩,⟨(R u29 Z1556 29),(R Z5047 u76 76),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u108 Z2466 108),Z5701,(R u108 Z2466 108),(R u108 Z2466 108)⟩,⟨Z3399,Z6478,Z3399,Z3399⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3500,Z6548,(R u1 Z16 1)⟩,⟨(R u20 Z1000 20),Z4491,(R (R Z7430 u16 16) u80 80),(R u20 Z1000 20)⟩,⟨(R Z1627 u16 16),Z5109,(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u113 Z2513 113),Z5742,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R (R Z189 u72 72) u76 76),Z3724,Z6771,(R (R Z189 u72 72) u76 76)⟩,⟨Z1175,Z4708,Z7641,Z1175⟩,⟨Z1854,Z5253,Z1854,Z1854⟩,⟨Z2731,Z5992,Z2731,Z2731⟩⟩,⟨⟨(R u1 Z408 1),(R Z4016 u72 72),(R (R Z6935 u16 16) u80 80),(R u1 Z408 1)⟩,⟨Z1329,(R Z4849 u72 72),Z1329,Z1329⟩,⟨(R u109 Z2110 109),Z5480,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2869,(R (R Z6174 u16 16) u80 80),Z2869,Z2869⟩⟩,⟨⟨(R Z694 u16 16),Z4172,(R (R Z7200 u16 16) u80 80),(R Z694 u16 16)⟩,⟨(R (R Z1460 u76 76) u84 84),(R Z4978 u76 76),(R (R Z1460 u76 76) u84 84),(R (R Z1460 u76 76) u84 84)⟩,⟨(R u109 Z2317 109),Z5610,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u64 Z3216 64),Z6349,(R u64 Z3216 64),(R u64 Z3216 64)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3566,Z6610,(R u65 Z34 65)⟩,⟨(R u93 Z1070 93),Z4540,(R (R Z7453 u16 16) u80 80),(R u93 Z1070 93)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5140 u39 39) u103 103),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2532 49),Z5778,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z258,Z3773,Z6793,Z258⟩,⟨Z1200,(R (R Z4750 u72 72) u76 76),Z7699,Z1200⟩,⟨Z1924,Z5279,Z1924,Z1924⟩,⟨Z2779,Z6032,Z2779,Z2779⟩⟩,⟨⟨Z491,(R Z4055 u76 76),Z6995,Z491⟩,⟨Z1356,(R (R (R Z4878 u39 39) u72 72) u103 103),Z1356,Z1356⟩,⟨Z2171,(R (R Z5513 u39 39) u103 103),Z2171,Z2171⟩,⟨(R u49 Z2902 49),Z6218,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R Z771 u80 80),(R (R Z4223 u39 39) u103 103),(R (R Z7297 u16 16) u80 80),(R Z771 u80 80)⟩,⟨(R u93 Z1491 93),(R Z4998 u76 76),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u62 (R u45 Z2335 45) 62),Z5649,(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩,⟨(R u64 Z3284 64),Z6408,(R u64 Z3284 64),(R u64 Z3284 64)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3616,Z6718,(R u65 Z67 65)⟩,⟨Z1121,(R (R Z4592 u39 39) u103 103),(R (R Z7481 u16 16) u80 80),Z1121⟩,⟨Z1765,Z5173,Z1765,Z1765⟩,⟨(R u49 Z2579 49),(R (R Z5823 u39 39) u103 103),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R Z295 u72 72),Z3845,Z6826,(R Z295 u72 72)⟩,⟨(R u20 Z1218 20),(R Z4774 u72 72),Z7773,(R u20 Z1218 20)⟩,⟨Z1966,Z5309,Z1966,Z1966⟩,⟨Z2822,Z6068,Z2822,Z2822⟩⟩,⟨⟨Z531,(R (R (R Z4092 u39 39) u76 76) u103 103),(R (R Z7074 u16 16) u80 80),Z531⟩,⟨Z1385,(R Z4917 u76 76),Z1385,Z1385⟩,⟨(R u108 Z2220 108),Z5544,(R u108 Z2220 108),(R u108 Z2220 108)⟩,⟨Z2999,Z6272,Z2999,Z2999⟩⟩,⟨⟨Z926,Z4332,Z7353,Z926⟩,⟨(R u29 Z1508 29),(R Z5024 u76 76),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u45 Z2395 45),Z5679,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3353,Z6450,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3671,(R (R Z6749 u16 16) u80 80),(R u65 Z118 65)⟩,⟨Z1146,(R (R Z4633 u39 39) u103 103),Z7567,Z1146⟩,⟨Z1828,Z5225,Z1828,Z1828⟩,⟨Z2628,Z5962,Z2628,Z2628⟩⟩,⟨⟨Z354,Z3880,Z6854,Z354⟩,⟨Z1278,(R (R (R Z4818 u39 39) u72 72) u103 103),Z1278,Z1278⟩,⟨Z2047,Z5449,Z2047,Z2047⟩,⟨Z2847,Z6118,Z2847,Z2847⟩⟩,⟨⟨Z573,Z4134,Z7124,Z573⟩,⟨Z1412,(R Z4956 u76 76),Z1412,Z1412⟩,⟨(R u124 (R u108 Z2280 108) 124),Z5573,(R u124 (R u108 Z2280 108) 124),(R u124 (R u108 Z2280 108) 124)⟩,⟨(R u124 (R u108 Z3081 108) 124),(R (R Z6312 u16 16) u80 80),(R u124 (R u108 Z3081 108) 124),(R u124 (R u108 Z3081 108) 124)⟩⟩,⟨⟨Z981,Z4406,(R (R Z7408 u16 16) u80 80),Z981⟩,⟨(R u29 Z1566 29),Z5059,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u49 Z2491 49),(R (R Z5717 u39 39) u103 103),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3433,Z6494,Z3433,Z3433⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3527,Z6556,(R u65 Z21 65)⟩,⟨(R u20 Z1004 20),Z4516,(R (R Z7435 u16 16) u80 80),(R u20 Z1004 20)⟩,⟨(R Z1654 u128 128),Z5117,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u113 Z2517 113),(R (R Z5753 u39 39) u103 103),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R (R (R Z193 u72 72) u76 76) u84 84),Z3738,(R (R Z6779 u16 16) u80 80),(R (R (R Z193 u72 72) u76 76) u84 84)⟩,⟨Z1184,(R (R Z4734 u72 72) u76 76),Z7652,Z1184⟩,⟨(R u108 Z1858 108),Z5259,(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨(R u62 Z2748 62),Z6000,(R u62 Z2748 62),(R u62 Z2748 62)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4022 u72 72),(R (R Z6940 u16 16) u80 80),(R u65 Z441 65)⟩,⟨Z1336,(R Z4858 u72 72),Z1336,Z1336⟩,⟨(R u109 Z2122 109),(R (R Z5484 u39 39) u103 103),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2876,Z6184,Z2876,Z2876⟩⟩,⟨⟨(R Z718 u80 80),Z4194,Z7240,(R Z718 u80 80)⟩,⟨(R u29 Z1474 29),(R Z4982 u76 76),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2321 109),Z5621,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R Z3260 u128 128),Z6358,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3574,Z6660,(R u1 Z38 1)⟩,⟨(R u93 Z1083 93),Z4553,(R (R Z7458 u16 16) u80 80),(R u93 Z1083 93)⟩,⟨Z1734,Z5147,Z1734,Z1734⟩,⟨(R u113 Z2552 113),(R (R Z5791 u39 39) u103 103),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z263,Z3795,Z6801,Z263⟩,⟨Z1204,(R Z4755 u72 72),Z7735,Z1204⟩,⟨Z1940,(R (R Z5285 u39 39) u103 103),Z1940,Z1940⟩,⟨(R Z2784 u126 126),(R (R Z6042 u16 16) u80 80),(R Z2784 u126 126),(R Z2784 u126 126)⟩⟩,⟨⟨Z503,(R Z4071 u76 76),(R (R Z7038 u16 16) u80 80),Z503⟩,⟨Z1360,(R Z4900 u72 72),Z1360,Z1360⟩,⟨Z2182,(R (R Z5524 u39 39) u103 103),Z2182,Z2182⟩,⟨(R u113 Z2934 113),(R (R Z6236 u16 16) u80 80),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z776,Z4236,(R (R Z7302 u16 16) u80 80),Z776⟩,⟨(R u93 Z1495 93),(R Z5006 u76 76),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u62 (R u45 Z2339 45) 62),Z5656,(R u62 (R u45 Z2339 45) 62),(R u62 (R u45 Z2339 45) 62)⟩,⟨Z3320,Z6416,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3632,Z6725,(R u65 Z71 65)⟩,⟨Z1132,Z4597,Z7489,Z1132⟩,⟨Z1789,Z5182,Z1789,Z1789⟩,⟨(R u49 Z2590 49),(R (R Z5831 u39 39) u103 103),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R Z299 u72 72),Z3850,Z6833,(R Z299 u72 72)⟩,⟨Z1231,(R Z4802 u72 72),Z7803,Z1231⟩,⟨Z1972,Z5425,Z1972,Z1972⟩,⟨Z2835,Z6082,Z2835,Z2835⟩⟩,⟨⟨Z555,(R Z4106 u76 76),(R (R Z7079 u16 16) u80 80),Z555⟩,⟨Z1391,(R Z4924 u76 76),Z1391,Z1391⟩,⟨(R u108 Z2225 108),(R (R Z5551 u39 39) u103 103),(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨(R Z3023 u60 60),Z6284,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨(R Z931 u84 84),(R (R Z4340 u39 39) u103 103),Z7364,(R Z931 u84 84)⟩,⟨(R u93 Z1528 93),(R (R (R Z5030 u39 39) u76 76) u103 103),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2412 109),(R (R Z5683 u39 39) u103 103),(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3375,Z6458,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3689,Z6756,(R u65 Z128 65)⟩,⟨Z1151,(R (R Z4646 u39 39) u103 103),Z7576,Z1151⟩,⟨Z1837,Z5234,Z1837,Z1837⟩,⟨(R u124 Z2659 124),(R (R Z5970 u16 16) u80 80),(R u124 Z2659 124),(R u124 Z2659 124)⟩⟩,⟨⟨Z360,(R (R Z3974 u72 72) u76 76),Z6860,Z360⟩,⟨(R u93 Z1292 93),(R Z4822 u72 72),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R Z2053 u39 39),Z5463,(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨(R u64 Z2851 64),Z6126,(R u64 Z2851 64),(R u64 Z2851 64)⟩⟩,⟨⟨(R (R Z588 u16 16) u44 44),Z4143,Z7179,(R (R Z588 u16 16) u44 44)⟩,⟨Z1416,(R Z4960 u76 76),Z1416,Z1416⟩,⟨(R u45 Z2297 45),Z5587,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R u124 (R u108 Z3088 108) 124),(R (R Z6318 u16 16) u80 80),(R u124 (R u108 Z3088 108) 124),(R u124 (R u108 Z3088 108) 124)⟩⟩,⟨⟨(R Z986 u84 84),Z4423,(R (R Z7415 u16 16) u80 80),(R Z986 u84 84)⟩,⟨(R u93 Z1580 93),Z5064,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2498 49),Z5724,(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨Z3452,Z6502,Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3533,Z6578,(R u65 Z25 65)⟩,⟨(R u20 Z1008 20),Z4525,(R (R Z7440 u16 16) u80 80),(R u20 Z1008 20)⟩,⟨(R (R Z1658 u80 80) u128 128),Z5126,(R (R Z1658 u80 80) u128 128),(R (R Z1658 u80 80) u128 128)⟩,⟨(R u113 Z2521 113),(R (R Z5762 u39 39) u103 103),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3759,(R (R Z6783 u16 16) u80 80),(R u65 Z227 65)⟩,⟨Z1192,(R (R Z4739 u72 72) u76 76),Z7663,Z1192⟩,⟨(R u108 Z1862 108),Z5263,(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨(R u62 Z2754 62),Z6012,(R u62 Z2754 62),(R u62 Z2754 62)⟩⟩,⟨⟨Z459,(R Z4034 u72 72),Z6949,Z459⟩,⟨Z1345,(R Z4864 u72 72),Z1345,Z1345⟩,⟨Z2156,Z5490,Z2156,Z2156⟩,⟨Z2885,Z6192,Z2885,Z2885⟩⟩,⟨⟨Z722,Z4203,Z7255,Z722⟩,⟨(R (R u29 Z1483 29) u61 61),(R Z4987 u76 76),(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u109 Z2325 109),(R (R Z5628 u39 39) u103 103),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u64 (R u62 Z3267 62) 64),Z6378,(R u64 (R u62 Z3267 62) 64),(R u64 (R u62 Z3267 62) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3589,Z6668,(R u1 Z42 1)⟩,⟨Z1108,Z4562,(R (R Z7465 u16 16) u80 80),Z1108⟩,⟨Z1750,(R (R Z5157 u39 39) u103 103),Z1750,Z1750⟩,⟨(R u113 Z2556 113),Z5801,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z281,Z3816,Z6812,Z281⟩,⟨Z1209,(R Z4763 u72 72),Z7742,Z1209⟩,⟨Z1948,(R (R Z5291 u39 39) u103 103),Z1948,Z1948⟩,⟨Z2791,Z6052,Z2791,Z2791⟩⟩,⟨⟨(R Z507 u76 76),(R Z4079 u76 76),Z7062,(R Z507 u76 76)⟩,⟨Z1369,(R Z4908 u76 76),Z1369,Z1369⟩,⟨(R Z2210 u44 44),Z5531,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u62 Z2965 62),Z6244,(R u62 Z2965 62),(R u62 Z2965 62)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4251,Z7308,(R u49 (R u1 Z850 1) 49)⟩,⟨(R u93 Z1499 93),(R (R (R Z5013 u39 39) u76 76) u103 103),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2360 109),Z5663,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3328,Z6428,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3642,Z6734,(R u1 Z91 1)⟩,⟨Z1137,(R (R Z4623 u39 39) u103 103),Z7501,Z1137⟩,⟨Z1815,Z5211,Z1815,Z1815⟩,⟨(R u113 Z2604 113),Z5842,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z340,Z3866,Z6842,Z340⟩,⟨(R (R Z1250 u72 72) u84 84),(R Z4806 u72 72),Z7833,(R (R Z1250 u72 72) u84 84)⟩,⟨Z1976,(R (R Z5435 u39 39) u103 103),Z1976,Z1976⟩,⟨(R Z2839 u103 103),Z6090,(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨(R Z559 u76 76),(R Z4118 u76 76),Z7089,(R Z559 u76 76)⟩,⟨Z1400,(R (R (R Z4929 u39 39) u76 76) u103 103),Z1400,Z1400⟩,⟨Z2241,Z5558,Z2241,Z2241⟩,⟨(R u124 Z3030 124),(R (R Z6298 u16 16) u80 80),(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨Z936,Z4368,(R (R Z7399 u16 16) u80 80),Z936⟩,⟨(R u93 Z1534 93),(R Z5037 u76 76),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R Z2433 u103 103),Z5693,(R Z2433 u103 103),(R Z2433 u103 103)⟩,⟨Z3393,Z6470,Z3393,Z3393⟩⟩⟩,⟨⟨⟨Z141,Z3708,Z6761,Z141⟩,⟨Z1160,Z4670,Z7586,Z1160⟩,⟨(R u108 Z1846 108),Z5242,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨Z2666,Z5977,Z2666,Z2666⟩⟩,⟨⟨Z369,(R Z3983 u72 72),(R (R Z6886 u16 16) u80 80),Z369⟩,⟨Z1307,(R Z4834 u72 72),Z1307,Z1307⟩,⟨Z2068,Z5467,Z2068,Z2068⟩,⟨(R u64 Z2855 64),Z6136,(R u64 Z2855 64),(R u64 Z2855 64)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4155,(R (R Z7191 u16 16) u80 80),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u20 Z1424 20),(R Z4966 u76 76),(R u20 Z1424 20),(R u20 Z1424 20)⟩,⟨(R u45 Z2305 45),(R (R Z5600 u39 39) u103 103),(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨(R u124 (R u108 Z3098 108) 124),(R (R Z6329 u16 16) u80 80),(R u124 (R u108 Z3098 108) 124),(R u124 (R u108 Z3098 108) 124)⟩⟩,⟨⟨(R u20 Z992 20),Z4442,(R (R Z7420 u16 16) u80 80),(R u20 Z992 20)⟩,⟨(R u93 Z1590 93),Z5072,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2505 49),(R (R Z5728 u39 39) u103 103),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3458,Z6518,Z3458,Z3458⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3465,Z6538,(R u1 Z8 1)⟩,⟨(R u20 Z997 20),(R (R Z4483 u39 39) u103 103),(R (R Z7426 u16 16) u80 80),(R u20 Z997 20)⟩,⟨(R u93 Z1595 93),Z5101,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u113 Z2510 113),Z5737,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R u20 Z161 20),Z3716,Z6768,(R u20 Z161 20)⟩,⟨Z1171,Z4696,Z7634,Z1171⟩,⟨Z1851,Z5249,Z1851,Z1851⟩,⟨(R u113 Z2708 113),Z5986,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R Z378 u16 16),(R Z4006 u72 72),(R (R Z6932 u16 16) u80 80),(R Z378 u16 16)⟩,⟨Z1323,(R (R (R Z4841 u39 39) u72 72) u103 103),Z1323,Z1323⟩,⟨(R (R Z2080 u72 72) u103 103),Z5474,(R (R Z2080 u72 72) u103 103),(R (R Z2080 u72 72) u103 103)⟩,⟨(R u64 Z2860 64),Z6154,(R u64 Z2860 64),(R u64 Z2860 64)⟩⟩,⟨⟨Z671,Z4162,(R (R Z7197 u16 16) u80 80),Z671⟩,⟨(R u124 Z1443 124),(R Z4973 u76 76),(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R u109 Z2314 109),Z5607,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u64 (R u62 Z3169 62) 64),(R (R Z6338 u16 16) u80 80),(R u64 (R u62 Z3169 62) 64),(R u64 (R u62 Z3169 62) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3553,Z6596,(R u65 Z30 65)⟩,⟨(R u29 Z1051 29),Z4536,(R (R Z7448 u16 16) u80 80),(R u29 Z1051 29)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5133,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2527 49),Z5770,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z249,Z3765,(R (R Z6789 u16 16) u80 80),Z249⟩,⟨Z1197,(R (R Z4744 u72 72) u76 76),Z7691,Z1197⟩,⟨(R u109 Z1905 109),Z5271,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2772,Z6022,Z2772,Z2772⟩⟩,⟨⟨Z475,(R Z4050 u76 76),Z6971,Z475⟩,⟨Z1353,(R Z4875 u72 72),Z1353,Z1353⟩,⟨(R Z2162 u44 44),Z5499,(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R Z2891 u128 128),Z6210,(R Z2891 u128 128),(R Z2891 u128 128)⟩⟩,⟨⟨(R Z748 u16 16),Z4215,(R (R Z7293 u16 16) u80 80),(R Z748 u16 16)⟩,⟨(R u93 Z1488 93),(R (R (R Z4994 u39 39) u76 76) u103 103),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u62 (R u45 Z2332 45) 62),Z5639,(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩,⟨(R u64 (R u62 Z3278 62) 64),Z6402,(R u64 (R u62 Z3278 62) 64),(R u64 (R u62 Z3278 62) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3613,Z6713,(R u65 Z64 65)⟩,⟨Z1118,Z4588,(R (R Z7477 u16 16) u80 80),Z1118⟩,⟨Z1761,(R (R Z5167 u39 39) u103 103),Z1761,Z1761⟩,⟨(R u49 Z2576 49),Z5813,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z292,Z3829,Z6821,Z292⟩,⟨Z1215,(R Z4771 u72 72),Z7757,Z1215⟩,⟨Z1962,Z5302,Z1962,Z1962⟩,⟨Z2817,Z6062,Z2817,Z2817⟩⟩,⟨⟨Z518,(R Z4088 u76 76),(R (R Z7071 u16 16) u80 80),Z518⟩,⟨Z1382,(R (R (R Z4913 u39 39) u76 76) u103 103),Z1382,Z1382⟩,⟨(R u108 Z2217 108),Z5541,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u124 Z2987 124),Z6256,(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨Z883,Z4322,Z7341,Z883⟩,⟨(R u29 Z1505 29),(R Z5020 u76 76),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2385 45),Z5674,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3341,Z6438,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3652,Z6742,(R u65 Z115 65)⟩,⟨Z1143,(R (R Z4630 u39 39) u103 103),Z7526,Z1143⟩,⟨Z1822,Z5218,Z1822,Z1822⟩,⟨(R u113 Z2615 113),Z5956,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z3876,Z6850,(R (R Z350 u72 72) u103 103)⟩,⟨(R u29 Z1255 29),(R Z4815 u72 72),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2044,Z5442,Z2044,Z2044⟩,⟨Z2844,(R (R Z6112 u16 16) u80 80),Z2844,Z2844⟩⟩,⟨⟨Z564,Z4130,Z7110,Z564⟩,⟨Z1409,(R Z4953 u76 76),Z1409,Z1409⟩,⟨(R u124 (R u108 Z2274 108) 124),(R (R Z5565 u39 39) u103 103),(R u124 (R u108 Z2274 108) 124),(R u124 (R u108 Z2274 108) 124)⟩,⟨Z3044,(R (R Z6308 u16 16) u80 80),Z3044,Z3044⟩⟩,⟨⟨Z962,Z4399,(R (R Z7405 u16 16) u80 80),Z962⟩,⟨(R u29 Z1557 29),(R Z5050 u76 76),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u108 Z2472 108),(R (R Z5709 u39 39) u103 103),(R u108 Z2472 108),(R u108 Z2472 108)⟩,⟨Z3415,Z6480,Z3415,Z3415⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3506,Z6550,(R u1 Z18 1)⟩,⟨(R u20 Z1001 20),Z4494,(R (R Z7431 u16 16) u80 80),(R u20 Z1001 20)⟩,⟨Z1637,Z5110,Z1637,Z1637⟩,⟨(R u113 Z2514 113),Z5743,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R (R Z190 u72 72) u84 84),Z3733,Z6773,(R (R Z190 u72 72) u84 84)⟩,⟨Z1179,Z4719,Z7643,Z1179⟩,⟨(R u108 Z1855 108),Z5254,(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨Z2734,Z5994,Z2734,Z2734⟩⟩,⟨⟨(R u1 Z420 1),(R (R (R Z4018 u39 39) u72 72) u103 103),(R (R Z6936 u16 16) u80 80),(R u1 Z420 1)⟩,⟨Z1330,(R (R (R Z4851 u39 39) u72 72) u103 103),Z1330,Z1330⟩,⟨(R u109 Z2115 109),(R (R Z5481 u39 39) u103 103),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2870,(R (R Z6176 u16 16) u80 80),Z2870,Z2870⟩⟩,⟨⟨(R Z695 u16 16),Z4175,Z7212,(R Z695 u16 16)⟩,⟨(R u29 Z1470 29),(R Z4979 u76 76),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2318 109),Z5611,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R Z3237 u61 61),Z6350,(R Z3237 u61 61),(R Z3237 u61 61)⟩⟩⟩,⟨⟨⟨Z35,Z3569,Z6654,Z35⟩,⟨(R u93 Z1076 93),Z4550,(R (R Z7455 u16 16) u80 80),(R u93 Z1076 93)⟩,⟨Z1712,Z5141,Z1712,Z1712⟩,⟨(R u113 Z2549 113),Z5782,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z259,Z3774,Z6794,Z259⟩,⟨Z1201,(R Z4751 u72 72),Z7706,Z1201⟩,⟨Z1928,Z5280,Z1928,Z1928⟩,⟨(R Z2781 u126 126),Z6034,(R Z2781 u126 126),(R Z2781 u126 126)⟩⟩,⟨⟨Z492,(R Z4062 u76 76),Z7010,Z492⟩,⟨Z1357,(R (R (R Z4879 u39 39) u72 72) u103 103),Z1357,Z1357⟩,⟨(R u108 Z2175 108),Z5516,(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨(R u113 Z2921 113),Z6222,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z772 u80 80),(R (R Z4224 u39 39) u103 103),(R (R Z7298 u16 16) u80 80),(R Z772 u80 80)⟩,⟨(R u93 Z1492 93),(R Z5001 u76 76),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2336 45),Z5653,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3317,Z6410,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3617,Z6719,(R u65 Z68 65)⟩,⟨Z1122,Z4593,(R (R Z7483 u16 16) u80 80),Z1122⟩,⟨Z1773,Z5174,Z1773,Z1773⟩,⟨(R u49 Z2586 49),(R (R Z5824 u39 39) u103 103),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R Z296 u72 72),Z3847,Z6829,(R Z296 u72 72)⟩,⟨(R u20 Z1220 20),(R (R (R Z4776 u39 39) u72 72) u103 103),Z7774,(R u20 Z1220 20)⟩,⟨Z1967,Z5419,Z1967,Z1967⟩,⟨Z2828,Z6070,Z2828,Z2828⟩⟩,⟨⟨Z550,(R Z4094 u76 76),(R (R Z7076 u16 16) u80 80),Z550⟩,⟨Z1386,(R Z4920 u76 76),Z1386,Z1386⟩,⟨(R u108 Z2222 108),Z5546,(R u108 Z2222 108),(R u108 Z2222 108)⟩,⟨Z3011,Z6276,Z3011,Z3011⟩⟩,⟨⟨Z927,Z4334,Z7354,Z927⟩,⟨(R u62 (R u29 Z1509 29) 62),(R Z5025 u76 76),(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨(R u45 Z2398 45),(R (R Z5680 u39 39) u103 103),(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3359,Z6452,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3672,Z6752,(R u65 Z125 65)⟩,⟨Z1147,(R (R Z4634 u39 39) u103 103),Z7572,Z1147⟩,⟨Z1830,(R (R Z5227 u39 39) u103 103),Z1830,Z1830⟩,⟨(R u20 Z2644 20),Z5964,(R u20 Z2644 20),(R u20 Z2644 20)⟩⟩,⟨⟨Z356,Z3881,Z6857,Z356⟩,⟨(R u93 Z1281 93),(R Z4819 u72 72),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2048,Z5453,Z2048,Z2048⟩,⟨(R u64 Z2848 64),Z6120,(R u64 Z2848 64),(R u64 Z2848 64)⟩⟩,⟨⟨Z579,Z4138,Z7158,Z579⟩,⟨Z1413,(R Z4957 u76 76),Z1413,Z1413⟩,⟨(R u124 (R u108 Z2282 108) 124),Z5576,(R u124 (R u108 Z2282 108) 124),(R u124 (R u108 Z2282 108) 124)⟩,⟨(R u124 Z3082 124),(R (R Z6313 u16 16) u80 80),(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨(R Z983 u84 84),Z4418,(R (R Z7409 u16 16) u80 80),(R Z983 u84 84)⟩,⟨(R u29 Z1567 29),Z5061,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2494 49),Z5718,(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3434,Z6496,Z3434,Z3434⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3528,Z6558,(R u65 Z22 65)⟩,⟨(R u20 Z1005 20),(R (R Z4522 u39 39) u103 103),(R (R Z7436 u16 16) u80 80),(R u20 Z1005 20)⟩,⟨(R (R Z1655 u80 80) u128 128),(R (R Z5119 u39 39) u103 103),(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨(R u113 Z2518 113),Z5754,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3741,(R (R Z6780 u16 16) u80 80),(R u1 Z195 1)⟩,⟨Z1187,(R (R Z4736 u72 72) u76 76),Z7654,Z1187⟩,⟨(R u108 Z1859 108),(R (R Z5260 u39 39) u103 103),(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R u62 Z2749 62),Z6006,(R u62 Z2749 62),(R u62 Z2749 62)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4026 u72 72),(R (R Z6941 u16 16) u80 80),(R u65 Z446 65)⟩,⟨Z1341,(R (R (R Z4860 u39 39) u72 72) u103 103),Z1341,Z1341⟩,⟨(R u109 Z2128 109),(R (R Z5487 u39 39) u103 103),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2878,Z6186,Z2878,Z2878⟩⟩,⟨⟨(R Z719 u80 80),Z4198,Z7246,(R Z719 u80 80)⟩,⟨(R u29 Z1475 29),(R (R (R Z4983 u39 39) u76 76) u103 103),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u109 Z2322 109),Z5624,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R Z3261 u128 128),Z6362,(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3575,Z6662,(R u1 Z39 1)⟩,⟨Z1091,Z4556,(R (R Z7459 u16 16) u80 80),Z1091⟩,⟨Z1735,Z5148,Z1735,Z1735⟩,⟨(R u113 Z2553 113),(R (R Z5792 u39 39) u103 103),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z267,Z3799,Z6806,Z267⟩,⟨(R u20 Z1206 20),(R Z4756 u72 72),Z7736,(R u20 Z1206 20)⟩,⟨Z1943,(R (R Z5286 u39 39) u103 103),Z1943,Z1943⟩,⟨(R Z2785 u126 126),(R (R Z6044 u16 16) u80 80),(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨Z504,(R Z4074 u76 76),(R (R Z7053 u16 16) u80 80),Z504⟩,⟨Z1362,(R Z4904 u76 76),Z1362,Z1362⟩,⟨Z2187,Z5526,Z2187,Z2187⟩,⟨Z2942,Z6238,Z2942,Z2942⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4239,(R (R Z7303 u16 16) u80 80),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1496 93),(R Z5007 u76 76),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2356 109),Z5657,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3321,Z6418,Z3321,Z3321⟩⟩⟩,⟨⟨⟨Z88,Z3633,Z6731,Z88⟩,⟨Z1133,Z4605,Z7490,Z1133⟩,⟨(R Z1812 u103 103),Z5183,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u49 Z2591 49),(R (R Z5834 u39 39) u103 103),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z300,Z3852,Z6834,Z300⟩,⟨Z1236,(R Z4803 u72 72),Z7804,Z1236⟩,⟨Z1973,Z5426,Z1973,Z1973⟩,⟨(R Z2836 u103 103),Z6084,(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨Z556,(R Z4107 u76 76),(R (R Z7080 u16 16) u80 80),Z556⟩,⟨Z1394,(R Z4925 u76 76),Z1394,Z1394⟩,⟨Z2231,Z5553,Z2231,Z2231⟩,⟨(R u124 Z3026 124),(R (R Z6293 u16 16) u80 80),(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨(R Z932 u84 84),Z4348,Z7371,(R Z932 u84 84)⟩,⟨(R u93 Z1529 93),(R (R (R Z5031 u39 39) u76 76) u103 103),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u109 Z2420 109),(R (R Z5686 u39 39) u103 103),(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3384,Z6460,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3690,Z6758,(R u65 Z129 65)⟩,⟨Z1154,(R (R Z4647 u39 39) u103 103),Z7580,Z1154⟩,⟨(R Z1840 u44 44),Z5235,(R Z1840 u44 44),(R Z1840 u44 44)⟩,⟨Z2660,(R (R Z5972 u16 16) u80 80),Z2660,Z2660⟩⟩,⟨⟨Z363,(R Z3978 u72 72),Z6861,Z363⟩,⟨(R u93 Z1293 93),(R Z4825 u72 72),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R Z2055 u39 39),Z5464,(R Z2055 u39 39),(R Z2055 u39 39)⟩,⟨Z2852,Z6128,Z2852,Z2852⟩⟩,⟨⟨(R (R Z590 u16 16) u44 44),Z4146,Z7180,(R (R Z590 u16 16) u44 44)⟩,⟨(R u20 Z1418 20),(R Z4961 u76 76),(R u20 Z1418 20),(R u20 Z1418 20)⟩,⟨(R u45 Z2298 45),Z5589,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R u124 (R u108 Z3092 108) 124),(R (R Z6320 u16 16) u80 80),(R u124 (R u108 Z3092 108) 124),(R u124 (R u108 Z3092 108) 124)⟩⟩,⟨⟨Z988,Z4426,(R (R Z7417 u16 16) u80 80),Z988⟩,⟨(R u93 Z1581 93),(R (R Z5065 u39 39) u103 103),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2499 49),(R (R Z5725 u39 39) u103 103),(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3454,Z6510,Z3454,Z3454⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3536,Z6580,(R u65 Z26 65)⟩,⟨(R u20 Z1009 20),Z4526,(R (R Z7442 u16 16) u80 80),(R u20 Z1009 20)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5127,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2522,(R (R Z5763 u39 39) u103 103),Z2522,Z2522⟩⟩,⟨⟨(R u65 Z232 65),Z3760,(R (R Z6784 u16 16) u80 80),(R u65 Z232 65)⟩,⟨Z1193,(R (R Z4740 u72 72) u76 76),Z7673,Z1193⟩,⟨Z1863,Z5264,Z1863,Z1863⟩,⟨Z2757,Z6014,Z2757,Z2757⟩⟩,⟨⟨Z460,(R Z4036 u72 72),Z6954,Z460⟩,⟨Z1347,(R Z4867 u72 72),Z1347,Z1347⟩,⟨(R Z2157 u44 44),Z5493,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R Z2887 u128 128),Z6194,(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨Z724,Z4206,Z7257,Z724⟩,⟨(R u93 Z1484 93),(R Z4990 u76 76),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2326 109),(R (R Z5631 u39 39) u103 103),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u64 (R u62 Z3268 62) 64),Z6380,(R u64 (R u62 Z3268 62) 64),(R u64 (R u62 Z3268 62) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3591,Z6676,(R u1 Z44 1)⟩,⟨Z1111,Z4564,(R (R Z7466 u16 16) u80 80),Z1111⟩,⟨Z1755,Z5160,Z1755,Z1755⟩,⟨(R u113 Z2557 113),Z5802,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z282,Z3818,Z6813,Z282⟩,⟨Z1211,(R Z4764 u72 72),Z7743,Z1211⟩,⟨Z1951,Z5292,Z1951,Z1951⟩,⟨Z2796,Z6054,Z2796,Z2796⟩⟩,⟨⟨(R Z508 u76 76),(R Z4082 u76 76),Z7064,(R Z508 u76 76)⟩,⟨Z1370,(R Z4909 u76 76),Z1370,Z1370⟩,⟨(R Z2211 u44 44),Z5532,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R Z2970 u60 60),Z6246,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4252,Z7318,(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1501 29),(R Z5014 u76 76),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2362 109),(R (R Z5664 u39 39) u103 103),(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3333,Z6430,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3644,Z6735,(R u1 Z92 1)⟩,⟨Z1138,(R (R Z4624 u39 39) u103 103),Z7506,Z1138⟩,⟨(R Z1817 u103 103),(R (R Z5214 u39 39) u103 103),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2605 113),Z5849,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z343,Z3868,Z6843,Z343⟩,⟨(R Z1251 u72 72),(R Z4808 u72 72),(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨Z2030,Z5436,Z2030,Z2030⟩,⟨Z2840,Z6092,Z2840,Z2840⟩⟩,⟨⟨(R Z560 u76 76),(R Z4119 u76 76),Z7095,(R Z560 u76 76)⟩,⟨Z1402,(R Z4932 u76 76),Z1402,Z1402⟩,⟨(R u108 Z2269 108),(R (R Z5559 u39 39) u103 103),(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R u124 Z3031 124),(R (R Z6300 u16 16) u80 80),(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨(R u20 Z941 20),Z4382,(R (R Z7400 u16 16) u80 80),(R u20 Z941 20)⟩,⟨Z1553,(R Z5038 u76 76),Z1553,Z1553⟩,⟨Z2435,Z5694,Z2435,Z2435⟩,⟨Z3394,Z6472,Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u20 Z157 20),Z3710,Z6762,(R u20 Z157 20)⟩,⟨Z1161,Z4671,Z7589,Z1161⟩,⟨Z1847,Z5243,Z1847,Z1847⟩,⟨(R u124 Z2668 124),Z5978,(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨Z372,(R Z3992 u72 72),Z6889,Z372⟩,⟨Z1316,(R Z4837 u72 72),Z1316,Z1316⟩,⟨Z2070,Z5468,Z2070,Z2070⟩,⟨Z2856,Z6138,Z2856,Z2856⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4156,(R (R Z7192 u16 16) u80 80),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1425,(R Z4967 u76 76),Z1425,Z1425⟩,⟨(R u45 Z2306 45),Z5601,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R (R u124 Z3100 124) u128 128),(R (R Z6330 u16 16) u80 80),(R (R u124 Z3100 124) u128 128),(R (R u124 Z3100 124) u128 128)⟩⟩,⟨⟨(R u20 Z993 20),Z4455,(R (R Z7421 u16 16) u80 80),(R u20 Z993 20)⟩,⟨(R u93 Z1591 93),Z5088,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2506 113),(R (R Z5731 u39 39) u103 103),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3460,Z6520,Z3460,Z3460⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3467,Z6540,(R u1 Z10 1)⟩,⟨(R u20 Z998 20),(R (R Z4484 u39 39) u103 103),(R (R Z7428 u16 16) u80 80),(R u20 Z998 20)⟩,⟨Z1606,Z5106,Z1606,Z1606⟩,⟨(R u113 Z2511 113),Z5738,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z163,Z3718,Z6769,Z163⟩,⟨Z1172,Z4706,Z7635,Z1172⟩,⟨(R u108 Z1852 108),(R (R Z5250 u39 39) u103 103),(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨(R u113 Z2719 113),Z5988,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R Z379 u16 16),(R Z4010 u72 72),(R (R Z6933 u16 16) u80 80),(R Z379 u16 16)⟩,⟨Z1327,(R Z4845 u72 72),Z1327,Z1327⟩,⟨(R (R Z2081 u72 72) u103 103),Z5475,(R (R Z2081 u72 72) u103 103),(R (R Z2081 u72 72) u103 103)⟩,⟨Z2863,Z6156,Z2863,Z2863⟩⟩,⟨⟨(R Z692 u16 16),Z4166,(R (R Z7198 u16 16) u80 80),(R Z692 u16 16)⟩,⟨(R u124 Z1446 124),(R Z4974 u76 76),(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u109 Z2315 109),Z5608,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u62 (R Z3183 u61 61) 62),(R (R Z6342 u16 16) u80 80),(R u62 (R Z3183 u61 61) 62),(R u62 (R Z3183 u61 61) 62)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3563,Z6606,(R u65 Z31 65)⟩,⟨(R u29 Z1057 29),Z4538,(R (R Z7449 u16 16) u80 80),(R u29 Z1057 29)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5137,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2528 49),Z5773,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z250,Z3767,(R (R Z6790 u16 16) u80 80),Z250⟩,⟨Z1198,(R (R Z4745 u72 72) u76 76),Z7695,Z1198⟩,⟨(R u109 Z1906 109),Z5276,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2773,Z6024,Z2773,Z2773⟩⟩,⟨⟨Z478,(R Z4051 u76 76),Z6974,Z478⟩,⟨Z1354,(R (R (R Z4876 u39 39) u72 72) u103 103),Z1354,Z1354⟩,⟨(R u108 Z2164 108),Z5502,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R Z2892 u128 128),Z6212,(R Z2892 u128 128),(R Z2892 u128 128)⟩⟩,⟨⟨Z750,Z4219,(R (R Z7295 u16 16) u80 80),Z750⟩,⟨(R u93 Z1489 93),(R Z4996 u76 76),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2333 45),Z5642,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R u64 (R u62 Z3279 62) 64),Z6404,(R u64 (R u62 Z3279 62) 64),(R u64 (R u62 Z3279 62) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3614,Z6714,(R u65 Z65 65)⟩,⟨Z1119,(R (R Z4589 u39 39) u103 103),(R (R Z7479 u16 16) u80 80),Z1119⟩,⟨Z1762,(R (R Z5168 u39 39) u103 103),Z1762,Z1762⟩,⟨(R u49 Z2577 49),(R (R Z5818 u39 39) u103 103),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z293,Z3830,Z6823,Z293⟩,⟨Z1216,(R Z4772 u72 72),Z7770,Z1216⟩,⟨Z1963,Z5303,Z1963,Z1963⟩,⟨Z2818,Z6064,Z2818,Z2818⟩⟩,⟨⟨Z519,(R (R (R Z4090 u39 39) u76 76) u103 103),(R (R Z7072 u16 16) u80 80),Z519⟩,⟨Z1383,(R Z4915 u76 76),Z1383,Z1383⟩,⟨(R u108 Z2218 108),Z5542,(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨(R u124 Z2988 124),Z6258,(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨(R u20 Z894 20),Z4326,Z7344,(R u20 Z894 20)⟩,⟨(R u29 Z1506 29),(R (R (R Z5021 u39 39) u76 76) u103 103),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u45 Z2386 45),Z5675,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3351,Z6440,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3653,Z6744,(R u65 Z116 65)⟩,⟨Z1144,(R (R Z4631 u39 39) u103 103),Z7533,Z1144⟩,⟨Z1824,Z5221,Z1824,Z1824⟩,⟨(R u113 Z2616 113),Z5958,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),Z3877,Z6851,(R (R Z351 u72 72) u103 103)⟩,⟨(R u29 Z1260 29),(R Z4816 u72 72),(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨Z2045,(R (R Z5446 u39 39) u103 103),Z2045,Z2045⟩,⟨(R u64 Z2845 64),Z6114,(R u64 Z2845 64),(R u64 Z2845 64)⟩⟩,⟨⟨Z567,Z4131,Z7112,Z567⟩,⟨Z1410,(R Z4954 u76 76),Z1410,Z1410⟩,⟨(R u124 (R u108 Z2276 108) 124),Z5567,(R u124 (R u108 Z2276 108) 124),(R u124 (R u108 Z2276 108) 124)⟩,⟨Z3051,(R (R Z6309 u16 16) u80 80),Z3051,Z3051⟩⟩,⟨⟨Z979,Z4402,(R (R Z7406 u16 16) u80 80),Z979⟩,⟨(R u29 Z1564 29),(R Z5053 u76 76),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R (R Z2485 u80 80) u128 128),Z5712,(R (R Z2485 u80 80) u128 128),(R (R Z2485 u80 80) u128 128)⟩,⟨Z3420,Z6484,Z3420,Z3420⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3509,Z6552,(R u65 Z19 65)⟩,⟨(R u20 Z1002 20),Z4510,(R (R Z7432 u16 16) u80 80),(R u20 Z1002 20)⟩,⟨Z1643,Z5111,Z1643,Z1643⟩,⟨(R u113 Z2515 113),Z5746,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),Z3735,Z6774,(R (R Z191 u76 76) u84 84)⟩,⟨Z1180,Z4720,Z7644,Z1180⟩,⟨Z1856,Z5257,Z1856,Z1856⟩,⟨Z2737,Z5996,Z2737,Z2737⟩⟩,⟨⟨(R u65 Z434 65),(R (R (R Z4019 u39 39) u72 72) u103 103),(R (R Z6937 u16 16) u80 80),(R u65 Z434 65)⟩,⟨Z1333,(R Z4854 u72 72),Z1333,Z1333⟩,⟨(R u109 Z2116 109),(R (R Z5482 u39 39) u103 103),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2872,Z6178,Z2872,Z2872⟩⟩,⟨⟨Z696,Z4187,Z7216,Z696⟩,⟨(R u29 Z1471 29),(R Z4980 u76 76),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u109 Z2319 109),Z5612,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R Z3258 u128 128),Z6354,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3570,Z6656,(R u1 Z36 1)⟩,⟨(R u93 Z1077 93),Z4551,(R (R Z7456 u16 16) u80 80),(R u93 Z1077 93)⟩,⟨Z1723,Z5142,Z1723,Z1723⟩,⟨(R u113 Z2550 113),Z5785,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z261,Z3793,Z6795,Z261⟩,⟨(R u20 Z1202 20),(R Z4753 u72 72),Z7718,(R u20 Z1202 20)⟩,⟨Z1936,Z5281,Z1936,Z1936⟩,⟨(R Z2782 u126 126),Z6036,(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨Z495,(R Z4066 u76 76),Z7011,Z495⟩,⟨Z1358,(R (R (R Z4882 u39 39) u72 72) u103 103),Z1358,Z1358⟩,⟨(R u108 Z2176 108),Z5521,(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨(R u113 Z2927 113),Z6224,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R Z773 u80 80),Z4226,(R (R Z7299 u16 16) u80 80),(R Z773 u80 80)⟩,⟨(R u93 Z1493 93),(R (R (R Z5004 u39 39) u76 76) u103 103),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u62 (R u45 Z2337 45) 62),Z5654,(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩,⟨Z3318,Z6412,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3619,Z6720,(R u65 Z69 65)⟩,⟨Z1124,Z4595,(R (R Z7484 u16 16) u80 80),Z1124⟩,⟨Z1774,Z5177,Z1774,Z1774⟩,⟨(R u49 Z2587 49),(R (R Z5827 u39 39) u103 103),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R Z297 u72 72),Z3848,Z6830,(R Z297 u72 72)⟩,⟨Z1221,(R Z4783 u72 72),Z7782,Z1221⟩,⟨Z1968,Z5420,Z1968,Z1968⟩,⟨Z2831,Z6078,Z2831,Z2831⟩⟩,⟨⟨Z551,(R Z4098 u76 76),(R (R Z7077 u16 16) u80 80),Z551⟩,⟨Z1388,(R Z4922 u76 76),Z1388,Z1388⟩,⟨(R u108 Z2223 108),Z5547,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨Z3018,Z6278,Z3018,Z3018⟩⟩,⟨⟨Z929,Z4336,Z7356,Z929⟩,⟨(R u62 (R u29 Z1510 29) 62),(R Z5028 u76 76),(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨(R u109 Z2409 109),(R (R Z5681 u39 39) u103 103),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3372,Z6454,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3674,Z6754,(R u65 Z126 65)⟩,⟨Z1148,(R (R Z4635 u39 39) u103 103),Z7573,Z1148⟩,⟨Z1831,Z5229,Z1831,Z1831⟩,⟨(R u20 Z2647 20),Z5966,(R u20 Z2647 20),(R u20 Z2647 20)⟩⟩,⟨⟨Z357,Z3885,Z6858,Z357⟩,⟨(R u93 Z1286 93),(R Z4820 u72 72),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2049,(R (R Z5456 u39 39) u103 103),Z2049,Z2049⟩,⟨(R u64 Z2849 64),Z6122,(R u64 Z2849 64),(R u64 Z2849 64)⟩⟩,⟨⟨(R Z586 u16 16),Z4139,(R (R Z7173 u16 16) u80 80),(R Z586 u16 16)⟩,⟨Z1414,(R (R (R Z4958 u39 39) u76 76) u103 103),Z1414,Z1414⟩,⟨(R u124 (R u108 Z2285 108) 124),Z5577,(R u124 (R u108 Z2285 108) 124),(R u124 (R u108 Z2285 108) 124)⟩,⟨(R u124 (R u108 Z3086 108) 124),(R (R Z6314 u16 16) u80 80),(R u124 (R u108 Z3086 108) 124),(R u124 (R u108 Z3086 108) 124)⟩⟩,⟨⟨(R Z984 u84 84),Z4420,(R (R Z7411 u16 16) u80 80),(R Z984 u84 84)⟩,⟨(R u29 Z1568 29),Z5062,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u49 Z2495 49),Z5719,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3436,Z6498,Z3436,Z3436⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3530,Z6560,(R u65 Z23 65)⟩,⟨(R u20 Z1006 20),(R (R Z4523 u39 39) u103 103),(R (R Z7438 u16 16) u80 80),(R u20 Z1006 20)⟩,⟨(R (R Z1656 u80 80) u128 128),Z5122,(R (R Z1656 u80 80) u128 128),(R (R Z1656 u80 80) u128 128)⟩,⟨(R u113 Z2519 113),Z5757,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3756,(R (R Z6781 u16 16) u80 80),(R u65 Z221 65)⟩,⟨Z1190,(R (R Z4737 u72 72) u76 76),Z7661,Z1190⟩,⟨Z1860,Z5261,Z1860,Z1860⟩,⟨Z2750,Z6008,Z2750,Z2750⟩⟩,⟨⟨(R u65 Z447 65),(R Z4027 u72 72),(R (R Z6943 u16 16) u80 80),(R u65 Z447 65)⟩,⟨Z1343,(R Z4861 u72 72),Z1343,Z1343⟩,⟨Z2133,Z5488,Z2133,Z2133⟩,⟨Z2879,Z6188,Z2879,Z2879⟩⟩,⟨⟨(R Z720 u80 80),Z4199,Z7248,(R Z720 u80 80)⟩,⟨(R u29 Z1477 29),(R Z4985 u76 76),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2323 109),(R (R Z5626 u39 39) u103 103),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3263,Z6366,Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3577,Z6664,(R u1 Z40 1)⟩,⟨Z1095,(R (R Z4559 u39 39) u103 103),(R (R Z7462 u16 16) u80 80),Z1095⟩,⟨Z1736,(R (R Z5149 u39 39) u103 103),Z1736,Z1736⟩,⟨(R u113 Z2554 113),(R (R Z5795 u39 39) u103 103),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z269,Z3813,Z6807,Z269⟩,⟨(R u20 Z1207 20),(R (R (R Z4760 u39 39) u72 72) u103 103),Z7738,(R u20 Z1207 20)⟩,⟨Z1945,(R (R Z5287 u39 39) u103 103),Z1945,Z1945⟩,⟨(R Z2786 u126 126),Z6046,(R Z2786 u126 126),(R Z2786 u126 126)⟩⟩,⟨⟨Z505,(R Z4075 u76 76),Z7056,Z505⟩,⟨Z1363,(R Z4906 u76 76),Z1363,Z1363⟩,⟨Z2189,Z5527,Z2189,Z2189⟩,⟨Z2946,Z6241,Z2946,Z2946⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4240,(R (R Z7304 u16 16) u80 80),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1497 93),(R Z5008 u76 76),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2357 109),Z5658,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3325,Z6420,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3635,Z6732,(R u1 Z89 1)⟩,⟨Z1134,Z4608,Z7495,Z1134⟩,⟨(R Z1813 u103 103),Z5186,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u113 Z2602 113),Z5838,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z308,Z3854,Z6839,Z308⟩,⟨Z1242,(R Z4804 u72 72),Z7806,Z1242⟩,⟨Z1974,Z5430,Z1974,Z1974⟩,⟨(R Z2837 u103 103),Z6086,(R Z2837 u103 103),(R Z2837 u103 103)⟩⟩,⟨⟨Z557,(R Z4108 u76 76),Z7082,Z557⟩,⟨Z1395,(R Z4926 u76 76),Z1395,Z1395⟩,⟨Z2232,Z5554,Z2232,Z2232⟩,⟨(R u124 Z3028 124),(R (R Z6294 u16 16) u80 80),(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨(R Z933 u84 84),Z4356,Z7383,(R Z933 u84 84)⟩,⟨(R u93 Z1531 93),(R (R (R Z5032 u39 39) u76 76) u103 103),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2421 109),Z5687,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3385,Z6462,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3691,Z6759,(R u65 Z130 65)⟩,⟨Z1155,(R (R Z4648 u39 39) u103 103),Z7582,Z1155⟩,⟨(R Z1842 u44 44),Z5237,(R Z1842 u44 44),(R Z1842 u44 44)⟩,⟨(R u124 Z2662 124),Z5974,(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨Z365,(R Z3980 u72 72),Z6869,Z365⟩,⟨(R u93 Z1299 93),(R (R (R Z4830 u39 39) u72 72) u103 103),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2056,(R (R Z5465 u39 39) u103 103),Z2056,Z2056⟩,⟨Z2853,Z6130,Z2853,Z2853⟩⟩,⟨⟨(R (R Z591 u16 16) u44 44),Z4147,(R (R Z7188 u16 16) u80 80),(R (R Z591 u16 16) u44 44)⟩,⟨Z1419,(R Z4962 u76 76),Z1419,Z1419⟩,⟨(R u45 Z2302 45),Z5593,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R u124 Z3093 124),(R (R Z6326 u16 16) u80 80),(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨(R u20 Z990 20),Z4430,(R (R Z7418 u16 16) u80 80),(R u20 Z990 20)⟩,⟨(R u93 Z1582 93),Z5068,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u49 Z2500 49),(R (R Z5726 u39 39) u103 103),(R u49 Z2500 49),(R u49 Z2500 49)⟩,⟨Z3455,Z6512,Z3455,Z3455⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3539,Z6584,(R u65 Z27 65)⟩,⟨(R u20 Z1010 20),Z4530,(R (R Z7444 u16 16) u80 80),(R u20 Z1010 20)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5129,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2523 49),(R (R Z5764 u39 39) u103 103),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3761,(R (R Z6785 u16 16) u80 80),(R u65 Z233 65)⟩,⟨Z1194,(R (R Z4741 u72 72) u76 76),Z7675,Z1194⟩,⟨(R u108 Z1864 108),Z5267,(R u108 Z1864 108),(R u108 Z1864 108)⟩,⟨Z2763,Z6016,Z2763,Z2763⟩⟩,⟨⟨Z466,(R Z4046 u72 72),Z6961,Z466⟩,⟨Z1348,(R (R (R Z4868 u39 39) u72 72) u103 103),Z1348,Z1348⟩,⟨(R Z2158 u44 44),Z5494,(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨(R Z2888 u128 128),Z6198,(R Z2888 u128 128),(R Z2888 u128 128)⟩⟩,⟨⟨(R Z745 u16 16),Z4207,Z7259,(R Z745 u16 16)⟩,⟨(R u93 Z1485 93),(R Z4991 u76 76),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2328 109),Z5632,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u64 Z3272 64),Z6382,(R u64 Z3272 64),(R u64 Z3272 64)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3593,Z6680,(R u1 Z45 1)⟩,⟨Z1114,Z4567,(R (R Z7474 u16 16) u80 80),Z1114⟩,⟨Z1756,Z5161,Z1756,Z1756⟩,⟨(R u113 Z2558 113),Z5803,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z283,Z3821,Z6818,Z283⟩,⟨(R u20 Z1212 20),(R Z4767 u72 72),Z7745,(R u20 Z1212 20)⟩,⟨Z1953,Z5293,Z1953,Z1953⟩,⟨Z2809,Z6056,Z2809,Z2809⟩⟩,⟨⟨(R Z509 u76 76),(R Z4084 u76 76),(R (R Z7068 u16 16) u80 80),(R Z509 u76 76)⟩,⟨Z1374,(R Z4910 u76 76),Z1374,Z1374⟩,⟨(R Z2212 u44 44),(R (R Z5534 u39 39) u103 103),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u124 Z2975 124),Z6250,(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4314,Z7320,(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1502 29),(R Z5015 u76 76),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2364 109),Z5666,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3335,Z6432,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3645,Z6736,(R u1 Z101 1)⟩,⟨Z1139,(R (R Z4626 u39 39) u103 103),Z7516,Z1139⟩,⟨Z1818,Z5215,Z1818,Z1818⟩,⟨(R u113 Z2612 113),Z5859,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R Z347 u72 72),Z3873,Z6845,(R Z347 u72 72)⟩,⟨(R (R Z1252 u72 72) u84 84),(R Z4809 u72 72),(R (R Z1252 u72 72) u84 84),(R (R Z1252 u72 72) u84 84)⟩,⟨Z2041,Z5437,Z2041,Z2041⟩,⟨Z2841,Z6094,Z2841,Z2841⟩⟩,⟨⟨(R Z561 u76 76),(R Z4120 u76 76),Z7096,(R Z561 u76 76)⟩,⟨Z1406,(R Z4933 u76 76),Z1406,Z1406⟩,⟨(R u108 Z2270 108),(R (R Z5560 u39 39) u103 103),(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨(R u124 Z3032 124),(R (R Z6302 u16 16) u80 80),(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩,⟨⟨(R u20 Z942 20),Z4386,(R (R Z7401 u16 16) u80 80),(R u20 Z942 20)⟩,⟨(R u29 Z1554 29),(R Z5043 u76 76),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u64 Z2449 64),Z5697,(R u64 Z2449 64),(R u64 Z2449 64)⟩,⟨Z3395,Z6474,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u20 Z158 20),Z3712,(R (R Z6764 u16 16) u80 80),(R u20 Z158 20)⟩,⟨Z1167,Z4679,Z7592,Z1167⟩,⟨Z1848,Z5246,Z1848,Z1848⟩,⟨(R u124 Z2671 124),Z5980,(R u124 Z2671 124),(R u124 Z2671 124)⟩⟩,⟨⟨(R Z374 u16 16),(R Z3994 u72 72),Z6893,(R Z374 u16 16)⟩,⟨Z1317,(R Z4838 u72 72),Z1317,Z1317⟩,⟨Z2073,Z5469,Z2073,Z2073⟩,⟨(R u64 Z2857 64),Z6146,(R u64 Z2857 64),(R u64 Z2857 64)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z4158 u39 39) u103 103),(R (R Z7193 u16 16) u80 80),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u20 Z1427 20),(R Z4968 u76 76),(R u20 Z1427 20),(R u20 Z1427 20)⟩,⟨(R u45 Z2308 45),Z5602,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R (R Z6332 u16 16) u80 80),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R u20 Z994 20),Z4466,(R (R Z7423 u16 16) u80 80),(R u20 Z994 20)⟩,⟨(R u93 Z1592 93),Z5093,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2507 113),Z5732,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3462,Z6526,Z3462,Z3462⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34511 ok34511)
